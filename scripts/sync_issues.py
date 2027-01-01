#!/usr/bin/env python3
"""Keep one GitHub issue per task: one for each open goal in Lean, one for each task file that can start.

    scripts/sync_issues.py SORRIES_JSON COMMIT [--dry-run]

SORRIES_JSON is .lake/check/sorries.json from scripts/Check.lean, for COMMIT on main.

* An **open goal** is a declaration that uses `sorry`. roadmap/goals.json gives its milestone, area and
  level. Its issue closes when the `sorry` is gone from main.
* A **task file** in roadmap/tasks describes work that is not a `sorry` yet, such as a definition or the
  statement of a theorem. It gets an issue when every task in its `needs` line is done. The issue closes
  when the file says `status: done`, which the pull request that does the work changes.

The repository is the source of truth: the texts and most labels of the issues are overwritten. The labels
`available`, `claimed` and `by:LOGIN` belong to scripts/claim.py.

Pull requests close their issues when they merge, and CI for an older commit may finish after that. So an
issue that was closed after COMMIT stays closed; one closed before is opened again.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import json
import os
import posixpath
import re
import sys
import time

import roadmap
from common import GOAL, REPO, ROOT, TASK, gh, lines

BLOB = f"https://github.com/{REPO}/blob"
MAIN = f"{BLOB}/main"
# Labels that this script sets and removes. Everything else on an issue is left alone.
MANAGED = re.compile(r"M\d|area:.*|starter|large|standard-result|definition|statement-task|upstream|audit|infra-task|"
                     r"reserved|shared")


def statement(path, line):
    """The source of a declaration, up to its proof."""
    if not re.fullmatch(r"Functoriality(/\w+)*\.lean", path):
        return ""  # the path comes from the build, and issues are public
    try:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            source = f.read().split("\n")
    except OSError:
        return ""
    out, start = [], max(line - 1, 0)
    for l in source[start:start + 40]:
        out.append(l)
        if ":= by" in l or l.rstrip().endswith((":=", "where")):
            break
    # the docstring is in the issue already
    text = "\n".join(out)
    return re.sub(r"\A\s*/--.*?-/\n", "", text, flags=re.S)


def theorem_list(R, ids):
    return "\n".join(f"- {R.theorems[i].get('label', 'Theorem')} {i} (page {R.theorems[i]['page']}): {R.theorems[i]['title']}" for i in ids)


def goal_spec(R, goal, commit):
    info = R.goals.get(goal["name"], {})
    url = f"{BLOB}/{commit}/{goal['file']}#L{goal['line']}"
    doc = goal["doc"].strip()
    labels = {"task"}
    if info.get("milestone"):
        labels |= {info["milestone"], f"area:{info['area']}"}
    if info.get("level") in ("starter", "large"):
        labels.add(info["level"])
    if "**Standard result.**" in doc:
        labels.add("standard-result")
    if info.get("reserved") or goal["kind"] != "theorem":
        labels.add("reserved")  # a definition with `sorry` is a gap in the design, for maintainers
    used = theorem_list(R, info.get("theorems", ()))
    body = f"""**Open goal:** `{goal['name']}` ({goal['kind']})
**Where:** [{goal['file']}:{goal['line']}]({url})

{doc or "(no docstring)"}

```lean
{statement(goal['file'], goal['line'])}
```
""" + (f"\n**It is used for**\n\n{used}\n" if used else "") + f"""
**How to work on this.** Follow [AGENTS.md]({MAIN}/AGENTS.md). Comment `/claim` to claim this goal, `/claim file` to
also claim the other available goals in its file, and `/release` to give it up. One pull request may close several goals.
Do not change the statement or a definition it uses: CI rejects that. If the goal is too big, reduce it to smaller lemmas
with `sorry`; each becomes a new issue automatically. If the statement looks false, open an issue titled
`[statement] ...` instead.

This issue is maintained automatically and closes when the `sorry` is gone from main.
<!-- goal: {goal['name']} -->"""
    return {"mark": ("goal", goal["name"]), "title": f"Prove {goal['name'].removeprefix('Functoriality.')}",
            "labels": labels, "body": body}


KIND_LABELS = {"definition": "definition", "statement": "statement-task", "upstream": "upstream", "audit": "audit",
               "infra": "infra-task"}


def task_spec(R, t):
    labels = {"task", t["milestone"], f"area:{t['area']}"}
    labels |= {KIND_LABELS[t["kind"]]} if t["kind"] in KIND_LABELS else set()
    if t["level"] in ("starter", "large"):
        labels.add(t["level"])
    if t.get("shared"):
        labels.add("shared")
    folder = os.path.dirname(t["file"])
    # relative links in the file become full links in the issue
    out = [re.sub(r"\]\((?!https?://)([^)\s]+)\)",
                  lambda m: f"]({MAIN}/{posixpath.normpath(posixpath.join(folder.replace(os.sep, '/'), m[1]))})", t["body"])]
    if t["theorems"]:
        out.append("**Theorems of the paper**\n\n" + theorem_list(R, t["theorems"]))
    if t["sources"]:
        rows = [R.sources[s] for s in t["sources"]]
        out.append("**Sources**\n\n" + "\n".join(
            f"- [{s['ref']}] {s['authors']}, *{s['title']}* ({s['year']})" + (f", {s['url']}" if s["url"] else "")
            for s in rows))
    later = [u for u in R.tasks.values() if t["id"] in u["needs"]]
    if later:
        out.append("**Waiting for this:** " + "; ".join(u["title"] for u in later) + ".")
    file = f"[{t['file']}]({MAIN}/{t['file']})"
    how = (f"Several people may work on this at the same time, so it needs no claim. It stays open until a "
           f"maintainer closes it, so leave the `status` in {file} alone." if t.get("shared") else
           "Comment `/claim` to claim this task and `/release` to give it up. The pull request that finishes the "
           f"task changes `status` to `done` in {file}.")
    out.append(f"""**How to work on this.** Follow [AGENTS.md]({MAIN}/AGENTS.md). {how}

This issue is maintained automatically from that file.
<!-- task: {t['id']} -->""")
    return {"mark": ("task", t["id"]), "title": t["title"], "labels": labels, "body": "\n\n".join(out)}


def wanted(R, goals, commit):
    """The issues that should be open: mark -> {title, labels, body}."""
    specs = [goal_spec(R, g, commit) for g in goals] + [task_spec(R, t) for t in R.tasks.values() if R.task_ready(t)]
    return {s["mark"]: s for s in specs}


def mark_of(body):
    if m := GOAL.search(body or ""):
        return "goal", m[1]
    if m := TASK.search(body or ""):
        return "task", m[1]
    return None


def settled(text):
    """An issue body without what changes with every commit (link and line)."""
    text = re.sub(r"\]\(https://github\.com/[^)]*#L\d+\)", "]", (text or "").replace("\r\n", "\n"))
    return re.sub(r"(\*\*Where:\*\* \[[^\]:]+):\d+\]", r"\1]", text).strip()


def label_changes(want, have):
    """(labels to add, labels to remove) for an issue that exists."""
    managed = {l for l in have if MANAGED.fullmatch(l)}
    return sorted(want - have), sorted(managed - want)


def plan(specs, issues, since):
    """What to do, as a list of (action, spec or None, issue or None). issues: all issues with a mark, open and
    closed; since: the date of the commit."""
    out, by_mark = [], {}
    for i in sorted(issues, key=lambda i: (i["state"] == "OPEN", i["number"])):
        if mark := mark_of(i["body"]):
            by_mark[mark] = i  # an open issue wins, then the newest
    for mark, spec in specs.items():
        i = by_mark.get(mark)
        if i is None:
            out.append(("create", spec, None))
        elif i["state"] == "OPEN":
            add, remove = label_changes(spec["labels"], {l["name"] for l in i["labels"]})
            if add or remove or i["title"] != spec["title"] or settled(i["body"]) != settled(spec["body"]):
                out.append(("update", spec, i))
        elif i["closedAt"] <= since:
            out.append(("reopen", spec, i))
    for mark, i in by_mark.items():
        if i["state"] == "OPEN" and mark not in specs:
            out.append(("close", None, i))
    return out


def run(R, step, commit):
    action, spec, i = step
    n = str(i["number"]) if i else None
    if action == "create":
        first = [] if spec["labels"] & {"reserved", "shared"} else ["available"]
        gh("issue", "create", "--repo", REPO, "--title", spec["title"],
           "--label", ",".join(sorted(spec["labels"]) + first), "--body-file", "-", stdin=spec["body"])
        time.sleep(2)  # GitHub limits how fast issues may be created
    elif action in ("update", "reopen"):
        if action == "reopen":
            gh("issue", "reopen", n, "--repo", REPO, "--comment", f"This is still open on main (as of {commit}).")
        add, remove = label_changes(spec["labels"], {l["name"] for l in i["labels"]})
        gh("issue", "edit", n, "--repo", REPO, "--title", spec["title"], "--body-file", "-",
           *(["--add-label", ",".join(add)] if add else []), *(["--remove-label", ",".join(remove)] if remove else []),
           stdin=spec["body"])
        time.sleep(1)
    elif action == "close":
        kind, name = mark_of(i["body"])
        waits = kind == "task" and name in R.tasks and R.task_open(R.tasks[name])
        why = (f"`{name}` no longer uses `sorry` on main" if kind == "goal"
               else "It waits for another task now" if waits else "This task is done on main")
        gh("issue", "close", n, "--repo", REPO, "--comment", f"{why} (as of {commit}). Closing.")


def main(argv):
    dry = "--dry-run" in argv
    path, commit = [a for a in argv if a != "--dry-run"]
    R = roadmap.load()
    with open(path, encoding="utf-8") as f:
        specs = wanted(R, json.load(f), commit)
    if dry and os.environ.get("NO_GITHUB"):
        issues, since = [], ""
    else:
        # Not `gh issue list`: with a label it searches, and a search returns 1,000 issues at most.
        issues = [{**i, "state": i["state"].upper(), "closedAt": i["closed_at"]}
                  for i in lines(f"repos/{REPO}/issues?labels=task&state=all&per_page=100") if "pull_request" not in i]
        since = gh("api", f"repos/{REPO}/commits/{commit}", "--jq", ".commit.committer.date").strip()
    status = 0
    for step in plan(specs, issues, since):
        action, spec, i = step
        print(f"{action} {'#' + str(i['number']) if i else ''} {spec['title'] if spec else i['title']}"
              + (f"  {sorted(spec['labels'])}" if dry and spec else ""))
        if not dry:
            try:
                run(R, step, commit)
            except RuntimeError as e:  # keep going for the others
                print(e, file=sys.stderr)
                status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
