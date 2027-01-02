#!/usr/bin/env python3
"""Build the dashboard that GitHub Pages serves (.github/workflows/dashboard.yml).

    python3 scripts/dashboard/build.py OUT_DIR               # collect, then write the site
    python3 scripts/dashboard/build.py OUT_DIR --v4          # select the v4 proposal
    python3 scripts/dashboard/build.py OUT_DIR --offline     # without GitHub: roadmap and Lean only
    python3 scripts/dashboard/build.py OUT_DIR --data FILE   # write the page from a saved data.json

Reads the roadmap, the results of scripts/check.sh in .lake/check (CI fetches those of main), and GitHub
with `gh`. Writes OUT_DIR/index.html, one page without external files, and OUT_DIR/data.json.
"""
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import roadmap
from common import GOAL, REPO, ROOT, TASK, gh, lines, now

GH = f"https://github.com/{REPO}"
PAGE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "page.html")
REPORTS = ("main-broken", "statement", "math-issue", "question", "infra")


def first_sentence(text, limit=240):
    """The first sentence of a docstring or a Markdown text, without markup."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", " ".join((text or "").split()))
    text = re.sub(r"\*\*Standard result\.\*\* *", "", text)
    text = re.sub(r"[*`]", "", text)
    m = re.match(r".+?[.!?](?= [A-Z`(]|$)", text)
    out = m[0] if m else text
    return out if len(out) <= limit else out[:limit].rsplit(" ", 1)[0] + " …"


def read(path, default):
    path = os.path.join(ROOT, path)
    if not os.path.exists(path):
        return default
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def git(*args):
    r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else ""


# -- the repository -------------------------------------------------------------------------------

def collect_roadmap(R):
    ids = list(R.theorems)
    number = {i: n for n, i in enumerate(ids)}
    pieces = {}
    for p in R.pieces.values():
        pieces.setdefault(p["theorem"], []).append({"text": p["text"], "lean": p["lean"]})
    theorems = [{"id": i, "page": t["page"], "title": t["title"], "summary": t["summary"], "area": t["area"],
                 "kind": t["kind"], "distance": t["distance"], "milestone": t["milestone"],
                 "cites": [number[c] for c in t["cites"]], "needs": t["needs"], "sources": t["sources"],
                 "lean": t["lean"], "state": R.state(i), "pieces": pieces.get(i, [])}
                for i, t in R.theorems.items()]
    if R.v4:
        for t in theorems:
            i = t["id"]
            d = R.dependencies[i]
            t.update(label=R.theorems[i]["label"], audit=d, inputs=[number[j] for j in R.inputs(i)])
    cases = []
    for c in R.cases.values():
        need = R.closure(c["roots"])
        cases.append({"id": c["id"], "title": c["title"], "cells": c["cells"], "roots": c["roots"],
                      "milestone": c["milestone"], "need": sorted(number[i] for i in need), "share": c["share"]})
    milestones = [{"id": m["id"], "title": m["title"], "text": m["text"], "roots": m["roots"],
                   "theorems": [number[i] for i, t in R.theorems.items() if t["milestone"] == m["id"]],
                   "share": m["share"]} for m in R.milestones.values()]
    used = {}
    for t in R.theorems.values():
        for s in t["sources"]:
            used[s] = used.get(s, 0) + 1
    sources = [{"ref": s["ref"], "key": s.get("key"), "authors": s["authors"], "title": s["title"], "year": s["year"], "url": s["url"],
                "used": used.get(s["ref"], 0), "results": len(s["results"]),
                "checked": sum(bool(r.get("checked")) for r in s["results"]),
                "unsure": sum(not r["sure"] and not r.get("checked") for r in s["results"])} for s in R.sources.values()]
    return {"theorems": theorems, "cases": cases, "rows": R.table["rows"], "columns": R.table["columns"],
            "milestones": milestones, "areas": list(R.areas.values()), "concepts": list(R.concepts.values()),
            "sources": sources, "upstream": read("roadmap/upstream.json", {})}


def collect_work(R, sorries):
    """Open goals and task files, as one list."""
    work = []
    for g in sorries:
        info = R.goals.get(g["name"], {})
        work.append({"key": f"goal {g['name']}", "title": "Prove " + g["name"].removeprefix("Functoriality."),
                     "text": first_sentence(g["doc"]), "kind": "proof", "area": info.get("area", ""),
                     "milestone": info.get("milestone", ""), "level": info.get("level", "standard"),
                     "theorems": info.get("theorems", []), "url": f"{GH}/blob/main/{g['file']}#L{g['line']}",
                     "file": f"{g['file']}:{g['line']}", "standard": "**Standard result.**" in g["doc"],
                     "needed": g.get("needed", False), "issue": 0, "by": "", "waits": [],
                     "state": "reserved" if info.get("reserved") or g["kind"] != "theorem" else "available"})
    for t in R.tasks.values():
        if not R.task_open(t):
            continue
        waits = [R.tasks[n]["title"] for n in t["needs"] if n in R.tasks and R.task_open(R.tasks[n])]
        work.append({"key": f"task {t['id']}", "title": t["title"], "text": first_sentence(t["body"].split("\n\n", 1)[-1] if R.v4 else t["body"]), "kind": t["kind"],
                     "area": t["area"], "milestone": t["milestone"], "level": t["level"], "theorems": t["theorems"],
                     "url": f"{GH}/blob/main/{t['file']}", "file": "", "standard": "**Standard result.**" in t["body"],
                     "needed": False, "issue": 0, "by": "", "waits": waits,
                     "state": "waiting" if waits else "shared" if t.get("shared") else "available"})
    return work


# -- GitHub ---------------------------------------------------------------------------------------

def collect_issues(work):
    """Put the number and the holder of each task's issue into `work`; return the open reports."""
    by_key = {w["key"]: w for w in work}
    reports = []
    for i in lines(f"repos/{REPO}/issues?state=open&per_page=100"):
        if "pull_request" in i:
            continue
        labels = [l["name"] for l in i["labels"]]
        body = i["body"] or ""
        mark = (m := GOAL.search(body)) and f"goal {m[1]}" or (m := TASK.search(body)) and f"task {m[1]}"
        w = by_key.get(mark) if "task" in labels else None
        if w:
            holder = next((l[3:] for l in labels if l.startswith("by:")), "")
            w.update(issue=i["number"], url=i["html_url"], by=holder, since=i["updated_at"] if holder else "")
            if holder:
                w["state"] = "claimed"
        elif "task" not in labels:
            kind = next((l for l in REPORTS if l in labels), "")
            reports.append({"number": i["number"], "title": i["title"], "url": i["html_url"], "kind": kind,
                            "by": i["user"]["login"], "date": i["created_at"]})
    return reports


def collect_pulls(v4=False):
    out, merged = [], []
    # GitHub holds CI back on the first pull request of a new contributor.
    held = {r["head_sha"] for r in json.loads(gh(
        "api", f"repos/{REPO}/actions/runs?status=action_required&per_page=100"))["workflow_runs"]}
    for p in lines(f"repos/{REPO}/pulls?state=open&per_page=100"):
        head = p["head"]["sha"]
        runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?per_page=100"))["check_runs"]
        checks = {r["name"]: r["conclusion"] or "running" for r in sorted(runs, key=lambda r: r["id"])}
        states = json.loads(gh("api", f"repos/{REPO}/commits/{head}/status"))["statuses"]
        review = next((s for s in states if s["context"] == "review"), None)
        if head in held and "quick" not in checks:
            state = "a maintainer has to start CI"
        elif p["draft"]:
            state = "draft"
        elif "failure" in (checks.get("quick"), checks.get("build")):
            state = "CI failed"
        elif checks.get("build") != "success":
            state = "CI running"
        elif review and review["state"] == "success":
            state = "ready to merge"
        elif review and review["state"] == "failure":
            state = "changes requested"
        else:
            state = "waits for a review"
        out.append({"number": p["number"], "title": p["title"], "url": p["html_url"], "by": p["user"]["login"],
                    "date": p["updated_at"], "state": state})
        if v4:
            # Mentions suggest related work, not ownership or closure.
            text = p["title"] + " " + (p.get("body") or "")
            out[-1]["refs"] = sorted({int(n) for n in re.findall(r"(?<![\w/])#(\d+)\b", text)})
    closed = json.loads(gh("api", f"repos/{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=100"))
    for p in closed:
        if p["merged_at"]:
            merged.append({"number": p["number"], "title": p["title"], "url": p["html_url"], "by": p["user"]["login"],
                           "date": p["merged_at"]})
    return out, sorted(merged, key=lambda p: p["date"], reverse=True)


def collect_ci():
    runs = json.loads(gh("api", f"repos/{REPO}/actions/workflows/ci.yml/runs?branch=main&per_page=10"))["workflow_runs"]
    runs = [r for r in runs if r["event"] != "pull_request" and r["conclusion"] not in ("cancelled", "skipped")]
    done = next((r for r in runs if r["conclusion"]), None)
    return {"state": done["conclusion"] if done else "", "url": done["html_url"] if done else "",
            "running": bool(runs and not runs[0]["conclusion"])}


def collect(offline, v4=False):
    R = roadmap.load(v4=v4)
    sorries = read(".lake/check/sorries.json", [])
    decls = [d["state"] for d in (R.decls or {}).values()]
    data = {"repo": REPO, "url": GH, "generated": now().strftime("%Y-%m-%dT%H:%M:%SZ"), "commit": git("rev-parse", "HEAD"),
            "decls": {s: decls.count(s) for s in ("done", "reduced", "open")},
            "history": read(".lake/check/history.json", []), "github": not offline,
            "reports": [], "pulls": [], "merged": [], "ci": {"state": "", "url": "", "running": False}}
    if v4:
        data.update(v4=True, hasDecls=R.decls is not None, dispatch=R.table["dispatch"], history=[], hasGoals=os.path.exists(os.path.join(ROOT, ".lake/check/sorries.json")))
    data.update(collect_roadmap(R))
    data["work"] = collect_work(R, sorries)
    if not offline:
        data["reports"] = collect_issues(data["work"])
        data["pulls"], data["merged"] = collect_pulls(v4)
        if v4:
            for w in data["work"]:
                w["related"] = [p for p in data["pulls"] if w["issue"] in p["refs"]]
        data["ci"] = collect_ci()
    return data


def main(argv):
    out = argv[0]
    if "--data" in argv:
        with open(argv[argv.index("--data") + 1], encoding="utf-8") as f:
            data = json.load(f)
    else:
        data = collect("--offline" in argv, "--v4" in argv)
    os.makedirs(out, exist_ok=True)
    text = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    with open(os.path.join(out, "data.json"), "w", encoding="utf-8") as f:
        f.write(text)
    with open(PAGE, encoding="utf-8") as f:
        page = f.read()
    # Inside <script type="application/json"> only `<` can do harm.
    page = page.replace("/*DATA*/", text.replace("<", "\\u003c"))
    with open(os.path.join(out, "index.html"), "w", encoding="utf-8") as f:
        f.write(page)
    print(f"{out}/index.html: {len(page) // 1024} KB, {len(data['work'])} tasks, {len(data['pulls'])} open pull requests")


if __name__ == "__main__":
    main(sys.argv[1:])
