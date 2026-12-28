#!/usr/bin/env python3
"""Turn reviewers' verdict comments into the required `review` status.

    scripts/review_gate.py            # every open pull request
    scripts/review_gate.py 12 15      # these pull requests
    scripts/review_gate.py --check 12 # print the result for pull request 12; post nothing

See REVIEWING.md for the verdict format. A pull request passes when, for its current head commit:
  * at least one trusted reviewer other than its author approves, with every rubric green or n/a; or its
    author is trusted and CI's `proof-only` check succeeded (scripts/classify_pr.py): no existing
    statement or definition changed and no open goal was added; or its author is a code owner and it
    changes no Lean file, such as documentation, scripts and CI;
  * no trusted reviewer other than its author has a newer `request_changes` or `block` verdict; and
  * if it touches a path in .github/CODEOWNERS, a code owner is its author or has approved that head with
    a GitHub review (a verdict comment is not enough).
Only each reviewer's latest verdict counts; a GitHub review (Approve / Request changes) counts as a
verdict. Trusted means a maintainer or a login in the list that scripts/contributors.py reads.
A new commit needs a new review, unless it leaves the pull request's own change against main as it was,
as a merge of main does: then the earlier verdicts still count (`change`).

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import json
import re
import sys

from common import REPO, gh, lines
from contributors import is_trusted, owner_rules, owners, owners_of

CONTEXT = "review"
RUBRICS = ["faithfulness", "integrity", "reuse", "proofs", "style", "scope"]
MARK = re.compile(r"<!--\s*ff-review:v1\s*(\{.*?\})\s*-->", re.S)
# What a pull request may change to count as proof-only (scripts/classify_pr.py, which also sees to it that only
# the status of a task changes).
FREE = re.compile(r"Functoriality(/[\w/]+)?\.lean|roadmap/(notes|tasks)/[\w-]+\.md")


def changed_files(number):
    out = set()
    for f in lines(f"repos/{REPO}/pulls/{number}/files?per_page=100"):
        out |= {f["filename"], f.get("previous_filename") or f["filename"]}
    return out


def proof_only(head, files, rules):
    """The check run in which CI found that the pull request needs no review, or None. The file check
    here is what makes that check trustworthy: a pull request that edits CI or the scripts never
    qualifies."""
    if not files or not all(FREE.fullmatch(f) and owners_of(f, rules) is None for f in files):
        return None
    runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?check_name=proof-only"
                                "&per_page=100"))["check_runs"]
    runs = sorted((r for r in runs if r["app"]["slug"] == "github-actions"), key=lambda r: r["id"])
    return runs[-1]["html_url"] if runs and runs[-1]["conclusion"] == "success" else None


def upkeep(author, files):
    """A maintainer's change of documentation, the roadmap, scripts or CI needs no review."""
    return bool(files) and author.lower() in owners() and not any(f.endswith(".lean") for f in files)


def by_hand(files):
    """Does a maintainer have to merge this by hand? The token of a workflow may not change workflows."""
    return any(f.startswith(".github/workflows/") for f in files)


def change(diff):
    """What a diff changes, without what a merge of main can shift: line numbers, blob names, and the
    import lines around a change. Two commits with the same `change` need one review."""
    out, hunk, blobs = [], None, ""

    def close():
        if hunk is None:
            return
        body = hunk[1:]
        edits = [l for l in body if l[:1] in "+-"]
        if all(re.match(r"[+-](public )?import ", l) for l in edits):
            out.extend(sorted(edits))  # other pull requests add imports at the same place
        else:
            out.extend([hunk[0], *(l for l in body if not re.match(r" (public )?import ", l))])

    for line in diff.removesuffix("\n").split("\n"):  # splitlines() would also break lines at a form feed
        if line.startswith("diff --git "):
            close()
            hunk = None
            out.append(line)
        elif m := re.match(r"@@ -\S+ \+\S+ @@(.*)", line):
            close()
            hunk = ["@@" + ("" if re.match(r" (public )?import ", m[1]) else m[1])]
        elif hunk is not None:
            hunk.append(line)
        elif line.startswith("index "):
            blobs = line
        else:
            out.append(line)
            if line.startswith("Binary files "):
                out.append(blobs)  # the diff doesn't show what changed
    close()
    return out


_change = {}


def change_at(commit):
    """The `change` of a commit against its merge base with main, or None if GitHub doesn't give it."""
    if commit not in _change:
        out = None
        if re.fullmatch(r"[0-9a-f]{40}", commit or ""):
            try:
                out = gh("api", "-H", "Accept: application/vnd.github.diff",
                         f"repos/{REPO}/compare/main...{commit}")
            except RuntimeError:
                pass
        _change[commit] = change(out) if out else None
    return _change[commit]


def same_change(commit, head):
    """Does a verdict on `commit` still hold for `head`?"""
    return commit == head or (change_at(commit) is not None and change_at(commit) == change_at(head))


def verdicts(comments, head, author, reviews):
    """Latest valid verdict for `head` per eligible reviewer: login -> (verdict, url). A verdict on an
    earlier commit counts if the change is still the same (`same_change`); an approval of an earlier
    commit doesn't if somebody has requested changes since, on whatever commit."""
    events = []
    for r in reviews:
        verdict = {"APPROVED": "approve", "CHANGES_REQUESTED": "request_changes"}.get(r["state"])
        if verdict and r.get("user"):
            events.append((r["submitted_at"], r["user"]["login"], verdict, r["html_url"], r.get("commit_id")))
    for c in comments:
        for m in MARK.finditer(c.get("body") or ""):
            try:
                v = json.loads(m.group(1))
            except json.JSONDecodeError:
                continue
            verdict, rubrics = v.get("verdict"), v.get("rubrics") or {}
            if verdict not in ("approve", "request_changes", "block"):
                continue
            if verdict == "approve" and not all(rubrics.get(k) in ("green", "na") for k in RUBRICS):
                continue
            events.append((c["updated_at"], c["user"]["login"], verdict, c["html_url"], v.get("head")))
    events = [e for e in sorted(events, key=lambda e: e[0]) if e[1].lower() != author.lower() and is_trusted(e[1])]
    objection = max((when for when, _, verdict, _, _ in events if verdict != "approve"), default="")
    latest = {}
    for when, login, verdict, url, commit in events:
        if verdict == "approve" and commit != head and when <= objection:
            continue
        if same_change(commit, head):
            latest[login.lower()] = (verdict, url)
    return latest


def gate(number):
    """(pull request, state, description, url) for the `review` status of a pull request."""
    pr = json.loads(gh("api", f"repos/{REPO}/pulls/{number}"))
    head, author = pr["head"]["sha"], pr["user"]["login"]
    if pr.get("changed_files", 0) >= 3000:  # GitHub lists no more, so a protected file could be missing
        return pr, "failure", "too many files: please split this pull request", pr["html_url"]
    reviews = lines(f"repos/{REPO}/pulls/{number}/reviews?per_page=100")
    latest = verdicts(lines(f"repos/{REPO}/issues/{number}/comments?per_page=100"), head, author, reviews)
    by = {k: [(u, url) for u, (v, url) in latest.items() if v == k] for k in ("block", "request_changes", "approve")}
    for k, text in (("block", "blocked by"), ("request_changes", "changes requested by")):
        if by[k]:
            return pr, "failure", f"{text} {', '.join(u for u, _ in by[k])}", by[k][0][1]
    files, rules = changed_files(number), owner_rules()
    own = {r["user"]["login"].lower() for r in reviews
           if r["state"] == "APPROVED" and r.get("commit_id") == head and r.get("user")}
    for f in sorted(files):
        who = owners_of(f, rules)
        if who and author.lower() not in who and not who & own:
            first = "needs" if by["approve"] else "awaiting a review, then"
            return pr, "pending", f"{first} a code owner's approval ({f})", pr["html_url"]
    note = "; a maintainer has to merge it by hand" if by_hand(files) else ""
    if by["approve"]:
        return pr, "success", f"approved by {', '.join(u for u, _ in by['approve'])}{note}", by["approve"][0][1]
    url = proof_only(head, files, rules)
    if url and is_trusted(author):
        return pr, "success", "no review needed: CI verified that it only adds proved results", url
    if upkeep(author, files):
        return pr, "success", f"no review needed: a maintainer's change without Lean files{note}", pr["html_url"]
    why = "it only adds proofs, but its author is not on the list yet" if url else "see REVIEWING.md"
    return pr, "pending", f"awaiting a review ({why})", pr["html_url"]


def post(pr, state, desc, url):
    head = pr["head"]["sha"]
    for s in json.loads(gh("api", f"repos/{REPO}/commits/{head}/status")).get("statuses", []):
        if s["context"] == CONTEXT:
            if s["state"] == state and s["description"] == desc[:140]:
                return
            break
    gh("api", "-X", "POST", f"repos/{REPO}/statuses/{head}", "-f", f"state={state}",
       "-f", f"context={CONTEXT}", "-f", f"description={desc[:140]}", "-f", f"target_url={url}")
    print(f"#{pr['number']} {head[:8]}: {state} ({desc})")


def main(argv):
    if argv[:1] == ["--check"]:
        _, state, desc, _ = gate(int(argv[1]))
        print(f"#{argv[1]}: {state} ({desc})")
        return 0 if state == "success" else 1
    # Each pull request costs about five of the 5,000 requests per hour, so drafts have to wait until they are ready.
    numbers = [int(a) for a in argv] or [
        p["number"] for p in lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100") if not p["draft"]]
    status = 0
    for n in numbers:
        try:
            pr, state, desc, url = gate(n)
            if pr["state"] == "open":
                post(pr, state, desc, url)
        except Exception as e:  # keep going for the other pull requests
            print(f"#{n}: {e}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
