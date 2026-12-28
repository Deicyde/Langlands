#!/usr/bin/env python3
"""Merge the pull requests that are ready (run by maintenance.yml).

    scripts/merge_ready.py [--dry-run]

A pull request is ready when it is not a draft, has no conflict, and `quick`, `build` and `review` pass for
its head commit. `review` decides who may merge what (scripts/review_gate.py).

Two pull requests can each be fine and break main together. So nothing merges unless CI has passed on
the current head of main, and then either one pull request merges, or several at once if CI found that
each of them only adds proofs (`proof-only`). If CI on main fails, an issue with the label `main-broken`
says so, and a maintainer merges the repair by hand.

Merges made with the token of a workflow start no workflows, so this script starts CI on main itself.
Pull requests that change .github/workflows need a maintainer: that token may not merge them.
"""
import json
import sys

from common import REPO, gh, lines

BATCH = 5
CHECKS = ("quick", "build")


def checks_of(sha):
    """name -> conclusion of the newest run of each check of GitHub Actions (None while it runs)."""
    runs = json.loads(gh("api", f"repos/{REPO}/commits/{sha}/check-runs?per_page=100"))["check_runs"]
    return {r["name"]: r["conclusion"] for r in sorted(runs, key=lambda r: r["id"])
            if r["app"]["slug"] == "github-actions"}


def review_of(sha):
    """The state of the `review` status, if the workflows' bot set it."""
    for s in json.loads(gh("api", f"repos/{REPO}/commits/{sha}/status"))["statuses"]:
        if s["context"] == "review":
            return s["state"] if s["creator"]["login"] == "github-actions[bot]" else "set by somebody else"
    return None


def main_state(checks):
    """'ok', 'running', 'failed' or 'missing', from the checks of main's head."""
    if any(checks.get(c, "missing") == "missing" for c in CHECKS):
        return "missing" if not checks else "running"
    values = [checks[c] for c in CHECKS]
    return "running" if None in values else "ok" if all(v == "success" for v in values) else "failed"


def ready(pr, checks, review):
    """Why a pull request can't merge now, or None. pr: as in the REST API, with `mergeable`."""
    if pr["draft"]:
        return "draft"
    for c in CHECKS:
        if checks.get(c) != "success":
            return f"`{c}` has not passed"
    if review != "success":
        return "`review` has not passed"
    if pr["mergeable"] is False:
        return "conflicts with main"
    return None if pr["mergeable"] else "GitHub is still checking for conflicts"


def choose(candidates):
    """Which of the ready pull requests, [(number, proof-only?)] oldest first, merge now."""
    proofs = [n for n, free in candidates if free]
    return proofs[:BATCH] or [n for n, _ in candidates[:1]]


def report_broken(sha):
    title = "CI fails on main"
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "main-broken", "--state", "open", "--json", "number"))
    if not issues:
        gh("issue", "create", "--repo", REPO, "--title", title, "--label", "main-broken,infra", "--body",
           f"CI failed on main at {sha}. Nothing merges automatically until it passes again. A maintainer can merge "
           "the repair by hand. This issue closes by itself.")


def close_broken():
    for i in json.loads(gh("issue", "list", "--repo", REPO, "--label", "main-broken", "--state", "open", "--json", "number")):
        gh("issue", "close", str(i["number"]), "--repo", REPO, "--comment", "CI passes on main again.")


def start_ci():
    gh("workflow", "run", "ci.yml", "--repo", REPO, "--ref", "main")


def main(argv):
    dry = "--dry-run" in argv
    sha = gh("api", f"repos/{REPO}/commits/main", "--jq", ".sha").strip()
    state = main_state(checks_of(sha))
    print(f"main {sha[:8]}: {state}")
    if state == "missing" and not dry:
        start_ci()
    if state == "failed" and not dry:
        report_broken(sha)
    if state != "ok":
        return 0
    if not dry:
        close_broken()
    candidates, heads = [], {}
    for p in sorted(lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"), key=lambda p: p["number"]):
        if p["draft"]:
            continue
        head = p["head"]["sha"]
        checks = checks_of(head)
        pr = json.loads(gh("api", f"repos/{REPO}/pulls/{p['number']}"))
        why = ready(pr, checks, review_of(head))
        print(f"#{p['number']}: {why or 'ready'}")
        if not why:
            candidates.append((p["number"], checks.get("proof-only") == "success"))
            heads[p["number"]] = head
    merged = 0
    for n in choose(candidates):
        if dry:
            print(f"would merge #{n}")
            continue
        try:
            gh("pr", "merge", str(n), "--repo", REPO, "--squash", "--match-head-commit", heads[n])
            print(f"merged #{n}")
            merged += 1
        except RuntimeError as e:
            print(f"#{n}: {e}", file=sys.stderr)
    if merged:
        start_ci()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
