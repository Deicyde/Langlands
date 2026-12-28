#!/usr/bin/env python3
"""Merge the pull requests that are ready (run by maintenance.yml).

    scripts/merge_ready.py [--dry-run]

A pull request is ready when it is not a draft, has no conflict, and `quick`, `build` and `review` pass for
its head commit. `review` decides who may merge what (scripts/review_gate.py).

Two pull requests can each be fine and break main together. So nothing merges unless CI has passed on
the current head of main, and then either one pull request merges, or several at once if CI found that
each of them only adds proofs (`proof-only`). If GitHub refuses one, the next one gets its turn. If CI on
main fails twice, an issue with the label `main-broken` says so, and a maintainer merges the repair by hand.

Merges made with the token of a workflow start no workflows and close no issues, so this script starts CI on main and
closes the issues that a merged pull request names (`closes #N`).
Pull requests that change .github/workflows are left to a maintainer: that token may not merge them.
"""
import json
import sys

from common import REPO, gh, lines
from review_gate import by_hand, changed_files

BATCH = 5
CHECKS = ("quick", "build")


def checks_of(sha):
    """name -> conclusion of the newest run of each check of GitHub Actions (None while it runs)."""
    runs = lines(f"repos/{REPO}/commits/{sha}/check-runs?per_page=100", ".check_runs[]")
    return {r["name"]: r["conclusion"] for r in sorted(runs, key=lambda r: r["id"])
            if r["app"]["slug"] == "github-actions"}


def review_of(sha):
    """The state of the `review` status, if the workflows' bot set it."""
    # The newest one comes first. The summary at `/status` would not say who set it.
    for s in json.loads(gh("api", f"repos/{REPO}/commits/{sha}/statuses?per_page=100")):
        if s["context"] == "review":
            by = (s["creator"] or {}).get("login")
            return s["state"] if by == "github-actions[bot]" else "set by somebody else"
    return None


def main_state(checks):
    """'ok', 'running', 'failed' or 'missing', from the checks of main's head. The jobs of other workflows, such as
    the one that runs this script, are checks of that commit too; they say nothing about CI."""
    found = [checks[c] for c in CHECKS if c in checks]
    if not found:
        return "missing"
    if len(found) < len(CHECKS) or None in found:
        return "running"
    return "ok" if all(v == "success" for v in found) else "failed"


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


def merge_next(candidates, merge):
    """Merge some of the ready pull requests, [(number, proof-only?)] oldest first. The oldest one decides whether
    this is up to BATCH that only add proofs, or one other. `merge(number)` says whether GitHub accepted it.
    Returns the merged ones."""
    order = [(True, BATCH), (False, 1)]
    if candidates and not candidates[0][1]:
        order.reverse()
    for proofs, most in order:
        merged = []
        for n, free in candidates:
            if free == proofs and len(merged) < most and merge(n):
                merged.append(n)
        if merged:
            return merged
    return []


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


def close_issues(n):
    """Close the issues of this repository that the merged pull request `n` names with `closes #N`."""
    pr = json.loads(gh("pr", "view", str(n), "--repo", REPO, "--json", "closingIssuesReferences"))
    for i in pr["closingIssuesReferences"]:
        if i["url"].startswith(f"https://github.com/{REPO}/issues/"):
            gh("issue", "close", str(i["number"]), "--repo", REPO, "--comment", f"Closed by #{n}.")


def start_ci():
    gh("workflow", "run", "ci.yml", "--repo", REPO, "--ref", "main")


def second_chance(sha):
    """CI failed on this commit of main. A download or a runner may be the reason, so it runs once more. False if it
    has done so already."""
    runs = lines(f"repos/{REPO}/actions/workflows/ci.yml/runs?head_sha={sha}&per_page=100", ".workflow_runs[]")
    runs = [r for r in runs if r["event"] != "pull_request"]
    if len(runs) < 2:
        start_ci()
        return True
    return any(r["status"] != "completed" for r in runs)


def main(argv):
    dry = "--dry-run" in argv
    sha = gh("api", f"repos/{REPO}/commits/main", "--jq", ".sha").strip()
    state = main_state(checks_of(sha))
    print(f"main {sha[:8]}: {state}")
    if state == "missing" and not dry:
        start_ci()
    if state == "failed" and not dry and not second_chance(sha):
        report_broken(sha)
    if state != "ok":
        return 0
    if not dry:
        close_broken()
    candidates, heads, status = [], {}, 0
    for p in sorted(lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"), key=lambda p: p["number"]):
        if p["draft"]:
            continue
        head = p["head"]["sha"]
        try:
            checks = checks_of(head)
            why = ready(json.loads(gh("api", f"repos/{REPO}/pulls/{p['number']}")), checks, review_of(head))
            if not why and by_hand(changed_files(p["number"])):
                why = "ready, but a maintainer has to merge it by hand, because it changes a workflow"
        except Exception as e:  # keep going for the others
            print(f"#{p['number']}: {e!r}", file=sys.stderr)
            status = 1
            continue
        print(f"#{p['number']}: {why or 'ready'}")
        if not why:
            candidates.append((p["number"], checks.get("proof-only") == "success"))
            heads[p["number"]] = head

    def merge(n):
        if not dry:
            try:
                gh("pr", "merge", str(n), "--repo", REPO, "--squash", "--match-head-commit", heads[n])
            except RuntimeError as e:
                print(f"#{n}: {e}", file=sys.stderr)
                return False
            try:
                close_issues(n)
            except Exception as e:  # the pull request is merged all the same
                print(f"#{n}: {e!r}", file=sys.stderr)
        print(f"{'would merge' if dry else 'merged'} #{n}")
        return True

    if merge_next(candidates, merge) and not dry:
        start_ci()
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
