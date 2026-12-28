#!/usr/bin/env python3
"""List the pull requests you could review now, oldest first. Read-only; see REVIEWING.md.

    python3 scripts/review_queue.py

A pull request is listed when it is open and not a draft, somebody else wrote it, its `build` check
passed, its `review` status is still open, no other trusted reviewer posted a "reviewing" marker for its
head in the last 2 hours, and you have not posted a verdict for its head.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import datetime as dt
import json
import re

from common import REPO, gh, lines, now, time_of
from contributors import is_trusted
from review_gate import MARK as VERDICT

REVIEWING = re.compile(r"<!--\s*ff-reviewing:v1\s*(\{.*?\})\s*-->", re.S)
HOLD = dt.timedelta(hours=2)


def heads(regex, body):
    out = []
    for m in regex.finditer(body or ""):
        try:
            out.append(json.loads(m.group(1)).get("head"))
        except json.JSONDecodeError:
            pass
    return out


def taken(comments, head, me, author, when):
    """Has somebody else announced a review of this commit, or have I given a verdict on it?"""
    for c in comments:
        who = c["user"]["login"].lower()
        if who == me and head in heads(VERDICT, c["body"]):
            return True
        if who not in (me, author) and when - time_of(c["created_at"]) < HOLD \
                and head in heads(REVIEWING, c["body"]) and is_trusted(who):
            return True
    return False


def main():
    me = gh("api", "user", "--jq", ".login").strip().lower()
    if not is_trusted(me):
        print("Only people on the list of trusted contributors review. Go on with your own tasks.")
        return
    when, found = now(), False
    for pr in sorted(lines(f"repos/{REPO}/pulls?state=open&base=main&per_page=100"), key=lambda p: p["created_at"]):
        author, head = pr["user"]["login"].lower(), pr["head"]["sha"]
        if pr["draft"] or author == me:
            continue
        runs = json.loads(gh("api", f"repos/{REPO}/commits/{head}/check-runs?per_page=100"))
        if not any(r["name"] == "build" and r["conclusion"] == "success" for r in runs["check_runs"]):
            continue
        status = json.loads(gh("api", f"repos/{REPO}/commits/{head}/status"))
        review = next((s for s in status["statuses"] if s["context"] == "review"), None)
        if review and (review["state"] != "pending" or (review["description"] or "").startswith("needs a code owner")):
            continue
        if not taken(lines(f"repos/{REPO}/issues/{pr['number']}/comments?per_page=100"), head, me, author, when):
            print(f"#{pr['number']}\t{pr['user']['login']}\t{pr['title']}\t{pr['html_url']}")
            found = True
    if not found:
        print("No pull request waits for your review.")


if __name__ == "__main__":
    main()
