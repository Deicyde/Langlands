#!/usr/bin/env python3
"""Keep the claims on task issues in line with the open pull requests (run by maintenance.yml).

A task that nobody holds is claimed for the author of an active pull request that says `closes #N`, so
that nobody else starts on it.

A claim lapses 3 days after it was made unless an open pull request by the claimant mentions the issue. The pull
request keeps it for 7 days after its last update.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import collections
import datetime as dt
import json
import re
import sys

import claim
import contributors
from common import REPO, gh, now, time_of

ACTIVE_HOURS = 168
CLOSES = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?):?\s+#(\d+)\b", re.I)


def mentions(pr, n):
    text = f"{pr['title']}\n{pr['body'] or ''}"
    return re.search(rf"(?:(?<![\w/])#|/issues/){n}\b", text) is not None


def active(pr, when):
    return when - time_of(pr["updatedAt"]) <= dt.timedelta(hours=ACTIVE_HOURS)


def stale(n, login, claimed_at, prs, when):
    """Why the claim lapsed, or None. claimed_at() is only called if needed."""
    mine = [p for p in prs if p["author"]["login"].lower() == login.lower() and mentions(p, n)]
    if mine:
        if any(active(p, when) for p in mine):
            return None
        return "its pull request has had no activity for too long"
    if when - claimed_at() > dt.timedelta(hours=claim.CLAIM_HOURS):
        return f"no open pull request by {login} mentioned #{n} within {claim.CLAIM_HOURS // 24} days"
    return None


def unclaimed(prs, tasks, trusted, when):
    """[(task, login)] for tasks that an active pull request closes and nobody holds. People who are not on the
    list of trusted contributors get no more than claim.MAX_NEW, as with /claim."""
    out = {}
    held = collections.Counter(h for t in tasks.values() for h in t["holders"])
    for p in sorted(prs, key=lambda p: p["number"]):
        # Otherwise every maintenance run would claim and release the same task.
        if not active(p, when):
            continue
        login = p["author"]["login"].lower()
        for n in map(int, CLOSES.findall(p["body"] or "")):
            t = tasks.get(n)
            if (t and n not in out and not t["holders"] and not t["labels"] & {"reserved", "shared"}
                    and (held[login] < claim.MAX_NEW or trusted(login))):
                out[n] = login
                held[login] += 1
    return sorted(out.items())


def lapse(issue, prs, when):
    """Release the claims on an issue that lapsed."""
    n = issue["number"]
    for login in claim.holders(issue):
        def claimed_at():
            since = claim.held_since(claim.events_of(n), login)
            return time_of(since["created_at"]) if since else when
        why = stale(n, login, claimed_at, prs, when)
        if why:
            claim.drop(n, login)
            gh("issue", "comment", str(n), "--repo", REPO, "--body",
               f"Claim by {login} released automatically: {why}. Anyone may `/claim` it now.")
            print(f"released #{n} from {login}")


def main():
    when, status = now(), 0
    prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--base", "main", "--limit", "1000",
                        "--json", "number,title,body,isDraft,updatedAt,author"))
    for n, login in unclaimed(prs, claim.open_tasks(), contributors.is_trusted, when):
        try:
            claim.ensure_label(login)
            claim.hold(n, login)
            print(f"#{n} claimed for {login}: an open pull request closes it")
        except Exception as e:  # keep going for the others
            print(f"#{n}: {e!r}", file=sys.stderr)
            status = 1
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "claimed", "--state", "open",
                           "--limit", "1000", "--json", "number,assignees,labels"))
    for issue in issues:
        try:
            lapse(issue, prs, when)
        except Exception as e:
            print(f"#{issue['number']}: {e!r}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
