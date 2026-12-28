#!/usr/bin/env python3
"""List the tasks you can start now. Read-only.

    python3 scripts/tasks.py            # all, by Lean file and by kind
    python3 scripts/tasks.py starter    # only tasks with this label (also: M0, area:stacks, audit, ...)
    python3 scripts/tasks.py --pick     # one group, chosen at random

Claim one by commenting `/claim` on its issue, all goals of a Lean file with `/claim file`. Tasks marked
"no claim needed" are for several people.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import collections
import json
import random
import sys

from common import REPO, WHERE, gh


def groups_of(issues, wanted=()):
    """The free tasks as (group, tasks), first the groups with a task of an early milestone."""
    groups = collections.defaultdict(list)
    for i in issues:
        labels = {l["name"] for l in i["labels"]}
        free = "shared" in labels or ("available" in labels and not i["assignees"])
        if not free or "reserved" in labels or not set(wanted) <= labels:
            continue
        m = WHERE.search(i["body"] or "")
        group = m.group(1) if m else next((k for k in ("audit", "upstream") if k in labels), "definitions and statements")
        milestone = min((l for l in labels if l[0] == "M" and l[1:].isdigit()), default="M9")
        notes = [milestone, *sorted(labels & {"starter", "large"}), *["no claim needed"] * ("shared" in labels)]
        groups[group].append((milestone, i["number"], f"{i['title']}  ({', '.join(notes)})"))
    return sorted(((g, sorted(t)) for g, t in groups.items()), key=lambda x: (x[1][0][0], x[0]))


def main(argv):
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "open", "--limit", "2000",
                           "--json", "number,title,body,labels,assignees"))
    groups = groups_of(issues, [a for a in argv if not a.startswith("-")])
    if "--pick" in argv and groups:
        groups = [random.choice(groups)]
    if not groups:
        print("No free task has these labels.")
    for group, tasks in groups:
        print(f"{group} ({len(tasks)})")
        for _, n, title in tasks:
            print(f"  #{n}\t{title}")


if __name__ == "__main__":
    main(sys.argv[1:])
