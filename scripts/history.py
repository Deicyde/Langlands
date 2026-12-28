#!/usr/bin/env python3
"""Append the state of a commit to the history that the dashboard draws.

    scripts/history.py HISTORY_JSON COMMIT

CI runs this for every commit on main, after scripts/check.sh, and stores the file in the release `check-main`.
A row: date, commit, open goals, finished declarations, and how many theorems of the paper are stated (or more),
reduced to open goals (or more), and proved.
"""
import json
import os
import sys

import roadmap
from common import now


def row(R, commit, date):
    states = [R.state(i) for i in R.theorems]
    decls = [d["state"] for d in (R.decls or {}).values()]
    return {"date": date, "commit": commit, "open": decls.count("open"), "done": decls.count("done"),
            "stated": sum(s != "" for s in states), "reduced": sum(s in ("reduced", "proved") for s in states),
            "proved": states.count("proved")}


def main(argv):
    path, commit = argv
    rows = []
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            rows = json.load(f)
    if commit not in {r["commit"] for r in rows}:
        rows.append(row(roadmap.load(), commit, now().strftime("%Y-%m-%dT%H:%M:%SZ")))
    with open(path, "w", encoding="utf-8") as f:
        f.write("[\n" + ",\n".join(" " + json.dumps(r) for r in rows) + "\n]\n")
    print(rows[-1])


if __name__ == "__main__":
    main(sys.argv[1:])
