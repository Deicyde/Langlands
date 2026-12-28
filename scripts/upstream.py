#!/usr/bin/env python3
"""How far are the upstream roadmaps that our prerequisites belong to?

    scripts/upstream.py            # update roadmap/upstream.json
    scripts/upstream.py --check    # only list roadmaps in roadmap/concepts.json that don't exist

Most of the general theory that the paper needs is being built in TauCeti. Its roadmaps are in the repository
TauCetiProject/TauCetiRoadmap, and a status page there says for each layer of a roadmap whether it is done.
roadmap/concepts.json names the roadmaps that cover each prerequisite. The workflow of the dashboard runs this
before it builds the page.
"""
import concurrent.futures
import json
import os
import re
import sys

import roadmap
from common import ROOT, gh

UPSTREAM = "TauCetiProject/TauCetiRoadmap"
COVERAGE = re.compile(r"<!--tauceti-coverage:v1 (\{.*?\})-->", re.S)
STATUS = re.compile(r"<!--tauceti-status:v1 (\{.*?\})-->", re.S)
STATES = ("done", "partial", "untouched")


def parse(text):
    """{'done': n, 'partial': n, 'untouched': n, 'unassessed': n, 'date': ...} from a status page, or None."""
    m = COVERAGE.search(text)
    if not m:
        return None
    out = dict.fromkeys((*STATES, "unassessed"), 0)
    for layer in json.loads(m[1])["layers"]:
        out[layer["state"] if layer["state"] in STATES else "unassessed"] += 1
    s = STATUS.search(text)
    out["date"] = json.loads(s[1]).get("ts", "")[:10] if s else ""
    return out


def fetch(name):
    """(name, row). A roadmap without a status page is listed with no counts."""
    path = f"repos/{UPSTREAM}/contents/TauCetiRoadmap/{name}"
    try:
        return name, parse(gh("api", f"{path}/STATUS.md", "-H", "Accept: application/vnd.github.raw")) or {}
    except RuntimeError as e:
        if "404" not in str(e):
            raise
    try:
        gh("api", path, "--jq", "length")
        return name, {}
    except RuntimeError:
        return name, None


def main(argv):
    names = sorted({r for c in roadmap.load().concepts.values() for r in c["upstream"]})
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        rows = dict(pool.map(fetch, names))
    missing = [n for n, r in rows.items() if r is None]
    for n in missing:
        print(f"::warning::roadmap/concepts.json names the upstream roadmap {n}, which does not exist")
    if "--check" in argv:
        return bool(missing)
    out = {n: r for n, r in sorted(rows.items()) if r is not None}
    with open(os.path.join(ROOT, "roadmap", "upstream.json"), "w", encoding="utf-8") as f:
        f.write("{\n" + ",\n".join(f" {json.dumps(n)}: {json.dumps(r)}" for n, r in out.items()) + "\n}\n")
    print(f"{len(out)} upstream roadmaps, {sum(r.get('done', 0) for r in out.values())} layers done")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
