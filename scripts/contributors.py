#!/usr/bin/env python3
"""The trusted contributors, and adding them.

    scripts/contributors.py                 # list them
    scripts/contributors.py add LOGIN...    # for maintainers; takes effect at once

The list is the file trusted-contributors.txt on the branch `contributors`, which only maintainers can
change. It isn't on main, so that a new contributor doesn't have to wait for CI. The scripts read it live.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import base64
import json
import os
import sys
import time

from common import REPO, ROOT, gh

BRANCH, FILE = "contributors", "trusted-contributors.txt"
URL = f"https://github.com/{REPO}/edit/{BRANCH}/{FILE}"
_cache = []


def parse(text):
    return [l.strip() for l in text.splitlines() if l.strip() and not l.startswith("#")]


def with_added(text, logins):
    """The file with these logins added, sorted, below its comments."""
    known = {l.lower() for l in parse(text)}
    names = parse(text) + [l for l in dict.fromkeys(logins) if l.lower() not in known]
    comments = [l for l in text.splitlines() if l.startswith("#")]
    return "\n".join(comments + sorted(names, key=str.lower)) + "\n"


def trusted_logins(sleep=time.sleep):
    """The listed logins, in lower case. An error if the list can't be read: nobody should lose or gain
    trust because of a network problem."""
    for wait in (2, 8, None):
        if _cache:
            break
        try:
            _cache.append({l.lower() for l in parse(gh(
                "api", f"repos/{REPO}/contents/{FILE}?ref={BRANCH}",
                "-H", "Accept: application/vnd.github.raw"))})
        except RuntimeError:
            if wait is None:
                raise
            sleep(wait)
    return _cache[0]


def owner_rules():
    """[(pattern, {logins})] from CODEOWNERS (only `/file` and `/dir/` patterns)."""
    out = []
    with open(os.path.join(ROOT, ".github", "CODEOWNERS")) as f:
        for line in f:
            parts = line.split("#")[0].split()
            if parts:
                out.append((parts[0], {o.lstrip("@").lower() for o in parts[1:]}))
    return out


def owners_of(path, rules):
    """The owners of a path (the last matching rule wins), or None."""
    found = None
    for pattern, owners in rules:
        p = pattern.lstrip("/")
        if path == p or (p.endswith("/") and path.startswith(p)):
            found = owners
    return found


def owners():
    """The maintainers: everybody named in CODEOWNERS."""
    return set().union(*(o for _, o in owner_rules()))


def is_trusted(login):
    return login.lower() in owners() or login.lower() in trusted_logins()


def add(logins):
    # The spelling of the GitHub account; an error if there is none.
    users = [json.loads(gh("api", f"users/{l.lstrip('@')}")) for l in logins]
    for u in users:
        print(f"{u['login']}: {u['name'] or 'no name given'}, {u['html_url']}")
    path = f"repos/{REPO}/contents/{FILE}"
    old = json.loads(gh("api", f"{path}?ref={BRANCH}"))
    before = base64.b64decode(old["content"]).decode()
    after = with_added(before, [u["login"] for u in users])
    if parse(before) == parse(after):
        print("already on the list")
        return
    gh("api", "-X", "PUT", path, "--input", "-", stdin=json.dumps({
        "message": "Trust " + ", ".join(u["login"] for u in users), "branch": BRANCH, "sha": old["sha"],
        "content": base64.b64encode(after.encode()).decode()}))
    # Pull requests they have opened already may be ready to merge now.
    gh("workflow", "run", "maintenance.yml", "--repo", REPO, "--ref", "main")
    print("added")


if __name__ == "__main__":
    if sys.argv[1:2] == ["add"] and sys.argv[2:]:
        add(sys.argv[2:])
    elif not sys.argv[1:]:
        print("\n".join(sorted(trusted_logins() | owners())))
    else:
        sys.exit(__doc__)
