#!/usr/bin/env python3
"""List what is waiting for you: your pull requests that need action, and your claims that no open pull
request of yours mentions. Read-only. Prints nothing when nothing waits for you.

    python3 scripts/my_work.py

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import json
import re

from common import REPO, gh

QUERY = """
query($q:String!){search(query:$q,type:ISSUE,first:50){nodes{... on PullRequest{
 number title url body isDraft mergeStateStatus
 commits(last:1){nodes{commit{statusCheckRollup{contexts(first:50){nodes{__typename
  ... on CheckRun{name conclusion} ... on StatusContext{context state description}}}}}}}}}}}"""


def actions(pr):
    """What the author has to do about a pull request."""
    out = []
    rollup = pr["commits"]["nodes"][0]["commit"]["statusCheckRollup"]
    for c in (rollup or {"contexts": {"nodes": []}})["contexts"]["nodes"]:
        if c["__typename"] == "CheckRun" and c["name"] in ("build", "quick") and c["conclusion"] in (
                "FAILURE", "TIMED_OUT", "STARTUP_FAILURE"):
            out.append(f"the check `{c['name']}` failed: read the log, fix it and push")
        if c["__typename"] == "StatusContext" and c["context"] == "review" and c["state"] == "FAILURE":
            out.append(f"{c['description']}: address every finding and push")
    if pr["mergeStateStatus"] == "DIRTY":
        out.append("conflicts with main: rebase and push")
    if pr["isDraft"] and not out:
        out.append("still a draft: finish it, then run `gh pr ready`")
    return list(dict.fromkeys(out))


def main():
    prs = json.loads(gh("api", "graphql", "-f", f"query={QUERY}", "-f",
                        f"q=repo:{REPO} is:pr is:open author:@me"))["data"]["search"]["nodes"]
    for pr in sorted(prs, key=lambda p: p["number"]):
        for a in actions(pr):
            print(f"PR #{pr['number']}\t{pr['title']}\t{a}")
    text = "\n".join(f"{p['title']}\n{p['body']}" for p in prs)
    mentioned = {int(n) for n in re.findall(r"(?:#|/issues/)(\d+)\b", text)}
    me = gh("api", "user", "--jq", ".login").strip()
    claims = {}
    for mine in (["--label", f"by:{me}"], ["--assignee", "@me"]):
        for i in json.loads(gh("issue", "list", "--repo", REPO, *mine, "--label", "task",
                               "--state", "open", "--limit", "200", "--json", "number,title")):
            claims[i["number"]] = i
    for _, i in sorted(claims.items()):
        if i["number"] not in mentioned:
            print(f"#{i['number']}\t{i['title']}\tclaimed, but no open pull request of yours mentions it")


if __name__ == "__main__":
    main()
