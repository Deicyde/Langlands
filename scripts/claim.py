#!/usr/bin/env python3
"""Handle /claim and /release comments on task issues (run by claim.yml).

    /claim              claim this task
    /claim file         claim this goal and the other available goals in its Lean file
    /claim #12 #15      claim this task and the listed ones
    /release            give this task up
    /release #12 #15    give the listed tasks up
    /release all        give up every task you hold

Each run handles all comments that wait for an answer, oldest first. An answer names the comment it
belongs to. The comment text is only ever parsed here, never passed to a shell.

Everybody can claim. A person may hold at most MAX_TASKS tasks, or MAX_NEW as long as they are not on the list of
trusted contributors, not counting those that an open pull request of theirs closes (unless it is a draft): these
only wait for a review. If two people claim the same task at the same moment, both claims are recorded and then
the earlier one is kept.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import datetime as dt
import json
import re
import sys
import time

import contributors
from common import REPO, WHERE, gh, lines, now

MAX_TASKS = 12
MAX_NEW = 2
CLAIM_HOURS = 72  # see stale_claims.py
ASK = f"https://github.com/{REPO}/issues/new?title=%5Bquestion%5D+Please+add+me"


def holders(issue):
    """The logins holding an issue. The label `by:LOGIN` records a claim. GitHub assigns people without
    access only to issues they commented on, so the assignee alone would not do; it is set as well when
    GitHub allows it."""
    out = [l["name"][3:].lower() for l in issue["labels"] if l["name"].startswith("by:")]
    return list(dict.fromkeys(out + [a["login"].lower() for a in issue["assignees"]]))


def held_since(events, login):
    """The event with which the login's current claim began, or None."""
    for kind, who in (("labeled", lambda e: (e.get("label") or {}).get("name", "")[3:]),
                      ("assigned", lambda e: (e.get("assignee") or {}).get("login", ""))):
        found = [e for e in events if e["event"] == kind and who(e).lower() == login
                 and (kind != "labeled" or e["label"]["name"].startswith("by:"))]
        if found:
            return max(found, key=lambda e: e["id"])
    return None


def events_of(n):
    return lines(f"repos/{REPO}/issues/{n}/events?per_page=100")


def ensure_label(login):
    gh("label", "create", f"by:{login}", "--repo", REPO, "--force", "--color", "c5def5",
       "--description", f"Claimed by {login}")


def assign(method, n, login):
    try:
        gh("api", "-X", method, f"repos/{REPO}/issues/{n}/assignees", "-f", f"assignees[]={login}")
    except RuntimeError as e:  # the label counts; the assignee is a convenience
        print(f"#{n}: {e}", file=sys.stderr)


def hold(n, login):
    gh("issue", "edit", str(n), "--repo", REPO, "--add-label", f"claimed,by:{login}",
       "--remove-label", "available")
    assign("POST", n, login)


def drop(n, login, free=True):
    """End a claim; with `free`, the task becomes available again."""
    issue = json.loads(gh("issue", "view", str(n), "--repo", REPO, "--json", "labels"))
    labels = {l["name"].lower(): l["name"] for l in issue["labels"]}
    gone = [labels[k] for k in (f"by:{login}", *(["claimed"] if free else [])) if k in labels]
    args = ["--remove-label", ",".join(gone)] if gone else []
    if free:
        args += ["--add-label", "available"]
    if args:
        gh("issue", "edit", str(n), "--repo", REPO, *args)
    assign("DELETE", n, login)


def open_tasks():
    """number -> {file, labels, holders} for every open task issue."""
    issues = json.loads(gh("issue", "list", "--repo", REPO, "--label", "task", "--state", "open",
                           "--limit", "2000", "--json", "number,body,labels,assignees"))
    out = {}
    for i in issues:
        m = WHERE.search(i["body"] or "")
        out[i["number"]] = {"file": m.group(1) if m else None,
                            "labels": {l["name"] for l in i["labels"]}, "holders": holders(i)}
    return out


def finished(login):
    """The tasks that an open pull request of `login` closes, unless it is a draft."""
    try:
        prs = json.loads(gh("pr", "list", "--repo", REPO, "--state", "open", "--author", login,
                            "--limit", "200", "--json", "isDraft,closingIssuesReferences"))
    except RuntimeError:
        return set()  # then every task counts
    return {i["number"] for p in prs if not p["isDraft"] for i in p["closingIssuesReferences"]}


def refusal(n, login, tasks):
    """Why `login` cannot claim task n, or None."""
    t = tasks.get(n)
    if t is None:
        return "not an open task"
    if "reserved" in t["labels"]:
        return "reserved for the maintainers"
    if "shared" in t["labels"]:
        return "open to everybody at the same time, so it needs no claim; just start"
    if login in t["holders"]:
        return "you already hold it"
    if t["holders"]:
        return f"already claimed by {t['holders'][0]}"
    return None


def first_holder(n):
    """The login whose claim on task n is the oldest."""
    issue = json.loads(gh("issue", "view", str(n), "--repo", REPO, "--json", "labels,assignees"))
    events = events_of(n)
    since = {h: held_since(events, h) for h in holders(issue)}
    return min(since, key=lambda h: since[h]["id"] if since[h] else 0, default=None)


def limit(login):
    """How many tasks a person may hold."""
    return MAX_TASKS if contributors.is_trusted(login) else MAX_NEW


def claim(issue, words, login, tasks, sleep=time.sleep):
    most = limit(login)
    if words[:1] == ["file"]:
        here = tasks.get(issue, {}).get("file")
        others = [n for n, t in sorted(tasks.items())
                  if here and n != issue and t["file"] == here and "available" in t["labels"]
                  and "large" not in t["labels"] and refusal(n, login, tasks) is None]
    else:
        others = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)]
    wanted = list(dict.fromkeys([issue, *others]))
    mine = {n for n, t in tasks.items() if login in t["holders"]}
    if len(mine) + len(wanted) > most:
        mine -= finished(login)
    held = len(mine)
    got, notes = [], []
    for n in wanted:
        why = refusal(n, login, tasks)
        if why is None and held + len(got) >= most:
            why = f"you would hold more than {most} tasks without a finished pull request"
        if why:
            notes.append(f"#{n}: {why}.")
            continue
        if not got:
            ensure_label(login)
        hold(n, login)
        got.append(n)
    if got:
        sleep(3)
        for n in list(got):
            winner = first_holder(n)
            if winner != login:
                drop(n, login, free=winner is None)
                got.remove(n)
                notes.append(f"#{n}: {winner} claimed it at the same moment, slightly earlier."
                             if winner else f"#{n}: the claim could not be recorded; please try again.")
    text = ""
    if got:
        listed = ", ".join(f"#{n}" for n in got)
        text = (f"Claimed by {login}: {listed}. A claim lapses after {CLAIM_HOURS // 24} days unless an open pull "
                f"request by {login} mentions the number of the task, so open a draft early. One pull request may "
                "close several tasks. `/release` gives a task up.")
        if most == MAX_NEW:
            text += (f"\n\nWelcome! [CONTRIBUTING.md](https://github.com/{REPO}/blob/main/CONTRIBUTING.md) has the "
                     f"first steps. For now you can hold {MAX_NEW} tasks, and a maintainer looks at your pull request "
                     f"before it merges. To hold more tasks and to review, [ask to be put on the list]({ASK}) of "
                     "trusted contributors.")
    if notes:
        text += ("\n\nNot claimed: " if got else "Not claimed. ") + " ".join(notes)
    return text


def release(issue, words, login, tasks):
    if words[:1] == ["all"]:
        wanted = [n for n, t in sorted(tasks.items()) if login in t["holders"]]
    else:
        wanted = [int(w.lstrip("#")) for w in words if re.fullmatch(r"#?\d+", w)] or [issue]
    done, notes = [], []
    for n in wanted:
        if login not in tasks.get(n, {}).get("holders", []):
            notes.append(f"#{n}: you don't hold it.")
            continue
        drop(n, login)
        done.append(n)
    text = f"Released by {login}: {', '.join(f'#{n}' for n in done)}. Anyone may `/claim`." if done else ""
    return (text + " " + " ".join(notes)).strip() or f"{login} holds no tasks."


def respond(issue, login, body, sleep=time.sleep):
    words = (body.strip().splitlines() or [""])[0].replace(",", " ").split()
    if not words or words[0] not in ("/claim", "/release"):
        return None
    login = login.lower()
    if words[0] == "/release":
        return release(issue, words[1:], login, open_tasks())
    return claim(issue, words[1:], login, open_tasks(), sleep)


ANSWER = re.compile(r"<!-- answers (\d+) -->")


def waiting(comments):
    """The /claim and /release comments on issues that have no answer yet, oldest first. Only answers of
    the bot and of the repository's owner count."""
    comments = sorted(comments, key=lambda c: c["id"])
    answered = {int(i) for c in comments if c["user"]["type"] == "Bot" or c["author_association"] == "OWNER"
                for i in ANSWER.findall(c["body"] or "")}
    return [(int(c["issue_url"].rsplit("/", 1)[1]), c) for c in comments
            if re.match(r"/(claim|release)\b", c["body"] or "") and "/pull/" not in c["html_url"]
            and c["id"] not in answered]


def main(hours=6):
    since = now() - dt.timedelta(hours=hours)
    status = 0
    for n, c in waiting(lines(f"repos/{REPO}/issues/comments?since={since:%Y-%m-%dT%H:%M:%SZ}&per_page=100")):
        try:
            text = respond(n, c["user"]["login"], c["body"])
            if text:
                print(f"#{n}: {text}")
                gh("issue", "comment", str(n), "--repo", REPO, "--body", f"{text}\n\n<!-- answers {c['id']} -->")
        except Exception as e:  # keep going for the others
            print(f"#{n}: {e}", file=sys.stderr)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
