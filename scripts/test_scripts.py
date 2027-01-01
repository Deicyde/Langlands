#!/usr/bin/env python3
"""Tests of the coordination scripts. No network, no Lean: GitHub is faked.

    python3 scripts/test_scripts.py

Partly adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import contextlib
import datetime as dt
import io
import json
import os
import re
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import claim
import classify_pr
import common
import compare_tasks
import contributors
import merge_ready
import my_work
import review_gate
import review_queue
import roadmap
import stale_claims
import sync_issues
import tasks
import upstream

HEAD, OLD = "a" * 40, "b" * 40
GREEN = dict.fromkeys(review_gate.RUBRICS, "green")


def at(minutes):
    return (dt.datetime(2027, 1, 1, tzinfo=dt.timezone.utc) + dt.timedelta(minutes=minutes)).strftime("%Y-%m-%dT%H:%M:%SZ")


def comment(login, verdict, when=0, head=HEAD, rubrics=GREEN, **extra):
    body = "text <!-- ff-review:v1 " + json.dumps({"head": head, "verdict": verdict, "rubrics": rubrics}) + " -->"
    return {"user": {"login": login}, "body": body, "updated_at": at(when), "created_at": at(when), "html_url": "url", **extra}


class Trusting(unittest.TestCase):
    """Tests in which `owner` is the maintainer, and `ann` and `bob` are trusted."""

    def setUp(self):
        for target, value in ((contributors, "owners"), (contributors, "trusted_logins"), (review_gate, "owners")):
            names = {"owner"} if value == "owners" else {"ann", "bob"}
            p = mock.patch.object(target, value, lambda *a, n=names: n)
            p.start()
            self.addCleanup(p.stop)
        review_gate._change.clear()


class Locks(unittest.TestCase):
    def test_statements_of_open_goals_are_frozen(self):
        base = {"f": ("1", "theorem", "10", "2:5"), "g": ("2", "theorem", "20", "2:6")}
        self.assertEqual(compare_tasks.errors(base, dict(base)), [])
        self.assertEqual(compare_tasks.errors(base, {"f": base["f"]}, names={"g"}), [], "g was proved")
        self.assertIn("deleted", compare_tasks.errors(base, {"f": base["f"]}, names=set())[0])
        self.assertIn("statement", compare_tasks.errors(base, {**base, "g": ("3", "theorem", "20", "2:7")})[0])
        self.assertIn("definition used by", compare_tasks.errors(base, {**base, "g": ("2", "theorem", "21", "2:7")})[0])
        self.assertEqual(compare_tasks.errors(base, {**base, "g": ("3", "theorem", "9", "2:7")}, allow={"g"}), [])
        self.assertIn("definition with sorry", compare_tasks.errors({}, {"d": ("1", "definition", "1", "2:1")})[0])

    def test_proof_only(self):
        base = {"T": ("Functoriality.A", "theorem", "1", "2:1"), "d": ("Functoriality.B", "definition", "2", "2:2")}

        def why(files, pr, goals=(), new=(), moved=()):
            return classify_pr.reasons(files, set(moved), base, pr, set(goals), set(new), ["/scripts/", "/Functoriality/Main.lean"])
        a = ["Functoriality/A.lean"]
        self.assertEqual(why(a, dict(base)), [])
        self.assertEqual(why(a, {**base, "new": ("Functoriality.A", "theorem", "7", "2:7")}, goals={"T"}), [], "T was proved")
        self.assertEqual(why(a + ["roadmap/notes/x.md"], dict(base)), [])
        self.assertIn("changes theorem T", why(a, {**base, "T": ("Functoriality.A", "theorem", "3", "2:3")}))
        self.assertIn("removes definition d", why(a, {"T": base["T"]}))
        self.assertIn("adds the open goal n", why(a, {**base, "n": ("Functoriality.A", "theorem", "7", "2:7")}, new={"n"}))
        self.assertTrue(why(["scripts/check.sh"], dict(base)))
        self.assertTrue(why(["roadmap/goals.json"], dict(base)))
        self.assertTrue(why(["Functoriality/Main.lean"], dict(base)))
        self.assertTrue(why(a, dict(base), moved=a))

    def test_finished_tasks(self):
        """The pull request that does the work of a task may close it. Everything else about tasks needs a review."""
        old = "---\ntitle: T\nlevel: large\n---\nText\n"
        done, other = old.replace("large\n", "large\nstatus: done\n"), old.replace("Text", "Else")
        self.assertTrue(classify_pr.finishes(old, done))
        self.assertTrue(classify_pr.finishes(done.replace("done", "open"), done))
        for a, b in ((old, old), (old, other), (done, old), (old, done.replace("Text", "Else")), ("", done), (old, ""),
                     (old, done.replace("large", "starter")), (old, done.replace("done", "open")),
                     (old, old + "status: done\n"), *((t.replace("title", "shared: yes\ntitle") for t in (old, done)),)):
            self.assertFalse(classify_pr.finishes(a, b), (a, b))

        def why(files, new=done):
            def git(*args):
                if args[0] == "diff":
                    return files if args[-1] == "HEAD" else ""
                return {"HEAD:roadmap/tasks/t.md": new, "HEAD^1:roadmap/tasks/t.md": old}.get(args[-1], "")
            with tempfile.TemporaryDirectory() as d:
                for name, text in (("main.sha", "a" * 40), ("tasks.lock", ""), ("decls.lock", "")):
                    with open(os.path.join(d, name), "w") as f:
                        f.write(text)
                with mock.patch.object(classify_pr, "git", git):
                    return classify_pr.compare(d, d)
        task = "roadmap/tasks/t.md\n"
        self.assertEqual(why("Functoriality/A.lean\n" + task), [])
        self.assertIn("changes roadmap/tasks/t.md", why("Functoriality/A.lean\n" + task, other)[0])
        self.assertIn("changes roadmap/tasks/t.md", why(task)[0], "no work in it")

    def test_waits_for_the_state_of_main(self):
        """The last merge changed the file of this pull request, and CI on main publishes its state later."""
        old, new, newer = "a" * 40, "b" * 40, "c" * 40  # newer: a later commit, which changed another file

        def git(*args):
            return {("diff", "--name-only", "--no-renames", "HEAD^1", "HEAD"): "Functoriality/A.lean\n",
                    ("diff", "--name-only", "--no-renames", old, "HEAD^1"): "Functoriality/A.lean\n",
                    ("diff", "--name-only", "--no-renames", newer, "HEAD^1"): "Functoriality/B.lean\n",
                    ("rev-parse", "HEAD^1"): new + "\n"}.get(args, "")

        def classify(published, after):
            """The reasons and the number of tries, if this state comes out after so many."""
            tries = []
            with tempfile.TemporaryDirectory() as base, tempfile.TemporaryDirectory() as pr:
                def state(folder, sha):
                    for name, text in (("main.sha", sha), ("tasks.lock", ""), ("decls.lock", f"Functoriality.A\tthm\t1\tf\t2:{sha[0]}\n")):
                        with open(os.path.join(folder, name), "w") as f:
                            f.write(text)

                def fetch_state(name, folder):
                    tries.append(name)
                    if name == "check.tar.gz":
                        state(folder, published if len(tries) > after else old)
                        return True
                    return published == new and len(tries) > after and not state(folder, new)
                state(base, old)
                state(pr, new)
                with mock.patch.multiple(classify_pr, git=git, fetch_state=fetch_state), contextlib.redirect_stdout(io.StringIO()):
                    return classify_pr.classify(base, pr, sleep=lambda s: None), len(tries)
        self.assertEqual(classify(new, 6), ([], 7))
        why, tries = classify(new, 1000)
        self.assertEqual(tries, 4 * classify_pr.WAIT, "it gives up")
        self.assertIn("main changed Functoriality/A.lean", why[0])
        why, tries = classify(newer, 5)
        self.assertEqual((why, tries), (["changes thm f"], 6), "a newer state does as well, and it shows a real change")


class Review(Trusting):
    def verdict(self, comments, reviews=(), author="ann", head=HEAD):
        return {u: v for u, (v, _) in review_gate.verdicts(comments, head, author, list(reviews)).items()}

    def test_who_and_what_counts(self):
        self.assertEqual(self.verdict([comment("bob", "approve")]), {"bob": "approve"})
        self.assertEqual(self.verdict([comment("ann", "approve")]), {}, "not the author")
        self.assertEqual(self.verdict([comment("eve", "approve"), comment("eve", "block")]), {}, "not trusted")
        self.assertEqual(self.verdict([comment("bob", "approve", rubrics={**GREEN, "style": "red"})]), {})
        self.assertEqual(self.verdict([comment("bob", "approve", rubrics={**GREEN, "reuse": "na"})]), {"bob": "approve"})
        self.assertEqual(self.verdict([comment("bob", "request_changes"), comment("bob", "approve", 5)]), {"bob": "approve"})
        self.assertEqual(self.verdict([comment("bob", "approve"), comment("bob", "block", 5)]), {"bob": "block"})
        review = {"state": "APPROVED", "user": {"login": "owner"}, "submitted_at": at(1), "html_url": "u", "commit_id": HEAD}
        self.assertEqual(self.verdict([], [review]), {"owner": "approve"})

    def test_new_commits(self):
        with mock.patch.object(review_gate, "change_at", {HEAD: ["x"], OLD: ["x"], "c": ["y"]}.get):
            self.assertEqual(self.verdict([comment("bob", "approve", head=OLD)]), {"bob": "approve"}, "same change")
            self.assertEqual(self.verdict([comment("bob", "approve", head="c")]), {}, "another change")
            self.assertEqual(self.verdict([comment("bob", "approve", head=OLD), comment("owner", "request_changes", 3, head="c")]), {})

    def test_change_ignores_a_merge_of_main(self):
        diff = "diff --git a/F.lean b/F.lean\nindex 1..2 100644\n--- a/F.lean\n+++ b/F.lean\n@@ -{0},3 +{0},4 @@ theorem\n a\n+new\n b\n"
        self.assertEqual(review_gate.change(diff.format(10)), review_gate.change(diff.format(90)))
        self.assertNotEqual(review_gate.change(diff.format(10)), review_gate.change(diff.format(10).replace("+new", "+other")))

    def test_odd_characters_in_a_title(self):
        with mock.patch.object(common, "gh", lambda *a, **k: '{"title": "a\x85b"}\n{"title": "c"}\n'):
            self.assertEqual([p["title"] for p in common.lines("x")], ["a\x85b", "c"])

    def test_change_sees_everything(self):
        diff = "diff --git a/F.lean b/F.lean\nindex 1..2 100644\n--- a/F.lean\n+++ b/F.lean\n@@ -1 +1,2 @@\n a\n+/-{0}diff --git {0}index -/{1}\n"
        for c in "\f\v\r\x1c\x85\u2028":
            self.assertNotEqual(review_gate.change(diff.format(c, "")), review_gate.change(diff.format(c, " axiom a : 1 = 2")), repr(c))
        binary = "diff --git a/F.lean b/F.lean\nindex 1..{} 100644\nBinary files a/F.lean and b/F.lean differ\n"
        self.assertNotEqual(review_gate.change(binary.format(2)), review_gate.change(binary.format(3)))

    def gate(self, files, comments=(), author="ann", reviews=(), runs=(), count=1):
        pr = {"number": 7, "state": "open", "head": {"sha": HEAD}, "user": {"login": author}, "html_url": "pr",
              "changed_files": count}

        def gh(*args, stdin=None):
            if "/check-runs" in args[1]:
                return json.dumps({"check_runs": list(runs)})
            return json.dumps(pr)

        def lines(path):
            return [{"filename": f} for f in files] if "/files" in path else list(reviews) if "/reviews" in path else list(comments)
        rules = [("/scripts/", {"owner"}), ("/Functoriality/Main.lean", {"owner"})]
        with mock.patch.multiple(review_gate, gh=gh, lines=lines, owner_rules=lambda: rules):
            return review_gate.gate(7)[1:3]

    def test_gate(self):
        lean, free = ["Functoriality/A.lean"], {"id": 1, "conclusion": "success", "html_url": "u", "app": {"slug": "github-actions"}}
        self.assertEqual(self.gate(lean)[0], "pending")
        self.assertEqual(self.gate(lean, [comment("bob", "approve")])[0], "success")
        self.assertEqual(self.gate(lean, [comment("bob", "approve"), comment("owner", "block")])[0], "failure")
        self.assertEqual(self.gate(lean, runs=[free])[0], "success", "proof-only")
        self.assertEqual(self.gate(lean, author="eve", runs=[free])[0], "pending", "the author is not trusted")
        self.assertIn("not on the list", self.gate(lean, author="eve", runs=[free])[1])
        self.assertEqual(self.gate(lean, [comment("bob", "approve")], author="eve", runs=[free])[0], "success")
        self.assertEqual(self.gate(lean, runs=[{**free, "app": {"slug": "somebody"}}])[0], "pending")
        self.assertEqual(self.gate(lean, [comment("bob", "approve")], runs=[free], count=3000)[0], "failure", "a cut list")
        self.assertEqual(self.gate([*lean, "scripts/check.sh"], runs=[free])[0], "pending", "changes CI")
        self.assertEqual(self.gate([*lean, "roadmap/tasks/t.md"], runs=[free])[0], "success", "finishes a task")
        self.assertEqual(self.gate([*lean, "roadmap/tasks/t.md"])[0], "pending")
        self.assertIn("code owner", self.gate(["scripts/check.sh"], [comment("bob", "approve")])[1])
        ok = {"state": "APPROVED", "user": {"login": "owner"}, "submitted_at": at(1), "html_url": "u", "commit_id": HEAD}
        self.assertEqual(self.gate(["scripts/check.sh"], reviews=[ok])[0], "success")
        self.assertEqual(self.gate(["scripts/check.sh"], author="owner")[0], "success", "a maintainer's upkeep")
        self.assertNotIn("by hand", self.gate(["scripts/check.sh"], author="owner")[1])
        self.assertIn("by hand", self.gate([".github/workflows/ci.yml"], author="owner")[1])
        self.assertEqual(self.gate(["Functoriality/Main.lean"], author="owner")[0], "pending", "Lean needs a review")

    def test_review_queue(self):
        when = common.time_of(at(60))
        mark = {"user": {"login": "bob"}, "body": f'<!-- ff-reviewing:v1 {{"head": "{HEAD}"}} -->', "created_at": at(0)}
        with mock.patch.object(review_queue, "is_trusted", lambda l: l == "bob"):
            self.assertTrue(review_queue.taken([mark], HEAD, "ann", "x", when))
            self.assertFalse(review_queue.taken([mark], HEAD, "ann", "x", when + dt.timedelta(hours=3)), "expired")
            self.assertFalse(review_queue.taken([mark], OLD, "ann", "x", when))
            self.assertTrue(review_queue.taken([comment("ann", "approve")], HEAD, "ann", "x", when), "done already")


class Claims(Trusting):
    def setUp(self):
        super().setUp()
        self.issues = {n: {"file": f, "labels": set(l), "holders": h} for n, f, l, h in (
            (1, "A", ["available"], []), (2, "A", ["available"], []), (3, "A", ["available", "large"], []),
            (4, "B", ["claimed"], ["bob"]), (5, None, ["reserved"], []), (6, None, ["shared"], []))}
        self.log = []
        for name, value in dict(open_tasks=lambda: self.issues, ensure_label=lambda l: None, finished=lambda l: set(),
                                hold=self.hold, drop=self.drop, first_holder=lambda n: self.issues[n]["holders"][0]).items():
            p = mock.patch.object(claim, name, value)
            p.start()
            self.addCleanup(p.stop)

    def hold(self, n, login):
        self.issues[n]["holders"].append(login)
        self.log.append((n, login))

    def drop(self, n, login, free=True):
        self.issues[n]["holders"].remove(login)
        self.log.append((n, None))

    def say(self, body, login="ann", issue=1):
        return claim.respond(issue, login, body, sleep=lambda s: None)

    def test_claim(self):
        self.assertIn("Claimed by ann: #1.", self.say("/claim"))
        self.assertIn("already hold", self.say("/claim"))
        self.assertIn("already claimed by ann", self.say("/claim", "owner"))
        self.assertIsNone(self.say("I would like to claim this"))
        self.assertIn("reserved", self.say("/claim", issue=5))
        self.assertIn("needs no claim", self.say("/claim", issue=6))
        self.assertIn("not an open task", self.say("/claim #99", issue=2))

    def test_claim_file(self):
        self.assertIn("#1, #2.", self.say("/claim file"))
        self.assertEqual(self.issues[3]["holders"], [], "large goals are claimed one by one")

    def test_same_moment(self):
        with mock.patch.object(claim, "first_holder", lambda n: "bob"):
            self.assertIn("bob claimed it at the same moment", self.say("/claim"))
        self.assertEqual(self.issues[1]["holders"], [])

    def test_limit(self):
        with mock.patch.object(claim, "MAX_TASKS", 1):
            self.assertIn("more than 1 tasks", self.say("/claim #2"))
        self.assertEqual(self.issues[2]["holders"], [])

    def test_everybody_can_claim(self):
        self.assertIn("Welcome!", self.say("/claim", "eve"))
        self.assertNotIn("Welcome!", self.say("/claim", issue=2))
        with mock.patch.object(claim, "MAX_NEW", 1):
            self.assertIn("more than 1 tasks", self.say("/claim", "eve", 3))
        self.assertEqual(self.issues[3]["holders"], [])

    def test_release(self):
        self.assertIn("Released by bob: #4", self.say("/release", "bob", 4))
        self.assertIn("you don't hold it", self.say("/release", "bob", 1))
        self.assertIn("holds no tasks", self.say("/release all", "bob"))

    def test_waiting(self):
        def c(i, body, kind="User", role="NONE", url="https://github.com/o/r/issues/1#c"):
            return {"id": i, "issue_url": "x/issues/1", "html_url": url, "body": body, "user": {"type": kind}, "author_association": role}
        found = claim.waiting([c(1, "/claim"), c(2, "Claimed <!-- answers 1 -->", "Bot"), c(3, "/release"),
                               c(4, "<!-- answers 3 -->"), c(5, "/claim", url="https://github.com/o/r/pull/1#c"), c(6, "/claims")])
        self.assertEqual([x["id"] for _, x in found], [3], "a stranger can't answer for the bot")

    def test_stale(self):
        when = common.time_of(at(60 * 80))
        pr = {"title": "x", "body": "closes #4", "isDraft": True, "updatedAt": at(60 * 20), "author": {"login": "Bob"}, "number": 9}
        early = lambda: common.time_of(at(0))
        self.assertIsNone(stale_claims.stale(4, "bob", early, [pr], when))
        self.assertIn("within 3 days", stale_claims.stale(4, "bob", early, [], when))
        self.assertIn("no activity", stale_claims.stale(4, "bob", early, [{**pr, "updatedAt": at(-60 * 100)}], when))
        self.assertIsNone(stale_claims.stale(4, "bob", lambda: when, [], when))
        self.assertFalse(stale_claims.mentions({"title": "", "body": "see #45"}, 4))
        prs = [{**pr, "body": "Closes #1, closes #5, closes #6"}, {**pr, "number": 10, "author": {"login": "eve"}, "body": "fixes #2"}]
        self.assertEqual(stale_claims.unclaimed(prs, self.issues, contributors.is_trusted, when), [(1, "bob"), (2, "eve")])
        with mock.patch.object(claim, "MAX_NEW", 0):
            self.assertEqual(stale_claims.unclaimed(prs, self.issues, contributors.is_trusted, when), [(1, "bob")])


    def test_one_failure_does_not_stop_the_rest(self):
        issues = [{"number": n, "labels": [{"name": "by:ann"}], "assignees": []} for n in (1, 2)]
        dropped = []

        def drop(n, login):
            if n == 1:
                raise RuntimeError("GitHub is down")
            dropped.append((n, login))
        since = {"created_at": "2020-01-01T00:00:00Z"}
        with mock.patch.object(stale_claims, "gh", lambda *a: "[]" if a[0] == "pr" else json.dumps(issues)), \
                mock.patch.multiple(claim, drop=drop, open_tasks=dict, events_of=lambda n: [], held_since=lambda e, l: since), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(stale_claims.main(), 1, "the run is marked as failed")
        self.assertEqual(dropped, [(2, "ann")])


class Sync(unittest.TestCase):
    def setUp(self):
        self.R = roadmap.load()
        self.goal = {"name": "Functoriality.x", "file": "Functoriality/Nowhere.lean", "line": 3, "kind": "theorem", "doc": "Says x."}

    def issue(self, spec, n=1, state="OPEN", closed=None, **change):
        return {"number": n, "title": spec["title"], "body": spec["body"], "state": state, "closedAt": closed,
                "labels": [{"name": l} for l in [*spec["labels"], "available"]], **change}

    def actions(self, specs, issues, since=at(10)):
        return [a for a, _, _ in sync_issues.plan(specs, issues, since)]

    def test_plan(self):
        spec = sync_issues.goal_spec(self.R, self.goal, "c1")
        specs, i = {spec["mark"]: spec}, self.issue(spec)
        self.assertEqual(self.actions(specs, []), ["create"])
        self.assertEqual(self.actions(specs, [i]), [])
        moved = sync_issues.goal_spec(self.R, {**self.goal, "line": 40}, "c2")
        self.assertEqual(self.actions({spec["mark"]: moved}, [i]), [], "a new line number changes nothing")
        other = sync_issues.goal_spec(self.R, {**self.goal, "doc": "Says y."}, "c2")
        self.assertEqual(self.actions({spec["mark"]: other}, [i]), ["update"])
        self.assertEqual(self.actions({}, [i]), ["close"])
        self.assertEqual(self.actions(specs, [self.issue(spec, state="CLOSED", closed=at(20))]), [], "closed after this commit")
        self.assertEqual(self.actions(specs, [self.issue(spec, state="CLOSED", closed=at(5))]), ["reopen"])
        self.assertEqual(self.actions({}, [{**i, "body": "somebody's own issue"}]), [])

    def test_labels(self):
        self.assertEqual(sync_issues.label_changes({"task", "M1"}, {"task", "M0", "claimed", "by:ann"}), (["M1"], ["M0"]))
        self.assertIn("reserved", sync_issues.goal_spec(self.R, {**self.goal, "kind": "definition"}, "c")["labels"])

    def test_task_files(self):
        t = {"id": "x", "file": "roadmap/tasks/x.md", "title": "T", "kind": "definition", "level": "large", "area": "stacks",
             "milestone": "M1", "status": "open", "theorems": ["4.8"], "sources": ["64"], "needs": [],
             "body": "See [a file](../../Functoriality/Main.lean) and [a page](https://example.org).\n\n**Done when** done."}
        self.assertEqual(sync_issues.statement("scripts/common.py", 1), "")
        self.assertEqual(sync_issues.statement("/etc/hosts", 1), "")
        self.assertNotEqual(sync_issues.statement("Functoriality/Main.lean", 1), "")
        shared = sync_issues.task_spec(self.R, {**t, "shared": True})["body"]
        self.assertIn("leave the `status`", shared)
        self.assertNotIn("/claim", shared)
        spec = sync_issues.task_spec(self.R, t)
        self.assertEqual(spec["labels"], {"task", "M1", "area:stacks", "definition", "large"})
        self.assertIn(f"[a file]({sync_issues.MAIN}/Functoriality/Main.lean)", spec["body"])
        self.assertIn("(https://example.org)", spec["body"])
        self.assertEqual(sync_issues.mark_of(spec["body"]), ("task", "x"))

    def test_only_tasks_that_can_start(self):
        a, b = (dict(id=i, needs=n, status="open") for i, n in (("a", []), ("b", ["a"])))
        self.R.tasks = {"a": a, "b": b}
        self.assertTrue(self.R.task_ready(a) and not self.R.task_ready(b))
        a["status"] = "done"
        self.assertTrue(self.R.task_ready(b) and not self.R.task_ready(a))


class Merge(unittest.TestCase):
    ok = {"quick": "success", "build": "success"}

    def test_main_state(self):
        self.assertEqual(merge_ready.main_state(self.ok), "ok")
        self.assertEqual(merge_ready.main_state({}), "missing")
        self.assertEqual(merge_ready.main_state({"maintenance": None, "dashboard": "success"}), "missing", "CI never started")
        self.assertEqual(merge_ready.main_state({"quick": "failure", "build": "skipped"}), "failed")
        self.assertEqual(merge_ready.main_state({"quick": "success"}), "running")
        self.assertEqual(merge_ready.main_state({**self.ok, "build": None}), "running")
        self.assertEqual(merge_ready.main_state({**self.ok, "build": "failure"}), "failed")

    def test_ready(self):
        pr = {"draft": False, "mergeable": True}
        self.assertIsNone(merge_ready.ready(pr, self.ok, "success"))
        for p, c, r in (({**pr, "draft": True}, self.ok, "success"), (pr, {**self.ok, "build": "failure"}, "success"),
                        (pr, {"build": "success"}, "success"), (pr, self.ok, "pending"), (pr, self.ok, None),
                        ({**pr, "mergeable": False}, self.ok, "success"), ({**pr, "mergeable": None}, self.ok, "success")):
            self.assertIsNotNone(merge_ready.ready(p, c, r))

    def test_merge_next(self):
        def merged(candidates, *refused):
            return merge_ready.merge_next(candidates, lambda n: n not in refused)
        self.assertEqual(merged([(1, True), (2, False), (3, True)]), [1, 3])
        self.assertEqual(merged([(1, False), (2, True), (3, True)]), [1], "the oldest one decides")
        self.assertEqual(merged([(1, False), (2, True), (3, True)], 1), [2, 3])
        self.assertEqual(merged([(1, False), (4, False)]), [1])
        self.assertEqual(merged([(1, False), (4, False), (5, False)], 1), [4], "the next one gets its turn")
        self.assertEqual(merged([(1, False), (2, True)], 2), [1])
        self.assertEqual(len(merged([(n, True) for n in range(9)], 0)), merge_ready.BATCH)
        self.assertEqual(merged([]), [])

    def run_main(self, *argv):
        """Pull request 1 changes a workflow, GitHub refuses 2, 3 is fine, and 4 can't be read. Each of them names its
        issue, such as 30, and one of another repository. Returns the tried merges, the closed issues, whether CI was
        started, and the output."""
        calls = []

        def gh(*args, stdin=None):
            calls.append(args)
            if args[:2] == ("pr", "merge") and args[2] == "2":
                raise RuntimeError("refused")
            if args[:2] == ("pr", "view"):
                return json.dumps({"closingIssuesReferences": [
                    {"number": n, "url": f"https://github.com/{repo}/issues/{n}"}
                    for repo, n in ((common.REPO, int(args[2]) * 10), ("other/repo", 7))]})
            if args[0] != "api":
                return "[]"
            if args[1].endswith("/pulls/4"):
                raise KeyError("something new in GitHub's answer")
            if "/statuses" in args[1]:
                return json.dumps([{"context": "review", "state": "success", "creator": {"login": "github-actions[bot]"}}])
            return json.dumps({"draft": False, "mergeable": True}) if "/pulls/" in args[1] else HEAD
        pulls = [{"number": n, "draft": False, "head": {"sha": f"{n}" * 40}} for n in (1, 2, 4, 3)]
        passed = [{"id": 1, "name": c, "conclusion": "success", "app": {"slug": "github-actions"}} for c in merge_ready.CHECKS]
        files = {1: {".github/workflows/ci.yml"}, 2: {"README.md"}, 3: {"README.md"}}
        with mock.patch.multiple(merge_ready, gh=gh, lines=lambda path, items=None: passed if "/check-runs" in path else pulls,
                                 changed_files=files.get), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
            merge_ready.main(list(argv))
        merged, closed = ([c[2] for c in calls if c[:2] == kind] for kind in (("pr", "merge"), ("issue", "close")))
        return merged, closed, ("workflow", "run") in [c[:2] for c in calls], out.getvalue()

    def test_main(self):
        tried, closed, started, out = self.run_main()
        self.assertEqual((tried, started), (["2", "3"], True), "a refused pull request must not block the others")
        self.assertEqual(closed, ["30"], "only the issues of the merged pull request, and only in this repository")
        self.assertIn("#1: ready, but a maintainer has to merge it by hand", out)
        tried, closed, started, out = self.run_main("--dry-run")
        self.assertEqual((tried, closed, started), ([], [], False))
        self.assertIn("would merge #2", out)

    def test_second_chance(self):
        def again(*runs):
            """Whether CI gets or has another try, and whether this started one."""
            with mock.patch.multiple(merge_ready, lines=lambda *a: list(runs), start_ci=mock.DEFAULT) as m:
                return merge_ready.second_chance(HEAD), m["start_ci"].called
        first = {"event": "push", "status": "completed"}
        self.assertEqual(again(first), (True, True))
        self.assertEqual(again(first, {"event": "pull_request", "status": "completed"}), (True, True))
        self.assertEqual(again({"event": "workflow_dispatch", "status": "queued"}, first), (True, False), "on its way")
        self.assertEqual(again({**first, "event": "workflow_dispatch"}, first), (False, False), "failed twice")

    def test_review_must_come_from_the_bot(self):
        def review(*statuses):
            # GitHub's list, newest first. Only this one names the creator, not the summary at `/status`.
            answers = {f"repos/{common.REPO}/commits/{HEAD}/statuses?per_page=100": list(statuses)}
            with mock.patch.object(merge_ready, "gh", lambda *a: json.dumps(answers[a[1]])):
                return merge_ready.review_of(HEAD)
        good = {"context": "review", "state": "success", "creator": {"login": "github-actions[bot]"}}
        self.assertEqual(review({**good, "context": "other", "state": "failure"}, good), "success")
        self.assertEqual(review({**good, "state": "pending"}, good), "pending", "the newest one counts")
        self.assertNotEqual(review({**good, "creator": {"login": "eve"}}, good), "success")
        self.assertNotEqual(review({**good, "creator": None}), "success")
        self.assertIsNone(review())


class Lists(unittest.TestCase):
    def test_tasks(self):
        def i(n, body, *labels, assignees=()):
            return {"number": n, "title": f"t{n}", "body": body, "labels": [{"name": l} for l in labels], "assignees": list(assignees)}
        where = "**Where:** [Functoriality/A.lean:3](u)"
        issues = [i(1, where, "M8", "available"), i(2, where, "M0", "starter", "available"), i(3, "", "audit", "M1", "available"),
                  i(4, "", "M0", "reserved"), i(5, "", "M0", "available", assignees=[{"login": "x"}]), i(6, "", "M0", "claimed"),
                  i(7, "", "audit", "M1", "shared", assignees=[{"login": "x"}])]
        self.assertEqual([(g, [n for _, n, _ in t]) for g, t in tasks.groups_of(issues)], [("Functoriality/A.lean", [2, 1]), ("audit", [3, 7])])
        self.assertEqual([[n for _, n, _ in t] for _, t in tasks.groups_of(issues, ["starter"])], [[2]])
        self.assertEqual([t[2] for t in tasks.groups_of(issues, ["shared"])[0][1]], ["t7  (M1, no claim needed)"])

    def test_my_work(self):
        def pr(checks=(), draft=False, state="CLEAN"):
            return {"commits": {"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": list(checks)}}}}]},
                    "mergeStateStatus": state, "isDraft": draft}
        self.assertEqual(my_work.actions(pr()), [])
        self.assertIn("draft", my_work.actions(pr(draft=True))[0])
        self.assertIn("conflicts", my_work.actions(pr(state="DIRTY"))[0])
        self.assertIn("failed", my_work.actions(pr([{"__typename": "CheckRun", "name": "build", "conclusion": "FAILURE"}]))[0])

    def test_contributors(self):
        text = "# comment\nzoe\nAnn\n"
        self.assertEqual(contributors.parse(text), ["zoe", "Ann"])
        self.assertEqual(contributors.with_added(text, ["ann", "bob"]), "# comment\nAnn\nbob\nzoe\n")
        rules = [("/scripts/", {"a"}), ("/scripts/x.py", {"b"})]
        self.assertEqual([contributors.owners_of(p, rules) for p in ("scripts/y.py", "scripts/x.py", "x")], [{"a"}, {"b"}, None])


class TheRoadmap(unittest.TestCase):
    def test_v4_proposal(self):
        old, new = roadmap.load(), roadmap.load(v4=True)
        self.assertEqual(new.check(), [])
        self.assertEqual(len(new.theorems), 212)
        self.assertEqual(new.theorems["2.1"]["label"], "Set-up")
        self.assertEqual(set(new.inputs("1.2")), {"1.3", "2.4", "2.5"})
        self.assertNotIn("2.4", new.theorems["2.5"]["cites"])
        self.assertNotIn("23.3", new.theorems["22.5"]["cites"])
        edges = new.dependencies
        for source, target, role in [
            ("2.5", "2.4", "given"), ("22.5", "23.3", "method"),
            ("24.6", "24.4", "given"), ("10.14", "10.13", "joint"),
            ("8.3", "8.2", "definition"),
        ]:
            self.assertEqual(edges[source]["edges"][target]["role"], role)
            self.assertNotIn(target, new.inputs(source))
        for target in new.inputs("1.2"):
            self.assertEqual(new.inputs(target, boxed=True), [])
        self.assertTrue(new.inputs("2.1", boxed=True))
        self.assertTrue(edges["2.9"]["edges"]["2.1"]["staged"])
        self.assertNotIn("2.1", new.inputs("2.9"))
        self.assertIn("2.9", new.evidence["2.1"]["box"]["uses"])
        self.assertIn("2.1", new.inputs("25.7"))
        self.assertEqual({k for k, e in edges["25.7"]["edges"].items() if e["role"] == "branch"},
                         {r for case in new.cases.values() for r in case["roots"]})
        order = roadmap.path(new, "1.2")
        self.assertEqual(set(new.theorems) - set(order), {"1.1", "18.3", "25.5"})
        pos = {i: j for j, i in enumerate(order)}
        self.assertTrue(all(pos[k] < pos[i] for i in order for k in new.theorems[i]["cites"]))
        self.assertEqual(new.goals["Functoriality.langlands_functoriality"]["theorems"], ["1.2"])
        self.assertEqual(set(sync_issues.wanted(old, [], "")), set(sync_issues.wanted(new, [], "")))

    def test_v4_dependency_checks(self):
        new = roadmap.load(v4=True)
        new.dependencies["1.2"]["edges"]["2.1"]["role"] = "logic"
        new.evidence["1.3"]["box"]["uses"] = []
        new.dependencies["2.1"]["cut"] = True
        failures = str(new.check())
        self.assertIn("proof inputs and evidence disagree", failures)
        self.assertIn("incorrect list of direct consumers", failures)
        self.assertIn("inconsistent stopping condition", failures)

    def test_circles_are_found(self):
        R = roadmap.load()
        self.assertIsNone(R.cycle({"a": ["b", "c"], "b": ["c"], "c": []}))
        self.assertIsNotNone(R.cycle({"a": ["b"], "b": ["c"], "c": ["a"]}))

    def test_mistakes_are_found(self):
        R = roadmap.load()
        R.theorems["4.8"]["cites"] = ["99.1"]
        R.theorems["4.8"]["needs"] = ["nonsense"]
        t = next(iter(R.tasks.values()))
        t["needs"], t["body"] = ["nonsense"], "**Done when** [this](Functoriality/Main.lean) is done."
        problems = "\n".join(R.check())
        self.assertIn("unknown theorem 99.1", problems)
        self.assertIn("unknown concept nonsense", problems)
        self.assertIn("unknown task nonsense", problems)
        self.assertIn("the link Functoriality/Main.lean leads nowhere", problems)

    def test_states(self):
        R = roadmap.load()
        R.decls = {"a": {"state": "done"}, "b": {"state": "reduced"}, "c": {"state": "open"}}
        self.assertEqual([R.lean_state(n) for n in ([], ["a"], ["a", "b"], ["b", "c"], ["missing"])],
                         ["", "proved", "reduced", "stated", "stated"])

    def test_paths_are_in_reading_order(self):
        R = roadmap.load()
        order = roadmap.path(R, "2.1")
        self.assertEqual(len(order), 482)
        place = {i: n for n, i in enumerate(order)}
        self.assertTrue(all(place[c] < place[i] for i in order for c in R.theorems[i]["cites"]))

    def test_task_files_need_front_matter(self):
        R = roadmap.load()
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "x.md")
            with open(path, "w") as f:
                f.write("---\ntitle: a: b\nneeds: p, q\ncolour: red\n---\ntext\n")
            t = R.read_task(path)
        self.assertEqual((t["title"], t["needs"], t["body"]), ("a: b", ["p", "q"], "text"))
        self.assertIn("colour", R.problems[-1])


class Upstream(unittest.TestCase):
    def test_parse(self):
        page = ('<!--tauceti-status:v1 {"roadmap":"X","ts":"2026-12-26T16:54:09Z"}-->\n<!--tauceti-coverage:v1 {"layers":'
                '[{"id":"0","state":"done"},{"id":"1","state":"partial"},{"id":"2","state":"new"}]}-->\ntext')
        self.assertEqual(upstream.parse(page), {"done": 1, "partial": 1, "untouched": 0, "unassessed": 1, "date": "2026-12-26"})
        self.assertIsNone(upstream.parse("no table"))


class Documents(unittest.TestCase):
    def test_links_in_the_guides(self):
        """Relative links in the Markdown files lead somewhere, seen from the file they are in."""
        broken = []
        for folder, dirs, files in os.walk(common.ROOT):
            dirs[:] = [d for d in dirs if d not in (".git", ".lake", "tasks", "node_modules", "_site")]
            for name in files:
                if name.endswith(".md"):
                    with open(os.path.join(folder, name), encoding="utf-8") as f:
                        text = re.sub(r"```.*?```", "", f.read(), flags=re.S)
                    for link in re.findall(r"\]\(([^)\s]+)\)", text):
                        if not re.match(r"https?://|#|mailto:|\.\./\.\./", link) and not os.path.exists(
                                os.path.join(folder, link.split("#")[0])):
                            broken.append(f"{name}: {link}")
        self.assertEqual(broken, [])


if __name__ == "__main__":
    unittest.main(verbosity=1)
