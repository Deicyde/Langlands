#!/usr/bin/env python3
"""Check the roadmap and ask it questions.

    scripts/roadmap.py check           is the roadmap consistent? (CI runs this)
    scripts/roadmap.py stats           numbers: theorems, milestones, concepts, tasks
    scripts/roadmap.py show ID ...     everything about a theorem (4.8), a source (130 or [130]), a
                                       concept (bun-g), a task (cusp-forms) or a case (E8:3)
    scripts/roadmap.py path ID         the theorems that ID rests on, in an order to read them
    scripts/roadmap.py ready           theorems that can be stated now, then those that need a few definitions
    scripts/roadmap.py tasks           open tasks, the ones that can start first
    scripts/roadmap.py unchecked       sources that nobody has compared with our entries, most used first

The data is in roadmap/ (see roadmap/README.md). Other scripts import `load`. After
`scripts/check.sh` the file .lake/check/decls.json tells which Lean declarations exist and which are
proved; without it, theorems with Lean names count as stated.
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KINDS = {"algebra", "assembly", "automorphic", "finite-check", "geometry", "sheaves"}
DISTANCES = ("now", "soon", "far")
TASK_KINDS = {"definition", "statement", "theorem", "upstream", "audit", "infra"}
LEVELS = ("starter", "standard", "large")
TASK_KEYS = {"title", "kind", "area", "milestone", "level", "theorems", "sources", "needs", "status", "shared"}
TASK_ID = re.compile(r"[a-z0-9]+(-[a-z0-9]+)*")


def key(tid):
    """Sort key for theorem ids: 4.10 comes after 4.9."""
    return tuple(int(x) for x in tid.split("."))


def words(s):
    return [w for w in re.split(r"[,\s]+", s.strip()) if w]


class Roadmap:
    """The files of roadmap/. `problems` collects what is wrong with them."""

    def __init__(self, root=ROOT):
        self.root, self.problems = root, []
        self.theorems = {}
        for path in sorted(glob.glob(os.path.join(root, "roadmap/theorems/*.json"))):
            for t in self.read(path):
                if t["id"] in self.theorems:
                    self.problem(path, f"theorem {t['id']} appears twice")
                if t["id"].split(".")[0].zfill(2) != os.path.basename(path)[:2]:
                    self.problem(path, f"theorem {t['id']} belongs to another file")
                self.theorems[t["id"]] = t
        self.theorems = {i: self.theorems[i] for i in sorted(self.theorems, key=key)}
        self.sources = {str(s["ref"]): s for s in self.read("roadmap/sources.json")}
        self.milestones = {m["id"]: m for m in self.read("roadmap/milestones.json")}
        self.table = self.read("roadmap/cases.json")
        self.cases = {c["id"]: c for c in self.table["cases"]}
        concepts = self.read("roadmap/concepts.json")
        self.areas = {a["id"]: a for a in concepts["areas"]}
        self.concepts = {c["id"]: c for c in concepts["concepts"]}
        self.pieces = {p["id"]: p for p in self.read("roadmap/pieces.json")}
        self.goals = self.read("roadmap/goals.json")
        self.tasks = {}
        for path in sorted(glob.glob(os.path.join(root, "roadmap/tasks/*.md"))):
            t = self.read_task(path)
            self.tasks[t["id"]] = t
        self.decls = None
        path = os.path.join(root, ".lake/check/decls.json")
        if os.path.exists(path):
            self.decls = {d["name"]: d for d in self.read(path)}
        self.cited_by = {i: [] for i in self.theorems}
        for i, t in self.theorems.items():
            for c in t["cites"]:
                if c in self.cited_by:
                    self.cited_by[c].append(i)

    def problem(self, where, text):
        self.problems.append(f"{os.path.relpath(os.path.join(self.root, where), self.root)}: {text}")

    def read(self, path):
        with open(os.path.join(self.root, path), encoding="utf-8") as f:
            return json.load(f)

    def read_task(self, path):
        """A task file: `key: value` lines between two lines `---`, then Markdown."""
        with open(path, encoding="utf-8") as f:
            text = f.read()
        t = {"id": os.path.basename(path)[:-3], "file": os.path.relpath(path, self.root), "body": "",
             "title": "", "status": "open"}
        m = re.match(r"---\n(.*?)\n---\n(.*)", text, re.S)
        if not m:
            self.problem(path, "no front matter")
            return {**t, "theorems": [], "sources": [], "needs": []}
        for line in m[1].splitlines():
            k, sep, v = line.partition(":")
            if not sep or k not in TASK_KEYS:
                self.problem(path, f"unknown line in the front matter: {line!r}")
                continue
            t[k] = v.strip()
        for k in ("theorems", "sources", "needs"):
            t[k] = words(t.get(k, ""))
        t["body"] = m[2].strip()
        return t

    # -- state -------------------------------------------------------------------------------

    def lean_state(self, names):
        """'' without names; 'proved' if all are proved; 'reduced' if they rest on open goals; else
        'stated'."""
        if not names:
            return ""
        if self.decls is None:
            return "stated"
        states = [self.decls[n]["state"] if n in self.decls else "open" for n in names]
        if all(s == "done" for s in states):
            return "proved"
        return "stated" if "open" in states else "reduced"

    def state(self, tid):
        return self.lean_state(self.theorems[tid]["lean"])

    def task_open(self, t):
        return t["status"] != "done"

    def task_ready(self, t):
        """An open task whose requirements are done."""
        return self.task_open(t) and not any(self.task_open(self.tasks[n]) for n in t["needs"] if n in self.tasks)

    def closure(self, roots):
        """`roots` and every theorem they rest on."""
        seen, todo = set(), list(roots)
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo += self.theorems[i]["cites"]
        return seen

    def concepts_missing(self, tid):
        """Concepts in the statement of a theorem that the libraries do not have completely."""
        return [c for c in self.theorems[tid]["needs"] if self.concepts[c]["status"] != "ready"]

    # -- check -------------------------------------------------------------------------------

    def cycle(self, graph):
        """A cycle in {node: [successors]}, or None. Iterative, because chains are long."""
        done, active = set(), []
        for start in graph:
            stack = [(start, iter(graph[start]))]
            if start in done:
                continue
            active = [start]
            while stack:
                node, it = stack[-1]
                for n in it:
                    if n in active:
                        return active[active.index(n):] + [n]
                    if n in graph and n not in done:
                        stack.append((n, iter(graph[n])))
                        active.append(n)
                        break
                else:
                    done.add(node)
                    active.pop()
                    stack.pop()
        return None

    def names(self, where, names):
        for n in names:
            if not isinstance(n, str) or not n.startswith("Functoriality."):
                self.problem(where, f"Lean names are written in full, starting with Functoriality.: {n!r}")
            elif self.decls is not None and n not in self.decls:
                self.problem(where, f"no Lean declaration {n}")

    def check(self):
        P = self.problem
        for i, t in self.theorems.items():
            f = f"roadmap/theorems/{i.split('.')[0].zfill(2)}.json"
            for c in t["cites"]:
                if c not in self.theorems:
                    P(f, f"{i} cites the unknown theorem {c}")
            for c in t["needs"]:
                if c not in self.concepts:
                    P(f, f"{i} needs the unknown concept {c}")
            for s in map(str, t["sources"]):
                if s not in self.sources:
                    P(f, f"{i} uses the unknown source {s}")
            for a in [t["area"], *t["also"]]:
                if a not in self.areas:
                    P(f, f"{i} has the unknown area {a}")
            if t["kind"] not in KINDS:
                P(f, f"{i} has the unknown kind {t['kind']}")
            if t["distance"] not in DISTANCES:
                P(f, f"{i} has the unknown distance {t['distance']}")
            if t["milestone"] not in self.milestones:
                P(f, f"{i} has the unknown milestone {t['milestone']}")
            self.names(f, t["lean"])
        # Theorems 1.1 and 2.1 are proved at the end, and no theorem may rest on itself.
        c = self.cycle({i: t["cites"] for i, t in self.theorems.items()})
        if c:
            P("roadmap/theorems", "citations run in a circle: " + " → ".join(c))
        for c in self.concepts.values():
            if c["area"] not in self.areas or c["status"] not in ("ready", "partial", "missing"):
                P("roadmap/concepts.json", f"{c['id']} has an unknown area or status")
        for s in self.sources.values():
            for r in s["results"]:
                for i in r["used_by"]:
                    if i not in self.theorems:
                        P("roadmap/sources.json", f"source {s['ref']} is used by the unknown theorem {i}")
        for p in self.pieces.values():
            if p["theorem"] not in self.theorems:
                P("roadmap/pieces.json", f"{p['id']} belongs to the unknown theorem {p['theorem']}")
            self.names("roadmap/pieces.json", p["lean"])
        for n, g in self.goals.items():
            f = "roadmap/goals.json"
            self.names(f, [n])
            if g.get("milestone") not in self.milestones or g.get("area") not in self.areas or g.get("level") not in LEVELS:
                P(f, f"{n} has an unknown milestone, area or level")
            for i in g.get("theorems", ()):
                if i not in self.theorems:
                    P(f, f"{n} is for the unknown theorem {i}")
        cells = [x for c in self.cases.values() for x in c["cells"]]
        if len(cells) != len(set(cells)):
            P("roadmap/cases.json", "a cell of the table belongs to two cases")
        for c in self.cases.values():
            for i in c["roots"]:
                if i not in self.theorems:
                    P("roadmap/cases.json", f"case {c['id']} has the unknown root {i}")
        for t in self.tasks.values():
            f = t["file"]
            if not TASK_ID.fullmatch(t["id"]):
                P(f, "task files have names like cusp-forms.md")
            if t["id"] in self.concepts:
                P(f, "a concept has the same id")
            for k in ("title", "kind", "area", "milestone", "level"):
                if not t.get(k):
                    P(f, f"no {k}")
            if t.get("kind") not in TASK_KINDS:
                P(f, f"unknown kind {t.get('kind')}")
            if t.get("level") not in LEVELS:
                P(f, f"unknown level {t.get('level')}")
            if t.get("area") not in self.areas:
                P(f, f"unknown area {t.get('area')}")
            if t.get("milestone") not in self.milestones:
                P(f, f"unknown milestone {t.get('milestone')}")
            if t["status"] not in ("open", "done"):
                P(f, "status is open or done")
            for i in t["theorems"]:
                if i not in self.theorems:
                    P(f, f"unknown theorem {i}")
            for s in t["sources"]:
                if s not in self.sources:
                    P(f, f"unknown source {s}")
            for n in t["needs"]:
                if n not in self.tasks:
                    P(f, f"needs the unknown task {n}")
            if t["status"] == "open" and "**Done when**" not in t["body"]:
                P(f, "say when the task is done, in a paragraph that starts with **Done when**")
            for link in re.findall(r"\]\(([^)\s]+)\)", t["body"]):
                if not re.match(r"https?://", link) and not os.path.exists(os.path.join(self.root, link)):
                    P(f, f"the link {link} leads nowhere (links start at the root of the repository)")
        c = self.cycle({i: t["needs"] for i, t in self.tasks.items()})
        if c:
            P("roadmap/tasks", "tasks need each other in a circle: " + " → ".join(c))
        return self.problems


def load(root=ROOT):
    return Roadmap(root)


# -- output ----------------------------------------------------------------------------------


def wrap(text, indent="  ", width=100):
    import textwrap
    return textwrap.fill(text, width, initial_indent=indent, subsequent_indent=indent)


def line(R, i):
    t = R.theorems[i]
    return f"  {i:<6} {R.state(i) or '-':<8} {t['title']}"


def show_theorem(R, i):
    t = R.theorems[i]
    print(f"Theorem {i} (page {t['page']}): {t['title']}")
    print(wrap(t["summary"]))
    print(f"  {t['milestone']}, {R.areas[t['area']]['title']}, {t['kind']}; about {t['words'][0]} words of "
          f"statement and {t['words'][1]} of proof")
    print(f"  in Lean: {', '.join(t['lean']) or 'not yet'} {('(' + R.state(i) + ')') if t['lean'] else ''}")
    print("  the statement needs:")
    for c in t["needs"]:
        print(f"    {R.concepts[c]['status']:<8} {c}: {R.concepts[c]['title']}")
    for c in t["other"]:
        print(f"    also     {c}")
    if t["cites"]:
        print("  rests on:")
        for c in t["cites"]:
            print("  " + line(R, c))
    print(f"  used by {len(R.cited_by[i])}: {', '.join(R.cited_by[i][:30])}"
          + (" ..." if len(R.cited_by[i]) > 30 else ""))
    if t["sources"]:
        print("  outside sources: " + ", ".join(map(str, t["sources"])))
    for p in R.pieces.values():
        if p["theorem"] == i:
            print(f"  piece {p['id']} ({', '.join(p['lean']) or 'not in Lean'}):")
            print(wrap(p["text"], "    "))


def show(R, what):
    ref = what.strip("[]")
    if what in R.theorems:
        show_theorem(R, what)
    elif ref in R.sources:
        s = R.sources[ref]
        print(f"[{ref}] {s['authors']}, {s['title']} ({s['year']}) {s['url'] or ''}")
        if s["summary"]:
            print(wrap(s["summary"]))
        for r in s["results"]:
            note = f" (checked: {r['checked']})" if r.get("checked") else "" if r["sure"] else " (uncertain)"
            print(f"  {r['place'] or 'no place given'}{note}, for {', '.join(r['used_by'])}")
            print(wrap(r["what"], "    "))
    elif what in R.tasks:
        t = R.tasks[what]
        print(f"{t['title']} ({t['status']}; {t['kind']}, {t['level']}, {t['milestone']})\n{t['file']}\n")
        if t["needs"]:
            print("needs: " + ", ".join(f"{n} ({R.tasks[n]['status']})" for n in t["needs"]) + "\n")
        print(t["body"])
    elif what in R.concepts:
        c = R.concepts[what]
        used = [i for i, t in R.theorems.items() if what in t["needs"]]
        print(f"{c['title']} ({c['status']}): {len(used)} theorems need it")
        if c["have"]:
            print("  available: " + ", ".join(c["have"]))
        if c["gap"]:
            print(wrap("missing: " + c["gap"]))
        if c["upstream"]:
            print("  roadmaps of TauCeti: " + ", ".join(c["upstream"]))
        print("  first theorems: " + ", ".join(used[:20]))
    else:
        for c in R.cases.values():
            if what in c["cells"] or what == c["id"]:
                ids = sorted(R.closure(c["roots"]), key=key)
                print(f"{c['title']}: {len(ids)} theorems, from {', '.join(c['roots'])}")
                for i in ids:
                    print(line(R, i))
                return
        sys.exit(f"nothing has the id {what}")


def path(R, i):
    """What `i` rests on; every theorem comes after the ones it cites."""
    out, seen = [], set()
    stack = [(i, False)]
    while stack:
        n, done = stack.pop()
        if done:
            out.append(n)
        elif n not in seen:
            seen.add(n)
            stack.append((n, True))
            stack += [(c, False) for c in sorted(R.theorems[n]["cites"], key=key, reverse=True) if c not in seen]
    return out


def main():
    cmd, args = (sys.argv[1:2] or ["help"])[0], sys.argv[2:]
    if cmd not in ("check", "stats", "show", "path", "ready", "tasks", "unchecked"):
        print(__doc__)
        sys.exit(0 if cmd in ("help", "-h", "--help") else 2)
    R = load()
    if cmd == "check":
        problems = R.check()
        for p in problems:
            print(f"::error::{p}")
        print(f"{len(R.theorems)} theorems, {len(R.sources)} sources, {len(R.concepts)} concepts, "
              f"{len(R.tasks)} tasks: " + (f"{len(problems)} problems" if problems else "no problems"))
        sys.exit(1 if problems else 0)
    if cmd == "stats":
        for m in R.milestones.values():
            ids = [i for i, t in R.theorems.items() if t["milestone"] == m["id"]]
            st = [R.state(i) for i in ids]
            print(f"{m['id']}: {len(ids):>4} theorems, {sum(map(bool, st))} stated, {st.count('proved')} proved; {m['title']}")
        by = [c["status"] for c in R.concepts.values()]
        print(f"concepts: {by.count('ready')} ready, {by.count('partial')} partial, {by.count('missing')} missing")
        ts = list(R.tasks.values())
        print(f"tasks: {sum(map(R.task_ready, ts))} can start, {sum(map(R.task_open, ts))} open, {len(ts)} in all")
    elif cmd == "show":
        for a in args or sys.exit("which one?"):
            show(R, a)
            print()
    elif cmd == "path":
        for i in path(R, args[0] if args else "2.1"):
            print(line(R, i))
    elif cmd == "ready":
        for distance in ("now", "soon"):
            print("can be stated now:" if distance == "now" else "after a few definitions:")
            for i, t in R.theorems.items():
                if t["distance"] == distance and not t["lean"]:
                    print(line(R, i))
    elif cmd == "tasks":
        for t in sorted(R.tasks.values(), key=lambda t: (not R.task_ready(t), t["milestone"], t["id"])):
            if R.task_open(t):
                state = "start" if R.task_ready(t) else "waits"
                print(f"  {state} {t['milestone']} {t['level']:<8} {t['kind']:<10} {t['id']}: {t['title']}")
    elif cmd == "unchecked":
        used = {k: sum(int(k) in t["sources"] for t in R.theorems.values()) for k in R.sources}
        for k in sorted(R.sources, key=lambda k: -used[k]):
            s = R.sources[k]
            left = [r for r in s["results"] if not r.get("checked")]
            if left:
                print(f"[{k}] {s['authors']}, {s['title']} (used by {used[k]} theorems): {len(left)} of {len(s['results'])} "
                      f"entries unchecked, {sum(not r['sure'] for r in left)} uncertain")


if __name__ == "__main__":
    main()
