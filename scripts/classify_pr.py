#!/usr/bin/env python3
"""Can this pull request merge without a review? (Run by CI on the merge commit.)

    scripts/classify_pr.py BASE_DIR PR_DIR

BASE_DIR holds decls.lock, tasks.lock and main.sha as published by CI on main; PR_DIR is .lake/check
after scripts/check.sh. Run in a checkout of the pull request's merge commit (HEAD^1 is main) in which the
commit in main.sha can be fetched.

A pull request is "proof-only" when
  * it changes only unprotected Lean files of the project and notes in roadmap/notes; with a Lean file, it may
    also set `status: done` in the file of a task that is not shared,
  * every declaration of main is still there with the same statement and, for definitions, the same
    body, and
  * it adds no open goal (`sorry`).
It may add lemmas and definitions: Lean checks their proofs, and the statements that matter are already on
main. CI has then verified all that matters, so the pull request needs no review (see
scripts/review_gate.py). Anything unclear counts as not proof-only.

Right after a merge, CI on main is still busy, and BASE_DIR holds an older state. If main has changed the same files
since then, this waits for the new state, at most WAIT minutes. Nothing would look at the pull request again later.

Prints the reasons. With GITHUB_OUTPUT set, also writes proof_only=true|false. Always exits 0.

Adapted from AnabLab/section-conjecture (Apache-2.0).
"""
import os
import re
import subprocess
import sys
import time

from common import REPO

WAIT = 25
ROOT_FILE = "Functoriality.lean"
LEAN = re.compile(r"Functoriality/[\w/]+\.lean")
NOTES = re.compile(r"roadmap/notes/[\w-]+\.md")  # nothing depends on them
TASK = re.compile(r"roadmap/tasks/[\w-]+\.md")


def owned_patterns(path):
    with open(path) as f:
        return [l.split()[0] for l in f if l.strip() and not l.startswith("#")]


def protected(path, patterns):
    return any(path.startswith(p[1:]) if p.endswith("/") else path == p[1:] for p in patterns)


def module(path):
    return path[:-len(".lean")].replace("/", ".")


def comparable(a, b):
    """Whether two stable hashes exist and were computed in the same way: `2:HASH`."""
    return bool(a and b) and a.rpartition(":")[0] == b.rpartition(":")[0]


def read_decls(path):
    """name -> (module, kind, hash, stable hash or None). The stable hash ignores proofs and the names that
    Lean gives to helper definitions (scripts/Check.lean)."""
    out = {}
    with open(path) as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) in (4, 5):
                out[parts[3]] = (*parts[:3], parts[4] if len(parts) == 5 else None)
    return out


def read_goals(path):
    with open(path) as f:
        return {line.split()[0] for line in f if line.strip()}


def reasons(files, main_moved, base, pr, base_goals, pr_goals, patterns):
    """Why the pull request is not proof-only; empty if it is.

    files: changed by the pull request; main_moved: changed on main since the published locks."""
    out = []
    for f in files:
        if f != ROOT_FILE and not LEAN.fullmatch(f) and not NOTES.fullmatch(f):
            out.append(f"changes {f}, which is neither a Lean file of the project nor a note")
        elif protected(f, patterns):
            out.append(f"changes the protected file {f}")
    stale = {f for f in files if f in main_moved and f != ROOT_FILE}
    if stale:
        out.append(f"main changed {', '.join(sorted(stale))} since its last CI run, "
                   "so a comparison is not possible yet")
    if out:
        return out
    moved = {module(f) for f in main_moved if f.endswith(".lean")}
    touched = {module(f) for f in files if f.endswith(".lean")}
    for name, (mod, kind, h, stable) in base.items():
        if mod in moved:
            continue  # main itself changed this file; the pull request did not
        if name not in pr:
            out.append(f"removes {kind} {name}")
        elif pr[name][1] != kind or (pr[name][3] != stable if comparable(pr[name][3], stable)
                                     else pr[name][2] != h):
            out.append(f"changes {kind} {name}")
    for name in sorted(pr_goals - base_goals):
        if pr.get(name, ("",))[0] in touched or name not in pr:
            out.append(f"adds the open goal {name}")
    return out


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True).stdout


def show(commit, path):
    """A file at a commit; empty if it is not there."""
    try:
        return git("show", f"{commit}:{path}")
    except subprocess.CalledProcessError:
        return ""


def finishes(old, new):
    """Whether a task file changes only in that it says `status: done` now. Shared tasks are closed by a maintainer."""
    (old_head, _, old_text), (head, _, text) = (t.partition("\n---\n") for t in (old, new))
    old_lines, new_lines = old_head.split("\n"), head.split("\n")

    def rest(head_lines):
        return [l for l in head_lines if not l.startswith("status:")]
    return (text == old_text and rest(new_lines) == rest(old_lines) and "status: done" in new_lines
            and not any(l.startswith("shared:") for l in old_lines))


def fetch_state(name, base_dir):
    """Put a state that CI on main has published into base_dir. False if there is none (yet)."""
    r = subprocess.run(["gh", "release", "download", "check-main", "--repo", REPO, "--pattern", name, "--output", "-"],
                       capture_output=True)
    return (r.returncode == 0 and bool(r.stdout)
            and subprocess.run(["tar", "-xzf", "-", "-C", base_dir], input=r.stdout, capture_output=True).returncode == 0)


def classify(base_dir, pr_dir, sleep=time.sleep):
    """The reasons why a pull request is not proof-only, if need be from a newer state of main."""
    why = compare(base_dir, pr_dir)
    for i in range(2 * WAIT):
        if len(why) != 1 or not why[0].startswith("main changed "):
            break
        if i == 0:
            print("Waiting for CI on main, which has just changed the same files.", flush=True)
        else:
            sleep(30)
        # When several pull requests merge at once, only the last commit gets a state.
        sha = git("rev-parse", "HEAD^1").strip()
        if fetch_state(f"check-{sha}.tar.gz", base_dir) or fetch_state("check.tar.gz", base_dir):
            why = compare(base_dir, pr_dir)
    return why


def compare(base_dir, pr_dir):
    try:
        with open(os.path.join(base_dir, "main.sha")) as f:
            sha = f.read().strip()
        if not re.fullmatch(r"[0-9a-f]{40}", sha):
            raise ValueError("bad main.sha")
        files = git("diff", "--name-only", "--no-renames", "HEAD^1", "HEAD").splitlines()
        if any(LEAN.fullmatch(f) for f in files):  # the work and the end of its task go together
            files = [f for f in files if not (TASK.fullmatch(f) and finishes(show("HEAD^1", f), show("HEAD", f)))]
        # Only for CI's shallow checkout: in a full one, --depth would cut off the history.
        depth = ["--depth=1"] if git("rev-parse", "--is-shallow-repository").strip() == "true" else []
        git("fetch", "-q", *depth, "origin", sha)
        moved = set(git("diff", "--name-only", "--no-renames", sha, "HEAD^1").splitlines())
        return reasons(files, moved,
                       read_decls(os.path.join(base_dir, "decls.lock")),
                       read_decls(os.path.join(pr_dir, "decls.lock")),
                       read_goals(os.path.join(base_dir, "tasks.lock")),
                       read_goals(os.path.join(pr_dir, "tasks.lock")),
                       owned_patterns(".github/CODEOWNERS"))
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        return [f"could not compare with main ({e})"]


def main(base_dir, pr_dir):
    why = classify(base_dir, pr_dir)
    if why:
        print("This pull request needs a review:")
        for w in why[:20]:
            print(f"  - it {w}" if not w.startswith(("main ", "could ")) else f"  - {w}")
        if len(why) > 20:
            print(f"  - and {len(why) - 20} more")
    else:
        print("No review needed: no existing statement or definition changed and no open goal was added.")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"proof_only={'false' if why else 'true'}\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
