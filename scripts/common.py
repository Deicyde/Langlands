"""What the scripts share: the repository, `gh`, and the pieces of issue texts that they read back."""
import datetime as dt
import json
import os
import re
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "Deicyde/Langlands")
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# In issues for open goals: the file of the goal.
WHERE = re.compile(r"\*\*Where:\*\* \[([^\]:]+):(\d+)\]")
# In issues that sync_issues.py maintains: the open goal, or the file in roadmap/tasks.
GOAL = re.compile(r"<!-- goal: (\S+) -->")
TASK = re.compile(r"<!-- task: (\S+) -->")


def gh(*args, stdin=None):
    # Bytes: text mode would turn a lone CR into the end of a line, and scripts/review_gate.py compares diffs.
    r = subprocess.run(["gh", *args], capture_output=True, input=None if stdin is None else stdin.encode())
    if r.returncode:
        raise RuntimeError(f"gh {' '.join(args[:4])}: {r.stderr.decode(errors='replace').strip()}")
    return r.stdout.decode("utf-8", "surrogateescape")


def lines(path, items=".[]"):
    """All pages of a REST list, as a list."""
    # Not splitlines(): a title or comment may contain U+0085, which would cut the JSON in two.
    return [json.loads(l) for l in gh("api", "--paginate", path, "--jq", items).split("\n") if l.strip()]


def time_of(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def now():
    return dt.datetime.now(dt.timezone.utc)
