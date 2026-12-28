#!/usr/bin/env bash
# Run the repository checks that CI runs, after `lake build`:
#
#   scripts/check.sh [MAIN_TASKS_LOCK]
#
# 1. scripts/Check.lean: only the standard axioms (plus sorryAx), lists the open goals, writes the
#    hashes of the frozen statements and the state of every declaration to .lake/check.
# 2. The frozen statements match scripts/interfaces.lock.
# 3. If MAIN_TASKS_LOCK is given: no open goal of main, and no definition such a goal uses, changed.
# 4. scripts/check-sources.sh: no kernel bypasses and no compile-time code.
# 5. scripts/roadmap.py check: the roadmap is consistent, and the Lean names in it exist.
#
# Adapted from AnabLab/section-conjecture (Apache-2.0).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
status=0

echo ">> scripts/Check.lean"
# With every file of the project imported, so that all of them are checked.
mkdir -p .lake/check
{ find Functoriality -name '*.lean' | LC_ALL=C sort | sed 's#\.lean$##; s#/#.#g; s#^#import #'
  cat scripts/Check.lean; } > .lake/check/Check.lean
lake env lean .lake/check/Check.lean

echo ">> frozen statements"
if ! diff -u scripts/interfaces.lock .lake/check/interfaces.lock; then
  echo "::error::a frozen statement or a definition it uses changed (see diff above)."
  echo "Only a code owner may change scripts/interfaces.lock."
  status=1
fi

if [ $# -ge 1 ] && [ -f "$1" ]; then
  echo ">> open goals"
  python3 scripts/compare_tasks.py "$1" .lake/check/tasks.lock .lake/check/decls.lock || status=1
fi

echo ">> forbidden constructs"
scripts/check-sources.sh || status=1

echo ">> roadmap"
python3 scripts/roadmap.py check || status=1

echo ">> open goals: $(wc -l < .lake/check/tasks.lock)"
exit $status
