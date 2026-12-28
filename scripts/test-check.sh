#!/usr/bin/env bash
# Test the Lean checker on a tiny project. Needs only Lean. The tiny project is a `module`, like the files of
# this repository: the checker must see the proofs in it.
#
# Adapted from AnabLab/section-conjecture (Apache-2.0).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp "$root/lean-toolchain" .
mkdir scripts
touch scripts/interfaces.txt
export LEAN_PATH="$PWD"
cat > Functoriality.lean <<'LEAN'
module
public import Lean
@[expose] public section
namespace Functoriality

def countdown (a b : Nat) : Nat :=
  if a = 0 then b else countdown (a - 1) (b + 1)
termination_by a
decreasing_by sorry

theorem helper : True := by as_aux_lemma => sorry
theorem caller : True := helper
theorem viaAux : True := by as_aux_lemma => exact helper
def reusesCountdown : Nat := countdown 3 4
def finished (a b : Nat) : Nat :=
  if h : a = 0 then b else finished (a - 1) (b + 1)
termination_by a
decreasing_by omega
private theorem hidden : True := by sorry
theorem viaPrivate : True := hidden
def typed : (fun _ : Nat => Type) (sorry : Nat) := Nat
opaque data : Nat := sorry
theorem ordinary : True := by sorry
theorem proved : finished 0 1 = 1 := by simp [finished]
theorem langlands_functoriality : True := by
  have := countdown 1 2
  have := viaPrivate
  exact caller

end Functoriality
LEAN
lean -o Functoriality.olean Functoriality.lean
lean "$root/scripts/Check.lean"
python3 - "$root/scripts" <<'PY'
import json, sys
from pathlib import Path

sys.path.insert(0, sys.argv[1])
import classify_pr, compare_tasks

p = Path(".lake/check")
tasks = compare_tasks.read(p / "tasks.lock")
decls = classify_pr.read_decls(p / "decls.lock")
goals = classify_pr.read_goals(p / "tasks.lock")
rows = json.loads((p / "sorries.json").read_text())
assert goals == tasks.keys() == {row["name"] for row in rows} <= decls.keys()
expected = {"countdown", "helper", "hidden", "typed", "data", "ordinary"}
assert len(rows) == len(expected) and {n.split(".")[-1] for n in goals} == expected, rows
needed = set((p / "needed.txt").read_text().split())
assert needed == {row["name"] for row in rows if row["needed"]}
assert {n.split(".")[-1] for n in needed} == {"countdown", "helper", "hidden"}, needed
errors = compare_tasks.errors({}, tasks)
assert len(errors) == 3 and any("new definition with sorry: Functoriality.countdown." in e for e in errors), errors
why = classify_pr.reasons(["Functoriality.lean"], set(), {}, decls, set(), goals, [])
assert "adds the open goal Functoriality.countdown" in why, why
state = {d["name"].split(".")[-1]: d["state"] for d in json.loads((p / "decls.json").read_text())}
assert state["ordinary"] == state["countdown"] == "open", state
assert state["caller"] == state["viaPrivate"] == state["langlands_functoriality"] == "reduced", state
assert state["proved"] == state["finished"] == "done", state
PY

# No lock entry can safely represent these.
cat >> Functoriality.lean <<'LEAN'
structure Holder where
  field : Nat := sorry
def _hiddenData : Nat := sorry
theorem mentions : _hiddenData = _hiddenData := rfl
theorem later.eq_2 : True := sorry
def later : Nat := 0
def «two words» : Nat := sorry
axiom forbidden : True
theorem usesForbidden : True := forbidden
LEAN
lean -o Functoriality.olean Functoriality.lean
if lean "$root/scripts/Check.lean" > result 2>&1; then
  echo "The checker accepted a hidden sorry"
  exit 1
fi
grep -F 'untracked sorry in auxiliary declaration Holder.field._default' result
grep -F 'untracked sorry in auxiliary declaration _hiddenData' result
grep -F 'untracked sorry in auxiliary declaration later.eq_2' result
grep -F 'open goal name contains whitespace: «two words»' result
grep -F 'usesForbidden depends on axiom forbidden' result
echo "The checker works."
