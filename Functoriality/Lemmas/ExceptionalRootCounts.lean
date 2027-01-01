/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SimplyLacedRoots
public import Functoriality.Lemmas.ChevalleyTypeE
import Mathlib.Data.Set.Card

/-!
# Counts of roots of type E₆, E₇ and E₈ with prescribed coefficients

These counting statements are stated in `Functoriality/Lemmas/ExceptionalRoots.lean`, whose position in the import
graph does not allow it to use the tables of the positive roots (`Functoriality/Lemmas/SimplyLacedRoots.lean` and
`Functoriality/Lemmas/ChevalleyTypeE.lean`); so their proofs live here. For the types E₆ and E₇ the reduction to the
lists of positive roots is `E6.ncard_isRoot_and` and `E7.ncard_isRoot_and`; for type E₈ it is the counting lemma of
the root table `E8.rootTable`. What remains of each count is a finite check in the table.
-/

@[expose] public section

open Matrix

namespace Functoriality

/-- The roots of the root system of type E₈ are the roots of `E8`, so a count of roots with a property is a count of
roots of the root system. -/
private theorem E8.setIsRoot (p : (Fin 8 → ℤ) → Prop) :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ p v} = {v : Fin 8 → ℤ | E8.rootSystem.IsRoot v ∧ p v} := rfl

/-- The unipotent radical of the maximal parabolic subgroup of E₈ at the end of the long arm has a Heisenberg structure:
`56` roots with coefficient one and one root with coefficient two. Used for Theorems 36.5 and 40.6. -/
theorem E8.ncard_roots_node7 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1}.ncard = 56 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 2}.ncard = 1 := by
  rw [E8.setIsRoot (p := fun v ↦ v 7 = 1), E8.rootTable.ncard_isRoot_and,
    E8.setIsRoot (p := fun v ↦ v 7 = 2), E8.rootTable.ncard_isRoot_and]
  decide +kernel

/-- The grading of E₈ by the coefficient at node `6` has `54`, `27` and `2` roots in degrees one, two and three. Used
for Theorem 43.4. -/
theorem E8.ncard_roots_node6 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 1}.ncard = 54 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 2}.ncard = 27 ∧
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 3}.ncard = 2 := by
  rw [E8.setIsRoot (p := fun v ↦ v 6 = 1), E8.rootTable.ncard_isRoot_and,
    E8.setIsRoot (p := fun v ↦ v 6 = 2), E8.rootTable.ncard_isRoot_and,
    E8.setIsRoot (p := fun v ↦ v 6 = 3), E8.rootTable.ncard_isRoot_and]
  decide +kernel

/-- The grading of E₇ by the coefficient at node `3` has `32` roots in degree one and one root in degree two. Used for
Theorem 36.5. -/
theorem E7.ncard_roots_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 1}.ncard = 32 ∧ {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 2}.ncard = 1 := by
  rw [E7.ncard_isRoot_and, E7.ncard_isRoot_and]
  decide

/-- Of the `27` roots of E₇ with coefficient one at node `6`, exactly `10` have coefficient zero at node `3`, exactly
`16` have coefficient one there, and only the highest root has coefficient two. Used for Theorem 20.11. -/
theorem E7.ncard_roots_node6_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 0}.ncard = 10 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 1}.ncard = 16 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2} = {E7.highestRoot} := by
  refine ⟨by rw [E7.ncard_isRoot_and]; decide, by rw [E7.ncard_isRoot_and]; decide, ?_⟩
  have hmem : E7.highestRoot ∈ {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2} := by decide
  have h₁ : {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2}.ncard = 1 := by
    rw [E7.ncard_isRoot_and]; decide
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h₁
  have hae : a = E7.highestRoot := (Set.mem_singleton_iff.mp (ha ▸ hmem)).symm
  rw [ha, hae]

/-- The positive roots of E₆ outside the subsystem D₄ on the nodes `0, 1, 2, 4` fall into three sets of eight, by their
coefficients at the nodes `3` and `5`. Used for Theorem 21.7. -/
theorem E6.ncard_roots_outside_D4 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 0}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 0 ∧ v 5 = 1}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 1}.ncard = 8 := by
  rw [E6.ncard_isRoot_and, E6.ncard_isRoot_and, E6.ncard_isRoot_and]
  decide

end Functoriality
