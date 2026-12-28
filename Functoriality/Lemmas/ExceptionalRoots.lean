/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# The root systems of type E₆, E₇ and E₈ in simple root coordinates

The paper writes roots and coweights of type E by their coordinates in the simple roots, with this numbering of the
nodes: node `0` is the branch node, and the arms are `1`, then `2, 3`, then `4, 5` (type E₆), `4, 5, 6` (type E₇) or
`4, 5, 6, 7` (type E₈). The string of digits `63425432` is the highest root of E₈.

`E8.cartan`, `E7.cartan` and `E6.cartan` are the Cartan matrices in this numbering, and the first lemmas compare them
with Mathlib's matrices, which follow Bourbaki. These root systems are simply laced: the roots are the integral vectors
`v` with `v ⬝ C v = 2`, so counting roots is counting solutions of a positive definite quadratic equation.

## Counting roots

The proof uses many counts of roots with prescribed coefficients. The ones below are used for the dimensions of
unipotent radicals and of orbits. They were checked by computer before they were stated here.
-/

@[expose] public section

open Matrix

namespace Functoriality

namespace E8

/-- The Cartan matrix of type E₈, with node `0` the branch node and arms `1`; `2, 3`; `4, 5, 6, 7`. -/
def cartan : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2, -1, -1,  0, -1,  0,  0,  0;
     -1,  2,  0,  0,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0,  0, -1,  2,  0,  0,  0,  0;
     -1,  0,  0,  0,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

/-- The numbering of the nodes in Mathlib and Bourbaki, as a function of the numbering used here. -/
def toBourbaki : Fin 8 → Fin 8 := ![3, 1, 2, 0, 4, 5, 6, 7]

theorem cartan_eq_submatrix : cartan = (CartanMatrix.E 8).submatrix toBourbaki toBourbaki := by decide

/-- The integral bilinear form of the root lattice in simple root coordinates. -/
def form (v w : Fin 8 → ℤ) : ℤ := v ⬝ᵥ cartan *ᵥ w

/-- The roots of type E₈: the vectors of norm two in the root lattice. -/
def IsRoot (v : Fin 8 → ℤ) : Prop := form v v = 2

instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (form v v = 2))

/-- The highest root of type E₈. -/
def highestRoot : Fin 8 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2]

theorem isRoot_highestRoot : IsRoot highestRoot := by decide

/-- The highest root pairs to one with the simple root at the end of the long arm and to zero with the others. -/
theorem cartan_mulVec_highestRoot : cartan *ᵥ highestRoot = ![0, 0, 0, 0, 0, 0, 0, 1] := by decide

end E8

namespace E7

/-- The Cartan matrix of type E₇, with node `0` the branch node and arms `1`; `2, 3`; `4, 5, 6`. -/
def cartan : Matrix (Fin 7) (Fin 7) ℤ := E8.cartan.submatrix Fin.castSucc Fin.castSucc

/-- The numbering of the nodes in Mathlib and Bourbaki, as a function of the numbering used here. -/
def toBourbaki : Fin 7 → Fin 7 := ![3, 1, 2, 0, 4, 5, 6]

theorem cartan_eq_submatrix : cartan = (CartanMatrix.E 7).submatrix toBourbaki toBourbaki := by decide

/-- The integral bilinear form of the root lattice in simple root coordinates. -/
def form (v w : Fin 7 → ℤ) : ℤ := v ⬝ᵥ cartan *ᵥ w

/-- The roots of type E₇: the vectors of norm two in the root lattice. -/
def IsRoot (v : Fin 7 → ℤ) : Prop := form v v = 2

instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (form v v = 2))

/-- The highest root of type E₇. -/
def highestRoot : Fin 7 → ℤ := ![4, 2, 3, 2, 3, 2, 1]

theorem isRoot_highestRoot : IsRoot highestRoot := by decide

end E7

namespace E6

/-- The Cartan matrix of type E₆, with node `0` the branch node and arms `1`; `2, 3`; `4, 5`. -/
def cartan : Matrix (Fin 6) (Fin 6) ℤ := E7.cartan.submatrix Fin.castSucc Fin.castSucc

/-- The numbering of the nodes in Mathlib and Bourbaki, as a function of the numbering used here. -/
def toBourbaki : Fin 6 → Fin 6 := ![3, 1, 2, 0, 4, 5]

theorem cartan_eq_submatrix : cartan = (CartanMatrix.E 6).submatrix toBourbaki toBourbaki := by decide

/-- The integral bilinear form of the root lattice in simple root coordinates. -/
def form (v w : Fin 6 → ℤ) : ℤ := v ⬝ᵥ cartan *ᵥ w

/-- The roots of type E₆: the vectors of norm two in the root lattice. -/
def IsRoot (v : Fin 6 → ℤ) : Prop := form v v = 2

instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (form v v = 2))

/-- The highest root of type E₆. -/
def highestRoot : Fin 6 → ℤ := ![3, 2, 2, 1, 2, 1]

theorem isRoot_highestRoot : IsRoot highestRoot := by decide

end E6

/-! ### Counting roots -/

/-- The unipotent radical of the maximal parabolic subgroup of E₈ at the end of the long arm has a Heisenberg structure:
`56` roots with coefficient one and one root with coefficient two. Used for Theorems 36.5 and 40.6. -/
theorem E8.ncard_roots_node7 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1}.ncard = 56 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 2}.ncard = 1 := by
  sorry

/-- The grading of E₈ by the coefficient at node `6` has `54`, `27` and `2` roots in degrees one, two and three. Used
for Theorem 43.4. -/
theorem E8.ncard_roots_node6 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 1}.ncard = 54 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 2}.ncard = 27 ∧
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 3}.ncard = 2 := by
  sorry

/-- The grading of E₇ by the coefficient at node `3` has `32` roots in degree one and one root in degree two. Used for
Theorem 36.5. -/
theorem E7.ncard_roots_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 1}.ncard = 32 ∧ {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 2}.ncard = 1 := by
  sorry

/-- Of the `27` roots of E₇ with coefficient one at node `6`, exactly `10` have coefficient zero at node `3`, exactly
`16` have coefficient one there, and only the highest root has coefficient two. Used for Theorem 20.11. -/
theorem E7.ncard_roots_node6_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 0}.ncard = 10 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 1}.ncard = 16 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2} = {E7.highestRoot} := by
  sorry

/-- The positive roots of E₆ outside the subsystem D₄ on the nodes `0, 1, 2, 4` fall into three sets of eight, by their
coefficients at the nodes `3` and `5`. Used for Theorem 21.7. -/
theorem E6.ncard_roots_outside_D4 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 0}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 0 ∧ v 5 = 1}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 1}.ncard = 8 := by
  sorry

/-- The coefficients of a root of E₈ are bounded by those of the highest root. This makes all counts above finite. -/
theorem E8.IsRoot.abs_le {v : Fin 8 → ℤ} (hv : E8.IsRoot v) (i : Fin 8) : |v i| ≤ E8.highestRoot i := by
  sorry

/-! ### Orthogonal roots and dominant coweights -/

/-- Three pairwise orthogonal roots of E₇, which give three commuting copies of `SL₂`. Used for Theorems 20.9 and
20.13. -/
theorem E7.orthogonal_roots :
    E7.IsRoot ![2, 1, 1, 0, 2, 2, 1] ∧ E7.form ![0, 0, 0, 0, 0, 0, 1] ![2, 1, 1, 0, 2, 2, 1] = 0 ∧
      E7.form ![0, 0, 0, 0, 0, 0, 1] E7.highestRoot = 0 ∧ E7.form ![2, 1, 1, 0, 2, 2, 1] E7.highestRoot = 0 := by
  decide

/-- If `θ` is the highest root of E₈ and `β = θ - α₇`, then `β` is a root and `θ + β` is the fundamental weight at node
`6`. Used for Theorem 45.4. -/
theorem E8.highestRoot_add_beta :
    E8.IsRoot (E8.highestRoot - Pi.single 7 1) ∧
      E8.cartan *ᵥ (E8.highestRoot + (E8.highestRoot - Pi.single 7 1)) = Pi.single 6 1 := by
  decide

/-- A dominant coweight `κ` of E₈ pairs to at most one with the highest root of the subsystem E₆ exactly when it is
supported on the nodes `3`, `5`, `6`, `7`, with `κ₃ + κ₅ ≤ 1`. Used for Theorem 45.12. -/
theorem E8.pairing_highestRoot_E6_le_one_iff (κ : Fin 8 → ℕ) :
    3 * κ 0 + 2 * κ 1 + 2 * κ 2 + κ 3 + 2 * κ 4 + κ 5 ≤ 1 ↔
      κ 0 = 0 ∧ κ 1 = 0 ∧ κ 2 = 0 ∧ κ 4 = 0 ∧ κ 3 + κ 5 ≤ 1 := by
  omega

/-- In type E₆ let `Θ` be the highest root, `θ = 211010` and `δ = 101111`. The coweights `q (Θ + δ)` and
`q (Θ + δ) + Θ` are dominant and pair to at most one with `θ`. Used for Theorem 23.4. -/
theorem E6.dominant_family (q : ℕ) (ε : ℤ) (hε : ε = 0 ∨ ε = 1) :
    let μ : Fin 6 → ℤ := (q : ℤ) • (E6.highestRoot + ![1, 0, 1, 1, 1, 1]) + ε • E6.highestRoot
    (∀ j, 0 ≤ (E6.cartan *ᵥ μ) j) ∧ E6.form ![2, 1, 1, 0, 1, 0] μ ≤ 1 := by
  intro μ
  have h : E6.cartan *ᵥ μ = ![0, ε, 0, q, 0, q] := by
    rw [show μ = (q : ℤ) • (E6.highestRoot + ![1, 0, 1, 1, 1, 1]) + ε • E6.highestRoot from rfl, mulVec_add,
      mulVec_smul, mulVec_smul,
      show E6.cartan *ᵥ (E6.highestRoot + ![1, 0, 1, 1, 1, 1]) = ![0, 0, 0, 1, 0, 1] by decide,
      show E6.cartan *ᵥ E6.highestRoot = ![0, 1, 0, 0, 0, 0] by decide]
    ext j
    fin_cases j <;> simp
  constructor
  · intro j
    rw [h]
    fin_cases j <;> simp
    omega
  · rw [E6.form, h]
    simp [dotProduct, Fin.sum_univ_succ]
    omega

end Functoriality
