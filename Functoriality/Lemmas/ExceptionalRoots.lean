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
import Mathlib.Tactic.Ring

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

private lemma E6.four_mul_form (v : Fin 6 → ℤ) :
    4 * E6.form v v =
      2 * (2 * v 1 - v 0) ^ 2 + 2 * (2 * v 2 - v 0 - v 3) ^ 2 +
      2 * (2 * v 4 - v 0 - v 5) ^ 2 + 2 * (v 0 - v 3 - v 5) ^ 2 +
      (2 * v 3 - v 5) ^ 2 + 3 * v 5 ^ 2 := by
  simp [E6.form, E6.cartan, E7.cartan, E8.cartan, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

private lemma E7.four_mul_form (v : Fin 7 → ℤ) :
    4 * E7.form v v =
      2 * (2 * v 1 - v 0) ^ 2 + 2 * (2 * v 2 - v 0 - v 3) ^ 2 +
      (2 * v 0 - 2 * v 4 - v 3) ^ 2 + (2 * v 4 - 2 * v 5 - v 3) ^ 2 +
      (2 * v 5 - 2 * v 6 - v 3) ^ 2 + 3 * v 3 ^ 2 - 4 * v 3 * v 6 + 4 * v 6 ^ 2 := by
  simp [E7.form, E7.cartan, E8.cartan, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

private lemma E7.one_le_odd_sq (x : ℤ) : 1 ≤ (2 * x - 1) ^ 2 := by
  by_cases hx : x ≤ 0 <;> nlinarith

private lemma ncard_eq_of_range {α : Type*} {n : ℕ} {s : Set α} (f : Fin n → α)
    (hs : s = Set.range f) (hf : Function.Injective f) : s.ncard = n := by
  rw [hs, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_fin]

private def E7.roots61_30 : Fin 10 → (Fin 7 → ℤ)
  | 0 => ![0, 0, 0, 0, 0, 0, 1]
  | 1 => ![0, 0, 0, 0, 0, 1, 1]
  | 2 => ![0, 0, 0, 0, 1, 1, 1]
  | 3 => ![1, 0, 0, 0, 1, 1, 1]
  | 4 => ![1, 0, 1, 0, 1, 1, 1]
  | 5 => ![1, 1, 0, 0, 1, 1, 1]
  | 6 => ![1, 1, 1, 0, 1, 1, 1]
  | 7 => ![2, 1, 1, 0, 1, 1, 1]
  | 8 => ![2, 1, 1, 0, 2, 1, 1]
  | _ => ![2, 1, 1, 0, 2, 2, 1]

private def E7.roots61_31 : Fin 16 → (Fin 7 → ℤ)
  | 0  => ![1, 0, 1, 1, 1, 1, 1]
  | 1  => ![1, 1, 1, 1, 1, 1, 1]
  | 2  => ![2, 1, 1, 1, 1, 1, 1]
  | 3  => ![2, 1, 1, 1, 2, 1, 1]
  | 4  => ![2, 1, 1, 1, 2, 2, 1]
  | 5  => ![2, 1, 2, 1, 1, 1, 1]
  | 6  => ![2, 1, 2, 1, 2, 1, 1]
  | 7  => ![2, 1, 2, 1, 2, 2, 1]
  | 8  => ![3, 1, 2, 1, 2, 1, 1]
  | 9  => ![3, 1, 2, 1, 2, 2, 1]
  | 10 => ![3, 1, 2, 1, 3, 2, 1]
  | 11 => ![3, 2, 2, 1, 2, 1, 1]
  | 12 => ![3, 2, 2, 1, 2, 2, 1]
  | 13 => ![3, 2, 2, 1, 3, 2, 1]
  | 14 => ![4, 2, 2, 1, 3, 2, 1]
  | _  => ![4, 2, 3, 1, 3, 2, 1]

private def E6.roots31_50 : Fin 8 → (Fin 6 → ℤ) :=
  ![![0, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 0],
    ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0], ![2, 1, 1, 1, 1, 0], ![2, 1, 2, 1, 1, 0]]

private def E6.roots30_51 : Fin 8 → (Fin 6 → ℤ) :=
  ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 1],
    ![1, 1, 0, 0, 1, 1], ![1, 1, 1, 0, 1, 1], ![2, 1, 1, 0, 1, 1], ![2, 1, 1, 0, 2, 1]]

private def E6.roots31_51 : Fin 8 → (Fin 6 → ℤ) :=
  ![![1, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 1, 1], ![2, 1, 1, 1, 2, 1],
    ![2, 1, 2, 1, 1, 1], ![2, 1, 2, 1, 2, 1], ![3, 1, 2, 1, 2, 1], ![3, 2, 2, 1, 2, 1]]

private def E6.hash (v : Fin 6 → ℤ) : ℤ := v 0 + 8 * v 1 + 64 * v 2 + 512 * v 4

private def E7.hash (v : Fin 7 → ℤ) : ℤ := v 0 + 8 * v 1 + 64 * v 2 + 512 * v 4 + 4096 * v 5

private lemma E6.fun_eq {v : Fin 6 → ℤ} {a0 a1 a2 a3 a4 a5 : ℤ}
    (h0 : v 0 = a0) (h1 : v 1 = a1) (h2 : v 2 = a2) (h3 : v 3 = a3) (h4 : v 4 = a4) (h5 : v 5 = a5) :
    ![a0, a1, a2, a3, a4, a5] = v := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

private lemma E7.fun_eq {v : Fin 7 → ℤ} {a0 a1 a2 a3 a4 a5 a6 : ℤ}
    (h0 : v 0 = a0) (h1 : v 1 = a1) (h2 : v 2 = a2) (h3 : v 3 = a3) (h4 : v 4 = a4) (h5 : v 5 = a5)
    (h6 : v 6 = a6) :
    ![a0, a1, a2, a3, a4, a5, a6] = v := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6]

private lemma E7.isRoot_iff (v : Fin 7 → ℤ) :
    E7.IsRoot v ↔
      2 * (2 * v 1 - v 0) ^ 2 + 2 * (2 * v 2 - v 0 - v 3) ^ 2 +
      (2 * v 0 - 2 * v 4 - v 3) ^ 2 + (2 * v 4 - 2 * v 5 - v 3) ^ 2 +
      (2 * v 5 - 2 * v 6 - v 3) ^ 2 + 3 * v 3 ^ 2 - 4 * v 3 * v 6 + 4 * v 6 ^ 2 = 8 := by
  rw [E7.IsRoot, ← E7.four_mul_form]
  omega

private lemma E7.ncard_roots61_30 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 0}.ncard = 10 := by
  refine ncard_eq_of_range E7.roots61_30 ?_
    (Function.Injective.of_comp (f := E7.hash) (by decide))
  ext v
  constructor
  · rintro ⟨hv, h6, h3⟩
    have hq := E7.four_mul_form v
    rw [hv, h6, h3] at hq
    have hsum : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0) ^ 2 +
        2 * (v 0 - v 4) ^ 2 + 2 * (v 4 - v 5) ^ 2 + 2 * (v 5 - 1) ^ 2 = 2 := by
      linarith
    have hv5_bd : -1 ≤ v 5 - 1 ∧ v 5 - 1 ≤ 1 := ⟨by nlinarith only [hsum], by nlinarith only [hsum]⟩
    have hv5 : v 5 = 0 ∨ v 5 = 1 ∨ v 5 = 2 := by omega
    rcases hv5 with h5 | h5 | h5
    · have hv4 : v 4 = 0 := by nlinarith only [hsum, h5]
      have hv0 : v 0 = 0 := by nlinarith only [hsum, h5, hv4]
      have hv1 : v 1 = 0 := by nlinarith only [hsum, h5, hv4, hv0]
      have hv2 : v 2 = 0 := by nlinarith only [hsum, h5, hv4, hv0]
      exact ⟨0, E7.fun_eq hv0 hv1 hv2 h3 hv4 h5 h6⟩
    · have hv4_bd : -1 ≤ v 4 - 1 ∧ v 4 - 1 ≤ 1 := ⟨by nlinarith only [hsum, h5], by nlinarith only [hsum, h5]⟩
      have hv4 : v 4 = 0 ∨ v 4 = 1 ∨ v 4 = 2 := by omega
      rcases hv4 with h4 | h4 | h4
      · have hv0 : v 0 = 0 := by nlinarith only [hsum, h5, h4]
        have hv1 : v 1 = 0 := by nlinarith only [hsum, h5, h4, hv0]
        have hv2 : v 2 = 0 := by nlinarith only [hsum, h5, h4, hv0]
        exact ⟨1, E7.fun_eq hv0 hv1 hv2 h3 h4 h5 h6⟩
      · have hv0_bd : -1 ≤ v 0 - 1 ∧ v 0 - 1 ≤ 1 :=
          ⟨by nlinarith only [hsum, h5, h4], by nlinarith only [hsum, h5, h4]⟩
        have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
        rcases hv0 with h0 | h0 | h0
        · have hv1 : v 1 = 0 := by nlinarith only [hsum, h5, h4, h0]
          have hv2 : v 2 = 0 := by nlinarith only [hsum, h5, h4, h0]
          exact ⟨2, E7.fun_eq h0 hv1 hv2 h3 h4 h5 h6⟩
        · have hv1_bd : -1 ≤ 2 * v 1 - 1 ∧ 2 * v 1 - 1 ≤ 1 :=
            ⟨by nlinarith only [hsum, h5, h4, h0], by nlinarith only [hsum, h5, h4, h0]⟩
          have hv2_bd : -1 ≤ 2 * v 2 - 1 ∧ 2 * v 2 - 1 ≤ 1 :=
            ⟨by nlinarith only [hsum, h5, h4, h0], by nlinarith only [hsum, h5, h4, h0]⟩
          have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
          have hv2 : v 2 = 0 ∨ v 2 = 1 := by omega
          rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
          · exact ⟨3, E7.fun_eq h0 h1 h2 h3 h4 h5 h6⟩
          · exact ⟨4, E7.fun_eq h0 h1 h2 h3 h4 h5 h6⟩
          · exact ⟨5, E7.fun_eq h0 h1 h2 h3 h4 h5 h6⟩
          · exact ⟨6, E7.fun_eq h0 h1 h2 h3 h4 h5 h6⟩
        · have hv1 : v 1 = 1 := by nlinarith only [hsum, h5, h4, h0]
          have hv2 : v 2 = 1 := by nlinarith only [hsum, h5, h4, h0]
          exact ⟨7, E7.fun_eq h0 hv1 hv2 h3 h4 h5 h6⟩
      · have hv0 : v 0 = 2 := by nlinarith only [hsum, h5, h4]
        have hv1 : v 1 = 1 := by nlinarith only [hsum, h5, h4, hv0]
        have hv2 : v 2 = 1 := by nlinarith only [hsum, h5, h4, hv0]
        exact ⟨8, E7.fun_eq hv0 hv1 hv2 h3 h4 h5 h6⟩
    · have hv4 : v 4 = 2 := by nlinarith only [hsum, h5]
      have hv0 : v 0 = 2 := by nlinarith only [hsum, h5, hv4]
      have hv1 : v 1 = 1 := by nlinarith only [hsum, h5, hv4, hv0]
      have hv2 : v 2 = 1 := by nlinarith only [hsum, h5, hv4, hv0]
      exact ⟨9, E7.fun_eq hv0 hv1 hv2 h3 hv4 h5 h6⟩
  · rintro ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, E7.isRoot_iff]
    fin_cases k <;> decide

private lemma E7.ncard_roots61_31 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 1}.ncard = 16 := by
  refine ncard_eq_of_range E7.roots61_31 ?_
    (Function.Injective.of_comp (f := E7.hash) (by decide))
  ext v
  constructor
  · rintro ⟨hv, h6, h3⟩
    have hq := E7.four_mul_form v
    rw [hv, h6, h3] at hq
    have ho5 : 1 ≤ (2 * v 5 - 3) ^ 2 := by
      simpa [show 2 * (v 5 - 1) - 1 = 2 * v 5 - 3 by ring] using E7.one_le_odd_sq (v 5 - 1)
    have ho4 : 1 ≤ (2 * v 4 - 2 * v 5 - 1) ^ 2 := by
      simpa [show 2 * (v 4 - v 5) - 1 = 2 * v 4 - 2 * v 5 - 1 by ring] using E7.one_le_odd_sq (v 4 - v 5)
    have ho0 : 1 ≤ (2 * v 0 - 2 * v 4 - 1) ^ 2 := by
      simpa [show 2 * (v 0 - v 4) - 1 = 2 * v 0 - 2 * v 4 - 1 by ring] using E7.one_le_odd_sq (v 0 - v 4)
    have h5_bd : -1 ≤ 2 * v 5 - 3 ∧ 2 * v 5 - 3 ≤ 1 :=
      ⟨by nlinarith only [hq, ho4, ho0], by nlinarith only [hq, ho4, ho0]⟩
    have h4_bd : -1 ≤ 2 * v 4 - 2 * v 5 - 1 ∧ 2 * v 4 - 2 * v 5 - 1 ≤ 1 :=
      ⟨by nlinarith only [hq, ho5, ho0], by nlinarith only [hq, ho5, ho0]⟩
    have h0_bd : -1 ≤ 2 * v 0 - 2 * v 4 - 1 ∧ 2 * v 0 - 2 * v 4 - 1 ≤ 1 :=
      ⟨by nlinarith only [hq, ho5, ho4], by nlinarith only [hq, ho5, ho4]⟩
    have hv5 : v 5 = 1 ∨ v 5 = 2 := by omega
    have hv4 : v 4 = v 5 ∨ v 4 = v 5 + 1 := by omega
    have hv0 : v 0 = v 4 ∨ v 0 = v 4 + 1 := by omega
    have h12 : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - 1) ^ 2 = 1 := by
      have : (2 * v 5 - 3) ^ 2 = 1 := by rcases hv5 with h | h <;> rw [h] <;> ring
      have : (2 * v 4 - 2 * v 5 - 1) ^ 2 = 1 := by rcases hv4 with h | h <;> rw [h] <;> ring
      have : (2 * v 0 - 2 * v 4 - 1) ^ 2 = 1 := by rcases hv0 with h | h <;> rw [h] <;> ring
      linarith
    have h1_bd : -1 ≤ 2 * v 1 - v 0 ∧ 2 * v 1 - v 0 ≤ 1 :=
      ⟨by nlinarith only [h12], by nlinarith only [h12]⟩
    have h2_bd : -1 ≤ 2 * v 2 - v 0 - 1 ∧ 2 * v 2 - v 0 - 1 ≤ 1 :=
      ⟨by nlinarith only [h12], by nlinarith only [h12]⟩
    rcases hv5 with h5 | h5
    · rcases hv4 with h4 | h4
      · rcases hv0 with h0 | h0
        · have h2 : v 2 = 1 := by nlinarith only [h12, h0, h4, h5]
          have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
          rcases hv1 with h1 | h1
          · exact ⟨0, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨1, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
        · have h1 : v 1 = 1 := by nlinarith only [h12, h0, h4, h5]
          have hv2 : v 2 = 1 ∨ v 2 = 2 := by omega
          rcases hv2 with h2 | h2
          · exact ⟨2, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨5, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
      · rcases hv0 with h0 | h0
        · have h1 : v 1 = 1 := by nlinarith only [h12, h0, h4, h5]
          have hv2 : v 2 = 1 ∨ v 2 = 2 := by omega
          rcases hv2 with h2 | h2
          · exact ⟨3, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨6, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
        · have h2 : v 2 = 2 := by nlinarith only [h12, h0, h4, h5]
          have hv1 : v 1 = 1 ∨ v 1 = 2 := by omega
          rcases hv1 with h1 | h1
          · exact ⟨8, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨11, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
    · rcases hv4 with h4 | h4
      · rcases hv0 with h0 | h0
        · have h1 : v 1 = 1 := by nlinarith only [h12, h0, h4, h5]
          have hv2 : v 2 = 1 ∨ v 2 = 2 := by omega
          rcases hv2 with h2 | h2
          · exact ⟨4, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨7, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
        · have h2 : v 2 = 2 := by nlinarith only [h12, h0, h4, h5]
          have hv1 : v 1 = 1 ∨ v 1 = 2 := by omega
          rcases hv1 with h1 | h1
          · exact ⟨9, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨12, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
      · rcases hv0 with h0 | h0
        · have h2 : v 2 = 2 := by nlinarith only [h12, h0, h4, h5]
          have hv1 : v 1 = 1 ∨ v 1 = 2 := by omega
          rcases hv1 with h1 | h1
          · exact ⟨10, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨13, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
        · have h1 : v 1 = 2 := by nlinarith only [h12, h0, h4, h5]
          have hv2 : v 2 = 2 ∨ v 2 = 3 := by omega
          rcases hv2 with h2 | h2
          · exact ⟨14, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
          · exact ⟨15, E7.fun_eq (by omega) h1 h2 h3 (by omega) h5 h6⟩
  · rintro ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, E7.isRoot_iff]
    fin_cases k <;> decide

private lemma E6.ncard_roots31_50 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 0}.ncard = 8 := by
  refine ncard_eq_of_range E6.roots31_50 ?_
    (Function.Injective.of_comp (f := E6.hash) (by decide))
  ext v
  constructor
  · rintro ⟨hv, h3, h5⟩
    have hq := E6.four_mul_form v
    rw [hv, h3, h5] at hq
    have hsum : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - 1) ^ 2 +
        (2 * v 4 - v 0) ^ 2 + (v 0 - 1) ^ 2 = 2 := by linarith
    have h0_bd : -1 ≤ v 0 - 1 ∧ v 0 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
    rcases hv0 with h0 | h0 | h0
    · have h1 : v 1 = 0 := by nlinarith
      have h4 : v 4 = 0 := by nlinarith
      have h2_bd : -1 ≤ 2 * v 2 - 1 ∧ 2 * v 2 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv2 : v 2 = 0 ∨ v 2 = 1 := by omega
      rcases hv2 with h2 | h2
      · exact ⟨0, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨1, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h2 : v 2 = 1 := by nlinarith
      have h1_bd : -1 ≤ 2 * v 1 - 1 ∧ 2 * v 1 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h4_bd : -1 ≤ 2 * v 4 - 1 ∧ 2 * v 4 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
      have hv4 : v 4 = 0 ∨ v 4 = 1 := by omega
      rcases hv1 with h1 | h1 <;> rcases hv4 with h4 | h4
      · exact ⟨2, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨3, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨4, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨5, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h1 : v 1 = 1 := by nlinarith
      have h4 : v 4 = 1 := by nlinarith
      have h2_bd : -1 ≤ 2 * v 2 - 3 ∧ 2 * v 2 - 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv2 : v 2 = 1 ∨ v 2 = 2 := by omega
      rcases hv2 with h2 | h2
      · exact ⟨6, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨7, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> decide

private lemma E6.ncard_roots30_51 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 0 ∧ v 5 = 1}.ncard = 8 := by
  refine ncard_eq_of_range E6.roots30_51 ?_
    (Function.Injective.of_comp (f := E6.hash) (by decide))
  ext v
  constructor
  · rintro ⟨hv, h3, h5⟩
    have hq := E6.four_mul_form v
    rw [hv, h3, h5] at hq
    have hsum : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0) ^ 2 +
        (2 * v 4 - v 0 - 1) ^ 2 + (v 0 - 1) ^ 2 = 2 := by linarith
    have h0_bd : -1 ≤ v 0 - 1 ∧ v 0 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
    rcases hv0 with h0 | h0 | h0
    · have h1 : v 1 = 0 := by nlinarith
      have h2 : v 2 = 0 := by nlinarith
      have h4_bd : -1 ≤ 2 * v 4 - 1 ∧ 2 * v 4 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv4 : v 4 = 0 ∨ v 4 = 1 := by omega
      rcases hv4 with h4 | h4
      · exact ⟨0, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨1, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h4 : v 4 = 1 := by nlinarith
      have h1_bd : -1 ≤ 2 * v 1 - 1 ∧ 2 * v 1 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h2_bd : -1 ≤ 2 * v 2 - 1 ∧ 2 * v 2 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
      have hv2 : v 2 = 0 ∨ v 2 = 1 := by omega
      rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact ⟨2, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨3, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨4, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨5, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h1 : v 1 = 1 := by nlinarith
      have h2 : v 2 = 1 := by nlinarith
      have h4_bd : -1 ≤ 2 * v 4 - 3 ∧ 2 * v 4 - 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv4 : v 4 = 1 ∨ v 4 = 2 := by omega
      rcases hv4 with h4 | h4
      · exact ⟨6, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨7, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> decide

private lemma E6.ncard_roots31_51 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 1}.ncard = 8 := by
  refine ncard_eq_of_range E6.roots31_51 ?_
    (Function.Injective.of_comp (f := E6.hash) (by decide))
  ext v
  constructor
  · rintro ⟨hv, h3, h5⟩
    have hq := E6.four_mul_form v
    rw [hv, h3, h5] at hq
    have hsum : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - 1) ^ 2 +
        (2 * v 4 - v 0 - 1) ^ 2 + (v 0 - 2) ^ 2 = 2 := by linarith
    have h0_bd : -1 ≤ v 0 - 2 ∧ v 0 - 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hv0 : v 0 = 1 ∨ v 0 = 2 ∨ v 0 = 3 := by omega
    rcases hv0 with h0 | h0 | h0
    · have h2 : v 2 = 1 := by nlinarith
      have h4 : v 4 = 1 := by nlinarith
      have h1_bd : -1 ≤ 2 * v 1 - 1 ∧ 2 * v 1 - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv1 : v 1 = 0 ∨ v 1 = 1 := by omega
      rcases hv1 with h1 | h1
      · exact ⟨0, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨1, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h1 : v 1 = 1 := by nlinarith
      have h2_bd : -1 ≤ 2 * v 2 - 3 ∧ 2 * v 2 - 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have h4_bd : -1 ≤ 2 * v 4 - 3 ∧ 2 * v 4 - 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv2 : v 2 = 1 ∨ v 2 = 2 := by omega
      have hv4 : v 4 = 1 ∨ v 4 = 2 := by omega
      rcases hv2 with h2 | h2 <;> rcases hv4 with h4 | h4
      · exact ⟨2, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨3, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨4, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨5, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
    · have h2 : v 2 = 2 := by nlinarith
      have h4 : v 4 = 2 := by nlinarith
      have h1_bd : -1 ≤ 2 * v 1 - 3 ∧ 2 * v 1 - 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hv1 : v 1 = 1 ∨ v 1 = 2 := by omega
      rcases hv1 with h1 | h1
      · exact ⟨6, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
      · exact ⟨7, E6.fun_eq h0 h1 h2 h3 h4 h5⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> decide

/-- Of the `27` roots of E₇ with coefficient one at node `6`, exactly `10` have coefficient zero at node `3`, exactly
`16` have coefficient one there, and only the highest root has coefficient two. Used for Theorem 20.11. -/
theorem E7.ncard_roots_node6_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 0}.ncard = 10 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 1}.ncard = 16 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2} = {E7.highestRoot} := by
  refine ⟨E7.ncard_roots61_30, E7.ncard_roots61_31, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, h6, h3⟩
    have hq := E7.four_mul_form v
    rw [hv, h6, h3] at hq
    have h5 : v 5 = 2 := by nlinarith
    have h4 : v 4 = 3 := by nlinarith
    have h0 : v 0 = 4 := by nlinarith
    have h2 : v 2 = 3 := by nlinarith
    have h1 : v 1 = 2 := by nlinarith
    exact (E7.fun_eq h0 h1 h2 h3 h4 h5 h6).symm
  · rintro rfl
    decide

/-- The positive roots of E₆ outside the subsystem D₄ on the nodes `0, 1, 2, 4` fall into three sets of eight, by their
coefficients at the nodes `3` and `5`. Used for Theorem 21.7. -/
theorem E6.ncard_roots_outside_D4 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 0}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 0 ∧ v 5 = 1}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 1}.ncard = 8 :=
  ⟨E6.ncard_roots31_50, E6.ncard_roots30_51, E6.ncard_roots31_51⟩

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
