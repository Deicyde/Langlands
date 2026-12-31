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

private lemma e8_form_eq (v : Fin 8 → ℤ) :
    E8.form v v =
      2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 + 2 * (v 2) ^ 2 + 2 * (v 3) ^ 2 +
      2 * (v 4) ^ 2 + 2 * (v 5) ^ 2 + 2 * (v 6) ^ 2 + 2 * (v 7) ^ 2 -
      2 * v 0 * v 1 - 2 * v 0 * v 2 - 2 * v 0 * v 4 - 2 * v 2 * v 3 -
      2 * v 4 * v 5 - 2 * v 5 * v 6 - 2 * v 6 * v 7 := by
  simp only [E8.form, E8.cartan, dotProduct, mulVec, Fin.sum_univ_eight,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma e8_mul60_form (v : Fin 8 → ℤ) :
    60 * E8.form v v =
      30 * (2 * v 1 - v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 +
      2 * (5 * v 0 - 6 * v 4) ^ 2 + 3 * (4 * v 4 - 5 * v 5) ^ 2 + 5 * (3 * v 5 - 4 * v 6) ^ 2 +
      10 * (2 * v 6 - 3 * v 7) ^ 2 + 30 * (v 7) ^ 2 := by
  rw [e8_form_eq]
  ring

private lemma e8_isRoot_iff (v : Fin 8 → ℤ) :
    E8.IsRoot v ↔
      30 * (2 * v 1 - v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 +
      2 * (5 * v 0 - 6 * v 4) ^ 2 + 3 * (4 * v 4 - 5 * v 5) ^ 2 + 5 * (3 * v 5 - 4 * v 6) ^ 2 +
      10 * (2 * v 6 - 3 * v 7) ^ 2 + 30 * (v 7) ^ 2 = 120 := by
  unfold E8.IsRoot
  have h := e8_mul60_form v
  omega

private lemma e8_isRoot_highestRoot_sub {v : Fin 8 → ℤ} (hv : E8.IsRoot v) (h7 : v 7 = 1) :
    E8.IsRoot (E8.highestRoot - v) := by
  unfold E8.IsRoot at hv ⊢
  rw [e8_form_eq] at hv ⊢
  simp only [Pi.sub_apply, E8.highestRoot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hdiff :
      2 * (6 - v 0) ^ 2 + 2 * (3 - v 1) ^ 2 + 2 * (4 - v 2) ^ 2 + 2 * (2 - v 3) ^ 2 +
      2 * (5 - v 4) ^ 2 + 2 * (4 - v 5) ^ 2 + 2 * (3 - v 6) ^ 2 + 2 * (2 - v 7) ^ 2 -
      2 * (6 - v 0) * (3 - v 1) - 2 * (6 - v 0) * (4 - v 2) - 2 * (6 - v 0) * (5 - v 4) -
      2 * (4 - v 2) * (2 - v 3) - 2 * (5 - v 4) * (4 - v 5) - 2 * (4 - v 5) * (3 - v 6) -
      2 * (3 - v 6) * (2 - v 7) =
      (2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 + 2 * (v 2) ^ 2 + 2 * (v 3) ^ 2 +
      2 * (v 4) ^ 2 + 2 * (v 5) ^ 2 + 2 * (v 6) ^ 2 + 2 * (v 7) ^ 2 -
      2 * v 0 * v 1 - 2 * v 0 * v 2 - 2 * v 0 * v 4 - 2 * v 2 * v 3 -
      2 * v 4 * v 5 - 2 * v 5 * v 6 - 2 * v 6 * v 7) + 2 - 2 * v 7 := by ring
  linarith

private lemma e8_node7_eq_two :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 2} = {E8.highestRoot} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, h7⟩
    rw [e8_isRoot_iff, h7] at hv
    have h6 : v 6 = 3 := by nlinarith only [hv]
    have h5 : v 5 = 4 := by nlinarith only [hv, h6]
    have h4 : v 4 = 5 := by nlinarith only [hv, h6, h5]
    have h0 : v 0 = 6 := by nlinarith only [hv, h6, h5, h4]
    have h2 : v 2 = 4 := by nlinarith only [hv, h6, h5, h4, h0]
    have h3 : v 3 = 2 := by nlinarith only [hv, h6, h5, h4, h0, h2]
    have h1 : v 1 = 3 := by nlinarith only [hv, h6, h5, h4, h0, h2, h3]
    ext i
    fin_cases i <;> simp [E8.highestRoot, h0, h1, h2, h3, h4, h5, h6, h7]
  · rintro rfl
    exact ⟨E8.isRoot_highestRoot, rfl⟩

private lemma e8_node7_eq_one_v6_eq_zero :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1 ∧ v 6 = 0} = {![0, 0, 0, 0, 0, 0, 0, 1]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, h7, h6⟩
    rw [e8_isRoot_iff, h7, h6] at hv
    have h5 : v 5 = 0 := by nlinarith only [hv]
    have h4 : v 4 = 0 := by nlinarith only [hv, h5]
    have h0 : v 0 = 0 := by nlinarith only [hv, h5, h4]
    have h2 : v 2 = 0 := by nlinarith only [hv, h5, h4, h0]
    have h3 : v 3 = 0 := by nlinarith only [hv, h5, h4, h0, h2]
    have h1 : v 1 = 0 := by nlinarith only [hv, h5, h4, h0, h2, h3]
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · rintro rfl
    refine ⟨?_, rfl, rfl⟩
    rw [e8_isRoot_iff]
    decide

private def e8Roots27 : Fin 27 → (Fin 8 → ℤ)
  | 0  => ![0, 0, 0, 0, 0, 0, 1, 1]
  | 1  => ![0, 0, 0, 0, 0, 1, 1, 1]
  | 2  => ![0, 0, 0, 0, 1, 1, 1, 1]
  | 3  => ![1, 0, 0, 0, 1, 1, 1, 1]
  | 4  => ![1, 1, 0, 0, 1, 1, 1, 1]
  | 5  => ![1, 0, 1, 0, 1, 1, 1, 1]
  | 6  => ![1, 1, 1, 0, 1, 1, 1, 1]
  | 7  => ![2, 1, 1, 0, 1, 1, 1, 1]
  | 8  => ![1, 0, 1, 1, 1, 1, 1, 1]
  | 9  => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 10 => ![2, 1, 1, 1, 1, 1, 1, 1]
  | 11 => ![2, 1, 2, 1, 1, 1, 1, 1]
  | 12 => ![2, 1, 1, 0, 2, 1, 1, 1]
  | 13 => ![2, 1, 1, 1, 2, 1, 1, 1]
  | 14 => ![2, 1, 2, 1, 2, 1, 1, 1]
  | 15 => ![3, 1, 2, 1, 2, 1, 1, 1]
  | 16 => ![3, 2, 2, 1, 2, 1, 1, 1]
  | 17 => ![2, 1, 1, 0, 2, 2, 1, 1]
  | 18 => ![2, 1, 1, 1, 2, 2, 1, 1]
  | 19 => ![2, 1, 2, 1, 2, 2, 1, 1]
  | 20 => ![3, 1, 2, 1, 2, 2, 1, 1]
  | 21 => ![3, 2, 2, 1, 2, 2, 1, 1]
  | 22 => ![3, 1, 2, 1, 3, 2, 1, 1]
  | 23 => ![3, 2, 2, 1, 3, 2, 1, 1]
  | 24 => ![4, 2, 2, 1, 3, 2, 1, 1]
  | 25 => ![4, 2, 3, 1, 3, 2, 1, 1]
  | _  => ![4, 2, 3, 2, 3, 2, 1, 1]

private def e8RootHash (v : Fin 8 → ℤ) : ℤ :=
  v 0 + 10 * v 1 + 100 * v 2 + 1000 * v 3 + 10000 * v 4 + 100000 * v 5

private lemma e8Roots27_injective : Function.Injective e8Roots27 := by
  refine Function.Injective.of_comp (f := e8RootHash) (StrictMono.injective ?_)
  rw [Fin.strictMono_iff_lt_succ]
  decide

private lemma e8Roots27_mem (i : Fin 27) :
    E8.IsRoot (e8Roots27 i) ∧ e8Roots27 i 7 = 1 ∧ e8Roots27 i 6 = 1 := by
  rw [e8_isRoot_iff]
  revert i
  decide

private lemma e8_vec_eq {v : Fin 8 → ℤ} {a0 a1 a2 a3 a4 a5 a6 a7 : ℤ}
    (h0 : v 0 = a0) (h1 : v 1 = a1) (h2 : v 2 = a2) (h3 : v 3 = a3)
    (h4 : v 4 = a4) (h5 : v 5 = a5) (h6 : v 6 = a6) (h7 : v 7 = a7) :
    v = ![a0, a1, a2, a3, a4, a5, a6, a7] := by
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma e8_v5_eq_one_v4_eq_one {v : Fin 8 → ℤ}
    (hv : 30 * (2 * v 1 - v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 +
      2 * (5 * v 0 - 6 * v 4) ^ 2 + 3 * (4 * v 4 - 5 * v 5) ^ 2 + 5 * (3 * v 5 - 4 * v 6) ^ 2 +
      10 * (2 * v 6 - 3 * v 7) ^ 2 + 30 * (v 7) ^ 2 = 120)
    (h7 : v 7 = 1) (h6 : v 6 = 1) (h5 : v 5 = 1) (h4 : v 4 = 1) :
    v ∈ Set.range e8Roots27 := by
  rw [h7, h6, h5, h4] at hv
  have h0_lo : 0 ≤ v 0 := by nlinarith only [hv]
  have h0_hi : v 0 ≤ 2 := by nlinarith only [hv]
  have h0_cases : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
  rcases h0_cases with h0 | h0 | h0
  · rw [h0] at hv
    have h2 : v 2 = 0 := by nlinarith only [hv]
    have h3 : v 3 = 0 := by nlinarith only [hv, h2]
    have h1 : v 1 = 0 := by nlinarith only [hv, h2, h3]
    exact ⟨2, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
  · rw [h0] at hv
    have h1_lo : 0 ≤ v 1 := by nlinarith only [hv]
    have h1_hi : v 1 ≤ 1 := by nlinarith only [hv]
    have h1_cases : v 1 = 0 ∨ v 1 = 1 := by omega
    have h2_lo : 0 ≤ v 2 := by nlinarith only [hv]
    have h2_hi : v 2 ≤ 1 := by nlinarith only [hv]
    have h2_cases : v 2 = 0 ∨ v 2 = 1 := by omega
    rcases h1_cases with h1 | h1 <;> rcases h2_cases with h2 | h2
    · rw [h1, h2] at hv
      have h3 : v 3 = 0 := by nlinarith only [hv]
      exact ⟨3, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h1, h2] at hv
      have h3_lo : 0 ≤ v 3 := by nlinarith only [hv]
      have h3_hi : v 3 ≤ 1 := by nlinarith only [hv]
      have h3_cases : v 3 = 0 ∨ v 3 = 1 := by omega
      rcases h3_cases with h3 | h3
      · exact ⟨5, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨8, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h1, h2] at hv
      have h3 : v 3 = 0 := by nlinarith only [hv]
      exact ⟨4, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h1, h2] at hv
      have h3_lo : 0 ≤ v 3 := by nlinarith only [hv]
      have h3_hi : v 3 ≤ 1 := by nlinarith only [hv]
      have h3_cases : v 3 = 0 ∨ v 3 = 1 := by omega
      rcases h3_cases with h3 | h3
      · exact ⟨6, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨9, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
  · rw [h0] at hv
    have h1 : v 1 = 1 := by nlinarith only [hv]
    rw [h1] at hv
    have h2_lo : 1 ≤ v 2 := by nlinarith only [hv]
    have h2_hi : v 2 ≤ 2 := by nlinarith only [hv]
    have h2_cases : v 2 = 1 ∨ v 2 = 2 := by omega
    rcases h2_cases with h2 | h2
    · rw [h2] at hv
      have h3_lo : 0 ≤ v 3 := by nlinarith only [hv]
      have h3_hi : v 3 ≤ 1 := by nlinarith only [hv]
      have h3_cases : v 3 = 0 ∨ v 3 = 1 := by omega
      rcases h3_cases with h3 | h3
      · exact ⟨7, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨10, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h2] at hv
      have h3 : v 3 = 1 := by nlinarith only [hv]
      exact ⟨11, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩

private lemma e8_v4_eq_two {v : Fin 8 → ℤ}
    (hv : 30 * (2 * v 1 - v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 +
      2 * (5 * v 0 - 12) ^ 2 = 48)
    (h7 : v 7 = 1) (h6 : v 6 = 1) (h4 : v 4 = 2) (h5 : v 5 = 1 ∨ v 5 = 2) :
    v ∈ Set.range e8Roots27 := by
  have h0_lo : 2 ≤ v 0 := by nlinarith only [hv]
  have h0_hi : v 0 ≤ 3 := by nlinarith only [hv]
  have h0_cases : v 0 = 2 ∨ v 0 = 3 := by omega
  rcases h0_cases with h0 | h0
  · rw [h0] at hv
    have h1 : v 1 = 1 := by nlinarith only [hv]
    rw [h1] at hv
    have h2_lo : 1 ≤ v 2 := by nlinarith only [hv]
    have h2_hi : v 2 ≤ 2 := by nlinarith only [hv]
    have h2_cases : v 2 = 1 ∨ v 2 = 2 := by omega
    rcases h2_cases with h2 | h2
    · rw [h2] at hv
      have h3_lo : 0 ≤ v 3 := by nlinarith only [hv]
      have h3_hi : v 3 ≤ 1 := by nlinarith only [hv]
      have h3_cases : v 3 = 0 ∨ v 3 = 1 := by omega
      rcases h5 with h5 | h5 <;> rcases h3_cases with h3 | h3
      · exact ⟨12, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨13, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨17, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨18, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h2] at hv
      have h3 : v 3 = 1 := by nlinarith only [hv]
      rcases h5 with h5 | h5
      · exact ⟨14, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨19, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
  · rw [h0] at hv
    have h2 : v 2 = 2 := by nlinarith only [hv]
    rw [h2] at hv
    have h3 : v 3 = 1 := by nlinarith only [hv]
    rw [h3] at hv
    have h1_lo : 1 ≤ v 1 := by nlinarith only [hv]
    have h1_hi : v 1 ≤ 2 := by nlinarith only [hv]
    have h1_cases : v 1 = 1 ∨ v 1 = 2 := by omega
    rcases h5 with h5 | h5 <;> rcases h1_cases with h1 | h1
    · exact ⟨15, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · exact ⟨16, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · exact ⟨20, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · exact ⟨21, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩

private lemma e8_v5_eq_two_v4_eq_three {v : Fin 8 → ℤ}
    (hv : 30 * (2 * v 1 - v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 +
      2 * (5 * v 0 - 18) ^ 2 = 48)
    (h7 : v 7 = 1) (h6 : v 6 = 1) (h5 : v 5 = 2) (h4 : v 4 = 3) :
    v ∈ Set.range e8Roots27 := by
  have h0_lo : 3 ≤ v 0 := by nlinarith only [hv]
  have h0_hi : v 0 ≤ 4 := by nlinarith only [hv]
  have h0_cases : v 0 = 3 ∨ v 0 = 4 := by omega
  rcases h0_cases with h0 | h0
  · rw [h0] at hv
    have h2 : v 2 = 2 := by nlinarith only [hv]
    rw [h2] at hv
    have h3 : v 3 = 1 := by nlinarith only [hv]
    rw [h3] at hv
    have h1_lo : 1 ≤ v 1 := by nlinarith only [hv]
    have h1_hi : v 1 ≤ 2 := by nlinarith only [hv]
    have h1_cases : v 1 = 1 ∨ v 1 = 2 := by omega
    rcases h1_cases with h1 | h1
    · exact ⟨22, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · exact ⟨23, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
  · rw [h0] at hv
    have h1 : v 1 = 2 := by nlinarith only [hv]
    rw [h1] at hv
    have h2_lo : 2 ≤ v 2 := by nlinarith only [hv]
    have h2_hi : v 2 ≤ 3 := by nlinarith only [hv]
    have h2_cases : v 2 = 2 ∨ v 2 = 3 := by omega
    rcases h2_cases with h2 | h2
    · rw [h2] at hv
      have h3 : v 3 = 1 := by nlinarith only [hv]
      exact ⟨24, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h2] at hv
      have h3_lo : 1 ≤ v 3 := by nlinarith only [hv]
      have h3_hi : v 3 ≤ 2 := by nlinarith only [hv]
      have h3_cases : v 3 = 1 ∨ v 3 = 2 := by omega
      rcases h3_cases with h3 | h3
      · exact ⟨25, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact ⟨26, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩

private lemma e8_node7_eq_one_v6_eq_one :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1 ∧ v 6 = 1} = Set.range e8Roots27 := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, h7, h6⟩
    rw [e8_isRoot_iff] at hv
    have hv' := hv
    rw [h7, h6] at hv'
    have h5_lo : 0 ≤ v 5 := by nlinarith only [hv']
    have h5_hi : v 5 ≤ 2 := by nlinarith only [hv']
    have h5_cases : v 5 = 0 ∨ v 5 = 1 ∨ v 5 = 2 := by omega
    rcases h5_cases with h5 | h5 | h5
    · rw [h5] at hv'
      have h4 : v 4 = 0 := by nlinarith only [hv']
      have h0 : v 0 = 0 := by nlinarith only [hv', h4]
      have h2 : v 2 = 0 := by nlinarith only [hv', h4, h0]
      have h3 : v 3 = 0 := by nlinarith only [hv', h4, h0, h2]
      have h1 : v 1 = 0 := by nlinarith only [hv', h4, h0, h2, h3]
      exact ⟨0, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
    · rw [h5] at hv'
      have h4_lo : 0 ≤ v 4 := by nlinarith only [hv']
      have h4_hi : v 4 ≤ 2 := by nlinarith only [hv']
      have h4_cases : v 4 = 0 ∨ v 4 = 1 ∨ v 4 = 2 := by omega
      rcases h4_cases with h4 | h4 | h4
      · rw [h4] at hv'
        have h0 : v 0 = 0 := by nlinarith only [hv']
        have h2 : v 2 = 0 := by nlinarith only [hv', h0]
        have h3 : v 3 = 0 := by nlinarith only [hv', h0, h2]
        have h1 : v 1 = 0 := by nlinarith only [hv', h0, h2, h3]
        exact ⟨1, (e8_vec_eq h0 h1 h2 h3 h4 h5 h6 h7).symm⟩
      · exact e8_v5_eq_one_v4_eq_one hv h7 h6 h5 h4
      · rw [h4] at hv'
        exact e8_v4_eq_two (by linarith only [hv']) h7 h6 h4 (Or.inl h5)
    · rw [h5] at hv'
      have h4_lo : 2 ≤ v 4 := by nlinarith only [hv']
      have h4_hi : v 4 ≤ 3 := by nlinarith only [hv']
      have h4_cases : v 4 = 2 ∨ v 4 = 3 := by omega
      rcases h4_cases with h4 | h4
      · rw [h4] at hv'
        exact e8_v4_eq_two (by linarith only [hv']) h7 h6 h4 (Or.inr h5)
      · rw [h4] at hv'
        exact e8_v5_eq_two_v4_eq_three (by linarith only [hv']) h7 h6 h5 h4
  · rintro ⟨i, rfl⟩
    exact e8Roots27_mem i

/-- The unipotent radical of the maximal parabolic subgroup of E₈ at the end of the long arm has a Heisenberg structure:
`56` roots with coefficient one and one root with coefficient two. Used for Theorems 36.5 and 40.6. -/
theorem E8.ncard_roots_node7 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1}.ncard = 56 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 2}.ncard = 1 := by
  constructor
  · set S0 : Set (Fin 8 → ℤ) := {v | E8.IsRoot v ∧ v 7 = 1 ∧ v 6 = 0}
    set S1 : Set (Fin 8 → ℤ) := {v | E8.IsRoot v ∧ v 7 = 1 ∧ v 6 = 1}
    set Slow : Set (Fin 8 → ℤ) := {v | E8.IsRoot v ∧ v 7 = 1 ∧ v 6 ≤ 1}
    set Shigh : Set (Fin 8 → ℤ) := {v | E8.IsRoot v ∧ v 7 = 1 ∧ 2 ≤ v 6}
    have hS0_eq : S0 = {![0, 0, 0, 0, 0, 0, 0, 1]} := e8_node7_eq_one_v6_eq_zero
    have hS1_eq : S1 = Set.range e8Roots27 := e8_node7_eq_one_v6_eq_one
    have hS0_fin : S0.Finite := hS0_eq ▸ Set.finite_singleton _
    have hS1_fin : S1.Finite := hS1_eq ▸ Set.finite_range _
    have hS0_card : S0.ncard = 1 := by rw [hS0_eq, Set.ncard_singleton]
    have hS1_card : S1.ncard = 27 := by
      rw [hS1_eq, Set.ncard_range_of_injective e8Roots27_injective, Nat.card_fin]
    have hSlow_eq : Slow = S0 ∪ S1 := by
      ext v
      simp only [Slow, S0, S1, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hv, h7, h6⟩
        have hv' := (e8_isRoot_iff v).mp hv
        rw [h7] at hv'
        have h6_lo : 0 ≤ v 6 := by nlinarith only [hv']
        have h6_cases : v 6 = 0 ∨ v 6 = 1 := by omega
        rcases h6_cases with h | h
        · exact Or.inl ⟨hv, h7, h⟩
        · exact Or.inr ⟨hv, h7, h⟩
      · rintro (⟨hv, h7, h6⟩ | ⟨hv, h7, h6⟩) <;> exact ⟨hv, h7, by omega⟩
    have hDisj01 : Disjoint S0 S1 := by
      rw [Set.disjoint_left]
      intro v hv0 hv1
      simp only [S0, S1, Set.mem_ofPred_eq] at hv0 hv1
      omega
    have hSlow_fin : Slow.Finite := hSlow_eq ▸ hS0_fin.union hS1_fin
    have hSlow_card : Slow.ncard = 28 := by
      rw [hSlow_eq, Set.ncard_union_eq hDisj01 hS0_fin hS1_fin, hS0_card, hS1_card]
    let f : (Fin 8 → ℤ) → (Fin 8 → ℤ) := fun v ↦ E8.highestRoot - v
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      simpa [f] using congrArg (fun x ↦ E8.highestRoot - x) hab
    have hShigh_eq : Shigh = f '' Slow := by
      ext w
      simp only [Shigh, Slow, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hw, h7, h6⟩
        refine ⟨f w, ⟨e8_isRoot_highestRoot_sub hw h7, ?_, ?_⟩, ?_⟩
        · simp only [f, Pi.sub_apply, E8.highestRoot, Matrix.cons_val]; omega
        · simp only [f, Pi.sub_apply, E8.highestRoot, Matrix.cons_val]; omega
        · simp [f]
      · rintro ⟨v, ⟨hv, h7, h6⟩, rfl⟩
        refine ⟨e8_isRoot_highestRoot_sub hv h7, ?_, ?_⟩
        · simp only [f, Pi.sub_apply, E8.highestRoot, Matrix.cons_val]; omega
        · simp only [f, Pi.sub_apply, E8.highestRoot, Matrix.cons_val]; omega
    have hShigh_fin : Shigh.Finite := hShigh_eq ▸ hSlow_fin.image f
    have hShigh_card : Shigh.ncard = 28 := by
      rw [hShigh_eq, Set.ncard_image_of_injective Slow hf_inj, hSlow_card]
    have hS_eq : {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1} = Slow ∪ Shigh := by
      ext v
      simp only [Slow, Shigh, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hv, h7⟩
        rcases le_or_gt (v 6) 1 with h6 | h6
        · exact Or.inl ⟨hv, h7, h6⟩
        · exact Or.inr ⟨hv, h7, by omega⟩
      · rintro (⟨hv, h7, _⟩ | ⟨hv, h7, _⟩) <;> exact ⟨hv, h7⟩
    have hDisjLH : Disjoint Slow Shigh := by
      rw [Set.disjoint_left]
      intro v hvL hvH
      simp only [Slow, Shigh, Set.mem_ofPred_eq] at hvL hvH
      omega
    rw [hS_eq, Set.ncard_union_eq hDisjLH hSlow_fin hShigh_fin, hSlow_card, hShigh_card]
  · rw [e8_node7_eq_two, Set.ncard_singleton]

/-- The grading of E₈ by the coefficient at node `6` has `54`, `27` and `2` roots in degrees one, two and three. Used
for Theorem 43.4. -/
theorem E8.ncard_roots_node6 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 1}.ncard = 54 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 2}.ncard = 27 ∧
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 3}.ncard = 2 := by
  sorry

private lemma E7.two_mul_form_node3 (v : Fin 7 → ℤ) :
    2 * E7.form v v =
      (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - v 3) ^ 2 + (2 * v 4 - v 0 - v 5) ^ 2 +
        (2 * v 6 - v 5) ^ 2 + (v 0 - v 5 - v 3) ^ 2 + (v 5 - v 3) ^ 2 + v 3 ^ 2 := by
  simp [E7.form, E7.cartan, E8.cartan, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

private lemma E7.isRoot_iff_node3 (v : Fin 7 → ℤ) :
    E7.IsRoot v ↔
      (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - v 3) ^ 2 + (2 * v 4 - v 0 - v 5) ^ 2 +
        (2 * v 6 - v 5) ^ 2 + (v 0 - v 5 - v 3) ^ 2 + (v 5 - v 3) ^ 2 + v 3 ^ 2 = 4 := by
  have h := E7.two_mul_form_node3 v
  unfold E7.IsRoot
  omega

private lemma E7.sq_add_sq_pos_of_odd {x y : ℤ} (h : (x + y) % 2 ≠ 0) : 1 ≤ x ^ 2 + y ^ 2 := by
  by_contra hlt
  have hx : x = 0 := by nlinarith only [hlt]
  have hy : y = 0 := by nlinarith only [hlt]
  omega

private lemma E7.sq_add_sq_eq_one {x y : ℤ} (h : x ^ 2 + y ^ 2 = 1) :
    (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith only [h]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith only [h]
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> simp_all

private def E7.rootNode3 (x : Bool × Bool × Bool × Bool × Bool) : Fin 7 → ℤ :=
  let (p0, p5, b1, b2, b3) := x
  let t1 : ℤ := if b1 then 1 else 0
  let t2 : ℤ := if b2 then 1 else 0
  let t3 : ℤ := if b3 then 1 else 0
  let v5 : ℤ := if p5 then 2 * t3 else 1
  let v0 : ℤ := if p0 = p5 then v5 + 2 * t2 else v5 + 1
  let h0 : ℤ := if p0 = p5 then (if p5 then t3 else 0) + t2 else if p5 then t3 else 1
  let v1 : ℤ := if p0 then h0 else h0 + t1
  let v2 : ℤ := if p0 then h0 + t1 else h0 + 1
  ![v0, v1, v2, 1, v5 + t2, v5, t3]

private def E7.rootNode3Inv (v : Fin 7 → ℤ) : Bool × Bool × Bool × Bool × Bool :=
  (decide (2 * v 1 = v 0),
   decide (2 * v 6 = v 5),
   decide (2 * v 1 + 2 * v 2 - 2 * v 0 = 2),
   decide (2 * v 4 - 2 * v 5 = 2),
   decide (v 6 = 1))

private lemma E7.rootNode3Inv_leftInverse : Function.LeftInverse E7.rootNode3Inv E7.rootNode3 := by
  decide

private lemma E7.rootNode3_mem (x : Bool × Bool × Bool × Bool × Bool) :
    E7.IsRoot (E7.rootNode3 x) ∧ E7.rootNode3 x 3 = 1 := by
  rw [E7.isRoot_iff_node3]
  revert x
  decide

private lemma E7.rootNode3_surj {v : Fin 7 → ℤ} (hv : E7.IsRoot v) (hv3 : v 3 = 1) :
    E7.rootNode3 (E7.rootNode3Inv v) = v := by
  rw [E7.isRoot_iff_node3, hv3] at hv
  have h1 : 1 ≤ (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - 1) ^ 2 :=
    E7.sq_add_sq_pos_of_odd (by omega)
  have h2 : 1 ≤ (2 * v 4 - v 0 - v 5) ^ 2 + (v 0 - v 5 - 1) ^ 2 :=
    E7.sq_add_sq_pos_of_odd (by omega)
  have h3 : 1 ≤ (2 * v 6 - v 5) ^ 2 + (v 5 - 1) ^ 2 :=
    E7.sq_add_sq_pos_of_odd (by omega)
  have hab : (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0 - 1) ^ 2 = 1 := by omega
  have hce : (2 * v 4 - v 0 - v 5) ^ 2 + (v 0 - v 5 - 1) ^ 2 = 1 := by omega
  have hdf : (2 * v 6 - v 5) ^ 2 + (v 5 - 1) ^ 2 = 1 := by omega
  have hab' := E7.sq_add_sq_eq_one hab
  have hce' := E7.sq_add_sq_eq_one hce
  have hdf' := E7.sq_add_sq_eq_one hdf
  ext i
  fin_cases i <;> simp [E7.rootNode3, E7.rootNode3Inv, hv3] <;> split_ifs <;> omega

private lemma E7.roots_node3_eq_two :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 2} = {E7.highestRoot} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hv3⟩
    rw [E7.isRoot_iff_node3, hv3] at hv
    have h0 : 2 * v 1 - v 0 = 0 := by nlinarith only [hv]
    have h1 : 2 * v 2 - v 0 - 2 = 0 := by nlinarith only [hv]
    have h2 : 2 * v 4 - v 0 - v 5 = 0 := by nlinarith only [hv]
    have h3 : 2 * v 6 - v 5 = 0 := by nlinarith only [hv]
    have h4 : v 0 - v 5 - 2 = 0 := by nlinarith only [hv]
    have h5 : v 5 - 2 = 0 := by nlinarith only [hv]
    ext i
    fin_cases i <;> simp [E7.highestRoot] <;> omega
  · rintro rfl
    exact ⟨E7.isRoot_highestRoot, rfl⟩

/-- The grading of E₇ by the coefficient at node `3` has `32` roots in degree one and one root in degree two. Used for
Theorem 36.5. -/
theorem E7.ncard_roots_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 1}.ncard = 32 ∧ {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 2}.ncard = 1 := by
  constructor
  · have hEq : Set.range E7.rootNode3 = {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 1} := by
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩
        exact E7.rootNode3_mem x
      · rintro ⟨hv, hv3⟩
        exact ⟨E7.rootNode3Inv v, E7.rootNode3_surj hv hv3⟩
    rw [← hEq, ← Set.image_univ,
      Set.ncard_image_of_injective Set.univ E7.rootNode3Inv_leftInverse.injective,
      Set.ncard_univ]
    simp
  · rw [E7.roots_node3_eq_two, Set.ncard_singleton]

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
