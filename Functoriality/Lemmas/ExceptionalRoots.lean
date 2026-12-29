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
import Mathlib.Data.List.Chain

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

private theorem e8_form_self (v : Fin 8 → ℤ) :
    E8.form v v = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
      v 0 * v 1 - v 0 * v 2 - v 0 * v 4 - v 2 * v 3 - v 4 * v 5 - v 5 * v 6 - v 6 * v 7) := by
  unfold E8.form E8.cartan
  simp [dotProduct, mulVec, Fin.sum_univ_eight]
  ring

private theorem e8_sos (v : Fin 8 → ℤ) :
    60 * E8.form v v =
      2 * v 0 ^ 2 + 30 * (2 * v 1 - v 0) ^ 2 + 10 * (3 * v 2 - 2 * v 0) ^ 2 + 30 * (2 * v 3 - v 2) ^ 2 +
      3 * (5 * v 4 - 4 * v 0) ^ 2 + 5 * (4 * v 5 - 3 * v 4) ^ 2 + 10 * (3 * v 6 - 2 * v 5) ^ 2 +
      30 * (2 * v 7 - v 6) ^ 2 := by
  rw [e8_form_self]
  ring

private theorem e8_form_nonneg (v : Fin 8 → ℤ) : 0 ≤ E8.form v v := by
  have h := e8_sos v
  nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
    sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
    sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]

private theorem e8_form_eq_zero_iff (v : Fin 8 → ℤ) : E8.form v v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; decide⟩
  have h := e8_sos v
  rw [h0] at h
  have s0 : v 0 ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s1 : (2 * v 1 - v 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s2 : (3 * v 2 - 2 * v 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s3 : (2 * v 3 - v 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s4 : (5 * v 4 - 4 * v 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s5 : (4 * v 5 - 3 * v 4) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s6 : (3 * v 6 - 2 * v 5) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have s7 : (2 * v 7 - v 6) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (3 * v 2 - 2 * v 0),
      sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
      sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
  have z0 : v 0 = 0 := sq_eq_zero_iff.1 s0
  have z1 : v 1 = 0 := by have := sq_eq_zero_iff.1 s1; omega
  have z2 : v 2 = 0 := by have := sq_eq_zero_iff.1 s2; omega
  have z3 : v 3 = 0 := by have := sq_eq_zero_iff.1 s3; omega
  have z4 : v 4 = 0 := by have := sq_eq_zero_iff.1 s4; omega
  have z5 : v 5 = 0 := by have := sq_eq_zero_iff.1 s5; omega
  have z6 : v 6 = 0 := by have := sq_eq_zero_iff.1 s6; omega
  have z7 : v 7 = 0 := by have := sq_eq_zero_iff.1 s7; omega
  ext i
  fin_cases i <;> assumption

private theorem e8_form_ge_two_of_ne_zero {v : Fin 8 → ℤ} (hv : v ≠ 0) : 2 ≤ E8.form v v := by
  have hnn := e8_form_nonneg v
  have hne := mt (e8_form_eq_zero_iff v).1 hv
  have heven := e8_form_self v
  omega

private theorem e8_isRoot_sign_dichotomy {v : Fin 8 → ℤ} (hv : E8.IsRoot v) :
    (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0) := by
  let vp : Fin 8 → ℤ := fun i ↦ max (v i) 0
  let vm : Fin 8 → ℤ := fun i ↦ max (-v i) 0
  have hvp_nn (i : Fin 8) : 0 ≤ vp i := le_max_right _ _
  have hvm_nn (i : Fin 8) : 0 ≤ vm i := le_max_right _ _
  have hsub (i : Fin 8) : v i = vp i - vm i := by simp only [vp, vm]; omega
  have hmul (i : Fin 8) : vp i * vm i = 0 := by
    by_cases h : 0 ≤ v i
    · have : max (-v i) 0 = 0 := max_eq_right (by omega)
      simp [vp, vm, this]
    · have : max (v i) 0 = 0 := max_eq_right (by omega)
      simp [vp, vm, this]
  have hcross : 0 ≤ E8.form v v - E8.form vp vp - E8.form vm vm := by
    have heq : E8.form v v - E8.form vp vp - E8.form vm vm =
        2 * (vp 0 * vm 1 + vm 0 * vp 1 + vp 0 * vm 2 + vm 0 * vp 2 + vp 0 * vm 4 + vm 0 * vp 4 +
          vp 2 * vm 3 + vm 2 * vp 3 + vp 4 * vm 5 + vm 4 * vp 5 + vp 5 * vm 6 + vm 5 * vp 6 +
          vp 6 * vm 7 + vm 6 * vp 7) := by
      calc E8.form v v - E8.form vp vp - E8.form vm vm
        _ = 2 * (vp 0 * vm 1 + vm 0 * vp 1 + vp 0 * vm 2 + vm 0 * vp 2 + vp 0 * vm 4 + vm 0 * vp 4 +
              vp 2 * vm 3 + vm 2 * vp 3 + vp 4 * vm 5 + vm 4 * vp 5 + vp 5 * vm 6 + vm 5 * vp 6 +
              vp 6 * vm 7 + vm 6 * vp 7) -
            4 * (vp 0 * vm 0 + vp 1 * vm 1 + vp 2 * vm 2 + vp 3 * vm 3 +
              vp 4 * vm 4 + vp 5 * vm 5 + vp 6 * vm 6 + vp 7 * vm 7) := by
            rw [e8_form_self v, e8_form_self vp, e8_form_self vm]
            simp only [hsub 0, hsub 1, hsub 2, hsub 3, hsub 4, hsub 5, hsub 6, hsub 7]
            ring
        _ = _ := by
            simp only [hmul 0, hmul 1, hmul 2, hmul 3, hmul 4, hmul 5, hmul 6, hmul 7]
            ring
    rw [heq]
    have p01 := mul_nonneg (hvp_nn 0) (hvm_nn 1)
    have p10 := mul_nonneg (hvm_nn 0) (hvp_nn 1)
    have p02 := mul_nonneg (hvp_nn 0) (hvm_nn 2)
    have p20 := mul_nonneg (hvm_nn 0) (hvp_nn 2)
    have p04 := mul_nonneg (hvp_nn 0) (hvm_nn 4)
    have p40 := mul_nonneg (hvm_nn 0) (hvp_nn 4)
    have p23 := mul_nonneg (hvp_nn 2) (hvm_nn 3)
    have p32 := mul_nonneg (hvm_nn 2) (hvp_nn 3)
    have p45 := mul_nonneg (hvp_nn 4) (hvm_nn 5)
    have p54 := mul_nonneg (hvm_nn 4) (hvp_nn 5)
    have p56 := mul_nonneg (hvp_nn 5) (hvm_nn 6)
    have p65 := mul_nonneg (hvm_nn 5) (hvp_nn 6)
    have p67 := mul_nonneg (hvp_nn 6) (hvm_nn 7)
    have p76 := mul_nonneg (hvm_nn 6) (hvp_nn 7)
    linarith
  by_cases hvm0 : vm = 0
  · left
    intro i
    have hi : max (-v i) 0 = 0 := congrFun hvm0 i
    omega
  · right
    have hvp0 : vp = 0 := by
      by_contra hvp0
      have h1 := e8_form_ge_two_of_ne_zero hvp0
      have h2 := e8_form_ge_two_of_ne_zero hvm0
      rw [E8.IsRoot] at hv
      linarith
    intro i
    have hi : max (v i) 0 = 0 := congrFun hvp0 i
    omega

private theorem e8_nonneg_of_isRoot_of_pos {v : Fin 8 → ℤ} (hv : E8.IsRoot v) {k : Fin 8} (hk : 0 < v k) :
    ∀ i, 0 ≤ v i := by
  rcases e8_isRoot_sign_dichotomy hv with h | h
  · exact h
  · exact absurd (h k) (by omega)

private theorem e8_step_le_theta {v θ : Fin 8 → ℤ} {k : Fin 8} (hθk : θ k = 2)
    (hdiff : E8.form (θ - v) (θ - v) = 4 - 2 * v k) (hvk : 0 < v k) : ∀ i, v i ≤ θ i := by
  have hnn := e8_form_nonneg (θ - v)
  have hk_cases : v k = 2 ∨ v k = 1 := by omega
  rcases hk_cases with h2 | h1
  · have h0 : E8.form (θ - v) (θ - v) = 0 := by omega
    have heq : θ - v = 0 := (e8_form_eq_zero_iff _).1 h0
    intro i
    have hi := congrFun heq i
    change θ i - v i = 0 at hi
    omega
  · have hroot : E8.IsRoot (θ - v) := by rw [E8.IsRoot]; omega
    have hpos : 0 < (θ - v) k := by change 0 < θ k - v k; omega
    have hall := e8_nonneg_of_isRoot_of_pos hroot hpos
    intro i
    have hi := hall i
    change 0 ≤ θ i - v i at hi
    omega

private theorem e8_le_highestRoot_of_nonneg {v : Fin 8 → ℤ} (hv : E8.IsRoot v) (hnn : ∀ i, 0 ≤ v i) :
    ∀ i, v i ≤ E8.highestRoot i := by
  by_cases hv7 : 0 < v 7
  · refine e8_step_le_theta (θ := E8.highestRoot) (k := 7) rfl ?_ hv7
    rw [E8.IsRoot] at hv
    rw [e8_form_self] at hv ⊢
    simp only [Pi.sub_apply, E8.highestRoot, Matrix.cons_val]
    linarith
  have hz7 : v 7 = 0 := by have := hnn 7; omega
  by_cases hv3 : 0 < v 3
  · have hle7 : ∀ i, v i ≤ (![4, 2, 3, 2, 3, 2, 1, 0] : Fin 8 → ℤ) i := by
      refine e8_step_le_theta (θ := ![4, 2, 3, 2, 3, 2, 1, 0]) (k := 3) rfl ?_ hv3
      rw [E8.IsRoot] at hv
      rw [e8_form_self] at hv ⊢
      simp only [Pi.sub_apply, Matrix.cons_val, hz7] at hv ⊢
      linarith
    intro i
    have := hle7 i
    fin_cases i <;> simp [E8.highestRoot] at this ⊢ <;> omega
  have hz3 : v 3 = 0 := by have := hnn 3; omega
  by_cases hv5 : 0 < v 5
  · have hle6 : ∀ i, v i ≤ (![2, 1, 1, 0, 2, 2, 1, 0] : Fin 8 → ℤ) i := by
      refine e8_step_le_theta (θ := ![2, 1, 1, 0, 2, 2, 1, 0]) (k := 5) rfl ?_ hv5
      rw [E8.IsRoot] at hv
      rw [e8_form_self] at hv ⊢
      simp only [Pi.sub_apply, Matrix.cons_val, hz7, hz3] at hv ⊢
      linarith
    intro i
    have := hle6 i
    fin_cases i <;> simp [E8.highestRoot] at this ⊢ <;> omega
  have hz5 : v 5 = 0 := by have := hnn 5; omega
  have hd4 : 4 * v 6 ^ 2 + (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0) ^ 2 + (2 * v 4 - v 0) ^ 2 + v 0 ^ 2 = 4 := by
    rw [E8.IsRoot, e8_form_self] at hv
    rw [hz7, hz3, hz5] at hv
    linarith
  have hb0 : v 0 ≤ 2 := by
    nlinarith [sq_nonneg (v 6), sq_nonneg (2 * v 1 - v 0), sq_nonneg (2 * v 2 - v 0), sq_nonneg (2 * v 4 - v 0)]
  have hb6 : v 6 ≤ 1 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 - v 0), sq_nonneg (2 * v 2 - v 0), sq_nonneg (2 * v 4 - v 0)]
  have hb1 : v 1 ≤ 1 := by
    nlinarith [sq_nonneg (v 6), sq_nonneg (2 * v 2 - v 0), sq_nonneg (2 * v 4 - v 0), hnn 0]
  have hb2 : v 2 ≤ 1 := by
    nlinarith [sq_nonneg (v 6), sq_nonneg (2 * v 1 - v 0), sq_nonneg (2 * v 4 - v 0), hnn 0]
  have hb4 : v 4 ≤ 1 := by
    nlinarith [sq_nonneg (v 6), sq_nonneg (2 * v 1 - v 0), sq_nonneg (2 * v 2 - v 0), hnn 0]
  intro i
  fin_cases i <;> simp [E8.highestRoot] <;> omega

private theorem e8_isRoot_abs_le_aux {v : Fin 8 → ℤ} (hv : E8.IsRoot v) (i : Fin 8) :
    |v i| ≤ E8.highestRoot i := by
  rcases e8_isRoot_sign_dichotomy hv with hnn | hnp
  · rw [abs_of_nonneg (hnn i)]
    exact e8_le_highestRoot_of_nonneg hv hnn i
  · have hneg_root : E8.IsRoot (-v) := by
      rw [E8.IsRoot, e8_form_self] at hv ⊢
      simp only [Pi.neg_apply]
      linarith
    have hneg_nn : ∀ j, 0 ≤ (-v) j := fun j ↦ by simp; exact hnp j
    have hle := e8_le_highestRoot_of_nonneg hneg_root hneg_nn i
    rw [abs_of_nonpos (hnp i)]
    simpa using hle

/-- Pruned Cholesky tree parameterized by arbitrary coordinate lists so membership unfolds symbolically. -/
private def e8Gen (L0 L1 L2 L3 L4 L5 L6 L7 : List ℤ) : List (Fin 8 → ℤ) :=
  L0.flatMap fun v0 ↦
    let r0 := 2 * v0 ^ 2
    L1.flatMap fun v1 ↦
      let r1 := r0 + 30 * (2 * v1 - v0) ^ 2
      if 120 < r1 then [] else
      L2.flatMap fun v2 ↦
        let r2 := r1 + 10 * (3 * v2 - 2 * v0) ^ 2
        if 120 < r2 then [] else
        L3.flatMap fun v3 ↦
          let r3 := r2 + 30 * (2 * v3 - v2) ^ 2
          if 120 < r3 then [] else
          L4.flatMap fun v4 ↦
            let r4 := r3 + 3 * (5 * v4 - 4 * v0) ^ 2
            if 120 < r4 then [] else
            L5.flatMap fun v5 ↦
              let r5 := r4 + 5 * (4 * v5 - 3 * v4) ^ 2
              if 120 < r5 then [] else
              L6.flatMap fun v6 ↦
                let r6 := r5 + 10 * (3 * v6 - 2 * v5) ^ 2
                if 120 < r6 then [] else
                L7.flatMap fun v7 ↦
                  let r7 := r6 + 30 * (2 * v7 - v6) ^ 2
                  if r7 == 120 then [![v0, v1, v2, v3, v4, v5, v6, v7]] else []

/-- All 120 positive roots of E₈ generated by pruned Cholesky partial sums of `60 * E8.form v v = 120`. -/
private def e8PosRootsList : List (Fin 8 → ℤ) :=
  e8Gen [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3] [0, 1, 2, 3, 4] [0, 1, 2]
    [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4] [0, 1, 2, 3] [0, 1, 2]

private def enc8 (v : Fin 8 → ℤ) : ℤ :=
  ((((((v 0 * 10 + v 1) * 10 + v 2) * 10 + v 3) * 10 + v 4) * 10 + v 5) * 10 + v 6) * 10 + v 7

private theorem nodup_e8PosRootsList : e8PosRootsList.Nodup := by
  have hchain : (e8PosRootsList.map enc8).IsChain (· < ·) := by decide
  exact List.Nodup.of_map enc8 (hchain.pairwise.imp ne_of_lt)

private theorem mem_e8Gen (L0 L1 L2 L3 L4 L5 L6 L7 : List ℤ) (v : Fin 8 → ℤ) :
    v ∈ e8Gen L0 L1 L2 L3 L4 L5 L6 L7 ↔
      ∃ v0 ∈ L0, ∃ v1 ∈ L1, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 ∧
      ∃ v2 ∈ L2, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 ∧
      ∃ v3 ∈ L3, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 +
        30 * (2 * v3 - v2) ^ 2 ∧
      ∃ v4 ∈ L4, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 +
        30 * (2 * v3 - v2) ^ 2 + 3 * (5 * v4 - 4 * v0) ^ 2 ∧
      ∃ v5 ∈ L5, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 +
        30 * (2 * v3 - v2) ^ 2 + 3 * (5 * v4 - 4 * v0) ^ 2 + 5 * (4 * v5 - 3 * v4) ^ 2 ∧
      ∃ v6 ∈ L6, ¬ 120 < 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 +
        30 * (2 * v3 - v2) ^ 2 + 3 * (5 * v4 - 4 * v0) ^ 2 + 5 * (4 * v5 - 3 * v4) ^ 2 +
        10 * (3 * v6 - 2 * v5) ^ 2 ∧
      ∃ v7 ∈ L7, 2 * v0 ^ 2 + 30 * (2 * v1 - v0) ^ 2 + 10 * (3 * v2 - 2 * v0) ^ 2 +
        30 * (2 * v3 - v2) ^ 2 + 3 * (5 * v4 - 4 * v0) ^ 2 + 5 * (4 * v5 - 3 * v4) ^ 2 +
        10 * (3 * v6 - 2 * v5) ^ 2 + 30 * (2 * v7 - v6) ^ 2 = 120 ∧
      v = ![v0, v1, v2, v3, v4, v5, v6, v7] := by
  unfold e8Gen
  simp [List.mem_flatMap, apply_ite (v ∈ ·), beq_iff_eq]

private theorem mem_e8PosRootsList (v : Fin 8 → ℤ) :
    v ∈ e8PosRootsList ↔ E8.IsRoot v ∧ ∀ i, 0 ≤ v i := by
  rw [e8PosRootsList, mem_e8Gen]
  refine ⟨?_, fun ⟨hv, hnn⟩ ↦ ?_⟩
  · rintro ⟨v0, hv0, v1, hv1, -, v2, hv2, -, v3, hv3, -, v4, hv4, -, v5, hv5, -, v6, hv6, -,
      v7, hv7, hr7, rfl⟩
    have n0 : 0 ≤ v0 := by simp at hv0; omega
    have n1 : 0 ≤ v1 := by simp at hv1; omega
    have n2 : 0 ≤ v2 := by simp at hv2; omega
    have n3 : 0 ≤ v3 := by simp at hv3; omega
    have n4 : 0 ≤ v4 := by simp at hv4; omega
    have n5 : 0 ≤ v5 := by simp at hv5; omega
    have n6 : 0 ≤ v6 := by simp at hv6; omega
    have n7 : 0 ≤ v7 := by simp at hv7; omega
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [E8.IsRoot]
      have hs := e8_sos ![v0, v1, v2, v3, v4, v5, v6, v7]
      simp only [Matrix.cons_val] at hs
      omega
    · fin_cases i <;> simp [n0, n1, n2, n3, n4, n5, n6, n7]
  · have hle : ∀ i, v i ≤ E8.highestRoot i := e8_le_highestRoot_of_nonneg hv hnn
    have hs := e8_sos v
    rw [show E8.form v v = 2 from hv] at hs
    have hv0 : v 0 ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℤ) := by
      have := hnn 0; have := hle 0; simp [E8.highestRoot] at this ⊢; omega
    have hv1 : v 1 ∈ ([0, 1, 2, 3] : List ℤ) := by
      have := hnn 1; have := hle 1; simp [E8.highestRoot] at this ⊢; omega
    have hv2 : v 2 ∈ ([0, 1, 2, 3, 4] : List ℤ) := by
      have := hnn 2; have := hle 2; simp [E8.highestRoot] at this ⊢; omega
    have hv3 : v 3 ∈ ([0, 1, 2] : List ℤ) := by
      have := hnn 3; have := hle 3; simp [E8.highestRoot] at this ⊢; omega
    have hv4 : v 4 ∈ ([0, 1, 2, 3, 4, 5] : List ℤ) := by
      have := hnn 4; have := hle 4; simp [E8.highestRoot] at this ⊢; omega
    have hv5 : v 5 ∈ ([0, 1, 2, 3, 4] : List ℤ) := by
      have := hnn 5; have := hle 5; simp [E8.highestRoot] at this ⊢; omega
    have hv6 : v 6 ∈ ([0, 1, 2, 3] : List ℤ) := by
      have := hnn 6; have := hle 6; simp [E8.highestRoot] at this ⊢; omega
    have hv7 : v 7 ∈ ([0, 1, 2] : List ℤ) := by
      have := hnn 7; have := hle 7; simp [E8.highestRoot] at this ⊢; omega
    refine ⟨v 0, hv0, v 1, hv1, ?_, v 2, hv2, ?_, v 3, hv3, ?_, v 4, hv4, ?_, v 5, hv5, ?_,
      v 6, hv6, ?_, v 7, hv7, by omega, ?_⟩
    · nlinarith [sq_nonneg (3 * v 2 - 2 * v 0), sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
    · nlinarith [sq_nonneg (2 * v 3 - v 2), sq_nonneg (5 * v 4 - 4 * v 0),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
    · nlinarith [sq_nonneg (5 * v 4 - 4 * v 0), sq_nonneg (4 * v 5 - 3 * v 4),
        sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
    · nlinarith [sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
    · nlinarith [sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (2 * v 7 - v 6)]
    · nlinarith [sq_nonneg (2 * v 7 - v 6)]
    · ext i; fin_cases i <;> rfl

private theorem ncard_e8_filter (P : (Fin 8 → ℤ) → Prop) (p : (Fin 8 → ℤ) → Bool)
    (hpos : ∀ v, P v → ∃ k, 0 < v k) (hp : ∀ v, p v = true ↔ P v) :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ P v}.ncard = (e8PosRootsList.filter p).length := by
  classical
  let L := e8PosRootsList.filter p
  have hset : {v : Fin 8 → ℤ | E8.IsRoot v ∧ P v} = (L.toFinset : Set (Fin 8 → ℤ)) := by
    ext v
    simp only [Set.mem_ofPred, Finset.mem_coe, List.mem_toFinset, L, List.mem_filter,
      mem_e8PosRootsList, hp]
    refine ⟨fun ⟨hv, hPv⟩ ↦ ?_, fun ⟨⟨hv, _⟩, hPv⟩ ↦ ⟨hv, hPv⟩⟩
    obtain ⟨k, hk⟩ := hpos v hPv
    exact ⟨⟨hv, e8_nonneg_of_isRoot_of_pos hv hk⟩, hPv⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_e8PosRootsList.filter p)]

private def e7Extend (u : Fin 7 → ℤ) : Fin 8 → ℤ := ![u 0, u 1, u 2, u 3, u 4, u 5, u 6, 0]

private theorem e7Extend_injective : Function.Injective e7Extend := fun u₁ u₂ h ↦ by
  ext i
  have hi := congrFun h i.castSucc
  fin_cases i <;> simpa [e7Extend] using hi

private theorem e8_isRoot_e7Extend (u : Fin 7 → ℤ) : E8.IsRoot (e7Extend u) ↔ E7.IsRoot u := by
  unfold E8.IsRoot E7.IsRoot E8.form E7.form E7.cartan E8.cartan e7Extend
  simp [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_seven]

private theorem image_e7Extend (P : (Fin 7 → ℤ) → Prop) :
    e7Extend '' {u : Fin 7 → ℤ | E7.IsRoot u ∧ P u} =
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 0 ∧ P (fun i ↦ v i.castSucc)} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred]
  refine ⟨?_, fun ⟨hv, hv7, hP⟩ ↦ ?_⟩
  · rintro ⟨u, ⟨hu, hP⟩, rfl⟩
    have hcomp : (fun i : Fin 7 ↦ e7Extend u i.castSucc) = u := by
      ext i; fin_cases i <;> rfl
    exact ⟨(e8_isRoot_e7Extend u).2 hu, rfl, hcomp.symm ▸ hP⟩
  · have hrestore : e7Extend (fun i : Fin 7 ↦ v i.castSucc) = v := by
      ext i; fin_cases i <;> simp [e7Extend, hv7]
    exact ⟨fun i ↦ v i.castSucc, ⟨(e8_isRoot_e7Extend _).1 (hrestore.symm ▸ hv), hP⟩, hrestore⟩

private def e6Extend (w : Fin 6 → ℤ) : Fin 8 → ℤ := ![w 0, w 1, w 2, w 3, w 4, w 5, 0, 0]

private theorem e6Extend_injective : Function.Injective e6Extend := fun w₁ w₂ h ↦ by
  ext i
  have hi := congrFun h i.castSucc.castSucc
  fin_cases i <;> simpa [e6Extend] using hi

private theorem e8_isRoot_e6Extend (w : Fin 6 → ℤ) : E8.IsRoot (e6Extend w) ↔ E6.IsRoot w := by
  unfold E8.IsRoot E6.IsRoot E8.form E6.form E6.cartan E7.cartan E8.cartan e6Extend
  simp [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_six]

private theorem image_e6Extend (P : (Fin 6 → ℤ) → Prop) :
    e6Extend '' {w : Fin 6 → ℤ | E6.IsRoot w ∧ P w} =
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 0 ∧ v 6 = 0 ∧ P (fun i ↦ v i.castSucc.castSucc)} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred]
  refine ⟨?_, fun ⟨hv, hv7, hv6, hP⟩ ↦ ?_⟩
  · rintro ⟨w, ⟨hw, hP⟩, rfl⟩
    have hcomp : (fun i : Fin 6 ↦ e6Extend w i.castSucc.castSucc) = w := by
      ext i; fin_cases i <;> rfl
    exact ⟨(e8_isRoot_e6Extend w).2 hw, rfl, rfl, hcomp.symm ▸ hP⟩
  · have hrestore : e6Extend (fun i : Fin 6 ↦ v i.castSucc.castSucc) = v := by
      ext i; fin_cases i <;> simp [e6Extend, hv6, hv7]
    exact ⟨fun i ↦ v i.castSucc.castSucc, ⟨(e8_isRoot_e6Extend _).1 (hrestore.symm ▸ hv), hP⟩, hrestore⟩

/-- The unipotent radical of the maximal parabolic subgroup of E₈ at the end of the long arm has a Heisenberg structure:
`56` roots with coefficient one and one root with coefficient two. Used for Theorems 36.5 and 40.6. -/
theorem E8.ncard_roots_node7 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 1}.ncard = 56 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 7 = 2}.ncard = 1 := by
  refine ⟨?_, ?_⟩
  · rw [ncard_e8_filter (fun v ↦ v 7 = 1) (fun v ↦ v 7 == 1) (fun v h ↦ ⟨7, by omega⟩) (by simp)]
    decide
  · rw [ncard_e8_filter (fun v ↦ v 7 = 2) (fun v ↦ v 7 == 2) (fun v h ↦ ⟨7, by omega⟩) (by simp)]
    decide

/-- The grading of E₈ by the coefficient at node `6` has `54`, `27` and `2` roots in degrees one, two and three. Used
for Theorem 43.4. -/
theorem E8.ncard_roots_node6 :
    {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 1}.ncard = 54 ∧ {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 2}.ncard = 27 ∧
      {v : Fin 8 → ℤ | E8.IsRoot v ∧ v 6 = 3}.ncard = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ncard_e8_filter (fun v ↦ v 6 = 1) (fun v ↦ v 6 == 1) (fun v h ↦ ⟨6, by omega⟩) (by simp)]
    decide
  · rw [ncard_e8_filter (fun v ↦ v 6 = 2) (fun v ↦ v 6 == 2) (fun v h ↦ ⟨6, by omega⟩) (by simp)]
    decide
  · rw [ncard_e8_filter (fun v ↦ v 6 = 3) (fun v ↦ v 6 == 3) (fun v h ↦ ⟨6, by omega⟩) (by simp)]
    decide

/-- The grading of E₇ by the coefficient at node `3` has `32` roots in degree one and one root in degree two. Used for
Theorem 36.5. -/
theorem E7.ncard_roots_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 1}.ncard = 32 ∧ {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 3 = 2}.ncard = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ e7Extend_injective, image_e7Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 3 = 1)}.ncard = 32
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 3 = 1) (fun v ↦ v 7 == 0 && v 3 == 1)
      (fun v h ↦ ⟨3, by omega⟩) (by simp)]
    decide
  · rw [← Set.ncard_image_of_injective _ e7Extend_injective, image_e7Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 3 = 2)}.ncard = 1
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 3 = 2) (fun v ↦ v 7 == 0 && v 3 == 2)
      (fun v h ↦ ⟨3, by omega⟩) (by simp)]
    decide

/-- Of the `27` roots of E₇ with coefficient one at node `6`, exactly `10` have coefficient zero at node `3`, exactly
`16` have coefficient one there, and only the highest root has coefficient two. Used for Theorem 20.11. -/
theorem E7.ncard_roots_node6_node3 :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 0}.ncard = 10 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 1}.ncard = 16 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ v 3 = 2} = {E7.highestRoot} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ e7Extend_injective, image_e7Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 6 = 1 ∧ v 3 = 0)}.ncard = 10
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 6 = 1 ∧ v 3 = 0)
      (fun v ↦ v 7 == 0 && v 6 == 1 && v 3 == 0) (fun v h ↦ ⟨6, by omega⟩) (by simp [and_assoc])]
    decide
  · rw [← Set.ncard_image_of_injective _ e7Extend_injective, image_e7Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 6 = 1 ∧ v 3 = 1)}.ncard = 16
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 6 = 1 ∧ v 3 = 1)
      (fun v ↦ v 7 == 0 && v 6 == 1 && v 3 == 1) (fun v h ↦ ⟨6, by omega⟩) (by simp [and_assoc])]
    decide
  · have hlist : e8PosRootsList.filter (fun v ↦ v 7 == 0 && v 6 == 1 && v 3 == 2) =
        [e7Extend E7.highestRoot] := by decide
    ext u
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    refine ⟨fun ⟨hu, hu6, hu3⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨E7.isRoot_highestRoot, rfl, rfl⟩⟩
    have hv : E8.IsRoot (e7Extend u) := (e8_isRoot_e7Extend u).2 hu
    have hpos : 0 < e7Extend u 6 := by simp [e7Extend, hu6]
    have hmem : e7Extend u ∈ e8PosRootsList.filter (fun v ↦ v 7 == 0 && v 6 == 1 && v 3 == 2) := by
      rw [List.mem_filter, mem_e8PosRootsList]
      exact ⟨⟨hv, e8_nonneg_of_isRoot_of_pos hv hpos⟩, by simp [e7Extend, hu6, hu3]⟩
    rw [hlist, List.mem_singleton] at hmem
    exact e7Extend_injective hmem

/-- The positive roots of E₆ outside the subsystem D₄ on the nodes `0, 1, 2, 4` fall into three sets of eight, by their
coefficients at the nodes `3` and `5`. Used for Theorem 21.7. -/
theorem E6.ncard_roots_outside_D4 :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 0}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 0 ∧ v 5 = 1}.ncard = 8 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ v 5 = 1}.ncard = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ e6Extend_injective, image_e6Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 1 ∧ v 5 = 0)}.ncard = 8
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 1 ∧ v 5 = 0)
      (fun v ↦ v 7 == 0 && v 6 == 0 && v 3 == 1 && v 5 == 0)
      (fun v h ↦ ⟨3, by omega⟩) (by simp [and_assoc])]
    decide
  · rw [← Set.ncard_image_of_injective _ e6Extend_injective, image_e6Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 0 ∧ v 5 = 1)}.ncard = 8
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 0 ∧ v 5 = 1)
      (fun v ↦ v 7 == 0 && v 6 == 0 && v 3 == 0 && v 5 == 1)
      (fun v h ↦ ⟨5, by omega⟩) (by simp [and_assoc])]
    decide
  · rw [← Set.ncard_image_of_injective _ e6Extend_injective, image_e6Extend]
    change {v : Fin 8 → ℤ | E8.IsRoot v ∧ (v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 1 ∧ v 5 = 1)}.ncard = 8
    rw [ncard_e8_filter (fun v ↦ v 7 = 0 ∧ v 6 = 0 ∧ v 3 = 1 ∧ v 5 = 1)
      (fun v ↦ v 7 == 0 && v 6 == 0 && v 3 == 1 && v 5 == 1)
      (fun v h ↦ ⟨3, by omega⟩) (by simp [and_assoc])]
    decide

/-- The coefficients of a root of E₈ are bounded by those of the highest root. This makes all counts above finite. -/
theorem E8.IsRoot.abs_le {v : Fin 8 → ℤ} (hv : E8.IsRoot v) (i : Fin 8) : |v i| ≤ E8.highestRoot i :=
  e8_isRoot_abs_le_aux hv i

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
