/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# Matrices of determinant one over the dual numbers

Let `O` be a commutative ring, and let `O[ε]` be the ring of dual numbers, with `ε² = 0`. Every invertible matrix over
`O[ε]` has the form `(1 + ε N) g` with a unique invertible matrix `g` and a unique matrix `N` over `O`. In TauCeti the
matrix `(1 + ε N) g` is called `TauCeti.firstOrderMatrix g N`. It has determinant one if and only if `g` belongs to
`SL_n(O)` and `N` has trace zero. In a product the matrices `g` are multiplied, and

`(1 + ε N) g (1 + ε N') g' = (1 + ε (N + g N' g⁻¹)) g g'`.

So for a subgroup `Γ` of `SL_n(O)` and an additive group `S` of matrices that is stable under conjugation by `Γ`, the
matrices `(1 + ε N) g` of determinant one with `g ∈ Γ` and `N ∈ S` form a subgroup of `SL_n(O[ε])`.

## Main definitions and results

* `DualNumberMatrix.constPart M` and `DualNumberMatrix.epsPart M`: the matrices `g` and `N` of `M = (1 + ε N) g`. They
  are characterized by `DualNumberMatrix.coe_eq_firstOrderMatrix_iff`.
* `DualNumberMatrix.ofParts N hN g`: the matrix `(1 + ε N) g`, for `g` in `SL_n(O)` and `N` of trace zero.
* `DualNumberMatrix.epsPart_mul` and `DualNumberMatrix.epsPart_inv`: the matrix `N` of a product and of an inverse.
* `DualNumberMatrix.jetSubgroup Γ S h`: the subgroup of the matrices `(1 + ε N) g` with `g ∈ Γ` and `N ∈ S`.
* `DualNumberMatrix.mem_ker_reduction_iff`: the matrices that are congruent to the identity matrix modulo an ideal.

Used for Theorem 39.8.
-/

@[expose] public section

open Matrix DualNumber TauCeti

namespace Functoriality

namespace DualNumberMatrix

variable {n O : Type*} [Fintype n] [DecidableEq n] [CommRing O]

/-- The value at `ε = 0` of a matrix of determinant one over the dual numbers `O[ε]`. -/
def constPart : SpecialLinearGroup n O[ε] →* SpecialLinearGroup n O :=
  SpecialLinearGroup.map (TrivSqZeroExt.fstHom O O O).toRingHom

/-- The entries of the value at `ε = 0`. -/
@[simp]
theorem constPart_apply (M : SpecialLinearGroup n O[ε]) (i j : n) : constPart M i j = (M i j).fst := rfl

/-- The matrix `N` in the decomposition `M = (1 + ε N) g` of a matrix `M` of determinant one over the dual numbers,
where `g` is the value of `M` at `ε = 0`. -/
def epsPart (M : SpecialLinearGroup n O[ε]) : Matrix n n O :=
  M.1.map TrivSqZeroExt.snd * (constPart M)⁻¹.1

/-- The product of the two parts of a matrix `M` is the coefficient of `ε` in `M`. -/
theorem epsPart_mul_constPart (M : SpecialLinearGroup n O[ε]) :
    epsPart M * (constPart M).1 = M.1.map TrivSqZeroExt.snd := by
  rw [epsPart, mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, mul_one]

/-- Every matrix of determinant one over the dual numbers has the form `(1 + ε N) g`. -/
theorem coe_eq_firstOrderMatrix (M : SpecialLinearGroup n O[ε]) :
    (M : GL n O[ε]) = firstOrderMatrix (constPart M : GL n O) (epsPart M) := by
  refine Units.ext (Matrix.ext fun i j ↦ TrivSqZeroExt.ext ?_ ?_)
  · rw [coe_firstOrderMatrix, fst_dualNumberMatrix_apply]
    rfl
  · rw [coe_firstOrderMatrix, snd_dualNumberMatrix_apply]
    exact (congrFun₂ (epsPart_mul_constPart M) i j).symm

/-- In the decomposition `M = (1 + ε N) g` the matrices `N` and `g` are determined by `M`. -/
theorem coe_eq_firstOrderMatrix_iff {M : SpecialLinearGroup n O[ε]} {N : Matrix n n O} {g : SpecialLinearGroup n O} :
    (M : GL n O[ε]) = firstOrderMatrix (g : GL n O) N ↔ epsPart M = N ∧ constPart M = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [coe_eq_firstOrderMatrix] at h
    have hg := congrArg (glDualNumberReduction n O) h
    rw [glDualNumberReduction_firstOrderMatrix, glDualNumberReduction_firstOrderMatrix] at hg
    rw [hg] at h
    exact ⟨firstOrderMatrix_injective _ h, SpecialLinearGroup.toGL_injective hg⟩
  · rintro ⟨rfl, rfl⟩
    exact coe_eq_firstOrderMatrix M

/-- The matrix `N` in the decomposition `(1 + ε N) g` has trace zero. -/
theorem trace_epsPart (M : SpecialLinearGroup n O[ε]) : (epsPart M).trace = 0 := by
  have h := det_firstOrderMatrix (constPart M : GL n O) (epsPart M)
  rw [← coe_eq_firstOrderMatrix, SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.coe_GL_coe_matrix, M.det_coe,
    (constPart M).det_coe, mul_one] at h
  simpa using (congrArg TrivSqZeroExt.snd h).symm

/-- The matrix `(1 + ε N) g` as an element of `SL_n(O[ε])`, for `g` in `SL_n(O)` and a matrix `N` of trace zero. -/
def ofParts (N : Matrix n n O) (hN : N.trace = 0) (g : SpecialLinearGroup n O) : SpecialLinearGroup n O[ε] :=
  ⟨firstOrderMatrix (g : GL n O) N, by
    rw [det_firstOrderMatrix, SpecialLinearGroup.coe_GL_coe_matrix, g.det_coe, hN, zero_mul, TrivSqZeroExt.inr_zero,
      add_zero, TrivSqZeroExt.inl_one]⟩

/-- The matrix `N` of `(1 + ε N) g`. -/
@[simp]
theorem epsPart_ofParts (N : Matrix n n O) (hN : N.trace = 0) (g : SpecialLinearGroup n O) :
    epsPart (ofParts N hN g) = N :=
  (coe_eq_firstOrderMatrix_iff.mp (Units.ext rfl)).1

/-- The value of `(1 + ε N) g` at `ε = 0`. -/
@[simp]
theorem constPart_ofParts (N : Matrix n n O) (hN : N.trace = 0) (g : SpecialLinearGroup n O) :
    constPart (ofParts N hN g) = g :=
  (coe_eq_firstOrderMatrix_iff.mp (Units.ext rfl)).2

/-- The matrix `N` of a product: `(1 + ε N) g (1 + ε N') g' = (1 + ε (N + g N' g⁻¹)) g g'`. -/
theorem epsPart_mul (M M' : SpecialLinearGroup n O[ε]) :
    epsPart (M * M') = epsPart M + (constPart M).1 * epsPart M' * (constPart M)⁻¹.1 := by
  refine (coe_eq_firstOrderMatrix_iff (g := constPart M * constPart M').mp ?_).1
  rw [map_mul, map_mul, coe_eq_firstOrderMatrix M, coe_eq_firstOrderMatrix M', firstOrderMatrix_mul]
  rfl

/-- The matrix `N` of the identity matrix is zero. -/
theorem epsPart_one : epsPart (1 : SpecialLinearGroup n O[ε]) = 0 :=
  (coe_eq_firstOrderMatrix_iff (g := 1).mp (by simp)).1

/-- The matrix `N` of an inverse: the inverse of `(1 + ε N) g` is `(1 - ε g⁻¹ N g) g⁻¹`. -/
theorem epsPart_inv (M : SpecialLinearGroup n O[ε]) :
    epsPart M⁻¹ = -((constPart M)⁻¹.1 * epsPart M * (constPart M).1) := by
  have h := epsPart_mul M⁻¹ M
  rw [inv_mul_cancel, epsPart_one, map_inv, inv_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Let `Γ` be a subgroup of `SL_n(O)`, and let `S` be an additive group of matrices that is stable under conjugation
by the elements of `Γ`. The matrices `(1 + ε N) g` of determinant one with `N ∈ S` and `g ∈ Γ` form a subgroup of
`SL_n(O[ε])`. -/
def jetSubgroup (Γ : Subgroup (SpecialLinearGroup n O)) (S : AddSubgroup (Matrix n n O))
    (h : ∀ g ∈ Γ, ∀ N ∈ S, g.1 * N * g⁻¹.1 ∈ S) : Subgroup (SpecialLinearGroup n O[ε]) where
  carrier := {M | constPart M ∈ Γ ∧ epsPart M ∈ S}
  mul_mem' {M M'} hM hM' := ⟨by rw [map_mul]; exact mul_mem hM.1 hM'.1, by
    rw [epsPart_mul]; exact add_mem hM.2 (h _ hM.1 _ hM'.2)⟩
  one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [epsPart_one]; exact zero_mem _⟩
  inv_mem' {M} hM := ⟨by rw [map_inv]; exact inv_mem hM.1, by
    have := h _ (inv_mem hM.1) _ hM.2
    rw [inv_inv] at this
    rw [epsPart_inv]
    exact neg_mem this⟩

/-- The elements of the subgroup `jetSubgroup Γ S h`. -/
theorem mem_jetSubgroup_iff {Γ : Subgroup (SpecialLinearGroup n O)} {S : AddSubgroup (Matrix n n O)}
    {h : ∀ g ∈ Γ, ∀ N ∈ S, g.1 * N * g⁻¹.1 ∈ S} {M : SpecialLinearGroup n O[ε]} :
    M ∈ jetSubgroup Γ S h ↔ constPart M ∈ Γ ∧ epsPart M ∈ S := .rfl

/-- The reduction of matrices of determinant one over the dual numbers modulo an ideal `I` of `O`. -/
def reduction (I : Ideal O) : SpecialLinearGroup n O[ε] →* SpecialLinearGroup n (O ⧸ I)[ε] :=
  SpecialLinearGroup.map (Ideal.Quotient.mkₐ O I).dualNumberMap.toRingHom

/-- A matrix `(1 + ε N) g` is the identity matrix modulo `I` if and only if the entries of `g - 1` and of `N` belong
to `I`. -/
theorem mem_ker_reduction_iff {I : Ideal O} {M : SpecialLinearGroup n O[ε]} : M ∈ (reduction I).ker ↔
    (∀ i j, constPart M i j - (1 : Matrix n n O) i j ∈ I) ∧ ∀ i j, epsPart M i j ∈ I := by
  have h1 : M ∈ (reduction I).ker ↔ (∀ i j, constPart M i j - (1 : Matrix n n O) i j ∈ I) ∧
      ∀ i j, (M.1 i j).snd ∈ I := by
    simp only [MonoidHom.mem_ker, ← forall_and, SpecialLinearGroup.ext_iff]
    refine forall₂_congr fun i j ↦ ?_
    rw [TrivSqZeroExt.ext_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    obtain rfl | h := eq_or_ne i j <;> simp [reduction, *]
  rw [h1]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · exact Submodule.sum_mem I fun l _ ↦ I.mul_mem_right _ (h i l)
  · have := congrFun₂ (epsPart_mul_constPart M) i j
    rw [Matrix.map_apply] at this
    exact this ▸ Submodule.sum_mem I fun l _ ↦ I.mul_mem_right _ (h i l)

end DualNumberMatrix

end Functoriality
