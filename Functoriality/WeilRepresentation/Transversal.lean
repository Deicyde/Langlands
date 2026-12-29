/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Functoriality.WeilRepresentation.UnitaryGroup
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.StableRange.Semilocal

/-!
# Transversals of Lagrangian subspaces

Let `L` be a quadratic étale algebra over a local ring `K`, for example over a field, and let `g = (a b; c d)` be an
element of the quasi-split unitary group `evenUnitaryGroup ι L`. The upper right block of `g n(T) w₀` is `a + b T`, for
every Hermitian matrix `T`. This file proves that `a + b T` is invertible for a suitable `T`
(`exists_isUnit_toBlocks₁₂`). In terms of geometry, the column vectors `w` in `L^ι ⊕ L^ι` with `(a b) w = 0` form a
Lagrangian submodule, and the theorem says that the graph of some Hermitian matrix is transversal to it.

If `K` is an infinite field, then the same `T` can be chosen for finitely many elements `g`
(`exists_forall_isUnit_toBlocks₁₂`), because on a line `T₁ + x (T₂ - T₁)` in the space of Hermitian matrices the matrix
`a + b T` is invertible for no `x` in `K` or for all but finitely many.

## The proof

The two kinds of quadratic étale algebras over a field are treated separately. If `L` is a field, then `V b U` is a
diagonal matrix `P` with entries `0` and `1` for suitable invertible matrices `V` and `U`. This reduces the problem to
`b = P`, and then `T = P - a P` is a solution. If `L = K × K`, then the Hermitian matrices are the pairs of a matrix `t`
and its transpose. Matrix rings over a field have stable range one, so the first component of `a + b T` is invertible
for some `t`, and the equation `a b* = b a*` implies that the second one is invertible for the same `t`. Over a local
ring, the problem is solved over the residue field first. A Hermitian matrix over the residue algebra has the form
`X + X*`, so it can be lifted to a Hermitian matrix.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 168–173).
-/

@[expose] public section

open Matrix TauCeti

open scoped TensorProduct

namespace Functoriality.EvenUnitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fields -/

/-- The transversal for a Hermitian idempotent matrix `P` in place of `b`, over any commutative ring. -/
private theorem exists_isHermitian_isUnit_add_mul_of_isIdempotentElem {R : Type*} [CommRing R] [StarRing R]
    {a P c d : Matrix ι ι R} (hP : P.IsHermitian) (hPP : P * P = P) (hab : a * Pᴴ = P * aᴴ) (h : a * c + P * d = 1) :
    ∃ T : Matrix ι ι R, T.IsHermitian ∧ IsUnit (a + P * T) := by
  rw [hP.eq] at hab
  refine ⟨P - a * P, by rw [IsHermitian, conjTranspose_sub, conjTranspose_mul, hP.eq, hab], ?_⟩
  have h1 : P * (a * P) = a * P := by rw [hab, ← mul_assoc, hPP]
  rw [mul_sub, hPP, h1, ← add_sub_assoc]
  -- the matrix `m = a + P - a P` satisfies `m P = P`, and this gives a right inverse
  set m := a + P - a * P with hm
  have h2 : m * P = P := by rw [hm, sub_mul, add_mul, hPP, mul_assoc, hPP, add_sub_cancel_left]
  refine IsUnit.of_mul_eq_one ((1 - P + P * aᴴ) * c + P * d) ?_
  calc m * ((1 - P + P * aᴴ) * c + P * d) = (m - m * P + m * P * aᴴ) * c + m * P * d := by noncomm_ring
    _ = a * c + P * d := by rw [h2, ← hab, hm]; noncomm_ring
    _ = 1 := h

/-- Transversals if `L` is a field. -/
private theorem exists_isHermitian_isUnit_add_mul_of_field {L : Type*} [Field L] [StarRing L] {a b c d : Matrix ι ι L}
    (hab : a * bᴴ = b * aᴴ) (h : a * c + b * d = 1) : ∃ T : Matrix ι ι L, T.IsHermitian ∧ IsUnit (a + b * T) := by
  -- there are invertible matrices `V` and `U` such that `V b U` is Hermitian and idempotent
  obtain ⟨V, U, e, hV, hU, hP⟩ := exists_rank_normal_form b
  have := hV.invertible
  have := hU.invertible
  obtain ⟨T, hT, hu⟩ := exists_isHermitian_isUnit_add_mul_of_isIdempotentElem (a := V * a * Uᴴ⁻¹) (P := V * b * U)
    (c := Uᴴ * c * V⁻¹) (d := U⁻¹ * d * V⁻¹)
    (by rw [hP, IsHermitian, conjTranspose_submatrix, fromBlocks_conjTranspose]; simp)
    (by rw [hP, submatrix_mul_equiv, fromBlocks_multiply]; simp)
    (by
      simp only [conjTranspose_mul, mul_assoc, conjTranspose_nonsing_inv, conjTranspose_conjTranspose,
        inv_mul_cancel_left_of_invertible, mul_inv_cancel_left_of_invertible]
      rw [← mul_assoc a, hab, mul_assoc])
    (by
      simp only [mul_assoc, mul_inv_cancel_left_of_invertible, inv_mul_cancel_left_of_invertible]
      rw [← mul_add, ← mul_assoc a, ← mul_assoc b, ← add_mul, h, one_mul, mul_inv_of_invertible])
  refine ⟨U * T * Uᴴ, isHermitian_mul_mul_conjTranspose U hT, ?_⟩
  have h1 : a + b * (U * T * Uᴴ) = V⁻¹ * (V * a * Uᴴ⁻¹ + V * b * U * T) * Uᴴ := by
    simp only [mul_add, add_mul, mul_assoc, inv_mul_cancel_left_of_invertible, inv_mul_of_invertible, mul_one]
  rw [h1]
  exact ((isUnit_of_invertible _).mul hu).mul (isUnit_of_invertible _)

/-- Transversals if `L` is the split algebra. -/
private theorem exists_isHermitian_isUnit_add_mul_of_algEquiv {K L : Type*} [Field K] [CommRing L] [StarRing L]
    [Algebra K L] (e : L ≃ₐ[K] K × K) (he : ∀ x, e (star x) = (e x).swap) {a b c d : Matrix ι ι L}
    (hab : a * bᴴ = b * aᴴ) (h : a * c + b * d = 1) : ∃ T : Matrix ι ι L, T.IsHermitian ∧ IsUnit (a + b * T) := by
  -- the first projection; a matrix `m` is invertible if `p m` and `p m*` are invertible
  let q : L →+* K := (RingHom.fst K K).comp e
  let p : Matrix ι ι L →+* Matrix ι ι K := q.mapMatrix
  have hp {m : Matrix ι ι L} (h₁ : IsUnit (p m)) (h₂ : IsUnit (p mᴴ)) : IsUnit m := by
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det] at h₁ h₂
    rw [det_conjTranspose] at h₂
    rw [isUnit_iff_isUnit_det, ← _root_.isUnit_map_iff e, Prod.isUnit_iff]
    exact ⟨h₁, by simpa [q, he] using h₂⟩
  -- a matrix `t` such that `p a + p b t` is invertible, and the Hermitian matrix `T` with `p T = t`
  obtain ⟨t, M, hM⟩ := hasStableRangeLE_one_iff.1 (hasStableRangeLE_one_matrix K ι) (p a) (p b) (p c) (p d)
    (by rw [← map_mul, ← map_mul, ← map_add, h, map_one])
  let T : Matrix ι ι L := .of fun i j ↦ e.symm (t i j, t j i)
  have hT : T.IsHermitian := .ext fun i j ↦ e.injective (by simp [T, he])
  have hpT : p T = t := by ext i j; simp [p, q, T]
  refine ⟨T, hT, hp ⟨M, by simp [hM, hpT]⟩ ?_⟩
  -- the matrix `n = p (a + b T)*` satisfies `M (p b*) = (p b) n`, and this gives a left inverse
  rw [conjTranspose_add, conjTranspose_mul, hT.eq, map_add, map_mul, hpT]
  set n := p aᴴ + t * p bᴴ with hn
  let r : Matrix ι ι K := ((M⁻¹ : GL ι K) : Matrix ι ι K) * p b
  have h1 : r * n = p bᴴ := by
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, hM, hn, add_mul, mul_add, ← map_mul, ← hab, map_mul, mul_assoc]
  refine IsUnit.of_mul_eq_one_right (p cᴴ * (1 - t * r) + p dᴴ * r) ?_
  calc (p cᴴ * (1 - t * r) + p dᴴ * r) * n = p cᴴ * (n - t * (r * n)) + p dᴴ * (r * n) := by noncomm_ring
    _ = p (a * c + b * d)ᴴ := by
      rw [h1, hn, add_sub_cancel_right, ← map_mul, ← map_mul, ← map_add, conjTranspose_add, conjTranspose_mul,
        conjTranspose_mul]
    _ = 1 := by rw [h, conjTranspose_one, map_one]

/-- Transversals if `L` is a quadratic étale algebra over a field. -/
private theorem exists_isHermitian_isUnit_add_mul_of_isQuadraticEtale (K : Type*) {L : Type*} [Field K] [CommRing L]
    [StarRing L] [Algebra K L] [IsQuadraticEtale K L] (a b c d : Matrix ι ι L) (hab : a * bᴴ = b * aᴴ)
    (h : a * c + b * d = 1) : ∃ T : Matrix ι ι L, T.IsHermitian ∧ IsUnit (a + b * T) := by
  obtain hL | ⟨e, he⟩ := IsQuadraticEtale.isField_or_exists_algEquiv K L
  · obtain ⟨_, rfl⟩ : ∃ F : Field L, F.toCommRing = ‹CommRing L› := ⟨hL.toField, rfl⟩
    exact exists_isHermitian_isUnit_add_mul_of_field hab h
  · exact exists_isHermitian_isUnit_add_mul_of_algEquiv e he hab h

/-! ### Local rings -/

/-- Transversals can be lifted along a surjective homomorphism `f` that commutes with the conjugations, if elements with
invertible images are invertible. -/
private theorem exists_isHermitian_isUnit_add_mul_of_surjective (κ : Type*) {S S' : Type*} [Field κ] [CommRing S]
    [StarRing S] [CommRing S'] [StarRing S'] [Algebra κ S'] [IsQuadraticEtale κ S'] (f : S →+* S') [IsLocalHom f]
    (hf : Function.Surjective f) (hstar : ∀ x, f (star x) = star (f x)) {a b c d : Matrix ι ι S} (hab : a * bᴴ = b * aᴴ)
    (h : a * c + b * d = 1) : ∃ T : Matrix ι ι S, T.IsHermitian ∧ IsUnit (a + b * T) := by
  have hconj (m : Matrix ι ι S) : f.mapMatrix mᴴ = (f.mapMatrix m)ᴴ := conjTranspose_map f hstar
  obtain ⟨T, hT, hu⟩ := exists_isHermitian_isUnit_add_mul_of_isQuadraticEtale κ (f.mapMatrix a) (f.mapMatrix b)
    (f.mapMatrix c) (f.mapMatrix d) (by rw [← hconj, ← hconj, ← map_mul, ← map_mul, hab])
    (by rw [← map_mul, ← map_mul, ← map_add, h, map_one])
  -- lift `T = ε T + (ε T)*`, for an element `ε` of trace one, to a Hermitian matrix `X + X*`
  obtain ⟨ε, hε⟩ := IsQuadraticEtale.exists_trace_eq_one κ S'
  choose s hs using hf
  let X : Matrix ι ι S := .of fun i j ↦ s (ε * T i j)
  have hX : f.mapMatrix (X + Xᴴ) = T := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, conjTranspose_apply, X, of_apply, map_add,
      hs, hstar, star_mul', hT.apply]
    rw [← add_mul, ← IsQuadraticEtale.algebraMap_trace (K := κ), hε, map_one, one_mul]
  refine ⟨X + Xᴴ, isHermitian_add_transpose_self X, isUnit_of_map_unit f.mapMatrix _ ?_⟩
  rwa [map_add, map_mul, hX]

/-- Let `L` be a quadratic étale algebra over a local ring `K`, and let `a` and `b` be square matrices over `L` such
that `a b*` is Hermitian and `(a b)` has a right inverse. Then there is a Hermitian matrix `T` such that `a + b T` is
invertible. -/
private theorem exists_isHermitian_isUnit_add_mul (K : Type*) {L : Type*} [CommRing K] [IsLocalRing K] [CommRing L]
    [StarRing L] [Algebra K L] [IsQuadraticEtale K L] (a b c d : Matrix ι ι L) (hab : a * bᴴ = b * aᴴ)
    (h : a * c + b * d = 1) : ∃ T : Matrix ι ι L, T.IsHermitian ∧ IsUnit (a + b * T) := by
  -- the reduction `f` from `L` to the algebra `κ ⊗ L` over the residue field `κ` of `K`
  let κ := IsLocalRing.ResidueField K
  let := IsQuadraticEtale.baseChangeStarRing K L κ
  have := IsQuadraticEtale.isQuadraticEtale_baseChange K L κ
  let f : L →ₐ[K] κ ⊗[K] L := Algebra.TensorProduct.includeRight
  -- if `f x` is invertible, then the norm of `x` has an invertible image in `κ`, so `x * star x` is invertible
  have : IsLocalHom (f : L →+* κ ⊗[K] L) := ⟨fun x hx ↦ by
    have h1 : IsUnit (algebraMap K κ (Algebra.norm K x)) := by
      rw [← TauCeti.Algebra.norm_baseChange_tmul]
      exact hx.map (Algebra.norm κ)
    have h2 := (isUnit_of_map_unit (IsLocalRing.residue K) _ h1).map (algebraMap K L)
    rw [IsQuadraticEtale.algebraMap_norm] at h2
    exact isUnit_of_mul_isUnit_left h2⟩
  exact exists_isHermitian_isUnit_add_mul_of_surjective κ (f : L →+* κ ⊗[K] L)
    (Algebra.TensorProduct.includeRight_surjective _ IsLocalRing.residue_surjective)
    (fun x ↦ (IsQuadraticEtale.star_baseChange_tmul (1 : κ) x).symm) hab h

/-! ### Elements of the unitary group -/

/-- The upper right block of `g n(T) w₀` is `a + b T`, for `g = (a b; c d)`. -/
private theorem toBlocks₁₂_mul_unip_mul_weyl {L : Type*} [CommRing L] [StarRing L] (g : evenUnitaryGroup ι L)
    (T : selfAdjoint (Matrix ι ι L)) : (toMatrix (g * (unip T * weyl))).toBlocks₁₂ =
      (toMatrix g).toBlocks₁₁ + (toMatrix g).toBlocks₁₂ * (T : Matrix ι ι L) := by
  nth_rw 1 [toMatrix_mul, ← fromBlocks_toBlocks (toMatrix g)]
  simp [fromBlocks_multiply]

/-- **Transversals of Lagrangian submodules.** Let `L` be a quadratic étale algebra over a local ring `K`, for example
over a field. For every element `g` of the unitary group there is a Hermitian matrix `T` such that the upper right block
of `g n(T) w₀` is invertible. -/
theorem exists_isUnit_toBlocks₁₂ (K : Type*) {L : Type*} [CommRing K] [IsLocalRing K] [CommRing L] [StarRing L]
    [Algebra K L] [IsQuadraticEtale K L] (g : evenUnitaryGroup ι L) :
    ∃ T : selfAdjoint (Matrix ι ι L), IsUnit (toMatrix (g * (unip T * weyl))).toBlocks₁₂ := by
  obtain ⟨T, hT, h⟩ := exists_isHermitian_isUnit_add_mul K _ _ (toMatrix g).toBlocks₂₂ᴴ
    (-(toMatrix g).toBlocks₂₁ᴴ) (rows_eq g).1 (by rw [mul_neg, ← sub_eq_add_neg, (rows_eq g).2.2])
  exact ⟨⟨T, hT⟩, by rwa [toBlocks₁₂_mul_unip_mul_weyl]⟩

/-- Let `a` and `b` be elements of a finite-dimensional algebra over a field `K`. If `a + x b` is invertible for one `x`
in `K`, then it is invertible for all but finitely many `x`. -/
private theorem finite_setOf_not_isUnit_add_smul {K A : Type*} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {a b : A} {x₀ : K} (h : IsUnit (a + x₀ • b)) : {x : K | ¬ IsUnit (a + x • b)}.Finite := by
  obtain ⟨u, hu⟩ := h
  -- if `a + x b` is not invertible, then `x = x₀ + y⁻¹` for an element `y` of the spectrum of `-u⁻¹ b`
  refine ((Algebra.IsIntegral.isIntegral (R := K) (-((u⁻¹ : Aˣ) * b))).finite_spectrum.image fun y ↦ x₀ + y⁻¹).subset
    fun x hx ↦ ⟨(x - x₀)⁻¹, fun hy ↦ hx ?_, by simp⟩
  have hx₀ : x - x₀ ≠ 0 := fun h0 ↦ hx (by rw [sub_eq_zero.1 h0, ← hu]; exact u.isUnit)
  have h1 : a + x • b = u * ((x - x₀) • (algebraMap K A (x - x₀)⁻¹ - -((u⁻¹ : Aˣ) * b))) := by
    rw [sub_neg_eq_add, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hx₀, one_smul, mul_add,
      mul_one, mul_smul_comm, u.mul_inv_cancel_left, hu, sub_smul]
    abel
  rw [h1]
  exact u.isUnit.mul (hy.smul (Units.mk0 _ hx₀))

/-- **Common transversals.** Let `L` be a quadratic étale algebra over an infinite field `K`. For finitely many elements
`g` of the unitary group there is a Hermitian matrix `T` such that the upper right block of `g n(T) w₀` is invertible
for all of them. -/
theorem exists_forall_isUnit_toBlocks₁₂ (K : Type*) {L : Type*} [Field K] [Infinite K] [CommRing L] [StarRing L]
    [Algebra K L] [IsQuadraticEtale K L] (s : Finset (evenUnitaryGroup ι L)) :
    ∃ T : selfAdjoint (Matrix ι ι L), ∀ g ∈ s, IsUnit (toMatrix (g * (unip T * weyl))).toBlocks₁₂ := by
  classical
  simp only [toBlocks₁₂_mul_unip_mul_weyl]
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert g₀ s _ ih =>
    obtain ⟨T₁, h₁⟩ := ih
    obtain ⟨T₂, h₂⟩ := exists_isUnit_toBlocks₁₂ K g₀
    rw [toBlocks₁₂_mul_unip_mul_weyl] at h₂
    -- for every `g` almost all matrices `T₁ + x (T₂ - T₁)` are suitable, because the one for `x = 0` or `x = 1` is
    have hfin (g) (hg : g ∈ insert g₀ s) : {x : K | ¬ IsUnit ((toMatrix g).toBlocks₁₁ + (toMatrix g).toBlocks₁₂ * T₁.1 +
        x • ((toMatrix g).toBlocks₁₂ * (T₂ - T₁).1))}.Finite := by
      obtain rfl | hg := Finset.mem_insert.1 hg
      · refine finite_setOf_not_isUnit_add_smul (x₀ := 1) ?_
        rwa [one_smul, add_assoc, ← mul_add, ← AddSubgroup.coe_add, add_sub_cancel]
      · refine finite_setOf_not_isUnit_add_smul (x₀ := 0) ?_
        rw [zero_smul, add_zero]
        exact h₁ g hg
    obtain ⟨x, hx⟩ := ((insert g₀ s).finite_toSet.biUnion hfin).exists_notMem
    have hT : (x • (T₂ - T₁).1).IsHermitian := .ext fun i j ↦ by
      rw [Matrix.smul_apply, Matrix.smul_apply, IsQuadraticEtale.star_smul, IsHermitian.apply (T₂ - T₁).2]
    refine ⟨T₁ + ⟨_, hT⟩, fun g hg ↦ ?_⟩
    rw [AddSubgroup.coe_add, mul_add, mul_smul_comm, ← add_assoc]
    by_contra h
    exact hx (Set.mem_biUnion hg h)

end Functoriality.EvenUnitary
