/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.IsCi.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.FieldTheory.IsCi.RationalFunctions
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.Norm.Generic

/-!
# Tsen's theorem on norms

Let `K` be a function field of one variable over an algebraically closed field `κ`, and let `M` be a finite extension of
`K`. Then every element of `K` is a norm from `M`.

*Proof.* The field `K` is a `C₁` field: a homogeneous polynomial `f` of degree `d > 0` over `K` in more than `d`
variables has a nonzero zero. Indeed, let `K` have degree `e` over a rational function field `κ(t)`. In coordinates over
`κ(t)` the equation `f(x) = 0` is a system of `e` homogeneous equations of degree `d` in more than `e * d` unknowns. It
has a nonzero solution by the theorem of Tsen and Lang for systems of equations over `κ(t)`
(`TauCeti.exists_ne_zero_forall_eval_eq_zero_of_isLocalization`).

Now let `M` have degree `n` over `K`. The form `N(x) - a * y ^ n` for `x ∈ M` and `y ∈ K` has degree `n` and `n + 1`
variables, so it has a nonzero zero. Then `y ≠ 0`, because a nonzero element of `M` has a nonzero norm, and `a` is the
norm of `x / y`.

* `isCi_natCard_of_finiteDimensional`: a finite extension of the field of rational functions in `n` variables over `κ`
  is a `C_n` field.
* `isCi_one_of_isFunctionField`: a function field of one variable over `κ` is a `C₁` field.
* `exists_norm_eq_of_isCi_one`: every element of a `C₁` field is a norm from every finite extension.
* `exists_norm_eq_of_isAlgClosed`: Tsen's theorem on norms.
-/

@[expose] public section

open MvPolynomial TauCeti

namespace Functoriality

/-- As a function of points over `E`, the composite of a polynomial `P` over an `E`-algebra `K` with a linear form
`φ : K → E` is a polynomial over `E` of at most the same degree. -/
private theorem exists_eval_eq_apply_eval {E K τ : Type*} [CommRing E] [CommRing K] [Algebra E K] (φ : K →ₗ[E] E)
    (P : MvPolynomial τ K) : ∃ p : MvPolynomial τ E, p.totalDegree ≤ P.totalDegree ∧
      ∀ x : τ → E, eval x p = φ (eval (algebraMap E K ∘ x) P) := by
  refine ⟨∑ m ∈ P.support, monomial m (φ (P.coeff m)), totalDegree_finsetSum_le fun m hm ↦
    (totalDegree_monomial_le _ _).trans (le_totalDegree hm), fun x ↦ ?_⟩
  rw [eval_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have : ∏ i ∈ m.support, (algebraMap E K ∘ x) i ^ m i = algebraMap E K (∏ i ∈ m.support, x i ^ m i) := by simp
  rw [this, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, eval_monomial, Finsupp.prod]

/-- **The theorem of Tsen and Lang**: let `κ` be an algebraically closed field, `σ` a finite type with `n` elements and
`E` the field of fractions of `κ[X_σ]`. Every finite extension of `E` is a `C_n` field. -/
theorem isCi_natCard_of_finiteDimensional (κ σ E : Type*) {K : Type*} [Finite σ] [Field κ] [IsAlgClosed κ] [Field E]
    [Algebra (MvPolynomial σ κ) E] [IsFractionRing (MvPolynomial σ κ) E] [Field K] [Algebra E K]
    [FiniteDimensional E K] : IsCi (Nat.card σ) K := by
  refine isCi_iff.2 fun N d f hd hf hN ↦ ?_
  let c := Module.finBasis E K
  -- in the coordinates with respect to a basis `c` of `K` over `E`, the polynomial `f` has the values of `aeval g f`
  let g (i : Fin N) : MvPolynomial (Fin N × Fin (Module.finrank E K)) K := ∑ j, C (c j) * X (i, j)
  have hg : (aeval g f).IsHomogeneous d := by
    simpa using hf.aeval (n := 1) g fun i ↦ .sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _
  have hgf (x : Fin N × Fin (Module.finrank E K) → E) :
      eval (algebraMap E K ∘ x) (aeval g f) = eval (fun i ↦ ∑ j, x (i, j) • c j) f := by
    simp [g, ← aeval_eq_eval, comp_aeval_apply, Algebra.smul_def, mul_comm]
  -- its coordinates are polynomials over `E` of degree at most `d`, and the number of unknowns is large enough
  choose p hpd hp using fun j ↦ exists_eval_eq_apply_eval (c.coord j) (aeval g f)
  have hp0 (j) : constantCoeff (p j) = 0 := by
    rw [← eval_zero, hp]
    simp [Function.comp_def, ← Pi.zero_def, hg.constantCoeff_eq_zero hd.ne']
  have hcard : ∑ j, (p j).totalDegree ^ Nat.card σ < Nat.card (Fin N × Fin (Module.finrank E K)) := by
    refine (Finset.sum_le_card_nsmul _ _ (d ^ Nat.card σ) fun j _ ↦
      Nat.pow_le_pow_left ((hpd j).trans hg.totalDegree_le) _).trans_lt ?_
    simpa [mul_comm N] using Nat.mul_lt_mul_of_pos_left hN Module.finrank_pos
  obtain ⟨x, hx, h⟩ := exists_ne_zero_forall_eval_eq_zero_of_isLocalization κ
    (le_refl (nonZeroDivisors (MvPolynomial σ κ))) (fun j _ ↦ hp0 j) hcard
  refine ⟨fun i ↦ ∑ j, x (i, j) • c j, fun h0 ↦ hx ?_, ?_⟩
  · ext ⟨i, j⟩
    exact Fintype.linearIndependent_iff.1 c.linearIndependent _ (congrFun h0 i) j
  · rw [← hgf, ← c.repr.map_eq_zero_iff]
    ext j
    exact (hp j x).symm.trans (h j (Finset.mem_univ j))

/-- **Tsen's theorem**: a function field of one variable over an algebraically closed field is a `C₁` field. -/
theorem isCi_one_of_isFunctionField {κ K : Type*} [Field κ] [IsAlgClosed κ] [Field K] [Algebra κ K]
    (hK : IsFunctionField κ K) : IsCi 1 K := by
  obtain ⟨t, ht⟩ := hK.exists_transcendental
  -- the field `E = κ(t)` is the field of fractions of a polynomial ring in one variable
  let x : Unit → K := fun _ ↦ t
  have hx : AlgebraicIndependent κ x := algebraicIndependent_unique_type_iff.2 ht
  let E := IntermediateField.adjoin κ (Set.range x)
  have : FiniteDimensional E K := by
    unfold E x
    rw [Set.range_const]
    exact hK.finiteDimensional_adjoin ht
  let _ : Algebra (MvPolynomial Unit κ) E := (hx.aevalEquivField.toRingHom.comp (algebraMap _ _)).toAlgebra
  have : IsFractionRing (MvPolynomial Unit κ) E :=
    IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofCommutes hx.aevalEquivField.toRingEquiv fun _ ↦ rfl)
  simpa using isCi_natCard_of_finiteDimensional κ Unit E (K := K)

/-- Every element of a `C₁` field is a norm from every finite extension. -/
theorem exists_norm_eq_of_isCi_one {K M : Type*} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M]
    (hK : IsCi 1 K) (a : K) : ∃ y : M, Algebra.norm K y = a := by
  let b := Module.finBasis K M
  -- the form `N(x) - a * y ^ n` of degree `n = [M : K]` in `n + 1` variables
  let f : MvPolynomial (Option (Fin (Module.finrank K M))) K :=
    rename some b.normForm - C a * X none ^ Module.finrank K M
  have hf : f.IsHomogeneous (Module.finrank K M) := by
    have h := b.isHomogeneous_normForm
    rw [Nat.card_fin] at h
    exact h.rename_isHomogeneous.sub (isHomogeneous_C_mul_X_pow _ _ _)
  obtain ⟨x, hx, h⟩ := hK.exists_ne_zero_eval_eq_zero Module.finrank_pos hf (by simp)
  let y : M := ∑ i, x (some i) • b i
  have h : Algebra.norm K y = a * x none ^ Module.finrank K M := by
    simpa [f, eval_rename, sub_eq_zero] using h
  have h0 : x none ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow Module.finrank_pos.ne', mul_zero, Algebra.norm_eq_zero_iff] at h
    refine hx (funext fun i ↦ ?_)
    cases i with
    | none => exact h0
    | some i => exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h i
  refine ⟨algebraMap K M (x none)⁻¹ * y, ?_⟩
  rw [map_mul, h, Algebra.norm_algebraMap, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ h0), mul_one]

/-- **Tsen's theorem**: over a function field `K` of one variable over an algebraically closed field, every element is a
norm from every finite extension. -/
theorem exists_norm_eq_of_isAlgClosed {κ K M : Type*} [Field κ] [IsAlgClosed κ] [Field K] [Algebra κ K]
    (hK : IsFunctionField κ K) [Field M] [Algebra K M] [FiniteDimensional K M] (a : K) :
    ∃ y : M, Algebra.norm K y = a :=
  exists_norm_eq_of_isCi_one (isCi_one_of_isFunctionField hK) a

end Functoriality
