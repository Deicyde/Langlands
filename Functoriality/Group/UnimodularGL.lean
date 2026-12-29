/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicGL
public import Functoriality.Group.Points
public import Mathlib.MeasureTheory.Group.ModularCharacter
import Functoriality.Group.Density
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The adelic group `GL_n(𝔸)` is unimodular

Let `F` be a global function field with the ring of adeles `𝔸`. This file shows that the modular character of the
locally compact group `GL_n(𝔸)` is trivial (`modularCharacter_generalLinear`), so that a left Haar measure is also
invariant under right translation. This is what makes the inner product of cusp forms invariant.

## The proof

The modular character `Δ` is a continuous homomorphism to the positive real numbers.

* It is trivial on the centre and on commutators. The transvections in the local group `GL_n(F_v)` are commutators,
  because `F_v` has an element that is neither `0` nor `1`. So `Δ` is trivial on the image of `SL_n(F_v)`.
* If `x` is an element of `GL_n(F_v)` with determinant `d`, then `xⁿ` is the product of the scalar matrix of `d` and an
  element of `SL_n(F_v)`. So `Δ(x)ⁿ = 1`, and `Δ(x) = 1`, because `Δ(x)` is a positive real number.
* The kernel of `Δ` is a closed subgroup of `GL_n(𝔸)` that contains the images of all the groups `GL_n(F_v)`. So it is
  the whole group (`Points.mem_of_forall_ofLocal_toLocal_mem`).
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped NNReal RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {n : ℕ}

/-- Let `K` be a field with an element that is neither `0` nor `1`. A homomorphism from `GL_n(K)` to the nonnegative
real numbers is trivial if it is trivial on the scalar matrices. -/
private theorem eq_one_of_forall_scalar {K : Type} [Field K] {a : K} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    (χ : GL (Fin n) K →* ℝ≥0) (hχ : ∀ d, χ (Matrix.GeneralLinearGroup.scalar (Fin n) d) = 1) (x : GL (Fin n) K) :
    χ x = 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [Subsingleton.elim x 1, map_one]
  -- `χ` is trivial on the commutators, and so on the matrices of determinant `1`
  have hc : commutator (GL (Fin n) K) ≤ χ.toHomUnits.ker := Group.Abelianization.commutator_le_ker _
  rw [Matrix.GeneralLinearGroup.commutator_eq_ker_det ha₀ ha₁] at hc
  -- for `d = det x` the product of `xⁿ` and the scalar matrix of `d⁻¹` has determinant `1`
  have h : χ (x ^ n * Matrix.GeneralLinearGroup.scalar (Fin n) (Matrix.GeneralLinearGroup.det x)⁻¹) = 1 :=
    congrArg Units.val (hc (by simp [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.det_scalar]))
  rw [map_mul, hχ, mul_one, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

/-- The points of `GL_n(𝔸)` that are supported at the place `v` and given by a scalar matrix there are central. -/
private theorem ofLocal_scalar_mem_center (v : Place k F) (d : v.Completionˣ) :
    Points.ofLocal (generalLinear F n) v ((GeneralLinear.pointsMulEquiv n).symm
      (Matrix.GeneralLinearGroup.scalar (Fin n) d)) ∈ Subgroup.center (Points (generalLinear F n) (Adele k F)) := by
  refine Subgroup.mem_center_iff.2 fun y ↦ Points.ext_toLocal fun w ↦ ?_
  rw [map_mul, map_mul]
  obtain rfl | hw := eq_or_ne w v
  · rw [Points.toLocal_ofLocal_same]
    refine (GeneralLinear.pointsMulEquiv n).injective ?_
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, Matrix.GeneralLinearGroup.scalar_commute]
  · rw [Points.toLocal_ofLocal_of_ne _ hw, one_mul, mul_one]

/-- **The group `GL_n(𝔸)` is unimodular**: its modular character is trivial. -/
theorem modularCharacter_generalLinear (g : Points (generalLinear F n) (Adele k F)) :
    Measure.modularCharacter g = 1 := by
  let Δ : Points (generalLinear F n) (Adele k F) →* ℝ≥0 := Measure.modularCharacter
  -- the kernel is closed, so it is enough to consider the local components of `g`
  have hΔ : IsClosed (Δ.ker : Set (Points (generalLinear F n) (Adele k F))) :=
    isClosed_singleton.preimage continuous_modularCharacter
  refine MonoidHom.mem_ker.1 (Points.mem_of_forall_ofLocal_toLocal_mem hΔ fun v ↦ ?_)
  -- the completion `F_v` has an element that is neither `0` nor `1`
  obtain ⟨a, ha⟩ := v.completionPlace.valuation_surjective (WithZero.exp 1)
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (ha.symm.trans (map_zero _))
  have ha₁ : a ≠ 1 := by
    rintro rfl
    exact one_ne_zero (WithZero.exp_injective ((ha.symm.trans (map_one _)).trans WithZero.exp_zero.symm))
  let e := GeneralLinear.pointsMulEquiv (R := F) (A := v.Completion) n
  have h := eq_one_of_forall_scalar ha₀ ha₁ ((Δ.comp (Points.ofLocal _ v)).comp e.symm.toMonoidHom)
    (fun d ↦ modularCharacter_eq_one_of_mem_center (ofLocal_scalar_mem_center v d)) (e (Points.toLocal _ v g))
  simpa [MonoidHom.mem_ker] using h

end Functoriality
