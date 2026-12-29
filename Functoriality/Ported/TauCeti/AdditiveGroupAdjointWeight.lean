/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# The weight of the differential of a homomorphism from the additive group

Let `G` be an affine group scheme over a commutative ring `R` whose cotangent space at the identity is finite
projective. Let `π : D(X) → G` be a homomorphism from a diagonalizable group, let `α` be a character of `D(X)`, and let
`x : 𝔾ₐ → G` be a homomorphism with `π(t) x(a) π(t)⁻¹ = x(α(t) a)`. Then the differential of `x` maps `Lie 𝔾ₐ` into the
weight space of `α` on `Lie G`.

The proof uses dual numbers: the point `x(ε c)` represents `c` times the image of the unit tangent vector, and
`t x(ε c) t⁻¹ = x(ε α(t) c)` for the universal point `t` of `D(X)`.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`58c8fb57844d6e72b242340b412a83c4f991e3bb`, file `TauCeti/Algebra/AlgebraicGroup/AdditiveGroup/AdjointWeight.lean`. That
file is newer than the version of TauCeti that this project uses. The proof of the main result is the original one. The
lemmas before it are new in TauCeti as well (`dualNumberPoint_gaTangentLinearEquiv_symm`,
`mapValue_inlAlgHom_mul_dualNumberPoint` and `BialgHom.mem_adjointWeightSpace_iff_adDerivation`), and are proved here
for `R`, `H` and `X` in one universe. This file can be deleted when the project moves to a version of TauCeti with
`BialgHom.HasConjugationWeight.range_dualCotangentMap_le`.

## Main results

* `BialgHom.mem_adjointWeightSpace_iff_adDerivation`: a tangent vector has weight `α` if and only if the adjoint action
  of the universal point of `D(X)` multiplies it by `α`.
* `BialgHom.HasConjugationWeight.range_dualCotangentMap_le`: the differential of a homomorphism `𝔾ₐ → G` of weight `α`
  has its image in the weight space of `α`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 4.1.1 and Theorem 4.1.4 (root spaces and root groups).
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv

universe u

namespace Functoriality

variable {R H X : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The dual-number point of the tangent vector of `𝔾ₐ` with parameter `b` is `ε b`. -/
private theorem dualNumberPoint_gaTangentLinearEquiv_symm {B : Type*} [CommRing B] [Algebra R B] (b : B) :
    ((gaTangentLinearEquiv (R := R) (B := B)).symm b).dualNumberPoint =
      gaPointsMulEquiv.symm (.ofAdd (TrivSqZeroExt.inr b)) := by
  -- Both points are determined by their value at the coordinate `ι(1)`, whose counit is zero.
  rw [MulEquiv.eq_symm_apply, ← ofAdd_ofConv_ι_one, Derivation.dualNumberPoint_apply]
  rw [SymmetricAlgebra.counit_ι, map_zero, TrivSqZeroExt.inl_zero, zero_add,
    ← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

open TrivSqZeroExt in
/-- The dual-number point of a tangent vector, in terms of the tangent points with values in the counit algebra. -/
private theorem dualNumberPoint_eq {B : Type*} [CommRing B] [Algebra R B]
    (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    x.dualNumberPoint = AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom.dualNumberMap
      (derivationMulEquivTangentKer R H B (Multiplicative.ofAdd x)).val := by
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [Derivation.dualNumberPoint_apply]
  ext
  · simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.dualNumberMap_fst, fst_add, fst_inl,
      fst_inr, add_zero, AlgEquiv.coe_toAlgHom, derivationMulEquivTangentKer_apply_fst,
      Bialgebra.CounitAlgebra.algebraMap_apply]
    exact (Bialgebra.CounitAlgebra.algEquivSelf_apply R H B _).symm
  · simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.dualNumberMap_snd, snd_add, snd_inl,
      snd_inr, zero_add, AlgEquiv.coe_toAlgHom, derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd]

/-- **The adjoint action by dual-number points**: `g (1 + ε x) = (1 + ε Ad(g) x) g` for a point `g` of `G(B)`, regarded
as a point of `G(B[ε])`. -/
private theorem mapValue_inlAlgHom_mul_dualNumberPoint {B : Type*} [CommRing B] [Algebra R B]
    (g : WithConv (H →ₐ[R] B)) (x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R B B) g * x.dualNumberPoint =
      (Derivation.adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x).dualNumberPoint *
        AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R B B) g := by
  have hg : AlgHom.mapValue (TrivSqZeroExt.inlAlgHom R B B) g =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H B).toAlgHom.dualNumberMap
        (dualNumberConstantPoint R H B
          ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)) := by
    rw [dualNumberConstantPoint_def, AlgHom.mapValue_mapValue, AlgHom.dualNumberMap_comp_inlAlgHom,
      ← AlgHom.mapValue_mapValue, ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
      MulEquiv.apply_symm_apply]
  rw [dualNumberPoint_eq, dualNumberPoint_eq, hg, ← map_mul, ← map_mul,
    Derivation.dualNumberConstantPoint_mul_tangentPoint]

variable [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R X} {x : H →ₐc[R] SymmetricAlgebra R R} {α : X}

variable (π α) in
/-- A tangent vector has weight `α` exactly when the adjoint action of the universal point of `D(X)` multiplies its
derivation by the basis element `[α]` of the group algebra. -/
theorem BialgHom.mem_adjointWeightSpace_iff_adDerivation (y : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    y ∈ Derivation.adjointWeightSpace π α ↔
      Derivation.adDerivation (MonoidAlgebra R X)
          (Derivation.pointInCounitAlgebra (MonoidAlgebra R X) (toConv π.toAlgHom))
          (Derivation.mapValue (Algebra.ofId R (MonoidAlgebra R X)) (Derivation.cotangentLinearEquiv (B := R) y)) =
        MonoidAlgebra.single α (1 : R) •
          Derivation.mapValue (Algebra.ofId R (MonoidAlgebra R X)) (Derivation.cotangentLinearEquiv (B := R) y) := by
  rw [Derivation.mem_adjointWeightSpace_iff_universalPointAction,
    ← (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := MonoidAlgebra R X)).injective.eq_iff,
    Derivation.hom_adjointAction,
    Derivation.tangentScalarExtensionEquiv_adjointActionHom (.of R (MonoidAlgebra R X)) (toConv π.toAlgHom)]
  rw [Derivation.tangentScalarExtensionEquiv_tmul, Derivation.tangentScalarExtensionEquiv_tmul, one_smul]

/-- If a diagonalizable group acts on a homomorphism `x : 𝔾ₐ → G` through the character `α`, then the image of the
differential of `x` lies in the weight space of `α` on `Lie G`. -/
theorem BialgHom.HasConjugationWeight.range_dualCotangentMap_le (hx : x.HasConjugationWeight π α) :
    LinearMap.range (Derivation.dualCotangentMap x) ≤ Derivation.adjointWeightSpace π α := by
  rintro _ ⟨y, rfl⟩
  let K := MonoidAlgebra R X
  let s : K := MonoidAlgebra.single α 1
  let e := gaTangentLinearEquiv (R := R) (B := K)
  obtain ⟨c, hc⟩ := e.symm.surjective
    (Derivation.mapValue (Algebra.ofId R K) (Derivation.cotangentLinearEquiv (B := R) y))
  have hs : s • derivationComp (B := K) x (e.symm c) =
      derivationComp (B := K) x (e.symm (s * c)) := by
    rw [derivationComp_eq_smul, derivationComp_eq_smul x (e.symm (s * c)),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smul_smul]
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation,
    Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.mapValue_derivationComp, ← hc, hs]
  -- Compare the dual-number points of the two tangent vectors. For the universal point `t` of
  -- `D(X)` these are `t x(ε c) t⁻¹` and `x(ε α(t) c)`.
  apply Derivation.dualNumberPoint_injective
  have hx' := hx.mapDomain_mul_mapDomain (toConv (TrivSqZeroExt.inlAlgHom R K K))
    (TrivSqZeroExt.inr c)
  rw [ofConv_toConv, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.inl_mul_inr, smul_eq_mul] at hx'
  simp only [← dualNumberPoint_gaTangentLinearEquiv_symm, Derivation.mapDomain_dualNumberPoint,
    BialgHom.mapDomain_toConv π] at hx'
  rw [mapValue_inlAlgHom_mul_dualNumberPoint,
    ← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm] at hx'
  exact (Group.isUnit _).mul_right_cancel hx'

end Functoriality
