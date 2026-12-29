/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation

/-!
# Conjugates of hyperspecial subgroups

A hyperspecial subgroup of `G(F_v)` is the group of integral points of a reductive model of `G` over the ring of
integers. This file shows that its conjugates `g K g⁻¹`, for `g` in `G(F_v)`, are hyperspecial too
(`IsHyperspecial.map_conj`): they are the integral points of the same group over the ring of integers, but with a
different identification of its generic fibre with `G`.

* `conjugateModel 𝒢 g` is the conjugate of a smooth model `𝒢` by a point `g` of the generic fibre. The integral points
  of `conjugateModel 𝒢 g` are the points `g x g⁻¹`, for the integral points `x` of `𝒢`
  (`integralPoints_conjugateModel`). This is the same convention as for `HopfIdeal.conjugate` in TauCeti, where the
  points of the conjugate of a subgroup `B` by `g` are the points of `g B g⁻¹`.
* `isHyperspecialSubgroup_map_conj` is the statement for groups over the fraction field of a local ring.
-/

@[expose] public section

open TauCeti CategoryTheory IntegralModel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

universe u

section Model

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- The **conjugate** of a smooth model of a group `H` over `K` by a point `g` of `H(K)`. The group over `O` is the
same, but the identification of its generic fibre with `H` is composed with a conjugation, such that the integral points
of the conjugate are the points `g x g⁻¹`, for the integral points `x` of the model
(`integralPoints_conjugateModel`). -/
noncomputable def conjugateModel (𝒢 : SmoothModel O K H) (g : WithConv (H →ₐ[K] K)) : SmoothModel O K H where
  coord := 𝒢.coord
  smooth := 𝒢.smooth
  genericFiberIso := 𝒢.genericFiberIso ≪≫ HopfAlgebra.pointConjugationFiniteTypeIso g⁻¹

variable (𝒢 : SmoothModel O K H) (g : WithConv (H →ₐ[K] K))

/-- The identification of the generic fibre of the conjugate model, as a homomorphism of coordinate algebras. -/
theorem toBialgHom_genericFiberIso_conjugateModel :
    FiniteTypeCommHopfAlgCat.toBialgHom (conjugateModel 𝒢 g).genericFiberIso.hom =
      (HopfAlgebra.pointConjugationBialgEquiv g⁻¹).toBialgHom.comp
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) := by
  rw [← HopfAlgebra.pointConjugationFiniteTypeIso_hom]
  exact FiniteTypeCommHopfAlgCat.toBialgHom_comp _ _

/-- A point `x` is integral for the conjugate model exactly if `g⁻¹ * x * g` is integral for the model itself. -/
theorem mem_integralPoints_conjugateModel_iff {x : WithConv (H →ₐ[K] K)} :
    x ∈ (conjugateModel 𝒢 g).integralPoints ↔ g⁻¹ * x * g ∈ 𝒢.integralPoints := by
  have h := HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self g⁻¹ x
  rw [inv_inv] at h
  rw [SmoothModel.mem_integralPoints_iff_mapDomain, SmoothModel.mem_integralPoints_iff_mapDomain, ← h]
  refine iff_of_eq (congrArg (· ∈ IntegralModel.integralPoints O K 𝒢.coord)
    ((congrArg (BialgHom.mapDomain · x) (toBialgHom_genericFiberIso_conjugateModel 𝒢 g)).trans ?_))
  exact DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) x

/-- The integral points of the conjugate model are the conjugates of the integral points of the model. -/
theorem integralPoints_conjugateModel :
    (conjugateModel 𝒢 g).integralPoints = 𝒢.integralPoints.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_integralPoints_conjugateModel_iff, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

end Model

section Hyperspecial

variable {O K : Type u} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- The conjugate of a reductive model is reductive. -/
theorem isReductive_conjugateModel {𝒢 : SmoothModel O K H} (h : 𝒢.IsReductive) (g : WithConv (H →ₐ[K] K)) :
    (conjugateModel 𝒢 g).IsReductive :=
  (SmoothModel.isReductive_iff _).mpr ⟨h.genericFiber, h.specialFiber⟩

/-- A conjugate of a hyperspecial subgroup is hyperspecial. -/
theorem isHyperspecialSubgroup_map_conj {U : Subgroup (WithConv (H →ₐ[K] K))} (hU : IsHyperspecialSubgroup O U)
    (g : WithConv (H →ₐ[K] K)) : IsHyperspecialSubgroup O (U.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨𝒢, h, rfl⟩ := (isHyperspecialSubgroup_iff O U).mp hU
  exact (isHyperspecialSubgroup_iff O _).mpr
    ⟨conjugateModel 𝒢 g, isReductive_conjugateModel h g, integralPoints_conjugateModel 𝒢 g⟩

variable {k F : Type} [Field k] [Field F] [Algebra k F] {v : Place k F} {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **A conjugate of a hyperspecial subgroup** of `G(F_v)` is hyperspecial. -/
theorem IsHyperspecial.map_conj {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K)
    (g : Points G v.Completion) : IsHyperspecial G v (K.map (MulAut.conj g).toMonoidHom) := by
  have h : (K.map (MulAut.conj g).toMonoidHom).map (localPointsEquiv G v).toMulEquiv.toMonoidHom =
      (K.map (localPointsEquiv G v).toMulEquiv.toMonoidHom).map (MulAut.conj (localPointsEquiv G v g)).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    refine congrArg (K.map ·) (MonoidHom.ext fun x ↦ ?_)
    simp
  rw [IsHyperspecial, h]
  exact isHyperspecialSubgroup_map_conj hK _

end Hyperspecial

end Functoriality
