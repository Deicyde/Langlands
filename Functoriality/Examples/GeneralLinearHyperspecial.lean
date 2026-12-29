/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearPinnedForm
import Functoriality.Examples.GeneralLinearModels
import Functoriality.Local.HyperspecialConjugate

/-!
# The hyperspecial subgroups of `GL_n(F_v)`

Let `F` be a global function field and `v` a place of `F`. The group `GL_n(𝒪_v)` is a hyperspecial subgroup of
`GL_n(F_v)`. This file proves that every hyperspecial subgroup is conjugate to it.

* `isHyperspecial_generalLinear_iff`: the hyperspecial subgroups of `GL_n(F_v)` are the conjugates of `GL_n(𝒪_v)`. This
  uses the description of the reductive models of `GL_n` in `Functoriality.Examples.GeneralLinearModels`. Conversely,
  the conjugates of a hyperspecial subgroup are hyperspecial for every group (`IsHyperspecial.map_conj`). For other
  groups there can be several conjugacy classes, for example two for `SL_2`.
* `exists_forall_mem_generalLinearIntegralPoints_apply_eq`: if some hyperspecial subgroup of `GL_n(F_v)` fixes a nonzero
  vector of a representation, then so does `GL_n(𝒪_v)`. So it is enough to consider this one subgroup in the theory of
  Satake parameters of `GL_n`.
-/

@[expose] public section

open TauCeti CategoryTheory IsLocalRing WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F} {n : ℕ}

/-- **The hyperspecial subgroups of `GL_n(F_v)`** are the conjugates of `GL_n(𝒪_v)`. -/
theorem isHyperspecial_generalLinear_iff {K : Subgroup (Points (generalLinear F n) v.Completion)} :
    IsHyperspecial (generalLinear F n) v K ↔
      ∃ g, K = (generalLinearIntegralPoints n v).map (MulAut.conj g).toMonoidHom := by
  refine ⟨fun hK ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ isHyperspecial_generalLinearIntegralPoints.map_conj g⟩
  -- the residue field is finite
  have : Finite (ResidueField v.completionPlace.integers) := .of_equiv _ v.residueFieldEquivCompletion.toEquiv
  obtain ⟨p, hp⟩ := CharP.exists (ResidueField v.completionPlace.integers)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField v.completionPlace.integers) p⟩
  -- a model of the base change of `GL_n` is a model of `GL_n` over the completion
  obtain ⟨𝒢, h𝒢, h⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hK
  let e : localGroup (generalLinear F n) v ≅ generalLinear v.Completion n :=
    ObjectProperty.isoMk _ (GeneralLinear.coordinateHopfAlgebraBaseChangeIso F v.Completion n)
  let 𝒢' : IntegralModel.SmoothModel v.completionPlace.integers v.Completion (generalLinear v.Completion n) :=
    ⟨𝒢.coord, 𝒢.smooth, 𝒢.genericFiberIso ≪≫ e⟩
  have h𝒢' : 𝒢'.IsReductive := (IntegralModel.SmoothModel.isReductive_iff _).mpr
    ⟨(reductiveCommHopfAlgProperty _).prop_of_iso e h𝒢.genericFiber, h𝒢.specialFiber⟩
  obtain ⟨P, hP⟩ := exists_forall_mem_integralPoints_generalLinear_iff p h𝒢'
  refine ⟨(GeneralLinear.pointsMulEquiv n).symm P, ?_⟩
  ext x
  -- the point of `GL_n` over the completion that has the matrix of `x`
  let y : WithConv ((generalLinear v.Completion n).obj →ₐ[v.Completion] v.Completion) :=
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) (localPointsEquiv (generalLinear F n) v x)
  have hy : GeneralLinear.pointsMulEquiv n y = GeneralLinear.pointsMulEquiv n x := by
    ext i j
    simp only [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply]
    refine (BialgHom.mapDomain_apply_apply _ _ _).trans ?_
    rw [← GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X F v.Completion n i j]
    refine (congrArg _ (FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply e _)).trans ?_
    simp [localPointsEquiv]
  have hxy : x ∈ K ↔ y ∈ 𝒢'.integralPoints := by
    refine (Subgroup.mem_map_iff_mem (f := (localPointsEquiv (generalLinear F n) v).toMulEquiv.toMonoidHom)
      (localPointsEquiv (generalLinear F n) v).injective).symm.trans ((iff_of_eq (congrArg (_ ∈ ·) h.symm)).trans ?_)
    rw [IntegralModel.SmoothModel.mem_integralPoints_iff_mapDomain,
      IntegralModel.SmoothModel.mem_integralPoints_iff_mapDomain]
    refine iff_of_eq (congrArg (· ∈ IntegralModel.integralPoints _ _ 𝒢.coord)
      (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)))
    refine (BialgHom.mapDomain_apply_apply _ _ _).trans (Eq.symm ((BialgHom.mapDomain_apply_apply _ _ _).trans
      ((BialgHom.mapDomain_apply_apply _ _ _).trans (congrArg _ ?_))))
    exact FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply e _
  rw [hxy, hP, hy, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_generalLinearIntegralPoints_iff, map_mul,
    map_mul, map_inv, MulEquiv.apply_symm_apply]
  refine exists_congr fun u ↦ ?_
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, eq_inv_mul_iff_mul_eq]
  exact eq_comm

/-- If some hyperspecial subgroup of `GL_n(F_v)` fixes a nonzero vector of a representation, then so does
`GL_n(𝒪_v)`. -/
theorem exists_forall_mem_generalLinearIntegralPoints_apply_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (Points (generalLinear F n) v.Completion) V}
    (h : ∃ K, IsHyperspecial (generalLinear F n) v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ w ≠ 0, ∀ g ∈ generalLinearIntegralPoints n v, σ g w = w := by
  obtain ⟨K, hK, w, hw, h⟩ := h
  obtain ⟨g, rfl⟩ := isHyperspecial_generalLinear_iff.mp hK
  refine ⟨σ g⁻¹ w, fun h₀ ↦ hw ?_, fun u hu ↦ ?_⟩
  · rw [← σ.self_inv_apply g w, h₀, map_zero]
  · have h₁ := h _ (Subgroup.mem_map_of_mem _ hu)
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_mul] at h₁
    exact (σ.inv_apply_eq_iff.mpr h₁.symm).symm

end Functoriality
