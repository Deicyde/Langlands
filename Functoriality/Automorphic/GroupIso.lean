/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.GeometricallyInner
public import Functoriality.Statement
import Functoriality.Automorphic.RightTranslation
import Functoriality.Automorphic.Space
import Functoriality.Group.PointsMap
import Functoriality.Local.GroupIso

/-!
# Automorphic representations and isomorphisms of groups

An isomorphism `θ` of two groups `G` and `H` over a global function field, given on coordinate rings, identifies the
groups `H(𝔸)` and `G(𝔸)` by `Points.map`. So a representation `π` of `G(𝔸)` gives the representation
`π.comp (Points.map θ.toBialgHom (Adele k F))` of `H(𝔸)`.

## Main results

* `isAutomorphic_comp_map_iff`: this representation is automorphic exactly if `π` is, because the composition with `θ`
  identifies the automorphic forms on the two groups.
* `IsLocalComponent.comp_map`: its local components are those of `π`, composed with `θ`.
* `isSatakeParameterAt_comp_map_iff`: if `G = H` and `θ` is inner over the algebraic closure, then the two
  representations have the same Satake parameters.
-/

@[expose] public section

open TauCeti Representation
open scoped PlaceCompletionExtension RestrictedProduct TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Points G (Adele k F)) V} (θ : G.obj ≃ₐc[F] H.obj)

/-- The restriction of a representation along an isomorphism of groups, and then along its inverse, is the given
representation. -/
private theorem comp_map_comp_map_symm {A : Type} [CommRing A] [Algebra F A] (π : Representation ℂ (Points G A) V) :
    (π.comp (Points.map θ.toBialgHom A)).comp (Points.map θ.symm.toBialgHom A) = π := by
  rw [MonoidHom.comp_assoc, Points.map_comp_map_symm, MonoidHom.comp_id]

/-! ### Automorphic representations -/

/-- The composition of an automorphic form on `G(𝔸)` with an isomorphism of groups is an automorphic form. -/
theorem IsAutomorphicForm.comp_map {φ : Points G (Adele k F) → ℂ} (hφ : IsAutomorphicForm φ) :
    IsAutomorphicForm (φ ∘ Points.map θ.toBialgHom (Adele k F)) := by
  let e := Points.mapEquiv θ (Adele k F)
  -- the functions on `H(𝔸)` that correspond to the translates of `φ` form an admissible representation
  let T := (rightTranslationCongr e.toMulEquiv).symm
  obtain ⟨T', hT'⟩ := exists_intertwiningMap_comap T.toIntertwiningMap
    ((rightTranslation (Points G (Adele k F))).cyclicSubrepresentation φ)
  have := hφ.admissible
  have : IsAdmissible (((rightTranslation (Points G (Adele k F))).cyclicSubrepresentation φ).toRepresentation.comp
      e.toMulEquiv.toMonoidHom) := .comp e.continuous e.toHomeomorph.isOpenMap
  refine .of_mem (IsAdmissible.of_injective T' fun x y h ↦ Subtype.ext (T.injective ?_)) ?_ fun γ x ↦ ?_
  · exact (hT' x).symm.trans ((congrArg Subtype.val h).trans (hT' y))
  · exact Subrepresentation.mem_comap.mpr (Subrepresentation.mem_res.mpr
      (Set.mem_of_eq_of_mem (T.apply_symm_apply φ) (mem_cyclicSubrepresentation_self φ)))
  · rw [Function.comp_apply, map_mul, Points.mapDomain_rational, hφ.left_invariant]
    rfl

/-- Automorphic representations are transported along isomorphisms of groups. -/
theorem IsAutomorphic.comp_map (hπ : IsAutomorphic π) :
    IsAutomorphic (π.comp (Points.map θ.toBialgHom (Adele k F))) := by
  let e := Points.mapEquiv θ (Adele k F)
  let T := (rightTranslationCongr e.toMulEquiv).symm
  obtain ⟨S, hS, f, hf⟩ := hπ.exists_quotient
  exact ⟨(MonoidHom.isIrreducible_comp_surjective_iff _ e.surjective π).mpr hπ.irreducible, _,
    fun φ hφ ↦ T.symm_apply_apply φ ▸ (hS (T φ) (Subrepresentation.mem_comap.mp hφ)).comp_map θ,
    exists_surjective_intertwiningMap_comap T.toIntertwiningMap T.surjective hf⟩

/-- **Automorphic representations are transported along isomorphisms of groups.** -/
theorem isAutomorphic_comp_map_iff :
    IsAutomorphic (π.comp (Points.map θ.toBialgHom (Adele k F))) ↔ IsAutomorphic π :=
  ⟨fun h ↦ comp_map_comp_map_symm θ π ▸ h.comp_map θ.symm, fun h ↦ h.comp_map θ⟩

/-- Admissible representations are transported along isomorphisms of groups. -/
theorem isAdmissible_comp_map (hπ : IsAdmissible π) : IsAdmissible (π.comp (Points.map θ.toBialgHom (Adele k F))) :=
  .comp (Points.mapEquiv θ (Adele k F)).continuous (Points.mapEquiv θ (Adele k F)).toHomeomorph.isOpenMap

/-- **Admissible representations are transported along isomorphisms of groups.** -/
theorem isAdmissible_comp_map_iff :
    IsAdmissible (π.comp (Points.map θ.toBialgHom (Adele k F))) ↔ IsAdmissible π :=
  ⟨fun h ↦ comp_map_comp_map_symm θ π ▸ isAdmissible_comp_map θ.symm h, isAdmissible_comp_map θ⟩

/-! ### Local components -/

/-- The local components are transported along isomorphisms of groups. -/
theorem IsLocalComponent.comp_map {v : Place k F} {σ : Representation ℂ (Points G v.Completion) W}
    (hσ : IsLocalComponent π v σ) (θ : G.obj ≃ₐc[F] H.obj) :
    IsLocalComponent (π.comp (Points.map θ.toBialgHom (Adele k F))) v
      (σ.comp (Points.map θ.toBialgHom v.Completion)) := by
  let e := Points.mapEquiv θ v.Completion
  have := hσ.smooth
  obtain ⟨f, hf⟩ := hσ.exists_ne_zero
  refine ⟨(MonoidHom.isIrreducible_comp_surjective_iff _ e.surjective σ).mpr hσ.irreducible, .comp e.continuous,
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ (f.isIntertwining _ _ _ w).trans ?_ }, fun h ↦ hf ?_⟩
  · exact congrArg (fun x ↦ π x (f w)) (Points.mapDomain_ofLocal θ.toBialgHom v g).symm
  · exact DFunLike.ext _ _ fun w ↦ DFunLike.congr_fun h w

section Inner

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData H ι X Y} {Hd : DualGroup D}
  {v : Place k F} {Φ : GeometricFrobenius v} {π : Representation ℂ (Points H (Adele k F)) V} {x : Hd.LGroup k}
  {θ : H.obj ≃ₐc[F] H.obj}

/-- An automorphism of `H` that is inner over the algebraic closure does not change the Satake parameters of a
representation of `H(𝔸)`. -/
theorem IsSatakeParameterAt.comp_map (h : IsSatakeParameterAt Hd π Φ x) (hθ : IsGeometricallyInner θ) :
    IsSatakeParameterAt Hd (π.comp (Points.map θ.toBialgHom (Adele k F))) Φ x := by
  obtain ⟨W, _, _, σ, hσ, hx⟩ := h
  exact ⟨W, _, _, _, hσ.comp_map θ, hx.comp_map hθ⟩

/-- **Satake parameters do not change under automorphisms that are inner over the algebraic closure.** -/
theorem isSatakeParameterAt_comp_map_iff (hθ : IsGeometricallyInner θ) :
    IsSatakeParameterAt Hd (π.comp (Points.map θ.toBialgHom (Adele k F))) Φ x ↔ IsSatakeParameterAt Hd π Φ x :=
  ⟨fun h ↦ comp_map_comp_map_symm θ π ▸ h.comp_map hθ.symm, fun h ↦ h.comp_map hθ⟩

end Inner

end Functoriality
