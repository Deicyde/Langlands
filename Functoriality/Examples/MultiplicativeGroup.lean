/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorusSatake
public import Functoriality.FunctionField.Idele
public import Functoriality.Statement
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Character
import Functoriality.Automorphic.LocalCharacter
import Functoriality.Examples.SplitTorusFunctoriality
import Functoriality.Examples.SplitTorusLift
import Functoriality.Local.ParabolicInduction
import Functoriality.Local.UnramifiedCharacter

/-!
# Characters of the ideles as automorphic representations of the multiplicative group

The multiplicative group `𝔾ₘ` is the split torus of rank one. Its points in an algebra `A` are the units of `A`, by
`gmPointsEquiv`. So the one-dimensional representations of `𝔾ₘ(𝔸)` are the characters `ω` of the ideles of the global
function field `F`. This file describes the definitions in the statement of the main theorem in terms of `ω`. The
results for split tori of any rank are in `Functoriality.Examples.SplitTorusLift`.

* `gmPointsEquiv_mapValue`, `continuous_gmPointsEquiv` and `continuous_gmPointsEquiv_symm`: the identification of the
  points with the units is natural in the algebra, and it is an isomorphism of topological groups.
* `isAutomorphic_gm_iff`: the representation through `ω` is automorphic exactly if `ω` has an open kernel and is trivial
  on `Fˣ`. Every automorphic representation of `𝔾ₘ(𝔸)` is of this form (`IsAutomorphic.exists_equiv_gm`).
* `isGoodPlace_gm_iff`: a place is good for `ω` and an L-homomorphism `r` exactly if `ω`, `r` and the target group are
  unramified there.
* `isSatakeParameterAt_gm_iff`: at a place `v` where `ω` is unramified, its only Satake parameter is `ω(ϖ) ⋊ Φ`, for a
  uniformizer `ϖ` of `F_v`.

Every continuous character of the ideles has an open kernel (`ContinuousMonoidHom.isSmoothCharacter`), because `1` has
arbitrarily small open subgroups as neighbourhoods in the group of ideles, but not in `ℂˣ`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {v : Place k F}

/-! ### Points -/

section Points

variable {A A' : Type} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A']

/-- The isomorphism of the points of `𝔾ₘ` with the units is natural in the algebra. -/
theorem gmPointsEquiv_mapValue (f : A →ₐ[F] A') (g : Points (splitTorus F 1) A) :
    gmPointsEquiv F A' (AlgHom.mapValue f g) = Units.map (f : A →* A') (gmPointsEquiv F A g) :=
  SplitTorus.pointsMulEquiv_mapValue f g default

/-- The isomorphism of the points of `𝔾ₘ` in a topological algebra with the units is continuous. -/
theorem continuous_gmPointsEquiv [TopologicalSpace A] : Continuous (gmPointsEquiv F A) := by
  have h : Continuous fun g : Points (splitTorus F 1) A ↦ (gmPointsEquiv F A g : A) := by
    simp only [gmPointsEquiv_apply_coe]
    exact PointTopology.continuous_eval_ofConv _
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ congrArg Units.val (map_inv _ g)⟩

/-- The inverse of the isomorphism of the points of `𝔾ₘ` in a topological algebra with the units is continuous. -/
theorem continuous_gmPointsEquiv_symm [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (gmPointsEquiv F A).symm := by
  -- the value at the monomial `m ∈ ℤ` of the point that belongs to `u` is `u ^ m`
  have h (m : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ)) (u : Aˣ) : ((gmPointsEquiv F A).symm u).ofConv
      (MonoidAlgebra.of F _ m) = (m.toAdd.prod fun _ a ↦ u ^ a : Aˣ) := by
    refine (congrArg (fun g : Points (splitTorus F 1) A ↦ g.ofConv _)
      (SplitTorus.pointsMulEquiv_symm_apply (R := F) fun _ : ULift.{0} (Fin 1) ↦ u)).trans ?_
    rw [ofConv_toConv, MonoidAlgebra.of_apply, DiagonalizableGroup.point_single_one, ← ofAdd_toAdd m,
      freeAbelianCharEquiv_symm_apply_ofAdd, toAdd_ofAdd]
  refine PointTopology.continuous_withConv_iff.mpr fun a ↦ ?_
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    simp only [h]
    exact Units.continuous_val.comp (continuous_finsetProd _ fun _ _ ↦ continuous_zpow _)
  | add a b ha hb => exact (ha.add hb).congr fun u ↦ (map_add _ a b).symm
  | smul r a ha => exact (ha.const_smul r).congr fun u ↦ (map_smul ((gmPointsEquiv F A).symm u).ofConv r a).symm

end Points

/-- A character of `F_vˣ` is unramified exactly if the corresponding character of the points of `𝔾ₘ` is. -/
theorem isUnramifiedCharacter_comp_gmPointsEquiv_iff {χ : v.Completionˣ →* ℂˣ} :
    IsUnramifiedCharacter (χ.comp (gmPointsEquiv F v.Completion).toMonoidHom) ↔ IsUnramifiedCharacter χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_gmPointsEquiv⟩
  convert h.comp (f := (gmPointsEquiv F v.Completion).symm.toMonoidHom) continuous_gmPointsEquiv_symm using 1
  exact MonoidHom.ext fun u ↦ congrArg χ ((gmPointsEquiv F v.Completion).apply_symm_apply u).symm

variable [IsGlobalFunctionField k F]

/-- The embedding of the local points of `𝔾ₘ` in the adelic points is the embedding of `F_vˣ` in the ideles. -/
theorem gmPointsEquiv_ofLocal (g : Points (splitTorus F 1) v.Completion) :
    gmPointsEquiv F (Adele k F) (Points.ofLocal _ v g) = Idele.ofLocal v (gmPointsEquiv F v.Completion g) :=
  pointsMulEquiv_ofLocal v g default

/-! ### Characters of the ideles -/

section Characters

variable {ω : Idele k F →* ℂˣ}

/-- The local component of an idele character as a character of the points of `𝔾ₘ`. -/
private theorem comp_gmPointsEquiv_comp_ofLocal (ω : Idele k F →* ℂˣ) (v : Place k F) :
    (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom).comp (Points.ofLocal _ v) =
      (ω.comp (Idele.ofLocal v).toMonoidHom).comp (gmPointsEquiv F v.Completion).toMonoidHom :=
  MonoidHom.ext fun g ↦ congrArg ω (gmPointsEquiv_ofLocal g)

/-- The one-dimensional representation of `𝔾ₘ(𝔸)` through a character `ω` of the ideles is **automorphic** exactly if
`ω` has an open kernel and is trivial on `Fˣ`. -/
theorem isAutomorphic_gm_iff :
    IsAutomorphic (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom)) ↔
      IsSmoothCharacter ω ∧ ∀ a : Fˣ, ω (Idele.rational k a) = 1 := by
  rw [isAutomorphic_splitTorus_iff]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_gmPointsEquiv⟩ ⟨fun h a ↦ ?_, fun h γ ↦ ?_⟩
  · have h' := h.comp (f := (gmPointsEquiv F (Adele k F)).symm.toMonoidHom) continuous_gmPointsEquiv_symm
    have h'' : (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom).comp
        (gmPointsEquiv F (Adele k F)).symm.toMonoidHom = ω :=
      MonoidHom.ext fun a ↦ congrArg ω ((gmPointsEquiv F (Adele k F)).apply_symm_apply a)
    rwa [h''] at h'
  · obtain ⟨γ, rfl⟩ := (gmPointsEquiv F F).surjective a
    exact (congrArg ω (gmPointsEquiv_mapValue (Algebra.ofId F (Adele k F)) γ)).symm.trans (h γ)
  · exact (congrArg ω (gmPointsEquiv_mapValue (Algebra.ofId F (Adele k F)) γ)).trans (h _)

/-- Every **automorphic representation of** `𝔾ₘ(𝔸)` is isomorphic to the one-dimensional representation through a
character `ω` of the ideles with open kernel that is trivial on `Fˣ`. -/
theorem IsAutomorphic.exists_equiv_gm {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (splitTorus F 1) (Adele k F)) V} (hπ : IsAutomorphic π) :
    ∃ ω : Idele k F →* ℂˣ, IsSmoothCharacter ω ∧ (∀ a : Fˣ, ω (Idele.rational k a) = 1) ∧
      Nonempty (π.Equiv (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom))) := by
  obtain ⟨χ, hχ, he⟩ := hπ.exists_equiv_ofLinearCharacter
  obtain ⟨ω, rfl⟩ : ∃ ω : Idele k F →* ℂˣ, χ = ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom :=
    ⟨χ.comp (gmPointsEquiv F (Adele k F)).symm.toMonoidHom,
      MonoidHom.ext fun g ↦ congrArg χ ((gmPointsEquiv F (Adele k F)).symm_apply_apply g).symm⟩
  obtain ⟨hω, h⟩ := isAutomorphic_gm_iff.mp hχ
  exact ⟨ω, hω, h, he⟩

/-- A place `v` is **good** for a character `ω` of the ideles and an L-homomorphism `r` from the L-group of `𝔾ₘ` exactly
if the target group, `r` and `ω` are unramified there. -/
theorem isGoodPlace_gm_iff {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {D : AbsoluteRootData H ι X Y} {Hd : DualGroup D} {r : LHom k (splitTorusDualGroup F 1) Hd} :
    IsGoodPlace r (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom)) v ↔
      IsUnramifiedAt D v ∧ (∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w) ∧
        IsUnramifiedCharacter (ω.comp (Idele.ofLocal v).toMonoidHom) := by
  rw [isGoodPlace_splitTorus_iff, comp_gmPointsEquiv_comp_ofLocal, isUnramifiedCharacter_comp_gmPointsEquiv_iff]

/-- **The Satake parameters of an idele character**: if `ω` is unramified at the place `v`, then its only Satake
parameter at `v` is `ω(ϖ) ⋊ Φ`, for a uniformizer `ϖ` of `F_v`. Otherwise there is none. -/
theorem isSatakeParameterAt_gm_iff (hω : IsSmoothCharacter ω) {Φ : GeometricFrobenius v}
    {x : (splitTorusDualGroup F 1).LGroup k} {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameterAt (splitTorusDualGroup F 1)
        (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom)) Φ x ↔
      IsUnramifiedCharacter (ω.comp (Idele.ofLocal v).toMonoidHom) ∧
        x = inl (N := (splitTorusDualGroup F 1).Points) ((gmPointsEquiv ℂ ℂ).symm (ω (Idele.ofLocal v ϖ))) *
          inr Φ.element := by
  rw [isSatakeParameterAt_ofLinearCharacter_iff (hω.comp continuous_gmPointsEquiv), comp_gmPointsEquiv_comp_ofLocal,
    isSatakeParameter_gm_iff hϖ, isUnramifiedCharacter_units_iff]
  rfl

end Characters

end Functoriality
