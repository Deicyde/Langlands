/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.GeometricallyInner
public import Functoriality.LiftOn
import Functoriality.Automorphic.GroupIso
import Functoriality.ChoiceOfRootData
import Functoriality.Group.PinnedFormConjugacy

/-!
# The main theorem does not depend on the choice of the pinned form

The main theorem takes a pinned form `P` of the target group `H` as data. It determines the standard compact open
subgroups of `H(F_v)` at all places, and a functorial lift has a nonzero vector fixed by these subgroups at the good
places together. Another pinned form can give other subgroups. Two pinned forms of `H` differ by an automorphism `θ` of
`H` over `F` that is the conjugation by a point over the algebraic closure (`PinnedForm.exists_isGeometricallyInner`).
In general this point is not defined over `F`. If `π'` is a lift for the one pinned form, then `π' ∘ θ` is a lift for
the other: it is automorphic, too, and it has the same Satake parameters, although it need not be isomorphic to `π'`.

## Main results

* `isLiftOn_comp_map_iff` and `isFunctorialLift_comp_map_iff`: if `θ` is inner over the algebraic closure and carries
  the standard subgroups for `P₁` to those for `P₂`, then `π' ∘ θ` is a lift for `P₁` exactly if `π'` is a lift for
  `P₂`.
* `exists_isGeometricallyInner_isLiftOn_iff`: there is such an automorphism for any two pinned forms of `H`.
* `hasFunctorialLift_iff_of_pinnedForm`: a representation has a functorial lift for one pinned form exactly if it has
  one for the other. So the main theorem for one pinned form implies it for all.
* `exists_lHom_equiv_hasFunctorialLift_iff`: the same for all auxiliary choices together, that is, the absolute root
  data, the dual groups and the pinned form.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {P₁ P₂ : PinnedForm k H} {θ : H.obj ≃ₐc[F] H.obj} {S : Set (Place k F)} {r : LHom k Gd Hd}

/-! ### Lifts under an automorphism -/

/-- Let `θ` be inner over the algebraic closure, and suppose that it maps the level subgroup for `P₁` to the one for
`P₂`. If `π'` is a lift for `P₂`, then `π' ∘ θ` is a lift for `P₁`. -/
private theorem IsLiftOn.comp_map (h : IsLiftOn P₂ r π π' S) (hθ : IsGeometricallyInner θ)
    (hP : ∀ x ∈ P₁.level S, Points.map θ.toBialgHom (Adele k F) x ∈ P₂.level S) :
    IsLiftOn P₁ r π (π'.comp (Points.map θ.toBialgHom (Adele k F))) S where
  exists_parameter := h.exists_parameter
  map_parameter v hv Φ x hx := (h.map_parameter v hv Φ x hx).comp_map hθ
  isAutomorphic := h.isAutomorphic.comp_map θ
  isAdmissible := isAdmissible_comp_map θ h.isAdmissible
  exists_fixed := by
    obtain ⟨x, hx, hfix⟩ := h.exists_fixed
    exact ⟨x, hx, fun g hg ↦ hfix _ (hP g hg)⟩

/-- **Lifts for two pinned forms**: let `θ` be an automorphism of `H` that is inner over the algebraic closure and
carries the standard compact open subgroups for `P₁` to those for `P₂`. Then `π' ∘ θ` is a lift on `S` for `P₁` exactly
if `π'` is a lift on `S` for `P₂`. -/
theorem isLiftOn_comp_map_iff (hθ : IsGeometricallyInner θ)
    (hP : ∀ v (x : Points H v.Completion),
      Points.map θ.toBialgHom v.Completion x ∈ P₂.standardSubgroup v ↔ x ∈ P₁.standardSubgroup v) :
    IsLiftOn P₁ r π (π'.comp (Points.map θ.toBialgHom (Adele k F))) S ↔ IsLiftOn P₂ r π π' S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_map hθ fun x hx ↦ (PinnedForm.map_mem_level_iff hP).mpr hx⟩
  -- apply the first part to the inverse of `θ`
  have h' := h.comp_map hθ.symm (P₁ := P₂) fun x hx ↦ (PinnedForm.map_mem_level_iff hP).mp <| by
    rwa [Points.map_map_symm]
  rwa [MonoidHom.comp_assoc, Points.map_comp_map_symm, MonoidHom.comp_id] at h'

/-- The same for functorial lifts, that is, for lifts on the set of good places: this set does not depend on the pinned
form and on `π'`. -/
theorem isFunctorialLift_comp_map_iff (hθ : IsGeometricallyInner θ)
    (hP : ∀ v (x : Points H v.Completion),
      Points.map θ.toBialgHom v.Completion x ∈ P₂.standardSubgroup v ↔ x ∈ P₁.standardSubgroup v) :
    IsFunctorialLift P₁ r π (π'.comp (Points.map θ.toBialgHom (Adele k F))) ↔ IsFunctorialLift P₂ r π π' :=
  isFunctorialLift_iff_isLiftOn.trans ((isLiftOn_comp_map_iff hθ hP).trans isFunctorialLift_iff_isLiftOn.symm)

/-! ### Independence of the pinned form -/

/-- **Functorial lifts for two pinned forms of `H` correspond to each other.** There is an automorphism `θ` of `H` over
`F`, inner over the algebraic closure, such that for every L-homomorphism to the L-group of `H` a representation `π'` of
`H(𝔸)` is a lift for `P₂` exactly if `π' ∘ θ` is a lift for `P₁`, on every set of places. -/
theorem exists_isGeometricallyInner_isLiftOn_iff (D' : AbsoluteRootData H ι' X' Y') (P₁ P₂ : PinnedForm k H) :
    ∃ θ : H.obj ≃ₐc[F] H.obj, IsGeometricallyInner θ ∧
      ∀ {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
        {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D} {Hd : DualGroup D'} (r : LHom k Gd Hd) {V V' : Type}
        [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (Points G (Adele k F)) V)
        (π' : Representation ℂ (Points H (Adele k F)) V') (S : Set (Place k F)),
        IsLiftOn P₁ r π (π'.comp (Points.map θ.toBialgHom (Adele k F))) S ↔ IsLiftOn P₂ r π π' S := by
  have := IsGlobalFunctionField.finite (k := k) F
  obtain ⟨θ, hθ, ψ, hψ⟩ := PinnedForm.exists_isGeometricallyInner D' P₁ P₂
  exact ⟨θ, hθ, fun r _ _ _ _ _ _ π π' S ↦
    isLiftOn_comp_map_iff hθ fun v x ↦ PinnedForm.map_mem_standardSubgroup_iff hψ⟩

/-- **The main theorem does not depend on the choice of the pinned form**: a representation `π` of `G(𝔸)` has a
functorial lift along `r` for the pinned form `P₁` exactly if it has one for `P₂`. -/
theorem hasFunctorialLift_iff_of_pinnedForm (P₁ P₂ : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) : HasFunctorialLift P₁ r π ↔ HasFunctorialLift P₂ r π := by
  have h (P₁ P₂ : PinnedForm k H) : HasFunctorialLift P₂ r π → HasFunctorialLift P₁ r π := by
    rintro ⟨V', _, _, π', h⟩
    obtain ⟨θ, -, hθ⟩ := exists_isGeometricallyInner_isLiftOn_iff D' P₁ P₂
    exact ⟨V', _, _, _, isFunctorialLift_iff_isLiftOn.mpr ((hθ r π π' _).mpr (isFunctorialLift_iff_isLiftOn.mp h))⟩
  exact ⟨h P₂ P₁, h P₁ P₂⟩

/-- **The main theorem does not depend on the auxiliary choices.** Take two choices of absolute root data and dual
groups of `G` and `H` and of a pinned form of `H`. The L-homomorphisms for the two choices correspond to each other, and
a representation has a functorial lift along an L-homomorphism for the first choice exactly if it has one along the
corresponding L-homomorphism for the second choice. -/
theorem exists_lHom_equiv_hasFunctorialLift_iff {ι₁ X₁ Y₁ ι₂ X₂ Y₂ ι₁' X₁' Y₁' ι₂' X₂' Y₂' : Type}
    [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₁'] [AddCommGroup Y₁']
    [AddCommGroup X₂'] [AddCommGroup Y₂'] {D₁ : AbsoluteRootData G ι₁ X₁ Y₁} {D₂ : AbsoluteRootData G ι₂ X₂ Y₂}
    {D₁' : AbsoluteRootData H ι₁' X₁' Y₁'} {D₂' : AbsoluteRootData H ι₂' X₂' Y₂'} (Gd₁ : DualGroup D₁)
    (Gd₂ : DualGroup D₂) (Hd₁ : DualGroup D₁') (Hd₂ : DualGroup D₂') (P₁ P₂ : PinnedForm k H) :
    ∃ Θ : LHom k Gd₁ Hd₁ ≃ LHom k Gd₂ Hd₂, ∀ (r : LHom k Gd₁ Hd₁) {V : Type} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Points G (Adele k F)) V), HasFunctorialLift P₂ (Θ r) π ↔ HasFunctorialLift P₁ r π := by
  obtain ⟨Θ, hΘ⟩ := exists_lHom_equiv_isFunctorialLift_iff_of_absoluteRootData (k := k) Gd₁ Gd₂ Hd₁ Hd₂
  refine ⟨Θ, fun r V _ _ π ↦ (hasFunctorialLift_iff_of_pinnedForm P₂ P₁ (Θ r) π).trans ?_⟩
  exact exists_congr fun V' ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun π' ↦ hΘ r π π' P₁

end Functoriality
