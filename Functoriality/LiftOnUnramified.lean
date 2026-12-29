/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.LiftTwist
import Functoriality.Group.QuasiSplit

/-!
# Composites and twists of lifts at unramified places

Some results about functorial lifts in `Functoriality.LiftOn` and `Functoriality.Automorphic.LiftTwist` have the
hypothesis that the standard subgroups of the pinned form are hyperspecial at the places in question, or that a
character is trivial on them. At the places at which the group is unramified this is always true, by
`PinnedForm.isHyperspecial_standardSubgroup`. This file states the results without the hypothesis.

* `IsLiftOn.subset_goodPlaces_of_isUnramifiedAt`: let `π'` be a lift on `S` along `r`, and let `s` be a second
  L-homomorphism. The places in `S` are good for `s` and `π'`, if the groups and `s` are unramified there.
* `HasLiftOn.comp_of_isUnramifiedAt` and `HasFunctorialLift.hasLiftOn_comp`: the main theorem for `r` and the main
  theorem for `s` give lifts along `s.comp r`, on the set of the places that are good for `r` and `π` and at which `K`
  and `s` are unramified.
* `isLiftOn_twist_iff_of_isUnramifiedAt`, `hasLiftOn_twist_iff_of_isUnramifiedAt`,
  `isFunctorialLift_twist_iff_of_isUnramifiedWithParameterOn` and
  `hasFunctorialLift_twist_iff_of_isUnramifiedWithParameterOn`: a character `η` of `H(𝔸)` that is unramified at a place
  is trivial on the standard subgroup there, so twists of lifts by `η` need no condition on the pinned form.
-/

public section

open Representation TauCeti SemidirectProduct
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H K : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' ι'' X'' Y'' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {D'' : AbsoluteRootData K ι'' X'' Y''}
  {Gd : DualGroup D} {Hd : DualGroup D'} {Kd : DualGroup D''}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {P : PinnedForm k H} {P' : PinnedForm k K} {r : LHom k Gd Hd} {s : LHom k Hd Kd} {S : Set (Place k F)}

/-! ### Composites -/

/-- **The good places of the second step.** Let `π'` be a lift on `S`, and let `s` be an L-homomorphism to the L-group
of `K`. The places in `S` are good for `s` and `π'` if `H`, `K` and `s` are unramified there. -/
theorem IsLiftOn.subset_goodPlaces_of_isUnramifiedAt (h : IsLiftOn P r π π' S) (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hK : ∀ v ∈ S, IsUnramifiedAt D'' v)
    (hs : ∀ v ∈ S, ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w) : S ⊆ goodPlaces s π' :=
  h.subset_goodPlaces hH hK hs fun v hv ↦ P.isHyperspecial_standardSubgroup D' (hH v hv)

/-- **Two steps on a set of places.** Let `π` have a lift along `r` on `S`, and suppose that the main theorem holds for
`s`. If `H`, `K` and `s` are unramified at the places in `S`, then `π` has a lift along `s.comp r` on `S`. -/
theorem HasLiftOn.comp_of_isUnramifiedAt (h : HasLiftOn P r π S)
    (h' : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsAutomorphic π' → HasFunctorialLift P' s π')
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v) (hK : ∀ v ∈ S, IsUnramifiedAt D'' v)
    (hs : ∀ v ∈ S, ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w) : HasLiftOn P' (s.comp r) π S :=
  h.comp h' hH hK hs fun v hv ↦ P.isHyperspecial_standardSubgroup D' (hH v hv)

/-- **The main theorem for `r` and for `s` gives lifts along `s.comp r`**, on the set of the places that are good for
`r` and `π` and at which `K` and `s` are unramified. -/
theorem HasFunctorialLift.hasLiftOn_comp (h : HasFunctorialLift P r π)
    (h' : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsAutomorphic π' → HasFunctorialLift P' s π') :
    HasLiftOn P' (s.comp r) π {v ∈ goodPlaces r π |
      IsUnramifiedAt D'' v ∧ ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w} :=
  h.comp h' fun _ hv ↦ P.isHyperspecial_standardSubgroup D' hv.target

/-! ### Twists on the side of the target -/

variable {η : Points H (Adele k F) →* ℂˣ} {t : centralParameters k D'}

/-- An unramified character of `H(𝔸)` is trivial on the standard subgroups at the places at which `H` is unramified. -/
private theorem IsUnramifiedWithParameterOn.apply_ofLocal_eq_one (hS : IsUnramifiedWithParameterOn η t S)
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v) :
    ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1 :=
  fun v hv _ hg ↦ hS.apply_eq_one hv (P.isHyperspecial_standardSubgroup D' (hH v hv)) hg

/-- **Twists on the side of the target.** Let `η` be a smooth character of `H(𝔸)` that is trivial on `H(F)`. Let `H` be
unramified at the places in `S`, and let `η` be unramified there with the central parameter `t`. Then the twist of `π'`
by `η` is a lift of `π` on `S` along the twist of `r` by `t` exactly when `π'` is a lift of `π` on `S` along `r`. -/
theorem isLiftOn_twist_iff_of_isUnramifiedAt (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t S)
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v) :
    IsLiftOn P (r.twist t) π (charTwist η π') S ↔ IsLiftOn P r π π' S :=
  isLiftOn_twist_iff hη hηF hS (hS.apply_ofLocal_eq_one hH)

/-- Under the conditions of `isLiftOn_twist_iff_of_isUnramifiedAt`, the representation `π` has a lift on `S` along the
twist of `r` by `t` exactly when it has one along `r`. -/
theorem hasLiftOn_twist_iff_of_isUnramifiedAt (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t S)
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v) : HasLiftOn P (r.twist t) π S ↔ HasLiftOn P r π S :=
  hasLiftOn_twist_iff hη hηF hS (hS.apply_ofLocal_eq_one hH)

/-- **Functorial lifts and twists on the side of the target.** Let `η` be a smooth character of `H(𝔸)` that is trivial
on `H(F)` and unramified at the good places of `r` and `π` with the central parameter `t`, and let `t` be trivial on
inertia at all places at which `H` is unramified. Then the twist of `π'` by `η` is a functorial lift of `π` along the
twist of `r` by `t` exactly when `π'` is a functorial lift of `π` along `r`. -/
theorem isFunctorialLift_twist_iff_of_isUnramifiedWithParameterOn (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t (goodPlaces r π))
    (ht : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    IsFunctorialLift P (r.twist t) π (charTwist η π') ↔ IsFunctorialLift P r π π' :=
  isFunctorialLift_twist_iff hη hηF hS (hS.apply_ofLocal_eq_one fun _ hv ↦ hv.target) ht

/-- Under the conditions of `isFunctorialLift_twist_iff_of_isUnramifiedWithParameterOn`, the representation `π` has a
functorial lift along the twist of `r` by `t` exactly when it has one along `r`. -/
theorem hasFunctorialLift_twist_iff_of_isUnramifiedWithParameterOn (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t (goodPlaces r π))
    (ht : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    HasFunctorialLift P (r.twist t) π ↔ HasFunctorialLift P r π :=
  hasFunctorialLift_twist_iff hη hηF hS (hS.apply_ofLocal_eq_one fun _ hv ↦ hv.target) ht

end Functoriality
