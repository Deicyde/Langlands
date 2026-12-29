/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Transport
public import Functoriality.Statement
import Functoriality.Group.Level

/-!
# Functorial lifts on a set of places

`IsFunctorialLift P r π π'` speaks about the good places of `r` and `π`. A proof in several steps changes `r` and `π`,
so it changes this set. Here the set of places is a variable, and the steps become implications that compose.

* `MapsParameters Gd Hd f π π' S`: at each place in `S` the representation `π` has a Satake parameter, and the map `f`
  of the L-groups takes each Satake parameter of `π` to one of `π'`. This needs no pinned form of the target.
* `IsLiftOn P r π π' S`: the representation `π'` is a functorial lift of `π` along `r` on the set `S`.
* `HasFunctorialLift P r π`: there is a functorial lift of `π` along `r`. The main theorem `langlands_functoriality`
  says that this holds for all automorphic `π`, so a statement about this predicate relates instances of the main
  theorem.
* `HasLiftOn P r π S`: there is a lift of `π` along `r` on the set `S`.

## Main results

* `isFunctorialLift_iff_isLiftOn`: a functorial lift is a lift on the set of good places. So it is a lift on every set
  of good places (`IsFunctorialLift.isLiftOn`).
* `IsLiftOn.mono`: a lift on `S` is a lift on each subset of `S`.
* `IsLiftOn.trans`: lifts along `r` and along `s` on the same set compose to a lift along `s.comp r`.
* `subset_goodPlaces`: let `π` have a vector fixed by a prescribed hyperspecial subgroup at each place in `S`. Then the
  places in `S` are good, if the groups and `r` are unramified there. So a functorial lift of `π` is a lift on `S`
  (`HasFunctorialLift.hasLiftOn_of_exists_fixed`).
* `IsLiftOn.subset_goodPlaces`: if `π'` is a lift on `S`, then the places in `S` are good for `π'` and a second
  L-homomorphism `s`, under the same conditions on ramification.
* `HasFunctorialLift.comp`: the main theorem for `r` and the main theorem for `s` give lifts along `s.comp r`, on the
  set of the places that are good for `r` and `π` and at which `K` and `s` are unramified. This set can be smaller than
  the set of good places of `s.comp r` and `π`: the composite can be unramified at a place at which `r` and `s` are
  ramified, or at which `H` is ramified.

The last two results need that the standard subgroup of the intermediate group is hyperspecial at the places in
question. This holds at all places at which the group is unramified (`PinnedForm.isHyperspecial_standardSubgroup` in
`Functoriality/Group/QuasiSplit.lean`). It is a hypothesis here, so that this file does not import the structure theory
of reductive groups. The results without this hypothesis are in `Functoriality/LiftOnUnramified.lean`.

A representation `π` need not be a lift of itself along `LHom.id`: at a good place `π` has a vector fixed by some
hyperspecial subgroup, but a lift needs a vector fixed by the standard ones. The group `SL₂` has two classes of
hyperspecial subgroups at each place.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H K : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' ι'' X'' Y'' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {D'' : AbsoluteRootData K ι'' X'' Y''}
  {Gd : DualGroup D} {Hd : DualGroup D'} {Kd : DualGroup D''}
  {V V' V'' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {π'' : Representation ℂ (Points K (Adele k F)) V''} {S T : Set (Place k F)}

/-- The level subgroup of a smaller set of places is smaller. -/
theorem PinnedForm.level_mono (P : PinnedForm k H) (h : S ⊆ T) : P.level S ≤ P.level T := by
  classical
  refine fun g hg ↦ ⟨fun v _ ↦ ?_, fun v hv ↦ hg.2 v fun hS ↦ hv (h hS)⟩
  by_cases hS : v ∈ S
  · exact hg.1 v hS
  · rw [hg.2 v hS]
    exact one_mem _

/-- At each place in `S` the representation `π` has a Satake parameter, and the map `f` of the L-groups takes each
Satake parameter of `π` to a Satake parameter of `π'`. -/
structure MapsParameters (Gd : DualGroup D) (Hd : DualGroup D') (f : Gd.LGroup k →* Hd.LGroup k)
    (π : Representation ℂ (Points G (Adele k F)) V) (π' : Representation ℂ (Points H (Adele k F)) V')
    (S : Set (Place k F)) : Prop where
  /-- At each place in `S` the representation `π` has a Satake parameter. -/
  exists_parameter (v : Place k F) (hv : v ∈ S) (Φ : GeometricFrobenius v) : ∃ x, IsSatakeParameterAt Gd π Φ x
  /-- At each place in `S` the image of a Satake parameter of `π` is a Satake parameter of `π'`. -/
  map_parameter (v : Place k F) (hv : v ∈ S) (Φ : GeometricFrobenius v) (x : Gd.LGroup k)
    (hx : IsSatakeParameterAt Gd π Φ x) : IsSatakeParameterAt Hd π' Φ (f x)

/-- The representation `π'` of `H(𝔸)` is a **functorial lift of `π` on the set `S`** of places, along the
L-homomorphism `r`: it is automorphic and admissible, it has a nonzero vector fixed by the standard compact open
subgroups at all places in `S` together, and at these places its Satake parameters are the images of those of `π`. -/
structure IsLiftOn (P : PinnedForm k H) (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (π' : Representation ℂ (Points H (Adele k F)) V') (S : Set (Place k F)) : Prop
    extends MapsParameters Gd Hd r.toMonoidHom π π' S where
  /-- The lift is automorphic, in particular irreducible. -/
  isAutomorphic : IsAutomorphic π'
  /-- The lift is admissible. -/
  isAdmissible : π'.IsAdmissible
  /-- The lift has a nonzero vector fixed by the standard compact open subgroups at all places in `S` together. -/
  exists_fixed : ∃ x ≠ 0, ∀ h ∈ P.level S, π' h x = x

/-- A functorial lift is a lift on the set of good places. -/
theorem isFunctorialLift_iff_isLiftOn {P : PinnedForm k H} {r : LHom k Gd Hd} :
    IsFunctorialLift P r π π' ↔ IsLiftOn P r π π' (goodPlaces r π) :=
  ⟨fun h ↦ ⟨⟨h.exists_parameter, h.map_parameter⟩, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩,
    fun h ↦ ⟨h.isAutomorphic, h.isAdmissible, h.exists_fixed, h.exists_parameter, h.map_parameter⟩⟩

namespace MapsParameters

variable {f : Gd.LGroup k →* Hd.LGroup k} {g : Hd.LGroup k →* Kd.LGroup k}

/-- The correspondence of Satake parameters on `T` gives the one on a subset of `T`. -/
theorem mono (h : MapsParameters Gd Hd f π π' T) (hST : S ⊆ T) : MapsParameters Gd Hd f π π' S :=
  ⟨fun v hv ↦ h.exists_parameter v (hST hv), fun v hv ↦ h.map_parameter v (hST hv)⟩

/-- Correspondences of Satake parameters compose. -/
theorem trans (h : MapsParameters Gd Hd f π π' S) (h' : MapsParameters Hd Kd g π' π'' S) :
    MapsParameters Gd Kd (g.comp f) π π'' S :=
  ⟨h.exists_parameter, fun v hv Φ x hx ↦ h'.map_parameter v hv Φ (f x) (h.map_parameter v hv Φ x hx)⟩

end MapsParameters

namespace IsLiftOn

variable {P : PinnedForm k H} {P' : PinnedForm k K} {r : LHom k Gd Hd} {s : LHom k Hd Kd}

/-- A lift on `T` is a lift on each subset of `T`. -/
theorem mono (h : IsLiftOn P r π π' T) (hST : S ⊆ T) : IsLiftOn P r π π' S where
  toMapsParameters := h.toMapsParameters.mono hST
  isAutomorphic := h.isAutomorphic
  isAdmissible := h.isAdmissible
  exists_fixed := by
    obtain ⟨x, hx, hfix⟩ := h.exists_fixed
    exact ⟨x, hx, fun g hg ↦ hfix g (P.level_mono hST hg)⟩

/-- A correspondence of Satake parameters along `r`, followed by a lift along `s`, is a lift along `s.comp r`. -/
theorem of_mapsParameters (h : MapsParameters Gd Hd r.toMonoidHom π π' S) (h' : IsLiftOn P' s π' π'' S) :
    IsLiftOn P' (s.comp r) π π'' S where
  toMapsParameters := ⟨h.exists_parameter, fun v hv Φ x hx ↦ by
    rw [LHom.comp_apply]
    exact h'.map_parameter v hv Φ _ (h.map_parameter v hv Φ x hx)⟩
  isAutomorphic := h'.isAutomorphic
  isAdmissible := h'.isAdmissible
  exists_fixed := h'.exists_fixed

/-- **Lifts compose**: a lift of `π` along `r`, and a lift of this lift along `s`, on the same set of places, give a
lift of `π` along `s.comp r`. -/
theorem trans (h : IsLiftOn P r π π' S) (h' : IsLiftOn P' s π' π'' S) : IsLiftOn P' (s.comp r) π π'' S :=
  of_mapsParameters h.toMapsParameters h'

end IsLiftOn

/-! ### Sets of good places -/

/-- A functorial lift is a lift on every set of good places. -/
theorem IsFunctorialLift.isLiftOn {P : PinnedForm k H} {r : LHom k Gd Hd} (h : IsFunctorialLift P r π π')
    (hS : S ⊆ goodPlaces r π) : IsLiftOn P r π π' S :=
  (isFunctorialLift_iff_isLiftOn.1 h).mono hS

/-- **Prescribed hyperspecial subgroups.** For each place `v ∈ S` let `U v` be a hyperspecial subgroup of `G(F_v)` such
that `π` has a nonzero vector fixed by `U v`. If the two groups and `r` are unramified at the places in `S`, then these
places are good for `r` and `π`. -/
theorem subset_goodPlaces {r : LHom k Gd Hd} (U : ∀ v : Place k F, Subgroup (Points G v.Completion))
    (hG : ∀ v ∈ S, IsUnramifiedAt D v) (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hr : ∀ v ∈ S, ∀ w, IsInertiaElement v w → r.toMonoidHom (.inr w) = .inr w)
    (hU : ∀ v ∈ S, IsHyperspecial G v (U v))
    (hπ : ∀ v ∈ S, ∃ x ≠ 0, ∀ g ∈ U v, π (Points.ofLocal G v g) x = x) : S ⊆ goodPlaces r π :=
  fun v hv ↦ ⟨hG v hv, hH v hv, hr v hv, U v, hU v hv, hπ v hv⟩

/-- **The good places of the second step.** Let `π'` be a lift on `S`, and let `s` be an L-homomorphism to the L-group
of `K`. The places in `S` are good for `s` and `π'` if `H`, `K` and `s` are unramified there and the standard subgroups
of `H` are hyperspecial. The reason is that `π'` has a vector fixed by the standard subgroups. -/
theorem IsLiftOn.subset_goodPlaces {P : PinnedForm k H} {r : LHom k Gd Hd} {s : LHom k Hd Kd}
    (h : IsLiftOn P r π π' S) (hH : ∀ v ∈ S, IsUnramifiedAt D' v) (hK : ∀ v ∈ S, IsUnramifiedAt D'' v)
    (hs : ∀ v ∈ S, ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w)
    (hP : ∀ v ∈ S, IsHyperspecial H v (P.standardSubgroup v)) : S ⊆ goodPlaces s π' := by
  obtain ⟨x, hx, hfix⟩ := h.exists_fixed
  exact Functoriality.subset_goodPlaces P.standardSubgroup hH hK hs hP fun v hv ↦
    ⟨x, hx, fun g hg ↦ hfix _ (P.ofLocal_mem_level hv hg)⟩

/-! ### Existence of lifts -/

/-- The representation `π` of `G(𝔸)` **has a functorial lift** along `r`. This is the conclusion of the main theorem
`langlands_functoriality`. -/
def HasFunctorialLift (P : PinnedForm k H) (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) : Prop :=
  ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
    IsFunctorialLift P r π π'

/-- The representation `π` of `G(𝔸)` **has a lift on the set `S`** of places along `r`. -/
def HasLiftOn (P : PinnedForm k H) (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (S : Set (Place k F)) : Prop :=
  ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
    IsLiftOn P r π π' S

variable {P : PinnedForm k H} {P' : PinnedForm k K} {r : LHom k Gd Hd} {s : LHom k Hd Kd}

/-- A functorial lift is a lift on the set of good places. -/
theorem hasFunctorialLift_iff_hasLiftOn : HasFunctorialLift P r π ↔ HasLiftOn P r π (goodPlaces r π) := by
  simp only [HasFunctorialLift, HasLiftOn, isFunctorialLift_iff_isLiftOn]

/-- A lift on `T` is a lift on each subset of `T`. -/
theorem HasLiftOn.mono (h : HasLiftOn P r π T) (hST : S ⊆ T) : HasLiftOn P r π S := by
  obtain ⟨V', _, _, π', h⟩ := h
  exact ⟨V', _, _, π', h.mono hST⟩

/-- A functorial lift is a lift on every set of good places. -/
theorem HasFunctorialLift.hasLiftOn (h : HasFunctorialLift P r π) (hS : S ⊆ goodPlaces r π) : HasLiftOn P r π S :=
  (hasFunctorialLift_iff_hasLiftOn.1 h).mono hS

/-- **Lifts for prescribed hyperspecial subgroups.** Let `π` have a functorial lift, and let `π` have a nonzero vector
fixed by a prescribed hyperspecial subgroup `U v` at each place `v ∈ S`. If the two groups and `r` are unramified at the
places in `S`, then `π` has a lift on `S`. -/
theorem HasFunctorialLift.hasLiftOn_of_exists_fixed (h : HasFunctorialLift P r π)
    (U : ∀ v : Place k F, Subgroup (Points G v.Completion))
    (hG : ∀ v ∈ S, IsUnramifiedAt D v) (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hr : ∀ v ∈ S, ∀ w, IsInertiaElement v w → r.toMonoidHom (.inr w) = .inr w)
    (hU : ∀ v ∈ S, IsHyperspecial G v (U v))
    (hπ : ∀ v ∈ S, ∃ x ≠ 0, ∀ g ∈ U v, π (Points.ofLocal G v g) x = x) : HasLiftOn P r π S :=
  h.hasLiftOn (subset_goodPlaces U hG hH hr hU hπ)

/-- **Two steps on a set of places.** Let `π` have a lift along `r` on `S`, and suppose that the main theorem holds for
`s`. If `H`, `K` and `s` are unramified at the places in `S` and the standard subgroups of `H` are hyperspecial there,
then `π` has a lift along `s.comp r` on `S`. -/
theorem HasLiftOn.comp (h : HasLiftOn P r π S) (h' : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (Points H (Adele k F)) V'), IsAutomorphic π' → HasFunctorialLift P' s π')
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v) (hK : ∀ v ∈ S, IsUnramifiedAt D'' v)
    (hs : ∀ v ∈ S, ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w)
    (hP : ∀ v ∈ S, IsHyperspecial H v (P.standardSubgroup v)) : HasLiftOn P' (s.comp r) π S := by
  obtain ⟨V', _, _, π', h⟩ := h
  obtain ⟨V'', _, _, π'', h''⟩ :=
    (h' V' π' h.isAutomorphic).hasLiftOn (h.subset_goodPlaces (s := s) hH hK hs hP)
  exact ⟨V'', _, _, π'', h.trans h''⟩

/-- **The main theorem for `r` and for `s` gives lifts along `s.comp r`**, on the set of the places that are good for
`r` and `π` and at which `K` and `s` are unramified. -/
theorem HasFunctorialLift.comp (h : HasFunctorialLift P r π) (h' : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (Points H (Adele k F)) V'), IsAutomorphic π' → HasFunctorialLift P' s π')
    (hP : ∀ v ∈ goodPlaces r π, IsHyperspecial H v (P.standardSubgroup v)) :
    HasLiftOn P' (s.comp r) π {v ∈ goodPlaces r π |
      IsUnramifiedAt D'' v ∧ ∀ w, IsInertiaElement v w → s.toMonoidHom (.inr w) = .inr w} :=
  (h.hasLiftOn (Set.sep_subset _ _)).comp h' (fun _ hv ↦ hv.1.target) (fun _ hv ↦ hv.2.1) (fun _ hv ↦ hv.2.2)
    fun _ hv ↦ hP _ hv.1

end Functoriality
