/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.GoodPlaces
public import Functoriality.LiftOn
import Functoriality.Main

/-!
# The main theorem with prescribed subgroups on the source side

In `Functoriality.Statement`, a place `v` is good for `r` and `π` (`IsGoodPlace r π v`) when `G`, `H`, and `r` are
unramified at `v` and `π` has a nonzero vector fixed by *some* hyperspecial subgroup of `G(F_v)`. One may instead
prescribe a subgroup `K v` of `G(F_v)` at each place `v` and call `v` good only when `K v` is hyperspecial and `π` has
a nonzero vector fixed by `K v` (as in Theorem 2.1, page 4, of Jihao Liu, *Global Langlands functoriality over
function fields*, liuxiv:2612.0205v1; see also Theorem 1.2, page 3, and Proposition 2.5, page 15, of v2).

This file states the prescribed-subgroups version and derives it directly from `Functoriality.langlands_functoriality`:
fewer good places yield a smaller level subgroup (`PinnedForm.level_mono`) and fewer Satake-parameter conditions.

* `IsGoodPlaceFor r π K v`: `G`, `H`, and `r` are unramified at `v`, `K v` is hyperspecial in `G(F_v)`, and `π` has a
  nonzero vector fixed by `K v`.
* `goodPlacesFor r π K`: the set of places satisfying `IsGoodPlaceFor r π K`.
* `goodPlacesFor_subset`: `goodPlacesFor r π K ⊆ goodPlaces r π`, hence `P.level (goodPlacesFor r π K) ≤
  P.level (goodPlaces r π)` (`PinnedForm.level_goodPlacesFor_le`).
* `finite_compl_goodPlacesFor`: if `K v` comes from a reductive model at almost all places (so `K` is hyperspecial at
  almost all places and every open subgroup of `G(𝔸)` contains `K v` at almost all places) and `π` is automorphic,
  then `(goodPlacesFor r π K)ᶜ` is finite.
* `IsFunctorialLiftFor P r π K π'`: `π'` is a functorial lift of `π` along `r` at all places in
  `goodPlacesFor r π K`.
* `IsFunctorialLift.isFunctorialLiftFor`: every `IsFunctorialLift P r π π'` is an
  `IsFunctorialLiftFor P r π K π'`.
* `langlands_functoriality_specifiedSource`: every automorphic representation `π` of `G(𝔸)` has a functorial lift
  with respect to any prescribed family `K` of subgroups on the source side.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- A place `v` is **good for a prescribed family of subgroups** `K` on the source side: the groups `G` and `H` are
unramified at `v`, the L-homomorphism `r` is trivial on inertia at `v`, the prescribed subgroup `K v` of `G(F_v)` is
hyperspecial, and `π` has a nonzero vector fixed by `K v`. -/
structure IsGoodPlaceFor (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) (v : Place k F) : Prop where
  /-- The source group is unramified at `v`. -/
  source : IsUnramifiedAt D v
  /-- The target group is unramified at `v`. -/
  target : IsUnramifiedAt D' v
  /-- The L-homomorphism is unramified at `v`. -/
  lHom (w : WeilGroup k F) (hw : IsInertiaElement v w) :
    r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w
  /-- The prescribed subgroup `K v` of `G(F_v)` is hyperspecial. -/
  isHyperspecial : IsHyperspecial G v (K v)
  /-- The automorphic representation `π` has a nonzero vector fixed by the prescribed subgroup `K v`. -/
  exists_fixed : ∃ x ≠ 0, ∀ g ∈ K v, π (Points.ofLocal G v g) x = x

/-- The set of good places with respect to a prescribed family `K` of subgroups of `G(F_v)`. -/
def goodPlacesFor (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) : Set (Place k F) :=
  {v | IsGoodPlaceFor r π K v}

/-- Every place that is good for a prescribed family `K` of subgroups is good in the sense of `Statement.lean`. -/
theorem IsGoodPlaceFor.toIsGoodPlace {r : LHom k Gd Hd} {π : Representation ℂ (Points G (Adele k F)) V}
    {K : ∀ v : Place k F, Subgroup (Points G v.Completion)} {v : Place k F}
    (hv : IsGoodPlaceFor r π K v) : IsGoodPlace r π v :=
  ⟨hv.source, hv.target, hv.lHom, K v, hv.isHyperspecial, hv.exists_fixed⟩

/-- Prescribing subgroups on the source side gives a subset of `goodPlaces r π`. -/
theorem goodPlacesFor_subset (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) :
    goodPlacesFor r π K ⊆ goodPlaces r π :=
  fun _ hv ↦ hv.toIsGoodPlace

/-- Because prescribing subgroups shrinks the set of good places, the corresponding target level subgroup is contained
in `P.level (goodPlaces r π)`. -/
theorem PinnedForm.level_goodPlacesFor_le (P : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) :
    P.level (goodPlacesFor r π K) ≤ P.level (goodPlaces r π) :=
  P.level_mono (goodPlacesFor_subset r π K)

/-- If `K v` is hyperspecial at all but finitely many places and every open subgroup of `G(𝔸)` contains `K v` at all
but finitely many places (for instance when the `K v` come at almost all places from a smooth model of `G` over a
nonempty open subscheme of the curve), then all but finitely many places belong to `goodPlacesFor r π K`. -/
theorem finite_compl_goodPlacesFor (r : LHom k Gd Hd) {π : Representation ℂ (Points G (Adele k F)) V}
    (hπ : IsAutomorphic π) (K : ∀ v : Place k F, Subgroup (Points G v.Completion))
    (hK : ∀ᶠ v in Filter.cofinite, IsHyperspecial G v (K v))
    (hKU : ∀ U : OpenSubgroup (Points G (Adele k F)),
      ∀ᶠ v in Filter.cofinite, Points.ofLocal G v '' (K v : Set (Points G v.Completion)) ⊆ U) :
    (goodPlacesFor r π K)ᶜ.Finite := by
  have hsmooth := hπ.isAdmissible.toIsSmooth
  have := hπ.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hfix : {v : Place k F | ¬ (IsHyperspecial G v (K v) ∧
      ∃ y ≠ 0, ∀ g ∈ K v, π (Points.ofLocal G v g) y = y)}.Finite := by
    refine Filter.eventually_cofinite.1 ?_
    filter_upwards [hK, hKU ⟨π.stabilizer x, hsmooth.isOpen_stabilizer x⟩] with v hv hvx
    exact ⟨hv, x, hx, fun g hg ↦ hvx ⟨g, hg, rfl⟩⟩
  refine (((finite_setOf_not_isUnramifiedAt (k := k) D).union (finite_setOf_not_isUnramifiedAt (k := k) D')).union
    (r.finite_setOf_ramified.union hfix)).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hv ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The representation `π'` of `H(𝔸)` is a **functorial lift** of `π` along `r` **for a prescribed family of
subgroups** `K` on the source side, with full level at all places in `goodPlacesFor r π K`. -/
structure IsFunctorialLiftFor (P : PinnedForm k H) (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (K : ∀ v : Place k F, Subgroup (Points G v.Completion))
    (π' : Representation ℂ (Points H (Adele k F)) V') : Prop where
  /-- The lift is automorphic, in particular irreducible. -/
  isAutomorphic : IsAutomorphic π'
  /-- The lift is admissible. -/
  isAdmissible : π'.IsAdmissible
  /-- The lift has a nonzero vector fixed by the standard hyperspecial subgroups at all `K`-good places together. -/
  exists_fixed : ∃ x ≠ 0, ∀ h ∈ P.level (goodPlacesFor r π K), π' h x = x
  /-- At each `K`-good place `π` has a Satake parameter. -/
  exists_parameter (v : Place k F) (hv : v ∈ goodPlacesFor r π K) (Φ : GeometricFrobenius v) :
    ∃ x, IsSatakeParameterAt Gd π Φ x
  /-- At each `K`-good place the Satake parameter of `π'` is the image under `r` of the Satake parameter of `π`. -/
  map_parameter (v : Place k F) (hv : v ∈ goodPlacesFor r π K) (Φ : GeometricFrobenius v) (x : Gd.LGroup k)
    (hx : IsSatakeParameterAt Gd π Φ x) : IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x)

/-- A lift for a prescribed family `K` of subgroups is equivalently a lift on the set `goodPlacesFor r π K` in the
sense of `Functoriality.LiftOn`. -/
theorem isFunctorialLiftFor_iff_isLiftOn {P : PinnedForm k H} {r : LHom k Gd Hd}
    {π : Representation ℂ (Points G (Adele k F)) V} {K : ∀ v : Place k F, Subgroup (Points G v.Completion)}
    {π' : Representation ℂ (Points H (Adele k F)) V'} :
    IsFunctorialLiftFor P r π K π' ↔ IsLiftOn P r π π' (goodPlacesFor r π K) :=
  ⟨fun h ↦ ⟨⟨h.exists_parameter, h.map_parameter⟩, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩,
    fun h ↦ ⟨h.isAutomorphic, h.isAdmissible, h.exists_fixed, h.exists_parameter, h.map_parameter⟩⟩

/-- Any functorial lift of `π` along `r` (for all hyperspecial subgroups on the source side) is automatically a
functorial lift for every prescribed family `K` of subgroups on the source side. -/
theorem IsFunctorialLift.isFunctorialLiftFor {P : PinnedForm k H} {r : LHom k Gd Hd}
    {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
    (h : IsFunctorialLift P r π π') (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) :
    IsFunctorialLiftFor P r π K π' :=
  isFunctorialLiftFor_iff_isLiftOn.2 (h.isLiftOn (goodPlacesFor_subset r π K))

/-- **Global Langlands functoriality over function fields, with prescribed subgroups on the source side.** Take two
connected reductive groups `G` and `H` over a global function field `F`, where `H` is quasi-split, an admissible
L-homomorphism `r : ^LG → ^LH`, an automorphic representation `π` of `G(𝔸)`, and a prescribed family `K` of
subgroups `K v ≤ G(F_v)` at all places `v`. There is an automorphic representation `π'` of `H(𝔸)` with a nonzero
vector fixed by the standard hyperspecial subgroups at all places in `goodPlacesFor r π K`, whose Satake parameter at
every such place is the image under `r` of the Satake parameter of `π`.

*Proof.* Every place in `goodPlacesFor r π K` belongs to `goodPlaces r π` (`goodPlacesFor_subset`), so
`P.level (goodPlacesFor r π K) ≤ P.level (goodPlaces r π)` (`PinnedForm.level_goodPlacesFor_le`), and a functorial
lift provided by `langlands_functoriality` restricts directly (`IsFunctorialLift.isFunctorialLiftFor`). -/
theorem langlands_functoriality_specifiedSource (P : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π)
    (K : ∀ v : Place k F, Subgroup (Points G v.Completion)) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLiftFor P r π K π' := by
  obtain ⟨V', _, _, π', h⟩ := langlands_functoriality P r π hπ
  exact ⟨V', _, _, π', h.isFunctorialLiftFor K⟩

end Functoriality
