/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.LiftCentralCharacter
public import Functoriality.Examples.SplitTorusFunctoriality
public import Functoriality.LiftOn
import Functoriality.Automorphic.Admissible
import Functoriality.ChoiceOfDualGroups
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Examples.SplitTorusPinnedForm
import Functoriality.Local.ChangeOfFrobenius
import Functoriality.Weil.Frobenius

/-!
# Functoriality to a split torus

Let `G` be a connected reductive group over a global function field `F`, let `T = 𝔾ₘᵐ` be a split torus, and let `r` be
an L-homomorphism from the L-group of `G` to the one of `T`. This file constructs the lift of an automorphic
representation `π` of `G(𝔸)` along `r`. It is an explicit character of `T(𝔸)`.

## The construction

The dual group of `T` is a torus on which the Weil group acts trivially. It has `m` coordinate characters `χⱼ`, and they
are invariant under the Weil group (`splitTorusDualCharacter`). So `r` is given by the `m` characters `χⱼ ∘ r` of the
L-group of `G`, and each of them is the product of two characters:

* a character `λⱼ` of `Ĝ` that is invariant under the Weil group. It gives a central cocharacter `zⱼ : 𝔾ₘ → G` over `F`
  (`Functoriality.Dual.Character`). If `ω` is the central character of `π`, then `ω ∘ zⱼ` is a character of the ideles
  (`IsAutomorphic.centralCharacterAlong`);
* a character `cⱼ` of the Weil group (`LHom.weilCharacter`). By class field theory it gives a character of the ideles
  (`ideleCharacter`).

The lift `hπ.splitTorusLift r` is the character of `T(𝔸)` whose `j`-th component is the product of the two characters
of the ideles (`IsAutomorphic.splitTorusLift_eq`). This product is `hπ.liftCentralCharacter r χⱼ`, the central character
that every lift of `π` must have.

## Main results

* `isLiftOn_splitTorusLift`: the character `hπ.splitTorusLift r` is a functorial lift of `π` along `r` on each set `S`
  of places such that `r` is trivial on inertia at the places of `S`, and `π` has a Satake parameter at each of them.
  Here the dual group of `T` is the standard one, `splitTorusDualGroup F m`.
* `isFunctorialLift_splitTorusLift`: so this character is a functorial lift of `π` along `r`, if `π` has a Satake
  parameter at each good place. This is the main theorem for a split torus as the target group, except for the existence
  of the Satake parameters.
* `exists_isLiftOn_splitTorus`: for every choice of the dual group of `T` there is a character of `T(𝔸)` that is a lift
  on `S`.

The hypothesis on the Satake parameters includes that `G` is unramified at the places of `S`, because the definition of
a Satake parameter contains a vector that is fixed by a hyperspecial subgroup.
-/

@[expose] public section

open TauCeti WithConv SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {m : ℕ}

section Dual

variable (k F) in
/-- The **coordinate characters** of the dual group of the split torus `𝔾ₘᵐ`. They are invariant, because the Weil group
acts trivially. -/
noncomputable def splitTorusDualCharacter (j : ULift.{0} (Fin m)) : (splitTorusDualGroup F m).invariantCharacters k :=
  ⟨TauCeti.MonoidAlgebra.groupLikeOf ℂ (Multiplicative (ULift.{0} (Fin m) →₀ ℤ)) (.ofAdd (Finsupp.single j 1)),
    fun w g ↦ congrArg _ (inl_injective ((inl_aut ..).trans (by
      rw [DualGroup.inr_mul_inl_of_weilAction_eq_one _ rfl, map_inv, mul_inv_cancel_right])))⟩

/-- The coordinate characters have the coordinates as values. -/
theorem extendCharacter_splitTorusDualCharacter (j : ULift.{0} (Fin m)) (x : (splitTorusDualGroup F m).LGroup k) :
    (splitTorusDualGroup F m).extendCharacter (splitTorusDualCharacter k F j) x =
      splitTorusDualPointsEquiv F m x.left j := by
  refine ((splitTorusDualGroup F m).extendCharacter_apply _ x).trans (Units.ext ?_)
  exact (GroupLike.val_characterValue _ _).trans (.trans
    (congrArg x.left.ofConv (TauCeti.MonoidAlgebra.val_groupLikeOf ℂ _)) (SplitTorus.pointsMulEquiv_apply_coe _ j).symm)

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}

/-- The character of the Weil group that belongs to a coordinate character is the `j`-th coordinate of `r`. -/
theorem LHom.comapWeilCharacter_splitTorusDualCharacter (r : LHom k Gd (splitTorusDualGroup F m))
    (j : ULift.{0} (Fin m)) : r.comapWeilCharacter (splitTorusDualCharacter k F j) = r.weilCharacter j :=
  ContinuousMonoidHom.ext fun _ ↦ extendCharacter_splitTorusDualCharacter j _

end Dual

section Lift

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Points G (Adele k F)) V}

/-- The **lift of an automorphic representation to a split torus** `T` along an L-homomorphism `r`, as a character of
`T(𝔸)`. For the `j`-th coordinate character `χⱼ` of the dual group, its `j`-th component is the character
`hπ.liftCentralCharacter r χⱼ` of the ideles. See `IsAutomorphic.splitTorusLift_eq` for a formula. -/
noncomputable def IsAutomorphic.splitTorusLift (hπ : IsAutomorphic π) (r : LHom k Gd (splitTorusDualGroup F m)) :
    Points (splitTorus F m) (Adele k F) →* ℂˣ :=
  splitTorusCharacter fun j ↦ hπ.liftCentralCharacter r (splitTorusDualCharacter k F j)

/-- **The components of the lift**: the `j`-th component is the product of the central character of `π` along a central
cocharacter `zⱼ` of `G`, and of the character of the ideles that belongs to the character `cⱼ` of the Weil group. Here
`zⱼ` belongs to the `j`-th coordinate of `r` on the dual group, and `cⱼ` is the `j`-th coordinate of `r` on the Weil
group. -/
theorem IsAutomorphic.splitTorusLift_eq (hπ : IsAutomorphic π) (r : LHom k Gd (splitTorusDualGroup F m)) :
    hπ.splitTorusLift r = splitTorusCharacter fun j ↦
      hπ.centralCharacterAlong (isCentralPoint_centralCocharacter
        (Gd.centralCoweight (r.comapCharacter (splitTorusDualCharacter k F j)))) *
      ideleCharacter (r.weilCharacter j) := by
  simp only [splitTorusLift, liftCentralCharacter, r.comapWeilCharacter_splitTorusDualCharacter]

/-- **The lift is automorphic.** -/
theorem IsAutomorphic.isAutomorphic_splitTorusLift (hπ : IsAutomorphic π)
    (r : LHom k Gd (splitTorusDualGroup F m)) :
    IsAutomorphic (Representation.ofLinearCharacter (hπ.splitTorusLift r)) :=
  isAutomorphic_splitTorus_iff.mpr ⟨isSmoothCharacter_splitTorusCharacter _,
    splitTorusCharacter_rational fun j ↦ hπ.liftCentralCharacter_rational r (splitTorusDualCharacter k F j)⟩

/-- A Satake parameter over the geometric Frobenius element `Φ` lies over the element `Φ` of the Weil group. -/
private theorem IsSatakeParameterAt.right_eq_element {v : Place k F} {Φ : GeometricFrobenius v} {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ x) : x.right = Φ.element := by
  obtain ⟨_, _, _, _, -, -, _, _, _, -, -, -, ⟨g, rfl⟩, -⟩ := hx
  simp

/-- **Functoriality to a split torus**: let `π` be an automorphic representation of `G(𝔸)`, for a connected reductive
group `G`, and let `r` be an L-homomorphism to the L-group of a split torus. Let `S` be a set of places such that `r` is
trivial on inertia at the places of `S`, and `π` has a Satake parameter at each of them. Then the character
`hπ.splitTorusLift r` is a functorial lift of `π` along `r` on `S`, for every pinned form of the torus. -/
theorem isLiftOn_splitTorusLift (P : PinnedForm k (splitTorus F m)) (r : LHom k Gd (splitTorusDualGroup F m))
    (hπ : IsAutomorphic π) {S : Set (Place k F)}
    (hr : ∀ v ∈ S, ∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w)
    (hS : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsLiftOn P r π (Representation.ofLinearCharacter (hπ.splitTorusLift r)) S := by
  have hπ' := hπ.isAutomorphic_splitTorusLift r
  -- the components of the lift at the places of `S`, where `π` has the Satake parameter `x`
  have hval (v) (hv : v ∈ S) (Φ : GeometricFrobenius v) (x) (hx : IsSatakeParameterAt Gd π Φ x) (j)
      (c : v.Completionˣ) : hπ.liftCentralCharacter r (splitTorusDualCharacter k F j) (Idele.ofLocal v c) =
        splitTorusDualPointsEquiv F m (r.toMonoidHom x).left j ^ v.completionPlace.ord (c : v.Completion) := by
    rw [hx.liftCentralCharacter_ofLocal hπ fun w hw ↦ r.comapWeilCharacter_eq_one _ (hr v hv w hw),
      extendCharacter_splitTorusDualCharacter]
  have hur (v) (hv : v ∈ S) : IsUnramifiedCharacter ((hπ.splitTorusLift r).comp (Points.ofLocal _ v)) := by
    obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    obtain ⟨x, hx⟩ := hS v hv Φ
    exact isUnramifiedCharacter_splitTorusCharacter fun j c hc ↦ by rw [hval v hv Φ x hx, hc, zpow_zero]
  have hP : P.level S = (splitTorusPinnedForm k F m).level S := by
    ext g
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [PinnedForm.standardSubgroup_splitTorus]
  refine ⟨⟨hS, fun v hv Φ x hx ↦ ?_⟩, hπ', hπ'.isAdmissible, 1, one_ne_zero, fun g hg ↦ ?_⟩
  · obtain ⟨ϖ, hϖ, hord⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    refine (isSatakeParameterAt_splitTorus_iff (ϖ := .mk0 ϖ hϖ) hord).mpr ⟨hur v hv, ?_⟩
    rw [IsAutomorphic.splitTorusLift, torusPoint_splitTorusParameter_splitTorusCharacter]
    simp only [hval v hv Φ x hx, Units.val_mk0, hord, zpow_one]
    exact (inl_left_mul_inr_right _).symm.trans (congrArg₂ (fun t w ↦ inl t * inr w)
      ((splitTorusDualPointsEquiv F m).symm_apply_apply _).symm ((r.right_apply x).trans hx.right_eq_element))
  · rw [Representation.ofLinearCharacter_apply, apply_eq_one_of_mem_level_splitTorus
      (isAutomorphic_splitTorus_iff.mp hπ').1 hur (hP ▸ hg), Units.val_one, one_mul]

/-- **Functorial lifts to a split torus**: if the automorphic representation `π` has a Satake parameter at each good
place, then the character `hπ.splitTorusLift r` is a functorial lift of `π` along `r`. -/
theorem isFunctorialLift_splitTorusLift (P : PinnedForm k (splitTorus F m)) (r : LHom k Gd (splitTorusDualGroup F m))
    (hπ : IsAutomorphic π)
    (h : ∀ v ∈ goodPlaces r π, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsFunctorialLift P r π (Representation.ofLinearCharacter (hπ.splitTorusLift r)) :=
  isFunctorialLift_iff_isLiftOn.mpr (isLiftOn_splitTorusLift P r hπ (fun _ hv ↦ hv.lHom) h)

/-- **Functoriality to a split torus, for all choices of its dual group**: let `π` be an automorphic representation of
`G(𝔸)`, for a connected reductive group `G`, and let `r` be an L-homomorphism to the L-group of a split torus. Let `S`
be a set of places such that `r` is trivial on inertia at the places of `S`, and `π` has a Satake parameter at each of
them. Then there is a character of the adelic points of the torus that is a functorial lift of `π` along `r` on `S`. -/
theorem exists_isLiftOn_splitTorus (P : PinnedForm k (splitTorus F m)) {Hd : DualGroup (splitTorusRootData F m)}
    (r : LHom k Gd Hd) (hπ : IsAutomorphic π) {S : Set (Place k F)}
    (hr : ∀ v ∈ S, ∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w)
    (hS : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    ∃ χ : Points (splitTorus F m) (Adele k F) →* ℂˣ, IsLiftOn P r π (Representation.ofLinearCharacter χ) S := by
  let e := DualGroup.pinnedIso Hd (splitTorusDualGroup F m)
  have h := isLiftOn_splitTorusLift P ((e.toLHom k).comp r) hπ (fun v hv w hw ↦ by simp [hr v hv w hw]) hS
  exact ⟨_, ⟨hS, fun v hv Φ x hx ↦ by simpa using (h.map_parameter v hv Φ x hx).toLHom e.symm⟩, h.isAutomorphic,
    h.isAdmissible, h.exists_fixed⟩

end Lift

end Functoriality
