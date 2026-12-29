/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.LiftTwist
public import Functoriality.Dual.TorusParameter
public import Functoriality.Weil.SqrtNorm
import Functoriality.Automorphic.CharacterParameter
import Functoriality.Automorphic.SatakeParameter
import Functoriality.Examples.TrivialTarget
import Functoriality.Group.QuasiSplit
import Functoriality.LiftOnUnramified
import Functoriality.Local.SatakeTrivial

/-!
# The trivial representation of a quasi-split group is a functorial lift

Let `F` be a global function field, and let `H` be a connected reductive group over `F` with a pinned form. The trivial
representation of `H(𝔸)` is a functorial lift of the trivial representation of the trivial group. The L-group of the
trivial group is the Weil group, and the L-homomorphism is

  `w ↦ 2ρ(|w| ^ (-1/2)) ⋊ w`.

Here `|w|` is the norm of `w`, and `2ρ` is the sum of the positive roots of `H`, which is a cocharacter of the dual
torus.

More generally, let `G` be any connected reductive group, and let `π` be an automorphic representation of `G(𝔸)`. Then
the trivial representation of `H(𝔸)` is a functorial lift of `π` along the L-homomorphism `x ↦ 2ρ(|w| ^ (-1/2)) ⋊ w`,
where `w` is the image of `x` in the Weil group. It is trivial on the dual group of `G`. So this file proves the main
theorem for one L-homomorphism to the L-group of `H`, for all `G` and `π` and with an explicit lift. The group `H` need
not be split or commutative, and the values of the L-homomorphism in the dual group are in general not bounded.

In the notation of this project the L-homomorphism is `LHom.ofSumPositiveRoots Gd Hd c` for the inverse `c` of the
character `WeilGroup.sqrtNorm k F`. All theorems are proved for this character and for `c = WeilGroup.sqrtNorm k F`.

The other one-dimensional automorphic representations of `H(𝔸)` are twists of the trivial representation. If such a
twist has a central parameter, then it is a functorial lift along the twist of the L-homomorphism by this parameter. An
example is the character `ω ∘ χ` for a character `χ` of `H` over `F` and a character `ω` of the idele class group.

## Main results

* `isFunctorialLift_trivialRepresentation`: the trivial representation of `H(𝔸)` is a functorial lift of every
  automorphic representation of `G(𝔸)`, for every `G`.
* `isFunctorialLift_automorphicCharacter`: let `χ` be a character of `H` over `F`, and let `ω` be a character of the
  idele class group, which belongs to a character `c'` of the Weil group by class field theory. The character `ω ∘ χ` of
  `H(𝔸)` is a functorial lift of every automorphic representation of `G(𝔸)` along
  `x ↦ 2ρ(|w| ^ (-1/2)) χ^∨(c'(w)) ⋊ w`.
* `isFunctorialLift_ofLinearCharacter`: the same for every automorphic character of `H(𝔸)` that has a central parameter
  at the good places.
* `isFunctorialLift_trivialRepresentation_of_trivial_group`, `isFunctorialLift_automorphicCharacter_of_trivial_group`:
  the case of the trivial group `G`. In the first theorem the good places are the places where `H` is unramified
  (`isGoodPlace_ofSumPositiveRoots_iff`), and in the second theorem the character `χ^∨ ∘ c'` also has to be trivial on
  inertia (`isGoodPlace_ofSumPositiveRoots_twist_iff`).
* `isLiftOn_trivialRepresentation`, `isLiftOn_automorphicCharacter` and `isLiftOn_ofLinearCharacter`: the same on a
  given set of places, for every representation `π` of `G(𝔸)` that has a Satake parameter at these places.
* `isSatakeParameterAt_trivial`: Satake parameters of the trivial representation of `H(𝔸)`. Here `H` need not have a
  pinned form.

For `H = GL_n` and `χ = det` see also `Functoriality.Examples.GeneralLinearLift`, where the source is the multiplicative
group, and `ω ∘ det` is a functorial lift of `ω`.

## The proof

The trivial representation of `H(𝔸)` is automorphic, because the constant functions are automorphic forms. It is
admissible, and all its vectors are fixed by every subgroup. Its local component at `v` is the trivial representation of
`H(F_v)`. If `H` is unramified at `v`, then `2ρ(q_v ^ (1/2)) ⋊ Φ` and `2ρ(q_v ^ (-1/2)) ⋊ Φ` are Satake parameters of
this component, where `q_v` is the number of elements of the residue field, see `Functoriality.Local.SatakeTrivial`.
This agrees with the L-homomorphism: the degree is normalized arithmetically, so a geometric Frobenius element `Φ` at
`v` has the norm `|Φ| = q_v⁻¹`, and `|Φ| ^ (-1/2) = q_v ^ (1/2)`.

A functorial lift of `π` also requires that `π` has a Satake parameter at every good place. For an automorphic
representation this is the theorem `IsGoodPlace.exists_isSatakeParameterAt`, and for a representation of the trivial
group it is clear.

The theorems for the other characters follow by the results on twists in `Functoriality.LiftOnUnramified`. For the
characters `ω ∘ χ` we also need that `ω ∘ χ` is unramified at every good place, although `ω` can be ramified there, see
`Functoriality.Automorphic.CharacterParameter`.

## A test of the definitions

This example uses normalizations that do not matter for a trivial target group: the square root of the modular
character in the definition of the principal series, and the size of the values of an L-homomorphism at the Frobenius
elements. Without the square root of the modular character, both `1 ⋊ Φ` and `2ρ(q_v⁻¹) ⋊ Φ` would be parameters of the
trivial representation, although they are not conjugate if `H` is not a torus, see `Functoriality.Local.SatakeTrivial`.
The example does not test the sign of the degree, because the L-homomorphisms for the square root of the norm and for
its inverse are conjugate (`LHom.exists_conj_ofSumPositiveRoots` in `Functoriality.Dual.SumPositiveRoots`).
-/

@[expose] public section

open TauCeti CategoryTheory SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

/-! ### Satake parameters of the trivial representation -/

/-- The local component of the trivial representation of `H(𝔸)` at a place `v` is the trivial representation of
`H(F_v)`. -/
theorem isLocalComponent_trivial (H : FiniteTypeCommHopfAlgCat.{0, 0} F) (v : Place k F) :
    IsLocalComponent (Representation.trivial ℂ (Points H (Adele k F)) ℂ) v
      (Representation.trivial ℂ (Points H v.Completion) ℂ) where
  irreducible := inferInstance
  smooth := inferInstance
  exists_ne_zero := ⟨⟨LinearMap.id, fun _ ↦ rfl⟩, fun h ↦ one_ne_zero (DFunLike.congr_fun h (1 : ℂ))⟩

/-- **Satake parameters of the trivial representation of `H(𝔸)`.** Let `v` be a place at which `H(F_v)` has a
hyperspecial subgroup, and let `z` be one of the two numbers `q_v ^ (1/2)` and `q_v ^ (-1/2)`, where `q_v` is the number
of elements of the residue field. Then the trivial representation of `H(𝔸)` has the Satake parameter `2ρ(z) ⋊ Φ` at `v`,
where `2ρ` is the sum of the positive roots of `H`. -/
theorem isSatakeParameterAt_trivial (Hd : DualGroup D') {v : Place k F} (Φ : GeometricFrobenius v)
    {K : Subgroup (Points H v.Completion)} (hK : IsHyperspecial H v K) {z : ℂˣ}
    (hz : z = sqrtResidueCard v ∨ z = (sqrtResidueCard v)⁻¹) :
    IsSatakeParameterAt Hd (Representation.trivial ℂ (Points H (Adele k F)) ℂ) Φ
      (inl (Hd.torusPoint (torusCocharacter D' (sumPositiveRoots D') z)) * inr Φ.element) :=
  ⟨ℂ, inferInstance, inferInstance, _, isLocalComponent_trivial H v, isSatakeParameter_trivial Hd Φ hK hz⟩

/-! ### Lifts for any source group -/

variable {Gd : DualGroup D} {Hd : DualGroup D'} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Points G (Adele k F)) V} {c : WeilGroup k F →ₜ* ℂˣ} {S : Set (Place k F)}

/-- **The trivial representation of `H(𝔸)` is a lift** on a set `S` of places. Let `c` be the character
`w ↦ |w| ^ (1/2)` of the Weil group or its inverse. If `H` is unramified and `π` has a Satake parameter at every place
in `S`, then the trivial representation of `H(𝔸)` is a lift of `π` on `S` along the L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w`,
where `w` is the image of `x` in the Weil group and `2ρ` is the sum of the positive roots of `H`. -/
theorem isLiftOn_trivialRepresentation (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hπ : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsLiftOn P (.ofSumPositiveRoots Gd Hd c) π (Representation.trivial ℂ (Points H (Adele k F)) ℂ) S where
  isAutomorphic := isAutomorphic_trivial
  isAdmissible := inferInstance
  exists_fixed := ⟨1, one_ne_zero, fun _ _ ↦ rfl⟩
  exists_parameter := hπ
  map_parameter v hv Φ x hx := by
    rw [LHom.ofSumPositiveRoots_apply, hx.right_eq]
    refine isSatakeParameterAt_trivial Hd Φ (P.isHyperspecial_standardSubgroup D' (hH v hv)) ?_
    -- the norm of the geometric Frobenius element is `q_v⁻¹`
    obtain rfl | rfl := hc
    · exact .inr Φ.sqrtNorm_element
    · exact .inl ((congrArg Inv.inv Φ.sqrtNorm_element).trans (inv_inv _))

/-- **One-dimensional representations of `H(𝔸)` as lifts** on a set `S` of places. Let `η` be a smooth character of
`H(𝔸)` that is trivial on `H(F)`. Let `H` be unramified at the places in `S`, and let `η` be unramified there with the
central parameter `t`. If `π` has a Satake parameter at every place in `S`, then the representation of `H(𝔸)` through
`η` is a lift of `π` on `S` along the L-homomorphism `x ↦ t(w) 2ρ(c(w)) ⋊ w`, for the character `c(w) = |w| ^ (1/2)` of
the Weil group or its inverse. -/
theorem isLiftOn_ofLinearCharacter (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) {η : Points H (Adele k F) →* ℂˣ}
    {t : centralParameters k D'} (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t S)
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hπ : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsLiftOn P ((LHom.ofSumPositiveRoots Gd Hd c).twist t) π (Representation.ofLinearCharacter η) S := by
  rw [← Representation.charTwist_trivial]
  exact (isLiftOn_twist_iff_of_isUnramifiedAt hη hηF hS hH).2 (isLiftOn_trivialRepresentation P hc hH hπ)

/-- **The characters `ω ∘ χ` of `H(𝔸)` as lifts** on a set `S` of places. Let `χ` be a character of `H` over `F`, and
let `c'` be a continuous character of the Weil group, which belongs to a character `ω` of the idele class group. Let `H`
be unramified and `χ^∨ ∘ c'` trivial on inertia at the places in `S`. If `π` has a Satake parameter at every place in
`S`, then the representation of `H(𝔸)` through `ω ∘ χ` is a lift of `π` on `S` along `x ↦ χ^∨(c'(w)) 2ρ(c(w)) ⋊ w`, for
the character `c(w) = |w| ^ (1/2)` of the Weil group or its inverse. -/
theorem isLiftOn_automorphicCharacter (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) (χ : Additive (GroupLike F H.obj))
    {c' : WeilGroup k F →ₜ* ℂˣ} (hc' : ∀ v ∈ S, ∀ w, IsInertiaElement v w → (characterParameter D' χ c').1 w = 1)
    (hH : ∀ v ∈ S, IsUnramifiedAt D' v)
    (hπ : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsLiftOn P ((LHom.ofSumPositiveRoots Gd Hd c).twist (characterParameter D' χ c')) π
      (Representation.ofLinearCharacter (automorphicCharacter χ c')) S :=
  isLiftOn_ofLinearCharacter P hc (isSmoothCharacter_automorphicCharacter χ c') (automorphicCharacter_rational χ c')
    (isUnramifiedWithParameterOn_automorphicCharacter_of_characterParameter χ hc') hH hπ

/-! ### Functorial lifts of automorphic representations -/

/-- **The trivial representation of `H(𝔸)` is a functorial lift of every automorphic representation** `π` of `G(𝔸)`, for
every connected reductive group `G`. The L-homomorphism is `x ↦ 2ρ(c(w)) ⋊ w` for the character `c(w) = |w| ^ (1/2)` of
the Weil group or its inverse, as in `isLiftOn_trivialRepresentation`. -/
theorem isFunctorialLift_trivialRepresentation (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) (hπ : IsAutomorphic π) :
    IsFunctorialLift P (.ofSumPositiveRoots Gd Hd c) π (Representation.trivial ℂ (Points H (Adele k F)) ℂ) :=
  isFunctorialLift_iff_isLiftOn.2 (isLiftOn_trivialRepresentation P hc (fun _ hv ↦ hv.target)
    fun _ hv Φ ↦ hv.exists_isSatakeParameterAt hπ Φ)

/-- **One-dimensional automorphic representations of `H(𝔸)` are functorial lifts.** Let `η` be a smooth character of
`H(𝔸)` that is trivial on `H(F)`, and let it be unramified with the central parameter `t` at the good places. Then the
representation of `H(𝔸)` through `η` is a functorial lift of every automorphic representation `π` of `G(𝔸)` along
`x ↦ t(w) 2ρ(c(w)) ⋊ w`, for the character `c(w) = |w| ^ (1/2)` of the Weil group or its inverse. -/
theorem isFunctorialLift_ofLinearCharacter (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) {η : Points H (Adele k F) →* ℂˣ}
    {t : centralParameters k D'} (hη : IsSmoothCharacter η) (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1)
    (hS : IsUnramifiedWithParameterOn η t (goodPlaces ((LHom.ofSumPositiveRoots Gd Hd c).twist t) π))
    (hπ : IsAutomorphic π) :
    IsFunctorialLift P ((LHom.ofSumPositiveRoots Gd Hd c).twist t) π (Representation.ofLinearCharacter η) :=
  isFunctorialLift_iff_isLiftOn.2 (isLiftOn_ofLinearCharacter P hc hη hηF hS (fun _ hv ↦ hv.target)
    fun _ hv Φ ↦ hv.exists_isSatakeParameterAt hπ Φ)

/-- The character `w ↦ |w| ^ (1/2)` of the Weil group and its inverse are trivial on inertia. -/
private theorem apply_eq_one_of_isInertiaElement (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹)
    {v : Place k F} {w : WeilGroup k F} (hw : IsInertiaElement v w) : c w = 1 := by
  obtain rfl | rfl := hc
  · exact hw.sqrtNorm_eq_one
  · exact inv_eq_one.2 hw.sqrtNorm_eq_one

/-- If a place is good for the twist of the L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w` by a central parameter `t`, then `t` is
trivial on inertia. -/
private theorem apply_eq_one_of_isGoodPlace (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹)
    {t : centralParameters k D'} {v : Place k F} (hv : IsGoodPlace ((LHom.ofSumPositiveRoots Gd Hd c).twist t) π v)
    (w : WeilGroup k F) (hw : IsInertiaElement v w) : t.1 w = 1 := by
  have h := hv.lHom w hw
  rw [LHom.ofSumPositiveRoots, LHom.ofTorus_twist, LHom.ofTorus_apply_inr_eq_inr_iff] at h
  simpa [apply_eq_one_of_isInertiaElement hc hw] using h

/-- **The characters `ω ∘ χ` of `H(𝔸)` are functorial lifts.** Let `χ` be a character of `H` over `F`, and let `c'` be a
continuous character of the Weil group, which belongs to a character `ω` of the idele class group. Then the
representation of `H(𝔸)` through `ω ∘ χ` is a functorial lift of every automorphic representation `π` of `G(𝔸)` along
`x ↦ χ^∨(c'(w)) 2ρ(c(w)) ⋊ w`, for the character `c(w) = |w| ^ (1/2)` of the Weil group or its inverse. -/
theorem isFunctorialLift_automorphicCharacter (P : PinnedForm k H)
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) (χ : Additive (GroupLike F H.obj))
    (c' : WeilGroup k F →ₜ* ℂˣ) (hπ : IsAutomorphic π) :
    IsFunctorialLift P ((LHom.ofSumPositiveRoots Gd Hd c).twist (characterParameter D' χ c')) π
      (Representation.ofLinearCharacter (automorphicCharacter χ c')) :=
  isFunctorialLift_iff_isLiftOn.2 (isLiftOn_automorphicCharacter P hc χ (fun _ ↦ apply_eq_one_of_isGoodPlace hc)
    (fun _ hv ↦ hv.target) fun _ hv Φ ↦ hv.exists_isSatakeParameterAt hπ Φ)

/-! ### The trivial source group

The trivial group `G` is described as in `Functoriality.Examples.TrivialTarget`: all functions on it are constant, that
is, `algebraMap F G.obj` is surjective. Every nonzero representation `π` of the trivial group is allowed, for example
the trivial representation. -/

/-- For the trivial group `G`, a place is good for the L-homomorphism `x ↦ t(w) ⋊ w` exactly if `H` is unramified there
and `t` is trivial on inertia. -/
theorem isGoodPlace_ofTorus_iff (hG : Function.Surjective (algebraMap F G.obj)) [Nontrivial V]
    {t : torusParameters k D'} {v : Place k F} :
    IsGoodPlace (.ofTorus Gd Hd t) π v ↔ IsUnramifiedAt D' v ∧ ∀ w, IsInertiaElement v w → t.1 w = 1 := by
  refine ⟨fun hv ↦ ⟨hv.target, fun w hw ↦ (LHom.ofTorus_apply_inr_eq_inr_iff t w).1 (hv.lHom w hw)⟩, fun hv ↦
    ⟨IsUnramifiedAt.of_algebraMap_surjective D hG v, hv.1, fun w hw ↦
      (LHom.ofTorus_apply_inr_eq_inr_iff t w).2 (hv.2 w hw), ?_⟩⟩
  -- at every place the trivial group has a hyperspecial subgroup, which acts trivially
  exact ((goodPlaces_eq_univ_of_trivial_groups hG hG (LHom.id Gd) π).ge (Set.mem_univ v)).exists_fixed

/-- For the trivial group `G`, a place is good for the twist of the L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w` by a central
parameter `t` exactly if `H` is unramified there and `t` is trivial on inertia. Here `c` is the character
`w ↦ |w| ^ (1/2)` of the Weil group or its inverse, which is trivial on inertia. -/
theorem isGoodPlace_ofSumPositiveRoots_twist_iff (hG : Function.Surjective (algebraMap F G.obj)) [Nontrivial V]
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) {t : centralParameters k D'} {v : Place k F} :
    IsGoodPlace ((LHom.ofSumPositiveRoots Gd Hd c).twist t) π v ↔
      IsUnramifiedAt D' v ∧ ∀ w, IsInertiaElement v w → t.1 w = 1 := by
  rw [LHom.ofSumPositiveRoots, LHom.ofTorus_twist, isGoodPlace_ofTorus_iff hG]
  refine and_congr_right fun _ ↦ forall₂_congr fun w hw ↦ ?_
  simp [apply_eq_one_of_isInertiaElement hc hw]

/-- For the trivial group `G`, a place is good for the L-homomorphism `x ↦ 2ρ(c(w)) ⋊ w` exactly if `H` is unramified
there. Here `c` is the character `w ↦ |w| ^ (1/2)` of the Weil group or its inverse, which is trivial on inertia. -/
theorem isGoodPlace_ofSumPositiveRoots_iff (hG : Function.Surjective (algebraMap F G.obj)) [Nontrivial V]
    (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) {v : Place k F} :
    IsGoodPlace (.ofSumPositiveRoots Gd Hd c) π v ↔ IsUnramifiedAt D' v := by
  refine (isGoodPlace_ofTorus_iff hG).trans (and_iff_left fun w hw ↦ ?_)
  rw [coe_cocharacterParameter_apply, apply_eq_one_of_isInertiaElement hc hw, map_one]

/-- A nonzero representation of the trivial group has a Satake parameter at every place. -/
private theorem exists_isSatakeParameterAt (hG : Function.Surjective (algebraMap F G.obj)) [Nontrivial V]
    {v : Place k F} (Φ : GeometricFrobenius v) : ∃ x, IsSatakeParameterAt Gd π Φ x :=
  ⟨inr Φ.element, (isSatakeParameterAt_iff_of_trivial_group hG π Φ).2 rfl⟩

/-- **The trivial representation of `H(𝔸)` is a functorial lift from the trivial group.** The L-homomorphism is
`x ↦ 2ρ(c(w)) ⋊ w`, where `w` is the image of `x` in the Weil group, `2ρ` is the sum of the positive roots of `H`, and
`c` is the character `w ↦ |w| ^ (1/2)` of the Weil group or its inverse. The good places are the places where `H` is
unramified (`isGoodPlace_ofSumPositiveRoots_iff`). -/
theorem isFunctorialLift_trivialRepresentation_of_trivial_group (hG : Function.Surjective (algebraMap F G.obj))
    [Nontrivial V] (P : PinnedForm k H) (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹) :
    IsFunctorialLift P (.ofSumPositiveRoots Gd Hd c) π (Representation.trivial ℂ (Points H (Adele k F)) ℂ) :=
  isFunctorialLift_iff_isLiftOn.2 (isLiftOn_trivialRepresentation P hc (fun _ hv ↦ hv.target)
    fun _ _ Φ ↦ exists_isSatakeParameterAt hG Φ)

/-- **The characters `ω ∘ χ` of `H(𝔸)` are functorial lifts from the trivial group.** Let `χ` be a character of `H` over
`F`, and let `c'` be a continuous character of the Weil group, which belongs to a character `ω` of the idele class
group. Then the representation of `H(𝔸)` through `ω ∘ χ` is a functorial lift along `x ↦ χ^∨(c'(w)) 2ρ(c(w)) ⋊ w`, for
the character `c(w) = |w| ^ (1/2)` of the Weil group or its inverse. The good places are the places where `H` is
unramified and `χ^∨ ∘ c'` is trivial on inertia (`isGoodPlace_ofSumPositiveRoots_twist_iff`). -/
theorem isFunctorialLift_automorphicCharacter_of_trivial_group (hG : Function.Surjective (algebraMap F G.obj))
    [Nontrivial V] (P : PinnedForm k H) (hc : c = WeilGroup.sqrtNorm k F ∨ c = (WeilGroup.sqrtNorm k F)⁻¹)
    (χ : Additive (GroupLike F H.obj)) (c' : WeilGroup k F →ₜ* ℂˣ) :
    IsFunctorialLift P ((LHom.ofSumPositiveRoots Gd Hd c).twist (characterParameter D' χ c')) π
      (Representation.ofLinearCharacter (automorphicCharacter χ c')) :=
  isFunctorialLift_iff_isLiftOn.2 (isLiftOn_automorphicCharacter P hc χ (fun _ ↦ apply_eq_one_of_isGoodPlace hc)
    (fun _ hv ↦ hv.target) fun _ _ Φ ↦ exists_isSatakeParameterAt hG Φ)

end Functoriality
