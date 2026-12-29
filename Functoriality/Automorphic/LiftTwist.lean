/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.NormCharacter
public import Functoriality.LiftOn
public import Functoriality.Local.SatakeTwist
import Functoriality.Group.Density
import Functoriality.Group.StandardSubgroup.Compact
import Functoriality.Ramification
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# Functorial lifts of twists

Let `r` be an L-homomorphism from the L-group of `G` to the L-group of `H`, and let `π'` be a lift of the representation
`π` of `G(𝔸)` along `r`. This file shows that twists of `π` or `π'` by characters correspond to twists of `r`, and it
uses this to normalize the central character of `π` in the main theorem.

## Characters of `G(𝔸)` and central parameters

A character `χ` of `G` over `F` and a character `c` of the Weil group give two objects:

* a character of `G(𝔸)` that is trivial on `G(F)`, namely `automorphicCharacter χ c = ω ∘ χ`, where the character `ω` of
  the ideles belongs to `c` by class field theory (`ideleCharacter`);
* a central parameter, namely `characterParameter D χ c`, by which one can twist L-homomorphisms (`LHom.twist`, see
  `Functoriality.Dual.CentralTwist`).

The relation `IsUnramifiedWithParameterOn η t S` between a character `η` of `G(𝔸)` and a central parameter `t` says that
at every place in the set `S` the component of `η` is unramified, and that its parameter is the value of `t` at the
geometric Frobenius elements. It holds for the two objects above if `c` is trivial on inertia at the places in `S`
(`isUnramifiedWithParameterOn_automorphicCharacter`), and it is compatible with products. So it also holds for the norm
characters `∏ⱼ |χⱼ| ^ sⱼ` and their parameters, at all places (`isUnramifiedWithParameterOn_normCharacterHom`). The
theorems about lifts are stated for this relation, because there are other examples. The character `ω ∘ det` of
`PGL₂(𝔸)`, for a character `ω` with `ω ^ 2 = 1`, does not come from a character of `PGL₂` over `F`. For a split torus
the two objects are computed in `Functoriality.Examples.SplitTorusTwist`.

## Main results

* `isLiftOn_twist_iff`, twists on the side of the target: let `η` be a smooth character of `H(𝔸)` that is trivial on
  `H(F)`, unramified on `S` with the central parameter `t`, and trivial on the standard subgroups at the places in `S`.
  Then the twist of `π'` by `η` is a lift of `π` on `S` along `r.twist t` exactly when `π'` is a lift of `π` on `S`
  along `r`.
* `isLiftOn_charTwist_iff`, twists on the side of the source: let `η` be a character of `G(𝔸)` that is unramified on `S`
  with the central parameter `t`. Then the lifts on `S` along `r` of the twist of `π` by `η` are the lifts of `π` on `S`
  along the map `x ↦ r(t(w) x)`, where `w` is the image of `x` in the Weil group. This map is the composite
  `r.comp ((LHom.id Gd).twist t)`.
* `isFunctorialLift_twist_iff`, `isFunctorialLift_charTwist_iff`: the same for functorial lifts, if `t` is trivial on
  inertia at all places at which the group is unramified (the group `H` for twists on the side of the target, the group
  `G` for twists on the side of the source). For the objects of `χ` and `c` see
  `isFunctorialLift_twist_characterParameter_iff` and `isFunctorialLift_charTwist_automorphicCharacter_iff`, and for
  norm characters see `isFunctorialLift_twist_normParameterHom_iff` and
  `isFunctorialLift_charTwist_normCharacterHom_iff`. So the main theorem for `r` is equivalent to the main theorem for
  the twists of `r` by norm parameters on both sides (`hasFunctorialLift_twist_normParameterHom_iff`,
  `forall_hasFunctorialLift_comp_twist_id_iff`).
* `IsAutomorphic.hasFunctorialLift_of_forall_apply_eq_one`, normalization of the central character: let `Ξ` be a
  subgroup of the centre of `G(𝔸)` on which the degree map is injective. If the automorphic representations on which `Ξ`
  acts trivially have functorial lifts along the twists of `r` on the side of the source by norm parameters, then all
  automorphic representations have functorial lifts along `r`. The main theorem is about all L-homomorphisms, so in its
  proof one may assume that `Ξ` acts trivially on `π`. The variant for cuspidal representations is
  `IsCuspidal.hasFunctorialLift_of_forall_apply_eq_one`.

## Characters that are ramified at some places

The results for functorial lifts do not extend to a central parameter `t` that is ramified at a place `v` at which the
groups are unramified, because then `r` and `r.twist t` can have different good places. If `r` and `t` are ramified at
`v` and `r.twist t` is not, then `v` can be good for `r.twist t`, and a functorial lift along `r.twist t` has a
prescribed Satake parameter at `v`. But a functorial lift along `r` satisfies no condition at `v`. For such `t` there
are only the results for lifts on a set `S` of places at which the character is unramified.

## Twists in [Liu]

* In Theorem 3.3 an automorphic representation is a constituent of a representation that is induced from a Levi subgroup
  `M`. The inducing representation is the twist of a cuspidal representation `σ` of `M(𝔸)` by a norm character, and a
  lattice in the centre acts trivially on `σ`. By `isFunctorialLift_charTwist_normCharacterHom_iff` for the group `M`,
  the lifts of the inducing representation are the lifts of `σ` along another L-homomorphism. The proof of Theorem 6.3
  starts with this reduction (page 111).
* Later in the proof of Theorem 6.3 a cuspidal representation of a Levi subgroup `M'` of `H` is twisted by a norm
  character, so that its Satake parameters are multiplied by the values of a norm parameter (page 113). This is the
  situation of `isFunctorialLift_twist_normParameterHom_iff` for `M'` in the place of `H`.

## References

* [Liu] J. Liu, preprint 2612.0205, Theorem 3.3 (pages 13, 14) and Theorem 6.3 (pages 109–115).
-/

@[expose] public section

open Representation TauCeti SemidirectProduct
open scoped PlaceCompletionExtension TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {S T : Set (Place k F)} {v : Place k F}

/-! ### Characters of `G(𝔸)` from class field theory -/

/-- The **automorphic character** `ω ∘ χ` of `G(𝔸)` for a character `χ` of `G` over `F` and a continuous character `c`
of the Weil group. Here `ω` is the character of the ideles that belongs to `c` by class field theory. The character
`ω ∘ χ` is smooth and trivial on `G(F)`, so the one-dimensional representation through it is automorphic
(`isAutomorphic_ofLinearCharacter`). -/
noncomputable def automorphicCharacter (χ : Additive (GroupLike F G.obj)) :
    (WeilGroup k F →ₜ* ℂˣ) →* (Points G (Adele k F) →* ℂˣ) where
  toFun c := (ideleCharacter c).toMonoidHom.comp (χ.toMul.characterValue (Adele k F))
  map_one' := by ext; simp
  map_mul' c c' := by ext; simp

/-- The values of the automorphic character of `χ` and `c`. -/
theorem automorphicCharacter_apply (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ)
    (g : Points G (Adele k F)) :
    automorphicCharacter χ c g = ideleCharacter c (χ.toMul.characterValue (Adele k F) g) :=
  rfl

/-- Automorphic characters are multiplicative in the character of `G`. -/
theorem automorphicCharacter_add (χ χ' : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) :
    automorphicCharacter (χ + χ') c = automorphicCharacter χ c * automorphicCharacter χ' c := by
  ext g
  simp [automorphicCharacter_apply]

/-- **Automorphic characters are trivial on the rational points**, by the reciprocity law. -/
theorem automorphicCharacter_rational (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) (γ : Points G F) :
    automorphicCharacter χ c (Points.rational k G γ) = 1 := by
  rw [automorphicCharacter_apply]
  exact (congrArg _ (χ.toMul.characterValue_mapValue _ γ)).trans (ideleCharacter_rational c _)

/-- **Automorphic characters are smooth.** -/
theorem isSmoothCharacter_automorphicCharacter (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) :
    IsSmoothCharacter (automorphicCharacter χ c) :=
  isSmoothCharacter_iff.2 <|
    ((ideleCharacter c).isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)).preimage
      (GroupLike.continuous_characterValue _)

/-- The value of a character of `G` at a point that is supported at `v`. -/
private theorem characterValue_ofLocal (χ : GroupLike F G.obj) (g : Points G v.Completion) :
    χ.characterValue (Adele k F) (Points.ofLocal G v g) = Idele.ofLocal v (χ.characterValue v.Completion g) := by
  have h (u : Place k F) (x : Points G (Adele k F)) :
      Idele.toLocal u (χ.characterValue (Adele k F) x) = χ.characterValue u.Completion (Points.toLocal G u x) :=
    (χ.characterValue_mapValue (Adele.eval u) x).symm
  refine Idele.ext_toLocal fun u ↦ ?_
  rcases eq_or_ne u v with rfl | hu
  · rw [h, Points.toLocal_ofLocal_same, Idele.toLocal_ofLocal_same]
  · rw [h, Points.toLocal_ofLocal_of_ne G hu, map_one, Idele.toLocal_ofLocal_of_ne hu]

/-- The local components of an automorphic character. -/
@[simp]
theorem automorphicCharacter_ofLocal (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ)
    (g : Points G v.Completion) :
    automorphicCharacter χ c (Points.ofLocal G v g) = ideleCharacterAt v c (χ.toMul.characterValue v.Completion g) := by
  rw [automorphicCharacter_apply, characterValue_ofLocal, ideleCharacter_ofLocal]

/-- The component at `v` of an automorphic character, as a composite. -/
private theorem automorphicCharacter_comp_ofLocal (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) :
    (automorphicCharacter χ c).comp (Points.ofLocal G v) =
      (ideleCharacterAt v c).toMonoidHom.comp (χ.toMul.characterValue v.Completion) :=
  MonoidHom.ext fun g ↦ automorphicCharacter_ofLocal χ c g

/-- If `c` is trivial on inertia at `v`, then the component at `v` of the automorphic character of `χ` and `c` is
trivial on all compact subgroups of `G(F_v)`. -/
theorem isUnramifiedCharacter_automorphicCharacter (χ : Additive (GroupLike F G.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ w, IsInertiaElement v w → c w = 1) :
    IsUnramifiedCharacter ((automorphicCharacter χ c).comp (Points.ofLocal G v)) := by
  obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
  rw [automorphicCharacter_comp_ofLocal]
  exact isUnramifiedCharacter_comp_characterValue χ (ideleCharacterAt_eq_zpow hc Φ)

/-- The automorphic character of `χ` and the norm character `w ↦ |w| ^ s` of the Weil group is the norm character
`|χ| ^ s` of `G(𝔸)`. -/
theorem automorphicCharacter_normCharacter (χ : Additive (GroupLike F G.obj)) (s : ℂ) :
    automorphicCharacter χ (WeilGroup.normCharacter k F s) = normCharacter k χ.toMul s := by
  ext g
  rw [automorphicCharacter_apply, WeilGroup.normCharacter, ideleCharacter_degreeCharacter,
    coe_normCharacter_apply_eq_zpow]
  simp [Complex.cpow_neg]

/-! ### Characters of `G(𝔸)` with a central parameter -/

/-- The character `η` of `G(𝔸)` is **unramified on the set `S` of places with the central parameter `t`**: at each place
`v ∈ S` its component at `v` is an unramified character of `G(F_v)` in the sense of `IsUnramifiedWithParameter`, and the
parameter of this character is the value of `t` at every geometric Frobenius element at `v`. -/
def IsUnramifiedWithParameterOn (η : Points G (Adele k F) →* ℂˣ) (t : centralParameters k D) (S : Set (Place k F)) :
    Prop :=
  ∀ v ∈ S, ∀ Φ : GeometricFrobenius v,
    IsUnramifiedWithParameter D Φ.embedding (η.comp (Points.ofLocal G v)) (t.1 Φ.element)

namespace IsUnramifiedWithParameterOn

variable {η η' : Points G (Adele k F) →* ℂˣ} {t t' : centralParameters k D}

/-- The trivial character has the trivial parameter. -/
protected theorem one : IsUnramifiedWithParameterOn (D := D) (1 : Points G (Adele k F) →* ℂˣ) 1 S :=
  fun _ _ _ ↦ .one

/-- Parameters are multiplicative. -/
protected theorem mul (h : IsUnramifiedWithParameterOn η t S) (h' : IsUnramifiedWithParameterOn η' t' S) :
    IsUnramifiedWithParameterOn (η * η') (t * t') S :=
  fun v hv Φ ↦ (h v hv Φ).mul (h' v hv Φ)

/-- The inverse of the character has the inverse parameter. -/
protected theorem inv (h : IsUnramifiedWithParameterOn η t S) : IsUnramifiedWithParameterOn η⁻¹ t⁻¹ S :=
  fun v hv Φ ↦ (h v hv Φ).inv

/-- The relation on a set of places gives the relation on each subset. -/
theorem mono (h : IsUnramifiedWithParameterOn η t T) (hST : S ⊆ T) : IsUnramifiedWithParameterOn η t S :=
  fun v hv ↦ h v (hST hv)

/-- The character is trivial on the hyperspecial subgroups at the places in `S`. -/
theorem apply_eq_one (h : IsUnramifiedWithParameterOn η t S) (hv : v ∈ S) {K : Subgroup (Points G v.Completion)}
    (hK : IsHyperspecial G v K) {g : Points G v.Completion} (hg : g ∈ K) : η (Points.ofLocal G v g) = 1 :=
  let ⟨Φ⟩ := nonempty_geometricFrobenius v
  (h v hv Φ).apply_eq_one K hK g hg

end IsUnramifiedWithParameterOn

/-- **The parameter of an automorphic character.** If `c` is trivial on inertia at the places in `S`, then the
automorphic character of `χ` and `c` is unramified on `S`, and its parameter is the central parameter of `χ` and `c`. -/
theorem isUnramifiedWithParameterOn_automorphicCharacter (χ : Additive (GroupLike F G.obj))
    {c : WeilGroup k F →ₜ* ℂˣ} (hc : ∀ v ∈ S, ∀ w, IsInertiaElement v w → c w = 1) :
    IsUnramifiedWithParameterOn (automorphicCharacter χ c) (characterParameter D χ c) S := fun v hv Φ ↦ by
  rw [automorphicCharacter_comp_ofLocal]
  exact isUnramifiedWithParameter_ideleCharacterAt χ (hc v hv) Φ

/-- **The parameters of norm characters**: for `l ∈ ℂ ⊗ X^*(G)_F` the norm character `normCharacterHom k G l` is
unramified at all places, and its parameter is `normParameterHom k D l`. -/
theorem isUnramifiedWithParameterOn_normCharacterHom (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) :
    IsUnramifiedWithParameterOn (normCharacterHom k G l).toMul (normParameterHom k D l).toMul S := by
  induction l using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [normCharacterHom_tmul, normParameterHom_tmul, toMul_ofMul, toMul_ofMul, ← automorphicCharacter_normCharacter]
    refine isUnramifiedWithParameterOn_automorphicCharacter χ fun v _ w hw ↦ Units.ext ?_
    simp [WeilGroup.coe_normCharacter_apply, hw.degree_eq_one]
  | add l l' h h' =>
    rw [map_add (normCharacterHom k G), map_add (normParameterHom k D), toMul_add, toMul_add]
    exact h.mul h'

/-! ### Local components of twists -/

section Local

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Points G (Adele k F)) V} {σ : Representation ℂ (Points G v.Completion) W}
  {η : Points G (Adele k F) →* ℂˣ} {Φ : GeometricFrobenius v} {x : Gd.LGroup k} {τ : Multiplicative Y →* ℂˣ}

/-- If `σ` is a local component of `π` at `v`, then the twist of `σ` by the component of `η` is a local component of the
twist of `π` by `η`. -/
theorem IsLocalComponent.charTwist (h : IsLocalComponent π v σ)
    (hη : IsSmoothCharacter (η.comp (Points.ofLocal G v))) :
    IsLocalComponent (charTwist η π) v (charTwist (η.comp (Points.ofLocal G v)) σ) := by
  have := h.irreducible
  have := h.smooth
  obtain ⟨f, hf⟩ := h.exists_ne_zero
  refine ⟨inferInstance, hη.isSmooth_charTwist σ, ?_⟩
  rw [charTwist_comp]
  exact ⟨IntertwiningMap.charTwistLinearEquiv _ f, by simpa using hf⟩

/-- If `x` is a Satake parameter of `π` at `v`, then its product with the parameter `τ` of the component of `η` is a
Satake parameter of the twist of `π` by `η`. -/
theorem IsSatakeParameterAt.charTwist (hx : IsSatakeParameterAt Gd π Φ x)
    (hη : IsUnramifiedWithParameter D Φ.embedding (η.comp (Points.ofLocal G v)) τ)
    (hτ : ∀ i ∈ D.base.support, τ (.ofAdd (D.rootDatum.coroot i)) = 1) :
    IsSatakeParameterAt Gd (Representation.charTwist η π) Φ (inl (Gd.torusPoint τ) * x) := by
  obtain ⟨W, _, _, σ, hσ, hx⟩ := hx
  obtain ⟨K, hK, -⟩ := hx.exists_fixed
  exact ⟨W, _, _, _, hσ.charTwist (hη.isSmoothCharacter hK), hx.charTwist hη hτ⟩

/-- The Satake parameters of the twist of `π` by `η` at `v` are the products of the parameter of the component of `η`
and the Satake parameters of `π`. -/
theorem isSatakeParameterAt_charTwist_iff
    (hη : IsUnramifiedWithParameter D Φ.embedding (η.comp (Points.ofLocal G v)) τ)
    (hτ : ∀ i ∈ D.base.support, τ (.ofAdd (D.rootDatum.coroot i)) = 1) :
    IsSatakeParameterAt Gd (Representation.charTwist η π) Φ (inl (Gd.torusPoint τ) * x) ↔
      IsSatakeParameterAt Gd π Φ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.charTwist hη hτ⟩
  have h' := h.charTwist (η := η⁻¹) (τ := τ⁻¹) hη.inv fun i hi ↦ inv_eq_one.2 (hτ i hi)
  have h₀ : Gd.torusPoint τ⁻¹ * Gd.torusPoint τ = 1 := by
    rw [← map_mul]
    exact (congrArg Gd.torusPoint (inv_mul_cancel τ)).trans (map_one _)
  rwa [charTwist_inv_charTwist, ← mul_assoc, ← map_mul, h₀, map_one, one_mul] at h'

/-- A Satake parameter over the geometric Frobenius `Φ` has the component `Φ` in the Weil group. -/
theorem IsSatakeParameterAt.right_eq (hx : IsSatakeParameterAt Gd π Φ x) : x.right = Φ.element :=
  let ⟨_, _, _, _, _, h⟩ := hx
  h.right_eq

end Local

/-! ### Fixed vectors of twists -/

/-- Let `η` be a smooth character of `H(𝔸)` that is trivial on the standard subgroups at the places in `S`. Then it is
trivial on the level subgroup, which is the product of these standard subgroups. -/
theorem PinnedForm.apply_eq_one_of_mem_level (P : PinnedForm k H) {η : Points H (Adele k F) →* ℂˣ}
    (hη : IsSmoothCharacter η) (hP : ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1)
    {g : Points H (Adele k F)} (hg : g ∈ P.level S) : η g = 1 := by
  -- the kernel of `η` is open, so it is closed, and it contains the standard subgroups
  refine Points.mem_of_forall_ofLocal_toLocal_mem (N := η.ker)
    (Subgroup.isClosed_of_isOpen _ (isSmoothCharacter_iff.1 hη)) fun v ↦ ?_
  by_cases hv : v ∈ S
  · exact hP v hv _ (hg.1 v hv)
  · rw [hg.2 v hv, map_one]
    exact one_mem _

/-! ### Lifts of twists -/

section Lifts

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {P : PinnedForm k H} {r : LHom k Gd Hd}

section Target

variable {η : Points H (Adele k F) →* ℂˣ} {t : centralParameters k D'}

/-- **Twists on the side of the target, for the Satake parameters.** Let the character `η` of `H(𝔸)` be unramified on
`S` with the central parameter `t`. If `r` takes the Satake parameters of `π` to those of `π'` at the places in `S`,
then the twist of `r` by `t` takes them to those of the twist of `π'` by `η`. -/
theorem MapsParameters.twist (h : MapsParameters Gd Hd r.toMonoidHom π π' S) (hS : IsUnramifiedWithParameterOn η t S) :
    MapsParameters Gd Hd (r.twist t).toMonoidHom π (charTwist η π') S where
  exists_parameter := h.exists_parameter
  map_parameter v hv Φ x hx := by
    rw [LHom.twist_apply, hx.right_eq]
    exact (h.map_parameter v hv Φ x hx).charTwist (hS v hv Φ) fun i _ ↦ centralParameters.apply_coroot t _ i

/-- **Twists on the side of the target.** Let `η` be a smooth character of `H(𝔸)` that is trivial on `H(F)`. Let it be
unramified on `S` with the central parameter `t`, and let it be trivial on the standard subgroups at the places in `S`.
The last condition follows from the others if the standard subgroups are hyperspecial
(`IsUnramifiedWithParameterOn.apply_eq_one`). If `π'` is a lift of `π` along `r` on `S`, then the twist of `π'` by `η`
is a lift of `π` along the twist of `r` by `t` on `S`. -/
theorem IsLiftOn.twist (h : IsLiftOn P r π π' S) (hη : IsSmoothCharacter η)
    (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1) (hS : IsUnramifiedWithParameterOn η t S)
    (hP : ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1) :
    IsLiftOn P (r.twist t) π (charTwist η π') S where
  toMapsParameters := h.toMapsParameters.twist hS
  isAutomorphic := h.isAutomorphic.charTwist hη hηF
  isAdmissible := isAdmissible_charTwist h.isAdmissible hη
  exists_fixed := by
    obtain ⟨x, hx, hfix⟩ := h.exists_fixed
    refine ⟨x, hx, fun g hg ↦ ?_⟩
    rw [charTwist_apply_apply, hfix g hg, P.apply_eq_one_of_mem_level hη hP hg, Units.val_one, one_smul]

/-- Under the conditions of `IsLiftOn.twist`, the twist of `π'` by `η` is a lift of `π` along the twist of `r` by `t`
exactly when `π'` is a lift of `π` along `r`. -/
theorem isLiftOn_twist_iff (hη : IsSmoothCharacter η) (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1)
    (hS : IsUnramifiedWithParameterOn η t S)
    (hP : ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1) :
    IsLiftOn P (r.twist t) π (charTwist η π') S ↔ IsLiftOn P r π π' S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.twist hη hηF hS hP⟩
  simpa using h.twist hη.inv (fun γ ↦ by simp [hηF]) hS.inv fun v hv g hg ↦ by simp [hP v hv g hg]

/-- Under the conditions of `IsLiftOn.twist`, the representation `π` has a lift along the twist of `r` by `t` exactly
when it has a lift along `r`. -/
theorem hasLiftOn_twist_iff (hη : IsSmoothCharacter η) (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1)
    (hS : IsUnramifiedWithParameterOn η t S)
    (hP : ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1) :
    HasLiftOn P (r.twist t) π S ↔ HasLiftOn P r π S := by
  refine ⟨fun ⟨V', _, _, π', h⟩ ↦ ⟨V', _, _, charTwist η⁻¹ π', (isLiftOn_twist_iff hη hηF hS hP).1 ?_⟩,
    fun ⟨V', _, _, π', h⟩ ↦ ⟨V', _, _, charTwist η π', h.twist hη hηF hS hP⟩⟩
  simpa using h

end Target

section Source

variable {η : Points G (Adele k F) →* ℂˣ} {t : centralParameters k D}

/-- One direction of `mapsParameters_charTwist_iff`. -/
private theorem MapsParameters.of_charTwist (h : MapsParameters Gd Hd r.toMonoidHom (charTwist η π) π' S)
    (hS : IsUnramifiedWithParameterOn η t S) :
    MapsParameters Gd Hd (r.comp ((LHom.id Gd).twist t)).toMonoidHom π π' S where
  exists_parameter v hv Φ := by
    obtain ⟨x, hx⟩ := h.exists_parameter v hv Φ
    have h' := hx.charTwist (hS.inv v hv Φ) fun i _ ↦ centralParameters.apply_coroot t⁻¹ _ i
    rw [charTwist_inv_charTwist] at h'
    exact ⟨_, h'⟩
  map_parameter v hv Φ x hx := by
    rw [LHom.comp_twist_id_apply, hx.right_eq]
    exact h.map_parameter v hv Φ _ (hx.charTwist (hS v hv Φ) fun i _ ↦ centralParameters.apply_coroot t _ i)

/-- **Twists on the side of the source, for the Satake parameters.** Let the character `η` of `G(𝔸)` be unramified on
`S` with the central parameter `t`. Then `r` takes the Satake parameters of the twist of `π` by `η` to those of `π'` at
the places in `S` exactly when the composite of `r` and the twist of the identity by `t`, that is, the map
`(g, w) ↦ r (t(w) g, w)`, takes the Satake parameters of `π` to those of `π'`. -/
theorem mapsParameters_charTwist_iff (hS : IsUnramifiedWithParameterOn η t S) :
    MapsParameters Gd Hd r.toMonoidHom (charTwist η π) π' S ↔
      MapsParameters Gd Hd (r.comp ((LHom.id Gd).twist t)).toMonoidHom π π' S := by
  refine ⟨fun h ↦ h.of_charTwist hS, fun h ↦ ?_⟩
  -- `π` is the twist by `η⁻¹` of the twist by `η`
  rw [← charTwist_inv_charTwist η π] at h
  have h' := h.of_charTwist hS.inv
  rwa [LHom.comp_twist_id_comp_twist_id, mul_inv_cancel, LHom.comp_twist_id_one] at h'

/-- **Twists on the side of the source.** Let the character `η` of `G(𝔸)` be unramified on `S` with the central
parameter `t`. The lifts along `r` on `S` of the twist of `π` by `η` are the lifts of `π` along the composite of `r` and
the twist of the identity by `t`, that is, along the map `(g, w) ↦ r (t(w) g, w)`. -/
theorem isLiftOn_charTwist_iff (hS : IsUnramifiedWithParameterOn η t S) :
    IsLiftOn P r (charTwist η π) π' S ↔ IsLiftOn P (r.comp ((LHom.id Gd).twist t)) π π' S :=
  ⟨fun h ↦ ⟨(mapsParameters_charTwist_iff hS).1 h.toMapsParameters, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩,
    fun h ↦ ⟨(mapsParameters_charTwist_iff hS).2 h.toMapsParameters, h.isAutomorphic, h.isAdmissible, h.exists_fixed⟩⟩

/-- The twist of `π` by `η` has a lift along `r` on `S` exactly when `π` has a lift on `S` along the composite of `r`
and the twist of the identity by `t`. -/
theorem hasLiftOn_charTwist_iff (hS : IsUnramifiedWithParameterOn η t S) :
    HasLiftOn P r (charTwist η π) S ↔ HasLiftOn P (r.comp ((LHom.id Gd).twist t)) π S := by
  simp only [HasLiftOn, isLiftOn_charTwist_iff hS]

end Source

/-! ### Twists by a character of the group and a character of the Weil group -/

/-- **Twists on the side of the target by `χ` and `c`.** Let `χ` be a character of `H` over `F`, and let `c` be a
character of the Weil group that is trivial on inertia at the places in `S`. Then the twist of `π'` by the automorphic
character of `χ` and `c` is a lift of `π` on `S` along the twist of `r` by the central parameter of `χ` and `c` exactly
when `π'` is a lift of `π` on `S` along `r`. At the places outside `S` the character `c` may be ramified. -/
theorem isLiftOn_twist_characterParameter_iff (χ : Additive (GroupLike F H.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v ∈ S, ∀ w, IsInertiaElement v w → c w = 1) :
    IsLiftOn P (r.twist (characterParameter D' χ c)) π (charTwist (automorphicCharacter χ c) π') S ↔
      IsLiftOn P r π π' S :=
  isLiftOn_twist_iff (isSmoothCharacter_automorphicCharacter χ c) (automorphicCharacter_rational χ c)
    (isUnramifiedWithParameterOn_automorphicCharacter χ hc)
    fun v hv ↦ isUnramifiedCharacter_automorphicCharacter χ (hc v hv) _ (P.isCompact_standardSubgroup v)

/-- **Twists on the side of the source by `χ` and `c`.** Let `χ` be a character of `G` over `F`, and let `c` be a
character of the Weil group that is trivial on inertia at the places in `S`. The lifts along `r` on `S` of the twist of
`π` by the automorphic character of `χ` and `c` are the lifts of `π` along the composite of `r` and the twist of the
identity by the central parameter of `χ` and `c`. -/
theorem isLiftOn_charTwist_automorphicCharacter_iff (χ : Additive (GroupLike F G.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v ∈ S, ∀ w, IsInertiaElement v w → c w = 1) :
    IsLiftOn P r (charTwist (automorphicCharacter χ c) π) π' S ↔
      IsLiftOn P (r.comp ((LHom.id Gd).twist (characterParameter D χ c))) π π' S :=
  isLiftOn_charTwist_iff (isUnramifiedWithParameterOn_automorphicCharacter χ hc)

/-! ### Good places of twists -/

/-- If the central parameter `t` is trivial on inertia at `v`, then `v` is good for the twist of `r` by `t` exactly when
it is good for `r`. -/
theorem isGoodPlace_twist_iff {t : centralParameters k D'} (ht : ∀ w, IsInertiaElement v w → t.1 w = 1) :
    IsGoodPlace (r.twist t) π v ↔ IsGoodPlace r π v := by
  have h (w) (hw : IsInertiaElement v w) : (r.twist t).toMonoidHom (inr w) = r.toMonoidHom (inr w) := by
    rw [LHom.twist_apply, right_inr, ht w hw, map_one, map_one, one_mul]
  exact ⟨fun hv ↦ ⟨hv.1, hv.2, fun w hw ↦ (h w hw).symm.trans (hv.3 w hw), hv.4⟩,
    fun hv ↦ ⟨hv.1, hv.2, fun w hw ↦ (h w hw).trans (hv.3 w hw), hv.4⟩⟩

/-- If the central parameter `t` is trivial on inertia at `v`, then `v` is good for the composite of `r` and the twist
of the identity by `t` exactly when it is good for `r`. -/
theorem isGoodPlace_comp_twist_id_iff {t : centralParameters k D} (ht : ∀ w, IsInertiaElement v w → t.1 w = 1) :
    IsGoodPlace (r.comp ((LHom.id Gd).twist t)) π v ↔ IsGoodPlace r π v := by
  have h (w) (hw : IsInertiaElement v w) :
      (r.comp ((LHom.id Gd).twist t)).toMonoidHom (inr w) = r.toMonoidHom (inr w) := by
    rw [LHom.comp_twist_id_apply, right_inr, ht w hw, map_one, map_one, one_mul]
  exact ⟨fun hv ↦ ⟨hv.1, hv.2, fun w hw ↦ (h w hw).symm.trans (hv.3 w hw), hv.4⟩,
    fun hv ↦ ⟨hv.1, hv.2, fun w hw ↦ (h w hw).trans (hv.3 w hw), hv.4⟩⟩

/-- If `η` is trivial on the hyperspecial subgroups at `v`, then `v` is good for `r` and the twist of `π` by `η` exactly
when it is good for `r` and `π`. The two representations have the same vectors fixed by a hyperspecial subgroup. -/
theorem isGoodPlace_charTwist_iff {η : Points G (Adele k F) →* ℂˣ}
    (hη : ∀ K, IsHyperspecial G v K → ∀ g ∈ K, η (Points.ofLocal G v g) = 1) :
    IsGoodPlace r (charTwist η π) v ↔ IsGoodPlace r π v := by
  have h (K) (hK : IsHyperspecial G v K) (x : V) (g) (hg : g ∈ K) :
      charTwist η π (Points.ofLocal G v g) x = π (Points.ofLocal G v g) x := by
    rw [charTwist_apply_apply, hη K hK g hg, Units.val_one, one_smul]
  refine ⟨fun hv ↦ ⟨hv.1, hv.2, hv.3, ?_⟩, fun hv ↦ ⟨hv.1, hv.2, hv.3, ?_⟩⟩
  · obtain ⟨K, hK, x, hx, hfix⟩ := hv.4
    exact ⟨K, hK, x, hx, fun g hg ↦ (h K hK x g hg).symm.trans (hfix g hg)⟩
  · obtain ⟨K, hK, x, hx, hfix⟩ := hv.4
    exact ⟨K, hK, x, hx, fun g hg ↦ (h K hK x g hg).trans (hfix g hg)⟩

/-- If the central parameter `t` is trivial on inertia at the places at which `H` is unramified, then the twist of `r`
by `t` has the same **good places** as `r`. -/
theorem goodPlaces_twist {t : centralParameters k D'}
    (ht : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    goodPlaces (r.twist t) π = goodPlaces r π :=
  Set.ext fun v ↦ ⟨fun hv ↦ (isGoodPlace_twist_iff (ht v hv.target)).1 hv,
    fun hv ↦ (isGoodPlace_twist_iff (ht v hv.target)).2 hv⟩

/-- If the central parameter `t` is trivial on inertia at the places at which `G` is unramified, then the composite of
`r` and the twist of the identity by `t` has the same **good places** as `r`. -/
theorem goodPlaces_comp_twist_id {t : centralParameters k D}
    (ht : ∀ v, IsUnramifiedAt D v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    goodPlaces (r.comp ((LHom.id Gd).twist t)) π = goodPlaces r π :=
  Set.ext fun v ↦ ⟨fun hv ↦ (isGoodPlace_comp_twist_id_iff (ht v hv.source)).1 hv,
    fun hv ↦ (isGoodPlace_comp_twist_id_iff (ht v hv.source)).2 hv⟩

/-- If the character `η` is trivial on the hyperspecial subgroups at the places at which `G` is unramified, then the
twist of `π` by `η` has the same **good places** as `π`. -/
theorem goodPlaces_charTwist {η : Points G (Adele k F) →* ℂˣ}
    (hη : ∀ v, IsUnramifiedAt D v → ∀ K, IsHyperspecial G v K → ∀ g ∈ K, η (Points.ofLocal G v g) = 1) :
    goodPlaces r (charTwist η π) = goodPlaces r π :=
  Set.ext fun v ↦ ⟨fun hv ↦ (isGoodPlace_charTwist_iff (hη v hv.source)).1 hv,
    fun hv ↦ (isGoodPlace_charTwist_iff (hη v hv.source)).2 hv⟩

/-! ### Functorial lifts of twists -/

section FunctorialLifts

section Target

variable {η : Points H (Adele k F) →* ℂˣ} {t : centralParameters k D'}

/-- **Functorial lifts and twists on the side of the target.** Let `η` be a smooth character of `H(𝔸)` that is trivial
on `H(F)`. At the good places of `r` and `π` let it be unramified with the central parameter `t` and trivial on the
standard subgroups, and let `t` be trivial on inertia at all places at which `H` is unramified. Then the twist of `π'`
by `η` is a functorial lift of `π` along the twist of `r` by `t` exactly when `π'` is a functorial lift of `π` along
`r`. -/
theorem isFunctorialLift_twist_iff (hη : IsSmoothCharacter η) (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1)
    (hS : IsUnramifiedWithParameterOn η t (goodPlaces r π))
    (hP : ∀ v ∈ goodPlaces r π, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1)
    (ht : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    IsFunctorialLift P (r.twist t) π (charTwist η π') ↔ IsFunctorialLift P r π π' := by
  rw [isFunctorialLift_iff_isLiftOn, isFunctorialLift_iff_isLiftOn, goodPlaces_twist ht,
    isLiftOn_twist_iff hη hηF hS hP]

/-- Under the conditions of `isFunctorialLift_twist_iff`, the representation `π` has a functorial lift along the twist
of `r` by `t` exactly when it has one along `r`. -/
theorem hasFunctorialLift_twist_iff (hη : IsSmoothCharacter η) (hηF : ∀ γ : Points H F, η (Points.rational k H γ) = 1)
    (hS : IsUnramifiedWithParameterOn η t (goodPlaces r π))
    (hP : ∀ v ∈ goodPlaces r π, ∀ g ∈ P.standardSubgroup v, η (Points.ofLocal H v g) = 1)
    (ht : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    HasFunctorialLift P (r.twist t) π ↔ HasFunctorialLift P r π := by
  rw [hasFunctorialLift_iff_hasLiftOn, hasFunctorialLift_iff_hasLiftOn, goodPlaces_twist ht,
    hasLiftOn_twist_iff hη hηF hS hP]

/-- **Functorial lifts and twists on the side of the target by `χ` and `c`.** Let `χ` be a character of `H` over `F`,
and let `c` be a character of the Weil group that is trivial on inertia at all places at which `H` is unramified. Then
the twist of `π'` by the automorphic character of `χ` and `c` is a functorial lift of `π` along the twist of `r` by the
central parameter of `χ` and `c` exactly when `π'` is a functorial lift of `π` along `r`. -/
theorem isFunctorialLift_twist_characterParameter_iff (χ : Additive (GroupLike F H.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → c w = 1) :
    IsFunctorialLift P (r.twist (characterParameter D' χ c)) π (charTwist (automorphicCharacter χ c) π') ↔
      IsFunctorialLift P r π π' :=
  isFunctorialLift_twist_iff (isSmoothCharacter_automorphicCharacter χ c) (automorphicCharacter_rational χ c)
    (isUnramifiedWithParameterOn_automorphicCharacter χ fun v hv ↦ hc v hv.target)
    (fun v hv ↦ isUnramifiedCharacter_automorphicCharacter χ (hc v hv.target) _ (P.isCompact_standardSubgroup v))
    fun v hv w hw ↦ by simp [hc v hv w hw]

/-- If the character `c` of the Weil group is trivial on inertia at all places at which `H` is unramified, then `π` has
a functorial lift along the twist of `r` by the central parameter of `χ` and `c` exactly when it has one along `r`. -/
theorem hasFunctorialLift_twist_characterParameter_iff (χ : Additive (GroupLike F H.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v, IsUnramifiedAt D' v → ∀ w, IsInertiaElement v w → c w = 1) :
    HasFunctorialLift P (r.twist (characterParameter D' χ c)) π ↔ HasFunctorialLift P r π :=
  hasFunctorialLift_twist_iff (isSmoothCharacter_automorphicCharacter χ c) (automorphicCharacter_rational χ c)
    (isUnramifiedWithParameterOn_automorphicCharacter χ fun v hv ↦ hc v hv.target)
    (fun v hv ↦ isUnramifiedCharacter_automorphicCharacter χ (hc v hv.target) _ (P.isCompact_standardSubgroup v))
    fun v hv w hw ↦ by simp [hc v hv w hw]

end Target

section Source

variable {η : Points G (Adele k F) →* ℂˣ} {t : centralParameters k D}

/-- **Functorial lifts and twists on the side of the source.** Let `η` be a character of `G(𝔸)` that is unramified with
the central parameter `t` at all places at which `G` is unramified, and let `t` be trivial on inertia at these places.
The functorial lifts along `r` of the twist of `π` by `η` are the functorial lifts of `π` along the composite of `r` and
the twist of the identity by `t`. -/
theorem isFunctorialLift_charTwist_iff (hS : IsUnramifiedWithParameterOn η t {v | IsUnramifiedAt D v})
    (ht : ∀ v, IsUnramifiedAt D v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    IsFunctorialLift P r (charTwist η π) π' ↔ IsFunctorialLift P (r.comp ((LHom.id Gd).twist t)) π π' := by
  rw [isFunctorialLift_iff_isLiftOn, isFunctorialLift_iff_isLiftOn, goodPlaces_comp_twist_id ht,
    goodPlaces_charTwist fun v hv K hK g hg ↦ hS.apply_eq_one hv hK hg,
    isLiftOn_charTwist_iff (S := goodPlaces r π) (hS.mono fun _ hv ↦ hv.source)]

/-- Under the conditions of `isFunctorialLift_charTwist_iff`, the twist of `π` by `η` has a functorial lift along `r`
exactly when `π` has one along the composite of `r` and the twist of the identity by `t`. -/
theorem hasFunctorialLift_charTwist_iff (hS : IsUnramifiedWithParameterOn η t {v | IsUnramifiedAt D v})
    (ht : ∀ v, IsUnramifiedAt D v → ∀ w, IsInertiaElement v w → t.1 w = 1) :
    HasFunctorialLift P r (charTwist η π) ↔ HasFunctorialLift P (r.comp ((LHom.id Gd).twist t)) π := by
  simp only [HasFunctorialLift, isFunctorialLift_charTwist_iff hS ht]

/-- **Functorial lifts and twists on the side of the source by `χ` and `c`.** Let `χ` be a character of `G` over `F`,
and let `c` be a character of the Weil group that is trivial on inertia at all places at which `G` is unramified. The
functorial lifts along `r` of the twist of `π` by the automorphic character of `χ` and `c` are the functorial lifts of
`π` along the composite of `r` and the twist of the identity by the central parameter of `χ` and `c`. -/
theorem isFunctorialLift_charTwist_automorphicCharacter_iff (χ : Additive (GroupLike F G.obj))
    {c : WeilGroup k F →ₜ* ℂˣ} (hc : ∀ v, IsUnramifiedAt D v → ∀ w, IsInertiaElement v w → c w = 1) :
    IsFunctorialLift P r (charTwist (automorphicCharacter χ c) π) π' ↔
      IsFunctorialLift P (r.comp ((LHom.id Gd).twist (characterParameter D χ c))) π π' :=
  isFunctorialLift_charTwist_iff (isUnramifiedWithParameterOn_automorphicCharacter χ hc)
    fun v hv w hw ↦ by simp [hc v hv w hw]

/-- If the character `c` of the Weil group is trivial on inertia at all places at which `G` is unramified, then the
twist of `π` by the automorphic character of `χ` and `c` has a functorial lift along `r` exactly when `π` has one along
the composite of `r` and the twist of the identity by the central parameter of `χ` and `c`. -/
theorem hasFunctorialLift_charTwist_automorphicCharacter_iff (χ : Additive (GroupLike F G.obj))
    {c : WeilGroup k F →ₜ* ℂˣ} (hc : ∀ v, IsUnramifiedAt D v → ∀ w, IsInertiaElement v w → c w = 1) :
    HasFunctorialLift P r (charTwist (automorphicCharacter χ c) π) ↔
      HasFunctorialLift P (r.comp ((LHom.id Gd).twist (characterParameter D χ c))) π :=
  hasFunctorialLift_charTwist_iff (isUnramifiedWithParameterOn_automorphicCharacter χ hc)
    fun v hv w hw ↦ by simp [hc v hv w hw]

end Source

end FunctorialLifts

/-! ### Twists by norm characters -/

section NormCharacters

/-- The parameters of norm characters are trivial on inertia at all places. -/
private theorem normParameterHom_apply_eq_one_of_isInertiaElement (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj))
    (v : Place k F) (w : WeilGroup k F) (hw : IsInertiaElement v w) : (normParameterHom k D l).toMul.1 w = 1 :=
  normParameterHom_apply_eq_one l hw.degree_eq_one

/-- The character `normCharacterHom k G l` is a norm character. -/
private theorem toMul_normCharacterHom_mem (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) :
    (normCharacterHom k G l).toMul ∈ normCharacters k G :=
  mem_normCharacters_iff_exists_normCharacterHom.2 ⟨l, rfl⟩

/-- Norm characters are trivial on the standard subgroups, because these are compact. -/
private theorem normCharacterHom_apply_ofLocal_eq_one (P : PinnedForm k H) (l : ℂ ⊗[ℤ] Additive (GroupLike F H.obj))
    {g : Points H v.Completion} (hg : g ∈ P.standardSubgroup v) :
    (normCharacterHom k H l).toMul (Points.ofLocal H v g) = 1 :=
  apply_eq_one_of_mem_normCharacters_of_isCompact (toMul_normCharacterHom_mem l)
    (U := (P.standardSubgroup v).map (Points.ofLocal H v))
    ((P.isCompact_standardSubgroup v).image (Points.continuous_ofLocal H v)) ⟨g, hg, rfl⟩

/-- **Twists by norm characters on the side of the target.** For `l ∈ ℂ ⊗ X^*(H)_F` the twist of `π'` by the norm
character of `l` is a functorial lift of `π` along the twist of `r` by the central parameter of `l` exactly when `π'` is
a functorial lift of `π` along `r`. -/
theorem isFunctorialLift_twist_normParameterHom_iff (l : ℂ ⊗[ℤ] Additive (GroupLike F H.obj)) :
    IsFunctorialLift P (r.twist (normParameterHom k D' l).toMul) π (charTwist (normCharacterHom k H l).toMul π') ↔
      IsFunctorialLift P r π π' :=
  isFunctorialLift_twist_iff (isSmoothCharacter_of_mem_normCharacters (toMul_normCharacterHom_mem l))
    (apply_rational_eq_one_of_mem_normCharacters (toMul_normCharacterHom_mem l))
    (isUnramifiedWithParameterOn_normCharacterHom l) (fun _ _ _ ↦ normCharacterHom_apply_ofLocal_eq_one P l)
    fun v _ ↦ normParameterHom_apply_eq_one_of_isInertiaElement l v

/-- **The main theorem for `r` is equivalent to the main theorem for the twist of `r`** by the central parameter of
`l ∈ ℂ ⊗ X^*(H)_F`, and this holds for each representation `π`. -/
theorem hasFunctorialLift_twist_normParameterHom_iff (l : ℂ ⊗[ℤ] Additive (GroupLike F H.obj)) :
    HasFunctorialLift P (r.twist (normParameterHom k D' l).toMul) π ↔ HasFunctorialLift P r π :=
  hasFunctorialLift_twist_iff (isSmoothCharacter_of_mem_normCharacters (toMul_normCharacterHom_mem l))
    (apply_rational_eq_one_of_mem_normCharacters (toMul_normCharacterHom_mem l))
    (isUnramifiedWithParameterOn_normCharacterHom l) (fun _ _ _ ↦ normCharacterHom_apply_ofLocal_eq_one P l)
    fun v _ ↦ normParameterHom_apply_eq_one_of_isInertiaElement l v

/-- **Twists by norm characters on the side of the source.** For `l ∈ ℂ ⊗ X^*(G)_F` the functorial lifts along `r` of
the twist of `π` by the norm character of `l` are the functorial lifts of `π` along the composite of `r` and the twist
of the identity by the central parameter of `l`. -/
theorem isFunctorialLift_charTwist_normCharacterHom_iff (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) :
    IsFunctorialLift P r (charTwist (normCharacterHom k G l).toMul π) π' ↔
      IsFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D l).toMul)) π π' :=
  isFunctorialLift_charTwist_iff (isUnramifiedWithParameterOn_normCharacterHom l)
    fun v _ ↦ normParameterHom_apply_eq_one_of_isInertiaElement l v

/-- For `l ∈ ℂ ⊗ X^*(G)_F` the twist of `π` by the norm character of `l` has a functorial lift along `r` exactly when
`π` has one along the composite of `r` and the twist of the identity by the central parameter of `l`. -/
theorem hasFunctorialLift_charTwist_normCharacterHom_iff (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) :
    HasFunctorialLift P r (charTwist (normCharacterHom k G l).toMul π) ↔
      HasFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D l).toMul)) π :=
  hasFunctorialLift_charTwist_iff (isUnramifiedWithParameterOn_normCharacterHom l)
    fun v _ ↦ normParameterHom_apply_eq_one_of_isInertiaElement l v

/-- To lift `π` along `r` it is enough to lift a twist of `π` by a norm character along a twist of `r`. -/
private theorem hasFunctorialLift_of_charTwist (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj))
    (h : HasFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D (-l)).toMul))
      (charTwist (normCharacterHom k G l).toMul π)) : HasFunctorialLift P r π := by
  rw [← hasFunctorialLift_charTwist_normCharacterHom_iff, charTwist_charTwist, ← toMul_add, ← map_add, neg_add_cancel,
    map_zero, toMul_zero, charTwist_one] at h
  exact h

/-- **The main theorem for `r` is equivalent to the main theorem for the twist of `r` on the side of the source** by the
central parameter of `l ∈ ℂ ⊗ X^*(G)_F`. Here a lift of `π` for the twist of `r` corresponds to a lift of a twist of `π`
for `r`, so the equivalence is about all automorphic representations together. -/
theorem forall_hasFunctorialLift_comp_twist_id_iff (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Points G (Adele k F)) V), IsAutomorphic π →
      HasFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D l).toMul)) π) ↔
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Points G (Adele k F)) V), IsAutomorphic π →
      HasFunctorialLift P r π := by
  have h (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) {V : Type} [AddCommGroup V] [Module ℂ V]
      {π : Representation ℂ (Points G (Adele k F)) V} (hπ : IsAutomorphic π) :=
    (isAutomorphic_charTwist_iff_of_mem_normCharacters (toMul_normCharacterHom_mem l)).2 hπ
  refine ⟨fun H V _ _ π hπ ↦ hasFunctorialLift_of_charTwist (-l) ?_, fun H V _ _ π hπ ↦
    (hasFunctorialLift_charTwist_normCharacterHom_iff l).1 (H V _ (h l hπ))⟩
  rw [neg_neg]
  exact H V _ (h (-l) hπ)

end NormCharacters

/-! ### Normalization of the central character -/

section Normalization

variable {Ξ : Subgroup (Points G (Adele k F))}

/-- **Normalization of the central character in the main theorem.** Let `Ξ` be a subgroup of the centre of `G(𝔸)` on
which the degree map is injective, for example a lattice for the degree map in the sense of `Subgroup.IsLatticeFor`.
Suppose that for all twists of `r` on the side of the source by central parameters of `ℂ ⊗ X^*(G)_F` the automorphic
representations on which `Ξ` acts trivially have functorial lifts. Then all automorphic representations have functorial
lifts along `r`. -/
theorem IsAutomorphic.hasFunctorialLift_of_forall_apply_eq_one (hπ : IsAutomorphic π)
    (hΞ : Ξ ≤ Subgroup.center (Points G (Adele k F))) (hdeg : Disjoint Ξ (Points.degree k G).ker)
    (h : ∀ (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Points G (Adele k F)) V), IsAutomorphic π → (∀ ξ ∈ Ξ, π ξ = 1) →
        HasFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D l).toMul)) π) :
    HasFunctorialLift P r π := by
  obtain ⟨ν, hν, hνΞ⟩ := hπ.exists_mem_normCharacters_charTwist_apply_eq_one hΞ hdeg
  obtain ⟨l, hl⟩ := mem_normCharacters_iff_exists_normCharacterHom.1 hν
  obtain rfl : (normCharacterHom k G l).toMul = ν := congrArg Additive.toMul hl
  exact hasFunctorialLift_of_charTwist l
    (h (-l) V _ ((isAutomorphic_charTwist_iff_of_mem_normCharacters hν).2 hπ) hνΞ)

/-- **Normalization of the central character for cuspidal representations.** This is the variant of
`IsAutomorphic.hasFunctorialLift_of_forall_apply_eq_one` for cuspidal representations: to lift all of them it is enough
to lift those on which `Ξ` acts trivially. -/
theorem IsCuspidal.hasFunctorialLift_of_forall_apply_eq_one (hπ : IsCuspidal π)
    (hΞ : Ξ ≤ Subgroup.center (Points G (Adele k F))) (hdeg : Disjoint Ξ (Points.degree k G).ker)
    (h : ∀ (l : ℂ ⊗[ℤ] Additive (GroupLike F G.obj)) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (Points G (Adele k F)) V), IsCuspidal π → (∀ ξ ∈ Ξ, π ξ = 1) →
        HasFunctorialLift P (r.comp ((LHom.id Gd).twist (normParameterHom k D l).toMul)) π) :
    HasFunctorialLift P r π := by
  obtain ⟨ν, hν, hνΞ⟩ := hπ.isAutomorphic.exists_mem_normCharacters_charTwist_apply_eq_one hΞ hdeg
  obtain ⟨l, hl⟩ := mem_normCharacters_iff_exists_normCharacterHom.1 hν
  obtain rfl : (normCharacterHom k G l).toMul = ν := congrArg Additive.toMul hl
  exact hasFunctorialLift_of_charTwist l
    (h (-l) V _ ((isCuspidal_charTwist_iff_of_mem_normCharacters hν).2 hπ) hνΞ)

end Normalization

end Lifts

end Functoriality
