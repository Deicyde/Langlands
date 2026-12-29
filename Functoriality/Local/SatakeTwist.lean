/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Functoriality.Dual.CentralTwist
public import Functoriality.Local.Satake
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Twist
import Functoriality.Local.Hyperspecial
import Functoriality.Local.ParabolicInduction
import Functoriality.Local.UnramifiedCharacter
import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# Satake parameters of twists by unramified characters

Let `σ` be a representation of `G(F_v)`, and let `η` be a character of `G(F_v)`. The twist of `σ` by `η` is the
representation `Representation.charTwist η σ`, the same vector space with the action `g ↦ η(g) σ(g)`. This file shows
that twisting by an unramified character multiplies the Satake parameters of `σ` by a central element of the dual group.

* `IsUnramifiedWithParameter D i η τ`: the character `η` is unramified, and its value at `λ(ϖ)` is `τ(y)` for every
  uniformizer `ϖ` and every cocharacter `λ` of `G` over `F_v` that is conjugate to `y ∈ Y` over the algebraic closure.
  In the same way `IsSatakeParameter` compares a character of a Borel subgroup with a point `τ` of the dual torus
  `T̂(ℂ) = Hom(Y, ℂˣ)`.
* `IsSatakeParameter.charTwist` and `isSatakeParameter_charTwist_iff`: let `η` be unramified with the parameter `τ`, and
  let `τ` be trivial on the simple coroots, so that the point `τ` of the dual torus is central in the dual group. Then
  `x` is a Satake parameter of `σ` exactly when `τ x` is a Satake parameter of the twist of `σ` by `η`.
* `isUnramifiedWithParameter_ideleCharacterAt`: examples of such characters. Let `χ` be a character of `G` over `F`,
  and let `c` be a character of the Weil group that is trivial on inertia at `v`. By class field theory `c` gives an
  unramified character `ω` of `F_vˣ`. The character `ω ∘ χ` of `G(F_v)` is unramified with the parameter
  `y ↦ c(Φ) ^ ⟨χ, y⟩`, for every geometric Frobenius element `Φ` at `v`. This parameter is trivial on all coroots,
  because `⟨χ, y⟩ = 0` for every coroot `y`.

## Unramified characters

In the project a character of a topological group is called unramified if it is trivial on every compact subgroup
(`IsUnramifiedCharacter`). For a character `η` of `G(F_v)` this is more than this file needs, and it would exclude
interesting cases. For example, let `ω` be the character of `F_vˣ` with `ω(x) = (-1) ^ ord(x)`, and let `η` be the
character `ω ∘ det` of `PGL₂(F_v)`. It is trivial on the hyperspecial subgroups, and twisting by `η` multiplies the
Satake parameters by the central element `-1` of the dual group `SL₂`. But the matrix with the rows `(0, 1)` and
`(ϖ, 0)` gives an element of order two in `PGL₂(F_v)`, and `η` has the value `-1` there. So `IsUnramifiedWithParameter`
asks only that `η` is trivial on the hyperspecial subgroups and that its restrictions to the Borel subgroups are
unramified. If `G` is unramified at `v`, then the second condition follows from the first one, because every compact
subgroup of `B(F_v)` is contained in a hyperspecial subgroup of `G(F_v)`. This is not proved here.

Like `IsSatakeParameter`, the notion `IsUnramifiedWithParameter` is a relation, and `τ` is in general not determined by
`η`. For example, a torus that is anisotropic over `F_v` has no nontrivial cocharacters over `F_v`, so every `τ` is a
parameter of its trivial character.

## The proof

The proof of `IsSatakeParameter.charTwist` multiplies the functions in a principal series by `η`. This changes the
inducing character `χ` of the Borel subgroup `B(F_v)` to the product of `χ` and the restriction of `η`.
-/

@[expose] public section

open Representation TauCeti SemidirectProduct
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {v : Place k F}

/-! ### Values of characters at cocharacters -/

/-- The values of a cocharacter are natural in the extension of `F_v`. -/
private theorem mapValue_algebraMap_eval (l : LocalCocharacter G v) (u : v.Completionˣ) :
    AlgHom.mapValue (H := G.obj)
      ((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F) (l.eval v.Completion u) =
        l.eval (AlgebraicClosure v.Completion) (Units.map (algebraMap v.Completion _).toMonoidHom u) := by
  have h := Cocharacter.mapValue_pointsHom (l := l) (φ := Algebra.ofId v.Completion (AlgebraicClosure v.Completion)) u
  refine Eq.trans ?_ (congrArg (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj)
    (R := AlgebraicClosure v.Completion)).symm h)
  exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by
    simp [LocalCocharacter.eval, AlgHom.mapValue_apply])

/-- **Values of a character at a cocharacter.** Let the cocharacter `λ` of `G` over `F_v` be conjugate to `y ∈ Y` over
the algebraic closure. Then a character `χ` of `G` over `F` has the value `u ^ ⟨χ, y⟩` at `λ(u)`. -/
theorem LocalCocharacter.IsConjugateTo.characterValue_eval {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y}
    (h : l.IsConjugateTo D i y) (χ : Additive (GroupLike F G.obj)) (u : v.Completionˣ) :
    χ.toMul.characterValue v.Completion (l.eval v.Completion u) = u ^ characterPairing D χ y := by
  -- it is enough to compare the values in the algebraic closure
  have hinj : Function.Injective (Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom) :=
    Units.map_injective (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
  refine hinj ?_
  rw [map_zpow]
  set c := Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom u with hc
  have h₁ : Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom
      (χ.toMul.characterValue v.Completion (l.eval v.Completion u)) =
        χ.toMul.characterValue (AlgebraicClosure v.Completion) (l.eval (AlgebraicClosure v.Completion) c) := by
    rw [hc, ← mapValue_algebraMap_eval, GroupLike.characterValue_mapValue]
    rfl
  rw [h₁]
  -- the character has the same value at the conjugate point of the torus
  obtain ⟨g, hg⟩ := h
  obtain ⟨t, ht, ht'⟩ := hg c
  have h₂ := congrArg (χ.toMul.characterValue (AlgebraicClosure v.Completion)) ht
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h₂
  rw [← h₂]
  refine Units.ext ((ht' (restrictedCharacter D χ)).symm.trans ?_).symm
  rw [torusCharacterValue, characterEquiv_restrictedCharacter]
  simp

/-! ### Unramified characters with a parameter -/

/-- A character `x ↦ z ^ ord(x)` of `F_vˣ` is unramified. -/
private theorem isUnramifiedCharacter_of_eq_zpow {ω : v.Completionˣ →* ℂˣ} {z : ℂˣ}
    (hω : ∀ x : v.Completionˣ, ω x = z ^ v.completionPlace.ord (x : v.Completion)) : IsUnramifiedCharacter ω := by
  intro K hK x hx
  have hU : IsOpen (v.completionPlace.integers.unitGroup : Set v.Completionˣ) := by
    convert (v.isOpen_completionPlace_integers.preimage Units.continuous_val).inter
      (v.isOpen_completionPlace_integers.preimage (Units.continuous_val.comp continuous_inv)) using 1
    ext x
    simp only [SetLike.mem_coe, Place.mem_unitGroup_iff_ord_eq_zero, Set.mem_inter_iff, Set.mem_preimage,
      Place.mem_integers_iff_ord_nonneg, Function.comp_apply, Units.val_inv_eq_inv_val, Place.ord_inv]
    omega
  -- the units of the ring of integers have finite index in `K`, so a power of `x` is a unit
  obtain ⟨m, hm, -, hxm, -⟩ :=
    Subgroup.exists_pow_mem_of_relIndex_ne_zero (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU hK) hx
  have hx₀ := (v.completionPlace.mem_unitGroup_iff_ord_eq_zero x).1
    ((ValuationSubring.pow_mem_unitGroup_iff _ hm.ne').1 hxm)
  rw [hω, hx₀, zpow_zero]

/-- Let `χ` be a character of `G` over `F`, and let `ω` be the character `x ↦ z ^ ord(x)` of `F_vˣ`. Then the character
`ω ∘ χ` of `G(F_v)` is trivial on all compact subgroups. -/
theorem isUnramifiedCharacter_comp_characterValue (χ : Additive (GroupLike F G.obj)) {ω : v.Completionˣ →* ℂˣ} {z : ℂˣ}
    (hω : ∀ x : v.Completionˣ, ω x = z ^ v.completionPlace.ord (x : v.Completion)) :
    IsUnramifiedCharacter (ω.comp (χ.toMul.characterValue v.Completion)) :=
  (isUnramifiedCharacter_of_eq_zpow hω).comp (GroupLike.continuous_characterValue _)

variable (D) in
/-- The character `η` of `G(F_v)` is **unramified with the parameter `τ`** in `Hom(Y, ℂˣ)`:

* it is trivial on the hyperspecial subgroups of `G(F_v)`;
* its restriction to `B(F_v)` is unramified, for every Borel subgroup `B` of `G` over `F_v`;
* its value at `λ(ϖ)` is `τ(y)`, for every uniformizer `ϖ` and every cocharacter `λ` of `G` over `F_v` that is conjugate
  to `y ∈ Y` over the algebraic closure.

If `η` is trivial on all compact subgroups of `G(F_v)`, then only the last condition is left
(`IsUnramifiedCharacter.isUnramifiedWithParameter`). -/
structure IsUnramifiedWithParameter (i : PlaceEmbedding v) (η : Points G v.Completion →* ℂˣ)
    (τ : Multiplicative Y →* ℂˣ) : Prop where
  /-- The character is trivial on the hyperspecial subgroups. -/
  apply_eq_one (K : Subgroup (Points G v.Completion)) (hK : IsHyperspecial G v K) (g : Points G v.Completion)
    (hg : g ∈ K) : η g = 1
  /-- The restriction of the character to a Borel subgroup is unramified. -/
  isUnramifiedCharacter_comp_subtype (B : HopfIdeal v.Completion (localGroup G v).obj)
    (hB : B.IsBorelOver v.Completion (localGroup G v).obj) :
    IsUnramifiedCharacter (η.comp (closedSubgroupPoints G v B).subtype)
  /-- The value of the character at a cocharacter is the value of the parameter. -/
  apply_eval (l : LocalCocharacter G v) (y : Y) (hl : l.IsConjugateTo D i y) (ϖ : v.Completionˣ)
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) : η (l.eval v.Completion ϖ) = τ (.ofAdd y)

namespace IsUnramifiedWithParameter

variable {i : PlaceEmbedding v} {η η' : Points G v.Completion →* ℂˣ} {τ τ' : Multiplicative Y →* ℂˣ}

/-- The trivial character has the trivial parameter. -/
protected theorem one : IsUnramifiedWithParameter D i 1 1 :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Parameters are multiplicative. -/
protected theorem mul (h : IsUnramifiedWithParameter D i η τ) (h' : IsUnramifiedWithParameter D i η' τ') :
    IsUnramifiedWithParameter D i (η * η') (τ * τ') :=
  ⟨fun K hK g hg ↦ (congrArg₂ (· * ·) (h.1 K hK g hg) (h'.1 K hK g hg)).trans (one_mul 1),
    fun B hB ↦ (h.2 B hB).mul (h'.2 B hB),
    fun l y hl ϖ hϖ ↦ congrArg₂ (· * ·) (h.3 l y hl ϖ hϖ) (h'.3 l y hl ϖ hϖ)⟩

/-- The inverse of an unramified character has the inverse parameter. -/
protected theorem inv (h : IsUnramifiedWithParameter D i η τ) : IsUnramifiedWithParameter D i η⁻¹ τ⁻¹ :=
  ⟨fun K hK g hg ↦ inv_eq_one.2 (h.1 K hK g hg), fun B hB K hK b hb ↦ inv_eq_one.2 (h.2 B hB K hK b hb),
    fun l y hl ϖ hϖ ↦ congrArg Inv.inv (h.3 l y hl ϖ hϖ)⟩

/-- If there is a hyperspecial subgroup, then an unramified character is smooth, because hyperspecial subgroups are
open. -/
theorem isSmoothCharacter (h : IsUnramifiedWithParameter D i η τ) {K : Subgroup (Points G v.Completion)}
    (hK : IsHyperspecial G v K) : IsSmoothCharacter η :=
  isSmoothCharacter_iff.2 (Subgroup.isOpen_mono (h.apply_eq_one K hK) (IsHyperspecial.isOpen hK))

end IsUnramifiedWithParameter

variable [IsGlobalFunctionField k F]

/-- If `η` is trivial on all compact subgroups of `G(F_v)` and has the value `τ(y)` at `λ(ϖ)` for all `λ` that are
conjugate to `y`, then `η` is unramified with the parameter `τ`. -/
theorem IsUnramifiedCharacter.isUnramifiedWithParameter {i : PlaceEmbedding v} {η : Points G v.Completion →* ℂˣ}
    {τ : Multiplicative Y →* ℂˣ} (hη : IsUnramifiedCharacter η)
    (h : ∀ (l : LocalCocharacter G v) (y : Y), l.IsConjugateTo D i y → ∀ ϖ : v.Completionˣ,
      v.completionPlace.ord (ϖ : v.Completion) = 1 → η (l.eval v.Completion ϖ) = τ (.ofAdd y)) :
    IsUnramifiedWithParameter D i η τ :=
  ⟨fun K hK ↦ hη K (IsHyperspecial.isCompact hK), fun _ _ ↦ hη.comp continuous_subtypeVal, h⟩

/-- **Unramified characters that factor through a character of `G`.** Let `χ` be a character of `G` over `F`, and let
`ω` be the unramified character `x ↦ z ^ ord(x)` of `F_vˣ`. Then the character `ω ∘ χ` of `G(F_v)` is unramified, and
its parameter is `y ↦ z ^ ⟨χ, y⟩`. -/
theorem isUnramifiedWithParameter_comp_characterValue (i : PlaceEmbedding v) (χ : Additive (GroupLike F G.obj))
    {ω : v.Completionˣ →* ℂˣ} {z : ℂˣ}
    (hω : ∀ x : v.Completionˣ, ω x = z ^ v.completionPlace.ord (x : v.Completion)) :
    IsUnramifiedWithParameter D i (ω.comp (χ.toMul.characterValue v.Completion)) (dualCocharacter D χ z) :=
  (isUnramifiedCharacter_comp_characterValue χ hω).isUnramifiedWithParameter fun l y hl ϖ hϖ ↦ by
    rw [MonoidHom.comp_apply, hl.characterValue_eval, map_zpow, hω, hϖ, zpow_one, dualCocharacter_apply, toAdd_ofAdd]

/-! ### Twists of principal series -/

section PrincipalSeries

variable {η : Points G v.Completion →* ℂˣ} (hη : IsSmoothCharacter η)
  (B : HopfIdeal v.Completion (localGroup G v).obj) (χ : closedSubgroupPoints G v B →* ℂˣ)

include hη in
/-- The product of `η` and a function in the principal series is a smooth vector. -/
private theorem charTwistRightTranslationEquiv_mem_smoothVectors {f : Points G v.Completion → ℂ}
    (hf : f ∈ principalSeries B χ) :
    charTwistRightTranslationEquiv η f ∈ (rightTranslation (Points G v.Completion)).smoothVectors := by
  have hf' : f ∈ (charTwist η (rightTranslation (Points G v.Completion))).smoothVectors :=
    mem_smoothVectors_iff.2 <| Subgroup.isOpen_mono (ker_inf_stabilizer_le_stabilizer_charTwist η _ f)
      ((isSmoothCharacter_iff.1 hη).inter (mem_smoothVectors_iff.1 hf.1))
  exact (charTwistRightTranslationEquiv η).toIntertwiningMap.apply_mem_smoothVectors hf'

include hη in
/-- The product of `η` and a function in the principal series of `χ` belongs to the principal series of the product of
`χ` and the restriction of `η`. -/
private theorem charTwistRightTranslationEquiv_mem_principalSeries {f : Points G v.Completion → ℂ}
    (hf : f ∈ principalSeries B χ) :
    charTwistRightTranslationEquiv η f ∈ principalSeries B (χ * η.comp (closedSubgroupPoints G v B).subtype) := by
  refine ⟨charTwistRightTranslationEquiv_mem_smoothVectors hη B χ hf, fun b g ↦ ?_⟩
  rw [charTwistRightTranslationEquiv_apply, charTwistRightTranslationEquiv_apply, hf.2, map_mul, mul_apply,
    Units.val_mul, Units.val_mul, MonoidHom.comp_apply, Subgroup.subtype_apply]
  ring

include hη in
/-- If `σ` is a quotient of a subrepresentation of the principal series of `χ`, then the twist of `σ` by `η` is a
quotient of a subrepresentation of the principal series of the product of `χ` and the restriction of `η`. -/
private theorem exists_surjective_charTwist {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Points G v.Completion) W}
    (h : ∃ S : Subrepresentation (principalSeries B χ).toRepresentation,
      ∃ f : S.toRepresentation.IntertwiningMap σ, Function.Surjective f) :
    ∃ S : Subrepresentation (principalSeries B (χ * η.comp (closedSubgroupPoints G v B).subtype)).toRepresentation,
      ∃ f : S.toRepresentation.IntertwiningMap (charTwist η σ), Function.Surjective f := by
  obtain ⟨S, f, hf⟩ := h
  -- multiplication with `η` on the principal series, and its restriction `m` to `S`
  let m₀ : (charTwist η (principalSeries B χ).toRepresentation).IntertwiningMap (rightTranslation _) :=
    (charTwistRightTranslationEquiv η).toIntertwiningMap.comp
      (IntertwiningMap.charTwistLinearEquiv η (principalSeries B χ).subtype)
  have hm₀ (f) : m₀ f = charTwistRightTranslationEquiv η f.1 := by simp [m₀, IntertwiningMap.comp_apply]
  let m₁ := m₀.codRestrict (principalSeries B (χ * η.comp (closedSubgroupPoints G v B).subtype)) fun f ↦
    (hm₀ f).symm ▸ charTwistRightTranslationEquiv_mem_principalSeries hη B χ f.2
  let m : (charTwist η S.toRepresentation).IntertwiningMap _ :=
    m₁.comp (IntertwiningMap.charTwistLinearEquiv η S.subtype)
  have hm (a) : (m a).1 = charTwistRightTranslationEquiv η a.1.1 := by
    simp [m, m₁, m₀, IntertwiningMap.comp_apply]
  have hm' : Function.Injective m := fun a b hab ↦ Subtype.ext <| Subtype.ext <|
    (charTwistRightTranslationEquiv η).injective <| (hm a).symm.trans ((congrArg Subtype.val hab).trans (hm b))
  let e := m.equivOfRange hm' (P := m.range) rfl
  refine ⟨m.range, (IntertwiningMap.charTwistLinearEquiv η f).comp e.symm.toIntertwiningMap, fun w ↦ ?_⟩
  obtain ⟨s, rfl⟩ := hf w
  exact ⟨e s, by simp [IntertwiningMap.comp_apply]⟩

end PrincipalSeries

/-! ### Satake parameters of twists -/

variable {Gd : DualGroup D} {Φ : GeometricFrobenius v} {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (Points G v.Completion) W} {η : Points G v.Completion →* ℂˣ} {τ : Multiplicative Y →* ℂˣ}
  {x : Gd.LGroup k}

/-- A Satake parameter over the geometric Frobenius `Φ` has the component `Φ` in the Weil group. -/
theorem IsSatakeParameter.right_eq (hx : IsSatakeParameter Gd Φ σ x) : x.right = Φ.element := by
  obtain ⟨_, _, _, -, -, -, ⟨g, rfl⟩, -⟩ := hx.exists_principalSeries
  simp

/-- **Satake parameters of twists by unramified characters.** Let the character `η` of `G(F_v)` be unramified with the
parameter `τ`, and let `τ` be trivial on the simple coroots, so that it gives a central point of the dual group. If `x`
is a Satake parameter of `σ`, then the product of this central point and `x` is a Satake parameter of the twist of `σ`
by `η`. -/
theorem IsSatakeParameter.charTwist (hx : IsSatakeParameter Gd Φ σ x)
    (hη : IsUnramifiedWithParameter D Φ.embedding η τ)
    (hτ : ∀ i ∈ D.base.support, τ (.ofAdd (D.rootDatum.coroot i)) = 1) :
    IsSatakeParameter Gd Φ (charTwist η σ) (inl (Gd.torusPoint τ) * x) := by
  obtain ⟨⟨K, hK, w, hw₀, hw⟩, B, χ, τ', hB, hχ, hS, ⟨g, rfl⟩, h⟩ := hx
  -- the same Borel subgroup, and the product of the character `χ` and the restriction of `η`
  refine ⟨⟨K, hK, w, hw₀, fun g hg ↦ ?_⟩, B, χ * η.comp (closedSubgroupPoints G v B).subtype, τ * τ', hB,
    hχ.mul (hη.isUnramifiedCharacter_comp_subtype B hB),
    exists_surjective_charTwist (hη.isSmoothCharacter hK) B χ hS, ⟨g, ?_⟩, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
  · rw [charTwist_apply_apply, hη.apply_eq_one K hK g hg, hw g hg, Units.val_one, one_smul]
  · -- the central point commutes with `g`
    have hc : Commute (inl (Gd.torusPoint τ) : Gd.LGroup k) (inl g) :=
      ((Gd.isCentralPoint_torusPoint hτ).commute g).map inl
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc.eq]
    simp only [mul_assoc]
  · have h₁ : (χ * η.comp (closedSubgroupPoints G v B).subtype) b = χ b * η b := rfl
    rw [h₁, h l y hl hy hly ϖ b hϖ hb, hb, hη.apply_eval l y hly ϖ hϖ, mul_comm]
    rfl

/-- The Satake parameters of the twist of `σ` by an unramified character with a central parameter are the products of
the central point and the Satake parameters of `σ`. -/
theorem isSatakeParameter_charTwist_iff (hη : IsUnramifiedWithParameter D Φ.embedding η τ)
    (hτ : ∀ i ∈ D.base.support, τ (.ofAdd (D.rootDatum.coroot i)) = 1) :
    IsSatakeParameter Gd Φ (charTwist η σ) (inl (Gd.torusPoint τ) * x) ↔ IsSatakeParameter Gd Φ σ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.charTwist hη hτ⟩
  have h' := h.charTwist hη.inv fun i hi ↦ inv_eq_one.2 (hτ i hi)
  have h₀ : Gd.torusPoint τ⁻¹ * Gd.torusPoint τ = 1 := by
    rw [← map_mul]
    exact (congrArg Gd.torusPoint (inv_mul_cancel τ)).trans (map_one _)
  rwa [charTwist_inv_charTwist, ← mul_assoc, ← map_mul, h₀, map_one, one_mul] at h'

/-- **Twists by characters from class field theory.** Let `c` be a character of the Weil group that is trivial on
inertia at `v`, and let `ω` be the component at `v` of the character of the ideles that belongs to `c`. For a character
`χ` of `G` over `F` the character `ω ∘ χ` of `G(F_v)` is unramified, and its parameter is `y ↦ c(Φ) ^ ⟨χ, y⟩`, for every
geometric Frobenius element `Φ` at `v`. -/
theorem isUnramifiedWithParameter_ideleCharacterAt (χ : Additive (GroupLike F G.obj)) {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ w, IsInertiaElement v w → c w = 1) (Φ : GeometricFrobenius v) :
    IsUnramifiedWithParameter D Φ.embedding ((ideleCharacterAt v c).toMonoidHom.comp
      (χ.toMul.characterValue v.Completion)) (dualCocharacter D χ (c Φ.element)) :=
  isUnramifiedWithParameter_comp_characterValue _ χ (ideleCharacterAt_eq_zpow hc Φ)

end Functoriality
