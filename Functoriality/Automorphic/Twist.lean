/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CentralCharacter
public import Functoriality.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Group.UnipotentCompact
import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Twists of automorphic forms

Let `ω` be a character of `G(𝔸)` with open kernel, that is, a smooth character (`TauCeti.IsSmoothCharacter`), and let
`ω` be trivial on `G(F)`. Then multiplication with `ω` preserves automorphic forms and cusp forms, and twisting by `ω`
preserves automorphic and cuspidal representations. The twist of a representation `π` is `Representation.charTwist ω π`:
the same vector space with the action `g ↦ ω(g) π(g)`.

* Automorphic forms and representations: `IsAutomorphicForm.twist`, `IsAutomorphic.charTwist`,
  `isAutomorphic_charTwist_iff`. The central character of the twist is the product of `ω` and the central character of
  `π` (`IsAutomorphic.centralCharacter_charTwist`).
* Cusp forms and cuspidal representations: `IsCuspForm.twist`, `IsCuspidal.charTwist`, `isCuspidal_charTwist_iff`.

The representation `π ⊗ ω` is realized on the functions `ω φ`, if `π` is realized on the functions `φ`: multiplication
with `ω` is an isomorphism from the twist of the right translation by `ω` to the right translation
(`charTwistRightTranslationEquiv`). The twist of an admissible representation by a smooth character is admissible
(`isAdmissible_charTwist`), because a compact open subgroup has an open subgroup on which the character is trivial.

For cusp forms one also needs that `ω` is trivial on `N(𝔸)` for every parabolic subgroup `P = M N` of `G`. Then the
constant term of `ω φ` along `P` is `ω φ_P` (`ParabolicSubgroup.constantTerm_twist`). This is not an extra condition,
because it holds for every smooth character (`ParabolicSubgroup.apply_eq_one_of_isSmoothCharacter`): conjugation by the
elements `λ(t)`, for the cocharacter `λ` of `P`, does not change the value of `ω`, and it moves a given element of
`N(𝔸)` into the kernel of `ω` if the idele `t` is close to `0` in the ring of adeles.

The characters that are most important here are the products of characters `g ↦ |χ(g)| ^ s`, where `χ` is a character of
`G` over `F` and `s` a complex number; see `Functoriality.Automorphic.NormCharacter`.
-/

@[expose] public section

open Representation TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Twists of admissible representations -/

/-- The twist of an admissible representation by a smooth character is admissible. -/
theorem isAdmissible_charTwist {R 𝒢 V : Type*} [CommRing R] [IsNoetherianRing R] [Group 𝒢] [TopologicalSpace 𝒢]
    [SeparatelyContinuousMul 𝒢] [AddCommGroup V] [Module R V] {ρ : Representation R 𝒢 V} (hρ : ρ.IsAdmissible)
    {ω : 𝒢 →* Rˣ} (hω : IsSmoothCharacter ω) : (charTwist ω ρ).IsAdmissible := by
  have := hω.isSmooth_charTwist ρ
  refine ⟨fun U hU ↦ ?_⟩
  -- the invariants of `U` in the twist are invariants of the compact open subgroup `U ∩ ker ω`
  let U' : OpenSubgroup 𝒢 := U ⊓ ⟨ω.ker, isSmoothCharacter_iff.1 hω⟩
  have hU' : IsCompact (U' : Set 𝒢) := hU.of_isClosed_subset U'.isClosed fun _ h ↦ h.1
  have := hρ.finite_invariants U' hU'
  refine Module.Finite.of_injective (Submodule.inclusion
    (p := invariants ((charTwist ω ρ).comp (U : Subgroup 𝒢).subtype))
    (p' := invariants (ρ.comp (U' : Subgroup 𝒢).subtype)) fun v hv u ↦ ?_) (Submodule.inclusion_injective _)
  have h := hv ⟨u, u.2.1⟩
  simpa [charTwist_apply_apply, MonoidHom.mem_ker.1 u.2.2] using h

/-! ### Multiplication with a character -/

section Functions

variable {A : Type} [Group A]

/-- Multiplication with the character `ω` is an isomorphism from the twist by `ω` of the functions on `A` to the
functions on `A`. -/
noncomputable def charTwistRightTranslationEquiv (ω : A →* ℂˣ) :
    (charTwist ω (rightTranslation A)).Equiv (rightTranslation A) :=
  .mk (LinearEquiv.piCongrRight fun x ↦ LinearEquiv.smulOfUnit (ω x)) fun g ↦
    LinearMap.ext fun φ ↦ funext fun x ↦ by
      rw [charTwist_apply]
      change (ω x : ℂ) * (ω g * φ (x * g)) = ω (x * g) * φ (x * g)
      rw [map_mul, Units.val_mul, mul_assoc]

/-- The isomorphism `charTwistRightTranslationEquiv` is multiplication with `ω`. -/
@[simp]
theorem charTwistRightTranslationEquiv_apply (ω : A →* ℂˣ) (φ : A → ℂ) (x : A) :
    charTwistRightTranslationEquiv ω φ x = ω x * φ x := rfl

/-- Multiplication with `ω`, as an intertwining map from the twist of a space `S` of functions to the functions. -/
private noncomputable def mulHom (ω : A →* ℂˣ) (S : Subrepresentation (rightTranslation A)) :
    (charTwist ω S.toRepresentation).IntertwiningMap (rightTranslation A) :=
  (charTwistRightTranslationEquiv ω).toIntertwiningMap.comp (IntertwiningMap.charTwistLinearEquiv ω S.subtype)

/-- The value of the intertwining map `mulHom`. -/
private theorem mulHom_apply (ω : A →* ℂˣ) (S : Subrepresentation (rightTranslation A)) (φ : S.toSubmodule) :
    mulHom ω S φ = fun x ↦ (ω x : ℂ) * φ.1 x := by
  ext x
  simp [mulHom]

/-- Multiplication with `ω` is injective. -/
private theorem mulHom_injective (ω : A →* ℂˣ) (S : Subrepresentation (rightTranslation A)) :
    Function.Injective (mulHom ω S) := fun φ ψ h ↦ Subtype.ext <| funext fun x ↦ by
  simpa [mulHom_apply] using congrFun h x

end Functions

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {φ : Points G (Adele k F) → ℂ} {ω : Points G (Adele k F) →* ℂˣ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Points G (Adele k F)) V}

/-! ### Twists of automorphic forms and automorphic representations -/

/-- The product of an automorphic form and a smooth character of `G(𝔸)` that is trivial on `G(F)` is an automorphic
form. -/
theorem IsAutomorphicForm.twist (hφ : IsAutomorphicForm φ) (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsAutomorphicForm fun x ↦ (ω x : ℂ) * φ x := by
  let S := (rightTranslation (Points G (Adele k F))).cyclicSubrepresentation φ
  -- the product lies in the image of the twist of the representation that `φ` generates
  let e := (mulHom ω S).equivOfRange (mulHom_injective ω S) (P := (mulHom ω S).range) rfl
  refine .of_mem (e.isAdmissible_iff.1 (isAdmissible_charTwist hφ.admissible hω))
    ⟨⟨φ, mem_cyclicSubrepresentation_self φ⟩, mulHom_apply ω S _⟩ fun γ x ↦ ?_
  rw [map_mul, hωF, one_mul, hφ.left_invariant]

/-- The twist of an automorphic representation by a smooth character of `G(𝔸)` that is trivial on `G(F)` is
automorphic. -/
theorem IsAutomorphic.charTwist (hπ : IsAutomorphic π) (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsAutomorphic (charTwist ω π) := by
  have := hπ.irreducible
  obtain ⟨S, hS, f, hf⟩ := hπ.exists_quotient
  let e := (mulHom ω S).equivOfRange (mulHom_injective ω S) (P := (mulHom ω S).range) rfl
  refine ⟨inferInstance, (mulHom ω S).range, ?_,
    (IntertwiningMap.charTwistLinearEquiv ω f).comp e.symm.toIntertwiningMap, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact (mulHom_apply ω S φ).symm ▸ (hS φ φ.2).twist hω hωF
  · intro v
    obtain ⟨w, rfl⟩ := hf v
    exact ⟨e w, by simp [IntertwiningMap.comp_apply]⟩

/-- Twisting by a smooth character of `G(𝔸)` that is trivial on `G(F)` does not change whether a representation is
automorphic. -/
theorem isAutomorphic_charTwist_iff (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsAutomorphic (charTwist ω π) ↔ IsAutomorphic π :=
  ⟨fun h ↦ by simpa using h.charTwist hω.inv fun γ ↦ by simp [hωF], fun h ↦ h.charTwist hω hωF⟩

/-- The central character of the twist of `π` by `ω` is the product of the restriction of `ω` and the central character
of `π`. -/
theorem IsAutomorphic.centralCharacter_charTwist (hπ : IsAutomorphic π) (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : (hπ.charTwist hω hωF).centralCharacter =
      ω.comp (Subgroup.center (Points G (Adele k F))).subtype * hπ.centralCharacter :=
  centralCharacterOfBijectiveAlgebraMap_charTwist ω _

/-! ### Twists of cusp forms and cuspidal representations -/

/-- **Smooth characters of `G(𝔸)` are trivial on `N(𝔸)`**, for every parabolic subgroup `P = M N`. -/
theorem ParabolicSubgroup.apply_eq_one_of_isSmoothCharacter (P : ParabolicSubgroup G) (hω : IsSmoothCharacter ω)
    {n : Points G (Adele k F)} (hn : n ∈ P.unipotentPoints (Adele k F)) : ω n = 1 := by
  -- for the cocharacter `λ` of `P` there is an idele `u` such that `λ(u) n λ(u)⁻¹` lies in the kernel of `ω`
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ((Adele.frequently_isUnit k F).and_eventually <| Filter.eventually_comap.1 <|
    P.eventually_forall_conj_mem ((isSmoothCharacter_iff.1 hω).mem_nhds (one_mem ω.ker))
      (isCompact_singleton (x := (⟨n, hn⟩ : P.unipotentPoints (Adele k F))))).exists
  simpa using hu u rfl _ rfl

/-- The constant term of the product of `φ` and a smooth character is the product of the constant term and the
character. -/
theorem ParabolicSubgroup.constantTerm_twist (P : ParabolicSubgroup G) (hω : IsSmoothCharacter ω)
    (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x) :
    P.constantTerm (fun x ↦ (ω x : ℂ) * φ x) = fun x ↦ (ω x : ℂ) * P.constantTerm φ x := by
  ext g
  -- on `N(𝔸) g` the character has the constant value `ω g`
  have h : P.constantTerm (fun x ↦ (ω x : ℂ) * φ x) g = P.constantTerm ((ω g : ℂ) • φ) g := by
    simp [constantTerm_apply, P.apply_eq_one_of_isSmoothCharacter hω (Subtype.prop _)]
  rw [h, P.constantTerm_smul hφ]
  rfl

/-- The product of a cusp form and a smooth character of `G(𝔸)` that is trivial on `G(F)` is a cusp form. -/
theorem IsCuspForm.twist (hφ : IsCuspForm φ) (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsCuspForm fun x ↦ (ω x : ℂ) * φ x where
  toIsAutomorphicForm := hφ.toIsAutomorphicForm.twist hω hωF
  constantTerm_eq_zero P hP := by
    rw [P.constantTerm_twist hω fun γ _ ↦ hφ.left_invariant γ, hφ.constantTerm_eq_zero P hP]
    simp [Pi.zero_def]

/-- The twist of a cuspidal representation by a smooth character of `G(𝔸)` that is trivial on `G(F)` is cuspidal. -/
theorem IsCuspidal.charTwist (hπ : IsCuspidal π) (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsCuspidal (charTwist ω π) := by
  have := hπ.irreducible
  have := hπ.irreducible.nontrivial
  obtain ⟨S, hS, ⟨e⟩⟩ := hπ.exists_equiv
  let f := (mulHom ω S).comp (e.symm.charTwist ω).toIntertwiningMap
  have hf : Function.Injective f := (mulHom_injective ω S).comp (e.symm.charTwist ω).injective
  refine .of_ne_zero inferInstance (f := f) (fun h ↦ ?_) fun v ↦ ?_
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hf (by simp [h]))
  · exact (mulHom_apply ω S _).symm ▸ (mem_cuspForms.1 (hS (Subtype.prop _))).twist hω hωF

/-- Twisting by a smooth character of `G(𝔸)` that is trivial on `G(F)` does not change whether a representation is
cuspidal. -/
theorem isCuspidal_charTwist_iff (hω : IsSmoothCharacter ω)
    (hωF : ∀ γ : Points G F, ω (Points.rational k G γ) = 1) : IsCuspidal (charTwist ω π) ↔ IsCuspidal π :=
  ⟨fun h ↦ by simpa using h.charTwist hω.inv fun γ ↦ by simp [hωF], fun h ↦ h.charTwist hω hωF⟩

end Functoriality
