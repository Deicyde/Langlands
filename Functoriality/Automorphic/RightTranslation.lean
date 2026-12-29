/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Comap

/-!
# Subquotients under a change of the group

Let `e : A' → A` be a homomorphism of groups. A representation `ρ` of `A` restricts to the representation `ρ.comp e` of
`A'`. Here `T` is an intertwining map from a representation `ρ'` of `A'` to `ρ.comp e`.

* `exists_intertwiningMap_comap`: `T` restricts to a map from the preimage of a subrepresentation `S` of `ρ` to `S`.
* `exists_surjective_intertwiningMap_comap`: if `T` is surjective and `σ` is a quotient of `S`, then `σ.comp e` is a
  quotient of the preimage of `S`.
* `rightTranslationCongr`: if `e` is an isomorphism, the composition with `e` is an isomorphism from the functions on
  `A` to the functions on `A'`, with the actions by right translation. Its inverse is an example of such a map `T`.
-/

@[expose] public section

open TauCeti Representation

namespace Functoriality

section Subquotient

variable {R A A' V V' W : Type*} [CommRing R] [Group A] [Group A'] [AddCommGroup V] [Module R V] [AddCommGroup V']
  [Module R V'] [AddCommGroup W] [Module R W] {ρ : Representation R A V} {ρ' : Representation R A' V'} {e : A' →* A}

/-- An intertwining map `T` from a representation `ρ'` of `A'` to the restriction of a representation `ρ` of `A` along
`e : A' → A` restricts to a map from the preimage of a subrepresentation `S` of `ρ` to `S`. -/
theorem exists_intertwiningMap_comap (T : ρ'.IntertwiningMap (ρ.comp e)) (S : Subrepresentation ρ) :
    ∃ T' : ((S.res e).comap T).toRepresentation.IntertwiningMap (S.toRepresentation.comp e),
      ∀ x, (T' x : V) = T (x : V') :=
  ⟨{ toLinearMap := T.toLinearMap.restrict (p := ((S.res e).comap T).toSubmodule) (q := S.toSubmodule) fun _ hx ↦
       Subrepresentation.mem_comap.mp hx
     isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext (T.isIntertwining _ _ g x) }, fun _ ↦ rfl⟩

/-- Let `T` be a surjective intertwining map from a representation `ρ'` of `A'` to the restriction of a representation
`ρ` of `A` along `e : A' → A`. If `σ` is a quotient of a subrepresentation `S` of `ρ`, then the restriction of `σ` along
`e` is a quotient of the preimage of `S`. -/
theorem exists_surjective_intertwiningMap_comap {σ : Representation R A W} (T : ρ'.IntertwiningMap (ρ.comp e))
    (hT : Function.Surjective T) {S : Subrepresentation ρ} {f : S.toRepresentation.IntertwiningMap σ}
    (hf : Function.Surjective f) :
    ∃ f' : ((S.res e).comap T).toRepresentation.IntertwiningMap (σ.comp e), Function.Surjective f' := by
  obtain ⟨T', hT'⟩ := exists_intertwiningMap_comap T S
  refine ⟨{ toLinearMap := f.toLinearMap ∘ₗ T'.toLinearMap
            isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
              (congrArg f (T'.isIntertwining _ _ g x)).trans (f.isIntertwining _ _ (e g) (T' x)) }, fun w ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := hf w
  obtain ⟨x, rfl⟩ := hT y
  have hx : x ∈ (S.res e).comap T := Subrepresentation.mem_comap.mpr hy
  exact ⟨⟨x, hx⟩, congrArg f (Subtype.ext (hT' ⟨x, hx⟩))⟩

end Subquotient

section Functions

variable {A A' : Type} [Group A] [Group A'] (e : A' ≃* A)

/-- **The composition with an isomorphism** `e : A' ≃ A` is an isomorphism from the functions on `A` to the functions on
`A'`, with the actions by right translation. The group `A'` acts on the functions on `A` through `e`. -/
noncomputable def rightTranslationCongr :
    Representation.Equiv ((rightTranslation A).comp e.toMonoidHom) (rightTranslation A') :=
  .mk (LinearEquiv.funCongrLeft ℂ ℂ e.toEquiv) fun g ↦ by
    ext φ x
    simp [LinearMap.funLeft]

/-- The isomorphism `rightTranslationCongr e` is the composition with `e`. -/
@[simp]
theorem rightTranslationCongr_apply (φ : A → ℂ) : rightTranslationCongr e φ = φ ∘ e := rfl

/-- The inverse of `rightTranslationCongr e` is the composition with the inverse of `e`. -/
@[simp]
theorem rightTranslationCongr_symm_apply (φ : A' → ℂ) : (rightTranslationCongr e).symm φ = φ ∘ e.symm := rfl

end Functions

end Functoriality
