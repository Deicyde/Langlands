/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.PinnedHom
public import Functoriality.Group.ZExtension.Basic

/-!
# The dual groups of a z-extension

Let `E → M` be a z-extension of groups over a field `F`: a surjection whose kernel is a central torus and a product of
Weil restrictions of the multiplicative group, such that the derived group of `E` is simply connected. On the dual side
the arrow goes in the other direction, and there is an exact sequence of complex algebraic groups with actions of the
Galois group of `F`

`1 → M̂ → Ê → 𝔾ₘ ^ T → 1`,

where `T` is a finite set on which the Galois group acts, and the Galois group permutes the coordinates of `𝔾ₘ ^ T`. The
torus `𝔾ₘ ^ T` is dual to the kernel of `E → M`.

## Main results

* `IsRootZExtension.exists_isShortExact`: the exact sequence, for a z-extension of root data.
* `IsZExtension.exists_pinnedHom`: the exact sequence, for a z-extension of groups.

The homomorphism `M̂ → Ê` is the pinned homomorphism of `Functoriality/Dual/PinnedHom.lean`. It is an inclusion of `M̂`
as a closed normal subgroup. Over a global function field it induces an injective L-homomorphism `^L M → ^L E`
(`DualGroup.PinnedHom.toLHom`, `DualGroup.PinnedHom.toLHom_injective`), and an L-homomorphism to `^L M` can be composed
with it. Conversely, `DualGroup.PinnedHom.mem_range_toLHom_iff` says which elements of `^L E` come from `^L M`: those
whose component in `Ê(ℂ)` has trivial image in `(ℂˣ) ^ T`.

That the derived group of `E` is simply connected is another property of `Ê`: the centre of `Ê` is a torus. This is
`IsZExtension.torus_center` in `Functoriality/Dual/Center.lean`.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

variable {F : Type} [Field F] {M E : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData M ι X Y} {D' : AbsoluteRootData E ι' X' Y'}

/-- **The dual groups of a z-extension of root data.** Let the morphism `f` from the root datum of `M` to the root datum
of `E` be a z-extension for the actions of the Galois group, and let `e` be the pinned homomorphism `M̂ → Ê` over `f`.
Then there are a finite set `T` with an action of the Galois group and a homomorphism `π : Ê → 𝔾ₘ ^ T` such that the
sequence `1 → M̂ → Ê → 𝔾ₘ ^ T → 1` is exact. The homomorphism `π` is equivariant if the Galois group acts on `𝔾ₘ ^ T` by
permutations of the coordinates; the characters of `𝔾ₘ ^ T` are the functions `T →₀ ℤ`. -/
theorem IsRootZExtension.exists_isShortExact {f : D.rootDatum.Hom D'.rootDatum}
    (h : IsRootZExtension f D.galoisAction D'.galoisAction) {Md : DualGroup D} {Ed : DualGroup D'}
    (e : DualGroup.PinnedHom f Md Ed) :
    ∃ (T : Type) (_ : Finite T) (_ : MulAction (Field.absoluteGaloisGroup F) T)
      (π : CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative (T →₀ ℤ))) ⟶ Ed.coord),
      CommHopfAlgCat.IsShortExact π e.coordHom ∧
      ∀ σ, π ≫ (Ed.action σ).asIso.hom = CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
        (Finsupp.mapDomain.addMonoidHom (σ • · : T → T)).toMultiplicative) ≫ π := by
  -- the characters `T →₀ ℤ` of the quotient are the kernel of the map on cocharacters
  obtain ⟨T, act, ⟨ε⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1 h.isPermutation_ker
  let ε' : (T →₀ ℤ) ≃ₗ[ℤ] _ := (MonoidAlgebra.coeffLinearEquiv ℤ).symm.trans ε.toLinearEquiv
  let q : (T →₀ ℤ) →ₗ[ℤ] Y' := (coweightIntertwiningMap f h.comp_eq).ker.toSubmodule.subtype ∘ₗ ε'.toLinearMap
  have hq : Function.Injective q := Subtype.val_injective.comp ε'.injective
  have hqf : Function.Exact q f.coweightMap := fun y ↦
    ⟨fun hy ↦ (ε'.surjective ⟨y, hy⟩).imp fun l hl ↦ congrArg Subtype.val hl, by
      rintro ⟨l, rfl⟩
      exact (ε' l).2⟩
  have : Module.Finite ℤ Y' := Module.Finite.equiv Ed.charEquiv.symm.toIntLinearEquiv
  have : Module.Finite ℤ (T →₀ ℤ) := Module.Finite.of_injective q hq
  have hT : Finite T := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := T))
  have : AddGroup.FG (T →₀ ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨π, hπ, hex⟩ := e.exists_isShortExact h.surjective (q := q.toAddMonoidHom) hq hqf
  refine ⟨T, hT, act, π, hex, fun σ ↦ Ed.comp_action_of_torusRestriction_eq hπ fun l ↦ ?_⟩
  exact congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining _ _ ε.toIntertwiningMap σ
    ((MonoidAlgebra.coeffLinearEquiv ℤ).symm l))

/-- **The dual groups of a z-extension.** Let `E → M` be a z-extension of groups over `F`, let `D` and `D'` be absolute
root data of `M` and `E`, and let `M̂` and `Ê` be dual groups for them. Then `E → M` induces a z-extension `f` of root
data, and the pinned homomorphism `e : M̂ → Ê` over `f` is the inclusion of a closed normal subgroup that commutes with
the actions of the Galois group. The quotient is a torus `𝔾ₘ ^ T` for a finite set `T` with an action of the Galois
group, and the quotient map `π` is equivariant if the Galois group acts on `𝔾ₘ ^ T` by permutations of the
coordinates. -/
theorem IsZExtension.exists_pinnedHom {p : M ⟶ E} (h : IsZExtension p) (Md : DualGroup D) (Ed : DualGroup D') :
    ∃ (f : D.rootDatum.Hom D'.rootDatum) (e : DualGroup.PinnedHom f Md Ed),
      IsInducedRootHom p D D' f ∧ IsRootZExtension f D.galoisAction D'.galoisAction ∧
      (∀ σ, (Ed.action σ).asIso.hom ≫ e.coordHom = e.coordHom ≫ (Md.action σ).asIso.hom) ∧
      ∃ (T : Type) (_ : Finite T) (_ : MulAction (Field.absoluteGaloisGroup F) T)
        (π : CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative (T →₀ ℤ))) ⟶ Ed.coord),
        CommHopfAlgCat.IsShortExact π e.coordHom ∧
        ∀ σ, π ≫ (Ed.action σ).asIso.hom = CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
          (Finsupp.mapDomain.addMonoidHom (σ • · : T → T)).toMultiplicative) ≫ π := by
  obtain ⟨f, hf, hb, hz⟩ := h.exists_isRootZExtension D D'
  let e := DualGroup.pinnedHom hb Md Ed
  exact ⟨f, e, hf, hz, fun σ ↦ e.action_comp (hz.comp_eq σ), hz.exists_isShortExact e⟩

end Functoriality
