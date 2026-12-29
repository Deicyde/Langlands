/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ZExtension.MaximalTorus
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.ZExtension.RootDatumHom
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# The absolute root datum along a central extension by a torus

Let `E → M` be a homomorphism of connected reductive groups over a field `k`, and let `D` and `D'` be absolute root data
of `M` and `E`, with tori `S ⊆ M` and `T ⊆ E`. This file defines when a morphism `f` from the root datum of `M` to the
one of `E` is *induced* by `E → M` (`IsInducedRootHom`): on characters it is the pull-back along `T → S`, after a
conjugation over the algebraic closure of `k` that moves `T` into the inverse image of `S`.

If `E → M` is surjective and its kernel is a torus `N` that is central in `E`, then there is exactly one induced
morphism that maps the base to the base. It has all the properties that one expects.

## Main definitions and results

* `IsInducedRootHom p D D' f`, with `isInducedRootHom_id` and `IsInducedRootHom.comp`.
* `exists_rootHom_of_isShortExact`: there is an induced morphism that maps the base to the base. It is equivariant for
  the actions of the Galois group on the based root data, and it belongs to an exact sequence
  `0 → X → X' → X^*(N) → 0` of character lattices with an action of the Galois group.
* `IsInducedRootHom.eq_of_support_eq`: it is unique.
* `exists_mem_weylGroup_characterEquiv_smul`, `exists_mem_absoluteWeylGroup_characterEquiv_smul`: the absolute Weyl
  group, whose elements are given by points of the normalizer of the maximal torus, is the Weyl group of the absolute
  root datum.

There are two applications. For an induced torus `N` it is the comparison between z-extensions of groups and of root
data in `Functoriality/Group/ZExtension/Basic.lean`. For the trivial group `N` it says that the absolute root datum of a
group does not depend on the choices; this is in `Functoriality/Group/AbsoluteRootDatum.lean`.

The proof combines two results. `Functoriality/Group/ZExtension/MaximalTorus.lean` has the statement for the characters
of the two maximal tori, and `Functoriality/Group/ZExtension/RootDatumHom.lean` shows that this is enough for a morphism
of root data.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

universe u

/-! ### The absolute Weyl group -/

/-- **The Weyl group of a diagonalizable subgroup is the Weyl group of its root datum.** Let `T` be a closed
diagonalizable subgroup with characters `C` of a smooth connected group over a field, and let `P` be a root datum with a
base whose weights are identified with `C`, such that the roots are the nontrivial weights of `T` on the Lie algebra and
the reflections come from the normalizer of `T`. Then all automorphisms of `C` that come from the normalizer are
elements of the Weyl group of `P`. -/
private theorem exists_mem_weylGroup_smul_eq {K A C : Type u} [Field K] [CommRing A] [HopfAlgebra K A] [CommGroup C]
    [Algebra.Smooth K A] [ConnectedSpace (PrimeSpectrum A)]
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {π : A →ₐc[K] MonoidAlgebra K C} (hπ : Function.Surjective π)
    {P : RootDatum ι X Y} (b : P.Base) (c : X ≃ₗ[ℤ] Additive C)
    (hroots : c '' Set.range P.root = Additive.toMul ⁻¹' Derivation.nontrivialAdjointWeights π)
    (hrefl : ∀ i, ∃ w ∈ BialgHom.weylGroup π hπ, ∀ x, (c (P.reflection i x)).toMul = w (c x).toMul)
    {w : MulAut C} (hw : w ∈ BialgHom.weylGroup π hπ) :
    ∃ v ∈ P.weylGroup, ∀ x, (c (v • x)).toMul = w (c x).toMul := by
  -- transport the root datum to the characters
  obtain ⟨Q, e, he⟩ : ∃ (Q : RootDatum ι (Additive C) (Module.Dual ℤ (Additive C))) (e : P.Equiv Q),
      ∀ x, e.weightEquiv x = c x := ⟨P.mapDual (.refl ι) c, P.equivMapDual (.refl ι) c, fun x ↦ by simp⟩
  have hroot (i : ι) : Q.root (e.indexEquiv i) = c (P.root i) := by
    rw [← he]
    exact (RootPairing.Hom.root_weightMap_apply _ _ i e.toHom).symm
  have h := BialgHom.weylGroup_eq_map_weylGroup (M := Additive C) (P := Q) (π := π) (hπ := hπ) (b.map e) ?_ ?_
  · have hw' : w ∈ Q.weylGroup.map (MulDistribMulAction.toMulAut Q.Aut (Multiplicative (Additive C))) := h ▸ hw
    obtain ⟨v, hv, rfl⟩ := hw'
    refine ⟨e.weylGroupEquiv.symm ⟨v, hv⟩, (e.weylGroupEquiv.symm ⟨v, hv⟩).2, fun x ↦ ?_⟩
    have h₁ := e.weylGroupEquiv_smul (e.weylGroupEquiv.symm ⟨v, hv⟩) x
    rw [MulEquiv.apply_symm_apply, he] at h₁
    exact congrArg Additive.toMul (h₁.trans (he _)).symm
  · ext χ
    have hχ : Additive.ofMul χ ∈ c '' Set.range P.root ↔ χ ∈ Derivation.nontrivialAdjointWeights π := by
      rw [hroots]
      rfl
    refine hχ.symm.trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨e.indexEquiv i, congrArg Additive.toMul ((hroot i).trans hi)⟩
    · rintro ⟨i, hi⟩
      obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
      exact ⟨_, ⟨i, rfl⟩, (hroot i).symm.trans (congrArg Additive.ofMul hi)⟩
  · intro i
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
    obtain ⟨w, hw, h⟩ := hrefl i
    have hi : (MulDistribMulAction.toMulAut Q.Aut (Multiplicative (Additive C))
        (RootPairing.Equiv.reflection Q (e.indexEquiv i)) : MulAut C) = w := MulEquiv.ext fun χ ↦ by
      obtain ⟨x, rfl⟩ : ∃ x, (c x).toMul = χ :=
        ⟨c.symm (.ofMul χ), congrArg Additive.toMul (c.apply_symm_apply _)⟩
      have h₁ := e.weightEquiv_reflection i x
      rw [he, he] at h₁
      exact (congrArg Additive.toMul h₁.symm).trans (h x)
    rw [← hi] at hw
    exact hw

section

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y]

/-- **The absolute Weyl group is the Weyl group of the absolute root datum**: the automorphisms of the characters of the
torus that are induced by its normalizer are the elements of the Weyl group of the root datum. -/
theorem exists_mem_weylGroup_characterEquiv_smul (D : AbsoluteRootData H ι X Y)
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus))}
    (hw : w ∈ D.torus.absoluteWeylGroup D.isTorus) :
    ∃ v ∈ D.rootDatum.weylGroup, ∀ x, (D.characterEquiv (v • x)).toMul = w (D.characterEquiv x).toMul := by
  have := reductiveCommHopfAlgProperty.smooth D.reductive
  have := (reductiveCommHopfAlgProperty.geometricallyConnected D.reductive).connectedSpace_algebraicClosureBaseChange
  rw [HopfIdeal.absoluteWeylGroup_def] at hw
  refine exists_mem_weylGroup_smul_eq _ D.base D.characterEquiv ?_ (fun i ↦ ?_) hw
  · exact D.image_range_root.trans (Set.ext fun χ ↦ HopfIdeal.mem_absoluteRoots_iff _ _)
  · have h := D.exists_reflection i
    rw [HopfIdeal.absoluteWeylGroup_def] at h
    exact h

/-- The elements of the Weyl group of the absolute root datum are induced by the normalizer of the torus. This is the
converse of `exists_mem_weylGroup_characterEquiv_smul`. -/
theorem exists_mem_absoluteWeylGroup_characterEquiv_smul (D : AbsoluteRootData H ι X Y) {v : D.rootDatum.Aut}
    (hv : v ∈ D.rootDatum.weylGroup) : ∃ w ∈ D.torus.absoluteWeylGroup D.isTorus,
      ∀ x, (D.characterEquiv (v • x)).toMul = w (D.characterEquiv x).toMul := by
  induction hv using RootPairing.weylGroup.induction with
  | mem i => exact D.exists_reflection i
  | one => exact ⟨1, one_mem _, fun x ↦ by rw [one_smul, MulAut.one_apply]⟩
  | mul v₁ v₂ _ _ h₁ h₂ =>
    obtain ⟨w₁, hw₁, h₁⟩ := h₁
    obtain ⟨w₂, hw₂, h₂⟩ := h₂
    exact ⟨w₁ * w₂, mul_mem hw₁ hw₂, fun x ↦ by rw [mul_smul, h₁, h₂, MulAut.mul_apply]⟩

/-- An element of the weight lattice is a root if and only if its character is an absolute root. -/
private theorem characterEquiv_mem_absoluteRoots_iff (D : AbsoluteRootData H ι X Y) (x : X) :
    D.characterEquiv x ∈ D.torus.absoluteRoots D.isTorus ↔ x ∈ Set.range D.rootDatum.root := by
  rw [D.mem_absoluteRoots_iff]
  simp only [D.characterEquiv.injective.eq_iff, Set.mem_range]

end

/-! ### Morphisms of root data that are induced by a homomorphism of groups -/

section Induced

variable {k : Type u} [Field k] {M E E' N : FiniteTypeCommHopfAlgCat.{u, u} k} {p : M ⟶ E} {p' : E ⟶ E'} {i : E ⟶ N}
  {ι ι' ι'' X Y X' Y' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup X''] [AddCommGroup Y'']

/-- **Induced morphisms of root data.** Let `E → M` be a homomorphism of connected reductive groups over the field `k`,
given by `p : M ⟶ E`, and let `D` and `D'` be absolute root data of `M` and `E`, with tori `S` and `T`. A morphism `f`
from the root datum of `M` to the one of `E` is *induced* by `E → M` if its map on characters is a pull-back
`X^*(S) → X^*(T)` of characters along `E → M` in the sense of `IsCharacterPullback`: there is a point `g` of `E` over
the algebraic closure such that `f` maps a character `χ` of `S` to the character of `T` that maps `t` to the value of
`χ` at the image of `g t g⁻¹`. -/
def IsInducedRootHom (p : M ⟶ E) (D : AbsoluteRootData M ι X Y) (D' : AbsoluteRootData E ι' X' Y')
    (f : D.rootDatum.Hom D'.rootDatum) : Prop :=
  ∃ e, IsCharacterPullback p D.torus D'.torus e ∧
    ∀ x, (D'.characterEquiv (f.weightMap x)).toMul = e (D.characterEquiv x).toMul

/-- The identity of a group induces the identity of its absolute root datum. -/
theorem isInducedRootHom_id (D : AbsoluteRootData M ι X Y) : IsInducedRootHom (𝟙 M) D D (.id _) :=
  ⟨_, isCharacterPullback_id _, fun _ ↦ rfl⟩

/-- **Induced morphisms of root data can be composed.** Let `E' → E → M` be homomorphisms of connected reductive groups,
where `E' → E` is surjective. The composition of a morphism that is induced by `E → M` with one that is induced by
`E' → E` is induced by `E' → M`. -/
theorem IsInducedRootHom.comp {D : AbsoluteRootData M ι X Y} {D' : AbsoluteRootData E ι' X' Y'}
    {D'' : AbsoluteRootData E' ι'' X'' Y''} {f : D.rootDatum.Hom D'.rootDatum} {f' : D'.rootDatum.Hom D''.rootDatum}
    (hp' : Function.Injective p'.hom.hom) (hf : IsInducedRootHom p D D' f) (hf' : IsInducedRootHom p' D' D'' f') :
    IsInducedRootHom (p ≫ p') D D'' (f'.comp f) := by
  obtain ⟨e, he, h⟩ := hf
  obtain ⟨e', he', h'⟩ := hf'
  exact ⟨e'.comp e, he.comp hp' he', fun x ↦ (h' _).trans (congrArg e' (h x))⟩

/-- **The induced morphism of based root data is unique.** Let `1 → N → E → M → 1` be an exact sequence of affine groups
over `k`, where `N` is a torus. Then there is at most one morphism between the absolute root data of `M` and `E` that is
induced by `E → M` and maps the base to the base. -/
theorem IsInducedRootHom.eq_of_support_eq (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hN : torusCommHopfAlgProperty k N) {D : AbsoluteRootData M ι X Y} {D' : AbsoluteRootData E ι' X' Y'}
    {f f' : D.rootDatum.Hom D'.rootDatum} (hf : IsInducedRootHom p D D' f) (hf' : IsInducedRootHom p D D' f')
    (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding)
    (hb' : D'.base.support = D.base.support.map f'.indexEquiv.toEmbedding) : f = f' := by
  have := D.finite_index
  obtain ⟨e, he, hfe⟩ := hf
  obtain ⟨e', he', hfe'⟩ := hf'
  obtain ⟨w, hw, h₁⟩ := he.exists_mem_absoluteWeylGroup h hN D.isMaximalTorus_baseChange D'.isMaximalTorus_baseChange
    D'.isTorus he'
  obtain ⟨v, hv, h₂⟩ := exists_mem_weylGroup_characterEquiv_smul D' hw
  exact rootHom_eq_of_support_eq D.base D'.base hb hb'
    ⟨v, hv, fun x ↦ D'.characterEquiv.injective (Additive.toMul.injective (by rw [hfe', h₁, ← hfe, h₂]))⟩

end Induced

/-! ### Central extensions by tori -/

/-- The automorphisms of a lattice that is identified with a group of characters. -/
private def mulAutEquiv {X C : Type*} [AddCommGroup X] [CommGroup C] (c : X ≃ₗ[ℤ] Additive C) :
    (X ≃ₗ[ℤ] X) ≃* MulAut C where
  toFun f := MulEquiv.toAdditive.symm ((c.symm.trans f).trans c).toAddEquiv
  invFun w := (c.trans (MulEquiv.toAdditive w).toIntLinearEquiv).trans c.symm
  left_inv f := by ext; simp
  right_inv w := by ext; simp
  map_mul' f g := by ext; simp

/-- A finite group of automorphisms of the characters is a finite group of automorphisms of the lattice. -/
private theorem finite_comap_mulAutEquiv {X C : Type*} [AddCommGroup X] [CommGroup C] (c : X ≃ₗ[ℤ] Additive C)
    (W : Subgroup (MulAut C)) [Finite W] : Finite (W.comap (mulAutEquiv c).toMonoidHom) :=
  ((W : Set (MulAut C)).toFinite.preimage (mulAutEquiv c).injective.injOn).to_subtype

/-- The automorphism of the lattice that belongs to an automorphism of the group of characters. -/
private theorem apply_mulAutEquiv_symm {X C : Type*} [AddCommGroup X] [CommGroup C] (c : X ≃ₗ[ℤ] Additive C)
    (w : MulAut C) (x : X) : c ((mulAutEquiv c).symm w x) = .ofMul (w (c x).toMul) :=
  c.apply_symm_apply _

variable {k : Type u} [Field k] {M E N : FiniteTypeCommHopfAlgCat.{u, u} k} {p : M ⟶ E} {i : E ⟶ N}
  {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']

/-- **The absolute root datum along a central extension by a torus.** Let `1 → N → E → M → 1` be an exact sequence of
affine groups over `k`, where `N` is a torus and central in `E`. Let `D` and `D'` be absolute root data of `M` and `E`,
with tori `S` and `T`, and with character lattices `X` and `X'`. Then `N` is contained in `T`, and there is a morphism
`f` from the root datum of `M` to the one of `E` with the following properties.

* It is induced by `E → M`, and it maps the base to the base. By `IsInducedRootHom.eq_of_support_eq` there is only one
  such morphism.
* It is equivariant for the actions of the Galois group on the based root data.
* The sequence `0 → X → X' → X^*(N) → 0` of `f` and the restriction of characters from `T` to `N` is exact, and the
  second map is equivariant for the Galois group as well. -/
theorem exists_rootHom_of_isShortExact (h : CommHopfAlgCat.IsShortExact p.hom i.hom)
    (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral) (hN : torusCommHopfAlgProperty k N)
    (D : AbsoluteRootData M ι X Y) (D' : AbsoluteRootData E ι' X' Y') :
    ∃ (f : D.rootDatum.Hom D'.rootDatum) (r : CommHopfAlgCat.quotient E.obj D'.torus ⟶ N.obj),
      IsInducedRootHom p D D' f ∧ CommHopfAlgCat.mkQuotient E.obj D'.torus ≫ r = i.hom ∧
      D'.base.support = D.base.support.map f.indexEquiv.toEmbedding ∧
      (∀ σ, f.comp (D.galoisAction σ).toHom = (D'.galoisAction σ).toHom.comp f) ∧
      Function.Injective f.weightMap ∧
      Function.Exact f.weightMap (CommHopfAlgCat.additiveCharacterMap r ∘ₗ D'.characterEquiv.toLinearMap) ∧
      Function.Surjective (CommHopfAlgCat.additiveCharacterMap r) ∧
      ∀ σ x, CommHopfAlgCat.additiveCharacterMap r (D'.characterEquiv (D'.galoisAction σ • x)) =
        σ • CommHopfAlgCat.additiveCharacterMap r (D'.characterEquiv x) := by
  have := D.finite_index
  obtain ⟨e, r₀, hep, hri, he, hr₀, her₀, hroots, hweyl, hgal⟩ := exists_characterMap_of_isShortExact h hc hN
    D.isMaximalTorus_baseChange D'.isMaximalTorus_baseChange D.isTorus D'.isTorus
  -- the maps on characters, in terms of the lattices of the root data
  let l : X →ₗ[ℤ] X' := D'.characterEquiv.symm.toLinearMap ∘ₗ e.toAdditive.toIntLinearMap ∘ₗ
    D.characterEquiv.toLinearMap
  have hl (x : X) : (D'.characterEquiv (l x)).toMul = e (D.characterEquiv x).toMul :=
    congrArg Additive.toMul (D'.characterEquiv.apply_symm_apply _)
  let r : X' →ₗ[ℤ] CommHopfAlgCat.additiveCharacterGroup N.obj :=
    CommHopfAlgCat.additiveCharacterMap r₀ ∘ₗ D'.characterEquiv.toLinearMap
  have hr (x : X') : (r x).toMul = CommHopfAlgCat.geometricCharacterMap r₀ (D'.characterEquiv x).toMul :=
    CommHopfAlgCat.toMul_additiveCharacterMap r₀ _
  have hinj : Function.Injective l := fun x y hxy ↦
    D.characterEquiv.injective (Additive.toMul.injective (he (by rw [← hl, ← hl, hxy])))
  have hsurj : Function.Surjective r := fun χ ↦ by
    obtain ⟨χ', hχ'⟩ := hr₀ χ.toMul
    obtain ⟨x, hx⟩ := D'.characterEquiv.surjective (.ofMul χ')
    exact ⟨x, Additive.toMul.injective (by rw [hr, hx, toMul_ofMul, hχ'])⟩
  have hexact : Function.Exact l r := fun x ↦ by
    rw [← Additive.toMul.injective.eq_iff, hr, toMul_zero, ← MonoidHom.mem_ker, ← her₀]
    constructor
    · rintro ⟨χ, hχ⟩
      obtain ⟨y, hy⟩ := D.characterEquiv.surjective (.ofMul χ)
      exact ⟨y, D'.characterEquiv.injective (Additive.toMul.injective (by rw [hl, hy, toMul_ofMul, hχ]))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hl y).symm⟩
  -- the reflections are elements of finite groups that correspond to each other, so the coroots are respected
  have := finite_comap_mulAutEquiv D.characterEquiv (D.torus.absoluteWeylGroup D.isTorus)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : D.rootDatum.Hom D'.rootDatum, f₀.weightMap = l := by
    refine exists_rootHom_of_reflection_mem hinj ?_
      ((D.torus.absoluteWeylGroup D.isTorus).comap (mulAutEquiv D.characterEquiv).toMonoidHom) (fun i ↦ ?_) fun j ↦ ?_
    · ext x
      rw [← characterEquiv_mem_absoluteRoots_iff D', ← ofMul_toMul (D'.characterEquiv x), hroots]
      constructor
      · rintro ⟨-, ⟨i, rfl⟩, rfl⟩
        exact ⟨_, (characterEquiv_mem_absoluteRoots_iff D _).2 ⟨i, rfl⟩, (hl _).symm⟩
      · rintro ⟨χ, hχ, h⟩
        obtain ⟨y, hy⟩ := D.characterEquiv.surjective (.ofMul χ)
        rw [← hy] at hχ
        refine ⟨y, (characterEquiv_mem_absoluteRoots_iff D y).1 hχ, D'.characterEquiv.injective ?_⟩
        exact Additive.toMul.injective (by rw [hl, hy, toMul_ofMul, h])
    · obtain ⟨w, hw, h⟩ := D.exists_reflection i
      have h' : D.rootDatum.reflection i = (mulAutEquiv D.characterEquiv).symm w :=
        LinearEquiv.ext fun x ↦ D.characterEquiv.injective <| Additive.toMul.injective <| by
          rw [h, apply_mulAutEquiv_symm, toMul_ofMul]
      rw [Subgroup.mem_comap, h']
      exact ((mulAutEquiv D.characterEquiv).apply_symm_apply w).symm ▸ hw
    · obtain ⟨w', hw', h⟩ := D'.exists_reflection j
      obtain ⟨w, hw, hww'⟩ := hweyl w' hw'
      refine ⟨(mulAutEquiv D.characterEquiv).symm w, ?_, fun x ↦ ?_⟩
      · rw [Subgroup.mem_comap]
        exact ((mulAutEquiv D.characterEquiv).apply_symm_apply w).symm ▸ hw
      · refine D'.characterEquiv.injective (Additive.toMul.injective ?_)
        rw [hl, h, hl, apply_mulAutEquiv_symm, toMul_ofMul, hww']
  -- the map on characters is equivariant up to the Weyl group
  have hν (σ : Field.absoluteGaloisGroup k) : ∃ w ∈ D'.rootDatum.weylGroup, ∀ x,
      D'.torusGaloisAction σ • f₀.weightMap x = w • f₀.weightMap (D.torusGaloisAction σ • x) := by
    obtain ⟨w, hw, h⟩ := hgal σ
    obtain ⟨v, hv, hvw⟩ := exists_mem_weylGroup_characterEquiv_smul D' hw
    refine ⟨v, hv, fun x ↦ D'.characterEquiv.injective (Additive.toMul.injective ?_)⟩
    rw [hf₀, hvw, hl, D.characterEquiv_torusGaloisAction_smul, D'.characterEquiv_torusGaloisAction_smul,
      CommHopfAlgCat.toMul_smul, CommHopfAlgCat.toMul_smul, hl, h]
  have : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup N.obj) :=
    TorusCommHopfAlgCat.additiveCharacterGroup_module_free ⟨N, hN⟩
  obtain ⟨f, hf, hb, ⟨v, hv, hfv⟩, hfμ⟩ := exists_rootHom_comp_eq
    (rootHom_coweightMap_surjective (hf₀ ▸ hinj) hsurj (hf₀ ▸ hexact)) D.base D'.base hν D.galoisAction_mem_basedAut
    D'.galoisAction_mem_basedAut D.exists_weylGroup_mul_eq_galoisAction D'.exists_weylGroup_mul_eq_galoisAction
  -- the Weyl group acts trivially modulo the characters of `M`
  have hr₁ (j : ι') : r (D'.rootDatum.root j) = 0 := by
    obtain ⟨i, rfl⟩ := f₀.indexEquiv.surjective j
    rw [← f₀.root_weightMap_apply, hf₀]
    exact hexact.apply_apply_eq_zero _
  refine ⟨f, r₀, ?_, hri, ?_, hfμ, rootHom_weightMap_injective hf, fun x ↦ ?_, ?_, fun σ x ↦ ?_⟩
  · obtain ⟨w, hw, h⟩ := exists_mem_absoluteWeylGroup_characterEquiv_smul D' hv
    exact ⟨_, hep.comp_of_mem_absoluteWeylGroup D'.isTorus hw, fun x ↦ by rw [hfv, h, hf₀, hl]; rfl⟩
  · rw [← hb, support_rootHomBase]
  · change r x = 0 ↔ _
    rw [← map_smul_eq_of_mem_weylGroup hr₁ (inv_mem hv), hexact]
    refine exists_congr fun y ↦ ?_
    rw [hfv, hf₀, eq_inv_smul_iff]
  · exact Function.Surjective.of_comp (g := D'.characterEquiv) hsurj
  · obtain ⟨w, hw, h⟩ := D'.exists_weylGroup_mul_eq_galoisAction σ
    change r _ = _
    rw [← h, mul_smul, map_smul_eq_of_mem_weylGroup hr₁ hw]
    change CommHopfAlgCat.additiveCharacterMap r₀ (D'.characterEquiv _) = _
    rw [D'.characterEquiv_torusGaloisAction_smul, CommHopfAlgCat.additiveCharacterMap_smul]

end Functoriality
