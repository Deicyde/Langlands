/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ZExtension.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.ZExtension.InducedTorus
import Functoriality.Group.ZExtension.RootDatumHom
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The absolute root datum does not depend on the choices

An absolute root datum `D : AbsoluteRootData H ι X Y` of a connected reductive group `G = Spec H` over a field `k`
consists of a torus of `G` that is maximal over the algebraic closure, a root datum whose weights are identified with
the characters of this torus, and a base. The absolute Galois group acts on the based root datum
(`TauCeti.AbsoluteRootData.galoisAction`).

* `exists_equiv_rootDatum`: any two absolute root data of `G` are isomorphic, by an isomorphism of root data that maps
  the base to the base and is equivariant for the Galois group. So every property that can be expressed by the based
  root datum and the action of the Galois group is a property of `G`.
* `existsUnique_equiv_rootDatum`: this isomorphism is canonical. It is the only one that maps the base to the base and
  that is given by a conjugation in `G` over the algebraic closure on the characters of the two tori.
* `absoluteRootDataOfEquiv`: conversely, an absolute root datum of `G` can be moved to every isomorphic root datum. As
  an application, the root datum can be found in the universe of `k` (`exists_absoluteRootData_equiv`).

The file `Functoriality/Dual/RootDataIso.lean` has the same comparison in the form in which it is used for dual groups,
as an isomorphism `RootDataIso` that is inner (`exists_rootDataIso_isInner`). There the characters of the torus have to
live in the universe of `k`. The version here has no condition on universes, and it is stated for the same notion of
induced maps as for homomorphisms between two groups.

The first statement is the case of the trivial central torus in `Functoriality.exists_rootHom_of_isShortExact`. The
proof there uses that the maximal tori of `G` over the algebraic closure are conjugate. The conjugation identifies their
characters, the roots, and the automorphisms that are induced by the normalizers. A finite group contains at most one
reflection that maps a given vector to its negative, so the coroots correspond to each other as well.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι ι' X Y X' Y' : Type*} [AddCommGroup X]
  [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']

/-- The simple roots of the image of a base under an isomorphism of root data. -/
private theorem support_base_map {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} (e : P.Equiv P') (b : P.Base) :
    (b.map e).support = b.support.map e.indexEquiv.toEmbedding := by
  classical
  rw [RootPairing.Base.support_map_eq]
  ext i
  simp [← Equiv.eq_symm_apply]

/-- The identity is a central extension by the trivial group. -/
private theorem isShortExact_id_mkQuotient_augmentation (A : _root_.CommHopfAlgCat.{u} k) :
    CommHopfAlgCat.kernelHopfIdeal (𝟙 A) = HopfIdeal.augmentation k A ∧
      CommHopfAlgCat.IsShortExact (𝟙 A) (CommHopfAlgCat.mkQuotient A (HopfIdeal.augmentation k A)) := by
  have hker : CommHopfAlgCat.kernelHopfIdeal (𝟙 A) = HopfIdeal.augmentation k A :=
    CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ Function.surjective_id
  exact ⟨hker,
    hker ▸ CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal (𝟙 A) (.of_bijective Function.bijective_id)⟩

/-- **The absolute root datum of a reductive group does not depend on the choices.** For two absolute root data `D` and
`D'` of the same group there is an isomorphism `e` of root data with the following properties.

* It is induced by the identity of the group: there is a point `g` of the group over the algebraic closure such that `e`
  maps a character `χ` of the torus of `D` to the character `t ↦ χ (g t g⁻¹)` of the torus of `D'`.
* It maps the base to the base.
* It is equivariant for the actions of the Galois group on the based root data.

By `existsUnique_equiv_rootDatum` there is only one such isomorphism. -/
theorem exists_equiv_rootDatum (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H ι' X' Y') :
    ∃ e : D.rootDatum.Equiv D'.rootDatum, IsInducedRootHom (𝟙 H) D D' e.toHom ∧ D'.base = D.base.map e ∧
      ∀ σ x, e.weightEquiv (D.galoisAction σ • x) = D'.galoisAction σ • e.weightEquiv x := by
  obtain ⟨hker, h⟩ := isShortExact_id_mkQuotient_augmentation H.obj
  obtain ⟨f, r, hfi, -, hb, hf, hinj, hexact, -, -⟩ := exists_rootHom_of_isShortExact (M := H) (E := H)
    (N := FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.augmentation k H.obj)) (p := 𝟙 H)
    (i := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.augmentation k H.obj)))
    h (hker ▸ CommHopfAlgCat.isCentral_augmentation H.obj)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_augmentation H) D D'
  -- the trivial group has no characters, so the map between the characters of the two tori is bijective
  have hsub := subsingleton_additiveCharacterGroup_quotient_augmentation H.obj
  have hsurj : Function.Surjective f.weightMap := fun x ↦ (hexact x).1 (hsub.elim _ _)
  let e : D.rootDatum.Equiv D'.rootDatum :=
    { f with
      bijective_weightMap := ⟨hinj, hsurj⟩
      bijective_coweightMap := rootHom_coweightMap_bijective ⟨hinj, hsurj⟩ }
  exact ⟨e, hfi, RootPairing.Base.ext (hb.trans (support_base_map e _).symm),
    fun σ x ↦ LinearMap.congr_fun (congrArg RootPairing.Hom.weightMap (hf σ)) x⟩

/-- **The isomorphism between two absolute root data is canonical.** For two absolute root data `D` and `D'` of the same
group there is exactly one isomorphism of root data that is induced by the identity of the group and maps the base to
the base. -/
theorem existsUnique_equiv_rootDatum (D : AbsoluteRootData H ι X Y) (D' : AbsoluteRootData H ι' X' Y') :
    ∃! e : D.rootDatum.Equiv D'.rootDatum, IsInducedRootHom (𝟙 H) D D' e.toHom ∧ D'.base = D.base.map e := by
  obtain ⟨e, he, hb, -⟩ := exists_equiv_rootDatum D D'
  refine ⟨e, ⟨he, hb⟩, fun e' ⟨he', hb'⟩ ↦ ?_⟩
  have h : e'.toHom = e.toHom := IsInducedRootHom.eq_of_support_eq (p := 𝟙 H)
    (N := FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.augmentation k H.obj))
    (i := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.augmentation k H.obj)))
    (isShortExact_id_mkQuotient_augmentation H.obj).2 (HopfIdeal.torusCommHopfAlgProperty_quotient_augmentation H)
    he' he ((congrArg RootPairing.Base.support hb').trans (support_base_map e' _))
    ((congrArg RootPairing.Base.support hb).trans (support_base_map e _))
  exact RootPairing.Equiv.ext (congrArg RootPairing.Hom.weightMap h) (congrArg RootPairing.Hom.coweightMap h)
    (congrArg RootPairing.Hom.indexEquiv h)

/-- **Transport of an absolute root datum** along an isomorphism `e` of root data. The torus stays the same, the base is
the image of the base, and the identification of the weights with the characters of the torus is composed with `e⁻¹`. -/
noncomputable def absoluteRootDataOfEquiv (D : AbsoluteRootData H ι X Y) {P : RootDatum ι' X' Y'}
    (e : D.rootDatum.Equiv P) : AbsoluteRootData H ι' X' Y' where
  reductive := D.reductive
  torus := D.torus
  isMaximalTorus_baseChange := D.isMaximalTorus_baseChange
  rootDatum := P
  isReduced := e.isReduced
  base := D.base.map e
  characterEquiv := e.weightEquiv.symm.trans D.characterEquiv
  image_range_root := by
    have h (i : ι) : e.weightEquiv.symm (P.root (e.indexEquiv i)) = D.rootDatum.root i := by
      rw [LinearEquiv.symm_apply_eq]
      exact (RootPairing.Hom.root_weightMap_apply _ _ i e.toHom).symm
    rw [← D.image_range_root, ← e.indexEquiv.surjective.range_comp, ← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ congrArg D.characterEquiv (h i))
  exists_reflection i := by
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective i
    obtain ⟨w, hw, h⟩ := D.exists_reflection i
    refine ⟨w, hw, fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.weightEquiv.surjective x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← e.weightEquiv_reflection]
    exact h x
  splittingField := D.splittingField
  split := D.split

section

variable (D : AbsoluteRootData H ι X Y) {P : RootDatum ι' X' Y'} (e : D.rootDatum.Equiv P)

/-- The root datum of the transported absolute root datum. -/
@[simp]
theorem rootDatum_absoluteRootDataOfEquiv : (absoluteRootDataOfEquiv D e).rootDatum = P := rfl

/-- The base of the transported absolute root datum. -/
@[simp]
theorem base_absoluteRootDataOfEquiv : (absoluteRootDataOfEquiv D e).base = D.base.map e := rfl

/-- The characters that belong to the weights of the transported absolute root datum. -/
@[simp]
theorem characterEquiv_absoluteRootDataOfEquiv (x : X) :
    (absoluteRootDataOfEquiv D e).characterEquiv (e.weightMap x) = D.characterEquiv x :=
  congrArg D.characterEquiv (e.weightEquiv_symm_weightMap x)

/-- The transported absolute root datum has the same torus, so the isomorphism `e` is induced by the identity of the
group. -/
theorem isInducedRootHom_absoluteRootDataOfEquiv :
    IsInducedRootHom (𝟙 H) D (absoluteRootDataOfEquiv D e) e.toHom :=
  ⟨_, isCharacterPullback_id D.torus, fun x ↦ congrArg Additive.toMul (characterEquiv_absoluteRootDataOfEquiv D e x)⟩

/-- The isomorphism `e` is equivariant for the actions of the Galois group on the two based root data. -/
theorem galoisAction_absoluteRootDataOfEquiv_smul (σ : Field.absoluteGaloisGroup k) (x : X) :
    (absoluteRootDataOfEquiv D e).galoisAction σ • e.weightEquiv x = e.weightEquiv (D.galoisAction σ • x) := by
  obtain ⟨e', he', hb', h⟩ := exists_equiv_rootDatum D (absoluteRootDataOfEquiv D e)
  obtain rfl := (existsUnique_equiv_rootDatum D (absoluteRootDataOfEquiv D e)).unique
    ⟨isInducedRootHom_absoluteRootDataOfEquiv D e, rfl⟩ ⟨he', hb'⟩
  exact (h σ x).symm

end

/-- Every absolute root datum of a group over a field `k` is isomorphic to one whose root datum lives in the universe of
`k`. -/
theorem exists_absoluteRootData_equiv (D : AbsoluteRootData H ι X Y) :
    ∃ (ι' X' Y' : Type u) (_ : AddCommGroup X') (_ : AddCommGroup Y') (D' : AbsoluteRootData H ι' X' Y'),
      Nonempty (D.rootDatum.Equiv D'.rootDatum) := by
  -- the roots and the weights are given by characters of the torus
  let f : ι ≃ D.torus.absoluteRoots D.isTorus := .ofBijective
    (fun i ↦ ⟨D.characterEquiv (D.rootDatum.root i), D.mem_absoluteRoots_iff.2 ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ D.rootDatum.root.injective (D.characterEquiv.injective (congrArg Subtype.val h)), fun ⟨χ, hχ⟩ ↦
      (D.mem_absoluteRoots_iff.1 hχ).imp fun i h ↦ Subtype.ext h⟩
  exact ⟨_, _, _, inferInstance, inferInstance,
    absoluteRootDataOfEquiv D (D.rootDatum.equivMapDual f D.characterEquiv), ⟨D.rootDatum.equivMapDual f _⟩⟩

end Functoriality
