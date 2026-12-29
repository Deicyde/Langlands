/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ZExtension.AbsoluteRootData
public import Functoriality.Group.ZExtension.InducedTorus
public import Functoriality.Group.ZExtension.RootDatum
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.Basic
import Functoriality.Group.AbsoluteRootDatum
import Functoriality.Group.ZExtension.HilbertNinety
import Functoriality.Group.ZExtension.RootDatumHom
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Torus
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence

/-!
# Central extensions with simply connected derived group

A *z-extension* of an affine group `M` over a field `F` is a surjective homomorphism `E → M` from a connected reductive
group `E` with simply connected derived group, such that the kernel is central and an induced torus. This file defines
z-extensions, compares them with the z-extensions of root data (`IsRootZExtension`), and proves that the homomorphism
is surjective on rational points. `Functoriality/Group/ZExtension/Adele.lean` has the same for the completions and the
adeles of a global function field.

## The definition

As everywhere in the project, an affine group is given by its coordinate algebra. So a homomorphism `E → M` is a
morphism `p : M ⟶ E` of Hopf algebras, and `E → M` is surjective if `p` is faithfully flat. `IsZExtension p` asks for
the following.

* The kernel of `E → M` is central in `E`.
* The kernel is an *induced* torus: the Galois group permutes a basis of its characters. These tori are the Weil
  restrictions of the multiplicative group along finite étale algebras, see
  `Functoriality/Group/ZExtension/InducedTorus.lean`. A finite étale algebra is a product of finite separable field
  extensions `K_i`, so the kernel is the product of the tori `R_{K_i/F} 𝔾ₘ`.
* `HasSimplyConnectedDerivedGroup E`: the group `E` has an absolute root datum (TauCeti's `AbsoluteRootData`) such that
  the coroots generate a subgroup of the cocharacters with torsion-free quotient. The first part includes that `E` is
  connected and reductive. The second part says that the derived group is simply connected, in terms of root data, as it
  is explained in `Functoriality/Group/ZExtension/RootDatum.lean`. It holds if and only if the centre of the dual group
  of `E` is connected, see `Functoriality/Dual/Center.lean`.

Every connected reductive group over a field `F : Type` has an absolute root datum, by `exists_absoluteRootData` in
`Functoriality/Dual/Existence.lean`. Nothing here depends on it: the definition asks for an absolute root datum of `E`.
It does not matter which one it is: by `hasSimplyConnectedDerivedGroup_iff` the condition holds for one absolute root
datum of `E` exactly when it holds for all of them. TauCeti also has a definition of simply connected semisimple groups
by their central isogenies. Its relation to root data is not proved there, and it is not used here.

The definition does not ask that `M` is connected and reductive, because this follows from the conditions on `E`. It
does not ask that the groups are quasi-split either: `E` is quasi-split if and only if `M` is. Both statements are in
`Functoriality/Group/ZExtension/Borel.lean`.

This file does not claim that z-extensions exist. On root data they always exist, by the theorems in
`Functoriality/Group/ZExtension/Existence.lean`. For groups there are the examples below, and the homomorphism
`GL_{r+1} → PGL_{r+1}` in `Functoriality/Examples/GeneralLinearZExtension.lean`.

## Main results

* `isZExtension_of_isShortExact`, `isZExtension_id`, `isZExtension_of_torus`: z-extensions from exact sequences, the
  identity of a group with simply connected derived group, and extensions of tori by induced tori.
* `isZExtension_iff_isRootZExtension`: a surjective homomorphism `E → M` whose kernel is a central torus induces a
  morphism between the absolute root data of `M` and `E`, and it is a z-extension if and only if this morphism is a
  z-extension of root data for the actions of the Galois group. `IsZExtension.exists_isRootZExtension` is the direction
  that one uses to apply the results on root data. For example, `Functoriality/Group/ZExtension/DualGroup.lean` shows
  that the dual group of `M` is a closed normal subgroup of the one of `E`, and that the quotient is a torus.
* `IsZExtension.mapDomain_surjective`: the homomorphism `E(R) → M(R)` is surjective for `R = F`, and for every
  `F`-algebra `R` with finitely many maximal ideals. This is Hilbert's theorem 90.
* `IsZExtension.exists_units_exact`: the kernel of `E(R) → M(R)` is the group of units of `B ⊗ R`, naturally in `R`,
  where `B` is a finite étale `F`-algebra that does not depend on `R`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Algebra.WeilRestriction TensorProduct WithConv
open scoped LaurentPolynomial

namespace Functoriality

universe u w

variable {F : Type u} [Field F]

/-! ### Simply connected derived groups -/

/-- The affine group with coordinate algebra `H` is connected and reductive, and its derived group is **simply
connected**: the group has an absolute root datum such that the quotient of the cocharacter lattice by the subgroup
generated by the coroots is torsion-free. By `hasSimplyConnectedDerivedGroup_iff` this does not depend on the choice of
the absolute root datum. -/
def HasSimplyConnectedDerivedGroup (H : FiniteTypeCommHopfAlgCat.{u, u} F) : Prop :=
  ∃ (ι X Y : Type u) (_ : AddCommGroup X) (_ : AddCommGroup Y) (D : AbsoluteRootData H ι X Y),
    Module.IsTorsionFree ℤ (Y ⧸ D.rootDatum.corootSpan ℤ)

section

variable {H : FiniteTypeCommHopfAlgCat.{u, u} F}

/-- **The condition does not depend on the absolute root datum**: the derived group is simply connected if and only if
the condition on the coroots holds for a given absolute root datum. -/
theorem hasSimplyConnectedDerivedGroup_iff {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y) :
    HasSimplyConnectedDerivedGroup H ↔ Module.IsTorsionFree ℤ (Y ⧸ D.rootDatum.corootSpan ℤ) := by
  constructor
  · rintro ⟨ι', X', Y', _, _, D', h⟩
    obtain ⟨e, -⟩ := exists_equiv_rootDatum D D'
    exact (isTorsionFree_quotient_corootSpan_congr e).2 h
  · intro h
    obtain ⟨ι', X', Y', _, _, D', ⟨e⟩⟩ := exists_absoluteRootData_equiv D
    exact ⟨ι', X', Y', _, _, D', (isTorsionFree_quotient_corootSpan_congr e).1 h⟩

/-- A group with simply connected derived group in the sense of this file is connected and reductive. -/
theorem HasSimplyConnectedDerivedGroup.reductive (h : HasSimplyConnectedDerivedGroup H) :
    reductiveCommHopfAlgProperty F H := by
  obtain ⟨_, _, _, _, _, D, -⟩ := h
  exact D.reductive

/-- The derived group of a torus is trivial, so it is simply connected. -/
theorem hasSimplyConnectedDerivedGroup_of_torus (hH : torusCommHopfAlgProperty F H) :
    HasSimplyConnectedDerivedGroup H := by
  obtain ⟨D⟩ := AbsoluteRootData.nonempty_of_torus hH
  exact (hasSimplyConnectedDerivedGroup_iff D).2 (isTorsionFree_quotient_corootSpan_of_isEmpty _)

end

/-! ### Z-extensions -/

/-- **Z-extensions.** Let `E → M` be a homomorphism of affine groups over the field `F`, given by the morphism
`p : M ⟶ E` between the coordinate algebras. It is a *z-extension* if it is surjective, if its kernel is central and an
induced torus, and if `E` is connected and reductive with simply connected derived group. See the introduction of this
file for the choices. -/
structure IsZExtension {M E : FiniteTypeCommHopfAlgCat.{u, u} F} (p : M ⟶ E) : Prop where
  /-- The homomorphism `E → M` is surjective: it is faithfully flat. -/
  faithfullyFlat : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat
  /-- The kernel is central. -/
  isCentral : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral
  /-- The kernel is an induced torus. -/
  isInduced : ∃ h : torusCommHopfAlgProperty F
    (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)), TorusCommHopfAlgCat.IsInduced ⟨_, h⟩
  /-- The group `E` is connected and reductive, and its derived group is simply connected. -/
  hasSimplyConnectedDerivedGroup : HasSimplyConnectedDerivedGroup E

variable {M E : FiniteTypeCommHopfAlgCat.{u, u} F} {p : M ⟶ E}

/-- **Z-extensions as short exact sequences.** If `1 → T → E → M → 1` is an exact sequence of affine groups, where `T`
is an induced torus with central image and `E` is connected and reductive with simply connected derived group, then
`E → M` is a z-extension. -/
theorem isZExtension_of_isShortExact {T : TorusCommHopfAlgCat F} (hT : T.IsInduced) {i : E ⟶ T.obj}
    (h : CommHopfAlgCat.IsShortExact p.hom i.hom) (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral)
    (hE : HasSimplyConnectedDerivedGroup E) : IsZExtension p := by
  let e : T.obj ≅ FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom) :=
    ObjectProperty.isoMk _ h.kernelIso.symm
  have hK := (torusCommHopfAlgProperty F).prop_of_iso e T.property
  exact ⟨h.faithfullyFlat, hc, ⟨hK, hT.of_iso (T := ⟨_, hK⟩) (ObjectProperty.isoMk _ e)⟩, hE⟩

/-- **The trivial z-extension.** If the derived group of `E` is simply connected, then the identity of `E` is a
z-extension. -/
theorem isZExtension_id (hE : HasSimplyConnectedDerivedGroup E) : IsZExtension (𝟙 E) := by
  have h : CommHopfAlgCat.kernelHopfIdeal (𝟙 E.obj) = HopfIdeal.augmentation F E.obj :=
    CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ Function.surjective_id
  refine ⟨.of_bijective Function.bijective_id, ?_, ?_, hE⟩
  · exact h ▸ CommHopfAlgCat.isCentral_augmentation E.obj
  · exact h ▸ ⟨_, isInduced_quotient_augmentation E⟩

/-- **Extensions of tori are z-extensions.** If `1 → T → E → M → 1` is an exact sequence of affine groups, where `E` is
a torus and `T` is an induced torus, then `E → M` is a z-extension. -/
theorem isZExtension_of_torus {T : TorusCommHopfAlgCat F} (hT : T.IsInduced) {i : E ⟶ T.obj}
    (h : CommHopfAlgCat.IsShortExact p.hom i.hom) (hE : torusCommHopfAlgProperty F E) : IsZExtension p :=
  isZExtension_of_isShortExact hT h ((HopfIdeal.isCentral_bot_iff_isCocomm.2 (hE.isCocomm F E)).mono bot_le)
    (hasSimplyConnectedDerivedGroup_of_torus hE)

/-- **Z-extensions of groups and of root data.** Let `E → M` be a surjective homomorphism of affine groups over `F`
whose kernel is a central torus, and let `D` and `D'` be absolute root data of `M` and `E`. Let `f` be the morphism from
the root datum of `M` to the one of `E` that is induced by `E → M` and maps the base to the base; there is exactly one
by `exists_rootHom_of_isShortExact` and `IsInducedRootHom.eq_of_support_eq`. Then `E → M` is a z-extension if and only
if `f` is a z-extension of root data for the actions of the Galois group on the based root data. -/
theorem isZExtension_iff_isRootZExtension (hp : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral)
    (hN : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    {D : AbsoluteRootData M ι X Y} {D' : AbsoluteRootData E ι' X' Y'} {f : D.rootDatum.Hom D'.rootDatum}
    (hf : IsInducedRootHom p D D' f) (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) :
    IsZExtension p ↔ IsRootZExtension f D.galoisAction D'.galoisAction := by
  let i : E ⟶ FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom) :=
    ObjectProperty.homMk (CommHopfAlgCat.mkQuotient E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom))
  have hex : CommHopfAlgCat.IsShortExact p.hom i.hom := CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p.hom hp
  obtain ⟨f₀, r, hf₀, -, hb₀, hfσ, hinj, hexact, hr, hrσ⟩ := exists_rootHom_of_isShortExact hex hc hN D D'
  obtain rfl := hf.eq_of_support_eq hex hN hf₀ hb hb₀
  have : Module.Free ℤ (CommHopfAlgCat.additiveCharacterGroup
      (CommHopfAlgCat.quotient E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom))) :=
    TorusCommHopfAlgCat.additiveCharacterGroup_module_free ⟨_, hN⟩
  have : Module.Finite ℤ X' := .equiv D'.characterEquiv.symm
  -- the exact sequence of characters translates the condition on the kernel
  have h := isRootZExtension_iff_of_exact hfσ hinj (hr.comp D'.characterEquiv.surjective) hexact
    (ρ := Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup F) (CommHopfAlgCat.geometricCharacterGroup
      (CommHopfAlgCat.quotient E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom)))) fun σ x ↦ (hrσ σ x).trans
        (CommHopfAlgCat.ofMulDistribMulAction_geometricCharacterGroup_apply_apply _ σ _).symm
  rw [← hasSimplyConnectedDerivedGroup_iff D'] at h
  refine ⟨fun hp ↦ h.2 ⟨?_, hp.hasSimplyConnectedDerivedGroup⟩, fun hf ↦ ⟨hp, hc, ⟨hN, ?_⟩, (h.1 hf).2⟩⟩
  · obtain ⟨_, hind⟩ := hp.isInduced
    exact TorusCommHopfAlgCat.isInduced_iff.1 hind
  · exact TorusCommHopfAlgCat.isInduced_iff.2 (h.1 hf).1

namespace IsZExtension

/-- **Z-extensions of groups give z-extensions of root data.** Let `E → M` be a z-extension, and let `D` and `D'` be
absolute root data of `M` and `E`. Then `E → M` induces a morphism `f` from the root datum of `M` to the one of `E` that
maps the base to the base, and `f` is a z-extension of root data for the actions of the Galois group on the based root
data. So the results of `Functoriality/Group/ZExtension/RootDatum.lean` apply to `f`. -/
theorem exists_isRootZExtension (h : IsZExtension p) {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y'] (D : AbsoluteRootData M ι X Y) (D' : AbsoluteRootData E ι' X' Y') :
    ∃ f : D.rootDatum.Hom D'.rootDatum, IsInducedRootHom p D D' f ∧
      D'.base.support = D.base.support.map f.indexEquiv.toEmbedding ∧
        IsRootZExtension f D.galoisAction D'.galoisAction := by
  obtain ⟨hN, -⟩ := h.isInduced
  obtain ⟨f, -, hf, -, hb, -⟩ := exists_rootHom_of_isShortExact
    (N := FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)) (p := p)
    (i := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p.hom h.faithfullyFlat) h.isCentral hN D D'
  exact ⟨f, hf, hb, (isZExtension_iff_isRootZExtension h.faithfullyFlat h.isCentral hN hf hb).1 h⟩

/-- The kernel of a z-extension is the Weil restriction of the multiplicative group along a finite étale algebra. -/
theorem exists_isShortExact (h : IsZExtension p) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra F B) (_ : Algebra.Etale F B) (_ : Module.Finite F B)
      (i : E.obj ⟶ (multiplicativeGroupTorus F B).obj.obj),
        CommHopfAlgCat.IsShortExact p.hom i := by
  obtain ⟨hK, hind⟩ := h.isInduced
  obtain ⟨B, _, _, _, _, ⟨e⟩⟩ := (isInduced_iff_exists_iso_multiplicativeGroupTorus _).1 hind
  let e' := (finiteTypeCommHopfAlgProperty F).ι.mapIso ((torusCommHopfAlgProperty F).ι.mapIso e)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, _,
    (CommHopfAlgCat.isShortExact_iff_exists_iso _ _).2 ⟨h.faithfullyFlat, e', rfl⟩⟩

/-- **A z-extension is surjective on rational points.** Let `E → M` be a z-extension over the field `F`, and let `R` be
an `F`-algebra with finitely many maximal ideals, for example `F` itself. Then `E(R) → M(R)` is surjective. This is
Hilbert's theorem 90. -/
theorem mapDomain_surjective (h : IsZExtension p) (R : Type w) [CommRing R] [Algebra F R]
    [Finite (MaximalSpectrum R)] : Function.Surjective (BialgHom.mapDomain (A := R) p.hom.hom) := by
  obtain ⟨B, _, _, _, _, i, hi⟩ := h.exists_isShortExact
  exact mapDomain_surjective_of_isShortExact_weilRestriction R hi (B := B) (.refl F _)

/-- **The kernel on points.** For a z-extension `E → M` there are a finite étale `F`-algebra `B` and isomorphisms `j R`
from the group of units of `B ⊗ R` to the kernel of `E(R) → M(R)`, for all `F`-algebras `R`. They are natural in `R`,
and the kernel is central in `E(R)`. -/
theorem exists_units_exact (h : IsZExtension p) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra F B) (_ : Algebra.Etale F B) (_ : Module.Finite F B)
      (j : ∀ (R : Type w) [CommRing R] [Algebra F R], (B ⊗[F] R)ˣ →* WithConv (E.obj →ₐ[F] R)),
      (∀ (R : Type w) [CommRing R] [Algebra F R], Function.Injective (j R) ∧
        (j R).range = (BialgHom.mapDomain (A := R) p.hom.hom).ker ∧ ∀ u g, Commute (j R u) g) ∧
      ∀ (R R' : Type w) [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R') (u : (B ⊗[F] R)ˣ),
        AlgHom.mapValue φ (j R u) = j R' (Units.map (Algebra.TensorProduct.map (.id F B) φ) u) := by
  obtain ⟨B, _, _, _, _, i, hi⟩ := h.exists_isShortExact
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, fun R _ _ ↦
    (BialgHom.mapDomain i.hom).comp (multiplicativeGroupPoints F B R).symm.toMonoidHom, fun R _ _ ↦
    ⟨(BialgHom.mapDomain_injective_of_surjective i.hom hi.surjective).comp (MulEquiv.injective _), ?_, fun u g ↦ ?_⟩,
    fun R R' _ _ _ _ φ u ↦ ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (MulEquiv.surjective _), ← MonoidHom.range_eq_map]
    exact (hi.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F R)).symm
  · have hu : BialgHom.mapDomain i.hom ((multiplicativeGroupPoints F B R).symm u) ∈
        CommHopfAlgCat.quotientPointsSubgroup E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom) (CommAlgCat.of F R) := by
      rw [CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor,
        hi.ker_mapPointsFunctor_app_eq_range]
      exact ⟨_, rfl⟩
    exact (CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup _ _ h.isCentral _ hu).commute g
  · obtain ⟨x, rfl⟩ := (multiplicativeGroupPoints F B R).surjective u
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply]
    exact congrArg _ ((MulEquiv.eq_symm_apply _).2 (multiplicativeGroupPoints_naturality φ x))

end IsZExtension

end Functoriality
