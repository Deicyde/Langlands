/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Hom
public import Functoriality.Dual.PinnedIso
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import Functoriality.Dual.Construction
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Group.ZExtension.RootDatum
import Functoriality.Lemmas.PinnedHomomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Pinned homomorphisms between dual groups

Let `G` and `H` be connected reductive groups over a field `F` with absolute root data `D` and `D'`, and let `Gd` and
`Hd` be dual groups. Let `f : D.rootDatum.Hom D'.rootDatum` be a morphism of root data that maps the base to the base.
For example, a homomorphism `H → G` with central kernel whose image contains the derived group of `G` gives such a
morphism. It has a map `Y' → Y` on cocharacters. The groups `Y'` and `Y` are the characters of the maximal tori of `Ĥ`
and `Ĝ`, so this map is a homomorphism from the maximal torus of `Ĝ` to the one of `Ĥ`. It extends to exactly one
homomorphism `Ĝ → Ĥ` that maps the simple root vectors to the simple root vectors, the **pinned homomorphism** over `f`.

## Main definitions and results

* `DualGroup.hom_ext`, `DualGroup.hom_ext_of_isCocomm`: what determines a homomorphism from a dual group to another
  algebraic group.
* `DualGroup.torusRestriction_action`, `DualGroup.dualCotangentMap_action_rootVector`: the action of the Galois group
  on the maximal torus and on the simple root vectors.
* `DualGroup.PinnedHom f Gd Hd`: the pinned homomorphisms over `f`. There is at most one
  (`DualGroup.PinnedHom.subsingleton`), and there is one if `f` maps the base to the base (`DualGroup.pinnedHom`).
* `DualGroup.PinnedHom.action_comp`: if `f` commutes with the actions of the Galois group, then so does the pinned
  homomorphism.
* `DualGroup.PinnedHom.surjective_coordHom`, `DualGroup.PinnedHom.exists_isShortExact`: if `Y' → Y` is surjective, then
  `Ĝ` is a closed normal subgroup of `Ĥ`, and the quotient is the torus whose characters are the kernel of `Y' → Y`.
* `DualGroup.PinnedHom.toLHom`: the L-homomorphism of a pinned homomorphism over an equivariant `f`. It is injective if
  `Y' → Y` is surjective (`DualGroup.PinnedHom.toLHom_injective`), and `DualGroup.PinnedHom.mem_range_toLHom_iff`
  describes its image.

The main example is a surjection `H → G` whose kernel is a central torus, see
`Functoriality/Group/ZExtension/DualGroup.lean`. If `f` is the identity, a pinned homomorphism is the pinned isomorphism
of `Functoriality/Dual/PinnedIsoExistence.lean`.

The proofs are in `Functoriality/Lemmas/PinnedHomomorphism.lean`, for pinned groups over an algebraically closed field
of characteristic zero.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TauCeti.PointTopology SemidirectProduct

namespace Functoriality.DualGroup

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

/-! ### Homomorphisms from a dual group -/

section Uniqueness

variable (Gd : DualGroup D) {A : _root_.CommHopfAlgCat.{0} ℂ}

/-- The restriction to the maximal torus in the coordinates of the pinning. -/
private theorem comp_coordinateMap_eq_iff {E E' : A ⟶ Gd.coord} :
    Gd.pinning.torus.coordinateMap.hom.comp E.hom = Gd.pinning.torus.coordinateMap.hom.comp E'.hom ↔
      ∀ a, Gd.torusRestriction (E.hom a) = Gd.torusRestriction (E'.hom a) := by
  refine ⟨fun h a ↦ congrArg (MonoidAlgebra.mapDomainBialgHom ℂ _) (DFunLike.congr_fun h a), fun h ↦
    BialgHom.ext fun a ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective ℂ ?_ (h a)⟩
  exact (AddEquiv.toMultiplicative Gd.charEquiv.symm).injective

/-- A homomorphism from a dual group to an algebraic group over `ℂ` is determined by its restriction to the maximal
torus and by the images of the simple root vectors under its differential. -/
theorem hom_ext [Algebra.FiniteType ℂ A] {E E' : A ⟶ Gd.coord}
    (hT : ∀ a, Gd.torusRestriction (E.hom a) = Gd.torusRestriction (E'.hom a))
    (he : ∀ {i : ι} (hi : i ∈ D.base.support),
      Derivation.dualCotangentMap E.hom (Gd.rootVector hi) = Derivation.dualCotangentMap E'.hom (Gd.rootVector hi)) :
    E = E' :=
  Gd.isPinnedBy.hom_ext (Gd.comp_coordinateMap_eq_iff.2 hT) fun i ↦ he i.2

/-- A homomorphism from a dual group to a commutative algebraic group over `ℂ` is determined by its restriction to the
maximal torus. -/
theorem hom_ext_of_isCocomm [Algebra.FiniteType ℂ A] [Coalgebra.IsCocomm ℂ A] {E E' : A ⟶ Gd.coord}
    (hT : ∀ a, Gd.torusRestriction (E.hom a) = Gd.torusRestriction (E'.hom a)) : E = E' :=
  Gd.isPinnedBy.hom_ext_of_isCocomm (Gd.comp_coordinateMap_eq_iff.2 hT)

/-- The Galois group acts on the maximal torus of the dual group through its action on the characters `Y`. -/
theorem torusRestriction_action (σ : Field.absoluteGaloisGroup F) (a : Gd.coord) :
    Gd.torusRestriction ((Gd.action σ).asIso.hom.hom a) = MonoidAlgebra.mapDomainBialgHom ℂ
      (D.rootDatum.dualGaloisRepresentation D.galoisAction σ).toAddMonoidHom.toMultiplicative
        (Gd.torusRestriction a) := by
  have h : Gd.pinning.torus.coordinateMap.hom ((Gd.action σ).asIso.hom.hom a) = MonoidAlgebra.mapDomainBialgHom ℂ
      (AddEquiv.toMultiplicative (Gd.charEquiv.symm.trans ((DistribMulAction.toAddEquiv Y
        (RootPairing.dualGaloisAction D.galoisAction σ)).trans Gd.charEquiv))).toMonoidHom
          (Gd.pinning.torus.coordinateMap.hom a) := by
    have h₁ := congrArg (fun P ↦ P.torus.coordinateMap.hom a) (Gd.comapOfIso_action σ)
    simp only [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
      SplitMaximalTorus.reindex_coordinateMap, CommHopfAlgCat.hom_comp,
      SplitTorus.hom_characterCoordinateRingIso_hom] at h₁
    exact h₁
  rw [torusRestriction, BialgHom.comp_apply, BialgHom.comp_apply, h, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
    MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  refine congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f _) (MonoidHom.ext fun x ↦ ?_)
  exact congrArg Multiplicative.ofAdd ((Gd.charEquiv.symm_apply_apply _).trans
    (D.rootDatum.dualGaloisRepresentation_apply D.galoisAction σ _).symm)

/-- **The Galois group permutes the simple root vectors of the dual group.** The homomorphism of coordinate rings
`Gd.action σ` belongs to an automorphism of the group whose differential maps the root vector with index `σ i` to the
one with index `i`. -/
theorem dualCotangentMap_action_rootVector (σ : Field.absoluteGaloisGroup F) {i : ι} (hi : i ∈ D.base.support)
    (hσi : (D.galoisAction σ).indexEquiv i ∈ D.base.support) :
    Derivation.dualCotangentMap (Gd.action σ).asIso.hom.hom (Gd.rootVector hσi) = Gd.rootVector hi := by
  have hα := (Pinning.isSimpleRoot_comapOfIso_iff (P := Gd.pinning) (Gd.action σ).asIso _).2
    ((Gd.isSimpleRoot_iff _).2 ⟨_, hσi, rfl⟩)
  have h := Pinning.rootVector_congr (Gd.comapOfIso_action σ) _ hα (Gd.comapOfIso_action σ ▸ hα)
  rw [Pinning.comapOfIso_rootVector, Pinning.reindex_rootVector] at h
  refine h.trans (congrArg Gd.pinning.rootVector (Subtype.ext ((AddEquiv.symm_apply_eq _).2 ?_)))
  change _ = Gd.charEquiv (RootPairing.dualGaloisAction D.galoisAction σ • Gd.charEquiv.symm (Gd.charEquiv _))
  rw [Gd.charEquiv.symm_apply_apply, ← RootPairing.dualGaloisRepresentation_apply,
    RootPairing.dualGaloisRepresentation_coroot]

/-- Let `π` be a homomorphism from the dual group to the diagonalizable group with the characters `Λ` that is given by
`q : Λ → Y` on the characters of the maximal torus. If `q` is compatible with an endomorphism `φ` of `Λ` and the action
of an element `σ` of the Galois group on `Y`, then `π` is compatible with `φ` and the action of `σ`. -/
theorem comp_action_of_torusRestriction_eq {Λ : Type} [AddCommGroup Λ] [AddGroup.FG Λ] {q : Λ →+ Y}
    {π : CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative Λ)) ⟶ Gd.coord}
    (hπ : ∀ x, Gd.torusRestriction (π.hom x) = MonoidAlgebra.mapDomainBialgHom ℂ q.toMultiplicative x)
    {σ : Field.absoluteGaloisGroup F} {φ : Λ →+ Λ}
    (hφ : ∀ l, q (φ l) = D.rootDatum.dualGaloisRepresentation D.galoisAction σ (q l)) :
    π ≫ (Gd.action σ).asIso.hom =
      CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ φ.toMultiplicative) ≫ π := by
  refine Gd.hom_ext_of_isCocomm fun x ↦ ?_
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.comp_apply,
    torusRestriction_action, hπ, hπ, CommHopfAlgCat.hom_ofHom, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
    MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  exact congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f x) (MonoidHom.ext fun l ↦
    congrArg Multiplicative.ofAdd (hφ l.toAdd).symm)

end Uniqueness

/-! ### Pinned homomorphisms -/

/-- **Pinned homomorphisms between dual groups.** Let `f` be a morphism from the root datum of `G` to the root datum of
`H` that maps the base to the base. A pinned homomorphism `Ĝ → Ĥ` over `f` is a homomorphism of algebraic groups over
`ℂ` that is given by the map `Y' → Y` of `f` on the characters of the maximal tori, and that maps the root vectors of
the simple roots to each other. -/
structure PinnedHom (f : D.rootDatum.Hom D'.rootDatum) (Gd : DualGroup D) (Hd : DualGroup D') where
  /-- The homomorphism of coordinate rings. It goes in the opposite direction. -/
  coordHom : Hd.coord ⟶ Gd.coord
  /-- The morphism of root data maps the base to the base. -/
  support_eq : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding
  /-- The homomorphism maps the maximal torus to the maximal torus, and it is the map `Y' → Y` on the characters. -/
  torusRestriction_coordHom (a : Hd.coord) : Gd.torusRestriction (coordHom.hom a) =
    MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative (Hd.torusRestriction a)
  /-- The differential of the homomorphism maps the simple root vectors to the simple root vectors. -/
  dualCotangentMap_rootVector {i : ι} (hi : i ∈ D.base.support) (hi' : f.indexEquiv i ∈ D'.base.support) :
    Derivation.dualCotangentMap coordHom.hom (Gd.rootVector hi) = Hd.rootVector hi'

section Pinned

variable (f : D.rootDatum.Hom D'.rootDatum) (Gd : DualGroup D) (Hd : DualGroup D')

/-- The homomorphism between the characters of the maximal tori that belongs to a morphism of root data, in the
coordinates of the pinnings. -/
private noncomputable abbrev charMap : (ULift.{0} (Fin Hd.rank) →₀ ℤ) →+ (ULift.{0} (Fin Gd.rank) →₀ ℤ) :=
  Gd.charEquiv.toAddMonoidHom.comp (f.coweightMap.toAddMonoidHom.comp Hd.charEquiv.symm.toAddMonoidHom)

variable {f Gd Hd}

/-- The condition on the maximal tori in the coordinates of the pinnings. -/
private theorem comp_coordinateMap_eq_charMap_iff {E : Hd.coord ⟶ Gd.coord} :
    Gd.pinning.torus.coordinateMap.hom.comp E.hom =
        (MonoidAlgebra.mapDomainBialgHom ℂ (charMap f Gd Hd).toMultiplicative).comp
          Hd.pinning.torus.coordinateMap.hom ↔
      ∀ a, Gd.torusRestriction (E.hom a) =
        MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative (Hd.torusRestriction a) := by
  have h (a : Hd.coord) : MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative
      (Hd.torusRestriction a) =
        MonoidAlgebra.mapDomainBialgHom ℂ (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom
          (MonoidAlgebra.mapDomainBialgHom ℂ (charMap f Gd Hd).toMultiplicative
            (Hd.pinning.torus.coordinateMap.hom a)) := by
    rw [torusRestriction, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
      MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    exact congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f _) (MonoidHom.ext fun x ↦
      congrArg Multiplicative.ofAdd (Gd.charEquiv.symm_apply_apply _).symm)
  simp only [h]
  refine ⟨fun h a ↦ congrArg (MonoidAlgebra.mapDomainBialgHom ℂ _) (DFunLike.congr_fun h a), fun h ↦
    BialgHom.ext fun a ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective ℂ ?_ (h a)⟩
  exact (AddEquiv.toMultiplicative Gd.charEquiv.symm).injective

/-- The map on characters maps simple roots to simple roots. -/
private theorem charMap_charEquiv_coroot (i : ι) :
    charMap f Gd Hd (Hd.charEquiv (D'.rootDatum.coroot (f.indexEquiv i))) = Gd.charEquiv (D.rootDatum.coroot i) := by
  change Gd.charEquiv (f.coweightMap (Hd.charEquiv.symm (Hd.charEquiv _))) = _
  rw [Hd.charEquiv.symm_apply_apply, f.coroot_coweightMap_apply, Equiv.symm_apply_apply]

/-- The map on characters is compatible with the simple coroots. -/
private theorem root'_comp_charMap (i : ι) (χ : ULift.{0} (Fin Hd.rank) →₀ ℤ) :
    (D.rootDatum.root' i).toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom (charMap f Gd Hd χ) =
      (D'.rootDatum.root' (f.indexEquiv i)).toAddMonoidHom.comp Hd.charEquiv.symm.toAddMonoidHom χ := by
  change D.rootDatum.root' i (Gd.charEquiv.symm (Gd.charEquiv (f.coweightMap (Hd.charEquiv.symm χ)))) = _
  rw [Gd.charEquiv.symm_apply_apply, RootPairing.root', ← rootHom_toLinearMap_weightMap, f.root_weightMap_apply]
  rfl

/-- If the map on cocharacters is surjective, then so is the map on the characters of the maximal tori. -/
private theorem charMap_surjective (hf : Function.Surjective f.coweightMap) :
    Function.Surjective (charMap f Gd Hd) :=
  Gd.charEquiv.surjective.comp (hf.comp Hd.charEquiv.symm.surjective)

/-- A morphism of root data that maps the base to the base is a bijection between the simple roots. -/
private def supportEquiv (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) :
    D.base.support ≃ D'.base.support :=
  f.indexEquiv.subtypeEquiv fun i ↦ by rw [hb, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- The pinned homomorphism exists, and it respects the Borel subgroups. -/
private theorem exists_pinnedHom_forall_mem_borel
    (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) :
    ∃ e : PinnedHom f Gd Hd, ∀ a ∈ Hd.pinning.borel, e.coordHom.hom a ∈ Gd.pinning.borel := by
  obtain ⟨E, hET, hEB, hEe, -⟩ := Gd.isPinnedBy.exists_hom (ψ := charMap f Gd Hd)
    (Hd.isPinnedBy.comp_equiv (supportEquiv hb)) (fun i ↦ charMap_charEquiv_coroot i.1) fun i ↦ root'_comp_charMap i.1
  exact ⟨⟨E, hb, comp_coordinateMap_eq_charMap_iff.1 hET, fun {i} hi _ ↦ hEe ⟨i, hi⟩⟩, hEB⟩

/-- **Existence.** Let `f` be a morphism of root data that maps the base to the base. Then there is a pinned
homomorphism over `f` between any two dual groups. -/
theorem nonempty_pinnedHom (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) (Gd : DualGroup D)
    (Hd : DualGroup D') : Nonempty (PinnedHom f Gd Hd) :=
  ⟨(exists_pinnedHom_forall_mem_borel hb).choose⟩

/-- **The pinned homomorphism** `Ĝ → Ĥ` over a morphism `f` of root data that maps the base to the base. By
`PinnedHom.subsingleton` it is the only one. -/
noncomputable def pinnedHom (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) (Gd : DualGroup D)
    (Hd : DualGroup D') : PinnedHom f Gd Hd :=
  (nonempty_pinnedHom hb Gd Hd).some

namespace PinnedHom

/-- A morphism of root data that maps the base to the base maps simple roots to simple roots. -/
theorem indexEquiv_mem_support (e : PinnedHom f Gd Hd) {i : ι} (hi : i ∈ D.base.support) :
    f.indexEquiv i ∈ D'.base.support :=
  (supportEquiv e.support_eq ⟨i, hi⟩).2

/-- A pinned homomorphism is determined by its map on coordinate rings. -/
@[ext]
theorem ext {e e' : PinnedHom f Gd Hd} (h : e.coordHom = e'.coordHom) : e = e' := by
  cases e
  cases e'
  congr

/-- **Uniqueness.** There is at most one pinned homomorphism over a morphism of root data. -/
instance subsingleton : Subsingleton (PinnedHom f Gd Hd) := by
  refine ⟨fun e e' ↦ PinnedHom.ext (Gd.hom_ext (fun a ↦ ?_) fun {i} hi ↦ ?_)⟩
  · rw [e.torusRestriction_coordHom, e'.torusRestriction_coordHom]
  · rw [e.dualCotangentMap_rootVector hi (e.indexEquiv_mem_support hi),
      e'.dualCotangentMap_rootVector hi (e.indexEquiv_mem_support hi)]

/-- A pinned homomorphism maps the Borel subgroup to the Borel subgroup. -/
theorem coordHom_mem_borel (e : PinnedHom f Gd Hd) {a : Hd.coord} (ha : a ∈ Hd.pinning.borel) :
    e.coordHom.hom a ∈ Gd.pinning.borel := by
  obtain ⟨e', he'⟩ := exists_pinnedHom_forall_mem_borel (Gd := Gd) (Hd := Hd) e.support_eq
  obtain rfl := Subsingleton.elim e e'
  exact he' a ha

/-- **The dual group as a closed subgroup.** If the map `Y' → Y` is surjective, then the pinned homomorphism `Ĝ → Ĥ` is
a closed immersion. -/
theorem surjective_coordHom (e : PinnedHom f Gd Hd) (hf : Function.Surjective f.coweightMap) :
    Function.Surjective e.coordHom.hom :=
  Gd.isPinnedBy.surjective_of_surjective (ψ := charMap f Gd Hd)
    (Hd.isPinnedBy.comp_equiv (supportEquiv e.support_eq)) (fun i ↦ charMap_charEquiv_coroot i.1)
    (fun i ↦ root'_comp_charMap i.1) (charMap_surjective hf)
    (comp_coordinateMap_eq_charMap_iff.2 e.torusRestriction_coordHom)
    fun i ↦ e.dualCotangentMap_rootVector i.2 (e.indexEquiv_mem_support i.2)

/-- **The quotient of the dual groups.** Let the map `Y' → Y` be surjective, and let `q` be an injective homomorphism
from `Λ` onto its kernel. Then the image of the pinned homomorphism `Ĝ → Ĥ` is a closed normal subgroup, and the
quotient is the torus with the characters `Λ`. More precisely, there is a homomorphism `π` from `Ĥ` to this torus that
is given by `q` on the characters of the maximal torus of `Ĥ`, and the sequence formed by `Ĝ → Ĥ` and `π` is exact. By
`DualGroup.hom_ext_of_isCocomm` there is only one such `π`. -/
theorem exists_isShortExact (e : PinnedHom f Gd Hd) (hf : Function.Surjective f.coweightMap) {Λ : Type}
    [AddCommGroup Λ] {q : Λ →+ Y'} (hq : Function.Injective q) (hqf : Function.Exact q f.coweightMap) :
    ∃ π : CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative Λ)) ⟶ Hd.coord,
      (∀ x, Hd.torusRestriction (π.hom x) = MonoidAlgebra.mapDomainBialgHom ℂ q.toMultiplicative x) ∧
      CommHopfAlgCat.IsShortExact π e.coordHom := by
  let q' := Hd.charEquiv.toAddMonoidHom.comp q
  have hq' : Function.Exact q' (charMap f Gd Hd) := fun χ ↦ by
    change Gd.charEquiv (f.coweightMap (Hd.charEquiv.symm χ)) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, hqf]
    exact ⟨fun ⟨l, hl⟩ ↦ ⟨l, Hd.charEquiv.eq_symm_apply.1 hl⟩, fun ⟨l, hl⟩ ↦ ⟨l, Hd.charEquiv.eq_symm_apply.2 hl⟩⟩
  obtain ⟨π, hπ, hex⟩ := Gd.isPinnedBy.exists_isShortExact (ψ := charMap f Gd Hd)
    (Hd.isPinnedBy.comp_equiv (supportEquiv e.support_eq)) (fun i ↦ charMap_charEquiv_coroot i.1)
    (fun i ↦ root'_comp_charMap i.1) (charMap_surjective hf) (Hd.charEquiv.injective.comp hq) hq'
    (comp_coordinateMap_eq_charMap_iff.2 e.torusRestriction_coordHom)
    fun i ↦ e.dualCotangentMap_rootVector i.2 (e.indexEquiv_mem_support i.2)
  refine ⟨π, fun x ↦ ?_, hex⟩
  have h : Hd.pinning.torus.coordinateMap.hom (π.hom x) = MonoidAlgebra.mapDomainBialgHom ℂ q'.toMultiplicative x :=
    DFunLike.congr_fun hπ x
  rw [torusRestriction, BialgHom.comp_apply, h, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  exact congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f x) (MonoidHom.ext fun l ↦
    congrArg Multiplicative.ofAdd (Hd.charEquiv.symm_apply_apply _))

/-- **A pinned homomorphism commutes with the action of an element of the Galois group**, if the morphism of root data
does. -/
theorem action_comp (e : PinnedHom f Gd Hd) {σ : Field.absoluteGaloisGroup F}
    (hσ : f.comp (D.galoisAction σ).toHom = (D'.galoisAction σ).toHom.comp f) :
    (Hd.action σ).asIso.hom ≫ e.coordHom = e.coordHom ≫ (Gd.action σ).asIso.hom := by
  refine Gd.hom_ext (fun a ↦ ?_) fun {i} hi ↦ ?_
  · rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.comp_apply,
      torusRestriction_action, e.torusRestriction_coordHom, e.torusRestriction_coordHom, torusRestriction_action,
      MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    exact congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f _) (MonoidHom.ext fun y ↦
      congrArg Multiplicative.ofAdd ((rootHom_comp_eq_iff f σ).1 hσ y.toAdd))
  · -- the simple root is the image of a simple root under `σ`
    have hs := RootPairing.Base.mem_basedAut_iff.1 (D.galoisAction_mem_basedAut σ)
    obtain ⟨j, hj, rfl⟩ : ∃ j ∈ D.base.support, (D.galoisAction σ).indexEquiv j = i := hs.superset hi
    have hj' := e.indexEquiv_mem_support hj
    have hi' := e.indexEquiv_mem_support hi
    have h : f.indexEquiv ((D.galoisAction σ).indexEquiv j) = (D'.galoisAction σ).indexEquiv (f.indexEquiv j) :=
      congr($(hσ).indexEquiv j)
    rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp,
      Derivation.dualCotangentMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      dualCotangentMap_action_rootVector Gd σ hj hi, e.dualCotangentMap_rootVector hj hj',
      e.dualCotangentMap_rootVector hi hi']
    simp only [h]
    exact Hd.dualCotangentMap_action_rootVector σ hj' (h ▸ hi')

/-- The composite of two pinned homomorphisms is a pinned homomorphism over the composite of the morphisms of root
data. -/
@[simps]
def comp {K : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι'' X'' Y'' : Type} [AddCommGroup X''] [AddCommGroup Y'']
    {D'' : AbsoluteRootData K ι'' X'' Y''} {g : D'.rootDatum.Hom D''.rootDatum} {Kd : DualGroup D''}
    (e' : PinnedHom g Hd Kd) (e : PinnedHom f Gd Hd) : PinnedHom (g.comp f) Gd Kd where
  coordHom := e'.coordHom ≫ e.coordHom
  support_eq := by
    rw [e'.support_eq, e.support_eq, Finset.map_map]
    rfl
  torusRestriction_coordHom a := by
    rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, e.torusRestriction_coordHom, e'.torusRestriction_coordHom,
      MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl
  dualCotangentMap_rootVector hi hi'' := by
    rw [CommHopfAlgCat.hom_comp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
      e.dualCotangentMap_rootVector hi (e.indexEquiv_mem_support hi)]
    exact e'.dualCotangentMap_rootVector _ hi''

end PinnedHom

end Pinned

/-- A pinned isomorphism is a pinned homomorphism over the identity of the root datum. -/
@[simps]
def PinnedIso.toPinnedHom {Gd Gd' : DualGroup D} (e : PinnedIso Gd Gd') :
    PinnedHom (RootPairing.Hom.id D.rootDatum) Gd Gd' where
  coordHom := e.coordIso.hom
  support_eq := Finset.map_refl.symm
  torusRestriction_coordHom a := (e.torusRestriction_coordIso a).trans
    (DFunLike.congr_fun MonoidAlgebra.mapDomainBialgHom_id _).symm
  dualCotangentMap_rootVector hi _ := e.dualCotangentMap_rootVector hi

/-! ### L-homomorphisms -/

namespace PinnedHom

variable {k : Type} [Field k] [Algebra k F] [IsGlobalFunctionField k F] {f : D.rootDatum.Hom D'.rootDatum}
  {Gd : DualGroup D} {Hd : DualGroup D'} (e : PinnedHom f Gd Hd)
  (hσ : ∀ σ, f.comp (D.galoisAction σ).toHom = (D'.galoisAction σ).toHom.comp f)

include hσ in
/-- A pinned homomorphism over an equivariant morphism of root data commutes with the actions of the Weil group. -/
theorem weilAction_comp (w : WeilGroup k F) :
    (Hd.weilAction k w).asIso.hom ≫ e.coordHom = e.coordHom ≫ (Gd.weilAction k w).asIso.hom :=
  e.action_comp (hσ _)

variable (k) in
/-- **The L-homomorphism of a pinned homomorphism.** The pinned homomorphism `Ĝ → Ĥ` over an equivariant morphism of
root data induces an L-homomorphism, which is the identity on the Weil group. -/
noncomputable def toLHom : LHom k Gd Hd where
  toMonoidHom := Langlands.LGroup.map e.coordHom (MonoidHom.id _) (e.weilAction_comp hσ) ℂ
  continuous_toFun := Langlands.LGroup.continuous_map _ _ _ _ continuous_id
  right_apply x := Langlands.LGroup.map_right ..
  exists_bialgHom := ⟨e.coordHom.hom, fun g ↦ Langlands.LGroup.map_inl ..⟩
  isSemisimple w := by
    change Langlands.LGroup.IsSemisimple
      (Langlands.LGroup.map e.coordHom (MonoidHom.id _) (e.weilAction_comp hσ) ℂ _)
    rw [Langlands.LGroup.map_inr]
    exact Langlands.LGroup.isSemisimple_inr w

/-- On `Ĝ(ℂ)` the L-homomorphism is the pinned homomorphism. -/
@[simp]
theorem toLHom_inl (g : Gd.Points) : (e.toLHom k hσ).toMonoidHom (SemidirectProduct.inl g) =
    SemidirectProduct.inl (BialgHom.mapDomain e.coordHom.hom g) :=
  Langlands.LGroup.map_inl ..

/-- On the Weil group the L-homomorphism is the identity. -/
@[simp]
theorem toLHom_inr (w : WeilGroup k F) :
    (e.toLHom k hσ).toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w :=
  Langlands.LGroup.map_inr ..

/-- If the map `Y' → Y` is surjective, then the L-homomorphism of the pinned homomorphism is injective. -/
theorem toLHom_injective (hf : Function.Surjective f.coweightMap) :
    Function.Injective (e.toLHom k hσ).toMonoidHom :=
  Langlands.LGroup.map_injective _ _ _ _ (e.surjective_coordHom hf) Function.injective_id

/-- **The image of the L-group.** Let `π` be the homomorphism from `Ĥ` to its quotient by `Ĝ`, for example the one of
`exists_isShortExact`. An element of the L-group of `H` comes from the L-group of `G` if and only if `π` is trivial on
its component in `Ĥ(ℂ)`. -/
theorem mem_range_toLHom_iff {Q : _root_.CommHopfAlgCat.{0} ℂ} {π : Q ⟶ Hd.coord}
    (hπ : CommHopfAlgCat.IsShortExact π e.coordHom) (x : Hd.LGroup k) :
    x ∈ (e.toLHom k hσ).toMonoidHom.range ↔ BialgHom.mapDomain π.hom x.left = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (congrArg (BialgHom.mapDomain π.hom) (Langlands.LGroup.map_left ..)).trans
      (hπ.mapDomain_hom_mapDomain_hom_eq_one y.left)
  · intro hx
    obtain ⟨g, hg⟩ : ∃ g, BialgHom.mapDomain e.coordHom.hom g = x.left :=
      (hπ.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of ℂ ℂ)).le (MonoidHom.mem_ker.2 hx)
    exact ⟨⟨g, x.right⟩,
      SemidirectProduct.ext ((Langlands.LGroup.map_left ..).trans hg) (Langlands.LGroup.map_right ..)⟩

end PinnedHom

end Functoriality.DualGroup
