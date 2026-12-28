/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Functoriality.Lemmas.PinnedAutomorphisms
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pinned isomorphisms between dual groups

Let `Gd` and `Gd'` be two dual groups of the same absolute root datum `D`. The characters of both maximal tori are
identified with the cocharacter lattice `Y` of `D`, and both pinnings have one root vector for every simple coroot of
`D`. A **pinned isomorphism** `PinnedIso Gd Gd'` is an isomorphism of algebraic groups `Ĝ ≅ Ĝ'` that respects these
data: the maximal tori with their characters, the Borel subgroups, and the simple root vectors.

## Main results

* `DualGroup.PinnedIso.subsingleton`: there is at most one pinned isomorphism between two dual groups.
* `DualGroup.PinnedIso.action_comp`: a pinned isomorphism commutes with the actions of the Galois group. This is not
  part of the definition.
* `DualGroup.PinnedIso.refl`, `DualGroup.PinnedIso.symm` and `DualGroup.PinnedIso.trans`.

The existence of a pinned isomorphism between any two dual groups of `D` follows from the isomorphism theorem for pinned
reductive groups. It is proved in `Functoriality/Dual/PinnedIsoExistence.lean`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 6.1.17 (isomorphism theorem).
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

section Pinning

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]

/-- Isomorphic lattices have the same rank. -/
theorem rank_eq_of_addEquiv {r s : ℕ} (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin s) →₀ ℤ)) : r = s := by
  simpa using φ.toIntLinearEquiv.finrank_eq

/-- Let `Q` be the pinning `P` after a change of the character lattice by an isomorphism `ψ`. If an automorphism `a` of
the group acts on the pinning `P` through the lattice automorphism `φ`, then it acts on the pinning `Q` through the
conjugate of `φ` by `ψ`. The two lattices have the same rank, but this is not assumed to hold by definition. So `Q` is
described by its data here, not as `P.reindex ψ`. -/
theorem comapOfIso_eq_reindex_of_changeOfLattice {r s : ℕ} {P : Pinning k H r} {Q : Pinning k H s}
    (ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin s) →₀ ℤ))
    (htorus : Q.torus.coordinateMap =
      P.torus.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k ψ).hom)
    (hborel : Q.borel = P.borel)
    (hroot : ∀ α (hQ : Q.torus.IsSimpleRoot Q.borel (ψ α)) (hP : P.torus.IsSimpleRoot P.borel α),
      Q.rootVector ⟨ψ α, hQ⟩ = P.rootVector ⟨α, hP⟩)
    {a : H ≅ H} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} (ha : P.comapOfIso a = P.reindex φ) :
    Q.comapOfIso a = Q.reindex (ψ.symm.trans (φ.trans ψ)) := by
  obtain rfl := rank_eq_of_addEquiv ψ
  have hQ : Q = P.reindex ψ := by
    refine Pinning.ext_rootVector (SplitMaximalTorus.ext ?_) ?_ fun α h h' ↦ ?_
    · rw [htorus, Pinning.reindex_torus, SplitMaximalTorus.reindex_coordinateMap]
    · rw [hborel, Pinning.reindex_borel]
    · obtain ⟨β, rfl⟩ := ψ.surjective α
      have hβ : P.torus.IsSimpleRoot P.borel β := by
        have := (P.isSimpleRoot_reindex_iff ψ _).1 h'
        rwa [ψ.symm_apply_apply] at this
      rw [hroot β h hβ, Pinning.reindex_rootVector]
      exact congrArg P.rootVector (Subtype.ext (ψ.symm_apply_apply β).symm)
  rw [hQ, Pinning.comapOfIso_reindex, ha, Pinning.reindex_reindex, Pinning.reindex_reindex]
  congr 1
  ext1 x
  simp

end Pinning

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

namespace DualGroup

attribute [local instance] DualGroup.finiteType DualGroup.smooth

/-- The restriction of functions on the dual group to its maximal torus, whose characters are identified with the
cocharacters `Y` of the torus of `G`. -/
noncomputable def torusRestriction (Gd : DualGroup D) : Gd.coord →ₐc[ℂ] MonoidAlgebra ℂ (Multiplicative Y) :=
  (MonoidAlgebra.mapDomainBialgHom ℂ (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom).comp
    Gd.pinning.torus.coordinateMap.hom

/-- The root vector of the dual group at the simple coroot with index `i`. -/
noncomputable def rootVector (Gd : DualGroup D) {i : ι} (hi : i ∈ D.base.support) :
    Module.Dual ℂ (Bialgebra.CotangentSpace ℂ Gd.coord) :=
  Gd.pinning.rootVector ⟨Gd.charEquiv (D.rootDatum.coroot i), (Gd.isSimpleRoot_iff _).2 ⟨i, hi, rfl⟩⟩

/-- The simple roots of a dual group are the simple coroots of the root datum. -/
theorem exists_eq_charEquiv_coroot (Gd : DualGroup D)
    {α : ULift.{0} (Fin Gd.rank) →₀ ℤ} (hα : Gd.pinning.torus.IsSimpleRoot Gd.pinning.borel α) :
    ∃ i ∈ D.base.support, α = Gd.charEquiv (D.rootDatum.coroot i) := by
  obtain ⟨y, rfl⟩ := Gd.charEquiv.surjective α
  obtain ⟨i, hi, rfl⟩ := (Gd.isSimpleRoot_iff y).1 hα
  exact ⟨i, hi, rfl⟩

/-- A **pinned isomorphism** `Ĝ ≅ Ĝ'` between two dual groups of the same root datum: an isomorphism of algebraic
groups over `ℂ` that respects the pinnings and the identifications of the characters of the maximal tori with `Y`. -/
structure PinnedIso (Gd Gd' : DualGroup D) where
  /-- The isomorphism of coordinate rings. It goes in the opposite direction. -/
  coordIso : Gd'.coord ≅ Gd.coord
  /-- The isomorphism maps the maximal torus to the maximal torus, and it is the identity on the characters `Y`. -/
  torusRestriction_coordIso (a : Gd'.coord) :
    Gd.torusRestriction (coordIso.hom.hom a) = Gd'.torusRestriction a
  /-- The isomorphism maps the Borel subgroup to the Borel subgroup. -/
  coordIso_mem_borel_iff (a : Gd'.coord) : coordIso.hom.hom a ∈ Gd.pinning.borel ↔ a ∈ Gd'.pinning.borel
  /-- The differential of the isomorphism maps the simple root vectors to the simple root vectors. -/
  dualCotangentMap_rootVector {i : ι} (hi : i ∈ D.base.support) :
    Derivation.dualCotangentMap coordIso.hom.hom (Gd.rootVector hi) = Gd'.rootVector hi

namespace PinnedIso

variable {Gd Gd' Gd'' : DualGroup D}

/-- The parametrized maximal torus of `Ĝ` goes to that of `Ĝ'`, up to the change of the coordinates on `Y`. -/
theorem coordIso_comp_coordinateMap (e : PinnedIso Gd Gd') :
    e.coordIso.hom ≫ Gd.pinning.torus.coordinateMap = Gd'.pinning.torus.coordinateMap ≫
      (SplitTorus.characterCoordinateRingIso ℂ (Gd'.charEquiv.symm.trans Gd.charEquiv)).hom := by
  refine CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_)
  have h := e.torusRestriction_coordIso a
  simp only [torusRestriction, BialgHom.comp_apply] at h
  have h₁ := congrArg (MonoidAlgebra.mapDomainBialgHom ℂ (AddEquiv.toMultiplicative Gd.charEquiv).toMonoidHom) h
  rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom] at h₁
  have h₂ : (AddEquiv.toMultiplicative Gd.charEquiv).toMonoidHom.comp
      (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x ↦ congrArg Multiplicative.ofAdd (Gd.charEquiv.apply_symm_apply x.toAdd)
  rw [h₂, MonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_apply] at h₁
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, SplitTorus.hom_characterCoordinateRingIso_hom]
  exact h₁.trans (by rfl)

/-- All pinned isomorphisms carry the pinning of `Ĝ` to the same pinning of `Ĝ'`. -/
theorem comapOfIso_coordIso_eq (e e' : PinnedIso Gd Gd') :
    Gd.pinning.comapOfIso e.coordIso = Gd.pinning.comapOfIso e'.coordIso := by
  refine Pinning.ext_rootVector (SplitMaximalTorus.ext ?_) ?_ fun α h h' ↦ ?_
  · rw [Pinning.comapOfIso_torus, Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap,
      SplitMaximalTorus.comapOfIso_coordinateMap, e.coordIso_comp_coordinateMap, e'.coordIso_comp_coordinateMap]
  · ext a
    simp only [Pinning.comapOfIso_borel, HopfIdeal.mem_comapOfSurjective]
    exact (e.coordIso_mem_borel_iff a).trans (e'.coordIso_mem_borel_iff a).symm
  · obtain ⟨i, hi, rfl⟩ := Gd.exists_eq_charEquiv_coroot ((Gd.pinning.isSimpleRoot_comapOfIso_iff _ _).1 h)
    rw [Pinning.comapOfIso_rootVector, Pinning.comapOfIso_rootVector]
    exact (e.dualCotangentMap_rootVector hi).trans (e'.dualCotangentMap_rootVector hi).symm

/-- A pinned isomorphism is determined by its map on coordinate rings. -/
@[ext]
theorem ext {e e' : PinnedIso Gd Gd'} (h : e.coordIso = e'.coordIso) : e = e' := by
  cases e
  cases e'
  congr

/-- **Uniqueness.** There is at most one pinned isomorphism between two dual groups of the same root datum. -/
instance subsingleton : Subsingleton (PinnedIso Gd Gd') :=
  ⟨fun e e' ↦ PinnedIso.ext (comapOfIso_injective Gd.pinning (comapOfIso_coordIso_eq e e'))⟩

/-- **A pinned isomorphism commutes with the actions of the Galois group.** -/
theorem action_comp (e : PinnedIso Gd Gd') (s : Field.absoluteGaloisGroup F) :
    (Gd'.action s).asIso.hom ≫ e.coordIso.hom = e.coordIso.hom ≫ (Gd.action s).asIso.hom := by
  have h := comapOfIso_eq_reindex_of_changeOfLattice (P := Gd'.pinning) (Q := Gd.pinning.comapOfIso e.coordIso)
    (Gd'.charEquiv.symm.trans Gd.charEquiv)
    (by
      rw [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap]
      exact e.coordIso_comp_coordinateMap)
    (by
      ext a
      rw [Pinning.comapOfIso_borel, HopfIdeal.mem_comapOfSurjective]
      exact e.coordIso_mem_borel_iff a)
    (fun α hQ hP ↦ by
      obtain ⟨i, hi, rfl⟩ := Gd'.exists_eq_charEquiv_coroot hP
      rw [Pinning.comapOfIso_rootVector]
      refine Eq.trans (congrArg _ (congrArg Gd.pinning.rootVector (Subtype.ext ?_)))
        (e.dualCotangentMap_rootVector hi)
      simp)
    (Gd'.comapOfIso_action s)
  have h' : (Gd'.action s).asIso ≪≫ e.coordIso = e.coordIso ≪≫ (Gd.action s).asIso := by
    refine comapOfIso_injective Gd.pinning ?_
    change Gd.pinning.comapOfIso _ = Gd.pinning.comapOfIso _
    rw [← Pinning.comapOfIso_comapOfIso, h, ← Pinning.comapOfIso_comapOfIso, Gd.comapOfIso_action,
      Pinning.comapOfIso_reindex]
    congr 1
    ext1 x
    simp
  exact congrArg Iso.hom h'

/-- The identity is a pinned isomorphism. -/
@[simps]
def refl (Gd : DualGroup D) : PinnedIso Gd Gd where
  coordIso := Iso.refl _
  torusRestriction_coordIso _ := rfl
  coordIso_mem_borel_iff _ := Iff.rfl
  dualCotangentMap_rootVector hi := by
    rw [Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, Derivation.dualCotangentMap_id, LinearMap.id_apply]

/-- The inverse of a pinned isomorphism is a pinned isomorphism. -/
@[simps]
def symm (e : PinnedIso Gd Gd') : PinnedIso Gd' Gd where
  coordIso := e.coordIso.symm
  torusRestriction_coordIso a := by
    rw [← e.torusRestriction_coordIso]
    exact congrArg Gd.torusRestriction (e.coordIso.inv_hom_id_apply a)
  coordIso_mem_borel_iff a := by
    rw [← e.coordIso_mem_borel_iff]
    exact iff_of_eq (congrArg (· ∈ Gd.pinning.borel) (e.coordIso.inv_hom_id_apply a))
  dualCotangentMap_rootVector hi := by
    rw [← e.dualCotangentMap_rootVector hi, ← LinearMap.comp_apply, ← Derivation.dualCotangentMap_comp,
      ← CommHopfAlgCat.hom_comp, Iso.symm_hom, Iso.inv_hom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      Derivation.dualCotangentMap_id, LinearMap.id_apply]

/-- The composite of two pinned isomorphisms is a pinned isomorphism. -/
@[simps]
def trans (e : PinnedIso Gd Gd') (e' : PinnedIso Gd' Gd'') : PinnedIso Gd Gd'' where
  coordIso := e'.coordIso ≪≫ e.coordIso
  torusRestriction_coordIso a := by
    rw [← e'.torusRestriction_coordIso, ← e.torusRestriction_coordIso]
    rfl
  coordIso_mem_borel_iff a := (e.coordIso_mem_borel_iff _).trans (e'.coordIso_mem_borel_iff a)
  dualCotangentMap_rootVector hi := by
    rw [← e'.dualCotangentMap_rootVector hi, ← e.dualCotangentMap_rootVector hi, ← LinearMap.comp_apply,
      ← Derivation.dualCotangentMap_comp, ← CommHopfAlgCat.hom_comp]
    rfl

end PinnedIso

end DualGroup

end Functoriality
