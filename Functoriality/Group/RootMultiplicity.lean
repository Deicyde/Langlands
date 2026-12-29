/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.RootSpaces.Levi
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# The multiplicities of the absolute roots

Let `D` be an absolute root datum of a connected reductive group `G` over `F`. Its lattice `X` is the group of
characters of a maximal torus over the algebraic closure of `F`. The **multiplicity** of a character is the dimension of
its weight space in the Lie algebra of `G` over the algebraic closure (`weightMultiplicity`). The nonzero characters
with a positive multiplicity are the roots of `D` (`weightMultiplicity_ne_zero_iff`).

**All roots have the multiplicity one** (`weightMultiplicity_root_eq_one`), in every characteristic. This is the theorem
`finrank_adjointWeightSpace_eq_one` of `Functoriality.Group.RootSpaces.Levi` over the algebraic closure of `F`. So the
characters `χ` and `-χ` have the same multiplicity (`weightMultiplicity_neg`).
-/

@[expose] public section

open CategoryTheory Module TauCeti TensorProduct

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)

/-- The restriction of functions on `G` to the maximal torus of `D` over the algebraic closure of `F`, with values in
the group algebra of the characters of the torus. -/
noncomputable abbrev torusCoordinateMap : AlgebraicClosure F ⊗[F] G.obj →ₐc[AlgebraicClosure F]
    MonoidAlgebra (AlgebraicClosure F)
      (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus)) :=
  (CommHopfAlgCat.mkQuotient G.obj D.torus).hom.characterRestriction
    (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top

/-- The **multiplicity** of a character `χ ∈ X` of the maximal torus of `D` in the Lie algebra of `G`: the dimension of
its weight space over the algebraic closure of `F`. -/
noncomputable def weightMultiplicity (χ : X) : ℕ :=
  finrank (AlgebraicClosure F) (Derivation.adjointWeightSpace (torusCoordinateMap D) (D.characterEquiv χ).toMul)

/-- A nonzero character has a positive multiplicity exactly if it is a root. -/
theorem weightMultiplicity_ne_zero_iff {χ : X} (hχ : χ ≠ 0) :
    weightMultiplicity D χ ≠ 0 ↔ ∃ j, D.rootDatum.root j = χ := by
  have h := D.mem_absoluteRoots_iff (χ := D.characterEquiv χ)
  rw [HopfIdeal.mem_absoluteRoots_iff, Derivation.mem_nontrivialAdjointWeights] at h
  have h₁ : (D.characterEquiv χ).toMul ≠ 1 := fun h₁ ↦ hχ (D.characterEquiv.map_eq_zero_iff.1 (toMul_eq_one.1 h₁))
  rw [weightMultiplicity, ne_eq, Submodule.finrank_eq_zero]
  exact ((and_iff_right h₁).symm.trans h).trans (exists_congr fun j ↦ D.characterEquiv.injective.eq_iff)

/-- The restriction of functions to the maximal torus is surjective. -/
private theorem torusCoordinateMap_surjective : Function.Surjective (torusCoordinateMap D :) :=
  BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- **All roots have the multiplicity one.** -/
theorem weightMultiplicity_root_eq_one (j : ι) : weightMultiplicity D (D.rootDatum.root j) = 1 := by
  let K := AlgebraicClosure F
  let GK := FiniteTypeCommHopfAlgCat.baseChange (K := K) G
  let M := CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus)
  let π : GK →ₐc[K] MonoidAlgebra K M := torusCoordinateMap D
  have hπ : Function.Surjective π := torusCoordinateMap_surjective D
  -- a basis of the character lattice gives coordinates `S` of the maximal torus over the algebraic closure
  obtain ⟨n, ⟨c⟩⟩ := exists_characterLattice_addEquiv_of_torus F _ D.isTorus
  let c' : M ≃* Multiplicative (ULift.{0} (Fin n) →₀ ℤ) :=
    AddEquiv.toMultiplicativeRight (c.trans (Finsupp.domCongr Equiv.ulift.symm))
  let e := MonoidAlgebra.domCongrBialgEquiv K K c'
  have hs : Function.Surjective (e.toBialgHom.comp π) := e.surjective.comp hπ
  have hT : HopfIdeal.IsMaximalTorus K GK.obj (HopfIdeal.kerOfSurjective (e.toBialgHom.comp π) hs) := by
    convert D.isMaximalTorus_baseChange using 1
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff]
    refine (map_eq_zero_iff e e.injective).trans ((BialgHom.characterRestriction_eq_iff _ _).trans ?_)
    rw [map_zero]
    exact Iff.rfl
  let S : SplitMaximalTorus K GK.obj n :=
    ⟨_root_.CommHopfAlgCat.ofHom (e.toBialgHom.comp π), hs, fun K' _ _ _ ↦ hT.baseChange K'⟩
  -- the weight space of a root `α` for `π` is the weight space of `c'(α)` for `S`, so it is a line
  let α : M := (D.characterEquiv (D.rootDatum.root j)).toMul
  have hSα : Derivation.adjointWeightSpace S.coordinateMap.hom (c' α) = Derivation.adjointWeightSpace π α :=
    Derivation.adjointWeightSpace_domCongr c' π α
  have hα := (HopfIdeal.mem_absoluteRoots_iff (χ := D.characterEquiv (D.rootDatum.root j)) ..).1
    (D.mem_absoluteRoots_iff.2 ⟨j, rfl⟩)
  have h := finrank_adjointWeightSpace_eq_one (D.reductive.baseChange (K := K)) S (α := c' α) <| by
    rw [Derivation.mem_nontrivialAdjointWeights] at hα ⊢
    exact ⟨(map_ne_one_iff c' c'.injective).2 hα.1, fun h ↦ hα.2 (hSα.symm.trans h)⟩
  exact (congrArg (fun V : Submodule K _ ↦ finrank K V) hSα).symm.trans h

/-- The characters `χ` and `-χ` have the same multiplicity. -/
theorem weightMultiplicity_neg (χ : X) : weightMultiplicity D (-χ) = weightMultiplicity D χ := by
  let := D.rootDatum.indexNeg
  obtain rfl | hχ := eq_or_ne χ 0
  · rw [neg_zero]
  by_cases h : ∃ j, D.rootDatum.root j = χ
  · obtain ⟨j, rfl⟩ := h
    rw [← RootPairing.root_neg_index, weightMultiplicity_root_eq_one, weightMultiplicity_root_eq_one]
  · have h' : ¬∃ j, D.rootDatum.root j = -χ := fun ⟨j, hj⟩ ↦
      h ⟨-j, by rw [RootPairing.root_neg_index, hj, neg_neg]⟩
    rw [not_ne_iff.1 (mt (weightMultiplicity_ne_zero_iff D hχ).1 h),
      not_ne_iff.1 (mt (weightMultiplicity_ne_zero_iff D (neg_ne_zero.2 hχ)).1 h')]

end Functoriality
