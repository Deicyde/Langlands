/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
public import Functoriality.Weil.Frobenius
import TauCeti.FieldTheory.Finite.Galois.ZHat
import TauCeti.FieldTheory.KrullTopology

/-!
# Geometric Frobenius elements at a place are conjugate up to inertia

A geometric Frobenius element at a place `v` depends on an embedding of the algebraic closure of `F` in the one of `F_v`
and on an element of the local Weil group. This file compares two of them.

* `decompositionHom i`: the restriction from the absolute Galois group of `F_v` to the one of `F`, along an embedding
  `i` of algebraic closures. Its image is a decomposition group at `v`.
* `denseRange_zpow_constantFrobenius`: the powers of the Frobenius are dense in the Galois group of the constants.
* `exists_constantAction_eq_mul_zpow`: up to a power of the Frobenius, every element of the Galois group of the
  constants comes from the decomposition group.
* `PlaceEmbedding.exists_eq_smul`: two embeddings differ by an element of the Weil group of `F` and an element of the
  absolute Galois group of `F_v`.
* `GeometricFrobenius.exists_conj`: two geometric Frobenius elements at `v` are conjugate in the Weil group up to an
  element of an inertia group.

This is a first step towards `IsGoodPlace.map_parameter_of_geometricFrobenius`: the matching of Satake parameters at a
good place does not depend on the Frobenius element.
-/

@[expose] public section

open TauCeti ValuativeRel
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The Galois group of `F` acts continuously on the constants. -/
theorem continuous_constantAction : Continuous (constantAction k F) := by
  have h₁ := InfiniteGalois.restrictNormalHom_continuous (k := k) (K := AlgebraicClosure F)
    (algebraicClosure k (AlgebraicClosure F))
  have h₂ : Continuous (AlgEquiv.restrictScalarsHom k : Gal(AlgebraicClosure F/F) →* Gal(AlgebraicClosure F/k)) :=
    AlgEquiv.continuous_restrictScalarsHom k F (AlgebraicClosure F)
  exact h₁.comp h₂

variable [IsGlobalFunctionField k F] {v : Place k F}

/-- The powers of the arithmetic Frobenius are dense in the Galois group of the algebraic closure of the constants. -/
theorem denseRange_zpow_constantFrobenius : DenseRange fun n : ℤ ↦ constantFrobenius k F ^ n := by
  have : Finite k := IsGlobalFunctionField.finite F
  let _ : Fintype k := Fintype.ofFinite k
  have : IsAlgClosed (algebraicClosure k (AlgebraicClosure F)) := IsAlgClosure.isAlgClosed k
  let e := TauCeti.FiniteField.galoisGroupEquivZHat k (algebraicClosure k (AlgebraicClosure F))
  have h : (fun n : ℤ ↦ constantFrobenius k F ^ n) = e.symm ∘ fun n : ℤ ↦ zHat.gen ^ n := by
    funext n
    exact ((map_zpow e.symm _ n).trans
      (congrArg (· ^ n) (TauCeti.FiniteField.galoisGroupEquivZHat_symm_apply_gen k _))).symm
  rw [h]
  exact e.symm.surjective.denseRange.comp zHat.denseRange_zpow_gen e.symm.continuous

/-- The restriction from the absolute Galois group of the completion `F_v` to the one of `F`, along an embedding of
algebraic closures. Its image is a decomposition group at `v`. -/
noncomputable def decompositionHom (i : PlaceEmbedding v) :
    Field.absoluteGaloisGroup v.Completion →ₜ* Field.absoluteGaloisGroup F :=
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  haveI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  Field.absoluteGaloisGroup.mapOfAlgebra F v.Completion

omit [IsGlobalFunctionField k F] in
/-- The restriction along `i` is determined by its action. -/
theorem apply_decompositionHom_smul (i : PlaceEmbedding v) (g : Field.absoluteGaloisGroup v.Completion)
    (x : AlgebraicClosure F) : i (decompositionHom i g • x) = g • i x := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  let σ : Gal(AlgebraicClosure v.Completion/v.Completion) := g
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) (AlgebraicClosure F) x

/-- Some element of the decomposition group acts on the constants as a positive power of the Frobenius. -/
theorem exists_constantAction_decompositionHom_eq_pow (i : PlaceEmbedding v) :
    ∃ (d : ℕ) (g : Field.absoluteGaloisGroup v.Completion),
      d ≠ 0 ∧ constantAction k F (decompositionHom i g) = constantFrobenius k F ^ d := by
  obtain ⟨w, hw⟩ := ClassFieldTheory.surjective_weilDegree v.Completion (.ofAdd 1)
  have hσ := ClassFieldTheory.weilDegree_eq_ofAdd_one_iff.1 hw
  obtain ⟨d, hd⟩ := exists_natCard_residueField v
  refine ⟨d, ClassFieldTheory.weilToAbsolute v.Completion w, ?_, ?_⟩
  · rintro rfl
    exact (Finite.one_lt_card (α := 𝓀[v.Completion])).ne' (hd.trans (pow_zero _))
  · ext x
    rw [constantFrobenius_pow_apply]
    refine i.injective ?_
    have h : ((constantAction k F (decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w)) x :
        algebraicClosure k (AlgebraicClosure F)) : AlgebraicClosure F) =
          decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w) • (x : AlgebraicClosure F) :=
      AlgEquiv.restrictNormal_commutes _ _ x
    obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v x
    change i (constantAction k F _ x : AlgebraicClosure F) = i ((x : AlgebraicClosure F) ^ Nat.card k ^ d)
    rw [h, apply_decompositionHom_smul]
    exact (isArithFrobeniusLift_iff.1 hσ (i x) r hr (by rw [← map_pow, hx])).trans (by rw [hd, map_pow])

/-- Let the powers of `φ` be dense in a topological group, and let a closed subgroup contain a positive power `φ ^ d`.
Then its translates by powers of `φ` cover the group.

*Proof.* The union of its translates by `1, φ, …, φ ^ (d - 1)` is closed and contains all powers of `φ`. -/
theorem exists_mul_zpow_mem_of_denseRange {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {φ : G}
    (hφ : DenseRange fun n : ℤ ↦ φ ^ n) {S : Subgroup G} (hS : IsClosed (S : Set G)) {d : ℕ} (hd : d ≠ 0)
    (h : φ ^ d ∈ S) (γ : G) : ∃ s ∈ S, ∃ n : ℤ, γ = s * φ ^ n := by
  have hU : IsClosed (⋃ m : Fin d, (· * φ ^ (m : ℕ)) '' (S : Set G)) :=
    isClosed_iUnion_of_finite fun m ↦ (Homeomorph.mulRight (φ ^ (m : ℕ))).isClosedMap _ hS
  have hγ : γ ∈ ⋃ m : Fin d, (· * φ ^ (m : ℕ)) '' (S : Set G) := by
    refine hU.closure_subset_iff.2 ?_ (hφ γ)
    rintro _ ⟨n, rfl⟩
    have hd' : (0 : ℤ) < d := by omega
    have h₀ := Int.emod_nonneg n hd'.ne'
    have h₁ := Int.emod_lt_of_pos n hd'
    refine Set.mem_iUnion.2 ⟨⟨(n % d).toNat, by omega⟩, (φ ^ d) ^ (n / d), zpow_mem h _, ?_⟩
    change (φ ^ d) ^ (n / d) * φ ^ (n % d).toNat = φ ^ n
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h₀, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
  obtain ⟨m, s, hs, h⟩ := Set.mem_iUnion.1 hγ
  exact ⟨s, hs, m, by rw [zpow_natCast]; exact h.symm⟩

/-- Up to a power of the Frobenius, every element of the Galois group of the constants comes from the decomposition
group. -/
theorem exists_constantAction_eq_mul_zpow (i : PlaceEmbedding v) (γ : Gal(algebraicClosure k (AlgebraicClosure F)/k)) :
    ∃ (g : Field.absoluteGaloisGroup v.Completion) (n : ℤ),
      γ = constantAction k F (decompositionHom i g) * constantFrobenius k F ^ n := by
  obtain ⟨d, g₀, hd, hg₀⟩ := exists_constantAction_decompositionHom_eq_pow i
  have hf : Continuous fun g : Field.absoluteGaloisGroup v.Completion ↦ constantAction k F (decompositionHom i g) :=
    continuous_constantAction.comp (map_continuous (decompositionHom i))
  -- the image of the decomposition group is compact
  have hr : IsClosed (((constantAction k F).comp (decompositionHom i).toMonoidHom).range :
      Set Gal(algebraicClosure k (AlgebraicClosure F)/k)) := by
    have : T2Space Gal(algebraicClosure k (AlgebraicClosure F)/k) := krullTopology_t2
    rw [MonoidHom.coe_range]
    exact (isCompact_range hf).isClosed
  obtain ⟨_, ⟨g, rfl⟩, n, h⟩ :=
    exists_mul_zpow_mem_of_denseRange denseRange_zpow_constantFrobenius hr hd ⟨g₀, hg₀⟩ γ
  exact ⟨g, n, h⟩

/-- Two embeddings of the algebraic closure of `F` in the one of `F_v` differ by an element of the Weil group of `F` and
an element of the absolute Galois group of `F_v`. -/
theorem PlaceEmbedding.exists_eq_smul (i i' : PlaceEmbedding v) :
    ∃ (w : WeilGroup k F) (g : Field.absoluteGaloisGroup v.Completion),
      ∀ x : AlgebraicClosure F, i' x = g • i (WeilGroup.toGalois k F w • x) := by
  -- they differ by an element `s` of the absolute Galois group of `F`
  obtain ⟨s, hs⟩ : ∃ s : Field.absoluteGaloisGroup F, ∀ x, i' x = i (s • x) := by
    let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
    have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
      .of_algebraMap_eq fun x ↦ (i.commutes x).symm
    let e := Normal.algHomEquivAut F (AlgebraicClosure v.Completion) (AlgebraicClosure F)
    exact ⟨e i', fun x ↦ (DFunLike.congr_fun (e.symm_apply_apply i') x).symm⟩
  obtain ⟨g, n, h⟩ := exists_constantAction_eq_mul_zpow i (constantAction k F s)
  refine ⟨⟨((decompositionHom i g)⁻¹ * s, .ofAdd n), ?_⟩, g, fun x ↦ ?_⟩
  · change constantAction k F ((decompositionHom i g)⁻¹ * s) = constantFrobenius k F ^ n
    rw [map_mul, map_inv, h, inv_mul_cancel_left]
  · change i' x = g • i (((decompositionHom i g)⁻¹ * s) • x)
    rw [← apply_decompositionHom_smul, smul_smul, mul_inv_cancel_left, hs]

/-- Restriction from the local Weil group to the global one is compatible with products. -/
theorem IsWeilRestriction.mul {i : PlaceEmbedding v} {a b : ClassFieldTheory.WeilGroup v.Completion}
    {a' b' : WeilGroup k F} (ha : IsWeilRestriction i a a') (hb : IsWeilRestriction i b b') :
    IsWeilRestriction i (a * b) (a' * b') := fun x ↦ by
  rw [map_mul, map_mul, mul_smul, mul_smul, ha, hb]

/-- Restriction from the local Weil group to the global one is compatible with inverses. -/
theorem IsWeilRestriction.inv {i : PlaceEmbedding v} {a : ClassFieldTheory.WeilGroup v.Completion}
    {a' : WeilGroup k F} (ha : IsWeilRestriction i a a') : IsWeilRestriction i a⁻¹ a'⁻¹ := fun x ↦ by
  rw [map_inv, map_inv, eq_inv_smul_iff, ← ha, smul_inv_smul]

/-- Conjugation in the absolute Galois group preserves the local Weil group and the degree. -/
theorem exists_weilToAbsolute_eq_conj {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (g : Field.absoluteGaloisGroup K) (a : ClassFieldTheory.WeilGroup K) :
    ∃ b : ClassFieldTheory.WeilGroup K,
      ClassFieldTheory.weilToAbsolute K b = g * ClassFieldTheory.weilToAbsolute K a * g⁻¹ ∧
        ClassFieldTheory.weilDegree K b = ClassFieldTheory.weilDegree K a := by
  obtain ⟨b, hb⟩ : g * ClassFieldTheory.weilToAbsolute K a * g⁻¹ ∈ (ClassFieldTheory.weilToAbsolute K).range := by
    rw [ClassFieldTheory.range_weilToAbsolute]
    exact (ClassFieldTheory.localWeilGroup_normal K).conj_mem _ (ClassFieldTheory.weilToAbsolute_mem_localWeilGroup a) g
  refine ⟨b, hb, zHat.ofInt_injective ?_⟩
  rw [← ClassFieldTheory.unramifiedCoordinate_weilDegree, ← ClassFieldTheory.unramifiedCoordinate_weilDegree, hb]
  exact congrArg _ (mul_inv_cancel_comm
    (g : Field.absoluteGaloisGroupAbelianization K) (ClassFieldTheory.weilToAbsolute K a))

/-- **Two geometric Frobenius elements at a place are conjugate in the Weil group up to inertia.** The same element `w`
of the Weil group relates the two embeddings of algebraic closures, up to an element `g` of the absolute Galois group of
the completion. -/
theorem GeometricFrobenius.exists_conj (Φ Φ' : GeometricFrobenius v) :
    ∃ (w u : WeilGroup k F) (g : Field.absoluteGaloisGroup v.Completion),
      (∀ x : AlgebraicClosure F, Φ'.embedding x = g • Φ.embedding (WeilGroup.toGalois k F w • x)) ∧
      IsInertiaElement v u ∧ Φ'.element = w⁻¹ * (Φ.element * u) * w := by
  obtain ⟨w, g, h⟩ := PlaceEmbedding.exists_eq_smul Φ.embedding Φ'.embedding
  obtain ⟨b, hb, hdeg⟩ := exists_weilToAbsolute_eq_conj g⁻¹ Φ'.localElement
  have hr : IsWeilRestriction Φ.embedding b (w * Φ'.element * w⁻¹) := fun y ↦ by
    have h₁ (z : AlgebraicClosure F) : Φ.embedding (WeilGroup.toGalois k F w • z) = g⁻¹ • Φ'.embedding z := by
      rw [h, inv_smul_smul]
    rw [map_mul, map_mul, mul_smul, mul_smul, h₁, Φ'.isWeilRestriction, hb, inv_inv, mul_smul, mul_smul, h,
      ← mul_smul _ _ y, ← map_mul, mul_inv_cancel, map_one, one_smul]
  refine ⟨w, Φ.element⁻¹ * (w * Φ'.element * w⁻¹), g, h,
    ⟨Φ.embedding, Φ.localElement⁻¹ * b, ?_, Φ.isWeilRestriction.inv.mul hr⟩, by group⟩
  rw [map_mul, map_inv, hdeg, Φ.weilDegree_localElement, Φ'.weilDegree_localElement, inv_mul_cancel]

end Functoriality
