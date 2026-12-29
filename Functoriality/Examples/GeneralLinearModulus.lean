/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
public import Functoriality.Local.UnramifiedCharacter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
import TauCeti.GroupTheory.Coset.Card
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# The modulus character of the Borel subgroup of `GL_n`

Let `B` be the group of upper triangular matrices in `GL_n` over the completion `F_v` of a global function field. The
normalized principal series are defined with the square root of the modulus character of `B(F_v)`, which is Mathlib's
`MeasureTheory.Measure.modularCharacter`. This file computes it.

* `modularCharacter_generalLinearBorel_eq_prod_lt`: the modulus character is `b ↦ ∏_{i < j} |bᵢᵢ / bⱼⱼ|`. In
  `modularCharacter_generalLinearBorel` the same product is written with `TauCeti.borelModulusChar`.
* `modularCharacter_generalLinearBorel_eq_prod`: so its value at `b` is `∏ i, q ^ ((2 i - n - 1) ord(bᵢᵢ))`, for
  `i = 1, …, n` and the number `q` of elements of the residue field.
* `sqrt_modularCharacter_generalLinearBorel`: its square root is the unramified character `(χ₁, …, χₙ)` with
  `χᵢ(ϖ) = √q ^ (2 i - n - 1)`. Here `√q` is the positive square root, as the nonzero complex number
  `sqrtResidueCard v`.

In the statements the index `i` begins with `0`, so the exponent `2 i - n - 1` becomes `2 i + 1 - n`. For `n = 2` the
modulus character is `b ↦ |b₁₁ / b₂₂|`, and it is `q⁻¹` at `diag(ϖ, 1)`.

## The proof

An upper triangular matrix with diagonal entries `1` lies in a compact subgroup, so the modulus character is trivial
there, and it is enough to know its values at the diagonal matrices. The value at a diagonal matrix `t` is the factor by
which conjugation by `t` scales a Haar measure of `B(F_v)`. It is also the factor for the subgroup of unipotent
matrices, which TauCeti computes: the group of integral points of `B` is a product of the integral diagonal matrices,
which commute with `t`, and the integral unipotent matrices (`conjModulus_eq_of_forall_exists`).
-/

@[expose] public section

open TauCeti CategoryTheory MeasureTheory
open scoped PlaceCompletionExtension TauCeti.PointTopology NNReal Pointwise

namespace Functoriality

section LocalField

variable {K m : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype m]
  [LinearOrder m]

open Subgroup in
/-- Let `N ≤ B` be subgroups of `G` and `t` an element that normalizes both. Let `U` be a compact open subgroup of `B`
such that every element of `U` is the product of an element of `N` and an element of `U` that commutes with `t`. Then
conjugation by `t` scales the Haar measures of `B` and of `N` by the same factor. -/
private theorem conjModulus_eq_of_forall_exists {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} [NonarchimedeanGroup B] [WeaklyLocallyCompactSpace B] [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N] (hNB : N ≤ B) (hN : IsClosed (N : Set G)) {t : G} (htB : t ∈ normalizer (B : Set G))
    (htN : t ∈ normalizer (N : Set G)) {U : Subgroup G} (hUB : U ≤ B) (ho : IsOpen (U.subgroupOf B : Set B))
    (hc : IsCompact (U : Set G)) (h : ∀ u ∈ U, ∃ d ∈ U, t * d * t⁻¹ = d ∧ u * d⁻¹ ∈ N) :
    B.conjModulus ⟨t, htB⟩ = N.conjModulus ⟨t, htN⟩ := by
  let c : G →* G := (MulAut.conj t).toMonoidHom
  have ho' : IsOpen ((U ⊓ N).subgroupOf N : Set N) := by
    rw [inf_subgroupOf_right]
    exact ho.preimage (_root_.continuous_inclusion hNB)
  have hc' : IsCompact ((U ⊓ N : Subgroup G) : Set G) := hc.inter_right hN
  have hNc : N.map c = N := mem_normalizer_iff_map_conj_eq.mp htN
  have h₁ : U.relIndex (U.map c) = (U ⊓ N).relIndex ((U ⊓ N).map c) := by
    rw [relIndex_eq_relIndex_of_subset_mul (map_mono inf_le_left : (U ⊓ N).map c ≤ _), ← inf_relIndex_right U,
      ← inf_relIndex_right (U ⊓ N), inf_assoc, inf_eq_right.mpr ((map_mono inf_le_right).trans hNc.le)]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨d, hd, htd, hud⟩ := h u hu
    exact ⟨c (u * d⁻¹), ⟨_, ⟨U.mul_mem hu (U.inv_mem hd), hud⟩, rfl⟩, c d, (congrArg (· ∈ U) htd).mpr hd, by simp⟩
  have h₂ : (U.map c).relIndex U = ((U ⊓ N).map c).relIndex (U ⊓ N) := by
    rw [relIndex_eq_relIndex_of_subset_mul (inf_le_left : U ⊓ N ≤ U), map_inf_eq _ _ _ (MulAut.conj t).injective, hNc,
      ← inf_relIndex_right (U.map c), ← inf_relIndex_right (U.map c ⊓ N), inf_assoc,
      inf_eq_right.mpr (inf_le_right : U ⊓ N ≤ N)]
    intro u hu
    obtain ⟨d, hd, htd, hud⟩ := h u hu
    exact ⟨u * d⁻¹, ⟨U.mul_mem hu (U.inv_mem hd), hud⟩, d, ⟨d, hd, htd⟩, by simp⟩
  rw [conjModulus_apply_eq_indexRatio _ hUB ho hc, conjModulus_apply_eq_indexRatio _ inf_le_right ho' hc',
    indexRatio_def, indexRatio_def]
  exact congrArg₂ (fun a b : ℕ ↦ (a : ℚ≥0) / b) h₁ h₂

/-- The unipotent upper triangular matrices, in two forms. -/
private theorem unitriangularSubgroup_id {R : Type*} [CommRing R] :
    unitriangularSubgroup (id : m → m) R = upperUnitriangularGroup m R := by
  ext g
  rw [mem_unitriangularSubgroup, UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    Matrix.blockUnitriangular_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ (h rfl).trans (Matrix.one_apply_eq i), ?_⟩
  rintro h i _ rfl
  exact (h i).trans (Matrix.one_apply_eq _).symm

/-- If an upper triangular matrix comes from an invertible matrix over a subring, then so does its diagonal. -/
private theorem diagonal_diag_mem_range_map {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {u : upperTriangularGroup m S}
    (hu : (u : GL m S) ∈ (Matrix.GeneralLinearGroup.map (n := m) f).range) :
    Matrix.GeneralLinearGroup.diagonal (UpperTriangularGroup.diag u) ∈
      (Matrix.GeneralLinearGroup.map (n := m) f).range := by
  obtain ⟨h, hh⟩ := hu
  have hval (i j : m) : f (h.val i j) = (u : GL m S).val i j :=
    (Matrix.GeneralLinearGroup.map_apply f i j h).symm.trans (congrArg (fun g : GL m S ↦ g.val i j) hh)
  have hmem : h ∈ upperTriangularGroup m R := UpperTriangularGroup.mem_iff.mpr fun i j hij ↦
    hf ((hval i j).trans ((UpperTriangularGroup.isUpperTriangular u hij).trans (map_zero f).symm))
  refine ⟨Matrix.GeneralLinearGroup.diagonal (UpperTriangularGroup.diag ⟨h, hmem⟩), ?_⟩
  rw [map_diagGL]
  refine congrArg _ (funext fun i ↦ Units.ext ?_)
  rw [UpperTriangularGroup.diag_apply_val, ← hval]
  exact congrArg f (UpperTriangularGroup.diag_apply_val _ i)

open ValuativeRel in
/-- The modular character of the group of upper triangular matrices over a local field, at the diagonal matrices. -/
private theorem modularCharacter_diagonalHom [LocallyCompactSpace (upperTriangularGroup m K)] (t : m → Kˣ) :
    Measure.modularCharacter (UpperTriangularGroup.diagonalHom t) =
      normalizedAbsoluteValue K (borelModulusChar (MonoidHom.id Kˣ) t : Kˣ) := by
  let N : Subgroup (GL m K) := unitriangularSubgroup (id : m → m) K
  let R := (Matrix.GeneralLinearGroup.map (n := m) (Subring.subtype 𝒪[K])).range
  have hNB : N ≤ upperTriangularGroup m K :=
    unitriangularSubgroup_id.le.trans UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  -- the invertible matrices over the ring of integers form a compact open subgroup
  have ho : Topology.IsOpenEmbedding (Matrix.GeneralLinearGroup.map (n := m) (Subring.subtype 𝒪[K])) :=
    (Valuation.isOpen_integer.isOpenEmbedding_subtypeVal).generalLinearGroup_map
  have hRo : IsOpen (R : Set (GL m K)) := ho.isOpen_range
  have hRc : IsCompact (R : Set (GL m K)) := isCompact_range ho.continuous
  have htB : Matrix.GeneralLinearGroup.diagonal t ∈ upperTriangularGroup m K := diagGL_mem_upperTriangularGroup t
  have htN : Matrix.GeneralLinearGroup.diagonal t ∈ Subgroup.normalizer (N : Set (GL m K)) :=
    blockTriangularGroup_le_normalizer_unitriangularSubgroup K id
      (upperTriangularGroup_le_blockTriangularGroup monotone_id htB)
  have hN : IsClosed (N : Set (GL m K)) := by
    rw [show N = _ from unitriangularSubgroup_id]
    exact isClosed_upperUnitriangularGroup m K
  -- so conjugation by a diagonal matrix has the same modulus on the upper triangular and on the unipotent matrices
  have h := conjModulus_eq_of_forall_exists hNB hN (Subgroup.le_normalizer htB) htN
    (U := upperTriangularGroup m K ⊓ R) inf_le_left
    (by rw [Subgroup.inf_subgroupOf_left]; exact hRo.preimage continuous_subtypeVal)
    (hRc.inter_left (isClosed_upperTriangularGroup m K)) fun u hu ↦
      ⟨Matrix.GeneralLinearGroup.diagonal (UpperTriangularGroup.diag ⟨u, hu.1⟩),
        ⟨diagGL_mem_upperTriangularGroup _, diagonal_diag_mem_range_map Subtype.val_injective hu.2⟩, by
          rw [mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, mul_comm], by
          rw [show N = _ from unitriangularSubgroup_id]
          exact (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨u, hu.1⟩ _).mpr rfl⟩
  have h₁ := conjModulus_unitriangularSubgroup_id (UpperTriangularGroup.diagonalHom t)
  rw [UpperTriangularGroup.diag_diagonalHom] at h₁
  borelize ↥(upperTriangularGroup m K)
  have h₂ : ContinuousAut.conj (UpperTriangularGroup.diagonalHom t) =
      (upperTriangularGroup m K).normalizerConj ⟨_, Subgroup.le_normalizer htB⟩ := by
    ext x : 2
    simp
  rw [← mulEquivHaarChar_conj, h₂, Measure.mulEquivHaarChar_normalizerConj_eq_conjModulus, h, ← h₁]
  congr!
  simp

end LocalField

section Place

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {n : ℕ} {v : Place k F}

/-- The modulus character of the Borel subgroup of upper triangular matrices of `GL_n`: its value at `b ∈ B(F_v)` is the
absolute value of the product of the quotients `bᵢᵢ / bⱼⱼ` for `i < j`. -/
theorem modularCharacter_generalLinearBorel
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    Measure.modularCharacter b = normalizedAbsoluteValue v.Completion
      (borelModulusChar (MonoidHom.id v.Completionˣ) (generalLinearBorelDiagonal n v b) : v.Completionˣ) := by
  -- the character is trivial on the matrices with diagonal entries `1`, since these lie in compact subgroups
  obtain ⟨K, hK, hb⟩ := exists_isCompact_subgroup_of_generalLinearBorelDiagonal_eq_one
    (b := b / generalLinearBorelTorus n v (generalLinearBorelDiagonal n v b)) (by
      rw [map_div, generalLinearBorelDiagonal_torus, div_self'])
  have h := map_mul Measure.modularCharacter (b / generalLinearBorelTorus n v (generalLinearBorelDiagonal n v b))
    (generalLinearBorelTorus n v (generalLinearBorelDiagonal n v b))
  rw [div_mul_cancel, modularCharacter_eq_one_of_mem_of_isCompact hK hb, one_mul] at h
  -- so it depends only on the diagonal
  have : LocallyCompactSpace (upperTriangularGroup (Fin n) v.Completion) :=
    (generalLinearBorelPoints n v).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  rw [h, ← modularCharacter_diagonalHom, ← ContinuousMulEquiv.modularCharacter_apply (generalLinearBorelPoints n v)]
  exact congrArg _ ((generalLinearBorelPoints n v).apply_symm_apply _)

/-- **The modulus character of the Borel subgroup** of upper triangular matrices of `GL_n` maps `b ∈ B(F_v)` to
`∏_{i < j} |bᵢᵢ / bⱼⱼ|`. -/
theorem modularCharacter_generalLinearBorel_eq_prod_lt
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    Measure.modularCharacter b = ∏ p : Fin n × Fin n with p.1 < p.2, (normalizedAbsoluteValue v.Completion
      (generalLinearBorelDiagonal n v b p.1 / generalLinearBorelDiagonal n v b p.2 : v.Completion) : ℝ≥0) := by
  rw [modularCharacter_generalLinearBorel, borelModulusChar_apply, Units.coe_prod, map_prod]
  refine (map_prod (NNRat.castHom ℝ≥0) _ _).trans (Finset.prod_congr rfl fun p _ ↦ ?_)
  simp [div_eq_mul_inv]

/-- The modulus character of the Borel subgroup in terms of the orders of the diagonal entries: it maps `b` to
`∏ i, q ^ ((2 i - n - 1) ord(bᵢᵢ))`, for `i = 1, …, n`. The indices in the statement begin with `0`. -/
theorem modularCharacter_generalLinearBorel_eq_prod
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    Measure.modularCharacter b = ∏ i : Fin n, (Nat.card v.ResidueField : ℝ≥0) ^
      ((2 * (i : ℤ) + 1 - n) * v.completionPlace.ord (generalLinearBorelDiagonal n v b i : v.Completion)) := by
  -- the absolute value as a homomorphism
  let a : v.Completionˣ →* ℝ≥0 := (NNRat.castHom ℝ≥0).toMonoidHom.comp
    ((normalizedAbsoluteValue v.Completion).toMonoidHom.comp (Units.coeHom v.Completion))
  have ha (x : v.Completionˣ) : a x = (normalizedAbsoluteValue v.Completion (x : v.Completion) : ℝ≥0) := rfl
  rw [modularCharacter_generalLinearBorel, borelModulusChar_eq_prod_zpow_fin, ← ha, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ha, normalizedAbsoluteValue_completion, Units.val_zpow_eq_zpow_val, Place.ord_zpow, MonoidHom.id_apply]
  push_cast
  congr 1
  ring

/-- **The square root of the modulus character** of the Borel subgroup is an unramified character: it is `(χ₁, …, χₙ)`,
for the unramified characters `χᵢ` of `F_vˣ` with the values `√q ^ (2 i - n - 1)` at the uniformizers. Here the indices
`i` begin with `1`; the indices in the statement begin with `0`. -/
theorem sqrt_modularCharacter_generalLinearBorel
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    (Real.sqrt (Measure.modularCharacter b) : ℂ) = generalLinearBorelCharacter
      (fun i ↦ unramifiedCharacter v.Completion (sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n))) b := by
  have h : Real.sqrt (Measure.modularCharacter b) = ∏ i : Fin n, Real.sqrt (Nat.card v.ResidueField) ^
      ((2 * (i : ℤ) + 1 - n) * v.completionPlace.ord (generalLinearBorelDiagonal n v b i : v.Completion)) := by
    rw [Real.sqrt_eq_iff_eq_sq NNReal.zero_le_coe
      (Finset.prod_nonneg fun i _ ↦ zpow_nonneg (Real.sqrt_nonneg _) _), modularCharacter_generalLinearBorel_eq_prod,
      ← Finset.prod_pow, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, zpow_comm, zpow_natCast, Real.sq_sqrt (Nat.cast_nonneg _), NNReal.coe_zpow, NNReal.coe_natCast]
  rw [h, generalLinearBorelCharacter_apply, Units.coe_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MonoidHom.coe_ofClass, unramifiedCharacter_completion_apply, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, val_sqrtResidueCard, Complex.ofReal_zpow, zpow_mul]

end Place

end Functoriality
