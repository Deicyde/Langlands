/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Lattices over dual numbers

Let `k` be a commutative ring, and let `O'` and `K'` be the rings of dual numbers over the power series ring `k⟦X⟧` and
over the ring `k⸨X⸩` of Laurent series. We write `s` for the variable. Every matrix `g` in `SL₂(K')` defines a lattice
`g (O')²` in `(K')²`, and the set of these lattices is `SL₂(K') / SL₂(O')`. We describe the relative position of two
such lattices by the pole orders of the entries of a matrix, and we define a graph on the set of lattices whose distance
is the number of steps that are needed for going from one lattice to another one, if a step changes a lattice by a
relative position of pole order at most one.

## Main definitions

* `poleOrder f` and `dualNumberPoleOrder z`: the pole orders of a Laurent series and of a dual number of Laurent series.
* `dualNumberLattice g`: the lattice `g (O')²`.
* `dualNumberStepGraph k`: the graph on `SL₂(K') / SL₂(O')`.

## Main statements

* `forall_smul_mem_and_forall_smul_mem_iff`: let `B` be a subring of a commutative ring `K`, let `a` be an element of
  `B`, and let `Λ₁` and `Λ₂` be the lattices of two matrices `g₁` and `g₂` in `SL₂(K)`. Then `a Λ₁ ⊆ Λ₂` and `a Λ₂ ⊆ Λ₁`
  if and only if all entries of `a g₁⁻¹ g₂` lie in `B`.
* `scalar_smul_dualNumberLattice_le_and_le_iff`: the lattices of `g₁` and `g₂` over the dual numbers satisfy
  `s ^ m Λ₁ ⊆ Λ₂ ⊆ s ^ (-m) Λ₁` if and only if all entries of `g₁⁻¹ g₂` have pole order at most `m`.
* `dualNumberStepGraph_adj_mk_iff`: the edges of the graph in terms of arbitrary representatives.
* `edist_smul_dualNumberStepGraph`: the group `SL₂(K')` acts on the graph by isometries.

## Proof

The inclusion `a Λ₂ ⊆ Λ₁` says that the entries of `a g₁⁻¹ g₂` lie in `B`, and the inclusion `a Λ₁ ⊆ Λ₂` says this for
the matrix `a g₂⁻¹ g₁`. The two conditions are equivalent, since a `2 × 2` matrix of determinant one and its inverse
have the same entries up to signs and up to their order.

These results are used for Theorem 39.14.
-/

@[expose] public section

open Matrix TauCeti
open scoped DualNumber LaurentSeries MatrixGroups PowerSeries

namespace Functoriality

/-! ### Relative positions of lattices of rank two -/

section General

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]

/-- Let `g₁` and `g₂` be `2 × 2` matrices of determinant one over a `B`-algebra `K`, let `Λ₁ = g₁ B²` and `Λ₂ = g₂ B²`
be the corresponding lattices in `K²`, and let `a` be an element of `B`. Then `a Λ₁ ⊆ Λ₂` and `a Λ₂ ⊆ Λ₁` if and only if
all entries of the matrix `a g₁⁻¹ g₂` lie in the image of `B`. Used for Theorem 39.14. -/
theorem forall_smul_mem_and_forall_smul_mem_iff (a : B) (g₁ g₂ : SL(2, K)) :
    ((∀ v ∈ (g₁ : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2),
        a • v ∈ (g₂ : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2)) ∧
      ∀ v ∈ (g₂ : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2),
        a • v ∈ (g₁ : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2)) ↔
      ∀ i j, a • (g₁⁻¹ * g₂) i j ∈ Set.range (algebraMap B K) := by
  -- each inclusion is a condition on one matrix
  have key (g h : SL(2, K)) : (∀ v ∈ (g : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2),
      a • v ∈ (h : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2)) ↔
        ∀ i j, a • (h⁻¹ * g) i j ∈ Set.range (algebraMap B K) := by
    have h₁ : (∀ v ∈ (g : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2),
        a • v ∈ (h : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2)) ↔
        Set.MapsTo ((a • ((h⁻¹ * g : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *ᵥ ·)
          (ProjectiveLattice.standard B K (Fin 2)) (ProjectiveLattice.standard B K (Fin 2)) := by
      have h₂ (v) : v ∈ (g : GL (Fin 2) K) • ProjectiveLattice.standard B K (Fin 2) ↔
          v ∈ ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ ·) '' (ProjectiveLattice.standard B K (Fin 2) : Set (Fin 2 → K)) := by
        rw [← SetLike.mem_coe, ProjectiveLattice.coe_GL_smul]; rfl
      simp only [h₂, Set.forall_mem_image]
      refine forall₂_congr fun w _ ↦ ?_
      rw [ProjectiveLattice.mem_GL_smul, SetLike.mem_coe]
      have : (((h : GL (Fin 2) K)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = (h⁻¹ : SL(2, K)) := by
        rw [← map_inv]; rfl
      dsimp only
      rw [this, mulVec_smul, mulVec_mulVec, smul_mulVec, SpecialLinearGroup.coe_mul]
    rw [h₁, ProjectiveLattice.mapsTo_mulVec_standard_iff]
    refine ⟨fun ⟨A, hA⟩ i j ↦ ⟨A i j, congrFun₂ hA i j⟩, fun H ↦ ?_⟩
    choose A hA using H
    exact ⟨.of A, Matrix.ext hA⟩
  rw [key, key, and_iff_right_iff_imp]
  -- the entries of the inverse of a matrix of determinant one are the entries of the matrix up to signs
  intro h
  have h₁ : g₂⁻¹ * g₁ = (g₁⁻¹ * g₂)⁻¹ := by group
  have h₂ (i j) : -(a • (g₁⁻¹ * g₂) i j) ∈ Set.range (algebraMap B K) := by
    obtain ⟨b, hb⟩ := h i j
    exact ⟨-b, by rw [map_neg, hb]⟩
  rw [h₁, SpecialLinearGroup.SL2_inv_expl]
  simp only [← smul_neg] at h₂
  simp only [Fin.forall_fin_two]
  exact ⟨⟨h 1 1, h₂ 0 1⟩, h₂ 1 0, h 0 0⟩

end General

/-! ### Pole orders -/

section PoleOrder

variable {k : Type*} [CommRing k]

/-- The pole order of a Laurent series `f`: this is `n` if `n` is positive and `f` is `a s⁻ⁿ` plus terms of higher order
with `a ≠ 0`, and it is zero if `f` is a power series. -/
noncomputable def poleOrder (f : k⸨X⸩) : ℕ :=
  (-f.order).toNat

/-- The pole order of `f` is at most `m` if and only if the coefficients of `f` in degrees less than `-m` are zero. -/
theorem poleOrder_le_iff {f : k⸨X⸩} {m : ℕ} : poleOrder f ≤ m ↔ f ∈ LaurentSeries.lattice k k (-m) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [poleOrder]
  · rw [LaurentSeries.mem_lattice_iff_le_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe,
      poleOrder]
    omega

/-- Multiplication with a power of `s` shifts the filtration by order. -/
private theorem single_mul_mem_lattice_iff {f : k⸨X⸩} {a b : ℤ} :
    HahnSeries.single a 1 * f ∈ LaurentSeries.lattice k k (a + b) ↔ f ∈ LaurentSeries.lattice k k b := by
  refine ⟨fun h ↦ ?_, LaurentSeries.mul_mem_lattice (LaurentSeries.single_mem_lattice le_rfl 1)⟩
  have := LaurentSeries.mul_mem_lattice (LaurentSeries.single_mem_lattice (R := k) (le_refl (-a)) (1 : k)) h
  rwa [← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one, one_mul,
    neg_add_cancel_left] at this

/-- The larger one of the pole orders of the two components of a dual number of Laurent series. -/
noncomputable def dualNumberPoleOrder (z : k⸨X⸩[ε]) : ℕ :=
  max (poleOrder z.fst) (poleOrder z.snd)

/-- The pole order of a dual number is at most `m` if and only if this holds for both components. -/
theorem dualNumberPoleOrder_le_iff {z : k⸨X⸩[ε]} {m : ℕ} : dualNumberPoleOrder z ≤ m ↔
    z.fst ∈ LaurentSeries.lattice k k (-m) ∧ z.snd ∈ LaurentSeries.lattice k k (-m) := by
  rw [dualNumberPoleOrder, max_le_iff, poleOrder_le_iff, poleOrder_le_iff]

/-- The pole order of a sum of dual numbers. -/
theorem dualNumberPoleOrder_add_le {y z : k⸨X⸩[ε]} {m : ℕ} (hy : dualNumberPoleOrder y ≤ m)
    (hz : dualNumberPoleOrder z ≤ m) : dualNumberPoleOrder (y + z) ≤ m := by
  rw [dualNumberPoleOrder_le_iff] at hy hz ⊢
  exact ⟨by simpa using add_mem hy.1 hz.1, by simpa using add_mem hy.2 hz.2⟩

/-- The pole order of a product of dual numbers. -/
theorem dualNumberPoleOrder_mul_le {y z : k⸨X⸩[ε]} {m n : ℕ} (hy : dualNumberPoleOrder y ≤ m)
    (hz : dualNumberPoleOrder z ≤ n) : dualNumberPoleOrder (y * z) ≤ m + n := by
  rw [dualNumberPoleOrder_le_iff] at hy hz ⊢
  rw [Nat.cast_add, neg_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  exact ⟨LaurentSeries.mul_mem_lattice hy.1 hz.1,
    add_mem (LaurentSeries.mul_mem_lattice hy.1 hz.2) (LaurentSeries.mul_mem_lattice hy.2 hz.1)⟩

/-- A dual number and its negative have the same pole order. -/
@[simp]
theorem dualNumberPoleOrder_neg (z : k⸨X⸩[ε]) : dualNumberPoleOrder (-z) = dualNumberPoleOrder z :=
  eq_of_forall_ge_iff fun m ↦ by simp [dualNumberPoleOrder_le_iff]

/-- The pole orders of the entries of a product of `2 × 2` matrices of determinant one. -/
theorem dualNumberPoleOrder_mul_apply_le {g h : SL(2, k⸨X⸩[ε])} {m n : ℕ} (hg : ∀ i j, dualNumberPoleOrder (g i j) ≤ m)
    (hh : ∀ i j, dualNumberPoleOrder (h i j) ≤ n) (i j : Fin 2) : dualNumberPoleOrder ((g * h) i j) ≤ m + n := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact dualNumberPoleOrder_add_le (dualNumberPoleOrder_mul_le (hg _ _) (hh _ _))
    (dualNumberPoleOrder_mul_le (hg _ _) (hh _ _))

/-- The pole orders of the entries of the inverse of a `2 × 2` matrix of determinant one. -/
theorem dualNumberPoleOrder_inv_apply_le {g : SL(2, k⸨X⸩[ε])} {m : ℕ} (hg : ∀ i j, dualNumberPoleOrder (g i j) ≤ m)
    (i j : Fin 2) : dualNumberPoleOrder (g⁻¹ i j) ≤ m := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j <;> simpa using hg _ _

end PoleOrder

/-! ### Lattices over the dual numbers of power series -/

section DualLattice

variable (k : Type*) [CommRing k]

/-- The dual numbers of Laurent series are an algebra over the dual numbers of power series: the structure map is the
inclusion of power series into Laurent series in both components. -/
noncomputable instance algebraDualNumberLaurentSeries : Algebra k⟦X⟧[ε] k⸨X⸩[ε] :=
  (Algebra.ofId k⟦X⟧ k⸨X⸩).dualNumberMap.toRingHom.toAlgebra

/-- The inclusion of the dual numbers of power series into the dual numbers of Laurent series is injective. -/
instance faithfulSMul_dualNumber_laurentSeries : FaithfulSMul k⟦X⟧[ε] k⸨X⸩[ε] :=
  (faithfulSMul_iff_algebraMap_injective _ _).2
    (AlgHom.dualNumberMap_injective (FaithfulSMul.algebraMap_injective k⟦X⟧ k⸨X⸩))

/-- The image of the variable `s` of the power series ring in the dual numbers of Laurent series. -/
private theorem algebraMap_inl_X :
    algebraMap k⟦X⟧[ε] k⸨X⸩[ε] (.inl PowerSeries.X) = .inl (HahnSeries.single 1 1) :=
  (AlgHom.dualNumberMap_inl _ _).trans (congrArg _ HahnSeries.ofPowerSeries_X)

/-- The variable `s` of the power series ring is a unit in the dual numbers of Laurent series. -/
theorem isUnit_algebraMap_inl_X : IsUnit (algebraMap k⟦X⟧[ε] k⸨X⸩[ε] (.inl PowerSeries.X)) := by
  rw [algebraMap_inl_X]
  refine .of_mul_eq_one (.inl (HahnSeries.single (-1) 1)) ?_
  rw [← TrivSqZeroExt.inl_mul, HahnSeries.single_mul_single]
  simp

variable {k}

/-- A dual number of Laurent series has pole order zero if and only if both components are power series. -/
theorem dualNumberPoleOrder_le_zero_iff {z : k⸨X⸩[ε]} :
    dualNumberPoleOrder z ≤ 0 ↔ z ∈ Set.range (algebraMap k⟦X⟧[ε] k⸨X⸩[ε]) := by
  rw [dualNumberPoleOrder_le_iff, Nat.cast_zero, neg_zero, LaurentSeries.mem_lattice_zero_iff,
    LaurentSeries.mem_lattice_zero_iff]
  exact (AlgHom.mem_range_dualNumberMap (f := Algebra.ofId k⟦X⟧ k⸨X⸩)).symm

/-- The pole order of a dual number `z` is at most `m` if and only if both components of `s ^ m z` are power series. -/
private theorem pow_smul_mem_range_iff {z : k⸨X⸩[ε]} {m : ℕ} :
    (.inl PowerSeries.X : k⟦X⟧[ε]) ^ m • z ∈ Set.range (algebraMap k⟦X⟧[ε] k⸨X⸩[ε]) ↔ dualNumberPoleOrder z ≤ m := by
  have h : (.inl (HahnSeries.single 1 1) : k⸨X⸩[ε]) ^ m = .inl (HahnSeries.single (m : ℤ) 1) := by
    exact (map_pow (TrivSqZeroExt.inlHom k⸨X⸩ k⸨X⸩) _ m).symm.trans (congrArg _ (by simp [HahnSeries.single_pow]))
  have h₀ : (-(0 : ℕ) : ℤ) = m + -m := by simp
  rw [← dualNumberPoleOrder_le_zero_iff, dualNumberPoleOrder_le_iff, dualNumberPoleOrder_le_iff, Algebra.smul_def,
    map_pow, algebraMap_inl_X, h, h₀, ← single_mul_mem_lattice_iff (a := m) (b := -m) (f := z.fst),
    ← single_mul_mem_lattice_iff (a := m) (b := -m) (f := z.snd)]
  simp

/-- The lattice `g (O')²` in `(K')²`, where `O'` and `K'` are the dual numbers of power series and of Laurent series,
and `g` is a matrix in `SL₂(K')`. -/
noncomputable def dualNumberLattice (g : SL(2, k⸨X⸩[ε])) : ProjectiveLattice k⟦X⟧[ε] k⸨X⸩[ε] (Fin 2 → k⸨X⸩[ε]) :=
  (g : GL (Fin 2) k⸨X⸩[ε]) • ProjectiveLattice.standard k⟦X⟧[ε] k⸨X⸩[ε] (Fin 2)

/-- **Relative positions of lattices over dual numbers.** Let `Λ₁ = g₁ (O')²` and `Λ₂ = g₂ (O')²`, where `O'` and `K'`
are the dual numbers of power series and of Laurent series in `s`, and `g₁` and `g₂` are matrices in `SL₂(K')`. Then
`s ^ m Λ₁ ⊆ Λ₂ ⊆ s ^ (-m) Λ₁` if and only if all entries of `g₁⁻¹ g₂` have pole order at most `m`. Used for Theorem
39.14. -/
theorem scalar_smul_dualNumberLattice_le_and_le_iff (m : ℕ) (g₁ g₂ : SL(2, k⸨X⸩[ε])) :
    (GeneralLinearGroup.scalar (Fin 2) ((isUnit_algebraMap_inl_X k).unit ^ (m : ℤ)) • dualNumberLattice g₁ ≤
        dualNumberLattice g₂ ∧
      dualNumberLattice g₂ ≤
        GeneralLinearGroup.scalar (Fin 2) ((isUnit_algebraMap_inl_X k).unit ^ (-m : ℤ)) • dualNumberLattice g₁) ↔
      ∀ i j, dualNumberPoleOrder ((g₁⁻¹ * g₂) i j) ≤ m := by
  have h : dualNumberLattice g₂ ≤
      GeneralLinearGroup.scalar (Fin 2) ((isUnit_algebraMap_inl_X k).unit ^ (-m : ℤ)) • dualNumberLattice g₁ ↔
      GeneralLinearGroup.scalar (Fin 2) ((isUnit_algebraMap_inl_X k).unit ^ (m : ℤ)) • dualNumberLattice g₂ ≤
        dualNumberLattice g₁ := by
    rw [← ProjectiveLattice.smul_le_smul_iff
      (GeneralLinearGroup.scalar (Fin 2) ((isUnit_algebraMap_inl_X k).unit ^ (m : ℤ))), ← mul_smul, ← map_mul,
      ← zpow_add, add_neg_cancel, zpow_zero, map_one, one_smul]
  rw [h, ProjectiveLattice.scalar_smul_le_iff, ProjectiveLattice.scalar_smul_le_iff]
  exact (forall_smul_mem_and_forall_smul_mem_iff _ g₁ g₂).trans (forall₂_congr fun _ _ ↦ pow_smul_mem_range_iff)

end DualLattice

/-! ### The graph of lattices over the dual numbers -/

section Graph

variable (k : Type*) [CommRing k]

/-- The subgroup `SL₂(O')` of `SL₂(K')`, where `O'` and `K'` are the dual numbers of power series and of Laurent
series. -/
noncomputable def dualNumberIntegralSubgroup : Subgroup SL(2, k⸨X⸩[ε]) :=
  (SpecialLinearGroup.map (algebraMap k⟦X⟧[ε] k⸨X⸩[ε])).range

/-- The graph on the set `SL₂(K') / SL₂(O')`, where `O'` and `K'` are the dual numbers of power series and of Laurent
series, such that two different points `g₁ SL₂(O')` and `g₂ SL₂(O')` are adjacent if and only if all entries of
`g₁⁻¹ g₂` have pole order at most one. Its distance is the minimal length of a chain of lattices `Λ₀, …, Λ_N` such that
`s Λᵢ ⊆ Λᵢ₊₁ ⊆ s⁻¹ Λᵢ`, see `scalar_smul_dualNumberLattice_le_and_le_iff`. Used for Theorem 39.14. -/
def dualNumberStepGraph : SimpleGraph (SL(2, k⸨X⸩[ε]) ⧸ dualNumberIntegralSubgroup k) where
  Adj x y := x ≠ y ∧ ∃ g₁ g₂ : SL(2, k⸨X⸩[ε]), QuotientGroup.mk g₁ = x ∧ QuotientGroup.mk g₂ = y ∧
    ∀ i j, dualNumberPoleOrder ((g₁⁻¹ * g₂) i j) ≤ 1
  symm := ⟨fun _ _ ⟨hxy, g₁, g₂, h₁, h₂, h⟩ ↦ ⟨hxy.symm, g₂, g₁, h₂, h₁, fun i j ↦ by
    simpa using dualNumberPoleOrder_inv_apply_le h i j⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {k}

/-- A matrix in `SL₂(K')` lies in `SL₂(O')` if and only if all its entries have pole order zero. -/
theorem mem_dualNumberIntegralSubgroup_iff {g : SL(2, k⸨X⸩[ε])} :
    g ∈ dualNumberIntegralSubgroup k ↔ ∀ i j, dualNumberPoleOrder (g i j) ≤ 0 := by
  simp only [dualNumberPoleOrder_le_zero_iff]
  refine ⟨fun ⟨A, hA⟩ i j ↦ ⟨A i j, congrArg (fun g : SL(2, k⸨X⸩[ε]) ↦ g i j) hA⟩, fun h ↦ ?_⟩
  choose A hA using h
  have hA' : (Matrix.of A).map (algebraMap k⟦X⟧[ε] k⸨X⸩[ε]) = g := Matrix.ext hA
  refine ⟨⟨.of A, FaithfulSMul.algebraMap_injective k⟦X⟧[ε] k⸨X⸩[ε] ?_⟩, Subtype.ext hA'⟩
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hA', g.det_coe, map_one]

/-- Two points of the graph are adjacent if and only if they are different and the matrix `g₁⁻¹ g₂` has entries of pole
order at most one, for any choice of representatives. -/
theorem dualNumberStepGraph_adj_mk_iff {g₁ g₂ : SL(2, k⸨X⸩[ε])} :
    (dualNumberStepGraph k).Adj (QuotientGroup.mk g₁) (QuotientGroup.mk g₂) ↔
      (QuotientGroup.mk g₁ : SL(2, k⸨X⸩[ε]) ⧸ dualNumberIntegralSubgroup k) ≠ QuotientGroup.mk g₂ ∧
        ∀ i j, dualNumberPoleOrder ((g₁⁻¹ * g₂) i j) ≤ 1 := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂, hg₁, hg₂, h⟩ ↦ ?_, fun h ↦ ⟨g₁, g₂, rfl, rfl, h⟩⟩
  rw [QuotientGroup.eq, mem_dualNumberIntegralSubgroup_iff] at hg₁ hg₂
  have : g₁⁻¹ * g₂ = (h₁⁻¹ * g₁)⁻¹ * (h₁⁻¹ * h₂) * (h₂⁻¹ * g₂) := by group
  rw [this]
  exact dualNumberPoleOrder_mul_apply_le (n := 0)
    (dualNumberPoleOrder_mul_apply_le (m := 0) (dualNumberPoleOrder_inv_apply_le hg₁) h) hg₂

/-- The group `SL₂(K')` acts on the graph by isometries. -/
theorem edist_smul_dualNumberStepGraph (g : SL(2, k⸨X⸩[ε])) (x y : SL(2, k⸨X⸩[ε]) ⧸ dualNumberIntegralSubgroup k) :
    (dualNumberStepGraph k).edist (g • x) (g • y) = (dualNumberStepGraph k).edist x y := by
  let f : dualNumberStepGraph k ≃g dualNumberStepGraph k := ⟨MulAction.toPerm g, fun {x y} ↦ by
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    refine (dualNumberStepGraph_adj_mk_iff (g₁ := g * x) (g₂ := g * y)).trans
      (.trans ?_ dualNumberStepGraph_adj_mk_iff.symm)
    have h : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
    rw [h, ne_eq, ne_eq, QuotientGroup.eq, QuotientGroup.eq, h]⟩
  exact f.edist_eq x y

end Graph

end Functoriality
