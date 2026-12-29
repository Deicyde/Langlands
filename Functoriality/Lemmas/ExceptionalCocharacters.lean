/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalCoordinates
public import Functoriality.Lemmas.SimplyLacedRoots
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Some cocharacters of E₆, E₇ and F₄

The cocharacters of a split simply connected group are the integral combinations of the simple coroots. If `μ` is the
vector of coefficients and `C` the Cartan matrix, then the simple root `α_j` pairs with `μ` to `(C μ)_j`, and a root
`β` pairs with `μ` to `β ⬝ C μ`. In the types E₆ and E₇ this is `form β μ`, with the numbering of the nodes from
`Functoriality.Lemmas.ExceptionalRoots`. This file collects computations with particular cocharacters.

* **Levi subgroups of type 2A₂ in E₆ and 3A₁ in E₇**, used for Theorem 19.7. The coroot of the middle node, and in E₇
  also the coroot of the node `5`, pairs with every root of the Levi subgroup to `-1`, `0` or `1`
  (`Functoriality.E6.abs_form_single_le_one`, `Functoriality.E7.abs_form_single_le_one`). The columns of the adjugate of
  the Cartan matrix are integral cocharacters, namely `3` and `2` times the fundamental coweights
  (`Functoriality.E6.cartan_mulVec_adjugate_col`, `Functoriality.E7.cartan_mulVec_adjugate_col`), and modulo `3` and `2`
  the adjugate is `v vᵗ` for a vector `v` that is supported on the nodes of the Levi subgroup.
* **The subgroup of type D₄ in E₆**, used for Theorem 21.7. For each pair of integers there is exactly one cocharacter
  that is minuscule for this subgroup and has these coefficients at the two remaining nodes
  (`Functoriality.E6.existsUnique_minuscule_D4`). Its projection to the span of the subgroup depends only on the
  parities of the two integers (`Functoriality.E6.cartan_mulVec_of_minuscule_D4`).
* **The cocharacter `2 ϖ₃ - ϖ₅` of E₆**, used for Theorem 21.12: its coordinates, its height and its pairing with the
  sum of the positive roots, and its role for cocharacters that are dominant except at the node `3`
  (`Functoriality.E6.le_or_support_subset_path`).
* **A family of cocharacters `μ_m` of F₄**, used for Theorem 24.2. They are characterized by linear conditions
  (`Functoriality.F4.eq_cocharacter_iff`), and `μ_m` is dominant if and only if `m ≥ 0` and `m ≠ 1`
  (`Functoriality.F4.dominant_cocharacter_iff`).

The proofs are finite checks over lists of roots and linear arithmetic with the coordinates.
-/

@[expose] public section

open Finset Matrix TauCeti

namespace Functoriality

/-! ### Levi subgroups of type 2A₂ in E₆ and 3A₁ in E₇ -/

/-- A matrix `B` with `A B = det A` is the adjugate of `A`, if the determinant is not zero. -/
private theorem adjugate_eq_of_mul_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℤ}
    (h : A * B = A.det • 1) (hA : A.det ≠ 0) : A.adjugate = B := by
  refine smul_right_injective _ hA ?_
  calc A.det • A.adjugate = A.adjugate * (A * B) := by rw [h, Matrix.mul_smul, Matrix.mul_one]
    _ = A.det • B := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

namespace E6

/-- The adjugate of the Cartan matrix of type E₆, which is three times the inverse. -/
theorem adjugate_cartan : cartan.adjugate =
    !![18, 9, 12, 6, 12, 6; 9, 6, 6, 3, 6, 3; 12, 6, 10, 5, 8, 4; 6, 3, 5, 4, 4, 2; 12, 6, 8, 4, 10, 5;
      6, 3, 4, 2, 5, 4] :=
  adjugate_eq_of_mul_eq (by rw [det_cartan]; decide) (by rw [det_cartan]; decide)

/-- In type E₆ the column `h_i` of the adjugate of the Cartan matrix is an integral cocharacter that pairs to `3` with
the simple root `α_i` and to zero with the other simple roots. Used for Theorem 19.7. -/
theorem cartan_mulVec_adjugate_col (i : Fin 6) : cartan *ᵥ cartan.adjugate.col i = Pi.single i 3 := by
  rw [adjugate_cartan]
  revert i
  decide

/-- Modulo three the adjugate of the Cartan matrix of type E₆ is `v vᵗ` for the vector `v = (0, 0, 1, -1, -1, 1)`. So
the weight with coordinates `w` in the fundamental weights pairs with the cocharacters `h_i` to `(w ⬝ v) v_i` modulo
three. Used for Theorem 19.7. -/
theorem adjugate_cartan_map_zmod :
    cartan.adjugate.map (Int.cast : ℤ → ZMod 3) = vecMulVec ![0, 0, 1, -1, -1, 1] ![0, 0, 1, -1, -1, 1] := by
  rw [adjugate_cartan]
  decide

/-- In type E₆ let `M` be the standard Levi subgroup of type `2A₂` with the nodes `2, 3, 4, 5`. The coroot of the node
`0` pairs with every root `β` of `M` to `-1`, `0` or `1`, and to `-1` or `0` if `β` is positive. Used for
Theorem 19.7. -/
theorem abs_form_single_le_one {β : Fin 6 → ℤ} (hβ : IsRoot β)
    (hM : ∀ k ∉ ({2, 3, 4, 5} : Finset (Fin 6)), β k = 0) :
    |form β (Pi.single 0 1)| ≤ 1 ∧ (0 ≤ β → form β (Pi.single 0 1) ≤ 0) := by
  have h : ∀ β ∈ positiveRoots, (∀ k ∉ ({2, 3, 4, 5} : Finset (Fin 6)), β k = 0) →
      |form β (Pi.single 0 1)| ≤ 1 ∧ form β (Pi.single 0 1) ≤ 0 := by decide
  refine ⟨?_, fun h₀ ↦ (h β (mem_positiveRoots.2 ⟨hβ, h₀⟩) hM).2⟩
  rcases isRoot_iff.1 hβ with hβ | hβ
  · exact (h β hβ hM).1
  · simpa [form] using (h _ hβ fun k hk ↦ by simp [hM k hk]).1

/-- The coroot of the node `0` pairs with the simple roots of the nodes `2, 3, 4, 5` to `-1, 0, -1, 0`. So its pairing
is not zero on both factors of the Levi subgroup of type `2A₂`. Used for Theorem 19.7. -/
theorem cartan_apply_zero : ![cartan 2 0, cartan 3 0, cartan 4 0, cartan 5 0] = ![-1, 0, -1, 0] := by decide

end E6

namespace E7

/-- The adjugate of the Cartan matrix of type E₇, which is twice the inverse. -/
theorem adjugate_cartan : cartan.adjugate =
    !![24, 12, 16, 8, 18, 12, 6; 12, 7, 8, 4, 9, 6, 3; 16, 8, 12, 6, 12, 8, 4; 8, 4, 6, 4, 6, 4, 2;
      18, 9, 12, 6, 15, 10, 5; 12, 6, 8, 4, 10, 8, 4; 6, 3, 4, 2, 5, 4, 3] :=
  adjugate_eq_of_mul_eq (by rw [det_cartan]; decide) (by rw [det_cartan]; decide)

/-- In type E₇ the column `h_i` of the adjugate of the Cartan matrix is an integral cocharacter that pairs to `2` with
the simple root `α_i` and to zero with the other simple roots. Used for Theorem 19.7. -/
theorem cartan_mulVec_adjugate_col (i : Fin 7) : cartan *ᵥ cartan.adjugate.col i = Pi.single i 2 := by
  rw [adjugate_cartan]
  revert i
  decide

/-- Modulo two the adjugate of the Cartan matrix of type E₇ is `v vᵗ` for the vector `v = (0, 1, 0, 0, 1, 0, 1)`. So the
weight with coordinates `w` in the fundamental weights pairs with the cocharacters `h_i` to `(w ⬝ v) v_i` modulo two.
Used for Theorem 19.7. -/
theorem adjugate_cartan_map_zmod :
    cartan.adjugate.map (Int.cast : ℤ → ZMod 2) = vecMulVec ![0, 1, 0, 0, 1, 0, 1] ![0, 1, 0, 0, 1, 0, 1] := by
  rw [adjugate_cartan]
  decide

/-- In type E₇ let `M` be the standard Levi subgroup of type `3A₁` with the nodes `1, 4, 6`. The coroots of the nodes
`0` and `5` pair with every root `β` of `M` to `-1`, `0` or `1`, and to `-1` or `0` if `β` is positive. Used for
Theorem 19.7. -/
theorem abs_form_single_le_one {β : Fin 7 → ℤ} (hβ : IsRoot β)
    (hM : ∀ k ∉ ({1, 4, 6} : Finset (Fin 7)), β k = 0) {j : Fin 7} (hj : j = 0 ∨ j = 5) :
    |form β (Pi.single j 1)| ≤ 1 ∧ (0 ≤ β → form β (Pi.single j 1) ≤ 0) := by
  have h : ∀ β ∈ positiveRoots, (∀ k ∉ ({1, 4, 6} : Finset (Fin 7)), β k = 0) → ∀ j, j = 0 ∨ j = 5 →
      |form β (Pi.single j 1)| ≤ 1 ∧ form β (Pi.single j 1) ≤ 0 := by decide
  refine ⟨?_, fun h₀ ↦ (h β (mem_positiveRoots.2 ⟨hβ, h₀⟩) hM j hj).2⟩
  rcases isRoot_iff.1 hβ with hβ | hβ
  · exact (h β hβ hM j hj).1
  · simpa [form] using (h _ hβ (fun k hk ↦ by simp [hM k hk]) j hj).1

/-- The coroots of the nodes `0` and `5` pair with the simple roots of the nodes `1, 4, 6` to `-1, -1, 0` and to
`0, -1, -1`. So each of them has a nonzero pairing on two factors of the Levi subgroup of type `3A₁`, and every factor
occurs. Used for Theorem 19.7. -/
theorem cartan_apply_zero_and_five : ![cartan 1 0, cartan 4 0, cartan 6 0] = ![-1, -1, 0] ∧
    ![cartan 1 5, cartan 4 5, cartan 6 5] = ![0, -1, -1] := by decide

end E7

/-! ### Cocharacters of E₆ that are minuscule for a subgroup of type D₄ -/

namespace E6

/-- The conditions on `μ` in the next two theorems as linear inequalities for the coefficients of `μ`. -/
private theorem minuscule_iff (μ : Fin 6 → ℤ) :
    ((∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)), 0 ≤ (cartan *ᵥ μ) j) ∧ form ![2, 1, 1, 0, 1, 0] μ ≤ 1) ↔
      (0 ≤ 2 * μ 0 - μ 1 - μ 2 - μ 4 ∧ 0 ≤ 2 * μ 1 - μ 0 ∧ 0 ≤ 2 * μ 2 - μ 0 - μ 3 ∧ 0 ≤ 2 * μ 4 - μ 0 - μ 5) ∧
        μ 0 - μ 3 - μ 5 ≤ 1 := by
  have h : form ![2, 1, 1, 0, 1, 0] μ = μ 0 - μ 3 - μ 5 := by
    simp [form, cartan_mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [h]
  simp [cartan_mulVec]

/-- The nodes `0, 1, 2, 4` of E₆ form a diagram of type D₄, and `211010` is the highest root in their span. -/
theorem isGreatest_root_D4 : IsGreatest {β | IsRoot β ∧ β 3 = 0 ∧ β 5 = 0} ![2, 1, 1, 0, 1, 0] := by
  refine ⟨by decide, fun β ⟨hβ, h₃, h₅⟩ ↦ ?_⟩
  obtain hβ | hβ := isRoot_iff.1 hβ
  · exact (by decide : ∀ β ∈ positiveRoots, β 3 = 0 → β 5 = 0 → ∀ j, β j ≤ ![2, 1, 1, 0, 1, 0] j) β hβ h₃ h₅
  · exact (neg_nonneg.1 (mem_positiveRoots.1 hβ).2).trans (by decide)

/-- The nodes `0, 1, 2, 4` of E₆ form a diagram of type D₄, with highest root `211010`. For all integers `d₃` and `d₅`
there is exactly one cocharacter `μ` with coefficients `d₃` and `d₅` at the simple coroots `3` and `5` that is dominant
for this subdiagram and pairs to at most one with its highest root. Used for Theorem 21.7. -/
theorem existsUnique_minuscule_D4 (d₃ d₅ : ℤ) :
    ∃! μ : Fin 6 → ℤ, μ 3 = d₃ ∧ μ 5 = d₅ ∧ (∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)), 0 ≤ (cartan *ᵥ μ) j) ∧
      form ![2, 1, 1, 0, 1, 0] μ ≤ 1 := by
  simp only [minuscule_iff]
  -- the pairing with the highest root of the subdiagram
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = if d₃ % 2 = 0 ∧ d₅ % 2 = 0 then 0 else 1 := ⟨_, rfl⟩
  refine ⟨![d₃ + d₅ + s, (d₃ + d₅ + s + 1) / 2, (2 * d₃ + d₅ + s + 1) / 2, d₃, (d₃ + 2 * d₅ + s + 1) / 2, d₅], ?_, ?_⟩
  · simp only [Matrix.cons_val, true_and]
    split_ifs at hs <;> omega
  · rintro μ ⟨h₃, h₅, ⟨h₀, h₁, h₂, h₄⟩, h⟩
    have hμ : μ 0 = d₃ + d₅ + s := by split_ifs at hs <;> omega
    ext j
    fin_cases j <;> simp <;> omega

/-- Let `μ` be a cocharacter of E₆ that is dominant for the subdiagram of type D₄ with the nodes `0, 1, 2, 4` and pairs
to at most one with its highest root. The orthogonal projection of `μ` to the span of this subdiagram is `∑ p_j ϖ_j`,
where `p_j` is the pairing with the simple root `α_j` and the `ϖ_j` are the fundamental weights of D₄. It is `0`, `ϖ₂`,
`ϖ₄` or `ϖ₁`, if the coefficients of `μ` at the simple coroots `3` and `5` are both even, if only the first is odd, if
only the second is odd, or if both are odd. Used for Theorem 21.7. -/
theorem cartan_mulVec_of_minuscule_D4 {μ : Fin 6 → ℤ} (h : ∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)), 0 ≤ (cartan *ᵥ μ) j)
    (h' : form ![2, 1, 1, 0, 1, 0] μ ≤ 1) :
    ∀ j ∈ ({0, 1, 2, 4} : Finset (Fin 6)), (cartan *ᵥ μ) j =
      (if Even (μ 3) then if Even (μ 5) then 0 else Pi.single 4 1
        else if Even (μ 5) then Pi.single 2 1 else Pi.single 1 1 : Fin 6 → ℤ) j := by
  obtain ⟨⟨h₀, h₁, h₂, h₄⟩, h⟩ := (minuscule_iff μ).1 ⟨h, h'⟩
  simp only [Int.even_iff]
  split_ifs <;> simp [cartan_mulVec] <;> omega

/-- Let `β` be an element of the root lattice and `μ` a cocharacter of E₆. Let `p` and `q` be their pairings with the
nodes `0, 1, 2, 4` of the subdiagram of type D₄, and let `B` be the inverse of the Cartan matrix of this subdiagram.
Then `β` and `μ` pair to `p ⬝ B q + β₃ (μ₃ - μ₅ / 2) + β₅ (μ₅ - μ₃ / 2)`. The first summand is the pairing of the
orthogonal projections to the span of the subdiagram. Used for Theorem 21.7. -/
theorem two_mul_form_eq_D4 (β μ : Fin 6 → ℤ) :
    2 * form β μ = (fun k ↦ (cartan *ᵥ β) (![0, 1, 2, 4] k)) ⬝ᵥ
      !![4, 2, 2, 2; 2, 2, 1, 1; 2, 1, 2, 1; 2, 1, 1, 2] *ᵥ (fun k ↦ (cartan *ᵥ μ) (![0, 1, 2, 4] k)) +
        β 3 * (2 * μ 3 - μ 5) + β 5 * (2 * μ 5 - μ 3) := by
  have h (x : Fin 6 → ℤ) : (fun k ↦ (cartan *ᵥ x) (![0, 1, 2, 4] k)) =
      ![2 * x 0 - x 1 - x 2 - x 4, 2 * x 1 - x 0, 2 * x 2 - x 0 - x 3, 2 * x 4 - x 0 - x 5] := by
    ext k
    fin_cases k <;> simp [cartan_mulVec]
  rw [h, h, form, cartan_mulVec]
  simp [mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-! ### The cocharacter `2 ϖ₃ - ϖ₅` of E₆ -/

/-- The combination `2 ϖ₃ - ϖ₅` of the fundamental coweights of E₆ is `2 α₀ + α₁ + 2 α₂ + 2 α₃ + α₄`, where `α_j` is the
simple coroot at the node `j`: this is the only cocharacter that pairs with the simple root at the node `3` to `2`, at
the node `5` to `-1` and at the other nodes to zero. Used for Theorem 21.12. -/
theorem cartan_mulVec_eq_two_smul_single_sub_single_iff {δ : Fin 6 → ℤ} :
    cartan *ᵥ δ = 2 • Pi.single 3 1 - Pi.single 5 1 ↔ δ = ![2, 1, 2, 2, 1, 0] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcol (j) := congrFun h j
    simp [cartan_mulVec, Fin.forall_fin_succ] at hcol
    ext j
    fin_cases j <;> simp <;> omega
  · rintro rfl
    decide

/-- The sum of the positive roots of E₆ in simple root coordinates. The coefficient at the node `j` is the pairing with
the fundamental coweight `ϖ_j`, so it is `16` for `ϖ₃` and for `ϖ₅`. Used for Theorem 21.12. -/
theorem sum_positiveRoots : ∑ v ∈ positiveRoots, v = ![42, 22, 30, 16, 30, 16] := by decide

/-- The sum of the positive roots of E₆ pairs with every cocharacter to twice its height. -/
theorem form_sum_positiveRoots (μ : Fin 6 → ℤ) : form (∑ v ∈ positiveRoots, v) μ = 2 * ∑ j, μ j := by
  rw [sum_positiveRoots, form, cartan_mulVec]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- The cocharacter `2 ϖ₃ - ϖ₅` of E₆ has height `8` and pairs with the sum of the positive roots to `16`. Used for
Theorem 21.12. -/
theorem height_and_form_sum_positiveRoots :
    ∑ j, (![2, 1, 2, 2, 1, 0] : Fin 6 → ℤ) j = 8 ∧ form (∑ v ∈ positiveRoots, v) ![2, 1, 2, 2, 1, 0] = 16 := by
  rw [form_sum_positiveRoots]
  decide

/-- Let `μ = q ϖ₃ - ∑ m_j α_j` be a cocharacter of E₆ with integers `m_j ≥ 0` that is dominant at all nodes except
possibly at the node `3`. Then `m` is at least `2 ϖ₃ - ϖ₅ = 2 α₀ + α₁ + 2 α₂ + 2 α₃ + α₄` in every coordinate, or `m`
vanishes at the node `1`, or `m` vanishes at the nodes `4` and `5`. In the last two cases the nodes with `m_j ≠ 0` lie
on a path that starts at the node `3`. Used for Theorem 21.12. -/
theorem le_or_support_subset_path {m : Fin 6 → ℤ} (hm : 0 ≤ m) (h : ∀ j ≠ 3, (cartan *ᵥ m) j ≤ 0) :
    ![2, 1, 2, 2, 1, 0] ≤ m ∨ m 1 = 0 ∨ m 4 = 0 ∧ m 5 = 0 := by
  simp [cartan_mulVec, Fin.forall_fin_succ, Pi.le_def] at hm h ⊢
  omega

end E6

/-! ### A family of cocharacters of F₄ -/

namespace F4

/-- The cocharacter `μ_m` of F₄ for an integer `m`. If `θ` is the highest root and `a` the simple root at the end next
to it, then `μ_m = q θ^∨` for `m = 2 q` and `μ_m = (q + 1) θ^∨ - a^∨` for `m = 2 q + 1`. -/
def cocharacter (m : ℤ) : Fin 4 → ℤ :=
  if Even m then (m / 2) • highestCoroot else (m / 2 + 1) • highestCoroot - Pi.single 0 1

/-- The simple roots `a, b, c, d` pair with `μ_m` to `q, 0, 0, 0` for `m = 2 q` and to `q - 1, 1, 0, 0` for
`m = 2 q + 1`. Used for Theorem 24.2. -/
theorem mulVec_cocharacter (m : ℤ) :
    CartanMatrix.F₄ *ᵥ cocharacter m = if Even m then ![m / 2, 0, 0, 0] else ![m / 2 - 1, 1, 0, 0] := by
  have h : CartanMatrix.F₄ *ᵥ highestCoroot = ![1, 0, 0, 0] := by decide
  have h' : CartanMatrix.F₄ *ᵥ Pi.single 0 1 = ![2, -1, 0, 0] := by decide
  rw [cocharacter]
  split_ifs
  · rw [mulVec_smul, h]
    simp
  · rw [mulVec_sub, mulVec_smul, h, h']
    ext i
    fin_cases i <;> simp
    ring

/-- Let `θ` be the highest root of F₄ and `m` an integer. Then `μ_m` is the only cocharacter `μ` with `⟨θ, μ⟩ = m` that
pairs to nonnegative numbers with the simple roots `b, c, d` and to at most one with the root `0122`, which is the
highest root of their span. Used for Theorem 24.2. -/
theorem eq_cocharacter_iff {m : ℤ} {μ : Fin 4 → ℤ} :
    μ = cocharacter m ↔ pairing highestRoot μ = m ∧ (∀ i ≠ 0, 0 ≤ (CartanMatrix.F₄ *ᵥ μ) i) ∧
      pairing ![0, 1, 2, 2] μ ≤ 1 := by
  -- the Cartan matrix is unimodular, so compare the pairings with the simple roots
  have hinj : Function.Injective (CartanMatrix.F₄ *ᵥ ·) :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by rw [CartanMatrix.F₄_det]; exact isUnit_one))
  rw [← hinj.eq_iff, mulVec_cocharacter, pairing, pairing]
  generalize CartanMatrix.F₄ *ᵥ μ = p
  simp only [Int.even_iff, highestRoot, dotProduct, Fin.sum_univ_four, Fin.forall_fin_succ, funext_iff]
  split_ifs <;> simp <;> omega

/-- The cocharacter `μ_m` of F₄ is dominant exactly when `m ≥ 0` and `m ≠ 1`. By `eq_cocharacter_iff` every `μ_m` pairs
to at most one with the root `0122`. Used for Theorem 24.2. -/
theorem dominant_cocharacter_iff (m : ℤ) :
    (∀ i, 0 ≤ (CartanMatrix.F₄ *ᵥ cocharacter m) i) ↔ 0 ≤ m ∧ m ≠ 1 := by
  rw [mulVec_cocharacter]
  split_ifs with hm <;> rw [Int.even_iff] at hm <;> simp [Fin.forall_fin_succ] <;> omega

end F4

end Functoriality
