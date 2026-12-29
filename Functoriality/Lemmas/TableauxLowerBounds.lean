/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import TauCeti.Analysis.SpecialFunctions.Log.Factorial
import TauCeti.Combinatorics.Young.HookLength.FactorialBound
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Lower bounds for the number of standard tableaux

Let `μ` be a Young diagram with `n` cells and at most `k` rows whose first `r` rows have almost the same length: the
first row is at most `c` cells longer than row number `r`. Then the number of standard tableaux of shape `μ`, which is
the dimension of the Specht module of `μ`, is at least `r ^ n / (n + 1) ^ C`, where `C` depends only on `r`, `k` and
`c`. This is `exists_pow_card_le_mul_standardCount` for diagrams and `exists_pow_le_mul_finrank_spechtModule` for Specht
modules. Two special cases are used in the paper: `k = r` and `c = r` for Theorem 24.14, and `k = 13` and `c = 14` for
Theorem 27.14.

*Proof.* Let `w` be the length of the first row. The product of the hook lengths is the product of the factorials of the
row lengths up to a factor that is polynomial in `n`, so the hook length formula and Stirling's formula bound the number
of standard tableaux from below by `(n / w) ^ n` up to such a factor (`log_standardCount_ge`). The first `r` rows have
at least `r (w - c)` cells, so `r w ≤ n + r c`, and `(n / w) ^ n` is at least `r ^ n` up to a constant factor.
-/

@[expose] public section

open Finset Module YoungDiagram

namespace Functoriality

/-- Lower bound for the logarithm of the number of standard tableaux of a diagram with at most `k` rows. -/
private theorem log_standardCount_ge (μ : YoungDiagram) {k : ℕ} (hk : μ.colLen 0 ≤ k) (hn : 0 < μ.card) :
    μ.card * Real.log μ.card - μ.card * Real.log (μ.rowLen 0) -
        ((k + k.choose 2) * Real.log (μ.card + 1) + k + k.choose 2 * k) ≤ Real.log (TauCeti.standardCount μ) := by
  set n := μ.card with hncard
  set w := μ.rowLen 0
  have hsum : ∑ i ∈ range k, μ.rowLen i = n := (μ.card_eq_sum_range_rowLen hk).symm
  have hle {i : ℕ} (hi : i ∈ range k) : μ.rowLen i ≤ n := hsum ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have hk0 : 0 < k := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hsum
    omega
  have hw : 0 < w := by
    by_contra h
    refine hn.ne (hsum ▸ (sum_eq_zero fun i _ ↦ ?_).symm)
    have := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  -- the factorials of the row lengths, by Stirling's formula
  have h₁ : ∑ i ∈ range k, Real.log (μ.rowLen i).factorial ≤
      n * Real.log w - n + k * (Real.log (n + 1) + 1) := by
    calc ∑ i ∈ range k, Real.log (μ.rowLen i).factorial
        ≤ ∑ i ∈ range k, ((μ.rowLen i : ℝ) * (Real.log w - 1) + (Real.log (n + 1) + 1)) := by
          refine sum_le_sum fun i hi ↦ (Real.log_factorial_le _).trans ?_
          rcases Nat.eq_zero_or_pos (μ.rowLen i) with h | h
          · simp only [h, Nat.cast_zero, Real.log_zero]
            linarith
          · have h' : (0 : ℝ) < μ.rowLen i := by exact_mod_cast h
            have e₁ : Real.log (μ.rowLen i) ≤ Real.log w :=
              Real.log_le_log h' (by exact_mod_cast μ.rowLen_anti 0 i (Nat.zero_le i))
            have e₂ : Real.log (μ.rowLen i) ≤ Real.log (n + 1) :=
              Real.log_le_log h' (by exact_mod_cast (hle hi).trans (Nat.le_succ n))
            have := mul_le_mul_of_nonneg_left e₁ h'.le
            linarith
      _ = _ := by
          rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum, hsum]
          ring
  -- the product of the hook lengths is larger by at most the factor `(w + k - 1) ^ (k.choose 2)`
  have h₂ := (μ.log_prod_hookLength_sub_sum_log_factorial_rowLen_mem_Icc hk).2
  have h₃ : Real.log (↑(w + k - 1) : ℝ) ≤ Real.log (n + 1) + k := by
    have : (↑(w + k - 1) : ℝ) ≤ (n + 1) * (k + 1) := by
      have : w ≤ n := hle (mem_range.2 hk0)
      have : w + k - 1 ≤ (n + 1) * (k + 1) := by nlinarith [Nat.sub_le (w + k) 1]
      exact_mod_cast this
    have hpos : 0 < (↑(w + k - 1) : ℝ) := by exact_mod_cast (show 0 < w + k - 1 by omega)
    refine (Real.log_le_log hpos this).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  -- the hook length formula, with Stirling's formula for `n!`
  have h₄ : Real.log (TauCeti.standardCount μ) =
      Real.log n.factorial - Real.log (∏ c ∈ μ.cells, (μ.hookLength c : ℝ)) := by
    have h := congrArg (fun m : ℕ ↦ Real.log m) (TauCeti.standardCount_mul_prod_hookLength μ)
    push_cast at h
    rw [Real.log_mul (by exact_mod_cast TauCeti.standardCount_ne_zero μ)
      (by exact_mod_cast (prod_hookLength_pos μ).ne')] at h
    linarith
  have h₅ : n * Real.log n - n ≤ Real.log n.factorial :=
    (Real.le_sum_log_nat n).trans_eq (Real.sum_log_eq_log_factorial n)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (k.choose 2))
  rw [h₄]
  linarith

/-- **Many standard tableaux.** For all `r`, `k` and `c` there is a constant `C` with the following property. Let `μ` be
a Young diagram with `n` cells and at most `k` rows, whose first row is at most `c` cells longer than row number `r`
(the row with index `r - 1`). Then there are at least `r ^ n / (n + 1) ^ C` standard tableaux of shape `μ`. -/
theorem exists_pow_card_le_mul_standardCount (r k c : ℕ) :
    ∃ C : ℕ, ∀ μ : YoungDiagram, μ.colLen 0 ≤ k → μ.rowLen 0 ≤ μ.rowLen (r - 1) + c →
      r ^ μ.card ≤ (μ.card + 1) ^ C * TauCeti.standardCount μ := by
  refine ⟨k + k.choose 2 + 2 * (r * c + k + k.choose 2 * k), fun μ hk hc ↦ ?_⟩
  have hf := TauCeti.standardCount_pos μ
  rcases Nat.eq_zero_or_pos μ.card with hn | hn
  · simpa [hn] using Nat.succ_le_of_lt hf
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hn.ne']
  have h := log_standardCount_ge μ hk hn
  set n := μ.card
  set w := μ.rowLen 0
  set f := TauCeti.standardCount μ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the first `r` rows have at least `r (w - c)` cells
  have h₁ : r * w ≤ n + r * c := by
    have : r * μ.rowLen (r - 1) ≤ n := by
      calc r * μ.rowLen (r - 1) = ∑ _i ∈ range r, μ.rowLen (r - 1) := by simp
        _ ≤ ∑ i ∈ range r, μ.rowLen i := sum_le_sum fun i hi ↦ μ.rowLen_anti _ _ (by have := mem_range.1 hi; omega)
        _ ≤ n := (μ.sum_range_rowLen_eq_card_filter_fst r).trans_le (card_filter_le _ _)
    nlinarith [Nat.mul_le_mul_left r hc]
  have hw : 0 < w := by
    by_contra h0
    refine hn.ne ((μ.card_eq_sum_range_rowLen hk).trans (sum_eq_zero fun i _ ↦ ?_)).symm
    have := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- so `n log r ≤ n log (n / w) + r c`
  have h₂ : n * Real.log r ≤ n * Real.log n - n * Real.log w + r * c := by
    have h₃ : (r * w : ℝ) ≤ n * (1 + r * c / n) := by
      rw [mul_add, mul_div_cancel₀ _ hn'.ne', mul_one]
      exact_mod_cast h₁
    have h₄ := Real.log_le_log (by positivity) h₃
    rw [Real.log_mul hr'.ne' hw'.ne', Real.log_mul hn'.ne' (by positivity)] at h₄
    have h₅ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + r * c / n by positivity)
    calc n * Real.log r ≤ n * (Real.log n - Real.log w + r * c / n) := by gcongr; linarith
      _ = _ := by rw [mul_add, mul_sub, mul_div_cancel₀ _ hn'.ne']
  -- and the constants are at most twice their product with `log (n + 1)`
  have hL : 1 ≤ 2 * Real.log (n + 1) := by
    have h₃ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < n + 1 by positivity)
    have h₄ : ((n : ℝ) + 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    linarith
  have h₇ : (r * c + k + k.choose 2 * k : ℝ) ≤ (r * c + k + k.choose 2 * k) * (2 * Real.log (n + 1)) :=
    le_mul_of_one_le_right (by positivity) hL
  have h₈ : Real.log ((r : ℝ) ^ n) ≤
      Real.log ((n + 1 : ℝ) ^ (k + k.choose 2 + 2 * (r * c + k + k.choose 2 * k)) * f) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).1 h₈

/-- **Large Specht modules.** For all `r`, `k` and `c` there is a constant `C` with the following property. Let `μ` be a
partition of `n` with at most `k` parts, whose largest part exceeds its `r`-th part by at most `c` (a missing part
counts as zero). Then over every nontrivial commutative ring the Specht module of `μ` has rank at least
`r ^ n / (n + 1) ^ C`. -/
theorem exists_pow_le_mul_finrank_spechtModule (r k c : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (μ : n.Partition), μ.parts.card ≤ k →
      (ofPartition μ).rowLen 0 ≤ (ofPartition μ).rowLen (r - 1) + c → ∀ (R : Type*) [CommRing R] [Nontrivial R],
        r ^ n ≤ (n + 1) ^ C * finrank R (TauCeti.spechtModule (R := R) μ) := by
  obtain ⟨C, hC⟩ := exists_pow_card_le_mul_standardCount r k c
  refine ⟨C, fun n μ hk hc R _ _ ↦ ?_⟩
  have h := hC (ofPartition μ) ((colLen_zero_ofPartition μ).trans_le hk) hc
  rwa [card_ofPartition, ← TauCeti.finrank_spechtModule (R := R) μ] at h

/-- For every `r` there is a constant `C` with the following property. Let `μ` be a partition of `n` with `r` parts such
that, for some `M`, the `i`-th part lies between `M - i` and `M` for `i = 1, …, r`. Then the Specht module of `μ` has
rank at least `r ^ n / (n + 1) ^ C`. Used for Theorem 24.14. -/
theorem exists_pow_le_mul_finrank_spechtModule_of_near_rectangle (r : ℕ) :
    ∃ C : ℕ, ∀ (n M : ℕ) (μ : n.Partition), μ.parts.card = r →
      (∀ i < r, (ofPartition μ).rowLen i ≤ M ∧ M ≤ (ofPartition μ).rowLen i + (i + 1)) →
        ∀ (R : Type*) [CommRing R] [Nontrivial R],
          r ^ n ≤ (n + 1) ^ C * finrank R (TauCeti.spechtModule (R := R) μ) := by
  obtain ⟨C, hC⟩ := exists_pow_le_mul_finrank_spechtModule r r r
  refine ⟨C, fun n M μ hr hM ↦ hC n μ hr.le ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | h
  · simp
  · have h₁ := hM 0 h
    have h₂ := hM (r - 1) (by omega)
    omega

/-- For every `r` there is a constant `C` with the following property. Let `μ` be a partition of `n` with at most `13`
parts such that, for some `M`, the largest part is at most `M` and the `r`-th part at least `M - 14`. Then the Specht
module of `μ` has rank at least `r ^ n / (n + 1) ^ C`. Used with `r = 12` and `r = 13` for Theorem 27.14. -/
theorem exists_pow_le_mul_finrank_spechtModule_of_card_parts_le_thirteen (r : ℕ) :
    ∃ C : ℕ, ∀ (n M : ℕ) (μ : n.Partition), μ.parts.card ≤ 13 → (ofPartition μ).rowLen 0 ≤ M →
      M ≤ (ofPartition μ).rowLen (r - 1) + 14 → ∀ (R : Type*) [CommRing R] [Nontrivial R],
        r ^ n ≤ (n + 1) ^ C * finrank R (TauCeti.spechtModule (R := R) μ) := by
  obtain ⟨C, hC⟩ := exists_pow_le_mul_finrank_spechtModule r 13 14
  exact ⟨C, fun n M μ hk h₁ h₂ ↦ hC n μ hk (h₁.trans h₂)⟩

end Functoriality
