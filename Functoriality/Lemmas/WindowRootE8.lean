/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PrimeToThreeE8
import TauCeti.Probability.Renewal.EulerLotka.Basic
import TauCeti.Probability.Renewal.EulerLotka.Complex

/-!
# The root of the window sum

Let `h n` be the coefficients of the series `F` of `Functoriality/Lemmas/PrimeToThreeE8.lean`. This file studies the
equation `∑ (n - 1) * h n * x ^ (-n) = 1`, where `n` runs through the integers `n ≥ 2` that do not leave the remainder
`1` on division by `3`. We call this set of integers the window.

* `Functoriality.E8.existsUnique_windowRoot`: the equation has exactly one solution `R₁ > 0`, which is called
  `Functoriality.E8.windowRoot`.
* `Functoriality.E8.lt_windowRoot` and `Functoriality.E8.growthRate_lt_windowRoot`: we have `R₁ > 248`, and `R₁ > R` for
  the exponential growth rate `R` of the exponents of the Euler product. Numerically `R₁` is about `260.5`.
* `Functoriality.E8.norm_lt_windowRoot`: all other complex solutions `z` satisfy `‖z‖ < R₁`.
* `Functoriality.E8.windowRoot_lt_inv_criticalPoint`: we have `R₁ < 1 / ρ`, where `ρ` is the solution of the equation
  `∑ (n - 1) * h n * ρ ^ n = 1` with the sum over all `n ≥ 2`.

The number `R₁` is used for Theorem 42.3, and it is compared with `1 / ρ` in Theorem 42.10.

*Proof.* The sum converges for `x > R`, in particular at `x = 248`. There the terms of the degrees `2` and `3` alone
give more than `1`. The remaining statements about the solutions are theorems of TauCeti on the equation of Euler and
Lotka; the solution `R₁` is dominant since the degrees `2` and `3` are coprime. The window omits the degree `4`, and
`h 4 > 0`; this gives the comparison with `1 / ρ`.
-/

@[expose] public section

open PowerSeries

namespace Functoriality.E8

/-- The coefficients of the window sum: `(n - 1) * h n` for the integers `n ≥ 2` that do not leave the remainder `1` on
division by `3`, and `0` for all other `n`. -/
private noncomputable def windowCoeff (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ n % 3 ≠ 1 then ((n : ℝ) - 1) * coeff n primeToThreeSeries else 0

/-- The sum over the window as a sum over all natural numbers. -/
private theorem hasSum_window_iff {𝕜 : Type*} [RCLike 𝕜] {x c : 𝕜} :
    HasSum (fun n : {n : ℕ // 2 ≤ n ∧ n % 3 ≠ 1} ↦
      ((n : ℕ) - 1 : 𝕜) * coeff (n : ℕ) primeToThreeSeries * (x ^ (n : ℕ))⁻¹) c ↔
      HasSum (fun n ↦ (windowCoeff n : 𝕜) * (x ^ n)⁻¹) c := by
  refine (hasSum_subtype_iff_indicator (s := {n : ℕ | 2 ≤ n ∧ n % 3 ≠ 1})
    (f := fun n : ℕ ↦ (n - 1 : 𝕜) * coeff n primeToThreeSeries * (x ^ n)⁻¹)).trans (iff_of_eq ?_)
  congr 1
  ext1 n
  by_cases hn : 2 ≤ n ∧ n % 3 ≠ 1 <;> simp [windowCoeff, Set.indicator, hn]

/-- The coefficients of `F` as positive real numbers. -/
private theorem coeff_pos' (n : ℕ) : (0 : ℝ) < coeff n primeToThreeSeries := by
  exact_mod_cast coeff_primeToThreeSeries_pos n

/-- The coefficients of the window sum are not negative. -/
private theorem windowCoeff_nonneg (n : ℕ) : 0 ≤ windowCoeff n := by
  unfold windowCoeff
  split_ifs with hn
  · have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    nlinarith [coeff_pos' n]
  · exact le_rfl

/-- The coefficients of the window sum are bounded by the numbers `n * h n`. -/
private theorem windowCoeff_le (n : ℕ) : windowCoeff n ≤ n * coeff n primeToThreeSeries := by
  unfold windowCoeff
  split_ifs with hn
  · nlinarith [coeff_pos' n]
  · exact mul_nonneg n.cast_nonneg (coeff_pos' n).le

/-- The window sum converges at the points `x > R`. -/
private theorem summable_window {x : ℝ} (hx : growthRate < x) : Summable fun n ↦ windowCoeff n * (x ^ n)⁻¹ := by
  have h0 := growthRate_pos.trans hx
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (windowCoeff_nonneg n) (inv_nonneg.2 (pow_pos h0 n).le))
    (fun n ↦ ?_) (hasSum_mul_coeff_primeToThreeSeries (inv_pos.2 h0).le (inv_strictAnti₀ growthRate_pos hx)).summable
  rw [inv_pow]
  exact mul_le_mul_of_nonneg_right (windowCoeff_le n) (inv_nonneg.2 (pow_pos h0 n).le)

/-- The window sum at the point `248` is greater than `1`, because of the terms of degree `2` and `3`. -/
private theorem one_lt_window : 1 < ∑' n, windowCoeff n * ((248 : ℝ) ^ n)⁻¹ := by
  refine lt_of_lt_of_le ?_ ((summable_window (by linarith [growthRate_lt])).sum_le_tsum {2, 3} fun n _ ↦
    mul_nonneg (windowCoeff_nonneg n) (by positivity))
  rw [Finset.sum_pair (by norm_num)]
  simp only [windowCoeff, coeff_two_primeToThreeSeries, coeff_three_primeToThreeSeries]
  norm_num

/-- A solution `R₁ > 248` of the equation for the window sum. -/
private theorem exists_windowRoot : ∃ x : ℝ, 248 < x ∧ HasSum (fun n ↦ windowCoeff n * (x ^ n)⁻¹) 1 := by
  have h := (summable_window (x := 248) (by linarith [growthRate_lt])).hasSum
  obtain ⟨x, hx, hx1⟩ := TauCeti.exists_eulerLotka_root_ge (by simp [windowCoeff]) (by norm_num) one_lt_window.le h
  refine ⟨x, lt_of_le_of_ne hx ?_, hx1⟩
  rintro rfl
  exact one_lt_window.ne (hx1.unique h)

/-- **The root of the window sum.** Let `h n` be the coefficients of the series `F`. There is exactly one `R₁ > 0` such
that the sum of the numbers `(n - 1) * h n * R₁ ^ (-n)` is `1`, where `n` runs through the integers `n ≥ 2` that do not
leave the remainder `1` on division by `3`. -/
theorem existsUnique_windowRoot :
    ∃! x : ℝ, 0 < x ∧ HasSum (fun n : {n : ℕ // 2 ≤ n ∧ n % 3 ≠ 1} ↦
      ((n : ℕ) - 1 : ℝ) * coeff (n : ℕ) primeToThreeSeries * (x ^ (n : ℕ))⁻¹) 1 := by
  obtain ⟨x, hx, hx1⟩ := exists_windowRoot
  have hx0 : 0 < x := by linarith
  exact ⟨x, ⟨hx0, hasSum_window_iff.2 hx1⟩, fun y hy ↦ TauCeti.eulerLotka_root_unique windowCoeff_nonneg
    (by simp [windowCoeff]) hy.1 (hasSum_window_iff.1 hy.2) hx0 hx1⟩

/-- **The number `R₁`**: the root of the window sum. -/
noncomputable def windowRoot : ℝ := existsUnique_windowRoot.choose

/-- **The equation for `R₁`.** -/
theorem hasSum_windowRoot : HasSum (fun n : {n : ℕ // 2 ≤ n ∧ n % 3 ≠ 1} ↦
    ((n : ℕ) - 1 : ℝ) * coeff (n : ℕ) primeToThreeSeries * (windowRoot ^ (n : ℕ))⁻¹) 1 :=
  existsUnique_windowRoot.choose_spec.1.2

/-- **The bound `R₁ > 248`.** -/
theorem lt_windowRoot : 248 < windowRoot := by
  obtain ⟨x, hx, hx1⟩ := exists_windowRoot
  rwa [windowRoot, ← existsUnique_windowRoot.choose_spec.2 x ⟨by linarith, hasSum_window_iff.2 hx1⟩]

/-- **The bound `R₁ > R`.** -/
theorem growthRate_lt_windowRoot : growthRate < windowRoot := by
  linarith [growthRate_lt, lt_windowRoot]

/-- **The root `R₁` is dominant**: all other complex solutions `z` of the equation for `R₁` satisfy `‖z‖ < R₁`. -/
theorem norm_lt_windowRoot {z : ℂ} (hz : HasSum (fun n : {n : ℕ // 2 ≤ n ∧ n % 3 ≠ 1} ↦
    ((n : ℕ) - 1 : ℂ) * coeff (n : ℕ) primeToThreeSeries * (z ^ (n : ℕ))⁻¹) 1) (hne : z ≠ windowRoot) :
    ‖z‖ < windowRoot := by
  -- The degrees `2` and `3` occur in the sum, and they are coprime.
  have h (n : ℕ) (hn : 2 ≤ n ∧ n % 3 ≠ 1) : 0 < windowCoeff n := by
    have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    rw [windowCoeff, ite_eq_left hn]
    exact mul_pos (by linarith) (coeff_pos' n)
  have hd : Nat.setGcd {n | 0 < windowCoeff n} = 1 := by
    have h2 := Nat.setGcd_dvd_of_mem (s := {n | 0 < windowCoeff n}) (h 2 (by norm_num))
    have h3 := Nat.setGcd_dvd_of_mem (s := {n | 0 < windowCoeff n}) (h 3 (by norm_num))
    exact Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 2 3) h2 h3
  exact TauCeti.norm_lt_of_eulerLotka_complex_root_ne windowCoeff_nonneg hd (by linarith [lt_windowRoot])
    (hasSum_window_iff.1 hasSum_windowRoot) (hasSum_window_iff.1 hz) hne

/-- **The bound `1 / ρ > R₁`.** -/
theorem windowRoot_lt_inv_criticalPoint : windowRoot < criticalPoint⁻¹ := by
  have hρ := criticalPoint_pos
  have hR := inv_strictAnti₀ hρ criticalPoint_lt
  rw [inv_inv] at hR
  -- The equation for `ρ` says that the sum of all numbers `(1 - n) * h n * ρ ^ n` is `0`.
  have h1 := (hasSum_primeToThreeSeries hρ.le criticalPoint_lt).sub
    (hasSum_mul_coeff_primeToThreeSeries hρ.le criticalPoint_lt)
  rw [evalAt_criticalPoint, mul_one, sub_self] at h1
  -- So the window sum is smaller than `1` at the point `1 / ρ`, because the term of degree `4` is omitted.
  have h2 := h1.add (summable_window hR).hasSum
  rw [zero_add] at h2
  have h3 : ∑' n, windowCoeff n * (criticalPoint⁻¹ ^ n)⁻¹ < 1 := by
    refine hasSum_lt (i := 4) (fun n ↦ ?_) ?_ h2 (hasSum_ite_eq 0 1)
    · have h4 := mul_pos (coeff_pos' n) (pow_pos hρ n)
      simp only [inv_pow, inv_inv, windowCoeff]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [coeff_zero_eq_constantCoeff_apply]
      · have h5 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [hn, ite_false]
        split_ifs <;> nlinarith
    · have h4 := mul_pos (coeff_pos' 4) (pow_pos hρ 4)
      simp only [windowCoeff]
      norm_num
      linarith
  by_contra hlt
  refine h3.not_ge (hasSum_le (fun n ↦ ?_) (hasSum_window_iff.1 hasSum_windowRoot) (summable_window hR).hasSum)
  have h4 := inv_pos.2 hρ
  have h5 := not_lt.1 hlt
  have h6 := windowCoeff_nonneg n
  simp only [RCLike.ofReal_real_eq_id, id]
  gcongr

end Functoriality.E8
