/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DualSeriesE8
public import Functoriality.Lemmas.SuperEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The Euler product of the dual series of type `E₈`

Let `d a` be the dimension of the irreducible representation of `E₈` whose highest weight is `a` times the highest root,
and let `A = 1 / ∑ d a * (-X) ^ a` be the series `Functoriality.E8.dualSeries`. This file shows that there are natural
numbers `l 1`, `l 2`, ... such that `A` is the product of `(1 + X ^ d) ^ (l d)` over the odd `d` and of
`(1 - X ^ d) ^ (-l d)` over the even `d`.

* `Functoriality.E8.dualLieDim` is the sequence `l`. The product formula is `Functoriality.E8.hasProd_dualLieDim`, and
  by `Functoriality.E8.eq_dualLieDim` it determines the numbers `l d`. They are positive, with `l 1 = 248` and
  `l 2 = 3876`.
* `Functoriality.E8.tendsto_dualLieDim_div`: the number `l d` is asymptotic to `R ^ d / d`, where `R` is the reciprocal
  radius of convergence `Functoriality.E8.growthRate` of `A`. So `R` is the exponential growth rate of the numbers `l d`
  (`Functoriality.E8.tendsto_dualLieDim_rpow`).
* `Functoriality.E8.dualPowerSum` is the sequence of the coefficients of the logarithmic derivative `X * A' / A`. By
  `Functoriality.E8.cast_dualPowerSum` its member of index `n ≥ 1` is the sum of the `n`-th powers of the `29` numbers
  `Functoriality.E8.dualRate j`, minus `58 * (-1) ^ n`.

In Theorem 37.4 the numbers `l d` are the dimensions of the homogeneous components of a graded Lie superalgebra, and the
product formula is a consequence of the theorem of Poincaré, Birkhoff and Witt. Here the product formula is the
definition. The numbers `l d` and their growth are used for Theorems 37.4, 42.3, 42.10 and 42.11.

*Proof.* Möbius inversion writes `m * l m` as a sum over the divisors `d` of `m`, with the coefficients of `X * A' / A`
of index `m / d`. These coefficients are close to `R ^ (m / d)`, and `R > 73`. So the term with `d = 1` is larger than
the sum of all other terms. This gives the positivity and the asymptotic formula.
-/

@[expose] public section

open Filter PowerSeries
open scoped ArithmeticFunction.Moebius PowerSeries.WithPiTopology Topology

namespace Functoriality.E8

/-! ### The logarithmic derivative -/

/-- The coefficients of the logarithmic derivative `X * A' / A` of the series `A = 1 / ∑ d a * (-X) ^ a`. -/
noncomputable def dualPowerSum (n : ℕ) : ℤ := coeff n (X * d⁄dX dualSeries * evalNegHom dimSeries)

/-- The defining property of `Functoriality.E8.dualPowerSum`. -/
theorem X_mul_derivative_dualSeries : X * d⁄dX dualSeries = dualSeries * mk dualPowerSum := by
  have h : mk dualPowerSum = X * d⁄dX dualSeries * evalNegHom dimSeries := by
    ext n
    simp [dualPowerSum]
  rw [h, mul_left_comm, mul_comm dualSeries, evalNegHom_dimSeries_mul_dualSeries, mul_one]

/-- The logarithmic derivative has constant term `0`. -/
@[simp] theorem dualPowerSum_zero : dualPowerSum 0 = 0 := by
  simp [dualPowerSum, mul_assoc]

/-- The logarithmic derivative of a finite product. -/
private theorem X_mul_derivative_prod {ι : Type*} (s : Finset ι) {f N : ι → ℝ⟦X⟧}
    (h : ∀ i ∈ s, X * d⁄dX (f i) = f i * N i) : X * d⁄dX (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, N i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, X_mul_derivative_mul, h i (Finset.mem_insert_self i s),
      ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]
    ring

/-- **The coefficients of the logarithmic derivative as power sums.** For `n ≥ 1` the coefficient of degree `n` is the
sum of the `n`-th powers of the numbers `dualRate j`, minus `58 * (-1) ^ n`. -/
theorem cast_dualPowerSum {n : ℕ} (hn : n ≠ 0) :
    (dualPowerSum n : ℝ) = ∑ j, dualRate j ^ n - 58 * (-1) ^ n := by
  have h1 : X * d⁄dX (1 + X : ℝ⟦X⟧) = (1 + X) * mk fun n ↦ if n = 0 then 0 else -(-1) ^ n := by
    simpa [sub_eq_add_neg] using X_mul_derivative_one_sub_C_mul_X (-1 : ℝ)
  have h2 (a : ℝ) : X * d⁄dX (mk fun n ↦ a ^ n) = (mk fun n ↦ a ^ n) * mk fun n ↦ if n = 0 then 0 else a ^ n := by
    refine (TauCeti.powerSeries_X_mul_derivative_mk_pow a).trans (congrArg _ ?_)
    ext n
    rcases n with _ | n
    · simp [mul_assoc]
    · simp [mul_assoc, coeff_succ_X_mul, pow_succ']
  have h3 : X * d⁄dX (PowerSeries.map (Int.castRingHom ℝ) dualSeries) = PowerSeries.map (Int.castRingHom ℝ) dualSeries *
      ((∑ _i ∈ Finset.range 58, mk fun n ↦ if n = 0 then 0 else -(-1) ^ n) +
        ∑ j, mk fun n ↦ if n = 0 then 0 else dualRate j ^ n) := by
    have h4 := X_mul_derivative_prod (Finset.range 58) fun _ _ ↦ h1
    rw [Finset.prod_const, Finset.card_range] at h4
    rw [map_dualSeries, X_mul_derivative_mul, h4, X_mul_derivative_prod _ fun j _ ↦ h2 (dualRate j)]
    ring
  have h4 : X * d⁄dX (PowerSeries.map (Int.castRingHom ℝ) dualSeries) = PowerSeries.map (Int.castRingHom ℝ) dualSeries *
      PowerSeries.map (Int.castRingHom ℝ) (mk dualPowerSum) := by
    rw [← map_mul, ← X_mul_derivative_dualSeries, map_mul, map_X, derivative_map]
  have h5 : PowerSeries.map (Int.castRingHom ℝ) dualSeries ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  have h6 := congrArg (coeff n) (mul_left_cancel₀ h5 (h4.symm.trans h3))
  simp only [coeff_map, coeff_mk, eq_intCast, map_add, map_sum, hn, ite_false, Finset.sum_const, Finset.card_range,
    map_nsmul] at h6
  rw [h6, nsmul_eq_mul]
  push_cast
  ring

/-- The coefficient of degree `1` of the series `1 / ∑ d a * (-X) ^ a`. -/
theorem coeff_one_dualSeries : coeff 1 dualSeries = 248 := by
  have h := congrArg (coeff 1) evalNegHom_dimSeries_mul_dualSeries
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, evalNegHom, dimSeries, coeff_one] at h
  linarith

/-- The coefficient of degree `2` of the series `1 / ∑ d a * (-X) ^ a`. -/
theorem coeff_two_dualSeries : coeff 2 dualSeries = 34504 := by
  have h := congrArg (coeff 2) evalNegHom_dimSeries_mul_dualSeries
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, evalNegHom, dimSeries, coeff_one, coeff_one_dualSeries] at h
  linarith

/-- The coefficient of degree `1` of the logarithmic derivative. -/
theorem dualPowerSum_one : dualPowerSum 1 = 248 := by
  have h := congrArg (coeff 1) X_mul_derivative_dualSeries
  rw [coeff_X_mul_derivative] at h
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_dualSeries] at h
  exact h.symm

/-- The coefficient of degree `2` of the logarithmic derivative. -/
theorem dualPowerSum_two : dualPowerSum 2 = 7504 := by
  have h := congrArg (coeff 2) X_mul_derivative_dualSeries
  rw [coeff_X_mul_derivative] at h
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_dualSeries, coeff_two_dualSeries, dualPowerSum_one] at h
  linarith

/-! ### Bounds -/

/-- The coefficient of degree `n ≥ 1` of the logarithmic derivative is at least `R ^ n - 58`. -/
theorem growthRate_pow_sub_le_dualPowerSum {n : ℕ} (hn : n ≠ 0) : growthRate ^ n - 58 ≤ dualPowerSum n := by
  rw [cast_dualPowerSum hn, ← dualRate_zero]
  have h1 := Finset.single_le_sum (f := fun j ↦ dualRate j ^ n) (fun j _ ↦ (pow_pos (dualRate_pos j) n).le)
    (Finset.mem_univ 0)
  have h2 := (abs_le.1 (abs_neg_one_pow (α := ℝ) n).le).2
  linarith

/-- The coefficient of degree `n + 1` of the logarithmic derivative is at most `248 * R ^ n`. -/
theorem dualPowerSum_succ_le (n : ℕ) : (dualPowerSum (n + 1) : ℝ) ≤ 248 * growthRate ^ n := by
  have h1 : ∑ j, dualRate j = 190 := by
    have h := cast_dualPowerSum one_ne_zero
    rw [dualPowerSum_one] at h
    simp only [pow_one] at h
    push_cast at h
    linarith
  have h2 : ∑ j, dualRate j ^ (n + 1) ≤ growthRate ^ n * 190 := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [pow_succ, ← dualRate_zero]
    have := dualRate_pos j
    have := strictAnti_dualRate.antitone (Fin.zero_le j)
    gcongr
  have h3 := (abs_le.1 (abs_neg_one_pow (α := ℝ) (n + 1)).le).1
  have h4 : 1 ≤ growthRate ^ n := one_le_pow₀ (by linarith [lt_growthRate])
  rw [cast_dualPowerSum n.add_one_ne_zero]
  linarith

/-- The coefficients of positive degree of the logarithmic derivative are positive. -/
theorem dualPowerSum_pos {n : ℕ} (hn : n ≠ 0) : 0 < dualPowerSum n := by
  have h1 := growthRate_pow_sub_le_dualPowerSum hn
  have h2 := le_self_pow₀ (by linarith [lt_growthRate] : 1 ≤ growthRate) hn
  exact_mod_cast (by linarith [lt_growthRate] : (0 : ℝ) < dualPowerSum n)

/-- The coefficients of the logarithmic derivative are not negative. -/
theorem dualPowerSum_nonneg (n : ℕ) : 0 ≤ dualPowerSum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (dualPowerSum_pos hn).le

/-- The sum of the coefficients up to degree `m` of the logarithmic derivative is at most `4 * R ^ m`. -/
private theorem sum_dualPowerSum_le (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), (dualPowerSum n : ℝ) ≤ 4 * growthRate ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := pow_pos growthRate_pos m
    nlinarith [dualPowerSum_succ_le m, lt_growthRate]

/-! ### The exponents -/

/-- The sums over divisors that Möbius inversion gives. -/
private noncomputable def moebiusSum (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, (-1) ^ (m + m / d) * (μ d * dualPowerSum (m / d))

/-- The main term of `moebiusSum m` is the coefficient of degree `m` of the logarithmic derivative. -/
private theorem abs_moebiusSum_sub_le (m : ℕ) :
    |(moebiusSum m : ℝ) - dualPowerSum m| ≤ 4 * growthRate ^ (m / 2) := by
  have hR := growthRate_pos
  rcases eq_or_ne m 0 with rfl | hm
  · simp [moebiusSum]
  have h1 : moebiusSum m - dualPowerSum m =
      ∑ k ∈ m.properDivisors, (-1) ^ (m + k) * (μ (m / k) * dualPowerSum k) := by
    have h2 : moebiusSum m = ∑ k ∈ m.divisors, (-1) ^ (m + k) * (μ (m / k) * dualPowerSum k) := by
      rw [moebiusSum, ← Nat.sum_div_divisors]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm]
    rw [h2, ← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self
      (Nat.pos_of_ne_zero hm), ArithmeticFunction.moebius_apply_one, one_mul, (Even.add_self m).neg_one_pow, one_mul,
      add_sub_cancel_left]
  rw [← Int.cast_sub, h1, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_dualPowerSum_le (m / 2)))
  refine (Finset.sum_le_sum (g := fun k ↦ (dualPowerSum k : ℝ)) fun k _ ↦ ?_).trans ?_
  · have h3 : |((μ (m / k) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h4 : (0 : ℝ) ≤ dualPowerSum k := by exact_mod_cast dualPowerSum_nonneg k
    push_cast
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_of_nonneg h4]
    exact mul_le_of_le_one_left h4 h3
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by exact_mod_cast dualPowerSum_nonneg k
    obtain ⟨⟨c, hc⟩, hlt⟩ := Nat.mem_properDivisors.1 hk
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le two_pos, hc]
    refine Nat.mul_le_mul_left k ?_
    by_contra hc2
    interval_cases c <;> omega

/-- The sums that give the exponents are positive. -/
private theorem moebiusSum_pos {m : ℕ} (hm : m ≠ 0) : 0 < moebiusSum m := by
  have h1 := (abs_le.1 (abs_moebiusSum_sub_le m)).1
  have h2 := growthRate_pow_sub_le_dualPowerSum hm
  have h3 := lt_growthRate
  have h4 : 1 ≤ growthRate ^ (m / 2) := one_le_pow₀ (by linarith)
  have h5 : growthRate ^ (m / 2 + 1) ≤ growthRate ^ m := pow_le_pow_right₀ (by linarith) (by omega)
  rw [pow_succ] at h5
  exact_mod_cast (by nlinarith : (0 : ℝ) < moebiusSum m)

/-- **The series `1 / ∑ d a * (-X) ^ a` is an Euler product with signs, and the exponents are natural numbers.** -/
theorem exists_hasProd_dualSeries :
    ∃ l : ℕ → ℕ, HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) dualSeries := by
  refine exists_hasProd_superEulerFactor constantCoeff_dualSeries X_mul_derivative_dualSeries fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact (moebiusSum_pos hm).le

/-- **The numbers `l d`**, defined by the identity of power series
`∏ (1 + X ^ d) ^ (l d) * ∏ (1 - X ^ d) ^ (-l d) = 1 / ∑ d a * (-X) ^ a`, where the first product is over the odd numbers
`d ≥ 1`, and the second one is over the even numbers `d ≥ 1`. For completeness we put `l 0 = 0`. -/
noncomputable def dualLieDim (d : ℕ) : ℕ := if d = 0 then 0 else exists_hasProd_dualSeries.choose d

/-- The convention for the degree `0`. -/
@[simp] theorem dualLieDim_zero : dualLieDim 0 = 0 := by
  simp [dualLieDim]

/-- **The product formula** that defines the numbers `l d`. -/
theorem hasProd_dualLieDim : HasProd (fun d : ℕ+ ↦ superEulerFactor d (dualLieDim d)) dualSeries := by
  simpa [dualLieDim] using exists_hasProd_dualSeries.choose_spec

/-- **Uniqueness**: the product formula determines the numbers `l d` for `d ≥ 1`. -/
theorem eq_dualLieDim {l : ℕ → ℕ} (h : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) dualSeries) {d : ℕ}
    (hd : d ≠ 0) : l d = dualLieDim d :=
  eq_of_hasProd_superEulerFactor h hasProd_dualLieDim hd

/-- **The numbers `l d` in terms of the logarithmic derivative**, by Möbius inversion. -/
theorem natCast_mul_dualLieDim (m : ℕ) :
    (m * dualLieDim m : ℤ) = ∑ d ∈ m.divisors, (-1) ^ (m + m / d) * (μ d * dualPowerSum (m / d)) :=
  natCast_mul_eq_sum_moebius_of_hasProd_superEulerFactor hasProd_dualLieDim X_mul_derivative_dualSeries m

/-- **The logarithmic derivative in terms of the numbers `l d`.** -/
theorem dualPowerSum_eq_sum (m : ℕ) :
    dualPowerSum m = ∑ d ∈ m.divisors, (-1) ^ (m + d) * (d * dualLieDim d : ℤ) := by
  have h1 : dualSeries ≠ 0 := fun h ↦ by simpa [h] using constantCoeff_dualSeries
  have h2 := mul_left_cancel₀ h1 (X_mul_derivative_dualSeries.symm.trans
    (X_mul_derivative_eq_mul_of_hasProd_superEulerFactor hasProd_dualLieDim))
  simpa using congrArg (coeff m) h2

/-- The numbers `l d` are positive for `d ≥ 1`. -/
theorem dualLieDim_pos {d : ℕ} (hd : d ≠ 0) : 0 < dualLieDim d := by
  have h := (moebiusSum_pos hd).trans_eq (natCast_mul_dualLieDim d).symm
  exact_mod_cast pos_of_mul_pos_right h (Int.natCast_nonneg d)

/-- The first one of the numbers `l d` is the dimension of `E₈`. -/
theorem dualLieDim_one : dualLieDim 1 = 248 := by
  have h := natCast_mul_dualLieDim 1
  simp [dualPowerSum_one] at h
  exact_mod_cast h

/-- The second one of the numbers `l d`. -/
theorem dualLieDim_two : dualLieDim 2 = 3876 := by
  have h := natCast_mul_dualLieDim 2
  rw [Nat.Prime.sum_divisors Nat.prime_two] at h
  simp [dualPowerSum_one, dualPowerSum_two, ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
  omega

/-- **Exponential growth**: `l d` is asymptotic to `R ^ d / d`. -/
theorem tendsto_dualLieDim_div : Tendsto (fun d : ℕ ↦ dualLieDim d / (growthRate ^ d / d)) atTop (𝓝 1) := by
  have hR := growthRate_pos
  have hR1 : 1 < growthRate := by linarith [lt_growthRate]
  -- The main term is the power of the largest one of the numbers `dualRate j`.
  have h1 : Tendsto (fun d : ℕ ↦ (dualPowerSum d : ℝ) / growthRate ^ d) atTop (𝓝 1) := by
    have h2 : Tendsto (fun d : ℕ ↦ ∑ j, (dualRate j / growthRate) ^ d - 58 * (-1 / growthRate) ^ d) atTop
        (𝓝 (∑ j : Fin 29, (if j = 0 then 1 else 0) - 58 * 0)) := by
      refine (tendsto_finsetSum _ fun j _ ↦ ?_).sub (Tendsto.const_mul _ (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_))
      · split_ifs with hj
        · exact tendsto_const_nhds.congr fun d ↦ by rw [hj, dualRate_zero, div_self hR.ne', one_pow]
        · refine tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (dualRate_pos j) hR).le ((div_lt_one hR).2 ?_)
          linarith [dualRate_lt hj, lt_growthRate]
      · rw [abs_div, abs_neg, abs_one, abs_of_pos hR]
        exact (div_lt_one hR).2 hR1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero, sub_zero] at h2
    refine h2.congr' ((eventually_ne_atTop 0).mono fun d hd ↦ ?_)
    simp only [cast_dualPowerSum hd, sub_div, Finset.sum_div, mul_div_assoc, div_pow]
  -- The remaining terms are bounded by a multiple of `R ^ (d / 2)`.
  have h3 : Tendsto (fun d : ℕ ↦ ((moebiusSum d : ℝ) - dualPowerSum d) / growthRate ^ d) atTop (𝓝 0) := by
    have h4 : Tendsto (fun d : ℕ ↦ d - d / 2) atTop atTop :=
      tendsto_atTop_mono (fun d ↦ (by omega : d / 2 ≤ d - d / 2)) (Nat.tendsto_div_const_atTop two_ne_zero)
    have h5 : Tendsto (fun d : ℕ ↦ 4 * growthRate⁻¹ ^ (d - d / 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hR).le (inv_lt_one_of_one_lt₀ hR1)).comp
        h4).const_mul 4
    refine squeeze_zero_norm (fun d ↦ ?_) h5
    have h6 : growthRate ^ d = growthRate ^ (d / 2) * growthRate ^ (d - d / 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self d 2)]
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_pos hR d).le, div_le_iff₀ (pow_pos hR d), h6, inv_pow]
    refine (abs_moebiusSum_sub_le d).trans_eq ?_
    field_simp
  rw [← add_zero (1 : ℝ)]
  refine (h1.add h3).congr fun d ↦ ?_
  have h7 : (d * dualLieDim d : ℝ) = moebiusSum d := by exact_mod_cast natCast_mul_dualLieDim d
  rw [← add_div, add_sub_cancel, ← h7, div_div_eq_mul_div, mul_comm]

/-- **The exponential growth rate** of the numbers `l d` is the reciprocal radius of convergence `R` of the series
`1 / ∑ d a * (-X) ^ a`. -/
theorem tendsto_dualLieDim_rpow : Tendsto (fun d : ℕ ↦ (dualLieDim d : ℝ) ^ (1 / d : ℝ)) atTop (𝓝 growthRate) := by
  have hR := growthRate_pos
  have h1 := Tendsto.rpow tendsto_dualLieDim_div tendsto_one_div_atTop_nhds_zero_nat (Or.inl one_ne_zero)
  have h2 : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 / d : ℝ)) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have h3 := (h1.mul_const growthRate).div h2 one_ne_zero
  rw [Real.one_rpow, one_mul, div_one] at h3
  refine h3.congr' ((eventually_ne_atTop 0).mono fun d hd ↦ ?_)
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h4 : 0 < growthRate ^ d / d := div_pos (pow_pos hR d) hd'
  refine (mul_div_assoc _ _ _).trans (Eq.symm ?_)
  calc (dualLieDim d : ℝ) ^ (1 / d : ℝ)
      = (dualLieDim d / (growthRate ^ d / d) * (growthRate ^ d / d)) ^ (1 / d : ℝ) := by
        rw [div_mul_cancel₀ _ h4.ne']
    _ = _ := by
        simp only [one_div]
        rw [Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) h4.le) h4.le, Real.div_rpow (pow_pos hR d).le hd'.le,
          Real.pow_rpow_inv_natCast hR.le hd]

end Functoriality.E8
