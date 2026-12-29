/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
import TauCeti.RingTheory.PowerSeries.OpenDisc.Primitive

/-!
# Real power series with nonnegative coefficients

This file contains the elementary analysis of saddle points for a power series `f` with nonnegative real coefficients
whose coefficient of degree `1` is not zero.

* `Functoriality.radius_le_radius_of_X_mul_derivative_eq_mul` and `Functoriality.coeff_pos_of_X_mul_derivative_eq_mul`:
  a solution `f` of `X * f' = f * g` converges where `g` converges, and it has positive coefficients if `g` has. So the
  logarithmic derivative `g` of `f` controls `f`.
* `Functoriality.evalAt_lt_evalAt`, `Functoriality.exists_evalAt_eq` and `Functoriality.eq_of_evalAt_eq`: the function
  `f` is strictly increasing on the positive real axis and takes all values in between, and the value at `x ≥ 0` is
  taken at no other point of the closed complex disc of radius `x`.
* `Functoriality.existsUnique_slope`: if `f x` tends to infinity as `x` tends to `ρ` from below, then the slope
  `x * f' x / f x` takes every value greater than `1` at exactly one point `x` between `0` and `ρ`.
* `Functoriality.rpow_div_lt_rpow_div` and `Functoriality.exists_slope_forall_rpow_div_lt`: for `0 < δ < 1` let `r δ` be
  the point where the slope is `1 / δ`. The function `f x ^ δ / x` takes its minimum at `r δ` and nowhere else. The
  largest one of these minima is `1 / r₀` with `f r₀ = 1`, and it occurs for only one `δ`.

*Proof.* The main point is the tangent inequality `Functoriality.rpow_mul_evalAt_lt`. It says that `log f x` is a
strictly convex function of `log x`, and it follows from the inequality `1 + t ≤ exp t` for the terms of the series. It
gives the uniqueness in the last two statements. The point with a given slope is found as a minimum of `f x / x ^ μ`.

These results are used for Theorems 42.10 and 42.11; see `Functoriality/Lemmas/PrimeToThreeE8.lean` and
`Functoriality/Lemmas/SaddlePointE8.lean`.
-/

@[expose] public section

open Filter PowerSeries Set
open scoped ENNReal NNReal Topology

namespace Functoriality

variable {f g : ℝ⟦X⟧}

/-! ### Convergence of solutions of a linear differential equation -/

/-- **A solution of `X * f' = f * g` converges at least where `g` converges.** -/
theorem radius_le_radius_of_X_mul_derivative_eq_mul (h : X * d⁄dX f = f * g) : g.radius ≤ f.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  -- Let `N` be a bound for the sum of the terms `‖coeff n g‖ * r ^ n`.
  have hs : Summable fun n ↦ ‖coeff n g‖ * (r : ℝ) ^ n := by
    simpa using (summable_of_lt_radius (A := ℝ) (f := g) (x := (r : ℝ)) (by simpa using hr)).abs
  obtain ⟨N, hN⟩ := exists_nat_ge (∑' n, ‖coeff n g‖ * (r : ℝ) ^ n)
  -- Then the terms `‖coeff n f‖ * r ^ n` with `n ≤ N` bound all the other ones.
  set B := ∑ n ∈ Finset.range (N + 1), ‖coeff n f‖ * (r : ℝ) ^ n
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun n _ ↦ by positivity
  refine le_radius_of_bound B fun n ↦ ?_
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases le_or_gt n N with hn | hn
  · exact Finset.single_le_sum (f := fun n ↦ ‖coeff n f‖ * (r : ℝ) ^ n) (fun n _ ↦ by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  -- If one of them is larger, then the first such term `t` satisfies `n * t ≤ N * t`, where `n > N` is its index.
  by_contra! hlt
  have h1 : (n : ℝ) * coeff n f = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g := by
    rw [← coeff_X_mul_derivative, h, coeff_mul]
  have h2 : ∀ p ∈ Finset.antidiagonal n,
      ‖coeff p.1 f * coeff p.2 g‖ * (r : ℝ) ^ n ≤ ‖coeff n f‖ * (r : ℝ) ^ n * (‖coeff p.2 g‖ * (r : ℝ) ^ p.2) := by
    rintro ⟨i, j⟩ hij
    replace hij : i + j = n := Finset.mem_antidiagonal.1 hij
    have h3 : ‖coeff i f‖ * (r : ℝ) ^ i ≤ ‖coeff n f‖ * (r : ℝ) ^ n := by
      rcases (Nat.le.intro hij).eq_or_lt with hi | hi
      · rw [hi]
      · exact (ih i hi).trans hlt.le
    calc ‖coeff i f * coeff j g‖ * (r : ℝ) ^ n = ‖coeff i f‖ * (r : ℝ) ^ i * (‖coeff j g‖ * (r : ℝ) ^ j) := by
          rw [norm_mul, ← hij, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h4 : (n : ℝ) * (‖coeff n f‖ * (r : ℝ) ^ n) ≤ N * (‖coeff n f‖ * (r : ℝ) ^ n) := by
    calc (n : ℝ) * (‖coeff n f‖ * (r : ℝ) ^ n) = ‖(n : ℝ) * coeff n f‖ * (r : ℝ) ^ n := by
          rw [norm_mul, Real.norm_natCast, mul_assoc]
      _ ≤ ∑ p ∈ Finset.antidiagonal n, ‖coeff n f‖ * (r : ℝ) ^ n * (‖coeff p.2 g‖ * (r : ℝ) ^ p.2) := by
          rw [h1]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum h2
      _ = (∑ k ∈ Finset.range (n + 1), ‖coeff k g‖ * (r : ℝ) ^ k) * (‖coeff n f‖ * (r : ℝ) ^ n) := by
          rw [← Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            mul_comm]
          rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hs.sum_le_tsum _ fun k _ ↦ by positivity).trans hN) (by positivity)
  exact hn.not_ge (by exact_mod_cast le_of_mul_le_mul_right h4 (hB0.trans_lt hlt))

/-- **Positivity of a solution of `X * f' = f * g`**: if the constant term of `f` and the coefficients of `g` of
positive degree are positive, then all coefficients of `f` are positive. -/
theorem coeff_pos_of_X_mul_derivative_eq_mul {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
    {f g : A⟦X⟧} (hf : 0 < constantCoeff f) (hg : ∀ n ≠ 0, 0 < coeff n g) (h : X * d⁄dX f = f * g) (n : ℕ) :
    0 < coeff n f := by
  -- The constant term of `g` is `0`.
  have h0 : coeff 0 g = 0 := by
    have := congrArg constantCoeff h
    rw [map_mul, constantCoeff_X, zero_mul, map_mul] at this
    simpa [hf.ne'] using this.symm
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hf
  have h1 : (n : A) * coeff n f = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g := by
    rw [← coeff_X_mul_derivative, h, coeff_mul]
  refine pos_of_mul_pos_right (h1 ▸ Finset.sum_pos' (fun p hp ↦ ?_) ⟨(0, n), by simp, ?_⟩) (Nat.cast_nonneg n)
  · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, h0, mul_zero]
    · exact (mul_pos (ih p.1 (by rw [Finset.mem_antidiagonal] at hp; omega)) (hg p.2 h2.ne')).le
  · exact mul_pos (ih 0 hn) (hg n hn.ne')

/-! ### Values at real and complex points -/

/-- The value of a real power series as the sum of a series of real numbers. -/
private theorem hasSum_evalAt {x : ℝ} (hx : ‖x‖ₑ < f.radius) : HasSum (fun n ↦ coeff n f * x ^ n) (f.evalAt x) := by
  simpa using hasSum_evalAt_of_lt_radius hx

/-- The value of a power series with nonnegative coefficients is at least each finite partial sum. -/
theorem sum_le_evalAt (hf : ∀ n, 0 ≤ coeff n f) {x : ℝ} (hx : 0 ≤ x) (hx' : ‖x‖ₑ < f.radius) (s : Finset ℕ) :
    ∑ n ∈ s, coeff n f * x ^ n ≤ f.evalAt x :=
  sum_le_hasSum s (fun n _ ↦ mul_nonneg (hf n) (pow_nonneg hx n)) (hasSum_evalAt hx')

/-- The real numbers between `0` and a point of convergence are points of convergence. -/
private theorem enorm_lt {x y : ℝ} {r : ℝ≥0∞} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : ‖y‖ₑ < r) : ‖x‖ₑ < r := by
  refine lt_of_le_of_lt ?_ hy
  rw [Real.eNorm_of_nonneg hx, Real.eNorm_of_nonneg (hx.trans hxy)]
  exact ENNReal.ofReal_le_ofReal hxy

/-- **Monotonicity**: a power series with nonnegative coefficients, one of which has positive degree and is not zero, is
strictly increasing on the nonnegative real numbers in its disc of convergence. -/
theorem evalAt_lt_evalAt (hf : ∀ n, 0 ≤ coeff n f) {k : ℕ} (hk : k ≠ 0) (hfk : 0 < coeff k f) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : ‖y‖ₑ < f.radius) : f.evalAt x < f.evalAt y :=
  hasSum_lt (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le n) (hf n))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hk) hfk) (hasSum_evalAt (enorm_lt hx hxy.le hy))
    (hasSum_evalAt hy)

/-- The value of a power series is a continuous function on the real points of the disc of convergence. -/
theorem continuousAt_evalAt {x : ℝ} (hx : ‖x‖ₑ < f.radius) : ContinuousAt (fun x : ℝ ↦ f.evalAt x) x :=
  (hasDerivAt_evalAt hx).continuousAt

/-- **Intermediate values**: a power series takes every value between its constant term and its value at a point `y > 0`
of convergence, at a point between `0` and `y`. -/
theorem exists_evalAt_eq {c y : ℝ} (hc : constantCoeff f < c) (hy : 0 < y) (hy' : ‖y‖ₑ < f.radius)
    (h : c < f.evalAt y) : ∃ x ∈ Ioo 0 y, f.evalAt x = c := by
  refine intermediate_value_Ioo hy.le (fun x hx ↦ ?_) ⟨by simpa using hc, h⟩
  exact (continuousAt_evalAt (enorm_lt hx.1 hx.2 hy')).continuousWithinAt

/-- **The maximum principle for positive series**: if the coefficients are nonnegative and the coefficient of degree `1`
is not zero, then a point `x ≥ 0` of convergence is the only complex number `z` with `‖z‖ ≤ x` where the series has the
same value as at `x`. -/
theorem eq_of_evalAt_eq (hf : ∀ n, 0 ≤ coeff n f) (h1 : 0 < coeff 1 f) {x : ℝ} {z : ℂ} (hz : ‖z‖ ≤ x)
    (hx : ‖x‖ₑ < f.radius) (h : f.evalAt z = f.evalAt x) : z = x := by
  have hx0 : 0 ≤ x := (norm_nonneg z).trans hz
  have hz' : ‖z‖ₑ < f.radius := by
    rw [← eNorm_norm z]
    exact enorm_lt (norm_nonneg z) hz hx
  have h2 : HasSum (fun n ↦ coeff n f * (z ^ n).re) (f.evalAt x) := by
    have := Complex.hasSum_re (hasSum_evalAt_of_lt_radius hz')
    rw [h] at this
    simpa using this
  have h3 (n : ℕ) : (z ^ n).re ≤ x ^ n :=
    (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz n)
  have h4 : z.re = x := by
    by_contra hne
    have h5 : z.re < x := lt_of_le_of_ne (by simpa using h3 1) hne
    exact lt_irrefl _ (hasSum_lt (i := 1) (fun n ↦ mul_le_mul_of_nonneg_left (h3 n) (hf n))
      (mul_lt_mul_of_pos_left (by simpa using h5) h1) h2 (hasSum_evalAt hx))
  have h5 : z.im = 0 := by
    have h6 := Complex.sq_norm z
    rw [Complex.normSq_apply, h4] at h6
    nlinarith [norm_nonneg z]
  exact Complex.ext h4 h5

/-! ### Slopes

For a power series `f` with nonnegative coefficients the function `x * f' x / f x` is the slope of `log f` as a function
of `log x`. It is strictly increasing, unless `f` is a monomial. We prove this in the form of a tangent inequality. -/

/-- The terms of the series for `x * f' x`. -/
private theorem hasSum_mul_deriv {x : ℝ} (hx : ‖x‖ₑ < f.radius) :
    HasSum (fun n ↦ n * (coeff n f * x ^ n)) (x * deriv (fun x : ℝ ↦ f.evalAt x) x) := by
  have h1 : (X : ℝ⟦X⟧).radius = ⊤ := by simp
  have h2 := evalAt_mul_of_le_radius (f := X) (g := d⁄dX f) (y := x) (h1 ▸ le_top) le_rfl (by rwa [radius_derivative])
  rw [evalAt_X] at h2
  rw [(hasDerivAt_evalAt hx).deriv, ← h2]
  exact (hasSum_evalAt (f := X * d⁄dX f) (by rwa [radius_X_mul, radius_derivative])).congr_fun fun n ↦ by
    rw [coeff_X_mul_derivative, mul_assoc]

/-- The derivative of a power series with nonnegative coefficients is positive at each point `x > 0` in the disc of
convergence, if the coefficient of degree `1` is not zero. -/
theorem deriv_evalAt_pos (hf : ∀ n, 0 ≤ coeff n f) (h1 : 0 < coeff 1 f) {x : ℝ} (hx : 0 < x)
    (hx' : ‖x‖ₑ < f.radius) : 0 < deriv (fun x : ℝ ↦ f.evalAt x) x := by
  refine pos_of_mul_pos_right ((mul_pos h1 hx).trans_le ?_) hx.le
  simpa using le_hasSum (hasSum_mul_deriv hx') 1 fun n _ ↦
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (hf n) (pow_nonneg hx.le n))

/-- **Tangent inequality.** Let `f` be a power series with nonnegative coefficients. If the slope of `log f` as a
function of `log x` at the point `r > 0` is `μ`, then `f s > (s / r) ^ μ * f r` for all points `s ≠ r`; here `μ ≠ 1`,
and the coefficient of degree `1` is not zero, so that `f` is not a multiple of `x ^ μ`. -/
theorem rpow_mul_evalAt_lt (hf : ∀ n, 0 ≤ coeff n f) (h1 : 0 < coeff 1 f) {μ r s : ℝ} (hμ : μ ≠ 1) (hr : 0 < r)
    (hr' : ‖r‖ₑ < f.radius) (hs : 0 < s) (hs' : ‖s‖ₑ < f.radius) (hrs : s ≠ r)
    (h : r * deriv (fun x : ℝ ↦ f.evalAt x) r = μ * f.evalAt r) : (s / r) ^ μ * f.evalAt r < f.evalAt s := by
  have hq : 0 < s / r := div_pos hs hr
  have hL : Real.log (s / r) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq fun h ↦ hrs ((div_eq_one_iff_eq hr.ne').1 h)
  -- The term of degree `n` of `f s` is the one of `f r` times `q ^ n`, where `q = s / r`.
  have hpow (n : ℕ) : coeff n f * s ^ n =
      (s / r) ^ μ * (coeff n f * r ^ n * Real.exp ((n - μ) * Real.log (s / r))) := by
    have : s ^ n = (s / r) ^ μ * (r ^ n * Real.exp ((n - μ) * Real.log (s / r))) := by
      rw [mul_comm ((n : ℝ) - μ), ← Real.rpow_def_of_pos hq, mul_left_comm, ← Real.rpow_add hq, add_sub_cancel,
        Real.rpow_natCast, ← mul_pow, mul_div_cancel₀ _ hr.ne']
    rw [this]
    ring
  -- Replace the exponential function by its tangent at `0`.
  have h2 : HasSum (fun n ↦ (s / r) ^ μ * (coeff n f * r ^ n * ((n - μ) * Real.log (s / r) + 1)))
      ((s / r) ^ μ * f.evalAt r) := by
    have h3 := (((hasSum_mul_deriv hr').sub ((hasSum_evalAt hr').mul_left μ)).mul_right (Real.log (s / r))).add
      (hasSum_evalAt hr')
    rw [h, sub_self, zero_mul, zero_add] at h3
    refine (h3.mul_left ((s / r) ^ μ)).congr_fun fun n ↦ ?_
    ring
  refine hasSum_lt (i := 1) (fun n ↦ ?_) ?_ h2 (hasSum_evalAt hs')
  · rw [hpow]
    have := Real.add_one_le_exp ((n - μ) * Real.log (s / r))
    have := hf n
    gcongr
  · rw [hpow]
    have := Real.add_one_lt_exp (x := ((1 : ℕ) - μ) * Real.log (s / r))
      (mul_ne_zero (by simpa [sub_eq_zero] using hμ.symm) hL)
    gcongr

section Slope

variable {ρ : ℝ}

/-- The points of the interval `(0, ρ)` are in the disc of convergence. -/
private theorem enorm_lt_of_mem_Ioo {r : ℝ≥0∞} (hρ : ENNReal.ofReal ρ ≤ r) {x : ℝ} (hx : x ∈ Ioo 0 ρ) : ‖x‖ₑ < r := by
  rw [Real.eNorm_of_nonneg hx.1.le]
  exact ((ENNReal.ofReal_lt_ofReal_iff (hx.1.trans hx.2)).2 hx.2).trans_le hρ

/-- The value at a positive point is at least the term of degree `1`. -/
private theorem coeff_one_mul_le (hf : ∀ n, 0 ≤ coeff n f) {x : ℝ} (hx : 0 ≤ x) (hx' : ‖x‖ₑ < f.radius) :
    coeff 1 f * x ≤ f.evalAt x := by
  simpa using sum_le_evalAt hf hx hx' {1}

/-- **Every slope greater than `1` occurs exactly once.** Let `f` be a power series with nonnegative coefficients whose
coefficient of degree `1` is not zero, and assume that `f x` tends to infinity as `x` tends to `ρ` from below. Then for
each `μ > 1` there is exactly one `r` between `0` and `ρ` with `r * f' r / f r = μ`. -/
theorem existsUnique_slope (hf : ∀ n, 0 ≤ coeff n f) (h1 : 0 < coeff 1 f) (hρ0 : 0 < ρ)
    (hρ : ENNReal.ofReal ρ ≤ f.radius) (h : Tendsto (fun x : ℝ ↦ f.evalAt x) (𝓝[<] ρ) atTop) {μ : ℝ} (hμ : 1 < μ) :
    ∃! r, r ∈ Ioo 0 ρ ∧ r * deriv (fun x : ℝ ↦ f.evalAt x) r / f.evalAt r = μ := by
  have hrad {x : ℝ} (hx : x ∈ Ioo 0 ρ) : ‖x‖ₑ < f.radius := enorm_lt_of_mem_Ioo hρ hx
  have hpos {x : ℝ} (hx : x ∈ Ioo 0 ρ) : 0 < f.evalAt x :=
    (mul_pos h1 hx.1).trans_le (coeff_one_mul_le hf hx.1.le (hrad hx))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- The function `f x / x ^ μ` is large near both ends of the interval, so it has a minimum.
    set ψ : ℝ → ℝ := fun x ↦ f.evalAt x * x ^ (-μ)
    have hx₀ : ρ / 2 ∈ Ioo 0 ρ := ⟨half_pos hρ0, half_lt_self hρ0⟩
    obtain ⟨a, ⟨ha, ha'⟩, haψ⟩ : ∃ a ∈ Ioo 0 (ρ / 2), ψ (ρ / 2) < ψ a := by
      have h2 := (tendsto_rpow_neg_nhdsGT_zero (y := 1 - μ) (by linarith)).const_mul_atTop h1
      obtain ⟨a, ha, ha'⟩ := ((h2.eventually_gt_atTop (ψ (ρ / 2))).and (Ioo_mem_nhdsGT (half_pos hρ0))).exists
      refine ⟨a, ha', ha.trans_le ?_⟩
      have h3 := coeff_one_mul_le hf ha'.1.le (hrad ⟨ha'.1, ha'.2.trans hx₀.2⟩)
      calc coeff 1 f * a ^ (1 - μ) = coeff 1 f * a * a ^ (-μ) := by
            rw [sub_eq_add_neg, Real.rpow_add ha'.1, Real.rpow_one, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha'.1.le _)
    obtain ⟨b, ⟨hb, hb'⟩, hbψ⟩ : ∃ b ∈ Ioo (ρ / 2) ρ, ψ (ρ / 2) < ψ b := by
      have h2 : Tendsto (fun x : ℝ ↦ f.evalAt x * ρ ^ (-μ)) (𝓝[<] ρ) atTop :=
        h.atTop_mul_const (Real.rpow_pos_of_pos hρ0 _)
      obtain ⟨b, hb, hb'⟩ := ((h2.eventually_gt_atTop (ψ (ρ / 2))).and (Ioo_mem_nhdsLT hx₀.2)).exists
      have hb0 := hx₀.1.trans hb'.1
      refine ⟨b, hb', hb.trans_le (mul_le_mul_of_nonneg_left ?_ (hpos ⟨hb0, hb'.2⟩).le)⟩
      exact Real.rpow_le_rpow_of_nonpos hb0 hb'.2.le (by linarith)
    have hsub {x : ℝ} (hx : x ∈ Icc a b) : x ∈ Ioo 0 ρ := ⟨ha.trans_le hx.1, hx.2.trans_lt hb'⟩
    have hd {x : ℝ} (hx : x ∈ Icc a b) := (hasDerivAt_evalAt (hrad (hsub hx))).mul
      (Real.hasDerivAt_rpow_const (p := -μ) (Or.inl (hsub hx).1.ne'))
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (ha'.trans hb).le)
      (f := ψ) fun x hx ↦ (hd hx).continuousAt.continuousWithinAt
    have h2 : ψ r ≤ ψ (ρ / 2) := hmin ⟨ha'.le, hb.le⟩
    have har : a < r := lt_of_le_of_ne hr.1 fun h ↦ (haψ.trans_le' h2).ne (by rw [h])
    have hrb : r < b := lt_of_le_of_ne hr.2 fun h ↦ (hbψ.trans_le' h2).ne (by rw [h])
    -- At the minimum the derivative vanishes, and this is the equation for the slope.
    have h3 := IsLocalMin.hasDerivAt_eq_zero (hmin.isLocalMin (Icc_mem_nhds har hrb)) (hd hr)
    have hr0 := (hsub hr).1
    refine ⟨r, hsub hr, (div_eq_iff (hpos (hsub hr)).ne').2 ?_⟩
    rw [(hasDerivAt_evalAt (hrad (hsub hr))).deriv]
    have h4 : r ^ (-μ) = r ^ (-μ - 1) * r := by rw [← Real.rpow_add_one hr0.ne', sub_add_cancel]
    rw [h4] at h3
    refine mul_left_cancel₀ (Real.rpow_pos_of_pos hr0 (-μ - 1)).ne' ?_
    linear_combination h3
  · -- Uniqueness follows from the tangent inequality at both points.
    rintro r s ⟨hr, hr'⟩ ⟨hs, hs'⟩
    by_contra hrs
    have h2 := rpow_mul_evalAt_lt hf h1 hμ.ne' hr.1 (hrad hr) hs.1 (hrad hs) (Ne.symm hrs)
      ((div_eq_iff (hpos hr).ne').1 hr')
    have h3 := rpow_mul_evalAt_lt hf h1 hμ.ne' hs.1 (hrad hs) hr.1 (hrad hr) hrs ((div_eq_iff (hpos hs).ne').1 hs')
    have h4 := (mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos (div_pos hr.1 hs.1) μ)).trans h3
    rw [← mul_assoc, ← Real.mul_rpow (div_pos hr.1 hs.1).le (div_pos hs.1 hr.1).le, div_mul_div_cancel₀ hs.1.ne',
      div_self hr.1.ne', Real.one_rpow, one_mul] at h4
    exact h4.false

/-- **A minimum at the slope point.** Let `0 < δ < 1`, and let `r` be the point where the slope `r * f' r / f r` is
`1 / δ`. Then `r` is the only point where the function `f s ^ δ / s` takes its minimum. -/
theorem rpow_div_lt_rpow_div (hf : ∀ n, 0 ≤ coeff n f) (h1 : 0 < coeff 1 f) (hρ : ENNReal.ofReal ρ ≤ f.radius)
    {δ r s : ℝ} (hδ : δ ∈ Ioo 0 1) (hr : r ∈ Ioo 0 ρ) (hs : s ∈ Ioo 0 ρ) (hrs : s ≠ r)
    (h : r * deriv (fun x : ℝ ↦ f.evalAt x) r / f.evalAt r = 1 / δ) : f.evalAt r ^ δ / r < f.evalAt s ^ δ / s := by
  have hrad {x : ℝ} (hx : x ∈ Ioo 0 ρ) : ‖x‖ₑ < f.radius := enorm_lt_of_mem_Ioo hρ hx
  have hpos {x : ℝ} (hx : x ∈ Ioo 0 ρ) : 0 < f.evalAt x :=
    (mul_pos h1 hx.1).trans_le (coeff_one_mul_le hf hx.1.le (hrad hx))
  have hq := div_pos hs.1 hr.1
  have h2 := rpow_mul_evalAt_lt hf h1 (one_lt_one_div hδ.1 hδ.2).ne' hr.1 (hrad hr) hs.1 (hrad hs) hrs
    ((div_eq_iff (hpos hr).ne').1 h)
  have h3 := Real.rpow_lt_rpow (mul_pos (Real.rpow_pos_of_pos hq _) (hpos hr)).le h2 hδ.1
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) (hpos hr).le, ← Real.rpow_mul hq.le, one_div_mul_cancel hδ.1.ne',
    Real.rpow_one] at h3
  rw [lt_div_iff₀ hs.1]
  calc f.evalAt r ^ δ / r * s = s / r * f.evalAt r ^ δ := by ring
    _ < _ := h3

/-- **The maximum over all slopes.** For `0 < δ < 1` let `r δ` be the point where the slope `r * f' r / f r` is `1 / δ`,
and let `Λ δ = f (r δ) ^ δ / r δ`. Then `Λ` takes its maximum at exactly one point `δ₀`. The point `r₀ = r δ₀` is the
solution of `f r₀ = 1`, and the maximum is `1 / r₀`. -/
theorem exists_slope_forall_rpow_div_lt (hf : ∀ n, 0 ≤ coeff n f) (h0 : constantCoeff f = 0) (h1 : 0 < coeff 1 f)
    {k : ℕ} (hk : 2 ≤ k) (hfk : 0 < coeff k f) (hρ : ENNReal.ofReal ρ ≤ f.radius) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 ρ)
    (h : f.evalAt r₀ = 1) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, r₀ * deriv (fun x : ℝ ↦ f.evalAt x) r₀ / f.evalAt r₀ = 1 / δ₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, δ ≠ δ₀ → ∀ r ∈ Ioo 0 ρ,
        r * deriv (fun x : ℝ ↦ f.evalAt x) r / f.evalAt r = 1 / δ → f.evalAt r ^ δ / r < 1 / r₀ := by
  have hrad := enorm_lt_of_mem_Ioo hρ hr₀
  -- The slope at `r₀` is greater than `1`, because of the term of degree `k`.
  have h2 : 1 < r₀ * deriv (fun x : ℝ ↦ f.evalAt x) r₀ := by
    rw [← h]
    refine hasSum_lt (i := k) (fun n ↦ ?_) ?_ (hasSum_evalAt hrad) (hasSum_mul_deriv hrad)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [h0]
      · exact le_mul_of_one_le_left (mul_nonneg (hf n) (pow_nonneg hr₀.1.le n)) (by exact_mod_cast hn)
    · exact lt_mul_of_one_lt_left (mul_pos hfk (pow_pos hr₀.1 k)) (by exact_mod_cast hk)
  have h3 := zero_lt_one.trans h2
  refine ⟨(r₀ * deriv (fun x : ℝ ↦ f.evalAt x) r₀)⁻¹, ⟨inv_pos.2 h3, inv_lt_one_of_one_lt₀ h2⟩, by simp [h], ?_⟩
  intro δ hδ hne r hr hr'
  have hrs : r₀ ≠ r := by
    rintro rfl
    rw [h, div_one, one_div] at hr'
    exact hne (by rw [hr', inv_inv])
  simpa [h] using rpow_div_lt_rpow_div hf h1 hρ hδ hr hr₀ hrs hr'

end Slope

end Functoriality
