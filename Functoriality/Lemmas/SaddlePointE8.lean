/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PrimeToThreeE8
import Functoriality.Lemmas.PositivePowerSeries
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Evaluation

/-!
# Saddle points of the series `D / (1 - D)` of type `E₈`

Let `F` be the series with the coefficients `h n`, let `D = X * F' / F`, and let `ρ` be the solution of `D ρ = 1` as in
`Functoriality/Lemmas/PrimeToThreeE8.lean`. This file studies the series `T = D / (1 - D)`, which is called
`Functoriality.E8.renewalSeries`.

* `Functoriality.E8.coeff_renewalSeries_pos`: the coefficients of `T` of positive degree are positive. In terms of `F`
  the series `T` is the quotient of `X * F'` by `1 - ∑ (n - 1) * h n * X ^ n`, where the sum is over `n ≥ 2`
  (`Functoriality.E8.renewalSeries_mul_mk`).
* `Functoriality.E8.evalAt_renewalSeries` and `Functoriality.E8.tendsto_renewalSeries`: the series `T` converges in the
  disc `‖z‖ < ρ` to `D z / (1 - D z)`, and it tends to infinity at `ρ`.
* `Functoriality.E8.existsUnique_saddlePoint`: for each `δ` between `0` and `1` there is exactly one `r` between `0` and
  `ρ` with `r * T' r / T r = 1 / δ`. It is called `Functoriality.E8.saddlePoint δ`.
* `Functoriality.E8.lt_saddleRate`: for `0 < δ < 1` and `r` as above, the number `Λ δ = T r ^ δ / r`, which is called
  `Functoriality.E8.saddleRate δ`, is greater than `248`.
* `Functoriality.E8.exists_forall_saddleRate_lt`: the function `Λ` takes its maximum at exactly one `δ`. The maximum is
  `1 / r*`, where `r*` is the solution of `T r* = 1`, called `Functoriality.E8.unitPoint`.
* `Functoriality.E8.lt_inv_unitPoint`: we have `1 / r* > 496`; numerically `1 / r*` is about `525`. By
  `Functoriality.E8.hasSum_unitPoint` the equation for `r*` is `∑ (2 * n - 1) * h n * r* ^ n = 1`, where the sum is over
  `n ≥ 1`.

These statements are used for Theorem 42.11.

*Proof.* The statements about slopes and maxima hold for all power series with nonnegative coefficients that tend to
infinity at the end of an interval, see `Functoriality/Lemmas/PositivePowerSeries.lean`. For the bound `Λ δ > 248` we
use `T x > 248 * x`. If `T x ≤ 1`, then `T x ^ δ / x ≥ T x / x > 248`. If `T x ≥ 1`, then
`T x ^ δ / x ≥ 1 / x > 1 / ρ > 248`. The equation `T r* = 1` means `D r* = 1 / 2`, and `D x > 248 * x` gives
`1 / r* > 496`.
-/

@[expose] public section

open Filter PowerSeries Set
open scoped Topology

namespace Functoriality.E8

/-! ### The series `T` -/

/-- **The series `T = D / (1 - D)`**, where `D = X * F' / F` is the logarithmic derivative
`Functoriality.E8.primeToThreeLogDeriv`. -/
noncomputable def renewalSeries : ℤ⟦X⟧ := primeToThreeLogDeriv * invOfUnit (1 - primeToThreeLogDeriv) 1

/-- The defining property of the series `T`. -/
theorem renewalSeries_mul_one_sub : renewalSeries * (1 - primeToThreeLogDeriv) = primeToThreeLogDeriv := by
  rw [renewalSeries, mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by simp), mul_one]

/-- The constant term of `T` is `0`. -/
@[simp] theorem constantCoeff_renewalSeries : constantCoeff renewalSeries = 0 := by
  simp [renewalSeries]

/-- **The coefficients of positive degree of `T` are positive.** -/
theorem coeff_renewalSeries_pos {n : ℕ} (hn : n ≠ 0) : 0 < coeff n renewalSeries := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rw [coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq renewalSeries_mul_one_sub]
  refine add_pos_of_pos_of_nonneg (coeff_primeToThreeLogDeriv_pos hn) (Finset.sum_nonneg fun p hp ↦ ?_)
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.eq_zero_or_pos p.2 with h2 | h2
  · simp [h2]
  rcases eq_or_ne p.1 0 with h1 | h1
  · simp [h1]
  · exact (mul_pos (ih p.1 (by omega) h1) (coeff_primeToThreeLogDeriv_pos h2.ne')).le

/-- The coefficient of degree `1` of `T`. -/
theorem coeff_one_renewalSeries : coeff 1 renewalSeries = 248 := by
  rw [coeff_eq_add_sum_antidiagonal_of_mul_one_sub_eq renewalSeries_mul_one_sub]
  simp [Finset.Nat.antidiagonal_succ, coeff_one_primeToThreeLogDeriv]

/-- **The series `T` in terms of the coefficients of `F`**: it is `X * F' / (1 - ∑ (n - 1) * h n * X ^ n)`, where the
sum is over `n ≥ 2`. The denominator is written as the series with the coefficients `(1 - n) * h n` for all `n`. -/
theorem renewalSeries_mul_mk :
    renewalSeries * mk (fun n ↦ (1 - n) * coeff n primeToThreeSeries) = X * d⁄dX primeToThreeSeries := by
  rw [← primeToThreeSeries_mul_one_sub, mul_left_comm, renewalSeries_mul_one_sub, X_mul_derivative_primeToThreeSeries]

/-- The image of `T` in the ring of power series with real coefficients. -/
private noncomputable abbrev realSeries : ℝ⟦X⟧ := PowerSeries.map (Int.castRingHom ℝ) renewalSeries

/-- The coefficients of the real series are not negative. -/
private theorem coeff_realSeries_nonneg (n : ℕ) : 0 ≤ coeff n realSeries := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simpa using (coeff_renewalSeries_pos hn).le

/-- The coefficient of degree `1` of the real series. -/
private theorem coeff_one_realSeries : coeff 1 realSeries = 248 := by
  simp [coeff_one_renewalSeries]

/-- The real series has the same values as `T`. -/
private theorem evalAt_realSeries (x : ℝ) : realSeries.evalAt x = renewalSeries.evalAt x := by
  simp [evalAt_def, Algebra.smul_def]

/-! ### Convergence -/

/-- The function `D` is smaller than `1` before the point `ρ`. -/
private theorem evalAt_primeToThreeLogDeriv_lt_one {x : ℝ} (hx : 0 ≤ x) (hx' : x < criticalPoint) :
    primeToThreeLogDeriv.evalAt x < 1 := by
  rw [← evalAt_criticalPoint]
  exact strictMonoOn_evalAt_primeToThreeLogDeriv ⟨hx, hx'.trans criticalPoint_lt⟩
    ⟨criticalPoint_pos.le, criticalPoint_lt⟩ hx'

/-- The series `T` converges to `D z / (1 - D z)` in the disc `‖z‖ < ρ`. -/
private theorem hasSum_renewalSeries {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < criticalPoint) :
    HasSum (fun n ↦ coeff n renewalSeries • z ^ n)
      (primeToThreeLogDeriv.evalAt z / (1 - primeToThreeLogDeriv.evalAt z)) := by
  have h1 : ‖(‖z‖ : ℝ)‖ₑ < primeToThreeLogDeriv.radius := by
    refine lt_of_lt_of_le ?_ le_radius_primeToThreeLogDeriv
    rw [Real.eNorm_of_nonneg (norm_nonneg z)]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 growthRate_pos)).2 (hz.trans criticalPoint_lt)
  have h2 : HasSum (fun n ↦ ‖coeff n primeToThreeLogDeriv‖ * ‖z‖ ^ n) (primeToThreeLogDeriv.evalAt ‖z‖) := by
    refine (hasSum_evalAt_of_lt_radius h1).congr_fun fun n ↦ ?_
    rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast coeff_primeToThreeLogDeriv_nonneg n)]
    simp
  exact hasSum_coeff_smul_pow_of_mul_one_sub_eq renewalSeries_mul_one_sub h2.summable h2.summable
    (h2.tsum_eq.trans_lt (evalAt_primeToThreeLogDeriv_lt_one (norm_nonneg z) hz)) le_rfl

/-- **The function `T` is `D z / (1 - D z)`** in the disc `‖z‖ < ρ`. -/
theorem evalAt_renewalSeries {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < criticalPoint) :
    renewalSeries.evalAt z = primeToThreeLogDeriv.evalAt z / (1 - primeToThreeLogDeriv.evalAt z) := by
  rw [evalAt_def, (hasSum_renewalSeries hz).tsum_eq]

/-- **The series `T` converges in the disc `‖z‖ < ρ`.** -/
theorem le_radius_renewalSeries : ENNReal.ofReal criticalPoint ≤ renewalSeries.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have h : ‖(r : ℝ)‖ < criticalPoint := by
    rw [Real.norm_of_nonneg r.coe_nonneg]
    exact (ENNReal.ofReal_lt_ofReal_iff criticalPoint_pos).1 (by simpa using hr)
  simpa using le_radius_of_summable (hasSum_renewalSeries h).summable

/-- The real series converges in the disc `‖z‖ < ρ`. -/
private theorem le_radius_realSeries : ENNReal.ofReal criticalPoint ≤ realSeries.radius :=
  le_radius_renewalSeries.trans_eq (radius_map (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x).symm

/-- The function `T` at a real point between `0` and `ρ`. -/
private theorem evalAt_renewalSeries_real {x : ℝ} (hx : x ∈ Ioo 0 criticalPoint) :
    renewalSeries.evalAt x = primeToThreeLogDeriv.evalAt x / (1 - primeToThreeLogDeriv.evalAt x) :=
  evalAt_renewalSeries (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)

/-- **The value of `T` at a point `x` between `0` and `ρ` is greater than `248 * x`.** -/
theorem mul_lt_evalAt_renewalSeries {x : ℝ} (hx : x ∈ Ioo 0 criticalPoint) : 248 * x < renewalSeries.evalAt x := by
  have h1 := mul_lt_evalAt_primeToThreeLogDeriv hx.1 (hx.2.trans criticalPoint_lt)
  have h2 := evalAt_primeToThreeLogDeriv_lt_one hx.1.le hx.2
  have h3 : 0 < 248 * x := mul_pos (by norm_num) hx.1
  rw [evalAt_renewalSeries_real hx, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **The function `T` tends to infinity at the point `ρ`.** -/
theorem tendsto_renewalSeries :
    Tendsto (fun x : ℝ ↦ renewalSeries.evalAt x) (𝓝[<] criticalPoint) atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ primeToThreeLogDeriv.evalAt x) (𝓝[<] criticalPoint) (𝓝 1) := by
    rw [← evalAt_criticalPoint]
    have h2 := (deriv_evalAt_primeToThreeLogDeriv_pos criticalPoint_pos criticalPoint_lt).ne'
    exact (differentiableAt_of_deriv_ne_zero h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[<] criticalPoint, x ∈ Ioo 0 criticalPoint := Ioo_mem_nhdsLT criticalPoint_pos
  have h3 : Tendsto (fun x : ℝ ↦ 1 - primeToThreeLogDeriv.evalAt x) (𝓝[<] criticalPoint) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.const_sub 1, h2.mono fun x hx ↦ ?_⟩
    exact sub_pos.2 (evalAt_primeToThreeLogDeriv_lt_one hx.1.le hx.2)
  exact (h1.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h3)).congr' (h2.mono fun x hx ↦
    ((evalAt_renewalSeries_real hx).trans (div_eq_mul_inv _ _)).symm)

/-! ### The saddle points -/

/-- **The saddle point equation.** For each `δ` between `0` and `1` there is exactly one `r` between `0` and `ρ` with
`r * T' r / T r = 1 / δ`. -/
theorem existsUnique_saddlePoint {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    ∃! r, r ∈ Ioo 0 criticalPoint ∧
      r * deriv (fun x : ℝ ↦ renewalSeries.evalAt x) r / renewalSeries.evalAt r = 1 / δ := by
  simpa only [evalAt_realSeries] using existsUnique_slope coeff_realSeries_nonneg
    (by rw [coeff_one_realSeries]; norm_num) criticalPoint_pos le_radius_realSeries
    (by simpa only [evalAt_realSeries] using tendsto_renewalSeries) (one_lt_one_div hδ.1 hδ.2)

/-- **The saddle point `r δ`** for `0 < δ < 1`: the solution of `r * T' r / T r = 1 / δ` between `0` and `ρ`. For other
numbers `δ` we put `r δ = 0`. -/
noncomputable def saddlePoint (δ : ℝ) : ℝ :=
  if h : δ ∈ Ioo 0 1 then (existsUnique_saddlePoint h).choose else 0

/-- The saddle point is between `0` and `ρ`. -/
theorem saddlePoint_mem {δ : ℝ} (hδ : δ ∈ Ioo 0 1) : saddlePoint δ ∈ Ioo 0 criticalPoint := by
  rw [saddlePoint, dite_eq_left hδ]
  exact (existsUnique_saddlePoint hδ).choose_spec.1.1

/-- **The equation for the saddle point.** -/
theorem saddlePoint_spec {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    saddlePoint δ * deriv (fun x : ℝ ↦ renewalSeries.evalAt x) (saddlePoint δ) / renewalSeries.evalAt (saddlePoint δ) =
      1 / δ := by
  rw [saddlePoint, dite_eq_left hδ]
  exact (existsUnique_saddlePoint hδ).choose_spec.1.2

/-- **The function `Λ δ = T (r δ) ^ δ / r δ`** for `0 < δ < 1`, where `r δ` is the saddle point. -/
noncomputable def saddleRate (δ : ℝ) : ℝ := renewalSeries.evalAt (saddlePoint δ) ^ δ / saddlePoint δ

/-- **The bound `T x ^ δ / x > 248`** holds for all points `x` between `0` and `ρ` and all `δ` between `0` and `1`. -/
theorem lt_evalAt_renewalSeries_rpow_div {δ x : ℝ} (hδ : δ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 criticalPoint) :
    248 < renewalSeries.evalAt x ^ δ / x := by
  have h1 := mul_lt_evalAt_renewalSeries hx
  have h2 : 0 < renewalSeries.evalAt x := (mul_pos (by norm_num) hx.1).trans h1
  rw [lt_div_iff₀ hx.1]
  rcases le_total (renewalSeries.evalAt x) 1 with h | h
  · refine h1.trans_le ?_
    simpa using Real.rpow_le_rpow_of_exponent_ge h2 h hδ.2.le
  · have h3 := lt_inv_criticalPoint
    rw [lt_inv_comm₀ (by norm_num) criticalPoint_pos, ← one_div, lt_div_iff₀ (by norm_num)] at h3
    have h4 := Real.one_le_rpow h hδ.1.le
    linarith [hx.2]

/-- **The bound `Λ δ > 248`** for all `δ` between `0` and `1`. -/
theorem lt_saddleRate {δ : ℝ} (hδ : δ ∈ Ioo 0 1) : 248 < saddleRate δ :=
  lt_evalAt_renewalSeries_rpow_div hδ (saddlePoint_mem hδ)

/-- **The saddle point is a minimum**: `Λ δ` is the smallest value of `T x ^ δ / x` for `x` between `0` and `ρ`, and
this value is taken only at the saddle point. -/
theorem saddleRate_lt {δ x : ℝ} (hδ : δ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 criticalPoint) (h : x ≠ saddlePoint δ) :
    saddleRate δ < renewalSeries.evalAt x ^ δ / x := by
  simpa only [evalAt_realSeries, saddleRate] using rpow_div_lt_rpow_div coeff_realSeries_nonneg
    (by rw [coeff_one_realSeries]; norm_num) le_radius_realSeries hδ (saddlePoint_mem hδ) hx h
    (by simpa only [evalAt_realSeries] using saddlePoint_spec hδ)

/-! ### The maximum -/

/-- The function `T` is strictly increasing on the real interval from `0` to `ρ`. -/
theorem strictMonoOn_evalAt_renewalSeries :
    StrictMonoOn (fun x : ℝ ↦ renewalSeries.evalAt x) (Ico 0 criticalPoint) := by
  intro x hx y hy hxy
  have h : ‖y‖ₑ < realSeries.radius := by
    refine lt_of_lt_of_le ?_ le_radius_realSeries
    rw [Real.eNorm_of_nonneg hy.1]
    exact (ENNReal.ofReal_lt_ofReal_iff criticalPoint_pos).2 hy.2
  simpa only [evalAt_realSeries] using evalAt_lt_evalAt coeff_realSeries_nonneg one_ne_zero
    (by rw [coeff_one_realSeries]; norm_num) hx.1 hxy h

/-- **The equation `T r = 1`** has exactly one solution between `0` and `ρ`. -/
theorem existsUnique_evalAt_renewalSeries_eq_one :
    ∃! r : ℝ, r ∈ Ioo 0 criticalPoint ∧ renewalSeries.evalAt r = 1 := by
  obtain ⟨y, hy1, hy⟩ := ((tendsto_renewalSeries.eventually_gt_atTop 1).and (Ioo_mem_nhdsLT criticalPoint_pos)).exists
  have h : ‖y‖ₑ < realSeries.radius := by
    refine lt_of_lt_of_le ?_ le_radius_realSeries
    rw [Real.eNorm_of_nonneg hy.1.le]
    exact (ENNReal.ofReal_lt_ofReal_iff criticalPoint_pos).2 hy.2
  obtain ⟨r, hr, hr1⟩ := exists_evalAt_eq (f := realSeries) (c := 1) (by simp) hy.1 h (by rwa [evalAt_realSeries])
  rw [evalAt_realSeries] at hr1
  refine ⟨r, ⟨⟨hr.1, hr.2.trans hy.2⟩, hr1⟩, fun x ⟨hx, hx1⟩ ↦ ?_⟩
  exact strictMonoOn_evalAt_renewalSeries.injOn (Ioo_subset_Ico_self hx) ⟨hr.1.le, hr.2.trans hy.2⟩
    (hx1.trans hr1.symm)

/-- **The point `r*`** between `0` and `ρ` with `T r* = 1`. -/
noncomputable def unitPoint : ℝ := existsUnique_evalAt_renewalSeries_eq_one.choose

/-- The point `r*` is between `0` and `ρ`. -/
theorem unitPoint_mem : unitPoint ∈ Ioo 0 criticalPoint :=
  existsUnique_evalAt_renewalSeries_eq_one.choose_spec.1.1

/-- **The equation for `r*`.** -/
theorem evalAt_unitPoint : renewalSeries.evalAt unitPoint = 1 :=
  existsUnique_evalAt_renewalSeries_eq_one.choose_spec.1.2

/-- The equation `T r* = 1` in the form `D r* = 1 / 2`. -/
theorem evalAt_primeToThreeLogDeriv_unitPoint : primeToThreeLogDeriv.evalAt unitPoint = 1 / 2 := by
  have h1 := evalAt_primeToThreeLogDeriv_lt_one unitPoint_mem.1.le unitPoint_mem.2
  have h2 := evalAt_renewalSeries_real unitPoint_mem
  rw [evalAt_unitPoint, eq_div_iff (by linarith)] at h2
  linarith

/-- **The equation for `r*` in terms of the coefficients `h n` of `F`**: the sum of the numbers
`(2 * n - 1) * h n * r* ^ n` over all `n ≥ 1` is `1`. Here `n` is replaced by `n + 1`. -/
theorem hasSum_unitPoint :
    HasSum (fun n : ℕ ↦ ((2 * n + 1 : ℕ) * coeff (n + 1) primeToThreeSeries : ℝ) * unitPoint ^ (n + 1)) 1 := by
  have h1 := unitPoint_mem.2.trans criticalPoint_lt
  have h2 := ((hasSum_mul_coeff_primeToThreeSeries unitPoint_mem.1.le h1).mul_left 2).sub
    (hasSum_primeToThreeSeries unitPoint_mem.1.le h1)
  rw [evalAt_primeToThreeLogDeriv_unitPoint, mul_one_div, mul_div_cancel₀ _ two_ne_zero, sub_self] at h2
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  simp only [Finset.sum_range_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_primeToThreeSeries] at h3
  norm_num at h3
  refine h3.congr_fun fun n ↦ ?_
  push_cast
  ring

/-- **The bound `1 / r* > 496`.** -/
theorem lt_inv_unitPoint : 496 < unitPoint⁻¹ := by
  have h1 := mul_lt_evalAt_primeToThreeLogDeriv unitPoint_mem.1 (unitPoint_mem.2.trans criticalPoint_lt)
  rw [evalAt_primeToThreeLogDeriv_unitPoint] at h1
  rw [lt_inv_comm₀ (by norm_num) unitPoint_mem.1, ← one_div, lt_div_iff₀ (by norm_num)]
  linarith

/-- **The maximum of the function `Λ`.** There is exactly one `δ₀` between `0` and `1` where `Λ` takes its maximum. The
saddle point of `δ₀` is the point `r*` with `T r* = 1`, and the maximum is `1 / r*`. -/
theorem exists_forall_saddleRate_lt :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, saddlePoint δ₀ = unitPoint ∧ saddleRate δ₀ = unitPoint⁻¹ ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, δ ≠ δ₀ → saddleRate δ < unitPoint⁻¹ := by
  obtain ⟨δ₀, hδ₀, h1, h2⟩ := exists_slope_forall_rpow_div_lt coeff_realSeries_nonneg (by simp)
    (by rw [coeff_one_realSeries]; norm_num) le_rfl (by simpa using coeff_renewalSeries_pos two_ne_zero)
    le_radius_realSeries unitPoint_mem (by rw [evalAt_realSeries, evalAt_unitPoint])
  simp only [evalAt_realSeries] at h1 h2
  have h3 : saddlePoint δ₀ = unitPoint :=
    (existsUnique_saddlePoint hδ₀).unique ⟨saddlePoint_mem hδ₀, saddlePoint_spec hδ₀⟩ ⟨unitPoint_mem, h1⟩
  refine ⟨δ₀, hδ₀, h3, by simp [saddleRate, h3, evalAt_unitPoint], fun δ hδ hne ↦ ?_⟩
  rw [← one_div]
  exact h2 δ hδ hne _ (saddlePoint_mem hδ) (saddlePoint_spec hδ)

end Functoriality.E8
