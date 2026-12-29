/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.EulerProductE8
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Functoriality.Lemmas.PositivePowerSeries
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
import TauCeti.RingTheory.PowerSeries.OpenDisc.Primitive

/-!
# The part of the Euler product in the degrees prime to three

The series `A = 1 / ∑ d a * (-X) ^ a` of type `E₈` is an Euler product with exponents `l d`, see
`Functoriality/Lemmas/EulerProductE8.lean`. Let `F` be the product of its factors of the degrees `d` that are not
divisible by `3`, let `h n` be the coefficients of `F`, and let `D = X * F' / F`. Let `R` be the reciprocal radius of
convergence of `A`.

* `Functoriality.E8.primeToThreeSeries` is `F`, and `Functoriality.E8.primeToThreeLogDeriv` is `D`. The coefficient of
  degree `n` of `D` is the one of degree `n'` of `X * A' / A`, where `n'` is the largest divisor of `n` that is prime to
  `3` (`Functoriality.E8.coeff_primeToThreeLogDeriv`). So the coefficients of `D` of positive degree and the numbers
  `h n` are positive.
* `Functoriality.E8.le_radius_primeToThreeSeries`, `Functoriality.E8.evalAt_primeToThreeSeries_ne_zero` and
  `Functoriality.E8.evalAt_primeToThreeLogDeriv`: in the disc `‖z‖ < 1 / R` the series `F` converges and has no zero,
  and `D z = z * F' z / F z`.
* `Functoriality.E8.existsUnique_evalAt_primeToThreeLogDeriv_eq_one`: there is exactly one `ρ` between `0` and `1 / R`
  with `D ρ = 1`. It is called `Functoriality.E8.criticalPoint`, and `1 / ρ > 248` by
  `Functoriality.E8.lt_inv_criticalPoint`; numerically `1 / ρ` is about `276.9`.
* `Functoriality.E8.eq_criticalPoint` and `Functoriality.E8.deriv_criticalPoint_ne_zero`: the point `ρ` is the only
  complex solution of `D z = 1` in the disc `‖z‖ ≤ ρ`, and it is a simple solution.
* `Functoriality.E8.hasSum_criticalPoint`: the equation `D ρ = 1` in the form `∑ (n - 1) * h n * ρ ^ n = 1`, where the
  sum is over `n ≥ 2`.

These statements are used for Theorem 42.10. The series `F` and the number `ρ` occur also in Theorems 42.3 and 42.11;
see `Functoriality/Lemmas/WindowRootE8.lean` and `Functoriality/Lemmas/SaddlePointE8.lean`.

*Proof.* All statements about `F` are derived from the differential equation `X * F' = F * D`, where the coefficients of
`D` are known. The series `1 / F` is a solution of a similar equation, so it converges in the same disc. The equation
`D ρ = 1` has a solution between `0` and `1 / 248`, because `D x > 248 * x`, and `248 > R`.
-/

@[expose] public section

open Filter PowerSeries Set
open scoped PowerSeries.WithPiTopology Topology

namespace Functoriality.E8

/-! ### The series and its logarithmic derivative -/

/-- **The series `F`**: the factors of the Euler product with signs of `1 / ∑ d a * (-X) ^ a` whose degree is not
divisible by `3`. -/
noncomputable def primeToThreeSeries : ℤ⟦X⟧ :=
  ∏' d : {d : ℕ+ // ¬ 3 ∣ (d : ℕ)}, superEulerFactor d (dualLieDim (d : ℕ+))

/-- The Euler product for `F` over all degrees, where the exponents of the multiples of `3` are replaced by `0`. -/
private theorem hasProd_ite :
    HasProd (fun d : ℕ+ ↦ superEulerFactor d (if ¬ 3 ∣ (d : ℕ) then dualLieDim d else 0)) primeToThreeSeries := by
  obtain ⟨f, hf⟩ := multipliable_superEulerFactor fun d ↦ if ¬ 3 ∣ d then dualLieDim d else 0
  have h := (hasProd_subtype_superEulerFactor_iff (l := dualLieDim) (fun d ↦ ¬ 3 ∣ d)).2 hf
  rwa [primeToThreeSeries, h.tprod_eq]

/-- **The product formula** for the series `F`. -/
theorem hasProd_primeToThreeSeries :
    HasProd (fun d : {d : ℕ+ // ¬ 3 ∣ (d : ℕ)} ↦ superEulerFactor d (dualLieDim (d : ℕ+))) primeToThreeSeries :=
  (hasProd_subtype_superEulerFactor_iff (l := dualLieDim) (fun d ↦ ¬ 3 ∣ d)).2 hasProd_ite

/-- The constant term of `F` is `1`. -/
@[simp] theorem constantCoeff_primeToThreeSeries : constantCoeff primeToThreeSeries = 1 :=
  constantCoeff_of_hasProd_superEulerFactor (l := fun d ↦ if ¬ 3 ∣ d then dualLieDim d else 0) hasProd_ite

/-- **The logarithmic derivative** `D = X * F' / F` of the series `F`. -/
noncomputable def primeToThreeLogDeriv : ℤ⟦X⟧ := X * d⁄dX primeToThreeSeries * invOfUnit primeToThreeSeries 1

/-- The defining property of the logarithmic derivative `D`. -/
theorem X_mul_derivative_primeToThreeSeries :
    X * d⁄dX primeToThreeSeries = primeToThreeSeries * primeToThreeLogDeriv := by
  rw [primeToThreeLogDeriv, mul_left_comm, mul_invOfUnit _ _ (by simp), mul_one]

/-- **The coefficients of `D`**: the coefficient of degree `n ≥ 1` is the coefficient of degree `n'` of the logarithmic
derivative of the full series `1 / ∑ d a * (-X) ^ a`, where `n'` is the largest divisor of `n` that is prime to `3`. For
`n = 0` both sides are `0`. -/
theorem coeff_primeToThreeLogDeriv (n : ℕ) : coeff n primeToThreeLogDeriv = dualPowerSum (ordCompl[3] n) := by
  have h0 : primeToThreeSeries ≠ 0 := fun h ↦ by simpa [h] using constantCoeff_primeToThreeSeries
  have h1 := mul_left_cancel₀ h0 (X_mul_derivative_primeToThreeSeries.symm.trans
    (X_mul_derivative_eq_mul_of_hasProd_superEulerFactor (l := fun d ↦ if ¬ 3 ∣ d then dualLieDim d else 0)
      hasProd_ite))
  rw [h1, coeff_mk, dualPowerSum_eq_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h2 : (ordCompl[3] n).divisors = {d ∈ n.divisors | ¬ 3 ∣ d} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    refine ⟨fun ⟨h, _⟩ ↦ ⟨⟨h.trans (Nat.ordCompl_dvd n 3), hn⟩, fun h3 ↦ ?_⟩, fun ⟨⟨h, _⟩, h3⟩ ↦
      ⟨?_, (Nat.ordCompl_pos 3 hn).ne'⟩⟩
    · exact Nat.not_dvd_ordCompl Nat.prime_three hn (h3.trans h)
    · refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right (n.factorization 3) ?_)
        ((Nat.ordProj_mul_ordCompl_eq_self n 3).symm ▸ h)
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
  have h4 (d : ℕ) : (-1 : ℤ) ^ (n + d) = (-1) ^ (ordCompl[3] n + d) := by
    have h5 : (-1 : ℤ) ^ n = (-1) ^ (ordCompl[3] n) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 3, pow_mul, (Odd.pow (by decide : Odd 3)).neg_one_pow]
    rw [pow_add, pow_add, h5]
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp [h4]

/-- The logarithmic derivative `D` has constant term `0`. -/
@[simp] theorem constantCoeff_primeToThreeLogDeriv : constantCoeff primeToThreeLogDeriv = 0 := by
  simp [primeToThreeLogDeriv, mul_assoc]

/-- The coefficient of degree `1` of `D`. -/
theorem coeff_one_primeToThreeLogDeriv : coeff 1 primeToThreeLogDeriv = 248 := by
  simp [coeff_primeToThreeLogDeriv, dualPowerSum_one]

/-- The coefficient of degree `2` of `D`. -/
theorem coeff_two_primeToThreeLogDeriv : coeff 2 primeToThreeLogDeriv = 7504 := by
  rw [coeff_primeToThreeLogDeriv, Nat.factorization_eq_zero_of_not_dvd (by decide), pow_zero, Nat.div_one,
    dualPowerSum_two]

/-- The coefficient of degree `3` of `D`. -/
theorem coeff_three_primeToThreeLogDeriv : coeff 3 primeToThreeLogDeriv = 248 := by
  rw [coeff_primeToThreeLogDeriv, Nat.Prime.factorization_self Nat.prime_three, pow_one, Nat.div_self three_pos,
    dualPowerSum_one]

/-- The coefficients of positive degree of `D` are positive. -/
theorem coeff_primeToThreeLogDeriv_pos {n : ℕ} (hn : n ≠ 0) : 0 < coeff n primeToThreeLogDeriv := by
  rw [coeff_primeToThreeLogDeriv]
  exact dualPowerSum_pos (Nat.ordCompl_pos 3 hn).ne'

/-- The coefficients of `D` are not negative. -/
theorem coeff_primeToThreeLogDeriv_nonneg (n : ℕ) : 0 ≤ coeff n primeToThreeLogDeriv := by
  rw [coeff_primeToThreeLogDeriv]
  exact dualPowerSum_nonneg _

/-- **The coefficients `h n` of the series `F` are positive.** -/
theorem coeff_primeToThreeSeries_pos (n : ℕ) : 0 < coeff n primeToThreeSeries :=
  coeff_pos_of_X_mul_derivative_eq_mul (by simp) (fun _ hn ↦ coeff_primeToThreeLogDeriv_pos hn)
    X_mul_derivative_primeToThreeSeries n

/-- The coefficient of degree `1` of `F`. -/
theorem coeff_one_primeToThreeSeries : coeff 1 primeToThreeSeries = 248 := by
  have h := congrArg (coeff 1) X_mul_derivative_primeToThreeSeries
  rw [coeff_X_mul_derivative] at h
  simpa [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_primeToThreeLogDeriv] using h

/-- The coefficient of degree `2` of `F`. -/
theorem coeff_two_primeToThreeSeries : coeff 2 primeToThreeSeries = 34504 := by
  have h := congrArg (coeff 2) X_mul_derivative_primeToThreeSeries
  rw [coeff_X_mul_derivative] at h
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_primeToThreeLogDeriv, coeff_two_primeToThreeLogDeriv,
    coeff_one_primeToThreeSeries] at h
  linarith

/-- The coefficient of degree `3` of `F`. -/
theorem coeff_three_primeToThreeSeries : coeff 3 primeToThreeSeries = 3472744 := by
  have h := congrArg (coeff 3) X_mul_derivative_primeToThreeSeries
  rw [coeff_X_mul_derivative] at h
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_one_primeToThreeLogDeriv, coeff_two_primeToThreeLogDeriv,
    coeff_three_primeToThreeLogDeriv, coeff_one_primeToThreeSeries, coeff_two_primeToThreeSeries] at h
  linarith

/-- The series `F * (1 - D) = F - X * F'` in terms of the coefficients of `F`. -/
theorem primeToThreeSeries_mul_one_sub :
    primeToThreeSeries * (1 - primeToThreeLogDeriv) = mk fun n ↦ (1 - n) * coeff n primeToThreeSeries := by
  rw [mul_sub, mul_one, ← X_mul_derivative_primeToThreeSeries]
  ext n
  rw [map_sub, coeff_X_mul_derivative, coeff_mk, sub_mul, one_mul]

/-! ### Convergence -/

/-- **The series `D` converges in the disc `‖z‖ < 1 / R`.** -/
theorem le_radius_primeToThreeLogDeriv : ENNReal.ofReal growthRate⁻¹ ≤ primeToThreeLogDeriv.radius := by
  have hR : 1 ≤ growthRate := by linarith [lt_growthRate]
  rw [ENNReal.ofReal_inv_of_pos growthRate_pos]
  refine inv_le_radius_of_norm_coeff_le_mul_pow (B := 248) fun n ↦ ?_
  rw [Real.coe_toNNReal _ growthRate_pos.le, Int.norm_eq_abs, coeff_primeToThreeLogDeriv,
    abs_of_nonneg (by exact_mod_cast dualPowerSum_nonneg _)]
  have hle : ordCompl[3] n ≤ n := Nat.div_le_self _ _
  generalize ordCompl[3] n = m at hle
  rcases m with _ | m
  · simpa using pow_nonneg growthRate_pos.le n
  · exact (dualPowerSum_succ_le m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by norm_num))

/-- **The series `F` converges in the disc `‖z‖ < 1 / R`.** -/
theorem le_radius_primeToThreeSeries : ENNReal.ofReal growthRate⁻¹ ≤ primeToThreeSeries.radius := by
  refine le_radius_primeToThreeLogDeriv.trans ?_
  rw [← radius_map (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x,
    ← radius_map (f := primeToThreeSeries) (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x]
  refine radius_le_radius_of_X_mul_derivative_eq_mul ?_
  rw [← map_mul, ← X_mul_derivative_primeToThreeSeries, map_mul, map_X, derivative_map]

/-- The disc `‖z‖ < 1 / R`, in terms of extended norms. -/
private theorem enorm_lt_ofReal {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < growthRate⁻¹) :
    ‖z‖ₑ < ENNReal.ofReal growthRate⁻¹ := by
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 growthRate_pos)).2 hz

/-- **The series `F` has no zero in the disc `‖z‖ < 1 / R`.** -/
theorem evalAt_primeToThreeSeries_ne_zero {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < growthRate⁻¹) :
    primeToThreeSeries.evalAt z ≠ 0 := by
  -- The inverse series `G` is a solution of `X * G' = -G * D`, so it converges in the same disc.
  have h1 : primeToThreeSeries * invOfUnit primeToThreeSeries 1 = 1 := mul_invOfUnit _ _ (by simp)
  have h2 : X * d⁄dX (invOfUnit primeToThreeSeries 1) = invOfUnit primeToThreeSeries 1 * -primeToThreeLogDeriv := by
    have h3 := X_mul_derivative_mul primeToThreeSeries (invOfUnit primeToThreeSeries 1)
    rw [h1, Derivation.map_one_eq_zero, mul_zero, X_mul_derivative_primeToThreeSeries] at h3
    linear_combination -invOfUnit primeToThreeSeries 1 * h3 -
      (X * d⁄dX (invOfUnit primeToThreeSeries 1) + invOfUnit primeToThreeSeries 1 * primeToThreeLogDeriv) * h1
  have h4 : ENNReal.ofReal growthRate⁻¹ ≤ (invOfUnit primeToThreeSeries 1).radius := by
    refine le_radius_primeToThreeLogDeriv.trans ?_
    rw [← radius_neg, ← radius_map (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x,
      ← radius_map (f := invOfUnit _ _) (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x]
    refine radius_le_radius_of_X_mul_derivative_eq_mul ?_
    rw [← map_mul, ← h2, map_mul, map_X, derivative_map]
  have h5 := evalAt_mul_of_le_radius le_radius_primeToThreeSeries h4 (enorm_lt_ofReal hz)
  rw [h1, evalAt_one] at h5
  exact left_ne_zero_of_mul_eq_one h5.symm

/-- Differentiation of a power series with integer coefficients. -/
private theorem hasDerivAt_evalAt_int {𝕜 : Type*} [RCLike 𝕜] {f : ℤ⟦X⟧} {z : 𝕜} (hz : ‖z‖ₑ < f.radius) :
    HasDerivAt (fun w : 𝕜 ↦ f.evalAt w) ((d⁄dX f).evalAt z) z := by
  have h := hasDerivAt_evalAt (g := PowerSeries.map (algebraMap ℤ 𝕜) f) (z := z)
    (by rwa [radius_map _ fun n ↦ by rw [eq_intCast, ← RCLike.ofReal_intCast, RCLike.norm_ofReal, Int.norm_eq_abs]])
  simpa only [derivative_map, evalAt_map_algebraMap] using h

/-- **The function `D` is `z * F' z / F z`** in the disc `‖z‖ < 1 / R`. -/
theorem evalAt_primeToThreeLogDeriv {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < growthRate⁻¹) :
    primeToThreeLogDeriv.evalAt z =
      z * deriv (fun w : 𝕜 ↦ primeToThreeSeries.evalAt w) z / primeToThreeSeries.evalAt z := by
  have hz' := enorm_lt_ofReal hz
  have hX : (X : ℤ⟦X⟧).radius = ⊤ := by simp
  rw [eq_div_iff (evalAt_primeToThreeSeries_ne_zero hz), mul_comm,
    (hasDerivAt_evalAt_int (hz'.trans_le le_radius_primeToThreeSeries)).deriv,
    ← evalAt_mul_of_le_radius le_radius_primeToThreeSeries le_radius_primeToThreeLogDeriv hz',
    ← X_mul_derivative_primeToThreeSeries,
    evalAt_mul_of_le_radius (hX ▸ le_top) (le_radius_primeToThreeSeries.trans (radius_le_radius_derivative _)) hz',
    evalAt_X]

/-! ### The point where the logarithmic derivative is one -/

/-- The image of `D` in the ring of power series with real coefficients. -/
private noncomputable abbrev realLogDeriv : ℝ⟦X⟧ := PowerSeries.map (Int.castRingHom ℝ) primeToThreeLogDeriv

/-- The real series has the same values as `D`. -/
private theorem evalAt_realLogDeriv {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    realLogDeriv.evalAt z = primeToThreeLogDeriv.evalAt z := by
  simp [evalAt_def, Algebra.smul_def]

/-- The coefficients of the real series are not negative. -/
private theorem coeff_realLogDeriv_nonneg (n : ℕ) : 0 ≤ coeff n realLogDeriv := by
  simpa using coeff_primeToThreeLogDeriv_nonneg n

/-- The coefficient of degree `1` of the real series. -/
private theorem coeff_one_realLogDeriv : coeff 1 realLogDeriv = 248 := by
  simp [coeff_one_primeToThreeLogDeriv]

/-- The real series converges in the disc `‖z‖ < 1 / R`. -/
private theorem le_radius_realLogDeriv : ENNReal.ofReal growthRate⁻¹ ≤ realLogDeriv.radius :=
  le_radius_primeToThreeLogDeriv.trans_eq (radius_map (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x).symm

/-- The real points of the disc of convergence. -/
private theorem enorm_lt_radius {x : ℝ} (hx : 0 ≤ x) (hx' : x < growthRate⁻¹) : ‖x‖ₑ < realLogDeriv.radius :=
  (enorm_lt_ofReal (by rwa [Real.norm_of_nonneg hx])).trans_le le_radius_realLogDeriv

/-- The point `1 / 248` is in the disc of convergence. -/
private theorem inv_lt_inv_growthRate : (248 : ℝ)⁻¹ < growthRate⁻¹ :=
  inv_strictAnti₀ growthRate_pos (by linarith [growthRate_lt])

/-- For `0 < x < 1 / R` the value of `D` at `x` is greater than `248 * x`. -/
theorem mul_lt_evalAt_primeToThreeLogDeriv {x : ℝ} (hx : 0 < x) (hx' : x < growthRate⁻¹) :
    248 * x < primeToThreeLogDeriv.evalAt x := by
  have h1 := sum_le_evalAt coeff_realLogDeriv_nonneg hx.le (enorm_lt_radius hx.le hx') {1, 2}
  rw [Finset.sum_pair (by norm_num), coeff_one_realLogDeriv, evalAt_realLogDeriv] at h1
  simp only [coeff_map, coeff_two_primeToThreeLogDeriv, eq_intCast] at h1
  push_cast at h1
  nlinarith [pow_pos hx 2]

/-- **The function `D` is strictly increasing** on the real interval from `0` to `1 / R`. -/
theorem strictMonoOn_evalAt_primeToThreeLogDeriv :
    StrictMonoOn (fun x : ℝ ↦ primeToThreeLogDeriv.evalAt x) (Ico 0 growthRate⁻¹) := by
  intro x hx y hy hxy
  simpa only [evalAt_realLogDeriv] using evalAt_lt_evalAt coeff_realLogDeriv_nonneg one_ne_zero
    (by rw [coeff_one_realLogDeriv]; norm_num) hx.1 hxy (enorm_lt_radius hy.1 hy.2)

/-- **The equation `D ρ = 1`.** There is exactly one `ρ` between `0` and `1 / R` with `D ρ = 1`. -/
theorem existsUnique_evalAt_primeToThreeLogDeriv_eq_one :
    ∃! ρ : ℝ, ρ ∈ Ioo 0 growthRate⁻¹ ∧ primeToThreeLogDeriv.evalAt ρ = 1 := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_evalAt_eq (f := realLogDeriv) (c := 1) (y := 248⁻¹) (by simp) (by norm_num)
    (enorm_lt_radius (by norm_num) inv_lt_inv_growthRate) (by
      rw [evalAt_realLogDeriv]
      simpa using mul_lt_evalAt_primeToThreeLogDeriv (by norm_num) inv_lt_inv_growthRate)
  rw [evalAt_realLogDeriv] at hρ1
  refine ⟨ρ, ⟨⟨hρ.1, hρ.2.trans inv_lt_inv_growthRate⟩, hρ1⟩, fun x ⟨hx, hx1⟩ ↦ ?_⟩
  exact strictMonoOn_evalAt_primeToThreeLogDeriv.injOn (Ioo_subset_Ico_self hx)
    ⟨hρ.1.le, hρ.2.trans inv_lt_inv_growthRate⟩ (hx1.trans hρ1.symm)

/-- **The point `ρ`**: the only solution of `D ρ = 1` between `0` and `1 / R`. -/
noncomputable def criticalPoint : ℝ := existsUnique_evalAt_primeToThreeLogDeriv_eq_one.choose

/-- The point `ρ` is positive. -/
theorem criticalPoint_pos : 0 < criticalPoint :=
  existsUnique_evalAt_primeToThreeLogDeriv_eq_one.choose_spec.1.1.1

/-- The point `ρ` is in the disc of convergence. -/
theorem criticalPoint_lt : criticalPoint < growthRate⁻¹ :=
  existsUnique_evalAt_primeToThreeLogDeriv_eq_one.choose_spec.1.1.2

/-- **The equation for `ρ`.** -/
theorem evalAt_criticalPoint : primeToThreeLogDeriv.evalAt criticalPoint = 1 :=
  existsUnique_evalAt_primeToThreeLogDeriv_eq_one.choose_spec.1.2

/-- **The bound `1 / ρ > 248`.** -/
theorem lt_inv_criticalPoint : 248 < criticalPoint⁻¹ := by
  have h := mul_lt_evalAt_primeToThreeLogDeriv criticalPoint_pos criticalPoint_lt
  rw [evalAt_criticalPoint] at h
  rwa [lt_inv_comm₀ (by norm_num) criticalPoint_pos, ← one_div, lt_div_iff₀ (by norm_num), mul_comm]

/-- **There are no other solutions in the closed disc.** The point `ρ` is the only complex number `z` with `‖z‖ ≤ ρ` and
`D z = 1`. -/
theorem eq_criticalPoint {z : ℂ} (hz : ‖z‖ ≤ criticalPoint) (h : primeToThreeLogDeriv.evalAt z = 1) :
    z = criticalPoint := by
  refine eq_of_evalAt_eq (f := realLogDeriv) coeff_realLogDeriv_nonneg (by rw [coeff_one_realLogDeriv]; norm_num) hz
    (enorm_lt_radius criticalPoint_pos.le criticalPoint_lt) ?_
  rw [evalAt_realLogDeriv, evalAt_realLogDeriv, h, evalAt_criticalPoint, Complex.ofReal_one]

/-- The derivative of `D` is positive at each real point between `0` and `1 / R`. -/
theorem deriv_evalAt_primeToThreeLogDeriv_pos {x : ℝ} (hx : 0 < x) (hx' : x < growthRate⁻¹) :
    0 < deriv (fun x : ℝ ↦ primeToThreeLogDeriv.evalAt x) x := by
  simp only [← evalAt_realLogDeriv]
  exact deriv_evalAt_pos coeff_realLogDeriv_nonneg (by rw [coeff_one_realLogDeriv]; norm_num) hx
    (enorm_lt_radius hx.le hx')

/-- **The solution `ρ` is simple**: the derivative of the complex function `D` at `ρ` is not zero. -/
theorem deriv_criticalPoint_ne_zero : deriv (fun z : ℂ ↦ primeToThreeLogDeriv.evalAt z) criticalPoint ≠ 0 := by
  have h1 := deriv_evalAt_primeToThreeLogDeriv_pos criticalPoint_pos criticalPoint_lt
  have h2 : ‖criticalPoint‖ₑ < primeToThreeLogDeriv.radius := (enorm_lt_ofReal
    (by rw [Real.norm_of_nonneg criticalPoint_pos.le]; exact criticalPoint_lt)).trans_le le_radius_primeToThreeLogDeriv
  have h3 : ‖(criticalPoint : ℂ)‖ₑ < primeToThreeLogDeriv.radius := by
    rwa [← ofReal_norm, Complex.norm_real, ofReal_norm]
  rw [(hasDerivAt_evalAt_int h2).deriv] at h1
  have h4 : (d⁄dX primeToThreeLogDeriv).evalAt (criticalPoint : ℂ) =
      ((d⁄dX primeToThreeLogDeriv).evalAt criticalPoint : ℝ) := by
    simp [evalAt_def, Complex.ofReal_tsum]
  rw [(hasDerivAt_evalAt_int h3).deriv, h4]
  exact_mod_cast h1.ne'

/-! ### Values as sums -/

/-- The value of the series `F` at a real point between `0` and `1 / R` as a sum. -/
theorem hasSum_primeToThreeSeries {x : ℝ} (hx : 0 ≤ x) (hx' : x < growthRate⁻¹) :
    HasSum (fun n ↦ ((coeff n primeToThreeSeries : ℤ) : ℝ) * x ^ n) (primeToThreeSeries.evalAt x) :=
  (hasSum_evalAt_of_lt_radius ((enorm_lt_ofReal (by rwa [Real.norm_of_nonneg hx])).trans_le
    le_radius_primeToThreeSeries)).congr_fun fun n ↦ by simp

/-- The value of the series `F` at a real point between `0` and `1 / R` is at least `1`. -/
theorem one_le_evalAt_primeToThreeSeries {x : ℝ} (hx : 0 ≤ x) (hx' : x < growthRate⁻¹) :
    1 ≤ primeToThreeSeries.evalAt x := by
  simpa using sum_le_hasSum {0} (fun n _ ↦ mul_nonneg
    (by exact_mod_cast (coeff_primeToThreeSeries_pos n).le) (pow_nonneg hx n)) (hasSum_primeToThreeSeries hx hx')

/-- The value of the series `X * F' = F * D` at a real point between `0` and `1 / R` as a sum. -/
theorem hasSum_mul_coeff_primeToThreeSeries {x : ℝ} (hx : 0 ≤ x) (hx' : x < growthRate⁻¹) :
    HasSum (fun n ↦ (n * coeff n primeToThreeSeries : ℝ) * x ^ n)
      (primeToThreeSeries.evalAt x * primeToThreeLogDeriv.evalAt x) := by
  have h1 := enorm_lt_ofReal (z := x) (by rwa [Real.norm_of_nonneg hx])
  rw [← evalAt_mul_of_le_radius le_radius_primeToThreeSeries le_radius_primeToThreeLogDeriv h1]
  refine (hasSum_evalAt_of_lt_radius (h1.trans_le ((le_min le_radius_primeToThreeSeries
    le_radius_primeToThreeLogDeriv).trans (min_radius_le_radius_mul _ _)))).congr_fun fun n ↦ ?_
  rw [← X_mul_derivative_primeToThreeSeries, coeff_X_mul_derivative]
  simp

/-- **The equation for `ρ` in terms of the coefficients `h n` of `F`**: the sum of the numbers `(n - 1) * h n * ρ ^ n`
over all `n ≥ 2` is `1`. Here `n` is replaced by `n + 2`. -/
theorem hasSum_criticalPoint :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) * coeff (n + 2) primeToThreeSeries : ℝ) * criticalPoint ^ (n + 2)) 1 := by
  have h1 := (hasSum_mul_coeff_primeToThreeSeries criticalPoint_pos.le criticalPoint_lt).sub
    (hasSum_primeToThreeSeries criticalPoint_pos.le criticalPoint_lt)
  rw [evalAt_criticalPoint, mul_one, sub_self] at h1
  have h2 := (hasSum_nat_add_iff' 2).2 h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_primeToThreeSeries] at h2
  norm_num at h2
  refine h2.congr_fun fun n ↦ ?_
  push_cast
  ring

end Functoriality.E8
