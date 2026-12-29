/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DimensionSeriesE8
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.PowerSeries.Convergence
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius

/-!
# The inverse of the generating series with alternating signs

Let `d a` be the dimension of the irreducible representation of `E₈` whose highest weight is `a` times the highest root.
By `Functoriality.E8.one_sub_X_pow_mul_dimSeries` the series `∑ d a * X ^ a` is `h / (1 - X) ^ 58`, where `h` has degree
`29` and positive coefficients. This file studies the series `1 / ∑ d a * (-X) ^ a = (1 + X) ^ 58 / h (-X)`.

* `Functoriality.E8.map_dimNumerator`: all roots of `h` are real, negative and simple. We write `h = ∏ (1 + s j * X)`
  with `s 0 > s 1 > ... > s 28 > 0` (`Functoriality.E8.dualRate`); here `73 < s 0 < 74`, and `s 1 < 36`. The proof
  evaluates `h` at rational points, and finds `29` changes of the sign.
* `Functoriality.E8.radius_dualSeries`: the radius of convergence of the series is `1 / s 0`. So the reciprocal radius
  `Functoriality.E8.growthRate`, which is called `R`, is between `73` and `74`, and is greater than `39`.
* `Functoriality.E8.meromorphicOrderAt_dual` and `Functoriality.E8.analyticAt_dual`: the rational function
  `(1 + z) ^ 58 / h (-z)` has a simple pole at `1 / R`, and no other pole in the disc `‖z‖ ≤ 1 / 36`.
* `Functoriality.E8.exists_tendsto_coeff_dualSeries_div`: hence the coefficients of the series grow like `c * R ^ n`.

In the paper this series occurs as the Hilbert series of the quadratic dual of the algebra `⨁ V (a * θ)`; this is not
proved here. The number `R` and the simple pole are used for Theorem 37.5, and `R` occurs again in Theorems 42.3, 42.10
and 42.11.
-/

@[expose] public section

open Filter PowerSeries
open scoped ENNReal Topology

namespace Functoriality.E8

/-! ### The roots of the numerator -/

/-- The value of the numerator at `-t`. -/
private def numeratorAt (t : ℚ) : ℚ := ∑ i : Fin 30, dimNumeratorCoeff i * (-t) ^ (i : ℕ)

/-- Lower bounds for the numbers `s j` with `dimNumerator = ∏ (1 + s j * X)`. -/
private def lower : Fin 29 → ℚ :=
  ![73, 30, 18, 12, 8, 6, 5, 4, 3, 5 / 2, 2, 8 / 5, 4 / 3, 11 / 10, 10 / 11, 3 / 4, 5 / 8, 1 / 2, 2 / 5, 1 / 3, 1 / 4,
    1 / 5, 1 / 6, 1 / 8, 1 / 12, 1 / 18, 1 / 30, 1 / 36, 1 / 74]

/-- Upper bounds for the numbers `s j` with `dimNumerator = ∏ (1 + s j * X)`. -/
private def upper : Fin 29 → ℚ :=
  ![74, 36, 30, 18, 12, 8, 6, 5, 4, 3, 5 / 2, 2, 8 / 5, 4 / 3, 11 / 10, 10 / 11, 3 / 4, 5 / 8, 1 / 2, 2 / 5, 1 / 3,
    1 / 4, 1 / 5, 1 / 6, 1 / 8, 1 / 12, 1 / 18, 1 / 30, 1 / 36]

/-- We have `0 < lower j < upper j`, and the numerator has opposite signs at `-1 / upper j` and `-1 / lower j`. -/
private theorem bounds_spec :
    ∀ j, 0 < lower j ∧ lower j < upper j ∧ numeratorAt (upper j)⁻¹ * numeratorAt (lower j)⁻¹ < 0 := by
  decide +kernel

/-- The intervals from `lower j` to `upper j` have no common interior points. -/
private theorem upper_succ_le (j : Fin 28) : upper j.succ ≤ lower j.castSucc := by
  revert j
  decide +kernel

/-- A change of the sign of the numerator between `-1 / a` and `-1 / b` gives a root. -/
private theorem exists_root {a b : ℚ} (ha : 0 < a) (hab : a < b) (h : numeratorAt b⁻¹ * numeratorAt a⁻¹ < 0) :
    ∃ s : ℝ, a < s ∧ s < b ∧ Polynomial.aeval (-s⁻¹) dimNumerator = 0 := by
  have hf (t : ℚ) : Polynomial.aeval (-(t : ℝ)) dimNumerator = (numeratorAt t : ℝ) := by
    simp [dimNumerator, numeratorAt]
  have hc : ContinuousOn (fun x : ℝ ↦ Polynomial.aeval (-x) dimNumerator) (Set.Icc (b⁻¹ : ℚ) (a⁻¹ : ℚ)) :=
    ((Polynomial.continuous_aeval _).comp continuous_neg).continuousOn
  have hle : ((b⁻¹ : ℚ) : ℝ) ≤ (a⁻¹ : ℚ) := by exact_mod_cast inv_anti₀ ha hab.le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Ioo ((b⁻¹ : ℚ) : ℝ) (a⁻¹ : ℚ), Polynomial.aeval (-x) dimNumerator = 0 := by
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hle hc ⟨by rw [hf]; exact_mod_cast h2, by rw [hf]; exact_mod_cast h1⟩
    · exact intermediate_value_Ioo hle hc ⟨by rw [hf]; exact_mod_cast h1, by rw [hf]; exact_mod_cast h2⟩
  have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Rat.cast_inv, Rat.cast_inv] at hx
  have hx' : 0 < x := (inv_pos.2 hb).trans hx.1
  exact ⟨x⁻¹, (lt_inv_comm₀ ha' hx').2 hx.2, (inv_lt_comm₀ hx' hb).2 hx.1, by rwa [inv_inv]⟩

/-- **The numerator has `29` different real roots, and they are negative.** In the form that is used later:
`h = ∏ (1 + s j * X)` with `s 0 > s 1 > ... > s 28 > 0`, and `s 0` is between `73` and `74`, and the other numbers `s j`
are smaller than `36`. -/
theorem exists_dimNumerator_eq_prod : ∃ s : Fin 29 → ℝ, StrictAnti s ∧ (∀ j, 0 < s j) ∧ 73 < s 0 ∧ s 0 < 74 ∧ s 1 < 36 ∧
    dimNumerator.map (Int.castRingHom ℝ) = ∏ j, (1 + Polynomial.C (s j) * Polynomial.X) := by
  choose s h1 h2 h3 using fun j ↦ exists_root (bounds_spec j).1 (bounds_spec j).2.1 (bounds_spec j).2.2
  have hs : StrictAnti s := Fin.strictAnti_iff_succ_lt.2 fun j ↦
    (h2 _).trans_le ((Rat.cast_le.2 (upper_succ_le j)).trans (h1 _).le)
  have h0 (j) : 0 < s j := (Rat.cast_pos.2 (bounds_spec j).1).trans (h1 j)
  refine ⟨s, hs, h0, by simpa [lower] using h1 0, by simpa [upper] using h2 0, by simpa [upper] using h2 1, ?_⟩
  -- Both sides have degree at most `29`, and they agree at `0` and at the `29` points `-1 / s j`.
  let x : Option (Fin 29) → ℝ := fun j ↦ j.elim 0 fun j ↦ -(s j)⁻¹
  have hx : Function.Injective x := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · simp [x, (h0 j).ne'] at hij
    · simp [x, (h0 i).ne'] at hij
    · simpa [x, hs.injective.eq_iff] using hij
  refine sub_eq_zero.1 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx (fun j ↦ ?_) ?_)
  · rcases j with _ | j
    · simp [x, Polynomial.eval_prod, dimNumerator, dimNumeratorCoeff, Fin.sum_univ_succ]
    · have := h3 j
      rw [Polynomial.eval_sub, Polynomial.eval_map, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
      · simpa [x, Polynomial.aeval_def] using this
      · simp [x, (h0 j).ne']
  · rw [Fintype.card_option, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le_of_le ?_ ?_).trans (max_self 29).le)
    · refine Polynomial.natDegree_map_le.trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)
    · refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp))
      compute_degree

/-- The numbers `s 0 > s 1 > ... > s 28 > 0` with `dimNumerator = ∏ (1 + s j * X)`. -/
noncomputable def dualRate : Fin 29 → ℝ := exists_dimNumerator_eq_prod.choose

/-- The numbers `dualRate j` are different, and `dualRate 0` is the largest one. -/
theorem strictAnti_dualRate : StrictAnti dualRate := exists_dimNumerator_eq_prod.choose_spec.1

/-- The numbers `dualRate j` are positive. -/
theorem dualRate_pos (j : Fin 29) : 0 < dualRate j := exists_dimNumerator_eq_prod.choose_spec.2.1 j

/-- The largest one of the numbers `dualRate j` is greater than `73`. -/
theorem lt_dualRate_zero : 73 < dualRate 0 := exists_dimNumerator_eq_prod.choose_spec.2.2.1

/-- The largest one of the numbers `dualRate j` is smaller than `74`. -/
theorem dualRate_zero_lt : dualRate 0 < 74 := exists_dimNumerator_eq_prod.choose_spec.2.2.2.1

/-- All numbers `dualRate j` except the largest one are smaller than `36`. -/
theorem dualRate_lt {j : Fin 29} (hj : j ≠ 0) : dualRate j < 36 :=
  (strictAnti_dualRate.antitone (Fin.one_le_of_ne_zero hj)).trans_lt
    exists_dimNumerator_eq_prod.choose_spec.2.2.2.2.1

/-- **The linear factors of the numerator.** -/
theorem map_dimNumerator : dimNumerator.map (Int.castRingHom ℝ) =
    ∏ j, (1 + Polynomial.C (dualRate j) * Polynomial.X) := exists_dimNumerator_eq_prod.choose_spec.2.2.2.2.2

/-- The linear factors of the function `z ↦ h (-z)` for the numerator `h`. -/
theorem aeval_neg_dimNumerator {A : Type*} [CommRing A] [Algebra ℝ A] (z : A) :
    Polynomial.aeval (-z) dimNumerator = ∏ j, (1 - algebraMap ℝ A (dualRate j) * z) := by
  have h := congrArg (Polynomial.aeval (-z)) map_dimNumerator
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h
  simpa [Polynomial.aeval_def, map_prod, sub_eq_add_neg, RingHom.eq_intCast'] using h

/-! ### The inverse of the generating series -/

/-- **The dual series**: the power series `1 / ∑ d a * (-X) ^ a`, where `d a` is the dimension of the irreducible
representation of `E₈` whose highest weight is `a` times the highest root. -/
noncomputable def dualSeries : ℤ⟦X⟧ := invOfUnit (evalNegHom dimSeries) 1

/-- The defining property of `Functoriality.E8.dualSeries`. -/
theorem evalNegHom_dimSeries_mul_dualSeries : evalNegHom dimSeries * dualSeries = 1 :=
  mul_invOfUnit _ _ (by simp [evalNegHom, dimSeries, ← coeff_zero_eq_constantCoeff_apply])

/-- The constant term of `Functoriality.E8.dualSeries` is `1`. -/
@[simp] theorem constantCoeff_dualSeries : constantCoeff dualSeries = 1 := by
  simp [dualSeries]

/-- **The series `1 / ∑ d a * (-X) ^ a` is the rational function `(1 + X) ^ 58 / h (-X)`**, where `h` is the numerator
`Functoriality.E8.dimNumerator`. -/
theorem evalNegHom_dimNumerator_mul_dualSeries :
    evalNegHom (dimNumerator : ℤ⟦X⟧) * dualSeries = (1 + X) ^ 58 := by
  rw [← one_sub_X_pow_mul_dimSeries, map_mul, mul_assoc, evalNegHom_dimSeries_mul_dualSeries, mul_one, map_pow,
    map_sub, map_one, evalNegHom_X, sub_neg_eq_add]

/-- The series `1 / ∑ d a * (-X) ^ a` as a product with geometric series. -/
theorem map_dualSeries :
    PowerSeries.map (Int.castRingHom ℝ) dualSeries = (1 + X) ^ 58 * ∏ j, mk fun n ↦ dualRate j ^ n := by
  have h1 : PowerSeries.map (Int.castRingHom ℝ) (evalNegHom (dimNumerator : ℤ⟦X⟧)) = ∏ j, (1 - C (dualRate j) * X) := by
    have : PowerSeries.map (Int.castRingHom ℝ) (evalNegHom (dimNumerator : ℤ⟦X⟧)) =
        evalNegHom ((dimNumerator.map (Int.castRingHom ℝ) : Polynomial ℝ) : ℝ⟦X⟧) := by
      ext n
      simp [evalNegHom]
    rw [this, map_dimNumerator, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, evalNegHom, sub_eq_add_neg]
  have h2 := congrArg (PowerSeries.map (Int.castRingHom ℝ)) evalNegHom_dimNumerator_mul_dualSeries
  rw [map_mul, h1, map_pow, map_add, map_one, map_X] at h2
  rw [← h2, mul_comm (∏ j, _), mul_assoc, mul_comm (∏ j, _),
    TauCeti.powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one, mul_one]

/-- A finite product of power series converges where all factors converge. -/
private theorem le_radius_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧} {r : ℝ≥0∞} (h : ∀ i ∈ s, r ≤ (f i).radius) :
    r ≤ (∏ i ∈ s, f i).radius := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using le_top.trans_eq (radius_coe (1 : Polynomial ℝ)).symm
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (le_min (h i (Finset.mem_insert_self i s)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).trans
      (min_radius_le_radius_mul _ _)

/-- The radius of convergence of the geometric series with the ratio `dualRate j * X`. -/
private theorem radius_mk_dualRate (j : Fin 29) :
    (mk fun n ↦ dualRate j ^ n).radius = ENNReal.ofReal (dualRate j)⁻¹ := by
  rw [radius_mk_pow, ENNReal.ofReal_inv_of_pos (dualRate_pos j), ← Real.eNorm_of_nonneg (dualRate_pos j).le]
  rfl

/-- A polynomial converges everywhere. -/
private theorem radius_one_add_X_pow : ((1 + X : ℝ⟦X⟧) ^ 58).radius = ⊤ := by
  have h := radius_coe ((1 + Polynomial.X : Polynomial ℝ) ^ 58)
  rwa [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at h

/-- Inside the disc of convergence the series `1 / ∑ d a * (-X) ^ a` is the function `(1 + z) ^ 58 / h (-z)`, here with
the denominator cleared. -/
theorem evalAt_dualSeries_mul {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ₑ < dualSeries.radius) :
    dualSeries.evalAt z * Polynomial.aeval (-z) dimNumerator = (1 + z) ^ 58 := by
  have h1 : (evalNegHom (dimNumerator : ℤ⟦X⟧)).radius = ⊤ := top_le_iff.1 <|
    (radius_coe dimNumerator).symm.trans_le (radius_le_radius_of_norm_coeff_le fun n ↦ by simp [evalNegHom])
  have h2 := evalAt_mul_of_le_radius (h1 ▸ le_top) le_rfl hz
  rw [evalNegHom_dimNumerator_mul_dualSeries, evalNegHom, evalAt_rescale, evalAt_coe] at h2
  have h3 := evalAt_coe ((1 + Polynomial.X : Polynomial ℤ) ^ 58) z
  rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at h3
  rw [mul_comm]
  simpa [h3] using h2.symm

/-- The radius of convergence of `1 / ∑ d a * (-X) ^ a` is the inverse of the largest number `dualRate 0`. -/
theorem radius_dualSeries : dualSeries.radius = ENNReal.ofReal (dualRate 0)⁻¹ := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) ?_
  · -- At the point `1 / dualRate 0` the denominator vanishes, but the numerator does not.
    have h0 := inv_pos.2 (dualRate_pos 0)
    rw [← Real.eNorm_of_nonneg h0.le] at h
    have h1 := evalAt_dualSeries_mul h
    rw [aeval_neg_dimNumerator, Finset.prod_eq_zero (Finset.mem_univ 0), mul_zero] at h1
    · exact (by positivity : (0 : ℝ) ≠ (1 + (dualRate 0)⁻¹) ^ 58) h1
    · simp [(dualRate_pos 0).ne']
  · rw [← radius_map (Int.castRingHom ℝ) fun x ↦ Int.norm_cast_real x, map_dualSeries]
    refine le_trans (le_min (radius_one_add_X_pow.symm ▸ le_top) (le_radius_prod _ fun j _ ↦ ?_))
      (min_radius_le_radius_mul _ _)
    rw [radius_mk_dualRate]
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (dualRate_pos j) (strictAnti_dualRate.antitone (Fin.zero_le j)))

/-! ### The growth rate -/

/-- **The growth rate** `R` of the coefficients of the series `1 / ∑ d a * (-X) ^ a`: the inverse of its radius of
convergence. -/
noncomputable def growthRate : ℝ := dualSeries.radius⁻¹.toReal

/-- The growth rate is the largest one of the numbers `Functoriality.E8.dualRate j`. -/
theorem dualRate_zero : dualRate 0 = growthRate := by
  rw [growthRate, radius_dualSeries, ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_pos.2 (dualRate_pos 0)).le,
    inv_inv]

/-- The growth rate is greater than `73`. -/
theorem lt_growthRate : 73 < growthRate := dualRate_zero ▸ lt_dualRate_zero

/-- The growth rate is smaller than `74`. -/
theorem growthRate_lt : growthRate < 74 := dualRate_zero ▸ dualRate_zero_lt

/-- The growth rate is positive. -/
theorem growthRate_pos : 0 < growthRate := dualRate_zero ▸ dualRate_pos 0

/-- **The only singularity in a neighbourhood of the disc of convergence.** The rational function
`(1 + z) ^ 58 / h (-z)`, which continues the series `1 / ∑ d a * (-X) ^ a`, is analytic at all points of the disc
`‖z‖ ≤ 1 / 36` except `1 / R`; here `1 / R < 1 / 73` is the radius of convergence. -/
theorem analyticAt_dual {z : ℂ} (hz : ‖z‖ ≤ 1 / 36) (h : z ≠ (growthRate⁻¹ : ℝ)) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 + z) ^ 58 / Polynomial.aeval (-z) dimNumerator) z := by
  simp only [aeval_neg_dimNumerator]
  refine AnalyticAt.div (by fun_prop) (Finset.analyticAt_fun_prod _ fun j _ ↦ by fun_prop) ?_
  refine Finset.prod_ne_zero_iff.2 fun j _ h0 ↦ ?_
  have h1 : (dualRate j : ℂ) * z = 1 := (sub_eq_zero.1 h0).symm
  rcases eq_or_ne j 0 with rfl | hj
  · refine h ?_
    rw [dualRate_zero] at h1
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right h1
  · have h2 := congrArg (‖·‖) h1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dualRate_pos j).le, norm_one] at h2
    nlinarith [dualRate_lt hj, dualRate_pos j, norm_nonneg z]

/-- **The singularity on the circle of convergence is a simple pole.** -/
theorem meromorphicOrderAt_dual :
    meromorphicOrderAt (fun z : ℂ ↦ (1 + z) ^ 58 / Polynomial.aeval (-z) dimNumerator) (growthRate⁻¹ : ℝ) = -1 := by
  have hR : (growthRate : ℂ) ≠ 0 := by exact_mod_cast growthRate_pos.ne'
  have hR' : (0 : ℝ) < growthRate⁻¹ := inv_pos.2 growthRate_pos
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ ∏ j ∈ Finset.univ.erase 0, (1 - (dualRate j : ℂ) * z)) (growthRate⁻¹ : ℝ) :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ by fun_prop
  have h0 : ∏ j ∈ Finset.univ.erase 0, (1 - (dualRate j : ℂ) * (growthRate⁻¹ : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj h ↦ ?_
    have h1 : dualRate j * growthRate⁻¹ = 1 := by exact_mod_cast (sub_eq_zero.1 h).symm
    have h2 := strictAnti_dualRate (Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hj))
    rw [dualRate_zero] at h2
    rw [mul_inv_eq_one₀ growthRate_pos.ne'] at h1
    exact h2.ne h1
  have h1 : (1 + ((growthRate⁻¹ : ℝ) : ℂ)) ^ 58 ≠ 0 := by
    exact_mod_cast (by positivity : (1 + growthRate⁻¹) ^ 58 ≠ 0)
  have hf : (fun z : ℂ ↦ (1 + z) ^ 58 / Polynomial.aeval (-z) dimNumerator) =
      fun z : ℂ ↦ (z - (growthRate⁻¹ : ℝ)) ^ (-1 : ℤ) •
        (-(1 + z) ^ 58 / (growthRate * ∏ j ∈ Finset.univ.erase 0, (1 - (dualRate j : ℂ) * z))) := by
    ext z
    have h2 : 1 - (growthRate : ℂ) * z = -(growthRate * (z - (growthRate⁻¹ : ℝ))) := by
      rw [Complex.ofReal_inv, mul_sub, mul_inv_cancel₀ hR]
      ring
    rw [aeval_neg_dimNumerator, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0), dualRate_zero, Complex.coe_algebraMap,
      h2, zpow_neg_one, smul_eq_mul, inv_mul_eq_div, div_div, neg_mul, div_neg, neg_div]
    congr 2
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ -(1 + z) ^ 58 /
      (growthRate * ∏ j ∈ Finset.univ.erase 0, (1 - (dualRate j : ℂ) * z))) (growthRate⁻¹ : ℝ) :=
    AnalyticAt.div (by fun_prop) (analyticAt_const.mul ha) (mul_ne_zero hR h0)
  rw [hf]
  have hm : MeromorphicAt (fun z : ℂ ↦ (z - (growthRate⁻¹ : ℝ)) ^ (-1 : ℤ)) (growthRate⁻¹ : ℝ) := by fun_prop
  refine (meromorphicOrderAt_eq_int_iff (hm.smul hg.meromorphicAt)).2
    ⟨_, hg, div_ne_zero (neg_ne_zero.2 h1) (mul_ne_zero hR h0), Eventually.of_forall fun z ↦ rfl⟩

/-- **Growth of the coefficients.** The coefficient of `X ^ n` in `1 / ∑ d a * (-X) ^ a` is asymptotic to `c * R ^ n`
for a constant `c > 0`. -/
theorem exists_tendsto_coeff_dualSeries_div :
    ∃ c > 0, Tendsto (fun n ↦ ((coeff n dualSeries : ℤ) : ℝ) / growthRate ^ n) atTop (𝓝 c) := by
  -- Without the factor of the pole we have a series `B` with a larger radius of convergence.
  set B : ℝ⟦X⟧ := (1 + X) ^ 58 * ∏ j ∈ Finset.univ.erase 0, mk fun n ↦ dualRate j ^ n with hB
  have h1 : PowerSeries.map (Int.castRingHom ℝ) dualSeries = B * mk fun n ↦ growthRate ^ n := by
    rw [map_dualSeries, hB, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0), dualRate_zero]
    ring
  have h2 : ‖growthRate⁻¹‖ₑ < B.radius := by
    refine lt_of_lt_of_le ?_ (le_trans (le_min (radius_one_add_X_pow.symm ▸ le_top)
      (le_radius_prod (r := ENNReal.ofReal 36⁻¹) _ fun j hj ↦ ?_)) (min_radius_le_radius_mul _ _))
    · rw [Real.eNorm_of_nonneg (inv_pos.2 growthRate_pos).le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
        (inv_strictAnti₀ (by norm_num) (by linarith [lt_growthRate]))
    · rw [radius_mk_dualRate]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (dualRate_pos j) (dualRate_lt (Finset.ne_of_mem_erase hj)).le)
  have h3 (n : ℕ) : ((coeff n dualSeries : ℤ) : ℝ) / growthRate ^ n =
      ∑ k ∈ Finset.range (n + 1), coeff k B • growthRate⁻¹ ^ k := by
    have := congrArg (coeff n) h1
    rw [coeff_map, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    rw [← eq_intCast (Int.castRingHom ℝ), this, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h4 : growthRate ^ n = growthRate ^ k * growthRate ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    have h5 := (pow_pos growthRate_pos k).ne'
    have h6 := (pow_pos growthRate_pos (n - k)).ne'
    simp only [coeff_mk, smul_eq_mul, inv_pow]
    rw [h4]
    field_simp
  refine ⟨B.evalAt growthRate⁻¹, ?_, ?_⟩
  · -- The value of `B` at `1 / R` is a quotient of positive numbers.
    let p : Polynomial ℝ := ∏ j ∈ Finset.univ.erase 0, (1 - Polynomial.C (dualRate j) * Polynomial.X)
    have h4 : B * (p : ℝ⟦X⟧) = (((1 + Polynomial.X) ^ 58 : Polynomial ℝ) : ℝ⟦X⟧) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, hB, map_prod,
        mul_assoc]
      simp only [map_pow, map_add, map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X]
      rw [TauCeti.powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one, mul_one]
    have h5 := evalAt_mul_of_le_radius le_rfl (radius_coe p ▸ le_top) h2
    rw [h4, evalAt_coe, evalAt_coe] at h5
    have h6 : 0 < Polynomial.aeval growthRate⁻¹ p := by
      simp only [p, map_prod, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.prod_pos fun j hj ↦ ?_
      have h7 := strictAnti_dualRate (Fin.pos_of_ne_zero (Finset.ne_of_mem_erase hj))
      rw [dualRate_zero] at h7
      rw [sub_pos, mul_inv_lt_iff₀ growthRate_pos, one_mul]
      exact h7
    refine pos_of_mul_pos_left (h5 ▸ ?_) h6.le
    have := growthRate_pos
    simp only [map_pow, map_add, map_one, Polynomial.aeval_X]
    positivity
  · simp only [h3]
    exact ((hasSum_evalAt_of_lt_radius h2).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

end Functoriality.E8
