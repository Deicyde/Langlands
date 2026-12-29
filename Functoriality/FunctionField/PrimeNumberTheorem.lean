/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
import Functoriality.Chebotarev.ZetaFunction
import Functoriality.FunctionField.LSeries
import Functoriality.Ported.Gln.PowerSumEstimate
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.NumberTheory.Divisors
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The prime number theorem for global function fields

This file counts the places of a global function field `F` by their degree. Write `g` for the genus of `F`, `q` for the
number of elements of its field of constants `k`, and `B_d` for the number of places of degree `d`. The main result is
that `d B_d / q ^ d` tends to `1`. So there are many places of every large degree, also outside a given finite set.

## Main results

Let `N_m = ∑ d B_d`, where `d` runs through the divisors of `m`. In TauCeti this number is `pointCount k F m`.

* `exists_multiset_prod_eq_mul_zetaSeries`: the numerator `(1 - X) (1 - q X) Z` of the zeta series `Z` is a product of
  `2g` factors `1 - b X` with complex numbers `b`.
* `pointCount_eq_pow_add_one_sub`: `N_m = q ^ m + 1 - ∑ b ^ m` for all `m ≥ 1`, where the sum is over these `b`.
* `ne_natCard_of_mem_of_prod_eq`: none of the numbers `b` is `q` or `-q`.
* `exists_multiset_pointCount_eq`: the formula for `N_m`, together with the bound `|b| < q`.
* `tendsto_mul_placeCount_div_pow`: **the prime number theorem**, `d B_d / q ^ d` tends to `1`.
* `tendsto_placeCount_atTop`: `B_d` tends to infinity.
* `tendsto_ncard_notMem_degree_eq_atTop`: the number of places of degree `d` outside a finite set `S` of places tends to
  infinity. So for every large `d` there are as many places of degree `d` outside `S` as one needs.
* `eventually_exists_notMem_degree_eq`: for every finite set `S` of places and every large `d` there is a place of
  degree `d` that is not in `S`.

## The proof

* The numerator is a polynomial of degree `2g` with the constant coefficient `1`
  (`exists_polynomial_eq_mul_zetaSeries`), so it is a product of factors `1 - b X` over the complex numbers. The formula
  for `N_m` is the comparison of coefficients in the logarithmic derivatives.
* The zeta function has a simple pole at `1 / q`, and it has a limit at `-1 / q` that is not zero
  (`Functoriality.Chebotarev.ZetaFunction`). So the numerator does not vanish at these two points.
* The numbers `N_m` are natural numbers, and no `b` is `q` or `-q`. By `norm_lt_of_natCast_eq_pow_add_one_sub` this
  implies `|b| < q` for all `b`. That lemma is ported from
  [constantterm/gln](https://github.com/constantterm/gln), see `Functoriality.Ported.Gln.PowerSumEstimate`.
* So `N_m / q ^ m` tends to `1`. The proper divisors of `m` are at most `m / 2`, and their part of the sum `N_m` is at
  most a constant times `q ^ (m / 2)`. What remains is the term `m B_m`.

The proof does not need the Riemann hypothesis for `F`, which says that `|b| = q ^ (1 / 2)` for all `b`. The bound
`|b| < q` is enough for the limit. This file states no error term.

## References

* M. Rosen, *Number Theory in Function Fields*, Chapter 5. The prime number theorem there has an error term, which needs
  the Riemann hypothesis.
-/

public section

open TauCeti Filter PowerSeries
open scoped Topology

namespace Functoriality

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### The numerator of the zeta series and the numbers of points -/

/-- The logarithmic derivative of a product of factors `1 - b X`, in terms of the power sums of the numbers `b`. -/
private theorem X_mul_derivative_multiset_prod_one_sub (s : Multiset ℂ) :
    X * d⁄dX (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod * mk fun m ↦ if m = 0 then 0 else -(s.map (· ^ m)).sum := by
  have h := X_mul_derivative_multiset_prod_rescale (A := ℂ) (Q := (1 - X : ℂ⟦X⟧))
    (G := mk fun m ↦ if m = 0 then 0 else -1) (by
      ext (_ | _ | n) <;> simp [sub_mul, coeff_succ_X_mul, coeff_X]) s
  simpa [rescale_X, ite_mul] using h

/-- **The factors of the numerator of the zeta series**: over the complex numbers, `(1 - X) (1 - q X) Z` is a product of
`2g` factors `1 - b X`. -/
theorem exists_multiset_prod_eq_mul_zetaSeries : ∃ s : Multiset ℂ, s.card = 2 * genus k F ∧
    (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (1 - X) * (1 - C (Nat.card k : ℂ) * X) * (zetaSeries k F).map (Int.castRingHom ℂ) := by
  obtain ⟨P, hP, hdeg, -⟩ := exists_polynomial_eq_mul_zetaSeries k F
  have hP0 : P.coeff 0 = 1 := by
    rw [← Polynomial.constantCoeff_coe, hP, map_mul, map_mul,
      constantCoeff_zetaSeries (IsGlobalFunctionField.isFunctionField k F)]
    simp
  -- over `ℂ` a polynomial with constant coefficient `1` is the product of the factors `1 - a⁻¹ X` over its roots `a`
  set Q := P.map (Int.castRingHom ℂ) with hQ
  have hsplit := IsAlgClosed.splits Q
  refine ⟨Q.roots.map (·⁻¹), ?_, ?_⟩
  · rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots, hQ,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  · have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (hsplit.eq_prod_roots_of_coeff_zero_eq_one (by simp [hQ, hP0]))
    rw [map_multiset_prod, Multiset.map_map, Polynomial.coeToPowerSeries.ringHom_apply, hQ,
      Polynomial.polynomial_map_coe, hP] at h
    simpa [Function.comp_def] using h.symm

variable {k F} in
/-- If the numerator of the zeta series is the product of the factors `1 - b X`, then `N_m = q ^ m + 1 - ∑ b ^ m`
for all `m ≥ 1`. -/
theorem pointCount_eq_pow_add_one_sub {s : Multiset ℂ} (hs : (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (1 - X) * (1 - C (Nat.card k : ℂ) * X) * (zetaSeries k F).map (Int.castRingHom ℂ)) {m : ℕ} (hm : 1 ≤ m) :
    (pointCount k F m : ℂ) = Nat.card k ^ m + 1 - (s.map (· ^ m)).sum := by
  have : Finite k := IsGlobalFunctionField.finite F
  set Z := (zetaSeries k F).map (Int.castRingHom ℂ) with hZ
  -- the logarithmic derivative of the zeta series
  have hdZ : X * d⁄dX Z = Z * mk fun r ↦ (pointCount k F r : ℂ) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ))
      (X_mul_derivative_zetaSeries (IsGlobalFunctionField.isFunctionField k F))
    have hN : PowerSeries.map (Int.castRingHom ℂ) (mk fun r ↦ (pointCount k F r : ℤ)) =
        mk fun r ↦ (pointCount k F r : ℂ) := by
      ext; simp
    rwa [map_mul, map_mul, map_X, ← derivative_map, hN] at h
  -- the logarithmic derivatives of the two products
  have hdP := X_mul_derivative_multiset_prod_one_sub s
  have hdD := X_mul_derivative_multiset_prod_one_sub {1, (Nat.card k : ℂ)}
  have hD : (({1, (Nat.card k : ℂ)} : Multiset ℂ).map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (1 - X) * (1 - C (Nat.card k : ℂ) * X) := by simp
  rw [hD] at hdD
  have hne : (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod ≠ 0 := fun h ↦ by
    simpa [map_multiset_prod, Multiset.map_map] using congrArg constantCoeff h
  rw [hs, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hdP
  rw [hs] at hne
  -- cancel the product and compare the coefficients
  have key : (mk fun r ↦ (pointCount k F r : ℂ)) = (mk fun m ↦ if m = 0 then 0 else -(s.map (· ^ m)).sum) -
      mk fun m ↦ if m = 0 then 0 else -(({1, (Nat.card k : ℂ)} : Multiset ℂ).map (· ^ m)).sum := by
    refine mul_left_cancel₀ hne ?_
    linear_combination hdP - Z * hdD - (1 - X) * (1 - C (Nat.card k : ℂ) * X) * hdZ
  have h := congrArg (coeff m) key
  simp only [map_sub, coeff_mk, Nat.ne_of_gt hm, ite_false, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, one_pow] at h
  linear_combination h

/-! ### The numerator does not vanish at `1 / q` and `-1 / q` -/

/-- If a power series `f` converges at `z` with the sum `a`, then `(1 - c X) f` converges at `z` with the sum
`(1 - c z) a`. -/
private theorem hasSum_coeff_one_sub_C_mul_X_mul {f : ℂ⟦X⟧} {z a : ℂ} (hf : HasSum (fun n ↦ coeff n f * z ^ n) a)
    (c : ℂ) : HasSum (fun n ↦ coeff n ((1 - C c * X) * f) * z ^ n) ((1 - c * z) * a) := by
  have hX : HasSum (fun n ↦ coeff n (X * f) * z ^ n) (z * a) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [coeff_succ_X_mul, pow_succ', mul_left_comm] using hf.mul_left z
  convert hf.sub (hX.mul_left c) using 1
  · ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
    ring
  · ring

/-- The polynomial `∏ (1 - b X)`, as a power series, converges at every `z` with the sum `∏ (1 - b z)`. -/
private theorem hasSum_coeff_prod_one_sub_C_mul_X (s : Multiset ℂ) (z : ℂ) :
    HasSum (fun n ↦ coeff n (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod * z ^ n) (s.map fun b ↦ 1 - b * z).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using hasSum_single (f := fun n ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 0 fun n hn ↦ by simp [coeff_one, hn]
  | cons b s ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using hasSum_coeff_one_sub_C_mul_X_mul ih b

omit [IsGlobalFunctionField k F] in
variable {k F} in
/-- The equation for the zeta series holds for the values at every `z` where the zeta function is not zero. The series
converges there, because the sum of a divergent series is zero by definition. -/
private theorem prod_one_sub_mul_eq_mul_zetaFunction {s : Multiset ℂ}
    (hs : (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (1 - X) * (1 - C (Nat.card k : ℂ) * X) * (zetaSeries k F).map (Int.castRingHom ℂ)) {z : ℂ}
    (hz : zetaFunction k F z ≠ 0) :
    (s.map fun b ↦ 1 - b * z).prod = (1 - z) * ((1 - Nat.card k * z) * zetaFunction k F z) := by
  have hsum : Summable fun n ↦ (effectiveDivisorCount k F n : ℂ) * z ^ n :=
    by_contra fun h ↦ hz (tsum_eq_zero_of_not_summable h)
  have hZ : HasSum (fun n ↦ coeff n ((zetaSeries k F).map (Int.castRingHom ℂ)) * z ^ n) (zetaFunction k F z) := by
    simpa [coeff_zetaSeries, zetaFunction] using hsum.hasSum
  have h := hasSum_coeff_one_sub_C_mul_X_mul (hasSum_coeff_one_sub_C_mul_X_mul hZ (Nat.card k)) 1
  rw [map_one, one_mul, one_mul, ← mul_assoc, ← hs] at h
  exact (hasSum_coeff_prod_one_sub_C_mul_X s z).unique h

variable {k F} in
/-- If the numerator of the zeta series is the product of the factors `1 - b X`, then no `b` is `q` or `-q`. In other
words, the numerator does not vanish at `1 / q` and `-1 / q`. -/
theorem ne_natCard_of_mem_of_prod_eq {s : Multiset ℂ} (hs : (s.map fun b ↦ (1 - C b * X : ℂ⟦X⟧)).prod =
      (1 - X) * (1 - C (Nat.card k : ℂ) * X) * (zetaSeries k F).map (Int.castRingHom ℂ)) {b : ℂ} (hb : b ∈ s) :
    b ≠ Nat.card k ∧ b ≠ -Nat.card k := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hq0 : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hq1 : (Nat.card k : ℂ) ≠ 1 := by exact_mod_cast (Finite.one_lt_card (α := k)).ne'
  have hq2 : (Nat.card k : ℂ) ≠ -1 := by exact_mod_cast (by omega : (Nat.card k : ℤ) ≠ -1)
  -- a continuous function has at `1 / q` its limit from below
  have hlim {f : ℝ → ℂ} (hf : Continuous f) :
      Tendsto f (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 (f (Nat.card k : ℝ)⁻¹)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- if `b = η q` with `η = 1` or `η = -1`, then the numerator tends to `0` at `η / q`
  have hP (η : ℂ) (hη : η * η = 1) (h : b = η * Nat.card k) :
      Tendsto (fun t : ℝ ↦ (s.map fun b ↦ 1 - b * (η * t)).prod) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ (s.map fun b ↦ 1 - b * (η * t)).prod :=
      continuous_multiset_prod s fun b _ ↦ by fun_prop
    convert hlim hc
    refine (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, ?_⟩)).symm
    rw [h, mul_mul_mul_comm, hη, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hq0, mul_one, sub_self]
  constructor <;> intro h
  · -- at `1 / q` the limit is not zero, because the zeta function has a simple pole there
    obtain ⟨L, hL, hZ⟩ := exists_tendsto_one_sub_mul_zetaFunction k F
    have h1 := (hlim (by fun_prop : Continuous fun t : ℝ ↦ (1 - t : ℂ))).mul hZ
    have h0 := tendsto_nhds_unique (h1.congr' ?_) (hP 1 (one_mul 1) (by rw [h, one_mul]))
    · refine mul_ne_zero (sub_ne_zero.2 ?_) hL h0
      simpa [eq_comm] using hq1
    · filter_upwards [hZ.eventually_ne hL] with t ht
      simpa using (prod_one_sub_mul_eq_mul_zetaFunction hs (right_ne_zero_of_mul ht)).symm
  · -- at `-1 / q` the zeta function has a limit that is not zero
    obtain ⟨L, hL, hZ⟩ := exists_tendsto_zetaFunction k F two_ne_zero (ζ := -1) (by norm_num) (by norm_num)
    have h1 := (hlim (by fun_prop : Continuous fun t : ℝ ↦ (1 - -1 * t : ℂ))).mul
      ((hlim (by fun_prop : Continuous fun t : ℝ ↦ (1 - Nat.card k * (-1 * t) : ℂ))).mul hZ)
    have h0 := tendsto_nhds_unique (h1.congr' ?_) (hP (-1) (by norm_num) (by rw [h, neg_one_mul]))
    · refine mul_ne_zero (sub_ne_zero.2 ?_) (mul_ne_zero (sub_ne_zero.2 ?_) hL) h0
      · simpa [eq_comm, neg_eq_iff_eq_neg, inv_eq_iff_eq_inv, inv_neg] using hq2
      · simp [hq0, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
    · filter_upwards [hZ.eventually_ne hL] with t ht
      exact (prod_one_sub_mul_eq_mul_zetaFunction hs ht).symm

/-! ### The bound for the zeros -/

/-- **The numbers `N_m`**: there are `2g` complex numbers `b` with `|b| < q` such that `N_m = q ^ m + 1 - ∑ b ^ m` for
all `m ≥ 1`. The bound comes from the lemma `norm_lt_of_natCast_eq_pow_add_one_sub`, which is ported from
constantterm/gln. -/
theorem exists_multiset_pointCount_eq : ∃ s : Multiset ℂ, s.card = 2 * genus k F ∧ (∀ b ∈ s, ‖b‖ < Nat.card k) ∧
    ∀ m, 1 ≤ m → (pointCount k F m : ℂ) = Nat.card k ^ m + 1 - (s.map (· ^ m)).sum := by
  have : Finite k := IsGlobalFunctionField.finite F
  obtain ⟨s, hcard, hs⟩ := exists_multiset_prod_eq_mul_zetaSeries k F
  have hN (m : ℕ) (hm : 1 ≤ m) := pointCount_eq_pow_add_one_sub hs hm
  exact ⟨s, hcard, fun b hb ↦ norm_lt_of_natCast_eq_pow_add_one_sub Finite.one_lt_card
    (fun b hb ↦ ne_natCard_of_mem_of_prod_eq hs hb) hN hb, hN⟩

/-! ### The number of places of degree `d` -/

/-- Power sums of numbers of absolute value less than `q` are small compared with `q ^ m`. -/
private theorem tendsto_sum_map_pow_div_pow {q : ℕ} {s : Multiset ℂ} (hs : ∀ b ∈ s, ‖b‖ < q) :
    Tendsto (fun m : ℕ ↦ (s.map (· ^ m)).sum / (q : ℂ) ^ m) atTop (𝓝 0) := by
  simp_rw [← Multiset.sum_map_div, ← div_pow]
  simpa using tendsto_multiset_sum s fun b hb ↦ tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := b / q) (by
    rw [norm_div, Complex.norm_natCast, div_lt_one ((norm_nonneg b).trans_lt (hs b hb))]
    exact hs b hb)

/-- If the divisor sums `∑ d ∣ m, d * B d` grow like `q ^ m`, then so do their last terms `m * B m`: the
proper divisors of `m` are at most `m / 2`, so their terms contribute at most a constant times `q ^ (m / 2)`. -/
private theorem tendsto_mul_div_pow_of_sum_divisors {q : ℕ} (hq : 2 ≤ q) {B : ℕ → ℕ}
    (h : Tendsto (fun m : ℕ ↦ ((∑ d ∈ m.divisors, d * B d : ℕ) : ℝ) / q ^ m) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ (m * B m : ℝ) / q ^ m) atTop (𝓝 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨C, hC⟩ := h.bddAbove_range
  -- every single term is at most a constant times `q ^ e`
  have hB (e : ℕ) : (e * B e : ℝ) ≤ C * q ^ e := by
    rcases eq_or_ne e 0 with rfl | he
    · simpa using hC ⟨0, rfl⟩
    · rw [← div_le_iff₀ (by positivity)]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (hC ⟨e, rfl⟩)
      exact_mod_cast Finset.single_le_sum (f := fun d ↦ d * B d) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self e he)
  have hC0 : 0 ≤ C := by simpa using hB 0
  -- the bound for the proper divisors tends to `0`
  have hlim : Tendsto (fun m : ℕ ↦ C * q * (q : ℝ)⁻¹ ^ (m / 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq1)).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)).const_mul (C * q)
  have hproper : Tendsto (fun m : ℕ ↦ (∑ d ∈ m.properDivisors, (d * B d : ℝ)) / q ^ m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hlim
    have hgeom : (∑ d ∈ m.properDivisors, (q : ℝ) ^ d) ≤ q ^ (m / 2 + 1) := mod_cast
      (Nat.geomSum_lt hq fun d hd ↦ Nat.lt_succ_of_le (Nat.le_div_two_of_mem_properDivisors hd)).le
    calc (∑ d ∈ m.properDivisors, (d * B d : ℝ)) / q ^ m
        ≤ C * q ^ (m / 2 + 1) / q ^ m := by
          gcongr
          exact (Finset.sum_le_sum fun d _ ↦ hB d).trans (by rw [← Finset.mul_sum]; gcongr)
      _ ≤ C * q ^ (m / 2 + 1) / q ^ (m / 2 + m / 2) := by
          gcongr
          · exact hq1.le
          · omega
      _ = C * q * (q : ℝ)⁻¹ ^ (m / 2) := by
          rw [inv_pow]
          field_simp
          ring
  refine (by simpa using h.sub hproper : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

/-- If `d * B d` grows like `q ^ d`, then `B d` tends to infinity. -/
private theorem tendsto_atTop_of_tendsto_mul_div_pow {q : ℕ} (hq : 2 ≤ q) {B : ℕ → ℕ}
    (h : Tendsto (fun d : ℕ ↦ (d * B d : ℝ) / q ^ d) atTop (𝓝 1)) : Tendsto B atTop atTop := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) / q ^ d) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hq1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact Set.mem_Ioi.2 (by positivity)
  refine tendsto_natCast_atTop_iff (R := ℝ).1 ((h.pos_mul_atTop one_pos hpow.inv_tendsto_nhdsGT_zero).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  simp only [Pi.inv_apply]
  field_simp

/-- The quotient `N_m / q ^ m` tends to `1`. -/
private theorem tendsto_pointCount_div_pow :
    Tendsto (fun m : ℕ ↦ (pointCount k F m : ℝ) / Nat.card k ^ m) atTop (𝓝 1) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card (α := k)
  have hq0 : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨s, -, hs, hN⟩ := exists_multiset_pointCount_eq k F
  have h1 : Tendsto (fun m : ℕ ↦ ((Nat.card k : ℂ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using inv_lt_one_of_one_lt₀ hq)
  have h : Tendsto (fun m : ℕ ↦ ((pointCount k F m / Nat.card k ^ m : ℝ) : ℂ)) atTop (𝓝 (1 : ℝ)) := by
    refine (by simpa using (h1.const_add 1).sub (tendsto_sum_map_pow_div_pow hs) :
      Tendsto _ atTop (𝓝 ((1 : ℝ) : ℂ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    push_cast
    rw [hN m hm]
    field_simp
  exact tendsto_ofReal_iff.1 h

/-- **The prime number theorem for global function fields**: if `B_d` is the number of places of degree `d`, then
`d B_d / q ^ d` tends to `1`. -/
theorem tendsto_mul_placeCount_div_pow :
    Tendsto (fun d : ℕ ↦ (d * placeCount k F d : ℝ) / Nat.card k ^ d) atTop (𝓝 1) := by
  have : Finite k := IsGlobalFunctionField.finite F
  exact tendsto_mul_div_pow_of_sum_divisors Finite.one_lt_card
    (by simpa only [pointCount_def] using tendsto_pointCount_div_pow k F)

/-- The number of places of degree `d` tends to infinity. -/
theorem tendsto_placeCount_atTop : Tendsto (placeCount k F) atTop atTop := by
  have : Finite k := IsGlobalFunctionField.finite F
  exact tendsto_atTop_of_tendsto_mul_div_pow Finite.one_lt_card (tendsto_mul_placeCount_div_pow k F)

variable {k F} in
/-- **Many places of every large degree**: the number of places of degree `d` outside the finite set `S` tends to
infinity. -/
theorem tendsto_ncard_notMem_degree_eq_atTop {S : Set (Place k F)} (hS : S.Finite) :
    Tendsto (fun d ↦ {v : Place k F | v ∉ S ∧ v.degree = d}.ncard) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [(tendsto_placeCount_atTop k F).eventually_ge_atTop (S.ncard + n)] with d hd
  -- at most `S.ncard` of the places of degree `d` lie in `S`
  have h : {v : Place k F | v ∉ S ∧ v.degree = d} = {v | v.degree = d} \ S := by
    ext; simp [and_comm]
  rw [placeCount_def] at hd
  rw [h]
  exact (Nat.le_sub_of_add_le' hd).trans (Set.le_ncard_sdiff S _ hS)

variable {k F} in
/-- **Places of every large degree**: for every large `d` there is a place of degree `d` outside the finite set `S`. -/
theorem eventually_exists_notMem_degree_eq {S : Set (Place k F)} (hS : S.Finite) :
    ∀ᶠ d in atTop, ∃ v ∉ S, v.degree = d := by
  filter_upwards [(tendsto_ncard_notMem_degree_eq_atTop hS).eventually_gt_atTop 0] with d hd
  exact Set.nonempty_of_ncard_ne_zero hd.ne'

end Functoriality
