/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.FieldTheory.Finite.Polynomial
import TauCeti.FieldTheory.FunctionField.Divisor.Index
import TauCeti.FieldTheory.FunctionField.Zeta.ConstantExtension
import TauCeti.FieldTheory.FunctionField.Zeta.DivisorClass
import TauCeti.FieldTheory.FunctionField.Zeta.Value
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The zeta function of a global function field near its first pole

Let `F` be a global function field with field of constants `k = 𝔽_q`. Its zeta function is `Z(z) = ∑ A_n z ^ n`, where
`A_n` is the number of effective divisors of degree `n`; the series converges for `|z| < 1 / q`. This file shows:

* `zetaFunction_eq_exp`: `Z(z)` is the exponential of `∑ N_r z ^ r / r`, where `N_r` is the number of rational places
  over the extension of the constants of degree `r`.
* `prod_zetaFunction_mul`: the zeta function of an extension of the constants of degree `m` is the product of the
  functions `Z(ζ z)` over the `m`-th roots of unity `ζ`.
* `exists_divisor_degree_eq_one`: **F. K. Schmidt's theorem**, `F` has a divisor of degree one.
* `exists_tendsto_one_sub_mul_zetaFunction`: `Z` has a simple pole at `1 / q`.
* `exists_tendsto_zetaFunction`: for a root of unity `ζ ≠ 1` the function `Z` has a finite value at `ζ / q`, and this
  value is not zero.

The last statement is the analogue of the fact that the `L`-function of a nontrivial Dirichlet character does not
vanish at `1`. Its proof uses the extensions of the constants: the product of `Z(ζ z)` over all `m`-th roots of unity
`ζ` also has a simple pole at `1 / q`, because it is the zeta function of the extension of degree `m`, at `z ^ m`.
-/

@[expose] public section

open TauCeti Filter
open scoped Topology

namespace Functoriality

variable (k F : Type) [Field k] [Field F] [Algebra k F]

/-- The **zeta function** `Z(z) = ∑ A_n z ^ n` of a function field, as a function of a complex number `z`, where `A_n`
is the number of effective divisors of degree `n`. The series converges for `|z| < 1 / q`. -/
noncomputable def zetaFunction (z : ℂ) : ℂ :=
  ∑' n : ℕ, (effectiveDivisorCount k F n : ℂ) * z ^ n

variable [IsGlobalFunctionField k F]

include F in
/-- The number `q` of constants is greater than one. -/
private theorem one_lt_natCard_constants : (1 : ℝ) < Nat.card k := by
  have : Finite k := IsGlobalFunctionField.finite F
  exact_mod_cast Finite.one_lt_card

/-- The number of effective divisors of degree `n` is at most `C * q ^ n`. -/
private theorem exists_effectiveDivisorCount_mul_pow_le :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ∀ n, effectiveDivisorCount k F n * r ^ n ≤ C * (Nat.card k * r) ^ n := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  refine ⟨Divisor.classNumber hF * Nat.card k ^ Module.finrank k (algebraicClosure k F), fun r hr n ↦ ?_⟩
  calc effectiveDivisorCount k F n * r ^ n
    _ ≤ (Divisor.classNumber hF * Nat.card k ^ (n + Module.finrank k (algebraicClosure k F)) : ℕ) * r ^ n := by
        gcongr
        exact effectiveDivisorCount_le hF n
    _ = _ := by push_cast; ring

/-- The series of the zeta function converges absolutely for `|z| < 1 / q`. -/
private theorem summable_effectiveDivisorCount_mul_pow {r : ℝ} (h0 : 0 ≤ r) (hr : r < (Nat.card k : ℝ)⁻¹) :
    Summable fun n ↦ (effectiveDivisorCount k F n : ℝ) * r ^ n := by
  obtain ⟨C, hC⟩ := exists_effectiveDivisorCount_mul_pow_le k F
  have hq := zero_lt_one.trans (one_lt_natCard_constants k F)
  exact .of_nonneg_of_le (fun n ↦ by positivity) (hC r h0)
    ((summable_geometric_of_lt_one (by positivity) (by rwa [← lt_inv_mul_iff₀ hq, mul_one])).mul_left C)

/-- The recursion for the numbers of effective divisors, as the comparison of coefficients in the equation
`Z' = (∑ N_{r + 1} z ^ r) * Z`. -/
private theorem succ_mul_effectiveDivisorCount_succ (n : ℕ) :
    (n + 1) * effectiveDivisorCount k F (n + 1) =
      ∑ i ∈ Finset.range (n + 1), pointCount k F (i + 1) * effectiveDivisorCount k F (n - i) := by
  have : Finite k := IsGlobalFunctionField.finite F
  rw [mul_effectiveDivisorCount_eq_sum (IsGlobalFunctionField.isFunctionField k F),
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm 1]

/-- The series `∑ N_r z ^ r / r` converges absolutely for `|z| < 1 / q`, because `N_r ≤ r A_r`. -/
private theorem summable_norm_pointCount_div_mul_pow {r : ℝ} (h0 : 0 ≤ r) (hr : r < (Nat.card k : ℝ)⁻¹) :
    Summable fun n ↦ ‖(pointCount k F n / n : ℂ)‖ * r ^ n := by
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (summable_effectiveDivisorCount_mul_pow k F h0 hr)
  gcongr
  simp only [norm_div, Complex.norm_natCast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg n) (Nat.cast_nonneg _) ?_
  obtain _ | n := n
  · simp
  have h := Finset.single_le_sum (f := fun i ↦ pointCount k F (i + 1) * effectiveDivisorCount k F (n - i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ n)
  rw [← succ_mul_effectiveDivisorCount_succ, Nat.sub_self,
    effectiveDivisorCount_zero (IsGlobalFunctionField.isFunctionField k F), mul_one, mul_comm] at h
  exact_mod_cast h

/-- A power series that converges absolutely at a radius `ρ > |w|` can be differentiated term by term at `w`. -/
private theorem exists_hasDerivAt_tsum_mul_pow {c : ℕ → ℂ} {ρ : ℝ} (hc : Summable fun n ↦ ‖c n‖ * ρ ^ n) {w : ℂ}
    (hw : ‖w‖ < ρ) : ∃ s, HasDerivAt (fun z ↦ ∑' n, c n * z ^ n) s w ∧
      HasSum (fun n : ℕ ↦ (n + 1) * c (n + 1) * w ^ n) s := by
  have hle (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball 0 ρ) : ‖c n * z ^ n‖ ≤ ‖c n‖ * ρ ^ n := by
    rw [norm_mul, norm_pow]
    gcongr
    exact (mem_ball_zero_iff.1 hz).le
  have hd (n : ℕ) : DifferentiableOn ℂ (fun z ↦ c n * z ^ n) (Metric.ball 0 ρ) := by fun_prop
  rw [← mem_ball_zero_iff] at hw
  refine ⟨_, ((Complex.differentiableOn_tsum_of_summable_norm hc hd Metric.isOpen_ball hle).differentiableAt
    (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt, ?_⟩
  have := Complex.hasSum_deriv_of_summable_norm hc hd Metric.isOpen_ball hle hw
  rw [← hasSum_nat_add_iff' 1] at this
  simpa [mul_assoc, mul_left_comm] using this

/-- The zeta function is the exponential of `∑ N_r z ^ r / r`, where `N_r = ∑_{d ∣ r} d B_d` and `B_d` is the number of
places of degree `d`. In particular it has no zeros for `|z| < 1 / q`. -/
theorem zetaFunction_eq_exp {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    zetaFunction k F z = Complex.exp (∑' r : ℕ, (pointCount k F r : ℂ) * z ^ r / r) := by
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between hz
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  have hA := summable_effectiveDivisorCount_mul_pow k F hρ0.le hρ
  have hN := summable_norm_pointCount_div_mul_pow k F hρ0.le hρ
  simp_rw [mul_div_right_comm]
  set G : ℂ → ℂ := fun w ↦ ∑' r : ℕ, (pointCount k F r / r : ℂ) * w ^ r
  -- the function `Z exp (-G)` has the derivative zero for `|w| < ρ`
  have hderiv (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) :
      HasDerivAt (fun w ↦ zetaFunction k F w * Complex.exp (-G w)) 0 w := by
    rw [mem_ball_zero_iff] at hw
    obtain ⟨Z', hZ, hZ'⟩ := exists_hasDerivAt_tsum_mul_pow (c := fun n ↦ (effectiveDivisorCount k F n : ℂ))
      (by simpa using hA) hw
    obtain ⟨G', hG, hG'⟩ := exists_hasDerivAt_tsum_mul_pow hN hw
    -- the recursion for the numbers of effective divisors says that `Z' = G' Z`
    have h : Z' = G' * zetaFunction k F w := by
      have hs : Summable fun n ↦ ‖(effectiveDivisorCount k F n : ℂ) * w ^ n‖ := by
        simpa using summable_effectiveDivisorCount_mul_pow k F (norm_nonneg w) (hw.trans hρ)
      rw [← hZ'.tsum_eq, ← hG'.tsum_eq, zetaFunction,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hG'.summable.norm hs]
      refine tsum_congr fun n ↦ ?_
      have := congrArg (Nat.cast (R := ℂ)) (succ_mul_effectiveDivisorCount_succ k F n)
      push_cast at this
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← pow_mul_pow_sub w (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      push_cast
      field_simp
    convert! hZ.mul hG.neg.cexp using 1
    rw [h]
    change 0 = _ * _ * _ + zetaFunction k F w * _
    ring
  -- so it is constant, with the value `1` at `0`
  have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 ρ).isPreconnected
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hderiv w hw).deriv)
    (mem_ball_zero_iff.2 hzρ) (Metric.mem_ball_self hρ0)
  have hZ0 : zetaFunction k F 0 = 1 := by
    simp [zetaFunction, zero_pow_eq, effectiveDivisorCount_zero (IsGlobalFunctionField.isFunctionField k F)]
  have hG0 : G 0 = 0 := by simp [G, zero_pow_eq]
  rwa [hZ0, hG0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h

section ConstantExtension

variable {k F}
variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F'] [Finite k']

include k in
/-- A finite extension of the constants of a global function field is a global function field. -/
theorem IsGlobalFunctionField.of_constantCompositum_eq_top (h : constantCompositum F k' F' = ⊤) :
    IsGlobalFunctionField k' F' :=
  have : Finite k := finite F
  ⟨inferInstance, (isFunctionField k F).of_constantCompositum_eq_top h,
    (isIntegrallyClosedIn k F).of_constantCompositum_eq_top h⟩

/-- **The zeta function of an extension of the constants** of degree `m`: its value at `z ^ m` is the product of the
values `Z(ζ z)` over the `m`-th roots of unity `ζ`. -/
theorem prod_zetaFunction_mul (h : constantCompositum F k' F' = ⊤) {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    ∏ ζ ∈ Polynomial.nthRootsFinset (Module.finrank k k') (1 : ℂ), zetaFunction k F (ζ * z) =
      zetaFunction k' F' (z ^ Module.finrank k k') := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : IsGlobalFunctionField k' F' := IsGlobalFunctionField.of_constantCompositum_eq_top (k := k) (F := F) h
  have hcount (s : ℕ) : pointCount k' F' s = pointCount k F (Module.finrank k k' * s) :=
    pointCount_eq_pointCount_finrank_mul_of_constantCompositum_eq_top (IsGlobalFunctionField.isFunctionField k F)
      (IsGlobalFunctionField.isIntegrallyClosedIn k F) h s
  have hm : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  have hzm : ‖z ^ Module.finrank k k'‖ < (Nat.card k' : ℝ)⁻¹ := by
    rw [Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow, ← inv_pow, norm_pow]
    exact pow_lt_pow_left₀ hz (norm_nonneg z) hm
  generalize Module.finrank k k' = m at *
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω m := ⟨_, Complex.isPrimitiveRoot_exp m hm⟩
  have hnorm (i : ℕ) : ‖ω ^ i * z‖ < (Nat.card k : ℝ)⁻¹ := by simpa [hω.norm'_eq_one hm] using hz
  -- in the exponent, sum over the roots of unity first: `∑ ζ ^ r` is `m` if `m ∣ r`, and `0` otherwise
  have hs (i : ℕ) (_ : i ∈ Finset.range m) : Summable fun r : ℕ ↦ (pointCount k F r : ℂ) * (ω ^ i * z) ^ r / r := by
    refine (summable_norm_pointCount_div_mul_pow k F (norm_nonneg _) (hnorm i)).of_norm_bounded fun r ↦ ?_
    rw [mul_div_right_comm, norm_mul, norm_pow]
  have hsum (r : ℕ) : ∑ i ∈ Finset.range m, (pointCount k F r : ℂ) * (ω ^ i * z) ^ r / r =
      if m ∣ r then m * (pointCount k F r * z ^ r / r) else 0 := by
    simp_rw [mul_pow, ← pow_mul, mul_comm _ r, pow_mul]
    rw [← ite_zero_mul, ← hω.sum_range_pow_pow_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hω.prod_nthRootsFinset_eq_prod_range, zetaFunction_eq_exp k' F' hzm,
    Finset.prod_congr rfl fun i _ ↦ zetaFunction_eq_exp k F (hnorm i), ← Complex.exp_sum,
    ← Summable.tsum_finsetSum hs, tsum_congr hsum, ← (mul_right_injective₀ hm).tsum_eq fun r hr ↦ ?_]
  · refine congrArg Complex.exp (tsum_congr fun s ↦ ?_)
    rw [ite_eq_left (dvd_mul_right m s), hcount, pow_mul]
    push_cast
    field_simp
  · by_contra hr'
    exact hr (ite_eq_right fun ⟨s, hs⟩ ↦ hr' ⟨s, hs.symm⟩)

end ConstantExtension

/-- A function field over a finite field `k` has an extension of the constants of every degree `m ≥ 1`. -/
theorem exists_finrank_eq_and_constantCompositum_eq_top (k F : Type) [Field k] [Field F] [Algebra k F] [Finite k]
    {m : ℕ} (hm : m ≠ 0) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      Finite k' ∧ Module.finrank k k' = m ∧ constantCompositum F k' F' = ⊤ := by
  obtain ⟨F', k', _, _, _, _, h⟩ := exists_finiteDimensional_normal_splits_constantCompositum_eq_top F
    (.X ^ Nat.card k ^ m - .X : Polynomial k)
  exact ⟨F', k', Module.finite_of_finite k,
    (Polynomial.IsSplittingField.algEquiv k' _).toLinearEquiv.finrank_eq.trans
      (finrank_splittingField_X_pow_card_pow_sub_X hm), h⟩

/-- The zeta function grows at most like `1 / (1 - q |z|)`. -/
private theorem exists_norm_zetaFunction_le : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < (Nat.card k : ℝ)⁻¹ →
    (1 - Nat.card k * ‖z‖) * ‖zetaFunction k F z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_effectiveDivisorCount_mul_pow_le k F
  refine ⟨C, fun z hz ↦ ?_⟩
  have hqz : Nat.card k * ‖z‖ < 1 := by
    rwa [← lt_inv_mul_iff₀ (zero_lt_one.trans (one_lt_natCard_constants k F)), mul_one]
  rw [← le_div_iff₀' (sub_pos.2 hqz), div_eq_mul_inv]
  exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by positivity) hqz).mul_left C) fun n ↦ by
    simpa using hC ‖z‖ (norm_nonneg z) n

/-- For large `n` the number of effective divisors of degree `n` is `a * q ^ n - b`, provided that there are divisors of
degree `n`. This is the theorem of Riemann and Roch. -/
private theorem exists_effectiveDivisorCount_eq : ∃ a b : ℂ, a ≠ 0 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∃ D : Divisor k F, D.degree = n) → (effectiveDivisorCount k F n : ℂ) = a * Nat.card k ^ n - b := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hq0 : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hq1 : (Nat.card k : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hq.ne')
  have hh : (Divisor.classNumber hF : ℂ) ≠ 0 := by exact_mod_cast (Divisor.classNumber_pos hF).ne'
  refine ⟨Divisor.classNumber hF * Nat.card k / Nat.card k ^ genus k F / (Nat.card k - 1),
    Divisor.classNumber hF / (Nat.card k - 1), by positivity, 2 * genus k F, fun n hn ⟨D, hD⟩ ↦ ?_⟩
  have h := natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le hF
    (IsGlobalFunctionField.isIntegrallyClosedIn k F) (n := n) (by omega)
  rw [Divisor.natCard_preimage_degreeClass_singleton hF hD] at h
  have h' := congrArg (Nat.cast : ℕ → ℂ) h
  push_cast [Nat.cast_sub hq.le, Nat.cast_sub (Nat.one_le_pow _ _ (zero_lt_one.trans hq))] at h'
  have hpow : (Nat.card k : ℂ) ^ (n + 1 - genus k F) = Nat.card k ^ n * Nat.card k / Nat.card k ^ genus k F := by
    rw [eq_div_iff (pow_ne_zero _ hq0), ← pow_add, ← pow_succ]
    congr 1
    omega
  rw [hpow] at h'
  field_simp at h' ⊢
  linear_combination h'

/-- Let the coefficients of a power series be `a * q ^ n - b` for large `n`, where `q > 1`. For every `η` with
`|η| = 1`, its value at `η t`, multiplied by `1 - q η t`, has a limit when `t` tends to `1 / q` from below. For `η = 1`
the limit is `a`. -/
private theorem exists_tendsto_one_sub_mul_tsum {A : ℕ → ℂ} {q : ℝ} (hq : 1 < q) {a b : ℂ} {n₀ : ℕ}
    (hA : ∀ n ≥ n₀, A n = a * q ^ n - b) : ∃ L : ℂ → ℂ, L 1 = a ∧ ∀ η : ℂ, ‖η‖ = 1 →
      Tendsto (fun t : ℝ ↦ (1 - q * (η * t)) * ∑' n, A n * (η * t) ^ n) (𝓝[<] q⁻¹) (𝓝 (L η)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  -- the power series is the sum of two geometric series and a polynomial `P`
  let P (z : ℂ) : ℂ := ∑ n ∈ Finset.range n₀, (A n - a * q ^ n + b) * z ^ n
  let R (z : ℂ) : ℂ := a + (1 - q * z) * (P z - b * (1 - z)⁻¹)
  refine ⟨fun η ↦ R (η * (q⁻¹ : ℝ)), by simp [R, hq0.ne'], fun η hη ↦ Tendsto.congr' ?_ <|
    ContinuousAt.tendsto (f := fun t : ℝ ↦ R (η * t)) (x := q⁻¹) ?_ |>.mono_left nhdsWithin_le_nhds⟩
  · filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hq0)] with t ⟨ht0, ht⟩
    have hz : ‖η * t‖ = t := by rw [norm_mul, hη, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hz1 : ‖η * t‖ < 1 := hz.trans_lt (ht.trans (inv_lt_one_of_one_lt₀ hq))
    have hqz : ‖q * (η * t)‖ < 1 := by
      rw [norm_mul, hz, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rwa [← lt_inv_mul_iff₀ hq0, mul_one]
    have hsum : HasSum (fun n ↦ A n * (η * t) ^ n) (a * (1 - q * (η * t))⁻¹ - b * (1 - η * t)⁻¹ + P (η * t)) :=
      ((((hasSum_geometric_of_norm_lt_one hqz).mul_left a).sub ((hasSum_geometric_of_norm_lt_one hz1).mul_left b)).add
        (hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hA n (by simpa using hn)]; ring)).congr_fun fun n ↦ by ring
    have : 1 - q * (η * t) ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hqz
    rw [hsum.tsum_eq]
    linear_combination -a * mul_inv_cancel₀ this
  · have : 1 - η * (q⁻¹ : ℝ) ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have := congrArg norm h
      rw [norm_one, norm_mul, hη, one_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hq0).le] at this
      exact (inv_lt_one_of_one_lt₀ hq).ne' this
    fun_prop (disch := assumption)

/-- When `t` tends to `1 / q` from below, `t ^ m` tends to `1 / q ^ m` from below. -/
private theorem tendsto_pow_nhdsLT_inv {q : ℝ} (hq : 0 < q) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ t ^ m) (𝓝[<] q⁻¹) (𝓝[<] (q ^ m)⁻¹) := by
  rw [← inv_pow, ← nhdsWithin_Ioo_eq_nhdsLT (inv_pos.2 hq)]
  exact (continuous_pow m).continuousWithinAt.tendsto_nhdsWithin fun t ht ↦ pow_lt_pow_left₀ ht.2 ht.1.le hm

/-- **F. K. Schmidt's theorem**: a global function field has a divisor of degree one. -/
theorem exists_divisor_degree_eq_one : ∃ D : Divisor k F, D.degree = 1 := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hq := one_lt_natCard_constants k F
  have hq0 : (0 : ℝ) < Nat.card k := zero_lt_one.trans hq
  -- the degrees of the divisors are the multiples of the index `d ≥ 1`; suppose that `d ≥ 2`
  refine index_eq_one_iff.1 (by_contra fun hd1 ↦ ?_)
  have hd (n : ℕ) : (∃ D : Divisor k F, D.degree = n) ↔ index k F ∣ n := by
    rw [← index_dvd_iff_exists_degree_eq hF, Int.natCast_dvd_natCast]
  have hd0 : index k F ≠ 0 := (index_pos hF).ne'
  generalize index k F = d at *
  have hd2 : d - 1 ≠ 0 := by omega
  have hzero (n : ℕ) (hn : ¬ d ∣ n) : effectiveDivisorCount k F n = 0 := by
    have : {D : Divisor k F | 0 ≤ D ∧ D.degree = n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun D hD ↦ hn ((hd n).1 ⟨D, hD.2⟩)
    rw [effectiveDivisorCount_def, this, Set.ncard_empty]
  -- since `A_n = 0` for `d ∤ n`, the zeta function of the extension of the constants of degree `d` is `Z(z) ^ d` at
  -- `z ^ d`, and so `(1 - (q z) ^ d) Z(z) ^ d` is bounded
  obtain ⟨F', k', _, hk', htop⟩ := exists_finrank_eq_and_constantCompositum_eq_top k F hd0
  have := IsGlobalFunctionField.of_constantCompositum_eq_top (k := k) htop
  have hcard : (Nat.card k' : ℝ) = Nat.card k ^ d := by rw [Module.natCard_eq_pow_finrank (K := k), hk', Nat.cast_pow]
  have hpow {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) : zetaFunction k' F' (z ^ d) = zetaFunction k F z ^ d := by
    rw [← hk', ← prod_zetaFunction_mul htop hz, hk', Finset.prod_congr rfl (g := fun _ ↦ zetaFunction k F z),
      Finset.prod_const, (Complex.isPrimitiveRoot_exp d hd0).card_nthRootsFinset]
    refine fun ζ hζ ↦ tsum_congr fun n ↦ ?_
    by_cases hn : d ∣ n
    · obtain ⟨j, rfl⟩ := hn
      rw [mul_pow, pow_mul ζ, (Polynomial.mem_nthRootsFinset hd0.bot_lt _).1 hζ, one_pow, one_mul]
    · simp [hzero n hn]
  obtain ⟨C, hC⟩ := exists_norm_zetaFunction_le k' F'
  -- by the formula for `A_n`, the function `(1 - (q t) ^ d) Z(t)` has a limit `a ≠ 0` at `1 / q`
  obtain ⟨a, b, ha, n₀, hab⟩ := exists_effectiveDivisorCount_eq k F
  obtain ⟨L, rfl, hL⟩ := exists_tendsto_one_sub_mul_tsum
    (A := fun j ↦ (effectiveDivisorCount k F (d * j) : ℂ)) (one_lt_pow₀ hq hd0) (n₀ := n₀) (a := a) (b := b)
    fun j hj ↦ by
      rw [hab (d * j) (hj.le.trans (Nat.le_mul_of_pos_left j hd0.bot_lt)) ((hd _).2 (dvd_mul_right d j))]
      push_cast
      rw [pow_mul]
  have hlim : Tendsto (fun t : ℝ ↦ ((1 - (Nat.card k * t) ^ d : ℝ) : ℂ) * zetaFunction k F t)
      (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 (L 1)) := by
    refine ((hL 1 norm_one).comp (tendsto_pow_nhdsLT_inv hq0 hd0)).congr fun t ↦ ?_
    rw [zetaFunction, ← (mul_right_injective₀ hd0).tsum_eq fun n hn ↦ ?_]
    · simp [pow_mul, mul_pow]
    · by_contra hn'
      exact hn (by simp [hzero n fun ⟨j, hj⟩ ↦ hn' ⟨j, hj.symm⟩])
  -- for `d ≥ 2` this is a contradiction
  have hle : ∀ᶠ t : ℝ in 𝓝[<] (Nat.card k : ℝ)⁻¹, ‖((1 - (Nat.card k * t) ^ d : ℝ) : ℂ) * zetaFunction k F t‖ ^ d ≤
      (1 - (Nat.card k * t) ^ d) ^ (d - 1) * C := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hq0)] with t ⟨ht0, ht⟩
    have hz : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hu : 0 ≤ 1 - (Nat.card k * t) ^ d :=
      sub_nonneg.2 (pow_le_one₀ (by positivity) (by rw [← le_inv_mul_iff₀ hq0, mul_one]; exact ht.le))
    have h := hC (t ^ d) (by
      rw [norm_pow, hz, hcard, ← inv_pow]
      exact pow_lt_pow_left₀ ht ht0.le hd0)
    rw [hpow (hz.trans_lt ht), norm_pow, norm_pow, hz, hcard, ← mul_pow] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, mul_pow, ← pow_sub_one_mul hd0 (1 - _), mul_assoc]
    gcongr
  have hlim' : Tendsto (fun t : ℝ ↦ (1 - (Nat.card k * t) ^ d) ^ (d - 1) * C) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - (Nat.card k * t) ^ d) ^ (d - 1) * C).tendsto' _ _
      (by simp [hq0.ne', hd2])).mono_left nhdsWithin_le_nhds
  exact (pow_pos (norm_pos_iff.2 ha) d).not_ge (le_of_tendsto_of_tendsto (hlim.norm.pow d) hlim' hle)

/-- On every ray, `1 - q z` times the zeta function has a limit where the ray meets the circle `|z| = 1 / q`. The limit
at `1 / q` is not zero. -/
private theorem exists_tendsto_one_sub_mul_zetaFunction_mul : ∃ L : ℂ → ℂ, L 1 ≠ 0 ∧ ∀ η : ℂ, ‖η‖ = 1 →
    Tendsto (fun t : ℝ ↦ (1 - Nat.card k * (η * t)) * zetaFunction k F (η * t)) (𝓝[<] (Nat.card k : ℝ)⁻¹)
      (𝓝 (L η)) := by
  obtain ⟨D, hD⟩ := exists_divisor_degree_eq_one k F
  obtain ⟨a, b, ha, n₀, hab⟩ := exists_effectiveDivisorCount_eq k F
  obtain ⟨L, rfl, hL⟩ := exists_tendsto_one_sub_mul_tsum (A := fun n ↦ (effectiveDivisorCount k F n : ℂ))
    (one_lt_natCard_constants k F) fun n hn ↦ hab n hn ⟨n • D, by simp [hD]⟩
  exact ⟨L, ha, hL⟩

/-- The zeta function has a simple pole at `1 / q`. -/
theorem exists_tendsto_one_sub_mul_zetaFunction :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun t : ℝ ↦ (1 - Nat.card k * t : ℂ) * zetaFunction k F t)
      (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 L) := by
  obtain ⟨L, hL1, hL⟩ := exists_tendsto_one_sub_mul_zetaFunction_mul k F
  exact ⟨L 1, hL1, by simpa using hL 1 norm_one⟩

/-- For a root of unity `ζ ≠ 1` the zeta function has a finite and nonzero limit at `ζ / q`. -/
theorem exists_tendsto_zetaFunction {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : ζ ^ n = 1) (hζ' : ζ ≠ 1) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun t : ℝ ↦ zetaFunction k F (ζ * t)) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 L) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hq0 : (0 : ℝ) < Nat.card k := zero_lt_one.trans (one_lt_natCard_constants k F)
  have hmem {η : ℂ} : η ∈ Polynomial.nthRootsFinset n (1 : ℂ) ↔ η ^ n = 1 := Polynomial.mem_nthRootsFinset hn.bot_lt _
  -- the zeta function has a finite limit at `η / q` for every root of unity `η ≠ 1`
  obtain ⟨L, hL1, hL⟩ := exists_tendsto_one_sub_mul_zetaFunction_mul k F
  have hlim (η : ℂ) (hη : η ∈ (Polynomial.nthRootsFinset n (1 : ℂ)).erase 1) :
      Tendsto (fun t : ℝ ↦ zetaFunction k F (η * t)) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 (L η / (1 - η))) := by
    obtain ⟨hη1, hη⟩ := Finset.mem_erase.1 hη
    have h0 : 1 - η ≠ 0 := sub_ne_zero.2 hη1.symm
    have hden : Tendsto (fun t : ℝ ↦ (1 - Nat.card k * (η * t) : ℂ)) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 (1 - η)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - Nat.card k * (η * t) : ℂ)).tendsto' _ _
        (by simp [mul_left_comm])).mono_left nhdsWithin_le_nhds
    refine ((hL η (Complex.norm_eq_one_of_pow_eq_one (hmem.1 hη) hn)).div hden h0).congr' ?_
    filter_upwards [hden.eventually_ne h0] with t ht using mul_div_cancel_left₀ _ ht
  -- the product over all `η` is the zeta function of the extension of the constants of degree `n`, with a simple pole
  obtain ⟨F', k', _, hk', htop⟩ := exists_finrank_eq_and_constantCompositum_eq_top k F hn
  have := IsGlobalFunctionField.of_constantCompositum_eq_top (k := k) htop
  obtain ⟨L', hL', hlim'⟩ := exists_tendsto_one_sub_mul_zetaFunction k' F'
  rw [Module.natCard_eq_pow_finrank (K := k), hk'] at hlim'
  push_cast at hlim'
  have hsum : Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range n, (Nat.card k * t : ℂ) ^ i) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 n) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ∑ i ∈ Finset.range n, (Nat.card k * t : ℂ) ^ i).tendsto' _ _
      (by simp)).mono_left nhdsWithin_le_nhds
  have h := tendsto_nhds_unique ((hsum.mul (hL 1 norm_one)).mul (tendsto_finsetProd _ hlim)) <|
    (hlim'.comp (tendsto_pow_nhdsLT_inv hq0 hn)).congr' <| by
      filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hq0)] with t ⟨ht0, ht⟩
      have hz : ‖(t : ℂ)‖ < (Nat.card k : ℝ)⁻¹ := by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hprod := prod_zetaFunction_mul (k := k) (F := F) htop hz
      rw [hk', ← Finset.mul_prod_erase _ _ (hmem.2 (one_pow n))] at hprod
      rw [Function.comp_apply, Complex.ofReal_pow, ← hprod, ← mul_pow, ← geom_sum_mul_neg]
      ring
  have hζ : ζ ∈ (Polynomial.nthRootsFinset n (1 : ℂ)).erase 1 := Finset.mem_erase.2 ⟨hζ', hmem.2 hζ⟩
  exact ⟨_, fun h0 ↦ hL' (by rw [← h, Finset.prod_eq_zero hζ h0, mul_zero]), hlim ζ hζ⟩

end Functoriality
