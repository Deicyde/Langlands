/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Laurent polynomials that are bounded at the powers of a uniformizer

Let `R` be a discrete valuation ring with the fraction field `K` and the uniformizer `ϖ`, and let `P` be a Laurent
polynomial over `K`.

* `coeff_eq_zero_of_forall_laurentEval_eq`: if `P(ϖ ^ n) ∈ R` for all `n : ℕ`, then `P` has no negative powers of the
  variable.
* `eq_C_of_forall_laurentEval_eq`: if `P(ϖ ^ n) ∈ R` for all `n : ℤ`, then `P` is constant.

The coefficients of `P` need not lie in `R`, and there is no condition on the residue field of `R`.
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ϖ : R}

/-- If the value of a polynomial `f` at every power `ϖ ^ n` of the uniformizer is divisible by `(ϖ ^ n) ^ N`, then
`X ^ N` divides `f`. -/
private theorem X_pow_dvd_of_forall_eval_eq (hϖ : Irreducible ϖ) {f : Polynomial K} {N : ℕ}
    (hf : ∀ n : ℕ, ∃ c : R, f.eval (algebraMap R K (ϖ ^ n)) = algebraMap R K ((ϖ ^ n) ^ N * c)) :
    Polynomial.X ^ N ∣ f := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    -- divide `f` by `X ^ d` and multiply the quotient `g` by a common denominator `b` of its coefficients
    obtain ⟨g, rfl⟩ := Polynomial.X_pow_dvd_iff.mpr fun e he ↦ ih e he (he.trans hd)
    obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    have h₀ : (Polynomial.X ^ d * g).coeff d = g.coeff 0 := by simpa using Polynomial.coeff_X_pow_mul g d 0
    rw [h₀, ← IsFractionRing.coeff_integerNormalization_eq_zero_iff (A := R)]
    generalize IsLocalization.integerNormalization (nonZeroDivisors R) g = q at hb ⊢
    -- the constant coefficient of `q = b g` is divisible by all powers of `ϖ`
    by_contra h₁
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hϖ.not_isUnit h₁
    refine hn ?_
    obtain ⟨c, hc⟩ := hf (n + 1)
    have hne : algebraMap R K (ϖ ^ (n + 1)) ≠ 0 := by simp [hϖ.ne_zero]
    have hq : q.eval (ϖ ^ (n + 1)) = (ϖ ^ (n + 1)) ^ (N - d) * (b * c) := by
      refine IsFractionRing.injective R K (mul_left_cancel₀ (pow_ne_zero d hne) ?_)
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hb, Polynomial.eval_smul, Algebra.smul_def,
        mul_left_comm]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hc
      rw [hc, ← map_pow, ← map_mul, ← map_mul, ← mul_assoc (_ ^ d), ← pow_add, Nat.add_sub_cancel' hd.le, mul_left_comm]
    have h₂ := Polynomial.sub_dvd_eval_sub (ϖ ^ (n + 1)) 0 q
    rw [sub_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h₂
    refine (dvd_sub_right ?_).mp h₂
    rw [hq]
    exact (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hd)).mul_right _

/-- A Laurent polynomial with integral values at the powers `ϖ ^ n` of the uniformizer with `n : ℕ` has no negative
powers of the variable. -/
theorem coeff_eq_zero_of_forall_laurentEval_eq (hϖ : Irreducible ϖ) {u : Kˣ} (hu : (u : K) = algebraMap R K ϖ)
    {P : LaurentPolynomial K} (hP : ∀ n : ℕ, ∃ c : R, laurentEval (R := K) (u ^ n) P = algebraMap R K c) {i : ℤ}
    (hi : i < 0) : P.coeff i = 0 := by
  -- `T ^ N P` is a polynomial `f` for some `N`, and `T ^ N` divides `f`
  obtain ⟨N, f, hf⟩ := P.exists_T_pow
  obtain ⟨g, rfl⟩ := X_pow_dvd_of_forall_eval_eq hϖ (f := f) (N := N) fun n ↦ by
    obtain ⟨c, hc⟩ := hP n
    refine ⟨c, ?_⟩
    have h := congrArg (laurentEval (R := K) (u ^ n)) hf
    rw [laurentEval_toLaurent, map_mul, hc, laurentEval_T, Polynomial.coe_aeval_eq_eval] at h
    simpa [hu, mul_comm] using h
  rw [map_mul, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, mul_comm] at hf
  rw [← (LaurentPolynomial.isUnit_T N).mul_right_cancel hf]
  exact LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg g hi

/-- **A Laurent polynomial with integral values at all integral powers of the uniformizer is constant.** -/
theorem eq_C_of_forall_laurentEval_eq (hϖ : Irreducible ϖ) {u : Kˣ} (hu : (u : K) = algebraMap R K ϖ)
    {P : LaurentPolynomial K} (hP : ∀ n : ℤ, ∃ c : R, laurentEval (R := K) (u ^ n) P = algebraMap R K c) :
    P = LaurentPolynomial.C (P.coeff 0) := by
  ext i
  obtain hi | rfl | hi := lt_trichotomy i 0
  · rw [coeff_eq_zero_of_forall_laurentEval_eq hϖ hu (fun n ↦ by simpa using hP n) hi]
    simp [hi.ne]
  · simp
  · have h := coeff_eq_zero_of_forall_laurentEval_eq hϖ hu (P := P.invert)
      (fun n ↦ by simpa [laurentEval_invert] using hP (-n)) (neg_neg_of_pos hi)
    rw [LaurentPolynomial.invert_apply, neg_neg] at h
    simp [h, hi.ne']

end Functoriality
