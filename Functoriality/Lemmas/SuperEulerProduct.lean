/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.EulerTransform

/-!
# Euler products with signs

Let `L` be a graded Lie superalgebra whose component of degree `d ≥ 1` has the finite dimension `l d`, and is even or
odd as `d` is. By the theorem of Poincaré, Birkhoff and Witt the Hilbert series of its enveloping algebra is the product
of `(1 + X ^ d) ^ (l d)` over the odd `d` and of `(1 - X ^ d) ^ (-l d)` over the even `d`. This file contains the formal
properties of such products in `ℤ⟦X⟧`, for arbitrary natural numbers `l d`: they converge, the exponents are unique
(`Functoriality.eq_of_hasProd_superEulerFactor`), and they are determined by the logarithmic derivative through Möbius
inversion (`Functoriality.natCast_mul_eq_sum_moebius_of_hasProd_superEulerFactor`). A power series with constant term
`1` has such a factorization if the numbers which Möbius inversion gives are not negative
(`Functoriality.exists_hasProd_superEulerFactor`).

The substitution of `-X` for `X` changes the product into an Euler product without signs, `∏ (1 - X ^ d) ^ (-e d)` with
`e d = (-1) ^ d * l d`, and for these the theory of the Euler transform is available.

These results are used for the numbers `l d` in Theorems 37.4, 42.3, 42.10 and 42.11; see
`Functoriality/Lemmas/EulerProductE8.lean`.
-/

@[expose] public section

open PowerSeries
open scoped ArithmeticFunction.Moebius PowerSeries.WithPiTopology

namespace Functoriality

/-- The factor of degree `d` in the Hilbert series of the enveloping algebra of a graded Lie superalgebra, if the
component of degree `d` has dimension `k` and the parity of the degree is the parity in the superalgebra: this is
`(1 + X ^ d) ^ k` if `d` is odd, and `(1 - X ^ d) ^ (-k)` if `d` is even. -/
noncomputable def superEulerFactor (d : ℕ+) (k : ℕ) : ℤ⟦X⟧ :=
  if Even (d : ℕ) then invOfUnit (1 - X ^ (d : ℕ)) 1 ^ k else (1 + X ^ (d : ℕ)) ^ k

/-- The substitution of `-X` for `X` changes the factor of degree `d` to `(1 - X ^ d) ^ (-(-1) ^ d * k)`, for both
parities of `d`. -/
theorem evalNegHom_superEulerFactor (d : ℕ+) (k : ℕ) :
    evalNegHom (superEulerFactor d k) = expand d d.ne_zero ↑(invOneSubPow ℤ 1 ^ ((-1) ^ (d : ℕ) * k : ℤ)) := by
  unfold superEulerFactor
  split_ifs with hd
  · have h : evalNegHom (invOfUnit (1 - X ^ (d : ℕ)) 1 : ℤ⟦X⟧) = invOfUnit (1 - X ^ (d : ℕ)) 1 := by
      have h1 : (1 - X ^ (d : ℕ) : ℤ⟦X⟧) * invOfUnit (1 - X ^ (d : ℕ)) 1 = 1 := mul_invOfUnit _ _ (by simp)
      refine left_inv_eq_right_inv ?_ h1
      have h2 := congrArg evalNegHom h1
      rwa [map_mul, map_sub, map_one, map_pow, evalNegHom_X, hd.neg_pow, mul_comm] at h2
    rw [map_pow, h, hd.neg_one_pow, one_mul, expand_invOneSubPow_zpow_natCast]
  · rw [(Nat.not_even_iff_odd.1 hd).neg_one_pow, neg_one_mul, expand_invOneSubPow_zpow_neg_natCast, map_pow, map_add,
      map_one, map_pow, evalNegHom_X, (Nat.not_even_iff_odd.1 hd).neg_pow, sub_eq_add_neg]

/-- The substitution of `-X` for `X` is an involution. -/
private theorem evalNegHom_evalNegHom (f : ℤ⟦X⟧) : evalNegHom (evalNegHom f) = f := by
  ext n
  simp [evalNegHom, ← mul_assoc, ← mul_pow]

/-- An Euler product with signs is an ordinary Euler product after the substitution of `-X` for `X`. -/
theorem hasProd_superEulerFactor_iff {l : ℕ → ℕ} {f : ℤ⟦X⟧} :
    HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f ↔
      HasProd (fun d : ℕ+ ↦ expand d d.ne_zero ↑(invOneSubPow ℤ 1 ^ ((-1) ^ (d : ℕ) * l d : ℤ))) (evalNegHom f) := by
  simp only [← evalNegHom_superEulerFactor]
  refine ⟨fun h ↦ h.map evalNegHom (WithPiTopology.continuous_coe_rescale (-1 : ℤ)), fun h ↦ ?_⟩
  simpa [Function.comp_def, evalNegHom_evalNegHom] using
    h.map (evalNegHom (A := ℤ)) (WithPiTopology.continuous_coe_rescale (-1 : ℤ))

/-- The Euler product with signs converges for all exponents. -/
theorem multipliable_superEulerFactor (l : ℕ → ℕ) : Multipliable fun d : ℕ+ ↦ superEulerFactor d (l d) := by
  obtain ⟨f, hf⟩ := multipliable_expand_invOneSubPow_zpow fun d ↦ (-1) ^ d * (l d : ℤ)
  exact ⟨evalNegHom f, hasProd_superEulerFactor_iff.2 (by rwa [evalNegHom_evalNegHom])⟩

/-- **The exponents of an Euler product with signs are unique.** -/
theorem eq_of_hasProd_superEulerFactor {l l' : ℕ → ℕ} {f : ℤ⟦X⟧}
    (h : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f) (h' : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l' d)) f)
    {d : ℕ} (hd : d ≠ 0) : l d = l' d := by
  have := eq_of_hasProd_expand_invOneSubPow_zpow (e := fun d ↦ (-1) ^ d * (l d : ℤ))
    (e' := fun d ↦ (-1) ^ d * (l' d : ℤ)) (hasProd_superEulerFactor_iff.1 h) (hasProd_superEulerFactor_iff.1 h') hd
  simpa using this

/-- **The logarithmic derivative of an Euler product with signs.** -/
theorem X_mul_derivative_eq_mul_of_hasProd_superEulerFactor {l : ℕ → ℕ} {f : ℤ⟦X⟧}
    (h : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f) :
    X * d⁄dX f = f * mk fun m ↦ ∑ d ∈ m.divisors, (-1) ^ (m + d) * (d * l d : ℤ) := by
  have h1 := congrArg evalNegHom <| X_mul_derivative_eq_mul_of_hasProd
    (e := fun d ↦ (-1) ^ d * (l d : ℤ)) (hasProd_superEulerFactor_iff.1 h)
  rw [evalNegHom_X_mul_derivative, map_mul, evalNegHom_evalNegHom] at h1
  rw [h1]
  congr 1
  ext m
  simp only [evalNegHom, coeff_rescale, coeff_mk, Finset.mul_sum, pow_add]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- The constant term of an Euler product with signs is `1`. -/
theorem constantCoeff_of_hasProd_superEulerFactor {l : ℕ → ℕ} {f : ℤ⟦X⟧}
    (h : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f) : constantCoeff f = 1 := by
  refine (h.map constantCoeff (WithPiTopology.continuous_constantCoeff ℤ)).unique ?_
  have (d : ℕ+) : constantCoeff (superEulerFactor d (l d)) = 1 := by
    unfold superEulerFactor
    split_ifs <;> simp
  simp [Function.comp_def, this]

/-- **The exponents of an Euler product with signs, from its logarithmic derivative** by Möbius inversion. -/
theorem natCast_mul_eq_sum_moebius_of_hasProd_superEulerFactor {l : ℕ → ℕ} {f : ℤ⟦X⟧} {N : ℕ → ℤ}
    (h : HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f) (hN : X * d⁄dX f = f * mk N) (m : ℕ) :
    (m * l m : ℤ) = ∑ d ∈ m.divisors, (-1) ^ (m + m / d) * (μ d * N (m / d)) := by
  have h1 := natCast_mul_eq_sum_moebius_mul_of_hasProd (e := fun d ↦ (-1) ^ d * (l d : ℤ))
    (N := fun n ↦ (-1) ^ n * N n) (hasProd_superEulerFactor_iff.1 h) (by
      rw [← evalNegHom_X_mul_derivative, hN, map_mul]
      congr 1
      ext n
      simp [evalNegHom]) m
  calc (m * l m : ℤ) = (-1) ^ m * (m * ((-1) ^ m * l m)) := by
        rw [mul_left_comm (m : ℤ), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = _ := by
        rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- **Existence of the factorization.** A power series with integer coefficients and constant term `1` is an Euler
product with signs whose exponents are natural numbers, if the sums that give the exponents by Möbius inversion of the
logarithmic derivative are not negative. -/
theorem exists_hasProd_superEulerFactor {f : ℤ⟦X⟧} {N : ℕ → ℤ} (hf : constantCoeff f = 1)
    (hN : X * d⁄dX f = f * mk N) (h : ∀ m, 0 ≤ ∑ d ∈ m.divisors, (-1) ^ (m + m / d) * (μ d * N (m / d))) :
    ∃ l : ℕ → ℕ, HasProd (fun d : ℕ+ ↦ superEulerFactor d (l d)) f := by
  obtain ⟨e, he⟩ := exists_hasProd_expand_invOneSubPow_zpow (f := evalNegHom f) (by
    rw [evalNegHom, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hf])
  have h1 (d : ℕ+) : 0 ≤ (-1) ^ (d : ℕ) * e d := by
    have h2 := natCast_mul_eq_sum_moebius_mul_of_hasProd (N := fun n ↦ (-1) ^ n * N n) he (by
      rw [← evalNegHom_X_mul_derivative, hN, map_mul]
      congr 1
      ext n
      simp [evalNegHom]) d
    refine nonneg_of_mul_nonneg_right (a := (d : ℤ)) ((h d).trans_eq ?_) (by exact_mod_cast d.pos)
    rw [mul_left_comm, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℕ, ∀ d : ℕ+, (l d : ℤ) = (-1) ^ (d : ℕ) * e d :=
    ⟨fun d ↦ ((-1) ^ d * e d).toNat, fun d ↦ Int.toNat_of_nonneg (h1 d)⟩
  refine ⟨l, hasProd_superEulerFactor_iff.2 (he.congr_fun fun d ↦ ?_)⟩
  rw [hl, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The Euler product with signs over the degrees with a property `p` is the Euler product over all degrees, where the
exponents of the other degrees are replaced by `0`. -/
theorem hasProd_subtype_superEulerFactor_iff {l : ℕ → ℕ} {f : ℤ⟦X⟧} (p : ℕ → Prop) [DecidablePred p] :
    HasProd (fun d : {d : ℕ+ // p d} ↦ superEulerFactor d (l (d : ℕ+))) f ↔
      HasProd (fun d : ℕ+ ↦ superEulerFactor d (if p d then l d else 0)) f := by
  have h := hasProd_subtype_iff_mulIndicator (f := fun d : ℕ+ ↦ superEulerFactor d (l d))
    (s := {d : ℕ+ | p d}) (a := f)
  refine h.trans (iff_of_eq ?_)
  congr 1
  ext1 d
  by_cases hd : p d
  · simp [hd]
  · simp [hd, superEulerFactor]

end Functoriality
