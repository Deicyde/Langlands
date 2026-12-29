/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.FiniteAlgebras
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Equations in truncated polynomial rings

Two theorems of the paper need all solutions of explicit equations in a truncated polynomial ring `k[t] / (tⁿ)`. A
solution is a pair of power series that satisfies the equations modulo a power of `t`. In both cases the terms of the
equations cannot cancel, because their orders have different residues modulo two or three, or because one derivative of
the equation is simpler than the equation. So the solutions are described by lower bounds for the orders of two linear
expressions, and they form a linear space.

* `pow_dvd_ideal27_iff`, `ideal27_equations_iff`, `forall_mem_ideal27_aeval_eq_zero_iff`: the two equations of the ideal
  `ideal27 c` of `Functoriality.Lemmas.FiniteAlgebras`, for a function `c` of order one; `forall_coeff_one_eq_zero_iff`
  says when they force the linear coefficient of the first unknown to vanish. Used for Theorem 21.10. The characteristic
  plays no role, and `t` can be a prime element of any domain.
* `X_pow_dvd_critical_iff`, `critical_equations_iff`, `exists_submodule_critical_equations`: the equations for the
  critical points of `b₅ x⁵ + b₃ y³ + δ c x³` in characteristic three, and the dimension of the space of solutions. Used
  for Theorem 33.2. The field need not be algebraically closed, it only has to contain one cube root.

Lower bounds for orders are written as divisibility by powers of `t`, and `m ⌈/⌉ e` is the quotient rounded up.
-/

@[expose] public section

open PowerSeries
open scoped Polynomial

namespace Functoriality

/-! ### Powers of a prime element -/

/-- Let `e ≥ 1`. A power `c ^ m` of a prime element divides `x ^ e` if and only if `c ^ ⌈m / e⌉` divides `x`. -/
theorem prime_pow_dvd_pow_iff {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R] {c : R} (hc : Prime c)
    {e : ℕ} (he : 0 < e) (m : ℕ) (x : R) : c ^ m ∣ x ^ e ↔ c ^ (m ⌈/⌉ e) ∣ x := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, emultiplicity_pow hc]
  cases emultiplicity c x with
  | top => simp [ENat.mul_top, he.ne']
  | coe a => norm_cast; exact (ceilDiv_le_iff_le_mul he).symm

/-! ### The equations of `ideal27` -/

/-- The case `t = c` of `pow_dvd_ideal27_iff`. -/
private theorem pow_dvd_ideal27_iff_self {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : Prime c) {n : ℕ}
    (hn : n ≠ 0) (u y : R) :
    c ^ n ∣ u * (y ^ 2 + c * u ^ 2) ∧ c ^ n ∣ y * (y ^ 2 + c * u ^ 2) + u ^ 12 ↔
      c ^ max 1 ((n - 1) ⌈/⌉ 3) ∣ u ∧ c ^ (n ⌈/⌉ 3) ∣ y := by
  have hle {l m : ℕ} (h : l ≤ m) (x z : R) (hx : x = c ^ m * z) : c ^ l ∣ x := (pow_dvd_pow c h).trans ⟨z, hx⟩
  simp only [Nat.ceilDiv_eq_add_pred_div]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hcube (j : ℕ) (x : R) (h : c ^ (3 * j + 1) ∣ x ^ 3) : c ^ (j + 1) ∣ x := by
      rwa [prime_pow_dvd_pow_iff hc three_pos, Nat.ceilDiv_eq_add_pred_div,
        show (3 * j + 1 + 3 - 1) / 3 = j + 1 by omega] at h
    have hu : c ∣ u := (hc.dvd_mul.1 ((dvd_pow_self c hn).trans h₁)).elim id fun h ↦
      hc.dvd_of_dvd_pow ((dvd_add_right (h.mul_left y)).1 ((dvd_pow_self c hn).trans h₂))
    -- if `c ^ j` divides `u` and `y`, the second equation gives one more factor `c` of `y`, and then the first one
    -- gives one more factor `c` of `u`
    have key (j : ℕ) : (3 * j < n + 3 → c ^ j ∣ y) ∧ (3 * j < n + 2 → c ^ j ∣ u) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hy (h : 3 * j < n) : c ^ (j + 1) ∣ y := by
          obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := And.intro (ih.1 (by omega)) (ih.2 (by omega))
          obtain ⟨u', hu'⟩ := hu
          have h₃ := hle (le_refl (3 * j + 1)) (y * (c * u ^ 2)) (b * a ^ 2) (by rw [ha, hb]; ring)
          have h₄ := hle (show 3 * j + 1 ≤ 11 * j + 1 by omega) (u ^ 11 * u) (a ^ 11 * u')
            (by nth_rw 1 [ha]; rw [hu']; ring)
          refine hcube j y ?_
          convert dvd_sub (dvd_sub ((pow_dvd_pow c h).trans h₂) h₃) h₄ using 1
          ring
        refine ⟨fun h ↦ hy (by omega), fun h ↦ hcube j u ((mul_dvd_mul_iff_left hc.ne_zero).1 ?_)⟩
        obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := And.intro (hy (by omega)) (ih.2 (by omega))
        have h₃ := hle (le_refl (3 * j + 2)) (u * y ^ 2) (a * b ^ 2) (by rw [ha, hb]; ring)
        convert dvd_sub ((pow_dvd_pow c (show 3 * j + 2 ≤ n by omega)).trans h₁) h₃ using 1 <;> ring
    refine ⟨?_, (key _).1 (by omega)⟩
    obtain h | h := max_choice 1 ((n - 1 + 3 - 1) / 3) <;> rw [h]
    exacts [by simpa using hu, (key _).2 (by omega)]
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    generalize hr : max 1 ((n - 1 + 3 - 1) / 3) = r
    generalize hs : (n + 3 - 1) / 3 = s
    rw [mul_add, mul_add]
    exact ⟨dvd_add (hle (show n ≤ r + 2 * s by omega) _ (a * b ^ 2) (by ring))
        (hle (show n ≤ 3 * r + 1 by omega) _ (a ^ 3) (by ring)),
      dvd_add (dvd_add (hle (show n ≤ 3 * s by omega) _ (b ^ 3) (by ring))
        (hle (show n ≤ s + 2 * r + 1 by omega) _ (b * a ^ 2) (by ring)))
        (hle (show n ≤ 12 * r by omega) _ (a ^ 12) (by ring))⟩

/-- Let `t` be a prime element of a domain, `c` a unit times `t`, and `n ≥ 1`. The two equations `u (y² + c u²) = 0` and
`y (y² + c u²) + u¹² = 0`, whose left-hand sides generate `ideal27 c`, hold modulo `tⁿ` if and only if `u` is divisible
by `t ^ max 1 ⌈(n - 1) / 3⌉` and `y` is divisible by `t ^ ⌈n / 3⌉`. For power series in `t` the hypothesis says that `c`
has order one. Used for Theorem 21.10. -/
theorem pow_dvd_ideal27_iff {R : Type*} [CommRing R] [IsDomain R] {t c : R} (ht : Prime t) (hc : Associated t c)
    {n : ℕ} (hn : n ≠ 0) (u y : R) :
    t ^ n ∣ u * (y ^ 2 + c * u ^ 2) ∧ t ^ n ∣ y * (y ^ 2 + c * u ^ 2) + u ^ 12 ↔
      t ^ max 1 ((n - 1) ⌈/⌉ 3) ∣ u ∧ t ^ (n ⌈/⌉ 3) ∣ y := by
  have h (m : ℕ) (x : R) : t ^ m ∣ x ↔ c ^ m ∣ x := hc.pow_pow.dvd_iff_dvd_left
  rw [h, h, h, h, pow_dvd_ideal27_iff_self (hc.prime_iff.1 ht) hn]

/-- The same statement for equations in `R / (tⁿ)`: with `t`, `c` and `n` as in `pow_dvd_ideal27_iff`, the solutions
`(u, y)` of `u (y² + c u²) = 0` and `y (y² + c u²) + u¹² = 0` in `R / (tⁿ)` are the pairs with `u` divisible by
`t ^ max 1 ⌈(n - 1) / 3⌉` and `y` divisible by `t ^ ⌈n / 3⌉`. Used for Theorem 21.10. -/
theorem ideal27_equations_iff {R : Type*} [CommRing R] [IsDomain R] {t c : R} (ht : Prime t) (hc : Associated t c)
    {n : ℕ} (hn : n ≠ 0) (u y : R ⧸ Ideal.span {t ^ n}) :
    u * (y ^ 2 + Ideal.Quotient.mk _ c * u ^ 2) = 0 ∧ y * (y ^ 2 + Ideal.Quotient.mk _ c * u ^ 2) + u ^ 12 = 0 ↔
      Ideal.Quotient.mk _ t ^ max 1 ((n - 1) ⌈/⌉ 3) ∣ u ∧ Ideal.Quotient.mk _ t ^ (n ⌈/⌉ 3) ∣ y := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- divisibility by powers of `t` up to the `n`-th one can be tested on representatives
  have hdvd {m : ℕ} (hm : m ≤ n) (x : R) :
      Ideal.Quotient.mk (Ideal.span {t ^ n}) t ^ m ∣ Ideal.Quotient.mk _ x ↔ t ^ m ∣ x := by
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ by simpa using map_dvd (Ideal.Quotient.mk (Ideal.span {t ^ n})) h⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at hw
    exact (dvd_sub_left (dvd_mul_right _ w)).1 ((pow_dvd_pow t hm).trans hw)
  rw [hdvd (by rw [Nat.ceilDiv_eq_add_pred_div]; omega), hdvd (by rw [Nat.ceilDiv_eq_add_pred_div]; omega),
    ← pow_dvd_ideal27_iff ht hc hn]
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_pow]

/-- With the notation of `ideal27_equations_iff`: the pair `(u, y)` is a point of the algebra `R[u, y] / ideal27 c` with
values in `R / (tⁿ)`, that is, all elements of the ideal vanish at `(u, y)`, if and only if `u` is divisible by
`t ^ max 1 ⌈(n - 1) / 3⌉` and `y` is divisible by `t ^ ⌈n / 3⌉`. Used for Theorem 21.10. -/
theorem forall_mem_ideal27_aeval_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {t c : R} (ht : Prime t)
    (hc : Associated t c) {n : ℕ} (hn : n ≠ 0) (u y : R ⧸ Ideal.span {t ^ n}) :
    (∀ p ∈ ideal27 c, MvPolynomial.aeval ![u, y] p = 0) ↔
      Ideal.Quotient.mk _ t ^ max 1 ((n - 1) ⌈/⌉ 3) ∣ u ∧ Ideal.Quotient.mk _ t ^ (n ⌈/⌉ 3) ∣ y := by
  rw [← ideal27_equations_iff ht hc hn]
  change ideal27 c ≤ RingHom.ker (MvPolynomial.aeval ![u, y] : MvPolynomial (Fin 2) R →ₐ[R] _).toRingHom ↔ _
  rw [ideal27, Ideal.span_le, Set.pair_subset_iff]
  simp [RingHom.mem_ker]

/-- Let `c` be a power series of order one over a field and `n ≥ 2`. The equations `u (y² + c u²) = 0` and
`y (y² + c u²) + u¹² = 0` modulo `tⁿ` force the coefficient of `t` in `u` to vanish if and only if `n ≥ 5`. Used for
Theorem 21.10. -/
theorem forall_coeff_one_eq_zero_iff {k : Type*} [Field k] {c : k⟦X⟧} (hc : c.order = 1) {n : ℕ} (hn : 2 ≤ n) :
    (∀ u y : k⟦X⟧, X ^ n ∣ u * (y ^ 2 + c * u ^ 2) → X ^ n ∣ y * (y ^ 2 + c * u ^ 2) + u ^ 12 → coeff 1 u = 0) ↔
      5 ≤ n := by
  have hcX : Associated X c := by
    have h := (order_eq_nat (n := 1)).1 (by exact_mod_cast hc)
    exact associated_X_iff.2 ⟨by simpa using h.2 0 one_pos, h.1.isUnit⟩
  simp only [← and_imp, pow_dvd_ideal27_iff prime_X hcX (show n ≠ 0 by omega), Nat.ceilDiv_eq_add_pred_div]
  refine ⟨fun h ↦ ?_, fun hn' u y hu ↦ X_pow_dvd_iff.1 hu.1 1 (by omega)⟩
  -- for `n ≤ 4` the pair `(t, 0)` is a solution
  by_contra! hn'
  simpa using h X 0 ⟨by rw [show max 1 ((n - 1 + 3 - 1) / 3) = 1 by omega, pow_one], dvd_zero _⟩

/-! ### Critical points in characteristic three -/

/-- The derivative of a power series that is divisible by `X ^ (n + 1)` is divisible by `X ^ n`. -/
private theorem X_pow_dvd_derivative {R : Type*} [CommRing R] {n : ℕ} {f : R⟦X⟧} (h : X ^ (n + 1) ∣ f) :
    X ^ n ∣ d⁄dX f := by
  simp only [X_pow_dvd_iff, coeff_derivative] at h ⊢
  exact fun m hm ↦ by rw [h (m + 1) (by omega), zero_mul]

/-- Let `k` be a field of characteristic three, let `c` be a power series with `c'(0) ≠ 0`, let `b₃` and `δ` be nonzero
constants, `b₅` any constant, and `τ` a constant with `b₃ τ³ = δ c(0)`. Two power series `x` and `y` satisfy `x⁴ = 0`
modulo `tᴺ` and `b₅ x⁵ + b₃ y³ + δ c x³ = 0` modulo `t²ᴺ` if and only if the order of `x` is at least `⌈(2N - 1) / 3⌉`
and the order of `y + τ x` is at least `⌈2N / 3⌉`. The second condition depends on `x` and `y` modulo `tᴺ` only, so the
equations do not depend on the choice of lifts. Used for Theorem 33.2. -/
theorem X_pow_dvd_critical_iff {k : Type*} [Field k] [CharP k 3] {c : k⟦X⟧} (hc : coeff 1 c ≠ 0) (b₅ : k)
    {b₃ δ τ : k} (hb₃ : b₃ ≠ 0) (hδ : δ ≠ 0) (hτ : b₃ * τ ^ 3 = δ * constantCoeff c) (N : ℕ) (x y : k⟦X⟧) :
    X ^ N ∣ x ^ 4 ∧ X ^ (2 * N) ∣ C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3 ↔
      X ^ ((2 * N - 1) ⌈/⌉ 3) ∣ x ∧ X ^ ((2 * N) ⌈/⌉ 3) ∣ y + C τ * x := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  have h3 : (3 : k⟦X⟧) = 0 := by rw [← map_ofNat C 3, CharP.ofNat_eq_zero k 3, map_zero]
  have hroot (m : ℕ) (f : k⟦X⟧) := prime_pow_dvd_pow_iff (prime_X (R := k)) three_pos m f
  have hCδ : IsUnit (C δ : k⟦X⟧) := hδ.isUnit.map C
  -- the first equation gives `x(0) = 0`, and the derivative `5 b₅ x⁴ x' + δ c' x³` of the second one gives the bound
  have hx (h₁ : X ^ N ∣ x ^ 4) (h₂ : X ^ (2 * N) ∣ C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3) (j : ℕ)
      (hj : 3 * j < 2 * N + 2) : X ^ j ∣ x := by
    have hc' : IsUnit (d⁄dX c) := by
      simpa [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] using hc
    induction j with
    | zero => simp
    | succ j ih =>
      obtain rfl | hj' := j.eq_zero_or_pos
      · simpa using prime_X.dvd_of_dvd_pow ((dvd_pow_self X hN.ne').trans h₁)
      have h₃ := X_pow_dvd_derivative ((pow_dvd_pow X (show 3 * j + 1 + 1 ≤ 2 * N by omega)).trans h₂)
      have h₄ : d⁄dX (C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3) =
          x ^ 4 * (C (5 * b₅) * d⁄dX x) + C δ * d⁄dX c * x ^ 3 := by
        simp only [map_add, Derivation.leibniz, derivative_C, derivative_pow, map_mul, map_ofNat, smul_eq_mul]
        push_cast
        linear_combination (C b₃ * y ^ 2 * d⁄dX y + C δ * c * x ^ 2 * d⁄dX x) * h3
      have h₅ : X ^ (3 * j + 1) ∣ x ^ 4 :=
        (pow_dvd_pow X (show _ ≤ j * 4 by omega)).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (ih (by omega)) 4)
      rw [h₄, dvd_add_right (h₅.mul_right _), (hCδ.mul hc').dvd_mul_left, hroot] at h₃
      exact (pow_dvd_pow X (by rw [Nat.ceilDiv_eq_add_pred_div]; omega)).trans h₃
  -- given the bound for `x`, the second equation says that `b₃ (y + τ x)³` vanishes
  obtain ⟨c₁, hc₁⟩ : X ∣ c - C (constantCoeff c) := X_dvd_iff.2 (by simp)
  have hP : C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3 =
      C b₃ * (y + C τ * x) ^ 3 + (x ^ 5 * C b₅ + x ^ 3 * X * (C δ * c₁)) := by
    have hτ' := congrArg (C : k → k⟦X⟧) hτ
    simp only [map_mul, map_pow] at hτ'
    linear_combination C δ * x ^ 3 * hc₁ - x ^ 3 * hτ' - C b₃ * (y ^ 2 * C τ * x + y * C τ ^ 2 * x ^ 2) * h3
  have hy (h : X ^ ((2 * N - 1) ⌈/⌉ 3) ∣ x) : X ^ N ∣ x ^ 4 ∧
      (X ^ (2 * N) ∣ C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3 ↔ X ^ ((2 * N) ⌈/⌉ 3) ∣ y + C τ * x) := by
    have hpow {l e : ℕ} (hl : l ≤ (2 * N - 1) ⌈/⌉ 3 * e) : X ^ l ∣ x ^ e :=
      (pow_dvd_pow X hl).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h e)
    rw [Nat.ceilDiv_eq_add_pred_div] at hpow
    have h₃ : X ^ (2 * N) ∣ x ^ 3 * X := by
      rw [← Nat.sub_add_cancel (show 1 ≤ 2 * N by omega), pow_succ]
      exact mul_dvd_mul_right (hpow (by omega)) X
    refine ⟨hpow (by omega), ?_⟩
    rw [hP, dvd_add_left (dvd_add ((hpow (by omega)).mul_right _) (h₃.mul_right _)),
      (hb₃.isUnit.map C).dvd_mul_left, hroot]
  have hr : 3 * ((2 * N - 1) ⌈/⌉ 3) < 2 * N + 2 := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
  exact ⟨fun h ↦ ⟨hx h.1 h.2 _ hr, (hy (hx h.1 h.2 _ hr)).2.1 h.2⟩, fun h ↦ ⟨(hy h.1).1, (hy h.1).2.2 h.2⟩⟩

/-- The critical equations of `P = b₅ x⁵ + b₃ y³ + δ c x³`, with `k`, `c`, `b₃`, `δ` and `τ` as in
`X_pow_dvd_critical_iff` and with `b₅ ≠ 0`. Both partial derivatives of `P` vanish modulo `tᴺ` at the pair `(x, y)`, and
`P` itself vanishes modulo `t²ᴺ`, if and only if the order of `x` is at least `⌈(2N - 1) / 3⌉` and the order of
`y + τ x` is at least `⌈2N / 3⌉`. Used for Theorem 33.2. -/
theorem critical_equations_iff {k : Type*} [Field k] [CharP k 3] {c : k⟦X⟧} (hc : coeff 1 c ≠ 0) {b₃ b₅ δ τ : k}
    (hb₃ : b₃ ≠ 0) (hb₅ : b₅ ≠ 0) (hδ : δ ≠ 0) (hτ : b₃ * τ ^ 3 = δ * constantCoeff c) (N : ℕ) (x y : k⟦X⟧) :
    let P : MvPolynomial (Fin 2) k⟦X⟧ := .C (C b₅) * .X 0 ^ 5 + .C (C b₃) * .X 1 ^ 3 + .C (C δ * c) * .X 0 ^ 3
    (∀ i, X ^ N ∣ MvPolynomial.eval ![x, y] (MvPolynomial.pderiv i P)) ∧ X ^ (2 * N) ∣ MvPolynomial.eval ![x, y] P ↔
      X ^ ((2 * N - 1) ⌈/⌉ 3) ∣ x ∧ X ^ ((2 * N) ⌈/⌉ 3) ∣ y + C τ * x := by
  intro P
  have h3 : (3 : k⟦X⟧) = 0 := by rw [← map_ofNat C 3, CharP.ofNat_eq_zero k 3, map_zero]
  -- the derivatives are `5 b₅ x⁴` and `0`, and `5 b₅` is a unit
  have h₀ : MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 0 P) = C (5 * b₅) * x ^ 4 := by
    simp [P, MvPolynomial.pderiv_X, h3, mul_left_comm, mul_assoc, map_ofNat C 5]
  have h₁ : MvPolynomial.eval ![x, y] (MvPolynomial.pderiv 1 P) = 0 := by
    simp [P, MvPolynomial.pderiv_X, h3]
  have h5 : (5 * b₅ : k) ≠ 0 := by
    rwa [show 5 * b₅ = -b₅ by linear_combination 2 * b₅ * CharP.ofNat_eq_zero k 3, neg_ne_zero]
  rw [← X_pow_dvd_critical_iff hc b₅ hb₃ hδ hτ, Fin.forall_fin_two, h₀, h₁, (h5.isUnit.map C).dvd_mul_left]
  simp [P]

/-- With `k`, `c`, `b₃`, `b₅`, `δ` and `τ` as in `X_pow_dvd_critical_iff`: the solutions of the two equations, as pairs
of elements of `k[t] / (tᴺ)`, form a `k`-linear space of dimension `⌊2N / 3⌋`. Used for Theorem 33.2. -/
theorem exists_submodule_critical_equations {k : Type*} [Field k] [CharP k 3] {c : k⟦X⟧} (hc : coeff 1 c ≠ 0) (b₅ : k)
    {b₃ δ τ : k} (hb₃ : b₃ ≠ 0) (hδ : δ ≠ 0) (hτ : b₃ * τ ^ 3 = δ * constantCoeff c) (N : ℕ) :
    ∃ W : Submodule k (AdjoinRoot (Polynomial.X ^ N : k[X]) × AdjoinRoot (Polynomial.X ^ N : k[X])),
      Module.finrank k W = 2 * N / 3 ∧ ∀ x y : k⟦X⟧, (jet k N x, jet k N y) ∈ W ↔
        X ^ N ∣ x ^ 4 ∧ X ^ (2 * N) ∣ C b₅ * x ^ 5 + C b₃ * y ^ 3 + C δ * c * x ^ 3 := by
  have hr : (2 * N - 1) ⌈/⌉ 3 ≤ N := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
  have hs : (2 * N) ⌈/⌉ 3 ≤ N := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
  have hrank (m : ℕ) : Module.finrank k (AdjoinRoot (Polynomial.X ^ m : k[X])) = m := by
    rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow m)).finrank, AdjoinRoot.powerBasis'_dim,
      Polynomial.natDegree_X_pow]
  let π {m : ℕ} (h : m ≤ N) := (AdjoinRoot.algHomOfDvd k (Polynomial.X ^ N : k[X]) _ (pow_dvd_pow _ h)).toLinearMap
  have hπ {m : ℕ} (h : m ≤ N) (f : k⟦X⟧) : π h (jet k N f) = jet k m f := algHomOfDvd_jet h f
  -- the linear map `(x, y) ↦ (x, y + τ x)` to the product of the truncations in the two degrees
  let Φ := ((π hr).comp (.fst k _ _)).prod ((π hs).comp (.snd k _ _ + τ • .fst k _ _))
  have hΦ (x y : k⟦X⟧) : Φ (jet k N x, jet k N y) = (jet k _ x, jet k _ (y + C τ * x)) := by
    change (π hr (jet k N x), π hs (jet k N y + τ • jet k N x)) = _
    rw [hπ hr, ← map_smul, ← map_add, hπ hs, smul_eq_C_mul]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := jet_surjective u
    obtain ⟨y, rfl⟩ := jet_surjective v
    exact ⟨(jet k N x, jet k N (y - C τ * x)), by rw [hΦ, sub_add_cancel]⟩
  refine ⟨LinearMap.ker Φ, ?_, fun x y ↦ ?_⟩
  · have h := Φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_prod, hrank, hrank, hrank] at h
    have := Nat.ceilDiv_eq_add_pred_div (2 * N - 1) 3
    have := Nat.ceilDiv_eq_add_pred_div (2 * N) 3
    obtain h | h | h : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
    all_goals omega
  · rw [X_pow_dvd_critical_iff hc b₅ hb₃ hδ hτ, LinearMap.mem_ker, hΦ, Prod.mk_eq_zero, jet_eq_zero_iff,
      jet_eq_zero_iff]

end Functoriality
