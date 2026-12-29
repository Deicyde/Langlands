/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Functoriality.Lemmas.WeightedWords
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Sums over the partitions of `n` with a given number of parts

For a sequence of real numbers `l q ≥ 0` consider the sum

  `S(n, r) = ∑ n! * ∏ q, (l q) ^ (m q) / ((q!) ^ (m q) * (m q)!)`

over the partitions of `n` into `n - r` parts, where `m q` is the number of parts of size `q`. If `l q ≥ 1` for all
large `q`, then for each large `n` there is an `r < n` with

  `S(n, r) ≥ n! / (4 e log n) ^ n`.

If one knows `l q ≥ 1` only for the large multiples `q` of a number `d`, then this holds for the large multiples `n` of
`d`. This is used for the bound (6) of Theorem 42.1. There are two choices of `l` there, which belong to a vector space
of dimension `b ≥ 2`.

* `eventually_exists_le_sum_partition` is the general theorem.
* `eventually_exists_le_sum_partition_necklace` is for `l q = 1 / q * ∑ e ∣ q, μ(e) * b ^ (q / e)`, the dimension of the
  part of degree `q` of the free Lie algebra. Here `d = 1`.
* `eventually_exists_le_sum_partition_invariants` is for the dimension `l q` of the `SL_b`-invariants in this part. One
  has a lower bound for it if `q` is a multiple of `b`, and there are no invariants for other `q`. So here `d = b`.

*Proof.* A single partition of `n` is enough. Let `q` be the smallest multiple of `d` with `q ≥ log n`, and take the
partition of `n` into `k = ⌊n / q⌋` parts, all of them equal to `q` except for one, which lies between `q` and `2 q`.
The product of the factorials of its parts is at most `(2 q) ^ n ≤ (4 log n) ^ n`, and the product of the factorials of
the `m q` is at most `k! ≤ n ^ k = exp (k log n) ≤ e ^ n`. In the last case we also need that the lower bound for `l q`
is at least `1` if `q` is large. For this we compare `(b u)! / (u!) ^ b` with `b ^ (b u)`, by a theorem from
`Functoriality.Lemmas.WeightedWords`.
-/

@[expose] public section

open Filter Finset Real
open scoped ArithmeticFunction.Moebius Nat Topology

namespace Functoriality

/-! ### The general bound -/

/-- Let `p` be a partition of `n` and `m q` the number of its parts of size `q`. Then
`n! * ∏ q, (l q) ^ (m q) / ((q!) ^ (m q) * (m q)!)` is `Multiset.bell p` times the product of `l q` over the parts `q`
of `p`. Here `Multiset.bell p` is the number of partitions of a set of `n` elements into blocks of the sizes in `p`. -/
theorem factorial_mul_prod_eq_bell_mul_prod {n : ℕ} (p : n.Partition) (l : ℕ → ℝ) :
    n ! * ∏ q ∈ Icc 1 n, l q ^ p.parts.count q / ((q ! : ℝ) ^ p.parts.count q * (p.parts.count q)!) =
      p.parts.bell * (p.parts.map l).prod := by
  have hsub : p.parts.toFinset ⊆ Icc 1 n := fun q hq ↦
    have hq := Multiset.mem_toFinset.1 hq
    mem_Icc.2 ⟨p.parts_pos hq, p.le_of_mem_parts hq⟩
  have h₀ : p.parts.toFinset.erase 0 = p.parts.toFinset :=
    erase_eq_of_notMem fun h ↦ (p.parts_pos (Multiset.mem_toFinset.1 h)).ne' rfl
  have hbell := congrArg (Nat.cast (R := ℝ)) (Multiset.bell_mul_eq p.parts)
  rw [p.parts_sum, h₀, prod_multiset_map_count, mul_assoc, ← prod_mul_distrib] at hbell
  push_cast at hbell
  rw [← prod_subset hsub fun q _ hq ↦ by simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 hq)],
    prod_div_distrib, prod_multiset_map_count, ← hbell]
  have : ∏ q ∈ p.parts.toFinset, ((q ! : ℝ) ^ p.parts.count q * (p.parts.count q)!) ≠ 0 :=
    prod_ne_zero_iff.2 fun q _ ↦ by positivity
  field_simp

/-- If all parts of a partition of `n` into `k` parts are at most `B`, then a set of `n` elements has at least
`n! / (B ^ n * k!)` partitions with these block sizes. -/
private theorem div_le_bell {n B : ℕ} (p : n.Partition) (hB : ∀ q ∈ p.parts, q ≤ B) :
    (n ! : ℝ) / (B ^ n * (p.parts.card)!) ≤ p.parts.bell := by
  have h1 (s : Multiset ℕ) (hs : ∀ q ∈ s, q ≤ B) : (s.map (· !)).prod ≤ B ^ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons q s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
      exact Nat.mul_le_mul ((Nat.factorial_le_pow q).trans (Nat.pow_le_pow_left (hs q (Multiset.mem_cons_self q s)) q))
        (ih fun a ha ↦ hs a (Multiset.mem_cons_of_mem ha))
  have h2 : ∏ q ∈ p.parts.toFinset.erase 0, (p.parts.count q)! ≤ (p.parts.card)! := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)).trans
      (Nat.factorial_le ?_)
    rw [← Multiset.toFinset_sum_count_eq]
    exact sum_le_sum_of_subset (erase_subset _ _)
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have h3 := Multiset.bell_mul_eq p.parts
  have h4 := h1 p.parts hB
  rw [p.parts_sum] at h3 h4
  rw [← h3, mul_assoc]
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h2)

/-- Suppose that `l q ≥ 0` for all `q` and that `l q ≥ 1` for all large multiples `q` of `d`. Then for each large
multiple `n` of `d` there is an `r < n` such that the sum of `n! * ∏ q, (l q) ^ (m q) / ((q!) ^ (m q) * (m q)!)` over
the partitions of `n` into `n - r` parts is at least `n! / (4 e log n) ^ n`. Here `m q` is the number of parts of size
`q`. -/
theorem eventually_exists_le_sum_partition {l : ℕ → ℝ} (hl : ∀ q, 0 ≤ l q) {d : ℕ}
    (hl₁ : ∀ᶠ u in atTop, 1 ≤ l (d * u)) :
    ∀ᶠ n : ℕ in atTop, d ∣ n → ∃ r < n, (n ! : ℝ) / (4 * exp 1 * log n) ^ n ≤
      ∑ p : n.Partition with p.parts.card = n - r,
        n ! * ∏ q ∈ Icc 1 n, l q ^ p.parts.count q / ((q ! : ℝ) ^ p.parts.count q * (p.parts.count q)!) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · filter_upwards [eventually_gt_atTop 0] with n hn hdn using absurd (zero_dvd_iff.1 hdn) hn.ne'
  obtain ⟨U, hU⟩ := eventually_atTop.1 hl₁
  have hlog : Tendsto (fun n : ℕ ↦ log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlin : ∀ᶠ n : ℕ in atTop, 2 * log n ≤ n := by
    have := (isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [this] with n h
    simp only [Function.comp_apply, id, norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n), Nat.abs_cast] at h
    linarith
  filter_upwards [hlog.eventually_ge_atTop (max d (d * U)), hlin, eventually_gt_atTop 0] with n h1 h2 hn hdn
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hL : (d : ℝ) ≤ log n := le_of_max_le_left h1
  -- the parts have size about `log n`
  set u := ⌈log n / d⌉₊
  set q := d * u with hq
  have hq₁ : log n ≤ q := by
    have := Nat.le_ceil (log n / d)
    rw [div_le_iff₀' hd'] at this
    exact_mod_cast this
  have hq₂ : (q : ℝ) ≤ 2 * log n := by
    have := Nat.ceil_lt_add_one (div_nonneg (hd'.le.trans hL) hd'.le)
    have h3 : (q : ℝ) ≤ d * (log n / d + 1) := by
      rw [hq, Nat.cast_mul]
      gcongr
    rw [mul_add, mul_div_cancel₀ _ hd'.ne'] at h3
    linarith
  have hq₀ : 0 < q := by exact_mod_cast (hd'.trans_le hL).trans_le hq₁
  have hUu : U ≤ u := by
    refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil (log n / d)))
    rw [le_div_iff₀' hd']
    exact_mod_cast le_of_max_le_right h1
  -- the partition of `n` into `k` parts
  set k := n / q
  have hk₀ : 0 < k := Nat.div_pos (by exact_mod_cast hq₂.trans h2) hq₀
  have hkn : k ≤ n := Nat.div_le_self _ _
  have hdiv : q * k + n % q = n := Nat.div_add_mod n q
  let p : n.Partition :=
    { parts := (q + n % q) ::ₘ Multiset.replicate (k - 1) q
      parts_pos := fun {i} hi ↦ by
        rcases Multiset.mem_cons.1 hi with rfl | hi
        · positivity
        · rwa [Multiset.eq_of_mem_replicate hi]
      parts_sum := by
        obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, hj, Nat.add_sub_cancel]
        rw [hj] at hdiv
        linarith }
  have hp : p.parts = (q + n % q) ::ₘ Multiset.replicate (k - 1) q := rfl
  have hcard : p.parts.card = k := by
    rw [hp, Multiset.card_cons, Multiset.card_replicate]
    omega
  refine ⟨n - k, Nat.sub_lt hn hk₀, ?_⟩
  rw [Nat.sub_sub_self hkn]
  -- it is enough to look at this partition, as all terms are nonnegative
  refine le_trans ?_ (single_le_sum (fun p' _ ↦ mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun q' _ ↦
    div_nonneg (pow_nonneg (hl q') _) (by positivity))) (mem_filter.2 ⟨mem_univ p, hcard⟩))
  rw [factorial_mul_prod_eq_bell_mul_prod]
  have hlp : 1 ≤ (p.parts.map l).prod := by
    obtain ⟨v, hv⟩ : d ∣ n % q := (Nat.dvd_mod_iff (dvd_mul_right d u)).2 hdn
    rw [hp, Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate, Multiset.prod_replicate, hv, ← mul_add]
    exact one_le_mul_of_one_le_of_one_le (hU _ (hUu.trans (Nat.le_add_right _ _))) (one_le_pow₀ (hU _ hUu))
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hlp)
  refine le_trans ?_ (div_le_bell (B := 2 * q) p fun a ha ↦ ?_)
  · rw [hcard]
    have hk! : (k ! : ℝ) ≤ exp 1 ^ n := by
      calc (k ! : ℝ) ≤ (n : ℝ) ^ k := by
            exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkn k)
        _ = exp (k * log n) := by rw [exp_natCast_mul, exp_log (Nat.cast_pos.2 hn)]
        _ ≤ exp n := by
            refine exp_le_exp.2 ((mul_le_mul_of_nonneg_left hq₁ k.cast_nonneg).trans ?_)
            exact_mod_cast Nat.div_mul_le_self n q
        _ = exp 1 ^ n := by rw [← exp_natCast_mul, mul_one]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    calc ((2 * q : ℕ) : ℝ) ^ n * k ! ≤ (4 * log n) ^ n * exp 1 ^ n := by
          gcongr
          push_cast
          linarith
      _ = (4 * exp 1 * log n) ^ n := by rw [← mul_pow]; ring
  · rw [hp] at ha
    have := Nat.mod_lt n hq₀
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · omega
    · rw [Multiset.eq_of_mem_replicate ha]
      omega

/-! ### The free Lie algebra -/

/-- If `b ≥ 2`, then `∑ e ∣ q, μ(e) * b ^ (q / e) ≥ q`. For `q ≥ 1` this sum is the number of words of length `q` in `b`
letters that are not a power of a shorter word. -/
theorem le_sum_moebius_mul_pow {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    (q : ℤ) ≤ ∑ e ∈ q.divisors, μ e * (b : ℤ) ^ (q / e) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  -- the term `b ^ q` is larger than the sum of all others
  have h : q + ∑ d ∈ q.properDivisors, b ^ d ≤ b ^ q := by
    have hq' : q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
    rcases hq' with rfl | rfl | hq'
    · simpa using one_le_two.trans hb
    · rw [Nat.prime_two.properDivisors, sum_singleton]
      nlinarith
    · have h1 : ∑ d ∈ q.properDivisors, b ^ d < b ^ (q / 2 + 1) := by
        refine Nat.geomSum_lt hb fun d hd ↦ Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le two_pos).2 ?_)
        obtain ⟨⟨c, rfl⟩, hd⟩ := Nat.mem_properDivisors.1 hd
        exact Nat.mul_le_mul_left d (Nat.lt_of_mul_lt_mul_left (a := d) (by rwa [mul_one]))
      have h2 : q ≤ b ^ (q / 2 + 1) := by
        have h3 : q / 2 < 2 ^ (q / 2) := Nat.lt_two_pow_self
        have h4 := Nat.pow_le_pow_left hb (q / 2 + 1)
        rw [pow_succ] at h4
        omega
      calc q + ∑ d ∈ q.properDivisors, b ^ d ≤ b ^ (q / 2 + 1) * 2 := by omega
        _ ≤ b ^ (q / 2 + 1) * b := Nat.mul_le_mul_left _ hb
        _ ≤ b ^ q := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Nat.sum_div_divisors q fun e ↦ μ e * (b : ℤ) ^ (q / e), ← Nat.cons_self_properDivisors hq.ne', sum_cons,
    Nat.div_self hq, Nat.div_one, ArithmeticFunction.moebius_apply_one, one_mul]
  have h1 : -∑ d ∈ q.properDivisors, (b : ℤ) ^ d ≤ ∑ d ∈ q.properDivisors, μ (q / d) * (b : ℤ) ^ (q / (q / d)) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun d hd ↦ ?_
    rw [Nat.div_div_self (Nat.mem_properDivisors.1 hd).1 hq.ne']
    have := (abs_le.1 (ArithmeticFunction.abs_moebius_le_one (n := q / d))).1
    have : (0 : ℤ) ≤ (b : ℤ) ^ d := by positivity
    nlinarith
  have h2 : (q : ℤ) + ∑ d ∈ q.properDivisors, (b : ℤ) ^ d ≤ (b : ℤ) ^ q := by exact_mod_cast h
  linarith

/-- Let `b ≥ 2`, and let `l q = 1 / q * ∑ e ∣ q, μ(e) * b ^ (q / e)`. For all large `n` there is an `r < n` such that
the sum of `n! * ∏ q, (l q) ^ (m q) / ((q!) ^ (m q) * (m q)!)` over the partitions of `n` into `n - r` parts is at least
`n! / (4 e log n) ^ n`. Here `m q` is the number of parts of size `q`. Used for Theorem 42.1. -/
theorem eventually_exists_le_sum_partition_necklace {b : ℕ} (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ r < n, (n ! : ℝ) / (4 * exp 1 * log n) ^ n ≤
      ∑ p : n.Partition with p.parts.card = n - r, n ! * ∏ q ∈ Icc 1 n,
        (1 / q * ∑ e ∈ q.divisors, μ e * (b : ℝ) ^ (q / e)) ^ p.parts.count q /
          ((q ! : ℝ) ^ p.parts.count q * (p.parts.count q)!) := by
  have h (q : ℕ) (hq : 0 < q) : 1 ≤ 1 / (q : ℝ) * ∑ e ∈ q.divisors, μ e * (b : ℝ) ^ (q / e) := by
    rw [one_div_mul_eq_div, one_le_div (Nat.cast_pos.2 hq)]
    exact_mod_cast le_sum_moebius_mul_pow hb q
  have := eventually_exists_le_sum_partition
    (l := fun q ↦ 1 / (q : ℝ) * ∑ e ∈ q.divisors, μ e * (b : ℝ) ^ (q / e)) (fun q ↦ ?_) (d := 1) ?_
  · simpa only [one_dvd, true_imp_iff] using this
  · rcases q.eq_zero_or_pos with rfl | hq
    · simp
    · exact zero_le_one.trans (h q hq)
  · filter_upwards [eventually_gt_atTop 0] with u hu
    exact h _ (by rwa [one_mul])

/-! ### Invariants of the special linear group -/

/-- `(b u)! / (u!) ^ b ≥ b ^ (b u) / (b u + 1) ^ b` -/
private theorem pow_mul_factorial_pow_le (b u : ℕ) : b ^ (b * u) * u ! ^ b ≤ (b * u + 1) ^ b * (b * u)! := by
  rcases u.eq_zero_or_pos with rfl | hu
  · simp
  -- words of length `b u` in which each of `b` letters occurs `u` times
  have h1 := pow_self_le_mul_multinomial (n := fun _ : Fin b ↦ u) (r := b * u) (by simp)
  have h2 := Nat.multinomial_spec univ fun _ : Fin b ↦ u
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← pow_mul, mul_comm u b] at h1 h2
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hu (b * u))
  calc b ^ (b * u) * u ! ^ b * u ^ (b * u) = (b * u) ^ (b * u) * u ! ^ b := by rw [mul_pow]; ring
    _ ≤ (b * u + 1) ^ b * (Nat.multinomial univ (fun _ : Fin b ↦ u) * u ^ (b * u)) * u ! ^ b :=
      Nat.mul_le_mul_right _ h1
    _ = (b * u + 1) ^ b * (b * u)! * u ^ (b * u) := by rw [← h2]; ring

/-- Let `b ≥ 2` and `q = b u`. Then `1 / q * (q! * ∏ a < b, a! / (u + a)! - q * √b ^ q) ≥ 1` for all large `u`. -/
private theorem eventually_one_le_mul_sub {b : ℕ} (hb : 2 ≤ b) :
    ∀ᶠ u : ℕ in atTop, 1 ≤ 1 / ((b * u : ℕ) : ℝ) *
      ((b * u)! * ∏ a ∈ range b, (a ! : ℝ) / (u + a)! - (b * u : ℕ) * √b ^ (b * u)) := by
  have hs : 1 < √(b : ℝ) := by
    rw [lt_sqrt zero_le_one]
    exact_mod_cast (by omega : 1 ^ 2 < b)
  set s := √(b : ℝ) with hs'
  have hmul : Tendsto (fun u : ℕ ↦ b * u + b) atTop atTop :=
    tendsto_atTop_mono (fun u ↦ (Nat.le_mul_of_pos_left u (by omega)).trans (Nat.le_add_right _ _)) tendsto_id
  -- polynomials grow more slowly than powers of `s`
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt (1 + b + b * b) hs).comp hmul
  have hs₀ : 0 < s := one_pos.trans hs
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < 1 / (2 * s ^ b) by positivity)), eventually_gt_atTop 0]
    with u h hu
  set q := b * u with hq
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.mul_pos (by omega) hu)
  have hpoly : 2 * (((q : ℝ) + b) ^ (1 + b + b * b)) ≤ s ^ q := by
    rw [Function.comp_apply, ← hq, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_add s,
      Nat.cast_add] at h
    refine le_of_mul_le_mul_right ?_ (pow_pos hs₀ b)
    linarith
  -- a lower bound for the first term
  have hrect : s ^ q * s ^ q ≤ q ! * (∏ a ∈ range b, (a ! : ℝ) / (u + a)!) * ((q + b) ^ b * (q + b) ^ (b * b)) := by
    have h1 : ∏ a ∈ range b, (u + a)! ≤ u ! ^ b * (q + b) ^ (b * b) := by
      calc ∏ a ∈ range b, (u + a)! ≤ ∏ a ∈ range b, u ! * (q + b) ^ b := by
            refine prod_le_prod fun a ha ↦ ?_
            have ha := mem_range.1 ha
            have huq : u ≤ q := Nat.le_mul_of_pos_left u (by omega)
            rw [← Nat.factorial_mul_ascFactorial]
            exact Nat.mul_le_mul_left _ <| (Nat.ascFactorial_le_pow_add u a).trans <|
              (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha.le)
        _ = u ! ^ b * (q + b) ^ (b * b) := by rw [prod_const, card_range, mul_pow, pow_mul]
    have h2 : b ^ q * ∏ a ∈ range b, (u + a)! ≤ q ! * ((q + b) ^ b * (q + b) ^ (b * b)) := by
      calc b ^ q * ∏ a ∈ range b, (u + a)! ≤ b ^ q * (u ! ^ b * (q + b) ^ (b * b)) := Nat.mul_le_mul_left _ h1
        _ = b ^ q * u ! ^ b * (q + b) ^ (b * b) := by ring
        _ ≤ (q + 1) ^ b * q ! * (q + b) ^ (b * b) := Nat.mul_le_mul_right _ (pow_mul_factorial_pow_le b u)
        _ ≤ (q + b) ^ b * q ! * (q + b) ^ (b * b) := by gcongr; omega
        _ = _ := by ring
    have h3 : (1 : ℝ) ≤ ∏ a ∈ range b, (a ! : ℝ) :=
      one_le_prod₀ fun a _ ↦ by exact_mod_cast a.factorial_pos
    have h4 : (0 : ℝ) < ∏ a ∈ range b, ((u + a)! : ℝ) := prod_pos fun a _ ↦ by positivity
    rw [← mul_pow, hs', mul_self_sqrt b.cast_nonneg, prod_div_distrib, mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ h4]
    calc (b : ℝ) ^ q * ∏ a ∈ range b, ((u + a)! : ℝ) ≤ q ! * ((q + b) ^ b * (q + b) ^ (b * b)) := by exact_mod_cast h2
      _ ≤ q ! * (∏ a ∈ range b, (a ! : ℝ)) * ((q + b) ^ b * (q + b) ^ (b * b)) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) h3
  -- compare
  rw [one_div_mul_eq_div, one_le_div hq₀, le_sub_iff_add_le]
  have hs₁ : 1 ≤ s ^ q := one_le_pow₀ hs.le
  refine le_trans (show (q : ℝ) + q * s ^ q ≤ 2 * q * s ^ q by nlinarith) ?_
  refine le_of_mul_le_mul_right (le_trans ?_ hrect) (show (0 : ℝ) < (q + b) ^ b * (q + b) ^ (b * b) by positivity)
  calc 2 * q * s ^ q * ((q + b) ^ b * (q + b) ^ (b * b))
      = 2 * (q * (q + b) ^ b * (q + b) ^ (b * b)) * s ^ q := by ring
    _ ≤ 2 * ((q + b) * (q + b) ^ b * (q + b) ^ (b * b)) * s ^ q := by
      gcongr
      exact le_add_of_nonneg_right b.cast_nonneg
    _ = 2 * (q + b) ^ (1 + b + b * b) * s ^ q := by rw [pow_add, pow_add, pow_one]
    _ ≤ s ^ q * s ^ q := by gcongr

/-- Let `b ≥ 2`. Suppose that `l q ≥ 0` for all `q`, and that
`l q ≥ 1 / q * (q! * ∏ a < b, a! / (u + a)! - q * √b ^ q)` for `q = b u` and all large `u`. Then for each large multiple
`n` of `b` there is an `r < n` such that the sum of `n! * ∏ q, (l q) ^ (m q) / ((q!) ^ (m q) * (m q)!)` over the
partitions of `n` into `n - r` parts is at least `n! / (4 e log n) ^ n`. Here `m q` is the number of parts of size `q`.
Used for Theorem 42.1. -/
theorem eventually_exists_le_sum_partition_invariants {b : ℕ} (hb : 2 ≤ b) {l : ℕ → ℝ} (hl : ∀ q, 0 ≤ l q)
    (hl₁ : ∀ᶠ u : ℕ in atTop, 1 / ((b * u : ℕ) : ℝ) *
      ((b * u)! * ∏ a ∈ range b, (a ! : ℝ) / (u + a)! - (b * u : ℕ) * √b ^ (b * u)) ≤ l (b * u)) :
    ∀ᶠ n : ℕ in atTop, b ∣ n → ∃ r < n, (n ! : ℝ) / (4 * exp 1 * log n) ^ n ≤
      ∑ p : n.Partition with p.parts.card = n - r,
        n ! * ∏ q ∈ Icc 1 n, l q ^ p.parts.count q / ((q ! : ℝ) ^ p.parts.count q * (p.parts.count q)!) := by
  refine eventually_exists_le_sum_partition hl ?_
  filter_upwards [eventually_one_le_mul_sub hb, hl₁] with u h1 h2 using h1.trans h2

end Functoriality
