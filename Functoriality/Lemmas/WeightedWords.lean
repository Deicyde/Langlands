/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Words of bounded weight

Take an alphabet whose letters have finitely many types: there are `q c` letters of type `c`, and each of them has the
weight `h c`. The number of words of length `r` with `n c` letters of type `c` for every `c` is

  `D(n) = r! / ∏ (n c)! * ∏ (q c) ^ (n c)`.

So the sum of `D(n)` over all `n` with `∑ n c = r` and `∑ h c * n c ≤ α r` is the number of words of length `r` and
weight at most `α r`. We show that it is `exp (r M)` up to a factor that is polynomial in `r`, where `M` is the maximum
of

  `H(p) = ∑ c, p c * log (q c / p c)`

over the probability vectors `p` with `∑ h c * p c ≤ α`. Here `p c * log (q c / p c)` is `0` if `p c = 0`. So the
logarithm of the number of these words, divided by `r`, tends to `M`. The proofs work for all real numbers `q c > 0` and
`h c`. This is used for Theorem 41.3, where the types are the degrees of the simple summands of `End V`, and `q c` is
the dimension of the sum of all summands of degree `c`.

* `sum_multinomial_mul_prod_pow_le` is the upper bound, `exists_exp_le_sum_multinomial_mul_prod_pow` the lower bound.
  Both hold for all `r`, and the exponent of the polynomial factor depends only on `q` and the number of types.
* `exists_isGreatest_sum_mul_log_div` says that the maximum exists, `tendsto_log_sum_multinomial_mul_prod_pow` that it
  is the limit, and `log_lt_of_isGreatest_sum_mul_log_div` gives a strict lower bound for it.
* `exists_tendsto_log_sum_multinomial_floor` puts this together if all `q c` and `h c` are natural numbers.

*Proof.* In the expansion of `r ^ r = (∑ n c) ^ r` by the multinomial theorem `r! / ∏ (n c)! * ∏ (n c) ^ (n c)` is the
largest term, and there are at most `(r + 1) ^ m` terms, where `m` is the number of types. So `D(n)` lies between
`exp (r H(n / r))` and this number divided by `(r + 1) ^ m`; Stirling's formula is not needed. The upper bound follows,
because `n / r` is one of the vectors `p`. For the lower bound we round `r p` to a vector `n` of natural numbers without
increasing the weight, and compare `r H(p)` with `r H(n / r)` by the convexity of `x log x`.
-/

@[expose] public section

open Filter Finset Real
open scoped Nat Topology

namespace Functoriality

variable {ι : Type*} [Fintype ι]

/-! ### Words with given numbers of letters -/

/-- `a! aᵇ ≤ b! aᵃ`, that is, `aᵇ / b!` is largest for `b = a`. -/
private theorem factorial_mul_pow_le (a b : ℕ) : a ! * a ^ b ≤ b ! * a ^ a := by
  rcases le_total a b with h | h
  · calc a ! * a ^ b = a ! * a ^ (b - a) * a ^ a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ b ! * a ^ a := Nat.mul_le_mul_right _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · have h1 : a ! ≤ b ! * a ^ (a - b) := by
      rw [← Nat.factorial_mul_descFactorial (Nat.sub_le a b), Nat.sub_sub_self h]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    calc a ! * a ^ b ≤ b ! * a ^ (a - b) * a ^ b := Nat.mul_le_mul_right _ h1
      _ = b ! * a ^ a := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- There are at most `(r + 1) ^ m` vectors of `m` natural numbers with sum `r`. -/
private theorem card_piAntidiag_univ_le [DecidableEq ι] (r : ℕ) :
    #(piAntidiag (univ : Finset ι) r) ≤ (r + 1) ^ Fintype.card ι := by
  calc #(piAntidiag (univ : Finset ι) r) ≤ #(Fintype.piFinset fun _ : ι ↦ range (r + 1)) :=
        card_le_card fun n hn ↦ Fintype.mem_piFinset.2 fun c ↦ mem_range_succ_iff.2 <|
          (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)).trans (mem_piAntidiag.1 hn).1.le
    _ = (r + 1) ^ Fintype.card ι := by simp

/-- If the natural numbers `n c` have the sum `r`, then `r! / ∏ (n c)! * ∏ (n c) ^ (n c) ≤ r ^ r`. -/
theorem multinomial_mul_prod_pow_self_le {n : ι → ℕ} {r : ℕ} (hn : ∑ c, n c = r) :
    Nat.multinomial univ n * ∏ c, n c ^ n c ≤ r ^ r := by
  classical
  -- the left side is a term of the expansion of `(∑ n c) ^ r`
  subst hn
  rw [sum_pow_eq_sum_piAntidiag]
  exact single_le_sum (f := fun k ↦ Nat.multinomial univ k * ∏ c, n c ^ k c) (fun _ _ ↦ Nat.zero_le _)
    (mem_piAntidiag.2 ⟨rfl, fun _ _ ↦ mem_univ _⟩)

/-- If `m` natural numbers `n c` have the sum `r`, then
`r ^ r ≤ (r + 1) ^ m * (r! / ∏ (n c)! * ∏ (n c) ^ (n c))`. -/
theorem pow_self_le_mul_multinomial {n : ι → ℕ} {r : ℕ} (hn : ∑ c, n c = r) :
    r ^ r ≤ (r + 1) ^ Fintype.card ι * (Nat.multinomial univ n * ∏ c, n c ^ n c) := by
  classical
  -- in the expansion of `(∑ n c) ^ r` the term of `n` is the largest one
  subst hn
  rw [sum_pow_eq_sum_piAntidiag]
  refine (sum_le_card_nsmul _ _ (Nat.multinomial univ n * ∏ c, n c ^ n c) fun k hk ↦ ?_).trans
    (Nat.mul_le_mul_right _ (card_piAntidiag_univ_le _))
  refine Nat.le_of_mul_le_mul_left ?_ (mul_pos (Nat.prod_factorial_pos univ k) (Nat.prod_factorial_pos univ n))
  calc (∏ c, (k c) !) * (∏ c, (n c) !) * (Nat.multinomial univ k * ∏ c, n c ^ k c)
      = (∏ c, (k c) !) * Nat.multinomial univ k * ∏ c, (n c) ! * n c ^ k c := by
        rw [prod_mul_distrib]; ring
    _ ≤ (∏ c, (n c) !) * Nat.multinomial univ n * ∏ c, (k c) ! * n c ^ n c := by
        rw [Nat.multinomial_spec, Nat.multinomial_spec, (mem_piAntidiag.1 hk).1]
        exact Nat.mul_le_mul_left _ (prod_le_prod fun c _ ↦ factorial_mul_pow_le _ _)
    _ = _ := by rw [prod_mul_distrib]; ring

/-- `exp (∑ n c * log (q c * r / n c)) * ∏ (n c) ^ (n c) = r ^ r * ∏ (q c) ^ (n c)` -/
private theorem exp_mul_prod_pow_self {q : ι → ℝ} (hq : ∀ c, 0 < q c) {n : ι → ℕ} {r : ℕ} (hn : ∑ c, n c = r) :
    exp (∑ c, n c * log (q c * r / n c)) * ∏ c, (n c : ℝ) ^ n c = r ^ r * ∏ c, q c ^ n c := by
  nth_rw 3 [← hn]
  rw [exp_sum, ← prod_mul_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ ↦ ?_
  rcases (n c).eq_zero_or_pos with h | h
  · simp [h]
  · have hr : (0 : ℝ) < r :=
      Nat.cast_pos.2 (h.trans_le (hn ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)))
    have hc : (0 : ℝ) < n c := Nat.cast_pos.2 h
    have := hq c
    rw [exp_natCast_mul, exp_log (by positivity), ← mul_pow, ← mul_pow]
    congr 1
    field_simp

/-- If `q c > 0` for all `c` and the natural numbers `n c` have the sum `r`, then
`r! / ∏ (n c)! * ∏ (q c) ^ (n c) ≤ exp (∑ n c * log (q c * r / n c))`. -/
theorem multinomial_mul_prod_pow_le_exp {q : ι → ℝ} (hq : ∀ c, 0 < q c) {n : ι → ℕ} {r : ℕ} (hn : ∑ c, n c = r) :
    Nat.multinomial univ n * ∏ c, q c ^ n c ≤ exp (∑ c, n c * log (q c * r / n c)) := by
  have hpos : 0 < ∏ c, (n c : ℝ) ^ n c := by exact_mod_cast prod_pos fun c _ ↦ Nat.pow_self_pos
  refine le_of_mul_le_mul_right ?_ hpos
  rw [exp_mul_prod_pow_self hq hn, mul_right_comm]
  have := prod_nonneg fun c (_ : c ∈ univ) ↦ pow_nonneg (hq c).le (n c)
  gcongr
  exact_mod_cast multinomial_mul_prod_pow_self_le hn

/-- If `q c > 0` for all `c` and the `m` natural numbers `n c` have the sum `r`, then
`exp (∑ n c * log (q c * r / n c)) ≤ (r + 1) ^ m * (r! / ∏ (n c)! * ∏ (q c) ^ (n c))`. -/
theorem exp_le_mul_multinomial_mul_prod_pow {q : ι → ℝ} (hq : ∀ c, 0 < q c) {n : ι → ℕ} {r : ℕ}
    (hn : ∑ c, n c = r) :
    exp (∑ c, n c * log (q c * r / n c)) ≤
      (r + 1) ^ Fintype.card ι * (Nat.multinomial univ n * ∏ c, q c ^ n c) := by
  have hpos : 0 < ∏ c, (n c : ℝ) ^ n c := by exact_mod_cast prod_pos fun c _ ↦ Nat.pow_self_pos
  refine le_of_mul_le_mul_right ?_ hpos
  rw [exp_mul_prod_pow_self hq hn, mul_assoc, mul_right_comm, ← mul_assoc]
  have := prod_nonneg fun c (_ : c ∈ univ) ↦ pow_nonneg (hq c).le (n c)
  gcongr
  exact_mod_cast pow_self_le_mul_multinomial hn

/-! ### Rounding -/

/-- For a probability vector `p` with `∑ h c * p c ≤ α` the vector `r p` can be rounded to a vector `n` of natural
numbers with sum `r` and `∑ h c * n c ≤ α r`. The error in each coordinate is at most the number of types. -/
private theorem exists_rounding (h : ι → ℝ) {α : ℝ} {p : ι → ℝ} (hp : 0 ≤ p) (hp₁ : ∑ c, p c = 1)
    (hpα : ∑ c, h c * p c ≤ α) (r : ℕ) :
    ∃ n : ι → ℕ, ∑ c, n c = r ∧ ∑ c, h c * n c ≤ α * r ∧ ∀ c, |(n c : ℝ) - r * p c| ≤ Fintype.card ι := by
  classical
  -- round down, and give the rest `k` to a type `c₀` of smallest weight
  have : Nonempty ι := by
    by_contra hι
    have := not_nonempty_iff.1 hι
    simp at hp₁
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min h
  let a (c : ι) : ℕ := ⌊r * p c⌋₊
  have ha (c : ι) : 0 ≤ r * p c - a c := sub_nonneg.2 (Nat.floor_le (mul_nonneg r.cast_nonneg (hp c)))
  have ha' (c : ι) : r * p c - a c ≤ 1 := (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le
  have hsum : ∑ c, (r * p c - a c) = r - ∑ c, a c := by
    rw [sum_sub_distrib, ← mul_sum, hp₁, mul_one, Nat.cast_sum]
  obtain ⟨k, hk⟩ : ∃ k, r = ∑ c, a c + k :=
    Nat.exists_eq_add_of_le (by exact_mod_cast sub_nonneg.1 (hsum ▸ sum_nonneg fun c _ ↦ ha c))
  have hk' : (k : ℝ) = ∑ c, (r * p c - a c) := by
    rw [hsum, eq_sub_iff_add_eq']
    exact_mod_cast hk.symm
  refine ⟨fun c ↦ a c + if c = c₀ then k else 0, ?_, ?_, fun c ↦ ?_⟩
  · simp [sum_add_distrib, ← hk]
  · calc ∑ c, h c * ((a c + if c = c₀ then k else 0 : ℕ) : ℝ) = ∑ c, h c * a c + ∑ c, h c₀ * (r * p c - a c) := by
          simp [mul_add, sum_add_distrib, ← mul_sum, ← hk']
      _ ≤ ∑ c, h c * a c + ∑ c, h c * (r * p c - a c) :=
          add_le_add_right (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hc₀ c) (ha c)) _
      _ = (∑ c, h c * p c) * r := by
          rw [← sum_add_distrib, sum_mul]
          exact sum_congr rfl fun c _ ↦ by ring
      _ ≤ α * r := by gcongr
  · have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h2 : (k : ℝ) ≤ Fintype.card ι := hk' ▸ (sum_le_card_nsmul _ _ 1 fun c _ ↦ ha' c).trans_eq (by simp)
    have h3 := ha c
    have h4 := ha' c
    have h5 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [abs_le]
    dsimp only
    split_ifs <;> push_cast <;> constructor <;> linarith

/-- The error in `y log (q r / y)` if we round `y` to a natural number `k`. The terms `(y - k) log r` will cancel in the
sum over all types. -/
private theorem mul_log_div_le {q y m : ℝ} {k r : ℕ} (hq : 0 < q) (hy : 0 ≤ y) (hm : 1 ≤ m) (hr : 0 < r) (hk : k ≤ r)
    (h : |k - y| ≤ m) :
    y * log (q * r / y) ≤ k * log (q * r / k) + (y - k) * log r + m * (|log q| + 1 + log (r + 1)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hlog (x : ℝ) : x * log (q * r / x) = x * log q + x * log r - x * log x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [log_div (by positivity) hx, log_mul hq.ne' hr'.ne']
      ring
  have h1 : k * log k - y * log y ≤ m * (1 + log (r + 1)) := by
    rcases k.eq_zero_or_pos with rfl | hk₀
    · have h2 := negMulLog_le_one_sub_self hy
      have h3 : 0 ≤ log ((r : ℝ) + 1) := log_nonneg (by linarith)
      rw [negMulLog] at h2
      simp only [CharP.cast_eq_zero, zero_mul]
      nlinarith
    · -- the graph of `x log x` lies above its tangent at `k`
      have h2 := mul_log_sub_mul_log_ge (Nat.cast_pos.2 hk₀) hy
      have h3 : log k ≤ log (r + 1) := log_le_log (Nat.cast_pos.2 hk₀) (by exact_mod_cast hk.trans r.le_succ)
      calc k * log k - y * log y ≤ (k - y) * (1 + log k) := by linarith
        _ ≤ m * (1 + log (r + 1)) := by
          have := log_natCast_nonneg k
          gcongr
          exact (le_abs_self _).trans h
  have h2 : (y - k) * log q ≤ m * |log q| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    gcongr
  rw [hlog, hlog]
  linarith

/-- `∑ y c * log (q c * r / y c) = r H(y / r)` for `r ≠ 0` -/
private theorem sum_mul_log_div {q y : ι → ℝ} {r : ℝ} (hr : r ≠ 0) :
    ∑ c, y c * log (q c * r / y c) = r * ∑ c, y c / r * log (q c / (y c / r)) := by
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hr, div_div_eq_mul_div]

/-! ### Words of bounded weight -/

/-- If `q c > 0` for all `c`, and `h c ≤ α` for some `c`, then `∑ p c * log (q c / p c)` has a maximum on the set of
the probability vectors `p` with `∑ h c * p c ≤ α`. -/
theorem exists_isGreatest_sum_mul_log_div (h : ι → ℝ) {q : ι → ℝ} (hq : ∀ c, 0 < q c) {α : ℝ} (hα : ∃ c, h c ≤ α) :
    ∃ M, IsGreatest ((fun p : ι → ℝ ↦ ∑ c, p c * log (q c / p c)) ''
      {p | 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α}) M := by
  classical
  have hK : IsCompact {p : ι → ℝ | 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α} := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun p hp ↦ ⟨hp.1, fun c ↦ ?_⟩
    · have h1 : Continuous fun p : ι → ℝ ↦ ∑ c, p c := by fun_prop
      have h2 : Continuous fun p : ι → ℝ ↦ ∑ c, h c * p c := by fun_prop
      exact isClosed_Ici.inter ((isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const))
    · exact (single_le_sum (fun c _ ↦ hp.1 c) (mem_univ c)).trans hp.2.1.le
  have hcont : Continuous fun p : ι → ℝ ↦ ∑ c, p c * log (q c / p c) := by
    have (c : ι) (x : ℝ) : x * log (q c / x) = negMulLog x + x * log (q c) := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [log_div (hq c).ne' hx, negMulLog]
        ring
    simp only [this]
    fun_prop
  obtain ⟨c, hc⟩ := hα
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨Pi.single c 1, by simp, by simp, by simpa [Pi.single_apply] using hc⟩
    hcont.continuousOn
  exact ⟨_, ⟨p, hp, rfl⟩, Set.forall_mem_image.2 hmax⟩

/-- Let `q c > 0` for all `c`, and let `M` be the maximum of `∑ p c * log (q c / p c)` over the probability vectors `p`
with `∑ h c * p c ≤ α`. If `h c₀ < α` and there is a `c₁ ≠ c₀`, then `log (q c₀) < M`. So `M` is positive if
`1 ≤ q c₀`. -/
theorem log_lt_of_isGreatest_sum_mul_log_div {h q : ι → ℝ} (hq : ∀ c, 0 < q c) {α M : ℝ}
    (hM : IsGreatest ((fun p : ι → ℝ ↦ ∑ c, p c * log (q c / p c)) ''
      {p | 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α}) M) {c₀ c₁ : ι} (hc : c₀ ≠ c₁) (h₀ : h c₀ < α) :
    log (q c₀) < M := by
  classical
  -- take a small proportion `ε` of `c₁` and let the rest be `c₀`
  obtain ⟨ε, ⟨hε₁, hε₂, hε₃⟩, hε⟩ :
      ∃ ε : ℝ, (ε < 1 ∧ ε * q c₀ < q c₁ ∧ h c₀ * (1 - ε) + h c₁ * ε < α) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 ∧ ε * q c₀ < q c₁ ∧ h c₀ * (1 - ε) + h c₁ * ε < α :=
      (gt_mem_nhds one_pos).and <|
        (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hq c₁)).and <|
          ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h₀)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
  let p : ι → ℝ := Pi.single c₀ (1 - ε) + Pi.single c₁ ε
  have hp (f : ι → ℝ → ℝ) (hf : ∀ c, f c 0 = 0) : ∑ c, f c (p c) = f c₀ (1 - ε) + f c₁ ε := by
    rw [Fintype.sum_eq_add c₀ c₁ hc fun c hc ↦ by simp [p, hc.1, hc.2, hf]]
    simp [p, hc]
  have hpK : 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α := by
    refine ⟨add_nonneg (Pi.single_nonneg.2 (sub_nonneg.2 hε₁.le)) (Pi.single_nonneg.2 hε.le), ?_, ?_⟩
    · rw [hp (fun _ x ↦ x) fun _ ↦ rfl, sub_add_cancel]
    · rw [hp (fun c x ↦ h c * x) fun _ ↦ mul_zero _]
      exact hε₃.le
  refine lt_of_lt_of_le ?_ (hM.2 ⟨p, hpK, rfl⟩)
  simp only [hp (fun c x ↦ x * log (q c / x)) fun _ ↦ zero_mul _]
  calc log (q c₀) = (1 - ε) * log (q c₀) + ε * log (q c₀) := by ring
    _ < (1 - ε) * log (q c₀ / (1 - ε)) + ε * log (q c₁ / ε) := by
      refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (log_lt_log (hq _) ?_) (sub_pos.2 hε₁))
        (mul_le_mul_of_nonneg_left (log_le_log (hq _) ?_) hε.le)
      · rw [lt_div_iff₀ (sub_pos.2 hε₁)]
        nlinarith [hq c₀]
      · rw [le_div_iff₀ hε]
        linarith

variable [DecidableEq ι]

/-- **Upper bound.** Let `q c > 0` for all `c`, and suppose that `∑ p c * log (q c / p c) ≤ M` for all probability
vectors `p` with `∑ h c * p c ≤ α`. Then the sum of `r! / ∏ (n c)! * ∏ (q c) ^ (n c)` over all `n` with `∑ n c = r` and
`∑ h c * n c ≤ α r` is at most `(r + 1) ^ m * exp (r M)`, where `m` is the number of types. -/
theorem sum_multinomial_mul_prod_pow_le (h : ι → ℝ) {q : ι → ℝ} (hq : ∀ c, 0 < q c) {α M : ℝ}
    (hM : ∀ p : ι → ℝ, 0 ≤ p → ∑ c, p c = 1 → ∑ c, h c * p c ≤ α → ∑ c, p c * log (q c / p c) ≤ M) (r : ℕ) :
    ∑ n ∈ piAntidiag univ r with ∑ c, h c * n c ≤ α * r, Nat.multinomial univ n * ∏ c, q c ^ n c ≤
      (r + 1) ^ Fintype.card ι * exp (r * M) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [filter_singleton, Nat.multinomial]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine (sum_le_card_nsmul _ _ (exp (r * M)) fun n hn ↦ ?_).trans ?_
  · -- each term is at most `exp (r H(n / r))`
    obtain ⟨hn, hnα⟩ := mem_filter.1 hn
    replace hn := (mem_piAntidiag.1 hn).1
    refine (multinomial_mul_prod_pow_le_exp hq hn).trans (exp_le_exp.2 ?_)
    rw [sum_mul_log_div hr'.ne']
    refine mul_le_mul_of_nonneg_left (hM _ (fun c ↦ by positivity) ?_ ?_) hr'.le
    · rw [← sum_div, ← Nat.cast_sum, hn, div_self hr'.ne']
    · simpa only [← mul_div_assoc, ← sum_div, div_le_iff₀ hr'] using hnα
  · rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast (card_filter_le _ _).trans (card_piAntidiag_univ_le r)

/-- **Lower bound.** Let `q c > 0` for all `c`. There is a constant `C` that depends only on `q`, such that for all
weights `h`, all `α`, all probability vectors `p` with `∑ h c * p c ≤ α`, and all `r`, the number
`exp (r * ∑ p c * log (q c / p c))` is at most `(r + 1) ^ C` times the sum of `r! / ∏ (n c)! * ∏ (q c) ^ (n c)` over all
`n` with `∑ n c = r` and `∑ h c * n c ≤ α r`. -/
theorem exists_exp_le_sum_multinomial_mul_prod_pow {q : ι → ℝ} (hq : ∀ c, 0 < q c) :
    ∃ C : ℕ, ∀ (h : ι → ℝ) (α : ℝ) (p : ι → ℝ), 0 ≤ p → ∑ c, p c = 1 → ∑ c, h c * p c ≤ α → ∀ r : ℕ,
      exp (r * ∑ c, p c * log (q c / p c)) ≤ (r + 1) ^ C *
        ∑ n ∈ piAntidiag univ r with ∑ c, h c * n c ≤ α * r, Nat.multinomial univ n * ∏ c, q c ^ n c := by
  set m := Fintype.card ι with hm
  let B : ℝ := ∑ c, m * (|log (q c)| + 1)
  refine ⟨m + ⌈2 * B + m * m⌉₊, fun h α p hp hp₁ hpα r ↦ ?_⟩
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [filter_singleton, Nat.multinomial]
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  -- we use only the term of the vector `n` that we get from `r p` by rounding
  obtain ⟨n, hn, hnα, hnp⟩ := exists_rounding h hp hp₁ hpα r
  have hD (n : ι → ℕ) : 0 < Nat.multinomial univ n * ∏ c, q c ^ n c :=
    mul_pos (Nat.cast_pos.2 (Nat.multinomial_pos _ _)) (prod_pos fun c _ ↦ pow_pos (hq c) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (fun n _ ↦ (hD n).le)
    (mem_filter.2 ⟨mem_piAntidiag.2 ⟨hn, by simp⟩, hnα⟩)) (by positivity))
  have hle (c : ι) : n c ≤ r := hn ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)
  have hι (c : ι) : (1 : ℝ) ≤ m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
  have key : r * ∑ c, p c * log (q c / p c) ≤
      ∑ c, n c * log (q c * r / n c) + ⌈2 * B + m * m⌉₊ * log (r + 1) := by
    calc r * ∑ c, p c * log (q c / p c) = ∑ c, r * p c * log (q c * r / (r * p c)) := by
          rw [sum_mul_log_div hr'.ne']
          simp only [mul_div_cancel_left₀ _ hr'.ne']
      _ ≤ ∑ c, (n c * log (q c * r / n c) + (r * p c - n c) * log r + m * (|log (q c)| + 1 + log (r + 1))) :=
          sum_le_sum fun c _ ↦ mul_log_div_le (hq c) (mul_nonneg hr'.le (hp c)) (hι c) hr (hle c) (hnp c)
      _ = ∑ c, n c * log (q c * r / n c) + (B + m * m * log (r + 1)) := by
          have h1 : ∑ c, (r * p c - n c) = 0 := by
            rw [sum_sub_distrib, ← mul_sum, hp₁, mul_one, ← Nat.cast_sum, hn, sub_self]
          simp only [mul_add (m : ℝ), sum_add_distrib, ← sum_mul, h1, B]
          simp [← hm]
      _ ≤ _ := by
          have h1 : 1 / 2 ≤ log ((r : ℝ) + 1) := by
            have h2 : ((r : ℝ) + 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast Nat.succ_le_succ hr)
            linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < r + 1 by positivity)]
          have h2 : 0 ≤ B := sum_nonneg fun c _ ↦ by positivity
          have h3 := Nat.le_ceil (2 * B + m * m)
          nlinarith
  calc exp (r * ∑ c, p c * log (q c / p c))
      ≤ exp (∑ c, n c * log (q c * r / n c)) * (r + 1) ^ ⌈2 * B + m * m⌉₊ := by
        rw [← exp_log (show (0 : ℝ) < r + 1 by positivity), ← exp_natCast_mul, ← exp_add]
        exact exp_le_exp.2 key
    _ ≤ (r + 1) ^ m * (Nat.multinomial univ n * ∏ c, q c ^ n c) * (r + 1) ^ ⌈2 * B + m * m⌉₊ := by
        gcongr
        exact exp_le_mul_multinomial_mul_prod_pow hq hn
    _ = _ := by rw [pow_add]; ring

/-- **The growth rate.** Let `q c > 0` for all `c`, and let `M` be the maximum of `∑ p c * log (q c / p c)` over the
probability vectors `p` with `∑ h c * p c ≤ α`. Let `W(r)` be the sum of `r! / ∏ (n c)! * ∏ (q c) ^ (n c)` over all `n`
with `∑ n c = r` and `∑ h c * n c ≤ α r`. Then `log W(r) / r` tends to `M`. -/
theorem tendsto_log_sum_multinomial_mul_prod_pow {h q : ι → ℝ} (hq : ∀ c, 0 < q c) {α M : ℝ}
    (hM : IsGreatest ((fun p : ι → ℝ ↦ ∑ c, p c * log (q c / p c)) ''
      {p | 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α}) M) :
    Tendsto (fun r : ℕ ↦ log (∑ n ∈ piAntidiag univ r with ∑ c, h c * n c ≤ α * r,
      Nat.multinomial univ n * ∏ c, q c ^ n c) / r) atTop (𝓝 M) := by
  obtain ⟨C, hC⟩ := exists_exp_le_sum_multinomial_mul_prod_pow hq
  obtain ⟨⟨p, ⟨hp, hp₁, hpα⟩, rfl⟩, hmax⟩ := hM
  replace hC := hC h α p hp hp₁ hpα
  have hupp := sum_multinomial_mul_prod_pow_le h hq fun p hp hp₁ hpα ↦ hmax ⟨p, ⟨hp, hp₁, hpα⟩, rfl⟩
  -- the logarithms of the polynomial factors are negligible
  have hlog (k : ℕ) : Tendsto (fun r : ℕ ↦ k * log (r + 1) / r) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def, mul_div_assoc] using h1.const_mul (k : ℝ)
  have hlow' := (tendsto_const_nhds (x := ∑ c, p c * log (q c / p c))).sub (hlog C)
  have hupp' := (hlog (Fintype.card ι)).add_const (∑ c, p c * log (q c / p c))
  rw [sub_zero] at hlow'
  rw [zero_add] at hupp'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' hupp' ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with r hr <;>
    have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr <;>
    have h1 := pos_of_mul_pos_right ((exp_pos _).trans_le (hC r)) (by positivity)
  · have h2 := (le_log_iff_exp_le (mul_pos (by positivity) h1)).2 (hC r)
    rw [log_mul (by positivity) h1.ne', log_pow] at h2
    rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ hr']
    linarith
  · have h2 := log_le_log h1 (hupp r)
    rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp] at h2
    rw [div_add' _ _ _ hr'.ne']
    gcongr
    linarith

/-- Let `h c` and `q c ≥ 1` be natural numbers with `h c = 0` for some `c`, and let `α ≥ 0`. Then the maximum `M` of
`∑ p c * log (q c / p c)` over the probability vectors `p` with `∑ h c * p c ≤ α` exists. Let `W(r)` be the sum of
`r! / ∏ (n c)! * ∏ (q c) ^ (n c)` over all `n` with `∑ n c = r` and `∑ h c * n c ≤ ⌊α r⌋`. Then `log W(r) / r` tends to
`M`. If `α > 0` and there are at least two types, then `M > 0`. Used for Theorem 41.3. -/
theorem exists_tendsto_log_sum_multinomial_floor (h q : ι → ℕ) (hq : ∀ c, 0 < q c) (h₀ : ∃ c, h c = 0) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ M, IsGreatest ((fun p : ι → ℝ ↦ ∑ c, p c * log (q c / p c)) ''
        {p | 0 ≤ p ∧ ∑ c, p c = 1 ∧ ∑ c, h c * p c ≤ α}) M ∧
      Tendsto (fun r : ℕ ↦ log (∑ n ∈ piAntidiag univ r with ∑ c, h c * n c ≤ ⌊α * r⌋₊,
        Nat.multinomial univ n * ∏ c, q c ^ n c : ℕ) / r) atTop (𝓝 M) ∧
      (0 < α → Nontrivial ι → 0 < M) := by
  have hq' (c : ι) : (0 : ℝ) < q c := Nat.cast_pos.2 (hq c)
  obtain ⟨c₀, hc₀⟩ := h₀
  obtain ⟨M, hM⟩ := exists_isGreatest_sum_mul_log_div (fun c ↦ (h c : ℝ)) hq' (α := α) ⟨c₀, by simpa [hc₀] using hα⟩
  refine ⟨M, hM, (tendsto_log_sum_multinomial_mul_prod_pow hq' hM).congr fun r ↦ ?_, fun hα₀ _ ↦ ?_⟩
  · have hfloor (n : ι → ℕ) : ∑ c, h c * n c ≤ ⌊α * r⌋₊ ↔ ∑ c, (h c : ℝ) * n c ≤ α * r := by
      rw [Nat.le_floor_iff (by positivity)]
      push_cast
      rfl
    simp only [hfloor]
    push_cast
    rfl
  · obtain ⟨c₁, hc₁⟩ := exists_ne c₀
    exact (log_natCast_nonneg _).trans_lt
      (log_lt_of_isGreatest_sum_mul_log_div hq' hM hc₁.symm (by simpa [hc₀] using hα₀))

end Functoriality
