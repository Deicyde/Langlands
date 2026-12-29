/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the anonymous author of constantterm/gln. The original files have no copyright line.
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Point counts with a finite sum of powers as error term

Let `q ≥ 2` be an integer, let `s` be a finite multiset of complex numbers, and suppose that
`N m = q ^ m + 1 - ∑ b ∈ s, b ^ m` is a natural number for every `m ≥ 1`. If neither `q` nor `-q` is in `s`, then all
elements of `s` have absolute value less than `q`, and `N m` is at least `q ^ m / 2` for all large `m`.

The example to have in mind is a smooth projective and geometrically connected curve over a field with `q` elements:
`N m` is the number of its points over the extension of degree `m`, and the zeta function of the curve has the numerator
`∏ b ∈ s, (1 - b X)`. The theorem says that the curve has many points over every extension of large degree. It needs
only that the numerator does not vanish at `1 / q` and `-1 / q`, and not the Riemann hypothesis for the curve.

This file is ported from [constantterm/gln](https://github.com/constantterm/gln), commit
`9924a353b78b2920c20fdf585ae0e302d6206451`, files `SimultaneousReturn.lean`, `RealPowerSequence.lean`,
`PowerSumContradiction.lean` and `PowerSumEstimate.lean` in the folder
`AnabelianGeometry/Foundations/Curves/Chebotarev`. It has been changed: the four files are one file, the names, the
imports and the layout are different, the bound `‖b‖ < q` is a theorem of its own, some proofs are shorter, and all
comments are new.

## Main results

* `norm_lt_of_natCast_eq_pow_add_one_sub`: the elements of `s` have absolute value less than `q`.
* `eventually_pow_le_two_mul_of_natCast_eq`: `q ^ m ≤ 2 * N m` for all large `m`.

## Implementation notes

For the bound, let `R` be the largest absolute value of an element of `s`, suppose that `q ≤ R`, and divide everything
by `R ^ m`. There are arbitrarily large `m` for which the `m`-th powers of all elements of absolute value `R`, divided
by `R ^ m`, are close to `1`. If there are at least two such elements, or if `q < R`, then `N m` is negative for one of
these `m`. There remains the case of a single element `b` with `‖b‖ = q`. The numbers `N m` are real, so the imaginary
part of `(b / q) ^ m` tends to `0`. This is not possible, because `b / q` is not real.
-/

public section

open Filter Topology

namespace Functoriality

/-- The sum of the `m`-th powers of finitely many complex numbers of absolute value less than `1` tends to `0`. -/
private theorem tendsto_sum_pow_nhds_zero (t : Multiset ℂ) (ht : ∀ c ∈ t, ‖c‖ < 1) :
    Tendsto (fun m : ℕ ↦ (t.map (· ^ m)).sum) atTop (𝓝 0) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ht a (Multiset.mem_cons_self a t))).add
      (ih fun c hc ↦ ht c (Multiset.mem_cons_of_mem hc))

/-- Finitely many complex numbers of absolute value `1` have powers, with a common and arbitrarily large exponent, that
are all close to `1`. -/
private theorem exists_forall_norm_pow_sub_one_lt (t : Multiset ℂ) (ht : ∀ u ∈ t, ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℕ) : ∃ d, M ≤ d ∧ ∀ u ∈ t, ‖u ^ d - 1‖ < ε := by
  classical
  -- a subsequence of the sequence of all powers converges
  let x (m : ℕ) (y : t.toFinset) : ℂ := (y : ℂ) ^ m
  have hx (n) : x n ∈ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1 := fun y _ ↦ by
    simp [x, ht y (Multiset.mem_toFinset.mp y.2)]
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : t.toFinset ↦ isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  -- the exponent is the difference of two of the indices
  have hk : φ N + M ≤ φ (φ N + M) := hφ.id_le _
  refine ⟨φ (φ N + M) - φ N, by omega, fun u hu ↦ ?_⟩
  let y : t.toFinset := ⟨u, Multiset.mem_toFinset.mpr hu⟩
  have h₁ := (dist_le_pi_dist (x (φ (φ N + M))) a y).trans_lt (hN _ ((hφ.id_le N).trans (Nat.le_add_right _ _)))
  have h₂ := (dist_le_pi_dist (x (φ N)) a y).trans_lt (hN N le_rfl)
  have h₃ : dist (u ^ φ (φ N + M)) (u ^ φ N) < ε :=
    (dist_triangle_right _ _ (a y)).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  have h₄ : u ^ φ (φ N + M) - u ^ φ N = u ^ φ N * (u ^ (φ (φ N + M) - φ N) - 1) := by
    rw [mul_sub, mul_one, ← pow_add]
    congr 2
    omega
  rwa [dist_eq_norm, h₄, norm_mul, norm_pow, ht u hu, one_pow, one_mul] at h₃

/-- The real part of a sum of numbers close to `1`. -/
private theorem card_mul_le_re_sum (t : Multiset ℂ) (ht : ∀ u ∈ t, ‖u - 1‖ < 1 / 4) :
    (Multiset.card t : ℝ) * (3 / 4) ≤ t.sum.re := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have h₁ := ih fun c hc ↦ ht c (Multiset.mem_cons_of_mem hc)
    have h₂ := (abs_le.mp (Complex.abs_re_le_norm (a - 1))).1
    have h₃ := ht a (Multiset.mem_cons_self a t)
    rw [Complex.sub_re, Complex.one_re] at h₂
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons]
    push_cast
    linarith

/-- A complex number of absolute value `1` that is not `1` or `-1` is not real. -/
private theorem im_ne_zero_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (h₁ : u ≠ 1) (h₂ : u ≠ -1) : u.im ≠ 0 := by
  intro him
  have hn : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  obtain h | h := mul_self_eq_one_iff.mp hn
  · exact h₁ (Complex.ext (by simp [h]) (by simp [him]))
  · exact h₂ (Complex.ext (by simp [h]) (by simp [him]))

/-- The imaginary parts of the powers of a number of absolute value `1` that is not real do not tend to `0`. -/
private theorem not_tendsto_im_pow {u : ℂ} (hu : ‖u‖ = 1) (hi : u.im ≠ 0) :
    ¬ Tendsto (fun m : ℕ ↦ (u ^ m).im) atTop (𝓝 0) := by
  intro ht
  -- the real parts tend to `0` too, because `im (u ^ (m + 1)) = re (u ^ m) * im u + im (u ^ m) * re u`
  have hre : Tendsto (fun m : ℕ ↦ (u ^ m).re) atTop (𝓝 0) := by
    have h := ((ht.comp (tendsto_add_atTop_nat 1)).sub (ht.mul_const u.re)).div_const u.im
    simp only [zero_mul, sub_zero, zero_div] at h
    refine h.congr fun m ↦ ?_
    rw [Function.comp_apply, pow_succ, Complex.mul_im, add_sub_cancel_right, mul_div_cancel_right₀ _ hi]
  have hsq := (hre.mul hre).add (ht.mul ht)
  simp only [mul_zero, add_zero] at hsq
  have hc (m : ℕ) : (u ^ m).re * (u ^ m).re + (u ^ m).im * (u ^ m).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow, hu, one_pow, one_pow]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hsq.congr hc))

/-- Let `w` be a finite multiset of complex numbers whose largest absolute value is `1`. The power sums of `w` cannot be
real with `∑ u ∈ w, u ^ d ≤ ρ ^ d + r ^ d` for all `d ≥ 1`, where `ρ ≤ 1` and `r < 1`, if `1` and `-1` are not in `w`
or `ρ < 1`. -/
private theorem false_of_re_sum_pow_le {w : Multiset ℂ} {ρ r : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) (hw : ∀ u ∈ w, ‖u‖ ≤ 1) (hex : ∃ u ∈ w, ‖u‖ = 1)
    (hre : ∀ d : ℕ, 1 ≤ d → (w.map (· ^ d)).sum.re ≤ ρ ^ d + r ^ d)
    (him : ∀ d : ℕ, 1 ≤ d → (w.map (· ^ d)).sum.im = 0) (hρ : ρ = 1 → ∀ u ∈ w, u ≠ 1 ∧ u ≠ -1) : False := by
  classical
  -- the elements on the unit circle, and those inside
  set D := w.filter (‖·‖ = 1) with hD
  set O := w.filter (¬ ‖·‖ = 1) with hO
  have hsplit (d : ℕ) : (w.map (· ^ d)).sum = (D.map (· ^ d)).sum + (O.map (· ^ d)).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add, hD, hO, Multiset.filter_add_not]
  have hOt := tendsto_sum_pow_nhds_zero O fun c hc ↦
    (hw c (Multiset.mem_filter.mp hc).1).lt_of_ne (Multiset.mem_filter.mp hc).2
  obtain ⟨u₀, hu₀w, hu₀⟩ := hex
  have hu₀D : u₀ ∈ D := Multiset.mem_filter.mpr ⟨hu₀w, hu₀⟩
  have hD₁ : 1 ≤ Multiset.card D := Multiset.card_pos_iff_exists_mem.mpr ⟨u₀, hu₀D⟩
  by_cases hcase : 2 ≤ Multiset.card D ∨ ρ < 1
  · -- choose `d` large such that all `u ^ d` with `u ∈ D` are close to `1`
    have e₁ : ∀ᶠ m in atTop, ‖(O.map (· ^ m)).sum‖ < 1 / 4 :=
      hOt.norm.eventually (gt_mem_nhds (by norm_num))
    have e₂ : ∀ᶠ m in atTop, r ^ m < 1 / 4 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).eventually (gt_mem_nhds (by norm_num))
    have e₃ : ∀ᶠ m in atTop, ρ < 1 → ρ ^ m < 1 / 4 := by
      by_cases hρl : ρ < 1
      · exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρl).eventually (gt_mem_nhds (by norm_num))).mono
          fun m hm _ ↦ hm
      · exact .of_forall fun m h ↦ absurd h hρl
    obtain ⟨M, hM⟩ := ((e₁.and e₂).and e₃).exists_forall_of_atTop
    obtain ⟨d, hdM, hd⟩ := exists_forall_norm_pow_sub_one_lt D (fun u hu ↦ (Multiset.mem_filter.mp hu).2)
      (ε := 1 / 4) (by norm_num) (max M 1)
    obtain ⟨⟨hO₁, hr₂⟩, hρ₂⟩ := hM d ((le_max_left _ _).trans hdM)
    have h₁ := card_mul_le_re_sum (D.map (· ^ d)) fun v hv ↦ by
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
      exact hd u hu
    have h₂ := (abs_le.mp (Complex.abs_re_le_norm (O.map (· ^ d)).sum)).1
    have h₃ := hre d ((le_max_right _ _).trans hdM)
    rw [hsplit d, Complex.add_re] at h₃
    rw [Multiset.card_map] at h₁
    obtain h | h := hcase
    · have h₄ : (2 : ℝ) ≤ Multiset.card D := by exact_mod_cast h
      linarith [pow_le_one₀ (n := d) hρ₀ hρ₁]
    · have h₄ : (1 : ℝ) ≤ Multiset.card D := by exact_mod_cast hD₁
      linarith [hρ₂ h]
  · -- there is one element on the unit circle, and it is not real
    rw [not_or, not_le, not_lt] at hcase
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show Multiset.card D = 1 by omega)
    obtain rfl : u₀ = a := Multiset.mem_singleton.mp (ha ▸ hu₀D)
    obtain ⟨h₁, h₂⟩ := hρ (hρ₁.antisymm hcase.2) u₀ hu₀w
    refine not_tendsto_im_pow hu₀ (im_ne_zero_of_norm_eq_one hu₀ h₁ h₂) ?_
    have hOi : Tendsto (fun m : ℕ ↦ -(O.map (· ^ m)).sum.im) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_im.tendsto 0).comp hOt).neg
    refine hOi.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h := him m hm
    rw [hsplit m, ha, Complex.add_im, Multiset.map_singleton, Multiset.sum_singleton] at h
    linarith

/-- The power sums of a multiple of a multiset. -/
private theorem sum_pow_eq_pow_mul (s : Multiset ℂ) {R : ℝ} (hR : R ≠ 0) (d : ℕ) :
    (s.map (· ^ d)).sum = (R ^ d : ℝ) * ((s.map (· / (R : ℂ))).map (· ^ d)).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun b _ ↦ ?_)
  rw [Function.comp_apply, div_pow, Complex.ofReal_pow, mul_div_cancel₀]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR)

section

variable {q : ℕ} {s : Multiset ℂ} {N : ℕ → ℕ}

/-- The real part and the imaginary part of the equation for `N m`. -/
private theorem re_im_of_natCast_eq (hN : ∀ m, 1 ≤ m → (N m : ℂ) = q ^ m + 1 - (s.map (· ^ m)).sum) {m : ℕ}
    (hm : 1 ≤ m) : (N m : ℝ) = q ^ m + 1 - (s.map (· ^ m)).sum.re ∧ (s.map (· ^ m)).sum.im = 0 := by
  have h : ((N m : ℝ) : ℂ) = ((q ^ m + 1 : ℝ) : ℂ) - (s.map (· ^ m)).sum := by simpa using hN m hm
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
  rw [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im] at him
  exact ⟨hre, by linarith⟩

/-- **The numbers in the error term are smaller than `q`.** Let `q ≥ 2`, and let `s` be a finite multiset of complex
numbers that does not contain `q` and `-q`. If `q ^ m + 1 - ∑ b ∈ s, b ^ m` is a natural number for every `m ≥ 1`, then
the elements of `s` have absolute value less than `q`. -/
theorem norm_lt_of_natCast_eq_pow_add_one_sub (hq : 2 ≤ q) (hs : ∀ b ∈ s, b ≠ q ∧ b ≠ -q)
    (hN : ∀ m, 1 ≤ m → (N m : ℂ) = q ^ m + 1 - (s.map (· ^ m)).sum) {b : ℂ} (hb : b ∈ s) : ‖b‖ < q := by
  by_contra! hc
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- divide by the largest absolute value `R`
  obtain ⟨b₀, hb₀, hmax⟩ := Multiset.exists_max_image (fun b : ℂ ↦ ‖b‖) (show s ≠ 0 by rintro rfl; simp at hb)
  set R := ‖b₀‖
  have hqR : (q : ℝ) ≤ R := hc.trans (hmax b hb)
  have hR₀ : 0 < R := hq₀.trans_le hqR
  have hR₂ : 2 ≤ R := le_trans (by exact_mod_cast hq) hqR
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
  have hnorm (b : ℂ) : ‖b / R‖ = ‖b‖ / R := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le]
  refine false_of_re_sum_pow_le (w := s.map (· / (R : ℂ))) (ρ := q / R) (r := 1 / R) (by positivity)
    ((div_le_one hR₀).mpr hqR) (by positivity) ((div_lt_one hR₀).mpr (by linarith)) (fun u hu ↦ ?_)
    ⟨b₀ / R, Multiset.mem_map_of_mem _ hb₀, (hnorm b₀).trans (div_self hR₀.ne')⟩ (fun d hd ↦ ?_) (fun d hd ↦ ?_)
    fun hρ u hu ↦ ?_
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hu
    exact (hnorm b).trans_le ((div_le_one hR₀).mpr (hmax b hb))
  · have h := (re_im_of_natCast_eq hN hd).1
    rw [sum_pow_eq_pow_mul s hR₀.ne' d, Complex.re_ofReal_mul] at h
    rw [div_pow, div_pow, one_pow, ← add_div, le_div_iff₀ (pow_pos hR₀ d)]
    linarith [(N d).cast_nonneg (α := ℝ)]
  · have h := (re_im_of_natCast_eq hN hd).2
    rw [sum_pow_eq_pow_mul s hR₀.ne' d, Complex.im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_pos hR₀ d).ne'
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hu
    have hRq : (R : ℂ) = q := by rw [← (div_eq_one_iff_eq hR₀.ne').mp hρ, Complex.ofReal_natCast]
    refine ⟨fun h ↦ (hs b hb).1 ?_, fun h ↦ (hs b hb).2 ?_⟩
    · rw [(div_eq_one_iff_eq hRc).mp h, hRq]
    · rw [(div_eq_iff hRc).mp h, hRq, neg_one_mul]

/-- **Many points over all extensions of large degree.** Let `q ≥ 2`, and let `s` be a finite multiset of complex
numbers that does not contain `q` and `-q`. If `N m = q ^ m + 1 - ∑ b ∈ s, b ^ m` is a natural number for every `m ≥ 1`,
then `N m` is at least `q ^ m / 2` for all large `m`. -/
theorem eventually_pow_le_two_mul_of_natCast_eq (hq : 2 ≤ q) (hs : ∀ b ∈ s, b ≠ q ∧ b ≠ -q)
    (hN : ∀ m, 1 ≤ m → (N m : ℂ) = q ^ m + 1 - (s.map (· ^ m)).sum) : ∀ᶠ m in atTop, q ^ m ≤ 2 * N m := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht := tendsto_sum_pow_nhds_zero (s.map (· / ((q : ℝ) : ℂ))) fun u hu ↦ by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hu
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq₀.le, div_lt_one hq₀]
    exact norm_lt_of_natCast_eq_pow_add_one_sub hq hs hN hb
  filter_upwards [eventually_ge_atTop 1, ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by norm_num))]
    with m hm hlt
  have h := (re_im_of_natCast_eq hN hm).1
  rw [sum_pow_eq_pow_mul s hq₀.ne' m, Complex.re_ofReal_mul] at h
  have h₁ := (Complex.re_le_norm _).trans_lt hlt
  have h₂ : (q ^ m : ℝ) ≤ 2 * N m := by nlinarith [pow_pos hq₀ m]
  exact_mod_cast h₂

end

end Functoriality
