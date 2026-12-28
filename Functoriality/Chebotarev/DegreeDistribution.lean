/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Chebotarev.Density
public import Functoriality.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import Functoriality.Chebotarev.ZetaFunction
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField

/-!
# The degrees of the places are equidistributed in residue classes

Let `F` be a global function field and `n ≥ 1`. For every residue class modulo `n`, the places of `F` whose degree lies
in this class have Dirichlet density `1 / n`. This is Chebotarev's theorem for the extension of the constants of degree
`n`: the Frobenius element at `v` is the `deg v`-th power of the generator `x ↦ x ^ q` of the Galois group.

The proof is the one of Dirichlet's theorem on primes in arithmetic progressions. The `L`-function of the character
`v ↦ ζ ^ deg v`, for an `n`-th root of unity `ζ`, is `z ↦ Z(ζ z)`, and `ZetaFunction.lean` describes it near `1 / q`.

* `hasStrongDirichletDensity_setOf_degree_modEq`: the theorem.
* `tendsto_placeSum_univ_atTop` and `hasDirichletDensity_univ`: the sum of `t ^ deg v` over all places tends to
  infinity, and the set of all places has Dirichlet density `1`.
* `hasStrongDirichletDensity_setOf_degree_constantsEquiv_modEq`: the theorem for a function field over a field that is
  smaller than its exact field of constants.
-/

@[expose] public section

open TauCeti Filter Asymptotics
open scoped Topology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-! ### The logarithm of the zeta function -/

/-- The logarithm of the zeta function for `|z| < 1 / q`: the sum of `-log (1 - z ^ deg v)` over all places `v`. -/
private noncomputable def logZeta (k F : Type) [Field k] [Field F] [Algebra k F] (z : ℂ) : ℂ :=
  ∑' v : Place k F, -Complex.log (1 - z ^ v.degree)

/-- For `|z| < 1 / q` every term `z ^ deg v` has absolute value at most `1 / 2`. -/
private theorem norm_pow_degree_le_half [Finite k] (hF : IsFunctionField k F) {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹)
    (v : Place k F) : ‖z ^ v.degree‖ ≤ 1 / 2 := by
  have hq : (Nat.card k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast Finite.one_lt_card (α := k))
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg z) (by linarith)
    (Nat.one_le_iff_ne_zero.mp (v.one_le_degree_of_isFunctionField hF))).trans (hz.le.trans hq)

/-- The terms of the logarithmic series are bounded by the terms of a geometric series. -/
private theorem norm_pow_div_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) (j : ℕ) : ‖w ^ j / j‖ ≤ ‖w‖ * (2 * (1 / 2) ^ j) := by
  rcases j with - | j
  · simp
  · rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ', pow_succ']
    calc ‖w‖ * ‖w‖ ^ j / (j + 1 : ℕ) ≤ ‖w‖ * (1 / 2) ^ j / 1 := by
          gcongr
          simp
      _ = _ := by ring

/-- The terms `z ^ (deg v * j) / j` with a given exponent `deg v * j = r` add up to `N_r z ^ r / r`. -/
private theorem tsum_fiber_eq [Finite k] (hF : IsFunctionField k F) (z : ℂ) (r : ℕ) :
    ∑' p : (fun p : Place k F × ℕ ↦ p.1.degree * p.2) ⁻¹' {r}, (z ^ p.1.1.degree) ^ p.1.2 / p.1.2 =
      pointCount k F r * z ^ r / r := by
  have hdeg (v : Place k F) : v.degree ≠ 0 := Nat.one_le_iff_ne_zero.mp (v.one_le_degree_of_isFunctionField hF)
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 (p : (fun p : Place k F × ℕ ↦ p.1.degree * p.2) ⁻¹' {0}) : p.1.2 = 0 :=
      (mul_eq_zero.mp p.2).resolve_left (hdeg _)
    simp [h0]
  -- the pairs correspond to the places whose degree divides `r`
  let e : {v : Place k F | v.degree ∣ r} ≃ (fun p : Place k F × ℕ ↦ p.1.degree * p.2) ⁻¹' {r} :=
    { toFun v := ⟨(v, r / (v : Place k F).degree), Nat.mul_div_cancel' v.2⟩
      invFun p := ⟨p.1.1, Dvd.intro _ p.2⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext <| Prod.ext rfl <|
        Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (hdeg _)) (Eq.symm p.2) }
  have : Finite {v : Place k F | v.degree ∣ r} :=
    (Place.finite_setOf_degree_le hF r).subset fun v hv ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hv
  have := Fintype.ofFinite {v : Place k F | v.degree ∣ r}
  rw [← e.tsum_eq, pointCount_eq_finsum hF, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.cast_sum,
    tsum_fintype, mul_div_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
  change (z ^ v.degree) ^ (r / v.degree) / (r / v.degree : ℕ) = v.degree * (z ^ r / r)
  rw [← pow_mul, Nat.mul_div_cancel' hv, Nat.cast_div hv (Nat.cast_ne_zero.mpr (hdeg v))]
  field_simp

/-- The exponential of `logZeta` is the zeta function: the exponent `∑ N_r z ^ r / r` of the zeta function is the sum of
`z ^ (deg v * j) / j` over all places `v` and all `j ≥ 1`. -/
private theorem exp_logZeta [IsGlobalFunctionField k F] {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    Complex.exp (logZeta k F z) = zetaFunction k F z := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hle := norm_pow_degree_le_half hF hz
  have hs : Summable fun p : Place k F × ℕ ↦ (z ^ p.1.degree) ^ p.2 / p.2 :=
    .of_norm_bounded ((summable_pow_degree hF (norm_nonneg z) hz).mul_of_nonneg
      (summable_geometric_two.mul_left 2) (fun _ ↦ by positivity) fun _ ↦ by positivity) fun p ↦ by
        simpa using norm_pow_div_le (hle p.1) p.2
  rw [zetaFunction_eq_exp k F hz]
  congr 1
  calc logZeta k F z = ∑' p : Place k F × ℕ, (z ^ p.1.degree) ^ p.2 / p.2 := by
        rw [hs.tsum_prod]
        exact tsum_congr fun v ↦ (Complex.hasSum_taylorSeries_neg_log ((hle v).trans_lt one_half_lt_one)).tsum_eq.symm
    _ = ∑' r : ℕ, (pointCount k F r : ℂ) * z ^ r / r := by
        rw [← (hs.hasSum.tsum_fiberwise fun p ↦ p.1.degree * p.2).tsum_eq]
        exact tsum_congr (tsum_fiber_eq hF z)

/-- A bound for `-log (1 - w)` on the disc of radius `1 / 2`. -/
private theorem norm_neg_log_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖-Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := by
  simpa [sub_eq_add_neg] using Complex.norm_log_one_add_half_le_self (z := -w) (by simpa using hw)

/-- On the disc of radius `1 / 2` the function `-log (1 - w)` differs from `w` by at most `|w| ^ 2`. -/
private theorem norm_neg_log_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖-Complex.log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -w) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add, ← norm_neg, neg_add'] at h
  have h2 : (1 - ‖w‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  nlinarith [sq_nonneg ‖w‖]

/-- For `|z| < 1 / q` the logarithm of the zeta function differs from the sum of `z ^ deg v` by at most a constant. -/
private theorem norm_logZeta_sub_le [Finite k] (hF : IsFunctionField k F) {z : ℂ} (hz : ‖z‖ < (Nat.card k : ℝ)⁻¹) :
    ‖logZeta k F z - ∑' v : Place k F, z ^ v.degree‖ ≤ ∑' v : Place k F, (Nat.card k : ℝ)⁻¹ ^ (2 * v.degree) := by
  have hle := norm_pow_degree_le_half hF hz
  have hs : Summable fun v : Place k F ↦ ‖z ^ v.degree‖ := by
    simpa using summable_pow_degree hF (norm_nonneg z) hz
  have hlog : Summable fun v : Place k F ↦ -Complex.log (1 - z ^ v.degree) :=
    .of_norm_bounded (hs.mul_left (3 / 2)) fun v ↦ norm_neg_log_le (hle v)
  rw [logZeta, ← hlog.tsum_sub hs.of_norm]
  refine tsum_of_norm_bounded (summable_pow_two_mul_degree hF (by positivity) le_rfl).hasSum fun v ↦
    (norm_neg_log_sub_le (hle v)).trans ?_
  rw [norm_pow, ← pow_mul, mul_comm]
  gcongr

/-- The logarithm of the zeta function is continuous for `|z| < 1 / q`. -/
private theorem continuousOn_logZeta [Finite k] (hF : IsFunctionField k F) :
    ContinuousOn (logZeta k F) (Metric.ball 0 (Nat.card k : ℝ)⁻¹) := by
  intro z hz
  -- the sum converges uniformly on every smaller disc
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between (mem_ball_zero_iff.mp hz)
  refine (ContinuousOn.continuousAt ?_ (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzρ))).continuousWithinAt
  have hle (w : ℂ) (hw : w ∈ Metric.ball 0 ρ) := norm_pow_degree_le_half hF ((mem_ball_zero_iff.mp hw).trans hρ)
  refine continuousOn_tsum (fun v ↦ ?_)
    ((summable_pow_degree hF ((norm_nonneg z).trans hzρ.le) hρ).mul_left (3 / 2)) fun v w hw ↦ ?_
  · refine (ContinuousOn.clog (by fun_prop) fun w hw ↦ ?_).neg
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact (hle w hw v).trans_lt one_half_lt_one)
  · refine (norm_neg_log_le (hle w hw v)).trans ?_
    rw [norm_pow]
    gcongr
    exact (mem_ball_zero_iff.mp hw).le

/-! ### The sums over all places, twisted by roots of unity -/

/-- The number `1 / q` is positive. -/
private theorem inv_card_pos (k : Type) [Field k] [Finite k] : 0 < (Nat.card k : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

/-- The argument of the logarithm in the definition of the strong density is positive for `t < 1 / q`. -/
private theorem one_sub_card_mul_pos [Finite k] {t : ℝ} (ht : t < (Nat.card k : ℝ)⁻¹) : 0 < 1 - Nat.card k * t := by
  rwa [sub_pos, ← lt_inv_mul_iff₀ (Nat.cast_pos.mpr Nat.card_pos), mul_one]

/-- A continuous function `f` on an interval `(a, b)` such that `exp ∘ f` has a nonzero limit at `b` is bounded near
`b`: close to `b` it differs by a constant from a branch of the logarithm of `exp ∘ f`. -/
private theorem isBigO_one_of_tendsto_exp {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Ioo a b))
    {L : ℂ} (hL : L ≠ 0) (h : Tendsto (fun t ↦ Complex.exp (f t)) (𝓝[<] b) (𝓝 L)) :
    f =O[𝓝[<] b] fun _ ↦ (1 : ℝ) := by
  replace h : Tendsto (fun t ↦ Complex.exp (f t) / L) (𝓝[<] b) (𝓝 1) := by simpa [hL] using h.div_const L
  -- on an interval `(c, b)` the logarithm of `exp (f t) / L` is continuous
  obtain ⟨c, hc, hcb⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).mp
    (h.eventually_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  replace hf := hf.mono (Set.Ioo_subset_Ioo_left hc.1)
  obtain ⟨t₀, ht₀⟩ := exists_between hc.2
  -- so its difference from `f` is a continuous function with constant exponential, hence constant
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ Set.Ioo c b, f t - Complex.log (Complex.exp (f t) / L) = C :=
    ⟨_, fun t ht ↦ Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Ioo
      (hf.sub ((hf.cexp.div_const L).clog hcb))
      (fun s _ s' _ ↦ Subtype.ext <| by simp [Complex.exp_sub, Complex.exp_log, hL]) ht ht₀⟩
  refine (((h.clog Complex.one_mem_slitPlane).const_add C).congr' ?_).isBigO_one ℝ
  filter_upwards [Ioo_mem_nhdsLT hc.2] with t ht
  rw [← hC t ht, sub_add_cancel]

/-- For a root of unity `ζ ≠ 1` the sum of `(ζ t) ^ deg v` over all places is bounded near `t = 1 / q`. For `ζ = 1` it
is `-log (1 - q t)` up to a bounded error. -/
private theorem isBigO_tsum_pow_degree [IsGlobalFunctionField k F] {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : ζ ^ n = 1) :
    (fun t : ℝ ↦ ∑' v : Place k F, (ζ * t) ^ v.degree +
        if ζ = 1 then (Real.log (1 - Nat.card k * t) : ℂ) else 0)
      =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hIoo := Ioo_mem_nhdsLT (inv_card_pos k)
  have hmem (t : ℝ) (ht : t ∈ Set.Ioo 0 (Nat.card k : ℝ)⁻¹) : ‖ζ * t‖ < (Nat.card k : ℝ)⁻¹ := by
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  -- replace the sum by the logarithm of the zeta function
  suffices h : (fun t : ℝ ↦ logZeta k F (ζ * t) + if ζ = 1 then (Real.log (1 - Nat.card k * t) : ℂ) else 0)
      =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ) by
    have hsub : (fun t : ℝ ↦ logZeta k F (ζ * t) - ∑' v : Place k F, (ζ * t) ^ v.degree)
        =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ) :=
      .of_bound _ (mem_of_superset hIoo fun t ht ↦ by simpa using norm_logZeta_sub_le hF (hmem t ht))
    exact (h.sub hsub).congr_left fun t ↦ by abel
  have hcont : ContinuousOn (fun t : ℝ ↦ logZeta k F (ζ * t)) (Set.Ioo 0 (Nat.card k : ℝ)⁻¹) :=
    (continuousOn_logZeta hF).comp (by fun_prop) fun t ht ↦ mem_ball_zero_iff.mpr (hmem t ht)
  -- the exponential of the new function has a nonzero limit
  rcases eq_or_ne ζ 1 with rfl | hζ'
  · obtain ⟨L, hL, h⟩ := exists_tendsto_one_sub_mul_zetaFunction k F
    simp only [ite_true]
    refine isBigO_one_of_tendsto_exp (inv_card_pos k) (hcont.add ?_) hL (h.congr' ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.log (by fun_prop) fun t ht ↦ (one_sub_card_mul_pos ht.2).ne')
    · filter_upwards [hIoo] with t ht
      rw [Complex.exp_add, exp_logZeta (hmem t ht), ← Complex.ofReal_exp, Real.exp_log (one_sub_card_mul_pos ht.2),
        one_mul, mul_comm]
      push_cast
      rfl
  · obtain ⟨L, hL, h⟩ := exists_tendsto_zetaFunction k F hn hζ hζ'
    simp only [hζ', ite_false, add_zero]
    refine isBigO_one_of_tendsto_exp (inv_card_pos k) hcont hL (h.congr' ?_)
    filter_upwards [hIoo] with t ht using (exp_logZeta (hmem t ht)).symm

/-- Orthogonality of the characters of `ℤ / n`: the sum over the places in a residue class of the degree is a linear
combination of the sums over all places, twisted by the `n`-th roots of unity. -/
private theorem natCast_mul_placeSum_eq [Finite k] (hF : IsFunctionField k F) (n : ℕ) [NeZero n] (a : ℕ) {t : ℝ}
    (h0 : 0 ≤ t) (ht : t < (Nat.card k : ℝ)⁻¹) :
    (n * placeSum {v : Place k F | v.degree ≡ a [MOD n]} t : ℂ) =
      ∑ x : ZMod n, ZMod.stdAddChar (-(x * (a : ZMod n))) *
        ∑' v : Place k F, (ZMod.stdAddChar x * t : ℂ) ^ v.degree := by
  classical
  have hs (x : ZMod n) : Summable fun v : Place k F ↦
      ZMod.stdAddChar (-(x * (a : ZMod n))) * (ZMod.stdAddChar x * t : ℂ) ^ v.degree := by
    refine .mul_left _ (.of_norm ?_)
    simpa [abs_of_nonneg h0] using summable_pow_degree hF h0 ht
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun x _ ↦ hs x, placeSum, tsum_subtype _ fun v : Place k F ↦ t ^ v.degree,
    Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  have hx (x : ZMod n) : ZMod.stdAddChar (-(x * (a : ZMod n))) * (ZMod.stdAddChar x * t : ℂ) ^ v.degree =
      ZMod.stdAddChar (x * ((v.degree : ZMod n) - (a : ZMod n))) * t ^ v.degree := by
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, ← mul_assoc, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 2
    ring
  simp_rw [hx, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card, sub_eq_zero,
    ZMod.natCast_eq_natCast_iff, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-! ### The equidistribution of the degrees -/

/-- The places whose degree lies in a given residue class modulo `n` have density `1 / n`. -/
theorem hasStrongDirichletDensity_setOf_degree_modEq [IsGlobalFunctionField k F] {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    HasStrongDirichletDensity {v : Place k F | v.degree ≡ a [MOD n]} (1 / n) := by
  have : NeZero n := ⟨hn⟩
  have : Finite k := IsGlobalFunctionField.finite F
  have hψ (x : ZMod n) : (ZMod.stdAddChar x : ℂ) ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hψ' (x : ZMod n) : (ZMod.stdAddChar x : ℂ) = 1 ↔ x = 0 :=
    ZMod.injective_stdAddChar.eq_iff' (AddChar.map_zero_eq_one _)
  have h := IsBigO.fun_sum (s := Finset.univ) fun x _ ↦
    (isBigO_tsum_pow_degree (k := k) (F := F) hn (hψ x)).const_mul_left (ZMod.stdAddChar (-(x * (a : ZMod n))))
  rw [HasStrongDirichletDensity, ← Complex.isBigO_ofReal_left]
  refine (h.const_mul_left (1 / n : ℂ)).congr' ?_ .rfl
  filter_upwards [Ioo_mem_nhdsLT (inv_card_pos k)] with t ht
  -- only the trivial character contributes a logarithm
  have hlog : ∑ x : ZMod n, (ZMod.stdAddChar (-(x * (a : ZMod n))) : ℂ) *
      (if ZMod.stdAddChar x = (1 : ℂ) then (Real.log (1 - Nat.card k * t) : ℂ) else 0) =
        Real.log (1 - Nat.card k * t) := by
    simp [hψ']
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← natCast_mul_placeSum_eq (IsGlobalFunctionField.isFunctionField k F) n a ht.1.le ht.2, hlog]
  push_cast
  field_simp

/-- The set of all places of a global function field has density `1`. -/
theorem hasStrongDirichletDensity_univ [IsGlobalFunctionField k F] :
    HasStrongDirichletDensity (Set.univ : Set (Place k F)) 1 := by
  simpa [Nat.modEq_one] using hasStrongDirichletDensity_setOf_degree_modEq (k := k) (F := F) one_ne_zero 0

/-- The sum over all places of a global function field tends to infinity when `t` tends to `1 / q` from below. So the
quotients in the definition of Dirichlet density have a meaning, and finitely many places do not change the density. -/
theorem tendsto_placeSum_univ_atTop [IsGlobalFunctionField k F] :
    Tendsto (placeSum (Set.univ : Set (Place k F))) (𝓝[<] (Nat.card k : ℝ)⁻¹) atTop :=
  have : Finite k := IsGlobalFunctionField.finite F
  hasStrongDirichletDensity_univ.tendsto_placeSum_atTop one_pos

/-- The set of all places of a global function field has Dirichlet density `1`. -/
theorem hasDirichletDensity_univ [IsGlobalFunctionField k F] :
    HasDirichletDensity (Set.univ : Set (Place k F)) 1 :=
  have : Finite k := IsGlobalFunctionField.finite F
  hasStrongDirichletDensity_univ.hasDirichletDensity hasStrongDirichletDensity_univ

/-! ### Larger fields of constants -/

/-- Let `k'` be a field of constants that is algebraic over `k`. The degree of a place over `k` is `[k' : k]` times its
degree over `k'`. -/
theorem finrank_mul_degree_constantsEquiv {k k' E : Type*} [Field k] [Field k'] [Field E] [Algebra k k'] [Algebra k E]
    [Algebra k' E] [IsScalarTower k k' E] [Algebra.IsIntegral k k'] (w : Place k E) :
    Module.finrank k k' * (Place.constantsEquiv k k' E w).degree = w.degree := by
  have h : (Place.constantsEquiv k k' E w).restrict k E = w :=
    Place.ext <| by rw [Place.valuation_restrict_self, Place.valuation_constantsEquiv]
  rw [← Place.degree_restrict_self, h]

/-- The strong density does not depend on the field of constants: a set of places that has strong density `δ` over a
finite extension `k'` of `k` also has strong density `δ` over `k`. -/
theorem HasStrongDirichletDensity.preimage_constantsEquiv {k' E : Type} [Finite k] [Field k'] [Finite k'] [Field E]
    [Algebra k k'] [Algebra k E] [Algebra k' E] [IsScalarTower k k' E] [Algebra.IsIntegral k k'] {S : Set (Place k' E)}
    {δ : ℝ} (hS : HasStrongDirichletDensity S δ) :
    HasStrongDirichletDensity (Place.constantsEquiv k k' E ⁻¹' S) δ := by
  have hc : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  have hcard : (Nat.card k' : ℝ) = Nat.card k ^ Module.finrank k k' := by
    exact_mod_cast Module.natCard_eq_pow_finrank (K := k) (V := k')
  -- substitute `t ^ [k' : k]` in the sum over `k'`
  have hsum (t : ℝ) : placeSum (Place.constantsEquiv k k' E ⁻¹' S) t = placeSum S (t ^ Module.finrank k k') := by
    rw [placeSum, placeSum, ← ((Place.constantsEquiv k k' E).subtypeEquiv fun _ ↦ .rfl).tsum_eq]
    refine tsum_congr fun w ↦ ?_
    rw [← pow_mul, ← finrank_mul_degree_constantsEquiv (k' := k') (w : Place k E)]
    rfl
  have hlim : Tendsto (fun t : ℝ ↦ t ^ Module.finrank k k') (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝[<] (Nat.card k' : ℝ)⁻¹) := by
    rw [hcard, ← inv_pow, ← nhdsWithin_Ioo_eq_nhdsLT (inv_card_pos k)]
    exact (continuous_pow _).continuousWithinAt.tendsto_nhdsWithin fun t ht ↦ pow_lt_pow_left₀ ht.2 ht.1.le hc
  -- the quotient of `1 - (q t) ^ [k' : k]` by `1 - q t` is a geometric sum
  have hlog : (fun t : ℝ ↦ Real.log (1 - Nat.card k * t) - Real.log (1 - Nat.card k' * t ^ Module.finrank k k'))
      =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ) := by
    have hq : (Nat.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcont : ContinuousAt (fun t : ℝ ↦ -Real.log (∑ i ∈ Finset.range (Module.finrank k k'), (Nat.card k * t) ^ i))
        (Nat.card k : ℝ)⁻¹ := (ContinuousAt.log (by fun_prop) (by simp [hq, hc])).neg
    refine ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).isBigO_one ℝ
    filter_upwards [Ioo_mem_nhdsLT (inv_card_pos k)] with t ht
    rw [hcard, ← mul_pow, ← mul_neg_geom_sum, Real.log_mul (one_sub_card_mul_pos ht.2).ne'
      (geom_sum_pos (mul_nonneg (Nat.cast_nonneg _) ht.1.le) hc).ne']
    ring
  refine ((hS.comp_tendsto hlim).add (hlog.const_mul_left δ)).congr_left fun t ↦ ?_
  simp only [Function.comp_apply, hsum]
  ring

/-- The same as `hasStrongDirichletDensity_setOf_degree_modEq`, for a function field over `k` with a larger field of
constants `k'`: the residue class is the one of the degree over `k'`, but the density is formed with the degrees over
`k`. -/
theorem hasStrongDirichletDensity_setOf_degree_constantsEquiv_modEq {k' E : Type} [Finite k] [Field k'] [Field E]
    [Algebra k k'] [Algebra k E] [Algebra k' E] [IsScalarTower k k' E] [Algebra.IsIntegral k k']
    [IsGlobalFunctionField k' E] {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    HasStrongDirichletDensity {w : Place k E | (Place.constantsEquiv k k' E w).degree ≡ a [MOD n]} (1 / n) :=
  have : Finite k' := IsGlobalFunctionField.finite E
  (hasStrongDirichletDensity_setOf_degree_modEq hn a).preimage_constantsEquiv

end Functoriality
