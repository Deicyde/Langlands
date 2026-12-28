/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Zeta.Value

/-!
# Dirichlet density of sets of places

Let `F` be a function field over a finite field `k` with `q` elements. Its places have the size `|v| = q ^ deg v`. A set
`S` of places has Dirichlet density `δ` if the sum of `|v| ^ (-s)` over `S`, divided by the same sum over all places,
tends to `δ` when the real number `s > 1` tends to `1`. We write the sums as power series in `t = q ^ (-s)`.

* `placeSum S t`: the sum of `t ^ deg v` over the places in `S`. It converges for `0 ≤ t < 1 / q`.
* `HasDirichletDensity S δ`: the set `S` has Dirichlet density `δ`. `hasDirichletDensity_iff_tendsto_rpow` is the same
  definition in terms of `s`.
* `HasStrongDirichletDensity S δ`: the sum over `S` is `δ * log (1 / (1 - q t))` up to a bounded error. The proof of
  Chebotarev's theorem adds up such sums, and bounded errors are easier to add than quotients.

The field `k` need not be the exact field of constants of `F`: the definitions also serve finite extensions of `F`, and
such an extension may have more constants.
-/

@[expose] public section

open TauCeti Filter Asymptotics
open scoped ENNReal Topology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The sum of `t ^ deg v` over the places `v` in the set `S`. For `t = q ^ (-s)`, where `q` is the number of elements
of `k`, it is the sum of `|v| ^ (-s)`. -/
noncomputable def placeSum (S : Set (Place k F)) (t : ℝ) : ℝ :=
  ∑' v : S, t ^ (v : Place k F).degree

/-- The set `S` of places has **Dirichlet density** `δ`: the quotient of the sum of `t ^ deg v` over `S` by the sum over
all places tends to `δ` when `t` tends to `1 / q` from below. -/
def HasDirichletDensity (S : Set (Place k F)) (δ : ℝ) : Prop :=
  Tendsto (fun t ↦ placeSum S t / placeSum (Set.univ : Set (Place k F)) t) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 δ)

/-- A strong form of Dirichlet density: the sum of `t ^ deg v` over `S` differs from `δ * log (1 / (1 - q t))` by a
function that is bounded when `t` tends to `1 / q` from below. -/
def HasStrongDirichletDensity (S : Set (Place k F)) (δ : ℝ) : Prop :=
  (fun t : ℝ ↦ placeSum S t + δ * Real.log (1 - Nat.card k * t)) =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ)

section Basic

variable {S T : Set (Place k F)} {δ ε t : ℝ}

/-- The sum over a set of places is nonnegative for `t ≥ 0`. -/
theorem placeSum_nonneg (h0 : 0 ≤ t) : 0 ≤ placeSum S t :=
  tsum_nonneg fun _ ↦ pow_nonneg h0 _

/-- Every place is an effective divisor, so the sum over all places is at most the value of the zeta function. -/
private theorem tsum_pow_degree_le_zetaValue [Finite k] (hF : IsFunctionField k F) (x : ℝ≥0∞) :
    ∑' v : Place k F, x ^ v.degree ≤ zetaValue k F x := by
  rw [zetaValue_def, ← tsum_fiberwise _ Place.degree]
  refine tsum_le_tsum fun n ↦ ?_
  -- there are at most as many places of degree `n` as effective divisors of degree `n`
  have hcard : placeCount k F n ≤ effectiveDivisorCount k F n := by
    rw [placeCount_def, effectiveDivisorCount_def]
    exact Set.ncard_le_ncard_of_injOn _
      (fun v hv ↦ ⟨AlgebraicGeometry.WeilDivisor.ofPoint_nonneg v, (Divisor.degree_ofPoint v).trans (congrArg _ hv)⟩)
      AlgebraicGeometry.WeilDivisor.ofPoint_injective.injOn
      ((Divisor.finite_setOf_nonneg_degree_le hF n).subset fun D hD ↦ ⟨hD.1, hD.2.le⟩)
  calc ∑' v : Place.degree ⁻¹' {n}, x ^ (v : Place k F).degree
      = ∑' _ : {v : Place k F | v.degree = n}, x ^ n := tsum_congr fun v ↦ congrArg (x ^ ·) v.2
    _ = placeCount k F n * x ^ n := by
        rw [ENNReal.tsum_set_const, placeCount_def, ← (Place.finite_setOf_degree_eq hF n).cast_ncard_eq,
          ENat.toENNReal_coe]
    _ ≤ effectiveDivisorCount k F n * x ^ n := by gcongr

/-- The sum over all places converges for `0 ≤ t < 1 / q`. -/
theorem summable_pow_degree [Finite k] (hF : IsFunctionField k F) (h0 : 0 ≤ t) (ht : t < (Nat.card k : ℝ)⁻¹) :
    Summable fun v : Place k F ↦ t ^ v.degree := by
  have hlt : ENNReal.ofReal t < (Nat.card k : ℝ≥0∞)⁻¹ :=
    (ENNReal.ofReal_lt_iff_lt_toReal h0 (by simp [(Nat.card_pos (α := k)).ne'])).2 (by simpa using ht)
  simpa [h0] using ENNReal.summable_toReal
    (ne_top_of_le_ne_top (zetaValue_ne_top hF hlt) (tsum_pow_degree_le_zetaValue hF _))

/-- The sum of the squares converges beyond `1 / q`: it is bounded for `0 ≤ t ≤ 1 / q`. -/
theorem summable_pow_two_mul_degree [Finite k] (hF : IsFunctionField k F) (h0 : 0 ≤ t) (ht : t ≤ (Nat.card k : ℝ)⁻¹) :
    Summable fun v : Place k F ↦ t ^ (2 * v.degree) := by
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
  have hlt : t ^ 2 < (Nat.card k : ℝ)⁻¹ := calc
    t ^ 2 ≤ (Nat.card k : ℝ)⁻¹ ^ 2 := by gcongr
    _ < (Nat.card k : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) one_lt_two
  simpa only [pow_mul] using summable_pow_degree hF (sq_nonneg t) hlt

/-- The sum over a set of places grows with the set. -/
theorem placeSum_mono [Finite k] (hF : IsFunctionField k F) (hST : S ⊆ T) (h0 : 0 ≤ t)
    (ht : t < (Nat.card k : ℝ)⁻¹) : placeSum S t ≤ placeSum T t :=
  have h := summable_pow_degree hF h0 ht
  (h.subtype (· ∈ S)).tsum_le_tsum_of_inj (Set.inclusion hST) (Set.inclusion_injective hST)
    (fun _ _ ↦ pow_nonneg h0 _) (fun _ ↦ le_rfl) (h.subtype (· ∈ T))

/-- The sum over the union of two disjoint sets of places is the sum of the two sums. -/
theorem placeSum_union [Finite k] (hF : IsFunctionField k F) (hST : Disjoint S T) (h0 : 0 ≤ t)
    (ht : t < (Nat.card k : ℝ)⁻¹) : placeSum (S ∪ T) t = placeSum S t + placeSum T t :=
  have h := summable_pow_degree hF h0 ht
  (h.subtype (· ∈ S)).tsum_union_of_disjoint hST (h.subtype (· ∈ T))

/-- The sum over a finite union of disjoint sets of places is the sum of the sums. -/
theorem placeSum_iUnion [Finite k] (hF : IsFunctionField k F) {ι : Type*} [Fintype ι] {A : ι → Set (Place k F)}
    (hA : Pairwise (Function.onFun Disjoint A)) (h0 : 0 ≤ t) (ht : t < (Nat.card k : ℝ)⁻¹) :
    placeSum (⋃ i, A i) t = ∑ i, placeSum (A i) t := by
  have h : placeSum (⋃ i ∈ Finset.univ, A i) t = ∑ i, placeSum (A i) t :=
    Summable.tsum_finset_bUnion_disjoint (hA.set_pairwise _) fun i _ ↦
      (summable_pow_degree hF h0 ht).subtype (· ∈ A i)
  simpa using h

/-- Finitely many places contribute a bounded amount. -/
theorem isBigO_placeSum_of_finite (hS : S.Finite) : placeSum S =O[𝓝[<] (Nat.card k : ℝ)⁻¹] fun _ ↦ (1 : ℝ) := by
  have := hS.fintype
  -- the sum is a polynomial in `t`
  have h : Continuous (placeSum S) := by
    unfold placeSum
    simp only [tsum_fintype]
    fun_prop
  exact h.continuousWithinAt.tendsto.isBigO_one ℝ

/-- The strong densities of two disjoint sets of places add up. -/
theorem HasStrongDirichletDensity.union [Finite k] (hF : IsFunctionField k F) (hST : Disjoint S T)
    (hS : HasStrongDirichletDensity S δ) (hT : HasStrongDirichletDensity T ε) :
    HasStrongDirichletDensity (S ∪ T) (δ + ε) := by
  refine (hS.add hT).congr' ?_ .rfl
  filter_upwards [Ico_mem_nhdsLT (inv_pos.2 (Nat.cast_pos.2 Nat.card_pos))] with t ht
  rw [placeSum_union hF hST ht.1 ht.2]
  ring

/-- The function `log (1 / (1 - q t))` tends to infinity when `t` tends to `1 / q` from below. -/
private theorem tendsto_neg_log_one_sub_mul (k : Type) [Field k] [Finite k] :
    Tendsto (fun t : ℝ ↦ -Real.log (1 - Nat.card k * t)) (𝓝[<] (Nat.card k : ℝ)⁻¹) atTop := by
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · have h : Continuous fun t : ℝ ↦ 1 - Nat.card k * t := by fun_prop
    simpa [hq.ne'] using (h.tendsto (Nat.card k : ℝ)⁻¹).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [hq.ne'] using mul_lt_mul_of_pos_left (Set.mem_Iio.1 ht) hq

/-- The strong density is the limit of the quotient of the sum over `S` by `log (1 / (1 - q t))`. -/
private theorem HasStrongDirichletDensity.tendsto_div [Finite k] (hS : HasStrongDirichletDensity S δ) :
    Tendsto (fun t ↦ placeSum S t / -Real.log (1 - Nat.card k * t)) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝 δ) := by
  have hL := tendsto_neg_log_one_sub_mul k
  have h := (hS.trans_isLittleO ((isLittleO_one_left_iff ℝ).2
    (tendsto_norm_atTop_atTop.comp hL))).tendsto_div_nhds_zero.add_const δ
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_ne_atTop 0] with t ht
  rw [add_div, div_neg (δ * _), mul_div_cancel_right₀ _ (neg_ne_zero.1 ht), neg_add_cancel_right]

/-- The sum over a set of places of positive strong density tends to infinity when `t` tends to `1 / q` from below. -/
theorem HasStrongDirichletDensity.tendsto_placeSum_atTop [Finite k] (hS : HasStrongDirichletDensity S δ) (hδ : 0 < δ) :
    Tendsto (placeSum S) (𝓝[<] (Nat.card k : ℝ)⁻¹) atTop := by
  have hL := tendsto_neg_log_one_sub_mul k
  refine (hS.tendsto_div.pos_mul_atTop hδ hL).congr' ?_
  filter_upwards [hL.eventually_ne_atTop 0] with t ht using div_mul_cancel₀ _ ht

/-- The strong form of density implies the usual one, as soon as the set of all places has strong density `1`. -/
theorem HasStrongDirichletDensity.hasDirichletDensity [Finite k]
    (h : HasStrongDirichletDensity (Set.univ : Set (Place k F)) 1) (hS : HasStrongDirichletDensity S δ) :
    HasDirichletDensity S δ := by
  have h' := hS.tendsto_div.div h.tendsto_div one_ne_zero
  rw [div_one] at h'
  refine h'.congr' ?_
  filter_upwards [(tendsto_neg_log_one_sub_mul k).eventually_ne_atTop 0] with t ht
  exact div_div_div_cancel_right₀ ht _ _

/-- A set of places has at most one Dirichlet density. -/
theorem HasDirichletDensity.unique (hS : HasDirichletDensity S δ) (hS' : HasDirichletDensity S ε) : δ = ε :=
  tendsto_nhds_unique hS hS'

/-- A set of places of nonzero density is infinite, as soon as the set of all places has strong density `1`. -/
theorem HasDirichletDensity.infinite [Finite k] (h : HasStrongDirichletDensity (Set.univ : Set (Place k F)) 1)
    (hS : HasDirichletDensity S δ) (hδ : δ ≠ 0) : S.Infinite := fun hfin ↦ by
  have h0 : HasStrongDirichletDensity S 0 := by
    simpa [HasStrongDirichletDensity] using isBigO_placeSum_of_finite hfin
  exact hδ (hS.unique (h.hasDirichletDensity h0))

/-- The usual form of the definition: `S` has Dirichlet density `δ` if and only if the quotient of the sum of
`|v| ^ (-s)` over `S` by the sum over all places tends to `δ` when the real number `s > 1` tends to `1`. Here `|v|` is
the number of elements of the residue field at `v`. -/
theorem hasDirichletDensity_iff_tendsto_rpow [Finite k] (hF : IsFunctionField k F) :
    HasDirichletDensity S δ ↔
      Tendsto (fun s : ℝ ↦ (∑' v : S, (Nat.card (v : Place k F).ResidueField : ℝ) ^ (-s)) /
        ∑' v : Place k F, (Nat.card v.ResidueField : ℝ) ^ (-s)) (𝓝[>] 1) (𝓝 δ) := by
  have hq : (1 : ℝ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
  have hq0 : (0 : ℝ) < Nat.card k := one_pos.trans hq
  -- `|v| ^ (-s) = t ^ deg v` for `t = q ^ (-s)`
  have hpow (v : Place k F) (s : ℝ) : (Nat.card v.ResidueField : ℝ) ^ (-s) = ((Nat.card k : ℝ) ^ (-s)) ^ v.degree := by
    have := v.finiteDimensional_residueField hF
    rw [Place.natCard_residueField, Nat.cast_pow, Real.rpow_pow_comm hq0.le]
  simp_rw [hpow, ← tsum_univ fun v : Place k F ↦ _ ^ v.degree]
  refine ⟨fun h ↦ h.comp ?_, fun h ↦ ?_⟩
  · rw [← Real.rpow_neg_one]
    exact ((Real.continuous_const_rpow hq0.ne').comp continuous_neg).continuousWithinAt.tendsto_nhdsWithin
      fun s hs ↦ Real.rpow_lt_rpow_of_exponent_lt hq (neg_lt_neg hs)
  · -- the inverse substitution is `s = -log t / log q`
    have hlim : Tendsto (fun t ↦ -Real.logb (Nat.card k) t) (𝓝[<] (Nat.card k : ℝ)⁻¹) (𝓝[>] 1) := by
      have h1 : -Real.logb (Nat.card k) (Nat.card k : ℝ)⁻¹ = 1 := by
        rw [Real.logb_inv, Real.logb_self_eq_one hq, neg_neg]
      rw [← h1, ← nhdsWithin_Ioo_eq_nhdsLT (inv_pos.2 hq0)]
      exact (Real.continuousAt_logb (inv_pos.2 hq0).ne').neg.continuousWithinAt.tendsto_nhdsWithin
        fun t ht ↦ neg_lt_neg (Real.logb_lt_logb hq ht.1 ht.2)
    refine (h.comp hlim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hq0)] with t ht
    simp only [Function.comp_apply, neg_neg, Real.rpow_logb hq0 hq.ne' ht.1, placeSum]

end Basic

end Functoriality
