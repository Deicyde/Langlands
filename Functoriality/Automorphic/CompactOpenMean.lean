/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.LimUnder

/-!
# Mean values over compact open subgroups

Let `N` be a locally compact group in which every compact subset lies in a compact open subgroup
(`IsLocallyElliptic`). The case of interest is `N(𝔸)`, where `N` is the unipotent radical of a parabolic subgroup over
a global function field. The compact open subgroups `C` of `N` are directed by inclusion, and the **mean value** of a
function `f` on `N` is the limit of the averages of `f` over them,

`compactOpenMean f = lim_C vol(C)⁻¹ ∫_C f(n) dn`.

This is defined for every function `f`, and nothing is chosen: neither a subgroup `C` nor a measure, because the
averages are the same for all Haar measures (`setAverage_compactOpenSubgroup_congr`). It has a meaning only if the
averages converge. The mean value is invariant under left and right translations, under inversion and under
isomorphisms of topological groups, for every `f` and without a condition on convergence.

## Periodic functions

Let `Γ` be a subgroup of `N` and `C` a compact open subgroup with `N = Γ * C`, and let `f` be invariant under left
translation by `Γ`. Then the averages of `f` over all compact open subgroups that contain `C` are equal, so the limit
exists. It is

* the average over `C`, for a Haar measure of `N` (`compactOpenMean_eq_setAverage`) or for the Haar probability
  measure of `C` (`compactOpenMean_eq_integral`);
* the finite average `[C : C']⁻¹ ∑ f(c)` over `c ∈ C / C'`, if `C'` is a compact open subgroup of `C` such that `f` is
  invariant under right translation by `C'` on `C` (`compactOpenMean_eq_smul_finsum`);
* the integral over the compact space `Γ \ N` for the invariant probability measure, if `f` is continuous
  (`compactOpenMean_eq_integral_quotient`). This measure exists and is unique
  (`existsUnique_isProbabilityMeasure_smulInvariantMeasure`).

As in Mathlib, the quotient is the space `N ⧸ Γ` of the cosets `n Γ` with the left action of `N`. The inversion
`n ↦ n⁻¹` identifies it with `Γ \ N`, so `f` corresponds to the function `n Γ ↦ f(n⁻¹)`.

The mean value is linear on the periodic functions (`compactOpenMean_add`, `compactOpenMean_smul`). It is transitive:
the mean value of `x ↦ f(y x)` over the elements `y` of a smaller group, followed by the mean value over `x`, is the
mean value of `f` (`compactOpenMean_compactOpenMean`).
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal Pointwise

namespace Functoriality

/-! ### Groups that are exhausted by compact open subgroups -/

/-- A topological group is **locally elliptic** if every compact subset lies in a compact open subgroup. For a locally
compact group it is enough that every compact subset lies in a compact subgroup, because a subgroup that contains a
neighbourhood of `1` is open. -/
class IsLocallyElliptic (N : Type*) [Group N] [TopologicalSpace N] : Prop where
  /-- Every compact subset lies in a compact open subgroup. -/
  exists_compactOpenSubgroup_subset ⦃S : Set N⦄ (hS : IsCompact S) : ∃ C : CompactOpenSubgroup N, S ⊆ C

namespace IsLocallyElliptic

variable {N : Type*} [Group N] [TopologicalSpace N]

instance [IsLocallyElliptic N] : Nonempty (CompactOpenSubgroup N) :=
  ⟨(exists_compactOpenSubgroup_subset isCompact_empty).choose⟩

/-- The compact open subgroups of a locally elliptic group are directed by inclusion. -/
instance [IsLocallyElliptic N] : IsDirectedOrder (CompactOpenSubgroup N) where
  directed C D :=
    let ⟨E, hE⟩ := exists_compactOpenSubgroup_subset (C.isCompact.union D.isCompact)
    ⟨E, subset_union_left.trans hE, subset_union_right.trans hE⟩

instance (priority := 100) [CompactSpace N] : IsLocallyElliptic N :=
  ⟨fun _ _ ↦ ⟨⊤, fun x _ ↦ CompactOpenSubgroup.mem_top x⟩⟩

/-- A given compact subset lies in all sufficiently large compact open subgroups. -/
theorem eventually_subset [IsLocallyElliptic N] {S : Set N} (hS : IsCompact S) :
    ∀ᶠ C : CompactOpenSubgroup N in atTop, S ⊆ C := by
  obtain ⟨C, hC⟩ := exists_compactOpenSubgroup_subset hS
  filter_upwards [eventually_ge_atTop C] with D hD using hC.trans hD

end IsLocallyElliptic

/-! ### Averages over a compact open subgroup -/

section Average

variable {N E : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [IsTopologicalGroup N] [BorelSpace N] in
/-- A compact open subgroup has positive measure. -/
private theorem measure_ne_zero (C : CompactOpenSubgroup N) : μ (C : Set N) ≠ 0 :=
  (C.isOpen.measure_pos μ ⟨1, one_mem C⟩).ne'

omit [IsTopologicalGroup N] [BorelSpace N] in
/-- A compact open subgroup has finite measure. -/
private theorem measure_ne_top (C : CompactOpenSubgroup N) : μ (C : Set N) ≠ ∞ :=
  C.isCompact.measure_lt_top.ne

/-- The average over a compact open subgroup does not depend on the Haar measure. -/
theorem setAverage_compactOpenSubgroup_congr [LocallyCompactSpace N] (ν : Measure N) [ν.IsHaarMeasure]
    (C : CompactOpenSubgroup N) (f : N → E) : ⨍ n in (C : Set N), f n ∂μ = ⨍ n in (C : Set N), f n ∂ν := by
  have hc : (μ.haarScalarFactor ν : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν).ne'
  have h (S : Set N) (hS : S ⊆ C) : μ S = μ.haarScalarFactor ν * ν S :=
    Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure μ ν
      (C.isCompact.of_isClosed_subset isClosed_closure (closure_minimal hS C.isClosed))
  rw [setAverage_eq', setAverage_eq']
  congr 1
  ext S hS
  simp only [smul_apply, Measure.restrict_apply hS, smul_eq_mul]
  rw [h _ inter_subset_right, h _ subset_rfl, ENNReal.mul_inv (.inl hc) (.inl ENNReal.coe_ne_top), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_mul]

omit [IsTopologicalGroup N] [μ.IsHaarMeasure] in
/-- Averages over compact open subgroups are compatible with homeomorphisms that respect Haar measures. -/
private theorem setAverage_comp_homeomorph {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N']
    [LocallyCompactSpace N'] [MeasurableSpace N'] [BorelSpace N'] (μ' : Measure N') [μ'.IsHaarMeasure]
    (e : N ≃ₜ N') (he : (μ.map e).IsHaarMeasure) {C : CompactOpenSubgroup N} {C' : CompactOpenSubgroup N'}
    (h : e ⁻¹' C' = C) (f : N' → E) : ⨍ n in (C : Set N), f (e n) ∂μ = ⨍ n in (C' : Set N'), f n ∂μ' := by
  rw [setAverage_compactOpenSubgroup_congr μ' (μ.map e), setAverage_eq, setAverage_eq,
    e.measurableEmbedding.setIntegral_map, map_measureReal_apply e.measurable C'.isOpen.measurableSet, h]

/-- The average over a compact open subgroup is invariant under right translation by its elements. -/
private theorem setAverage_mul_right_eq_self_of_mem [LocallyCompactSpace N] {C : CompactOpenSubgroup N} {a : N}
    (ha : a ∈ C) (f : N → E) : ⨍ n in (C : Set N), f (n * a) ∂μ = ⨍ n in (C : Set N), f n ∂μ :=
  setAverage_comp_homeomorph μ μ (.mulRight a) (Measure.isHaarMeasure_map_mul_right μ a)
    (Set.ext fun _ ↦ mul_mem_cancel_right ha) f

/-- The average over a compact open subgroup is invariant under left translation by its elements. -/
private theorem setAverage_mul_left_eq_self_of_mem {C : CompactOpenSubgroup N} {a : N} (ha : a ∈ C) (f : N → E) :
    ⨍ n in (C : Set N), f (a * n) ∂μ = ⨍ n in (C : Set N), f n ∂μ := by
  rw [setAverage_eq, setAverage_eq, setIntegral_mul_left_eq_self_of_mem f ha]

/-- The average over a compact open subgroup `C` is the integral for the Haar probability measure of `C`. -/
private theorem setAverage_eq_integral (C : CompactOpenSubgroup N) (κ : Measure C.toSubgroup) [κ.IsHaarMeasure]
    [IsProbabilityMeasure κ] (f : N → E) : ⨍ n in (C : Set N), f n ∂μ = ∫ c : C.toSubgroup, f c ∂κ := by
  have h0 := measure_ne_zero μ C
  have h1 := measure_ne_top μ C
  -- the restriction of `μ` to `C`, divided by the measure of `C`, is a Haar probability measure
  let ν : Measure C.toSubgroup := μ.comap (↑)
  have hν : ν univ = μ C := ((MeasurableEmbedding.subtypeVal C.isOpen.measurableSet).comap_apply μ univ).trans <|
    congrArg μ (image_univ.trans Subtype.range_coe)
  have : ν.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μ C.toOpenSubgroup
  have := Measure.IsHaarMeasure.smul ν (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0)
  have : IsProbabilityMeasure ((μ (C : Set N))⁻¹ • ν) :=
    ⟨by rw [smul_apply, hν, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩
  rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure κ ((μ (C : Set N))⁻¹ • ν), integral_smul_measure, setAverage_eq,
    ENNReal.toReal_inv]
  exact congrArg _ (integral_subtype_comap C.isOpen.measurableSet f).symm

/-- The average over a compact open subgroup is invariant under inversion. -/
private theorem setAverage_inv_eq_self (C : CompactOpenSubgroup N) (f : N → E) :
    ⨍ n in (C : Set N), f n⁻¹ ∂μ = ⨍ n in (C : Set N), f n ∂μ := by
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  have := Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure κ
  rw [setAverage_eq_integral μ C κ, setAverage_eq_integral μ C κ]
  exact integral_inv_eq_self (fun c : C.toSubgroup ↦ f c) κ

/-- Averages over compact open subgroups of two groups can be interchanged. -/
private theorem setAverage_setAverage_swap {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N']
    [MeasurableSpace N'] [BorelSpace N'] (μ' : Measure N') [μ'.IsHaarMeasure] (C : CompactOpenSubgroup N)
    (C' : CompactOpenSubgroup N') {f : N → N' → E} (hf : Continuous f.uncurry) :
    ⨍ x in (C : Set N), ⨍ y in (C' : Set N'), f x y ∂μ' ∂μ =
      ⨍ y in (C' : Set N'), ⨍ x in (C : Set N), f x y ∂μ ∂μ' := by
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  let κ' : Measure C'.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure κ' := ⟨Measure.haarMeasure_self⟩
  simp only [setAverage_eq_integral μ C κ, setAverage_eq_integral μ' C' κ']
  exact integral_integral_swap_of_hasCompactSupport
    (f := fun (x : C.toSubgroup) (y : C'.toSubgroup) ↦ f x y) (by fun_prop) (.of_compactSpace _)

/-- The measure of a compact open subgroup `C` is `[C : C']` times the measure of `C'`. -/
private theorem relIndex_mul_measureReal {C C' : CompactOpenSubgroup N} (h : C' ≤ C) :
    (C'.toSubgroup.relIndex C.toSubgroup : ℝ) * μ.real C' = μ.real C := by
  have : C'.toSubgroup.IsFiniteRelIndex C.toSubgroup :=
    ⟨(Nat.card_pos (α := C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup)).ne'⟩
  simpa [measureReal_def] using congrArg ENNReal.toReal (Subgroup.relIndex_mul_measure_of_le (H := C'.toSubgroup)
    (K := C.toSubgroup) h C.isOpen.measurableSet C'.isOpen.measurableSet μ)

/-- The average over `C` is a finite average, if `f` is invariant under right translation by `C' ≤ C` on `C`. -/
private theorem setAverage_eq_smul_finsum [CompleteSpace E] {C C' : CompactOpenSubgroup N} (h : C' ≤ C) {f : N → E}
    (hf : ∀ x ∈ C, ∀ c ∈ C', f (x * c) = f x) : ⨍ n in (C : Set N), f n ∂μ =
      (C'.toSubgroup.relIndex C.toSubgroup : ℝ)⁻¹ •
        ∑ᶠ c : C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup, f (c.out : N) := by
  let A (q : C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup) : Set N := (q.out : N) • (C' : Set N)
  have := Fintype.ofFinite (C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup)
  have hA q : MeasurableSet (A q) := (C'.isOpen.smul _).measurableSet
  have hμA q : μ.real (A q) = μ.real C' := congrArg ENNReal.toReal (measure_smul μ _ _)
  -- `f` is constant on every coset `A q`
  have hfA q : EqOn (fun _ ↦ f (q.out : N)) f (A q) := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hf _ q.out.2 c hc).symm
  have hint q : IntegrableOn f (A q) μ := (integrableOn_const (C := f (q.out : N))
    ((measure_smul μ _ _).trans_ne (measure_ne_top μ C'))).congr_fun (hfA q) (hA q)
  have hC : ⋃ q, A q = C := QuotientGroup.iUnion_out_smul_subgroupOf_eq h
  have h0 : μ.real C' ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨measure_ne_zero μ C', measure_ne_top μ C'⟩
  rw [setAverage_eq, ← relIndex_mul_measureReal μ h, ← hC,
    integral_iUnion_fintype hA QuotientGroup.pairwise_disjoint_out_smul_subgroupOf hint, finsum_eq_sum_of_fintype,
    mul_inv, mul_smul, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [← setIntegral_congr_fun (hA q) (hfA q), setIntegral_const, hμA, inv_smul_smul₀ h0]

/-- If `N = Γ * C` and `f` is invariant under left translation by `Γ`, then `f` has the same average over every
`D ≥ C`. -/
private theorem setAverage_eq_of_le {Γ : Subgroup N} {C D : CompactOpenSubgroup N} (hCD : C ≤ D)
    (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f : N → E} (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) :
    ⨍ n in (D : Set N), f n ∂μ = ⨍ n in (C : Set N), f n ∂μ := by
  let r (q : D.toSubgroup ⧸ C.toSubgroup.subgroupOf D.toSubgroup) : N := q.out
  let A (q : D.toSubgroup ⧸ C.toSubgroup.subgroupOf D.toSubgroup) : Set N := r q • (C : Set N)
  have := Fintype.ofFinite (D.toSubgroup ⧸ C.toSubgroup.subgroupOf D.toSubgroup)
  have hAm q : MeasurableSet (A q) := (C.isOpen.smul _).measurableSet
  have hD : ⋃ q, A q = D := QuotientGroup.iUnion_out_smul_subgroupOf_eq hCD
  -- the coset `A q = r q * C` is a translate of `C` by an element of `Γ`
  have hA q : ∃ γ ∈ Γ, (γ * ·) ⁻¹' (C : Set N) = A q := by
    obtain ⟨γ, hγ, h⟩ := hC (r q)
    refine ⟨γ, hγ, Set.ext fun x ↦ ?_⟩
    rw [mem_preimage, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, SetLike.mem_coe,
      ← mul_mem_cancel_left h (y := (r q)⁻¹ * x), mul_assoc, mul_inv_cancel_left]
  have hint q (h : IntegrableOn f C μ) : IntegrableOn f (A q) μ := by
    obtain ⟨γ, hγ, hA⟩ := hA q
    simpa only [hA, Function.comp_def, hf γ hγ] using ((measurePreserving_mul_left μ γ).integrableOn_comp_preimage
      (measurableEmbedding_mulLeft γ)).2 h
  have hfA q : ∫ n in A q, f n ∂μ = ∫ n in (C : Set N), f n ∂μ := by
    obtain ⟨γ, hγ, hA⟩ := hA q
    simpa only [hA, hf γ hγ] using
      (measurePreserving_mul_left μ γ).setIntegral_preimage_emb (measurableEmbedding_mulLeft γ) f C
  by_cases h : IntegrableOn f C μ
  · have h0 : (Fintype.card (D.toSubgroup ⧸ C.toSubgroup.subgroupOf D.toSubgroup) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [setAverage_eq, setAverage_eq, ← relIndex_mul_measureReal μ hCD, ← hD,
      integral_iUnion_fintype hAm QuotientGroup.pairwise_disjoint_out_smul_subgroupOf fun q ↦ hint q h,
      Finset.sum_congr rfl fun q _ ↦ hfA q, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card, mul_inv_rev, mul_smul, inv_smul_smul₀ h0]
  · -- if `f` is not integrable on `C`, then also not on `D`, and both averages are zero by convention
    rw [setAverage_eq, setAverage_eq, integral_undef h,
      integral_undef fun hD : IntegrableOn f D μ ↦ h (hD.mono_set hCD), smul_zero, smul_zero]

end Average

/-! ### The mean value -/

section Mean

variable {N E : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **mean value** of a function `f` on a locally elliptic group `N`: the limit of the averages
`vol(C)⁻¹ ∫_C f(n) dn` over the compact open subgroups `C` of `N`, directed by inclusion. The Haar measure does not
matter (`compactOpenMean_eq_limUnder`). If the averages do not converge, the value has no meaning; for the functions
that are invariant under a subgroup `Γ` with a compact quotient `Γ \ N` they are constant from some `C` on
(`compactOpenMean_eq_setAverage`). -/
noncomputable def compactOpenMean (f : N → E) : E :=
  letI : MeasurableSpace N := borel N
  haveI : BorelSpace N := ⟨rfl⟩
  limUnder atTop fun C : CompactOpenSubgroup N ↦ ⨍ n in (C : Set N), f n ∂.haar

/-- The mean value is the limit of the averages for any Haar measure. -/
theorem compactOpenMean_eq_limUnder [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure]
    (f : N → E) : compactOpenMean f = limUnder atTop fun C : CompactOpenSubgroup N ↦ ⨍ n in (C : Set N), f n ∂μ := by
  borelize N
  exact congrArg _ (funext fun C ↦ setAverage_compactOpenSubgroup_congr _ μ C f)

/-- The mean value is compatible with isomorphisms of topological groups. -/
theorem compactOpenMean_comp_continuousMulEquiv {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N']
    [LocallyCompactSpace N'] (e : N ≃ₜ* N') (f : N' → E) :
    compactOpenMean (fun n ↦ f (e n)) = compactOpenMean f := by
  borelize N N'
  rw [compactOpenMean_eq_limUnder .haar, compactOpenMean_eq_limUnder .haar, ← e.compactOpenSubgroupOrderIso.map_atTop,
    ← limUnder_comp]
  refine congrArg _ (funext fun C ↦ setAverage_comp_homeomorph .haar .haar e.toHomeomorph (e.isHaarMeasure_map _) ?_ f)
  rw [e.coe_compactOpenSubgroupOrderIso]
  exact preimage_image_eq _ e.injective

/-- The mean value is invariant under inversion. -/
theorem compactOpenMean_inv (f : N → E) : compactOpenMean (fun n ↦ f n⁻¹) = compactOpenMean f := by
  borelize N
  rw [compactOpenMean_eq_limUnder .haar, compactOpenMean_eq_limUnder .haar]
  exact congrArg _ (funext fun C ↦ setAverage_inv_eq_self _ C f)

variable [IsLocallyElliptic N]

/-- The mean value is invariant under right translation. -/
theorem compactOpenMean_mul_right (f : N → E) (a : N) :
    compactOpenMean (fun n ↦ f (n * a)) = compactOpenMean f := by
  borelize N
  rw [compactOpenMean_eq_limUnder .haar, compactOpenMean_eq_limUnder .haar]
  refine limUnder_congr ?_
  filter_upwards [IsLocallyElliptic.eventually_subset (isCompact_singleton (x := a))] with C hC
  exact setAverage_mul_right_eq_self_of_mem _ (singleton_subset_iff.1 hC) f

/-- The mean value is invariant under left translation. -/
theorem compactOpenMean_mul_left (f : N → E) (a : N) :
    compactOpenMean (fun n ↦ f (a * n)) = compactOpenMean f := by
  borelize N
  rw [compactOpenMean_eq_limUnder .haar, compactOpenMean_eq_limUnder .haar]
  refine limUnder_congr ?_
  filter_upwards [IsLocallyElliptic.eventually_subset (isCompact_singleton (x := a))] with C hC
  exact setAverage_mul_left_eq_self_of_mem _ (singleton_subset_iff.1 hC) f

/-- The mean value of a constant function. -/
@[simp]
theorem compactOpenMean_const [CompleteSpace E] (a : E) : compactOpenMean (fun _ : N ↦ a) = a := by
  borelize N
  rw [compactOpenMean_eq_limUnder .haar]
  exact (tendsto_const_nhds.congr fun C ↦
    (setAverage_const (measure_ne_zero _ C) (measure_ne_top _ C) a).symm).limUnder_eq

/-! ### The mean value of a periodic function

In this section `Γ` is a subgroup of `N` and `C` a compact open subgroup with `N = Γ * C`. The functions are invariant
under left translation by `Γ`. -/

variable {Γ : Subgroup N} {C : CompactOpenSubgroup N}

/-- **The mean value of a periodic function is the average over `C`**, if `N = Γ * C` and `f` is invariant under left
translation by `Γ`. -/
theorem compactOpenMean_eq_setAverage [MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure]
    (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f : N → E} (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) :
    compactOpenMean f = ⨍ n in (C : Set N), f n ∂μ := by
  rw [compactOpenMean_eq_limUnder μ]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop C] with D hD using (setAverage_eq_of_le μ hD hC hf).symm

/-- **The mean value of a periodic function is an integral over `C`** for the Haar probability measure of `C`. -/
theorem compactOpenMean_eq_integral [MeasurableSpace N] [BorelSpace N] (κ : Measure C.toSubgroup) [κ.IsHaarMeasure]
    [IsProbabilityMeasure κ] (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f : N → E} (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) :
    compactOpenMean f = ∫ c : C.toSubgroup, f c ∂κ := by
  rw [compactOpenMean_eq_setAverage .haar hC hf, setAverage_eq_integral .haar C κ]

/-- **The mean value of a periodic function is a finite average**, if `f` is also invariant under right translation by
a compact open subgroup `C'` of `C` on `C`. The sum is over the cosets `c C'` in `C`, and the value of `f` on a coset is
given here by the chosen representative. -/
theorem compactOpenMean_eq_smul_finsum [CompleteSpace E] (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f : N → E}
    (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) {C' : CompactOpenSubgroup N} (h : C' ≤ C)
    (hfC : ∀ x ∈ C, ∀ c ∈ C', f (x * c) = f x) : compactOpenMean f =
      (C'.toSubgroup.relIndex C.toSubgroup : ℝ)⁻¹ •
        ∑ᶠ c : C.toSubgroup ⧸ C'.toSubgroup.subgroupOf C.toSubgroup, f (c.out : N) := by
  borelize N
  rw [compactOpenMean_eq_setAverage .haar hC hf, setAverage_eq_smul_finsum .haar h hfC]

/-- The mean value of continuous periodic functions is additive. -/
theorem compactOpenMean_add (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f g : N → E} (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n)
    (hg : ∀ γ ∈ Γ, ∀ n, g (γ * n) = g n) (hfc : Continuous f) (hgc : Continuous g) :
    compactOpenMean (fun n ↦ f n + g n) = compactOpenMean f + compactOpenMean g := by
  borelize N
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  rw [compactOpenMean_eq_integral κ hC hf, compactOpenMean_eq_integral κ hC hg,
    compactOpenMean_eq_integral κ hC fun γ hγ n ↦ by rw [hf γ hγ, hg γ hγ]]
  exact integral_add ((hfc.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hgc.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The mean value of periodic functions is compatible with scalars. -/
theorem compactOpenMean_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) {f : N → E} (hf : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) (a : 𝕜) :
    compactOpenMean (fun n ↦ a • f n) = a • compactOpenMean f := by
  borelize N
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  rw [compactOpenMean_eq_integral κ hC hf, compactOpenMean_eq_integral κ hC fun γ hγ n ↦ by rw [hf γ hγ],
    integral_smul]

/-- **Transitivity of mean values.** Let `ι : N' → N` be a continuous homomorphism, `Γ'` a subgroup of `N'` and `C'` a
compact open subgroup with `N' = Γ' * C'`, and let `f` be a continuous function on `N` that is invariant under left
translation by the image of `Γ'`. The mean value over `N'`, followed by the mean value over `N`, is the mean value over
`N`. -/
theorem compactOpenMean_compactOpenMean [CompleteSpace E] {N' : Type*} [Group N'] [TopologicalSpace N']
    [IsTopologicalGroup N'] [LocallyCompactSpace N'] [IsLocallyElliptic N'] {ι : N' →* N} (hι : Continuous ι)
    {Γ' : Subgroup N'} {C' : CompactOpenSubgroup N'} (hC' : ∀ n, ∃ γ ∈ Γ', γ * n ∈ C') {f : N → E} (hf : Continuous f)
    (hfΓ : ∀ γ ∈ Γ', ∀ n, f (ι γ * n) = f n) :
    compactOpenMean (fun x ↦ compactOpenMean fun y ↦ f (ι y * x)) = compactOpenMean f := by
  borelize N N'
  have h (x : N) : compactOpenMean (fun y ↦ f (ι y * x)) = ⨍ y in (C' : Set N'), f (ι y * x) ∂.haar :=
    compactOpenMean_eq_setAverage _ hC' fun γ hγ y ↦ by rw [map_mul, mul_assoc, hfΓ γ hγ]
  simp only [h]
  rw [compactOpenMean_eq_limUnder .haar, compactOpenMean_eq_limUnder .haar]
  refine limUnder_congr ?_
  -- for the subgroups `C` that contain the image of `C'` the average over `y` has no effect
  filter_upwards [IsLocallyElliptic.eventually_subset (C'.isCompact.image hι)] with C hC
  rw [setAverage_setAverage_swap .haar .haar C C' (f := fun x y ↦ f (ι y * x)) (by fun_prop),
    setAverage_congr_fun C'.isOpen.measurableSet (.of_forall fun y hy ↦
      setAverage_mul_left_eq_self_of_mem .haar (hC (mem_image_of_mem ι hy)) f),
    setAverage_const (measure_ne_zero _ C') (measure_ne_top _ C')]

end Mean

/-! ### The invariant probability measure on the quotient -/

section Quotient

variable {N E : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [SecondCountableTopology N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ : Subgroup N} [MeasurableSpace (N ⧸ Γ)] [BorelSpace (N ⧸ Γ)]
  {C : CompactOpenSubgroup N}

omit [IsTopologicalGroup N] [SecondCountableTopology N] [MeasurableSpace (N ⧸ Γ)] [BorelSpace (N ⧸ Γ)] in
/-- If `N = Γ * C`, then `C` acts transitively on `N ⧸ Γ`. -/
private theorem isPretransitive_toSubgroup (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) :
    MulAction.IsPretransitive C.toSubgroup (N ⧸ Γ) := by
  refine (MulAction.isPretransitive_iff_base ((1 : N) : N ⧸ Γ)).2 fun x ↦ ?_
  induction x using QuotientGroup.induction_on with | H n => ?_
  obtain ⟨γ, hγ, h⟩ := hC n⁻¹
  refine ⟨⟨(γ * n⁻¹)⁻¹, inv_mem h⟩, QuotientGroup.eq.2 ?_⟩
  simpa using hγ

variable [MeasurableSpace N] [BorelSpace N] (κ : Measure C.toSubgroup) [κ.IsHaarMeasure]

omit [IsTopologicalGroup N] [SecondCountableTopology N] in
/-- The map `C → N ⧸ Γ` is measurable. -/
private theorem measurable_toSubgroup_mk : Measurable fun c : C.toSubgroup ↦ ((c : N) : N ⧸ Γ) :=
  (QuotientGroup.continuous_mk.comp continuous_subtypeVal).measurable

omit [SecondCountableTopology N] in
/-- The image of a Haar measure of `C` in `N ⧸ Γ` is invariant under `C`. -/
private theorem smulInvariantMeasure_toSubgroup_map :
    SMulInvariantMeasure C.toSubgroup (N ⧸ Γ) (κ.map fun c : C.toSubgroup ↦ ((c : N) : N ⧸ Γ)) := by
  refine ⟨fun c S hS ↦ ?_⟩
  rw [Measure.map_apply measurable_toSubgroup_mk hS,
    Measure.map_apply measurable_toSubgroup_mk (measurable_const_smul c hS)]
  exact measure_preimage_mul κ c ((fun c : C.toSubgroup ↦ ((c : N) : N ⧸ Γ)) ⁻¹' S)

variable [IsProbabilityMeasure κ]

/-- If `N = Γ * C`, then the only probability measure on `N ⧸ Γ` that is invariant under `C` is the image of the Haar
probability measure of `C`. -/
private theorem eq_map_of_smulInvariantMeasure (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) (ν : Measure (N ⧸ Γ))
    [IsProbabilityMeasure ν] [SMulInvariantMeasure C.toSubgroup (N ⧸ Γ) ν] :
    ν = κ.map fun c : C.toSubgroup ↦ ((c : N) : N ⧸ Γ) := by
  have := isPretransitive_toSubgroup hC
  have := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure κ
  have h := eq_measure_univ_smul_map_smul_const κ ν ((1 : N) : N ⧸ Γ)
  rw [measure_univ, one_smul] at h
  convert h using 3 with c
  exact congrArg _ (mul_one (c : N)).symm

variable [IsLocallyElliptic N]

/-- If `N = Γ * C`, then the image of the Haar probability measure of `C` in `N ⧸ Γ` is invariant under `N`. -/
private theorem smulInvariantMeasure_map (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) :
    SMulInvariantMeasure N (N ⧸ Γ) (κ.map fun c : C.toSubgroup ↦ ((c : N) : N ⧸ Γ)) := by
  refine ⟨fun n S hS ↦ ?_⟩
  -- Let `D` be a compact open subgroup that contains `C` and `n`. By uniqueness for `C`, the images of the Haar
  -- probability measures of `C` and `D` are the same measure. So it is invariant under `n`.
  obtain ⟨D, hD⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset
    (C.isCompact.union (isCompact_singleton (x := n)))
  let κ' : Measure D.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ' := ⟨Measure.haarMeasure_self⟩
  have h := smulInvariantMeasure_toSubgroup_map (Γ := Γ) κ'
  have := (Measure.isProbabilityMeasure_map_iff (μ := κ') (measurable_toSubgroup_mk (Γ := Γ)).aemeasurable).2 ‹_›
  have : SMulInvariantMeasure C.toSubgroup (N ⧸ Γ) (κ'.map fun c : D.toSubgroup ↦ ((c : N) : N ⧸ Γ)) :=
    ⟨fun c T hT ↦ h.measure_preimage_smul ⟨c, hD (.inl c.2)⟩ hT⟩
  rw [← eq_map_of_smulInvariantMeasure κ hC (κ'.map fun c : D.toSubgroup ↦ ((c : N) : N ⧸ Γ))]
  exact h.measure_preimage_smul ⟨n, hD (.inr rfl)⟩ hS

omit [MeasurableSpace N] [BorelSpace N] in
/-- **The invariant probability measure on the quotient.** Let `N` be locally elliptic and second countable, and let
`C` be a compact open subgroup with `N = Γ * C`. Then `N ⧸ Γ` has a unique probability measure that is invariant under
`N`. -/
theorem existsUnique_isProbabilityMeasure_smulInvariantMeasure (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C) :
    ∃! ν : Measure (N ⧸ Γ), IsProbabilityMeasure ν ∧ SMulInvariantMeasure N (N ⧸ Γ) ν := by
  borelize N
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  refine ⟨_, ⟨(Measure.isProbabilityMeasure_map_iff (μ := κ) measurable_toSubgroup_mk.aemeasurable).2 ‹_›,
    smulInvariantMeasure_map κ hC⟩, fun ν ⟨_, _⟩ ↦ ?_⟩
  have : SMulInvariantMeasure C.toSubgroup (N ⧸ Γ) ν := ⟨fun c S _ ↦ measure_preimage_smul ν (c : N) S⟩
  exact eq_map_of_smulInvariantMeasure κ hC ν

omit [MeasurableSpace N] [BorelSpace N] in
/-- **The mean value of a periodic function is its integral over the quotient `Γ \ N`** for the invariant probability
measure, if `N = Γ * C` and `f` is continuous and invariant under left translation by `Γ`. The quotient is written as
the space `N ⧸ Γ` of the cosets `n Γ`, on which `f` is the function `n Γ ↦ f(n⁻¹)`. -/
theorem compactOpenMean_eq_integral_quotient [LocallyCompactSpace N] (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C)
    (ν : Measure (N ⧸ Γ)) [IsProbabilityMeasure ν] [SMulInvariantMeasure N (N ⧸ Γ) ν] {f : N → E} (hf : Continuous f)
    (hfΓ : ∀ γ ∈ Γ, ∀ n, f (γ * n) = f n) : compactOpenMean f = ∫ x : N ⧸ Γ, f (x.out)⁻¹ ∂ν := by
  borelize N
  let κ : Measure C.toSubgroup := .haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  have : SMulInvariantMeasure C.toSubgroup (N ⧸ Γ) ν := ⟨fun c S _ ↦ measure_preimage_smul ν (c : N) S⟩
  -- the value at a coset does not depend on the representative, and it is a continuous function of the coset
  have h (n : N) : f ((n : N ⧸ Γ).out)⁻¹ = f n⁻¹ :=
    QuotientGroup.apply_out_mk (f := fun n ↦ f n⁻¹) (fun n γ hγ ↦ by rw [mul_inv_rev, hfΓ _ (inv_mem hγ)]) n
  have hc : Continuous fun x : N ⧸ Γ ↦ f (x.out)⁻¹ :=
    (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.2 ((hf.comp continuous_inv).congr fun n ↦ (h n).symm)
  rw [eq_map_of_smulInvariantMeasure κ hC ν,
    integral_map measurable_toSubgroup_mk.aemeasurable hc.aestronglyMeasurable,
    compactOpenMean_eq_setAverage .haar hC hfΓ, ← setAverage_inv_eq_self .haar C, setAverage_eq_integral .haar C κ]
  exact integral_congr_ae (.of_forall fun c ↦ (h c).symm)

end Quotient

end Functoriality
