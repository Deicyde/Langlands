/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.GroupTheory.Index.Map
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Measure.Haar.IndexRatio
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The factor by which an automorphism scales Haar measure

Let `N` be a locally compact group. A continuous automorphism `φ` of `N` multiplies Haar measure by a positive number,
`μ (φ X) = c * μ X`. Mathlib has this number as `mulEquivHaarChar φ`. Here it is `haarModulus N φ`, a homomorphism on
the group of continuous automorphisms of `N`. The file has the general facts that the modulus character of a parabolic
subgroup needs (`Functoriality/Group/Modulus.lean`).

* `haarModulus_conj`: for the conjugation `x ↦ g * x * g⁻¹` it is Mathlib's modular character of `N` at `g`.
* `haarModulus_congr`: it does not change under an isomorphism of topological groups.
* `haarModulus_eq_modulus`: for a nonarchimedean group it is TauCeti's modulus, a ratio of indices of subgroups.
* `continuous_haarModulus_comp`: it is continuous along a locally compact group that acts continuously.
* `haarModulus_eq_mul_of_range_eq_ker`: it is multiplicative in extensions of nonarchimedean groups.
* `haarModulus_eq_one_of_map_eq`: an automorphism that preserves a discrete subgroup with compact quotient preserves
  Haar measure. This gives product formulas.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure TauCeti Topology
open scoped ENNReal NNReal

namespace Functoriality

section Haar

variable (N : Type*) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]

/-- The factor by which a continuous automorphism of a locally compact group scales Haar measure, as a homomorphism.
It is Mathlib's `mulEquivHaarChar` for the Borel sets of `N` (`haarModulus_apply`). -/
noncomputable def haarModulus : ContinuousAut N →* ℝ≥0 where
  toFun φ :=
    letI : MeasurableSpace N := borel N
    haveI : BorelSpace N := ⟨rfl⟩
    mulEquivHaarChar φ
  map_one' :=
    letI : MeasurableSpace N := borel N
    haveI : BorelSpace N := ⟨rfl⟩
    mulEquivHaarChar_refl
  map_mul' φ ψ :=
    letI : MeasurableSpace N := borel N
    haveI : BorelSpace N := ⟨rfl⟩
    (mulEquivHaarChar_trans (φ := φ) (ψ := ψ)).trans (mul_comm _ _)

variable {N}

/-- For every choice of the Borel sets of `N`, `haarModulus` is Mathlib's `mulEquivHaarChar`. -/
theorem haarModulus_apply [MeasurableSpace N] [BorelSpace N] (φ : ContinuousAut N) :
    haarModulus N φ = mulEquivHaarChar φ := by
  obtain rfl := BorelSpace.measurable_eq (X := N)
  rfl

/-- The factor by which an automorphism scales Haar measure is positive. -/
theorem haarModulus_pos (φ : ContinuousAut N) : 0 < haarModulus N φ := by
  borelize N
  exact haarModulus_apply φ ▸ mulEquivHaarChar_pos φ

/-- The factor of an inner automorphism is the modular character of the group. -/
theorem haarModulus_conj (g : N) : haarModulus N (ContinuousAut.conj g) = modularCharacter g := by
  borelize N
  rw [haarModulus_apply, mulEquivHaarChar_conj]

/-- The factor does not change under an isomorphism of topological groups. -/
theorem haarModulus_congr {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N'] [LocallyCompactSpace N']
    (e : N ≃ₜ* N') {φ : ContinuousAut N} {ψ : ContinuousAut N'} (h : ∀ x, ψ (e x) = e (φ x)) :
    haarModulus N' ψ = haarModulus N φ := by
  borelize N N'
  let μ : Measure N := haar
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have : (μ.map e).Regular := Regular.map e.toHomeomorph
  have h₀ (Y : Set N) : μ.map e (e '' Y) = μ Y :=
    (e.toHomeomorph.toMeasurableEquiv.map_apply _).trans (congrArg μ (e.injective.preimage_image Y))
  -- compare the images of a compact set of positive measure
  obtain ⟨X, hX, hX₁⟩ := exists_compact_mem_nhds (1 : N)
  have h₁ : μ.map e (ψ '' (e '' X)) = μ (φ '' X) := by
    rw [← h₀, Set.image_image, Set.image_image]
    exact congrArg (μ.map e) (Set.image_congr fun x _ ↦ h x)
  rw [measure_image_eq_mulEquivHaarChar_mul, h₀, measure_image_eq_mulEquivHaarChar_mul, ← haarModulus_apply,
    ← haarModulus_apply] at h₁
  exact_mod_cast (ENNReal.mul_left_inj (measure_pos_of_mem_nhds μ hX₁).ne' hX.measure_ne_top).1 h₁

/-- If a locally compact group `H` acts continuously on `N` by automorphisms, the factor is a continuous function on
`H`: it is the quotient of the integrals of `f` and of `x ↦ f (h x)`, for a test function `f`. -/
theorem continuous_haarModulus_comp {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] {c : H →* ContinuousAut N} (hc : Continuous fun x : H × N ↦ c x.1 x.2) :
    Continuous fun h ↦ haarModulus N (c h) := by
  borelize N
  obtain ⟨f, hfc, hf₀, hf₁⟩ := exists_continuous_nonneg_pos (1 : N)
  let μ : Measure N := haar
  have hf : ∫ x, f x ∂μ ≠ 0 := (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hf₀ hf₁).ne'
  have h₁ (h : H) : (haarModulus N (c h) : ℝ) * ∫ x, f (c h x) ∂μ = ∫ x, f x ∂μ := by
    have h₀ := mulEquivHaarChar_smul_integral_map μ (f := f) (c h)
    rwa [NNReal.smul_def, smul_eq_mul, integral_map (map_continuous (c h)).aemeasurable
      f.continuous.aestronglyMeasurable, ← haarModulus_apply] at h₀
  have h₂ : Continuous fun h ↦ ∫ x, f (c h x) ∂μ := by
    refine continuous_iff_continuousAt.2 fun h₀ ↦ ?_
    obtain ⟨V, hV, hV₀⟩ := exists_compact_mem_nhds h₀
    have hk : IsCompact ((fun x : H × N ↦ c x.1⁻¹ x.2) '' (V ×ˢ tsupport f)) :=
      (hV.prod hfc).image (hc.comp (by fun_prop : Continuous fun x : H × N ↦ (x.1⁻¹, x.2)))
    refine (continuousOn_integral_of_compact_support (f := fun h x ↦ f (c h x)) hk
      (f.continuous.comp hc).continuousOn fun h x hh hx ↦ ?_).continuousAt hV₀
    by_contra hne
    exact hx ⟨(h, c h x), ⟨hh, subset_tsupport f hne⟩, by simp⟩
  have h₃ (h : H) : ∫ x, f (c h x) ∂μ ≠ 0 := right_ne_zero_of_mul (h₁ h ▸ hf)
  exact continuous_induced_rng.2 ((continuous_const.div h₂ h₃).congr fun h ↦ (eq_div_of_mul_eq (h₃ h) (h₁ h)).symm)

/-- An automorphism that preserves a discrete subgroup with compact quotient preserves Haar measure. -/
theorem haarModulus_eq_one_of_map_eq [SecondCountableTopology N] [T2Space N] (Γ : Subgroup N) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ N)] {φ : ContinuousAut N}
    (h : Γ.map φ.toMulEquiv.toMonoidHom = Γ) : haarModulus N φ = 1 := by
  borelize N
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨D, -, hD, hDμ⟩ := Γ.exists_isFundamentalDomain_measure_lt_top (haar : Measure N)
  -- the preimage of a fundamental domain is a fundamental domain, so it has the same measure
  let e : Γ ≃* Γ := (φ.toMulEquiv.subgroupMap Γ).trans (MulEquiv.subgroupCongr h)
  have hφ : QuasiMeasurePreserving φ (haar : Measure N) haar :=
    ⟨(map_continuous φ).aemeasurable, have := φ.isHaarMeasure_map (haar : Measure N)
      absolutelyContinuous_isHaarMeasure _ _⟩
  have hD' : IsFundamentalDomain Γ (φ ⁻¹' D) (haar : Measure N) :=
    hD.preimage_of_equiv hφ e.symm.bijective fun γ x ↦ by
      have h₂ : φ (e.symm γ : N) = γ := congrArg Subtype.val (e.apply_symm_apply γ)
      simp only [Subgroup.smul_def, smul_eq_mul, map_mul, h₂]
  have h₁ := mulEquivHaarChar_smul_preimage haar (X := D) φ
  rw [hD'.measure_eq hD, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_eq_right (hD.measure_ne_zero (NeZero.ne _)) hDμ.ne] at h₁
  rw [haarModulus_apply]
  exact_mod_cast h₁

end Haar

section Nonarchimedean

/-- For a nonarchimedean group the factor is the ratio of the indices of a compact open subgroup and its image. -/
theorem haarModulus_eq_modulus {N : Type*} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]
    [LocallyCompactSpace N] (φ : ContinuousAut N) : haarModulus N φ = (ContinuousAut.modulus N φ : ℝ≥0) := by
  borelize N
  rw [haarModulus_apply, mulEquivHaarChar_eq_modulus]

/-- The index of a subgroup of an extension is the product of the indices in the kernel and in the quotient. -/
private theorem relIndex_eq_comap_mul_map {N E M : Type*} [Group N] [Group E] [Group M] {ι : N →* E} {π : E →* M}
    (h : ι.range = π.ker) {K' K : Subgroup E} (hK : K' ≤ K) :
    K'.relIndex K = (K'.comap ι).relIndex (K.comap ι) * (K'.map π).relIndex (K.map π) := by
  have h₁ := (K'.subgroupOf K).index_map_mul_relIndex_ker (π.subgroupMap K) (π.subgroupMap_surjective K)
  have h₂ : (K'.subgroupOf K).map (π.subgroupMap K) = (K'.map π).subgroupOf (K.map π) := by
    ext ⟨_, x, hx, rfl⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
    exact ⟨fun ⟨a, _, ha', e⟩ ↦ ⟨a, ha', congrArg Subtype.val e⟩, fun ⟨a, ha, e⟩ ↦ ⟨a, hK ha, ha, Subtype.ext e⟩⟩
  have h₃ : (π.subgroupMap K).ker = (π.ker ⊓ K).subgroupOf K := by
    ext x
    simp [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  rw [h₂, h₃, Subgroup.relIndex_subgroupOf inf_le_right, ← h, ← Subgroup.map_comap_eq, ← Subgroup.relIndex_comap,
    mul_comm] at h₁
  exact h₁.symm

/-- **The factor is multiplicative in extensions.** Let `1 → N → E → M → 1` be an extension of locally compact
nonarchimedean groups and `φ` an automorphism of `E` that induces automorphisms of `N` and of `M`. Then the factor of
`φ` is the product of the factors on `N` and on `M`. -/
theorem haarModulus_eq_mul_of_range_eq_ker {N E M : Type*} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N]
    [LocallyCompactSpace N] [Group E] [TopologicalSpace E] [NonarchimedeanGroup E] [LocallyCompactSpace E]
    [Group M] [TopologicalSpace M] [NonarchimedeanGroup M] [LocallyCompactSpace M] {ι : N →* E} {π : E →* M}
    (hι : IsClosedEmbedding ι) (hπ : Continuous π) (hπ' : IsOpenMap π) (h : ι.range = π.ker)
    {φN : ContinuousAut N} {φ : ContinuousAut E} {φM : ContinuousAut M} (hN : ∀ n, ι (φN n) = φ (ι n))
    (hM : ∀ x, π (φ x) = φM (π x)) : haarModulus E φ = haarModulus N φN * haarModulus M φM := by
  obtain ⟨U, hU⟩ : Nonempty (CompactOpenSubgroup E) := inferInstance
  -- the image `V` of the compact open subgroup `U`, and what it gives in `N` and in `M`
  let V : Subgroup E := U.toSubgroup.map φ.toMulEquiv.toMonoidHom
  have hVo : IsOpen (V : Set E) := φ.toHomeomorph.isOpenMap _ U.isOpen
  have hVc : IsCompact (V : Set E) := hU.image φ.continuous
  have h₁ : (U.toSubgroup.comap ι).map φN.toMulEquiv.toMonoidHom = V.comap ι := by
    ext n
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨ι n, hn, (hN n).symm⟩
    · rintro ⟨u, hu, hun⟩
      have hu' : u ∈ π.ker := φM.injective <| by
        rw [← hM, map_one]
        exact (congrArg π hun).trans (h.le ⟨n, rfl⟩)
      obtain ⟨n', rfl⟩ := h.ge hu'
      exact ⟨n', hu, hι.injective ((hN n').trans hun)⟩
  have h₂ : (U.toSubgroup.map π).map φM.toMulEquiv.toMonoidHom = V.map π := by
    rw [Subgroup.map_map, Subgroup.map_map]
    exact congrArg U.toSubgroup.map (MonoidHom.ext fun x ↦ (hM x).symm)
  have hUV := Subgroup.Commensurable.of_isCompact_of_isOpen hVc hVo hU U.isOpen
  have hL : (V ⊓ U.toSubgroup).relIndex V ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact hUV.2.relIndex_ne_zero
  have hL' := relIndex_eq_comap_mul_map h (inf_le_left : V ⊓ U.toSubgroup ≤ V)
  have key : ContinuousAut.modulus E φ = ContinuousAut.modulus N φN * ContinuousAut.modulus M φM := by
    rw [ContinuousAut.modulus_apply_eq_indexRatio φ U.isOpen hU,
      ContinuousAut.modulus_apply_eq_indexRatio φN (U := U.toSubgroup.comap ι) (U.isOpen.preimage hι.continuous)
        (hι.isCompact_preimage hU),
      ContinuousAut.modulus_apply_eq_indexRatio φM (U := U.toSubgroup.map π) (hπ' _ U.isOpen) (hU.image hπ), h₁, h₂,
      Subgroup.indexRatio_eq_div_of_le inf_le_left inf_le_right hL,
      Subgroup.indexRatio_eq_div_of_le (Subgroup.comap_mono inf_le_left) (Subgroup.comap_mono inf_le_right)
        (left_ne_zero_of_mul (hL' ▸ hL)),
      Subgroup.indexRatio_eq_div_of_le (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)
        (right_ne_zero_of_mul (hL' ▸ hL)),
      hL', relIndex_eq_comap_mul_map h (inf_le_right : V ⊓ U.toSubgroup ≤ U.toSubgroup), Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm]
  rw [haarModulus_eq_modulus, haarModulus_eq_modulus, haarModulus_eq_modulus, key, NNRat.cast_mul]

end Nonarchimedean

end Functoriality
