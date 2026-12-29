/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Local.ReductiveModel.Cartan
import Functoriality.Local.ReductiveModel.Compact
import Functoriality.Local.ReductiveModel.Weights
import Functoriality.Local.SatakeUniqueness.MinorMaximum
import Functoriality.Local.SatakeUniqueness.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology

/-!
# Dominant cocharacters and double cosets

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`, let `K = 𝒢(𝒪)`, let `T`
be a maximal split torus of `𝒢`, and let `ϖ` be a uniformizer. Let `ψ` be a regular cocharacter of `T`.

* `IsRegularCocharacter.existsUnique_mem_doubleCoset`: the **Cartan decomposition**. Every double coset of `K` contains
  `lam(ϖ)` for exactly one cocharacter `lam` in the closed chamber of `ψ`. The uniqueness is
  `IsRegularCocharacter.eq_of_mem_doubleCoset`.
* `MaximalSplitTorus.eq_or_weightSum_lt_of_satakeCoefficient_ne_zero`: the Satake transform is triangular. If the
  coefficient at `μ` of the double coset of `lam(ϖ)` is not zero, where `lam` and `μ` are both antidominant, then
  `μ = lam`, or the sum of the positive weights is greater at `μ` than at `lam`. These sums are not positive for
  antidominant cocharacters (`MaximalSplitTorus.weightSum_nonpos`). The coefficient at `lam` itself is not zero
  (`MaximalSplitTorus.satakeCoefficient_self_ne_zero`).

## The proof

**Existence.** By `Functoriality.Local.ReductiveModel.Cartan` every double coset contains `y(ϖ)` for some cocharacter
`y` of `T`, and an element of the relative Weyl group carries `y` to the closed chamber of `ψ`
(`Functoriality.Local.SatakeUniqueness.WeylGroup`).

**An inequality.** For a cocharacter `y` in the closed chamber of `ψ` let `f` be the minor
`adjointMinor (T.cocharacter y)`. Its value at `μ(ϖ) n` is `ϖ ^ T.weightSum y μ` for all `n ∈ U(y)(F)`. If `lam` is
antidominant for `ψ`, then the value of `f` at a point of the double coset `K lam(ϖ) K` is an integral multiple of its
value at `lam(ϖ)` (`IsRegularCocharacter.exists_ofConv_eq_mul`). So `T.weightSum y lam ≤ T.weightSum y μ` if this double
coset contains a point `μ(ϖ) n`.

**Uniqueness.** Two dominant cocharacters whose values at `ϖ` lie in the same double coset have opposites with the same
property. So the sums `T.weightSum y` agree on the two cocharacters, for all `y` in the closed chamber, and they vanish
on the quotient `z` of the cocharacters. If `z` is negative on some weight that is positive on `ψ`, then we follow the
ray from `ψ` in the direction of `z` to the point `y` where it leaves the closed chamber. The weights that are positive
on `ψ` and not on `y` are negative on `z`, but their sum is the difference of the sums for `ψ` and for `y`, so it
vanishes on `z`. This is a contradiction. The same argument for the opposite of `z` shows that `z` vanishes on all
weights. So `z(ϖ)` is central and permutes the finitely many cosets in the double coset. Hence a power of `z(ϖ)` lies in
`K`, and `z = 1`.

**Triangularity.** If the coefficient at `μ` is not zero, then `K lam(ϖ) K` contains `μ(ϖ) n` for some `n ∈ U(ψ)(F)`,
and `T.weightSum ψ lam ≤ T.weightSum ψ μ` by the case `y = ψ` of the inequality. If the two sums are equal, then
`f (n k)`, for `k ∈ K`, is the quotient of the value of `f` at the point `μ(ϖ) n k` of the double coset by its value at
`lam(ϖ)`. So it is integral for all `k ∈ K`, and this implies `n ∈ K`
(`IsRegularCocharacter.mem_integralPoints_of_forall_ofConv_mem`). Then `μ(ϖ)` lies in the double coset, and `μ = lam` by
uniqueness.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open DiagonalizableGroup (pairing)
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢} {ψ lam μ : T.CocharacterGroup}

/-- The sum of the positive weights is not positive on antidominant cocharacters. -/
theorem MaximalSplitTorus.weightSum_nonpos (hμ : T.IsDominant ψ μ⁻¹) : T.weightSum ψ μ ≤ 0 := by
  rw [← neg_nonneg, ← T.weightSum_inv]
  exact finsum_nonneg fun χ ↦ finsum_nonneg fun hχ ↦ mul_nonneg (Int.natCast_nonneg _) (hμ χ hχ.1 hχ.2)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} {u : Fˣ}

/-- The multiplicities of the weights are positive. -/
private theorem finrank_adjointWeightSpace_pos {χ : T.CharacterGroup} (hχ : χ ∈ T.weights) :
    0 < Module.finrank 𝒪[F] (Derivation.adjointWeightSpace T.coordinateMap χ) :=
  Nat.pos_of_ne_zero fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp hχ).2 (Submodule.finrank_eq_zero.mp h)

/-- Let `z` be a cocharacter such that for all `y` in the closed chamber of `ψ` the sum of the weights that are positive
on `y` vanishes at `z`. Then `z` is nonnegative on the weights that are positive on `ψ`. -/
private theorem isDominant_of_forall_weightSum_eq_zero (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {z : T.CocharacterGroup}
    (h : ∀ y, T.IsDominant ψ y → T.weightSum y z = 0) : T.IsDominant ψ z := by
  by_contra hz
  replace hz : ∃ χ ∈ T.weights, 0 < pairing χ ψ ∧ pairing χ z < 0 := by
    simpa only [MaximalSplitTorus.IsDominant, not_forall, not_le, exists_prop] using hz
  -- the ray from `ψ` in the direction of `z` leaves the closed chamber at a point `y` of the wall of some weight `χ₁`
  obtain ⟨y, a, ha, b, hb, hy, ⟨χ₁, ⟨hχ₁, hpos₁, -⟩, h₁⟩, hE⟩ := MaximalSplitTorus.exists_first_wall
    (E := {χ ∈ T.weights | 0 < pairing χ ψ ∧ pairing χ z < 0})
    ((T.finite_setOf_pairing_pos ψ).subset fun χ hχ ↦ ⟨hχ.1, hχ.2.1⟩) hz fun χ hχ ↦ .inl hχ.2
  have hyψ : T.IsDominant ψ y := fun χ hχ hpos ↦ by
    rcases lt_or_ge (pairing χ z) 0 with h' | h'
    · exact nonneg_of_mul_nonneg_right (hE χ ⟨hχ, hpos, h'⟩) hpos
    · rw [hy]
      exact add_nonneg (mul_nonneg ha.le hpos.le) (mul_nonneg hb.le h')
  -- the weights that are positive on `y` are positive on `ψ`
  have hsub : {χ ∈ T.weights | 0 < pairing χ y} ⊆ {χ ∈ T.weights | 0 < pairing χ ψ} := fun χ ⟨hχ, hχy⟩ ↦ ⟨hχ, by
    by_contra hχψ
    have h₁ := hyψ.inv h𝒢 hψ χ hχ (by
      have := (isRegularCocharacter_iff h𝒢).mp hψ χ hχ
      rw [DiagonalizableGroup.pairing_inv_right]
      lia)
    rw [DiagonalizableGroup.pairing_inv_right] at h₁
    lia⟩
  -- the weights that are positive on `ψ` but not on `y` are negative on `z`, and their sum vanishes at `z`
  have hsum : T.weightSum y z + _ = T.weightSum ψ z := finsum_mem_add_sdiff hsub (T.finite_setOf_pairing_pos ψ)
  rw [h y hyψ, h ψ fun _ _ ↦ le_of_lt, zero_add,
    finsum_mem_eq_finite_toFinset_sum _ ((T.finite_setOf_pairing_pos ψ).subset Set.sdiff_subset)] at hsum
  refine (Finset.sum_neg (fun χ hχ ↦ ?_) ⟨χ₁, ?_⟩).ne hsum
  · obtain ⟨⟨hχ, hpos⟩, hχy⟩ := (Set.Finite.mem_toFinset _).mp hχ
    refine mul_neg_of_pos_of_neg (by exact_mod_cast finrank_adjointWeightSpace_pos hχ) ?_
    by_contra! h'
    refine hχy ⟨hχ, ?_⟩
    rw [hy]
    exact add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg hb.le h')
  · exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hχ₁, hpos₁⟩, fun h ↦ h.2.ne' h₁⟩

/-- Let `z` be a cocharacter such that for all `y` in the closed chamber of `ψ` the sum of the weights that are positive
on `y` vanishes at `z`. Then all weights vanish on `z`. -/
private theorem pairing_eq_zero_of_forall_weightSum_eq_zero (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {z : T.CocharacterGroup}
    (h : ∀ y, T.IsDominant ψ y → T.weightSum y z = 0) {χ : T.CharacterGroup} (hχ : χ ∈ T.weights) :
    pairing χ z = 0 := by
  -- both `z` and its opposite are dominant, for `ψ` and for the opposite of `ψ`
  have h₁ := isDominant_of_forall_weightSum_eq_zero h𝒢 hψ h
  have h₂ := isDominant_of_forall_weightSum_eq_zero h𝒢 hψ (z := z⁻¹) fun y hy ↦ by
    rw [T.weightSum_inv, h y hy, neg_zero]
  have h₃ := h₁.inv h𝒢 hψ χ hχ
  have h₄ := h₂.inv h𝒢 hψ χ hχ
  replace h₁ := h₁ χ hχ
  replace h₂ := h₂ χ hχ
  have h₀ := (isRegularCocharacter_iff h𝒢).mp hψ χ hχ
  simp only [DiagonalizableGroup.pairing_inv_right] at h₂ h₃ h₄
  lia

/-- Let `y` be dominant and let `lam` be antidominant for `ψ`. If `μ(ϖ) n` lies in the double coset of `lam(ϖ)` for some
`n ∈ U(y)(F)`, then the sum of the weights that are positive on `y` is at `μ` at least as large as at `lam`. -/
private theorem weightSum_le_of_mem_doubleCoset (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {y : T.CocharacterGroup} (hy : T.IsDominant ψ y)
    (hlam : T.IsDominant ψ lam⁻¹) {n : WithConv (H →ₐ[F] F)} (hn : n ∈ Cocharacter.unipotent F (T.generic y))
    (h : Cocharacter.pointsHom F (T.generic μ) u * n ∈
      DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic lam) u) 𝒢.integralPoints 𝒢.integralPoints) :
    T.weightSum y lam ≤ T.weightSum y μ := by
  obtain ⟨x, hx, x', hx', h⟩ := DoubleCoset.mem_doubleCoset.mp h
  have hf := isMinor_adjointMinor (T.cocharacter y)
  have hn' := (genericPointsEquiv_mem_unipotent_iff _).mpr hn
  -- the minor of `y` has the value `u ^ T.weightSum y μ` at `μ(ϖ) n`, an integral multiple of its value at `lam(ϖ)`
  obtain ⟨b, hb, h₁⟩ := hψ.exists_ofConv_eq_mul h𝒢 hy hlam hϖ hu hf hx hx'
  rw [← h, map_mul, hf.apply_mul F _ _ (Cocharacter.unipotent_le_parabolic hn'), hf.apply_eq_one_of_mem_unipotent hn',
    mul_one, genericPointsEquiv_pointsHom, genericPointsEquiv_pointsHom, T.ofConv_pointsHom_adjointMinor,
    T.ofConv_pointsHom_adjointMinor] at h₁
  have h₂ : ((u ^ (T.weightSum y μ - T.weightSum y lam) : Fˣ) : F) = b := by
    rw [zpow_sub, mul_comm, Units.val_mul, h₁, Units.inv_mul_cancel_left]
  rw [← h₂, Valuation.mem_integer_iff, Units.val_zpow_eq_zpow_val, map_zpow₀, hu] at hb
  exact sub_nonneg.mp ((zpow_le_one_iff_right_of_lt_one₀ (Valuation.integer.v_irreducible_pos hϖ)
    (Valuation.integer.v_irreducible_lt_one hϖ)).mp hb)

/-- Let `c` be a central element such that `c * t` lies in the double coset `K t K`, and let this double coset consist
of finitely many left cosets of `K`. Then some power of `c` lies in `K`. -/
private theorem exists_pow_mem_of_mul_mem_doubleCoset {M : Type*} [Group M] {K : Subgroup M} {c t : M}
    (hc : ∀ g, Commute c g) (h : c * t ∈ DoubleCoset.doubleCoset t K K)
    (hfin : (((↑) : M → M ⧸ K) '' DoubleCoset.doubleCoset t K K).Finite) : ∃ n ≠ 0, c ^ n ∈ K := by
  obtain ⟨k, hk, k', hk', hct⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- multiplication with `c` preserves the double coset
  have hmem (m : ℕ) : c ^ m * t ∈ DoubleCoset.doubleCoset t K K := by
    induction m with
    | zero => simpa using DoubleCoset.mem_doubleCoset_self K K t
    | succ m ih =>
      obtain ⟨x, hx, x', hx', h'⟩ := DoubleCoset.mem_doubleCoset.mp ih
      refine DoubleCoset.mem_doubleCoset.mpr ⟨x * k, mul_mem hx hk, k' * x', mul_mem hk' hx', ?_⟩
      rw [pow_succ', mul_assoc, h', ← mul_assoc, ← mul_assoc, (hc x).eq, mul_assoc x c t, hct]
      simp only [mul_assoc]
  obtain ⟨m, m', hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun m : ℕ ↦ ((c ^ m * t : M) : M ⧸ K))
    (fun m ↦ Set.mem_image_of_mem _ (hmem m)) hfin
  refine ⟨m' - m, (Nat.sub_pos_of_lt hlt).ne', ?_⟩
  have h₁ : (c ^ m * t)⁻¹ * (c ^ m' * t) = c ^ (m' - m) := by
    rw [← Nat.add_sub_of_le hlt.le, pow_add, Nat.add_sub_cancel_left, mul_inv_rev, mul_assoc, mul_assoc,
      inv_mul_cancel_left, ((hc t).pow_left _).eq, inv_mul_cancel_left]
  exact h₁ ▸ QuotientGroup.eq.mp heq

/-- If all weights vanish on `z`, then the values of `z` are central. -/
private theorem commute_pointsHom_of_forall_pairing_eq_zero (h𝒢 : 𝒢.IsReductive) {z : T.CocharacterGroup}
    (hz : ∀ χ ∈ T.weights, pairing χ z = 0) (u : Fˣ) (g : WithConv (H →ₐ[F] F)) :
    Commute (Cocharacter.pointsHom F (T.generic z) u) g := by
  have h₁ : g ∈ Cocharacter.levi F (T.generic 1) := by
    rw [MaximalSplitTorus.levi_generic_one]
    exact Subgroup.mem_top g
  exact (BialgHom.commute_pointsHom_of_mem_levi _ (levi_generic_le h𝒢 (fun χ hχ _ ↦ hz χ hχ) h₁) u).symm

/-- **Uniqueness in the Cartan decomposition**: two cocharacters in the same closed chamber are equal if their values at
a uniformizer lie in the same double coset of the group of integral points. -/
theorem IsRegularCocharacter.eq_of_mem_doubleCoset (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (hlam : T.IsDominant ψ lam) (hμ : T.IsDominant ψ μ)
    (h : Cocharacter.pointsHom F (T.generic μ) u ∈
      DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic lam) u) 𝒢.integralPoints 𝒢.integralPoints) :
    μ = lam := by
  obtain ⟨k, hk, k', hk', hkk'⟩ := DoubleCoset.mem_doubleCoset.mp h
  -- the opposite cocharacters are antidominant, so for `y` in the closed chamber the weight sums agree on `μ` and `lam`
  have hsum (y : T.CocharacterGroup) (hy : T.IsDominant ψ y) : T.weightSum y (μ * lam⁻¹) = 0 := by
    have h₁ := weightSum_le_of_mem_doubleCoset (lam := lam⁻¹) (μ := μ⁻¹) h𝒢 hψ hϖ hu hy (by rwa [inv_inv]) (one_mem _)
      (DoubleCoset.mem_doubleCoset.mpr ⟨k'⁻¹, inv_mem hk', k⁻¹, inv_mem hk, by
        rw [MaximalSplitTorus.pointsHom_generic_inv, MaximalSplitTorus.pointsHom_generic_inv, hkk']; group⟩)
    have h₂ := weightSum_le_of_mem_doubleCoset (lam := μ⁻¹) (μ := lam⁻¹) h𝒢 hψ hϖ hu hy (by rwa [inv_inv]) (one_mem _)
      (DoubleCoset.mem_doubleCoset.mpr ⟨k', hk', k, hk, by
        rw [MaximalSplitTorus.pointsHom_generic_inv, MaximalSplitTorus.pointsHom_generic_inv, hkk']; group⟩)
    rw [T.weightSum_inv, T.weightSum_inv] at h₁ h₂
    rw [T.weightSum_mul, T.weightSum_inv]
    lia
  -- so `z = μ - lam` vanishes on all weights, and `z(ϖ)` is central
  have hcomm := commute_pointsHom_of_forall_pairing_eq_zero h𝒢
    (fun χ hχ ↦ pairing_eq_zero_of_forall_weightSum_eq_zero h𝒢 hψ hsum hχ) u
  -- a power of `z(ϖ)` is integral, because the double coset consists of finitely many cosets
  obtain ⟨n, hn, hpow⟩ := exists_pow_mem_of_mul_mem_doubleCoset hcomm
    (t := Cocharacter.pointsHom F (T.generic lam) u)
    (by rwa [← MaximalSplitTorus.pointsHom_generic_mul, inv_mul_cancel_right])
    (finite_image_doubleCoset 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints _)
  rw [← MaximalSplitTorus.pointsHom_generic_pow] at hpow
  -- so `z` is trivial
  have hz : μ * lam⁻¹ = 1 := MonoidHom.ext fun χ ↦ (pow_eq_one_iff_left hn).mp
    (DFunLike.congr_fun (MaximalSplitTorus.eq_one_of_pointsHom_mem_integralPoints hϖ hu hpow) χ)
  exact mul_inv_eq_one.mp hz

/-- **The Cartan decomposition**: every double coset of the group of integral points contains the value at a uniformizer
of exactly one dominant cocharacter of the split torus. -/
theorem IsRegularCocharacter.existsUnique_mem_doubleCoset (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (g : WithConv (H →ₐ[F] F)) : ∃! lam : T.CocharacterGroup, T.IsDominant ψ lam ∧
      g ∈ DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic lam) u) 𝒢.integralPoints 𝒢.integralPoints := by
  -- an element of the relative Weyl group carries the cocharacter `y` in `g = k y(ϖ) k'` to a dominant one
  obtain ⟨k, hk, y, k', hk', rfl⟩ := T.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints h𝒢 hϖ hu g
  obtain ⟨w, hw, hdom⟩ := MaximalSplitTorus.exists_mem_weylGroup_isDominant h𝒢 hψ y
  have h : k * Cocharacter.pointsHom F (T.generic y) u * k' ∈
      DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic (w y)) u) 𝒢.integralPoints 𝒢.integralPoints := by
    rw [DoubleCoset.doubleCoset_eq_of_mem (MaximalSplitTorus.pointsHom_generic_weylGroup_apply_mem_doubleCoset hw y u)]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k, hk, k', hk', rfl⟩
  refine ⟨w y, ⟨hdom, h⟩, fun μ ⟨hμ, h'⟩ ↦ hψ.eq_of_mem_doubleCoset h𝒢 hϖ hu hdom hμ ?_⟩
  rw [← DoubleCoset.doubleCoset_eq_of_mem h, DoubleCoset.doubleCoset_eq_of_mem h']
  exact DoubleCoset.mem_doubleCoset_self _ _ _

namespace MaximalSplitTorus

/-- The coefficient of a double coset at `μ` is not zero if and only if the double coset meets `μ(u) U(ψ)(F)`. -/
private theorem satakeCoefficient_ne_zero_iff {g : WithConv (H →ₐ[F] F)} : T.satakeCoefficient u ψ g μ ≠ 0 ↔
    ∃ n ∈ Cocharacter.unipotent F (T.generic ψ), Cocharacter.pointsHom F (T.generic μ) u * n ∈
      DoubleCoset.doubleCoset g 𝒢.integralPoints 𝒢.integralPoints := by
  have hfin := (finite_image_doubleCoset 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints g).subset
    (Set.image_mono (Set.inter_subset_left (t := {x | (Cocharacter.pointsHom F (T.generic μ) u)⁻¹ * x ∈
      Cocharacter.unipotent F (T.generic ψ)})))
  rw [satakeCoefficient, mul_ne_zero_iff, and_iff_right (Real.sqrt_ne_zero'.mpr (T.modulus_pos u ψ μ)),
    Nat.cast_ne_zero, cosetCount, ← Nat.pos_iff_ne_zero, Set.ncard_pos hfin, Set.image_nonempty]
  exact ⟨fun ⟨x, hx, hn⟩ ↦ ⟨_, hn, by rwa [mul_inv_cancel_left]⟩,
    fun ⟨n, hn, hx⟩ ↦ ⟨_, hx, by rwa [Set.mem_ofPred_eq, inv_mul_cancel_left]⟩⟩

/-- The coefficient of the double coset of `lam(u)` at `lam` is not zero. -/
theorem satakeCoefficient_self_ne_zero (ψ lam : T.CocharacterGroup) (u : Fˣ) :
    T.satakeCoefficient u ψ (Cocharacter.pointsHom F (T.generic lam) u) lam ≠ 0 :=
  satakeCoefficient_ne_zero_iff.mpr ⟨1, one_mem _, by rw [mul_one]; exact DoubleCoset.mem_doubleCoset_self _ _ _⟩

/-- **The Satake transform is triangular**: let `lam` and `μ` be antidominant for the regular cocharacter `ψ`. If the
coefficient of the double coset of `lam(ϖ)` at `μ` is not zero, then `μ = lam`, or the sum of the positive weights is
greater at `μ` than at `lam`. -/
theorem eq_or_weightSum_lt_of_satakeCoefficient_ne_zero (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (hlam : T.IsDominant ψ lam⁻¹) (hμ : T.IsDominant ψ μ⁻¹)
    (h : T.satakeCoefficient u ψ (Cocharacter.pointsHom F (T.generic lam) u) μ ≠ 0) :
    μ = lam ∨ T.weightSum ψ lam < T.weightSum ψ μ := by
  obtain ⟨n, hn, hmem⟩ := satakeCoefficient_ne_zero_iff.mp h
  have hψψ : T.IsDominant ψ ψ := fun _ _ ↦ le_of_lt
  refine (weightSum_le_of_mem_doubleCoset h𝒢 hψ hϖ hu hψψ hlam hn hmem).eq_or_lt.imp_left fun heq ↦ ?_
  obtain ⟨x, hx, x', hx', h'⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  -- if the weight sums are equal, then the minor of `ψ` is integral on `n K`, and `n` is integral
  have hnK : n ∈ 𝒢.integralPoints := hψ.mem_integralPoints_of_forall_ofConv_mem h𝒢 hn fun k hk ↦ by
    have hf := isMinor_adjointMinor (T.cocharacter ψ)
    obtain ⟨b, hb, h₁⟩ := hψ.exists_ofConv_eq_mul h𝒢 hψψ hlam hϖ hu hf hx (mul_mem hx' hk)
    have hμP : genericPointsEquiv 𝒢 F (Cocharacter.pointsHom F (T.generic μ) u) ∈
        Cocharacter.parabolic F (T.cocharacter ψ).oppositeCocharacter := by
      rw [genericPointsEquiv_pointsHom, ← BialgHom.cocharacter_inv]
      exact Cocharacter.levi_le_parabolic (pointsHom_cocharacter_mem_levi _ _ _)
    rw [← mul_assoc, ← h', mul_assoc, map_mul, hf.mul_apply F _ hμP, genericPointsEquiv_pointsHom,
      genericPointsEquiv_pointsHom, T.ofConv_pointsHom_adjointMinor, T.ofConv_pointsHom_adjointMinor, ← heq,
      Units.mul_right_inj] at h₁
    exact h₁ ▸ hb
  -- so `μ(ϖ)` lies in the double coset of `lam(ϖ)`
  refine inv_injective (hψ.eq_of_mem_doubleCoset h𝒢 hϖ hu hlam hμ (DoubleCoset.mem_doubleCoset.mpr
    ⟨n * x'⁻¹, mul_mem hnK (inv_mem hx'), x⁻¹, inv_mem hx, ?_⟩))
  rw [pointsHom_generic_inv, pointsHom_generic_inv, ← mul_inv_cancel_right (Cocharacter.pointsHom F _ u) n, h']
  group

end MaximalSplitTorus

end Functoriality
