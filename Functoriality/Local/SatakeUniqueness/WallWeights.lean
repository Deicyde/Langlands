/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Local.ReductiveModel.Weights
import Functoriality.Local.SatakeUniqueness.Dominant
import Functoriality.Local.SatakeUniqueness.WeylGroup

/-!
# The weights that vanish on a wall

Let `𝒢` be a reductive model over the ring of integers of a nonarchimedean local field `F`, and let `T` be a maximal
split torus of `𝒢` with the group `Y₀ = T.CocharacterGroup` of cocharacters. Let `lam ∈ Y₀`.

* `T.IsOpposite lam ψ ψ'`: the cocharacters `ψ` and `ψ'` are near `lam`, on opposite sides. For example, `lam` lies on a
  wall, and `ψ` and `ψ'` lie in the two chambers that are separated by this wall near `lam`.
* `MaximalSplitTorus.weightSum_add_weightSum`: then the sum of the weights that are positive on `ψ` and the sum of the
  weights that are positive on `ψ'` add up to twice the sum of the weights that are positive on `lam`. So the value of
  the modulus character of `P(lam)` at a point of the torus is the geometric mean of those of `P(ψ)` and `P(ψ')`.
* `MaximalSplitTorus.weylGroup_apply_eq_self`: an element of the relative Weyl group that maps the chamber of `ψ` to the
  chamber of `ψ'` fixes every cocharacter that is dominant for both chambers.

## The proof

The formula for the sums says that the weights that vanish on `lam`, counted with the ranks of their weight spaces, have
the sum zero. One reason for this is that a weight and its inverse have weight spaces of the same rank. The following
argument needs only the facts on the relative Weyl group that are also used for the Satake transform. Let `W` be the
group of all elements of the relative Weyl group that fix `lam`, and for `ν ∈ Y₀` let `σ ν` be the sum of the values at
`ν` of the weights that vanish on `lam`.

1. If `w` maps the chamber of `ψ` to the chamber of `ψ'` and `ν` is dominant for both, then `ν` and `w ν` are dominant
   for `ψ'`, and `ν(ϖ)` and `(w ν)(ϖ)` lie in the same double coset of the group of integral points. Therefore `w ν = ν`
   (`Functoriality.Local.SatakeUniqueness.Dominant`).
2. If `ν` is fixed by `W`, then all weights that vanish on `lam` vanish on `ν`. To see this, move a little from `lam` in
   the direction of `ν`, and in the direction of `ν⁻¹`, to two regular cocharacters. Some element `w` of the relative
   Weyl group maps the chamber of the first to the chamber of the second. By step 1 it fixes `lam`, so it lies in `W`
   and fixes `ν`. Therefore a weight that vanishes on `lam` and is positive on `ν` is positive on the image of the first
   cocharacter under `w`, but it is negative on the second cocharacter. So there is no such weight.
3. The function `σ` is invariant under `W`. In fact, let `ψ` and `ψ'` be on opposite sides of `lam`. Then `σ` is the sum
   of the weights that are positive on `ψ` plus the sum of those that are positive on `ψ'` minus twice the sum of those
   that are positive on `lam`. The images of `ψ` and `ψ'` under an element of `W` are also on opposite sides of `lam`,
   and the relative Weyl group preserves the sums of positive weights.
4. The group `W` is finite, because the relative Weyl group is finite. The product of the translates of `ν` under `W` is
   fixed by `W`, so that `σ` is zero at the product by step 2. Since `σ` is additive and has the same value at all
   translates of `ν`, `σ ν = 0`.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open DiagonalizableGroup (pairing)

namespace Functoriality.MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}

/-- The cocharacters `ψ` and `ψ'` are near the cocharacter `lam`, **on opposite sides**: a weight that does not vanish
on `lam` has the same sign on `lam`, `ψ` and `ψ'`, and a weight that vanishes on `lam` has opposite signs on `ψ` and
`ψ'`. -/
def IsOpposite (T : MaximalSplitTorus 𝒢) (lam ψ ψ' : T.CocharacterGroup) : Prop :=
  ∀ χ ∈ T.weights, (0 < pairing χ lam → 0 < pairing χ ψ ∧ 0 < pairing χ ψ') ∧
    (pairing χ lam < 0 → pairing χ ψ < 0 ∧ pairing χ ψ' < 0) ∧
    (pairing χ lam = 0 → 0 < pairing χ ψ ∧ pairing χ ψ' < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ ψ')

variable {T : MaximalSplitTorus 𝒢} {lam ν ψ ψ' : T.CocharacterGroup} {w : MulAut T.CocharacterGroup}

/-! ### Sums over the weights -/

/-- The sum of the weights that vanish on `lam`, counted with the ranks of their weight spaces, at the cocharacter
`ν`. -/
private noncomputable def wallSum (T : MaximalSplitTorus 𝒢) (lam ν : T.CocharacterGroup) : ℤ :=
  ∑ᶠ χ ∈ {χ ∈ T.weights | pairing χ lam = 0},
    (Module.finrank 𝒪[F] (Derivation.adjointWeightSpace T.coordinateMap χ) : ℤ) * pairing χ ν

/-- A sum over the weights with a property `p`, as a finite sum over all weights. -/
private theorem finsum_mem_weights_eq (p : T.CharacterGroup → Prop) [DecidablePred p] (f : T.CharacterGroup → ℤ) :
    ∑ᶠ χ ∈ {χ ∈ T.weights | p χ}, f χ =
      ∑ χ ∈ (Derivation.finite_nontrivialAdjointWeights T.coordinateMap).toFinset, if p χ then f χ else 0 := by
  rw [← Finset.sum_filter, ← finsum_mem_finset_eq_sum]
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext χ
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset]

/-- For `ψ` and `ψ'` on opposite sides of `lam`, the sum of the weights that are positive on `ψ` and the sum of those
that are positive on `ψ'` add up to twice the sum of the weights that are positive on `lam` plus the sum of the weights
that vanish on `lam`. -/
private theorem weightSum_add_weightSum_eq_add_wallSum (h : T.IsOpposite lam ψ ψ') (ν : T.CocharacterGroup) :
    T.weightSum ψ ν + T.weightSum ψ' ν = 2 * T.weightSum lam ν + T.wallSum lam ν := by
  classical
  simp only [weightSum, wallSum, finsum_mem_weights_eq]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have h₁ := h χ ((Set.Finite.mem_toFinset _).mp hχ)
  split_ifs <;> first | ring1 | (exfalso; omega)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-! ### Cocharacters that are fixed by elements of the relative Weyl group -/

/-- Let the element `w` of the relative Weyl group map the chamber of `ψ` to the chamber of `ψ'`. Then `w` fixes every
cocharacter that is dominant for `ψ` and for `ψ'`. -/
theorem weylGroup_apply_eq_self (h𝒢 : 𝒢.IsReductive) (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ'))
    (hw : w ∈ T.weylGroup) (hwψ : ∀ χ ∈ T.weights, 0 < pairing χ (w ψ) ↔ 0 < pairing χ ψ') (hν : T.IsDominant ψ ν)
    (hν' : T.IsDominant ψ' ν) : w ν = ν := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let u : Fˣ := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)
  have h₁ : T.IsDominant ψ' (w ν) := fun χ hχ hpos ↦ by
    obtain ⟨χ', hχ', h⟩ := exists_mem_weights_pairing_eq hw hχ
    rw [h]
    exact hν χ' hχ' (h ψ ▸ (hwψ χ hχ).mpr hpos)
  exact IsRegularCocharacter.eq_of_mem_doubleCoset h𝒢 hψ' hϖ (u := u) rfl hν' h₁
    (pointsHom_generic_weylGroup_apply_mem_doubleCoset hw ν u)

/-- Let the cocharacter `ν` be fixed by all elements of the relative Weyl group that fix `lam`. Then no weight that
vanishes on `lam` is positive on `ν`. -/
private theorem not_pairing_pos_of_forall_apply_eq (h𝒢 : 𝒢.IsReductive)
    (hν : ∀ w ∈ T.weylGroup, w lam = lam → w ν = ν) {χ : T.CharacterGroup} (hχ : χ ∈ T.weights)
    (h₀ : pairing χ lam = 0) : ¬ 0 < pairing χ ν := by
  intro hpos
  -- two regular cocharacters near `lam`, in the directions of `ν` and of `ν⁻¹`
  obtain ⟨ψ₀, hψ₀⟩ := T.exists_isRegularCocharacter
  have hψ₀' := (isRegularCocharacter_iff h𝒢).mp hψ₀
  obtain ⟨a₁, ha₁⟩ := exists_forall_pairing_pow_mul ν ψ₀
  obtain ⟨a₂, ha₂⟩ := exists_forall_pairing_pow_mul ν⁻¹ ψ₀
  obtain ⟨b₁, hb₁⟩ := exists_forall_pairing_pow_mul lam (ν ^ a₁ * ψ₀)
  obtain ⟨b₂, hb₂⟩ := exists_forall_pairing_pow_mul lam (ν⁻¹ ^ a₂ * ψ₀)
  replace ha₁ := ha₁ a₁ le_rfl
  replace ha₂ := ha₂ a₂ le_rfl
  replace hb₁ := hb₁ b₁ le_rfl
  replace hb₂ := hb₂ b₂ le_rfl
  set ψ₁ := lam ^ b₁ * (ν ^ a₁ * ψ₀)
  set ψ₂ := lam ^ b₂ * (ν⁻¹ ^ a₂ * ψ₀)
  have hψ₁ : IsRegularCocharacter 𝒢 (T.cocharacter ψ₁) := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦
    hψ₀' χ hχ ((ha₁ χ hχ).2.mp ((hb₁ χ hχ).2.mp h).2).2
  have hψ₂ : IsRegularCocharacter 𝒢 (T.cocharacter ψ₂) := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦
    hψ₀' χ hχ ((ha₂ χ hχ).2.mp ((hb₂ χ hχ).2.mp h).2).2
  -- an element `w` of the relative Weyl group that maps the first chamber to the second one fixes `lam`
  obtain ⟨w, hw, hwψ⟩ := exists_mem_weylGroup_pairing_pos_iff h𝒢 hψ₁ hψ₂
  have hlam : w lam = lam := weylGroup_apply_eq_self h𝒢 hψ₂ hw hwψ
    (fun χ hχ h ↦ ((hb₁ χ hχ).1.mp h).elim le_of_lt fun h' ↦ h'.1.ge)
    fun χ hχ h ↦ ((hb₂ χ hχ).1.mp h).elim le_of_lt fun h' ↦ h'.1.ge
  -- so it fixes `ν`, but the weight `χ` is positive on `ν` and not on the second cocharacter
  obtain ⟨χ', hχ', h⟩ := exists_mem_weights_pairing_eq hw hχ
  have h₁ : 0 < pairing χ' ν := by rwa [← h, hν w hw hlam]
  have h₂ : 0 < pairing χ (w ψ₁) := by
    rw [h]
    exact (hb₁ χ' hχ').1.mpr (.inr ⟨by rw [← h, hlam, h₀], (ha₁ χ' hχ').1.mpr (.inl h₁)⟩)
  have h₃ := (hb₂ χ hχ).1.mp ((hwψ χ hχ).mp h₂)
  have h₄ : 0 < pairing χ (ν⁻¹ ^ a₂ * ψ₀) := h₃.elim (fun h' ↦ absurd h₀ h'.ne') And.right
  have h₅ : pairing χ ν⁻¹ < 0 := by
    rw [DiagonalizableGroup.pairing_inv_right]
    exact neg_neg_of_pos hpos
  exact ((ha₂ χ hχ).1.mp h₄).elim h₅.not_gt fun h' ↦ h₅.ne h'.1

/-- Let the cocharacter `ν` be fixed by all elements of the relative Weyl group that fix `lam`. Then the weights that
vanish on `lam` also vanish on `ν`. -/
private theorem pairing_eq_zero_of_forall_apply_eq (h𝒢 : 𝒢.IsReductive)
    (hν : ∀ w ∈ T.weylGroup, w lam = lam → w ν = ν) {χ : T.CharacterGroup} (hχ : χ ∈ T.weights)
    (h₀ : pairing χ lam = 0) : pairing χ ν = 0 := by
  have h₁ := not_pairing_pos_of_forall_apply_eq h𝒢 hν hχ h₀
  have h₂ := not_pairing_pos_of_forall_apply_eq h𝒢 (ν := ν⁻¹) (fun w hw h ↦ by rw [map_inv, hν w hw h]) hχ h₀
  rw [DiagonalizableGroup.pairing_inv_right] at h₂
  omega

/-! ### The sum of the weights that vanish on a cocharacter -/

/-- Near every cocharacter there are two cocharacters on opposite sides. -/
private theorem exists_isOpposite (h𝒢 : 𝒢.IsReductive) (lam : T.CocharacterGroup) :
    ∃ ψ ψ' : T.CocharacterGroup, T.IsOpposite lam ψ ψ' := by
  obtain ⟨ψ₀, hψ₀⟩ := T.exists_isRegularCocharacter
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul lam ψ₀
  obtain ⟨b, hb⟩ := exists_forall_pairing_pow_mul lam ψ₀⁻¹
  refine ⟨lam ^ a * ψ₀, lam ^ b * ψ₀⁻¹, fun χ hχ ↦ ?_⟩
  have h₁ := ha a le_rfl χ hχ
  have h₂ := hb b le_rfl χ hχ
  have h₃ := (isRegularCocharacter_iff h𝒢).mp hψ₀ χ hχ
  rw [DiagonalizableGroup.pairing_inv_right] at h₂
  omega

/-- The sum of the weights that vanish on `lam` is invariant under the elements of the relative Weyl group that fix
`lam`. -/
private theorem wallSum_weylGroup_apply (h𝒢 : 𝒢.IsReductive) (hw : w ∈ T.weylGroup) (hlam : w lam = lam)
    (ν : T.CocharacterGroup) : T.wallSum lam (w ν) = T.wallSum lam ν := by
  obtain ⟨ψ, ψ', h⟩ := exists_isOpposite h𝒢 lam
  -- `w⁻¹` maps `ψ` and `ψ'` to cocharacters with the same property
  have h' : T.IsOpposite lam (w⁻¹ ψ) (w⁻¹ ψ') := fun χ hχ ↦ by
    obtain ⟨χ', hχ', h₁⟩ := exists_mem_weights_pairing_eq (inv_mem hw) hχ
    have h₂ : w⁻¹ lam = lam := by
      conv_lhs => rw [← hlam]
      exact MulAut.inv_apply_self _ _ _
    have h₃ := h χ' hχ'
    rwa [← h₁, ← h₁, ← h₁, h₂] at h₃
  have h₁ := weightSum_add_weightSum_eq_add_wallSum h (w ν)
  have h₂ := weightSum_add_weightSum_eq_add_wallSum h' ν
  have h₃ (φ : T.CocharacterGroup) : T.weightSum φ (w ν) = T.weightSum (w⁻¹ φ) ν := by
    rw [← weightSum_weylGroup_apply hw (w⁻¹ φ) ν, MulAut.apply_inv_self]
  have h₄ : T.weightSum lam (w ν) = T.weightSum lam ν := by
    conv_lhs => rw [← hlam, weightSum_weylGroup_apply hw]
  rw [h₃, h₃, h₄] at h₁
  omega

/-- The weights that vanish on `lam`, counted with the ranks of their weight spaces, have the sum zero. -/
private theorem wallSum_eq_zero (h𝒢 : 𝒢.IsReductive) (lam ν : T.CocharacterGroup) : T.wallSum lam ν = 0 := by
  classical
  -- the group `W` of the elements of the relative Weyl group that fix `lam` is finite
  let W : Subgroup (MulAut T.CocharacterGroup) := T.weylGroup ⊓ MulAction.stabilizer _ lam
  have : Finite W := .of_injective _ (Subgroup.inclusion_injective inf_le_left)
  let _ : Fintype W := Fintype.ofFinite W
  -- the product `ν'` of the translates of `ν` is fixed by `W`, so the weights that vanish on `lam` vanish on `ν'`
  let ν' : T.CocharacterGroup := ∏ w : W, w.1 ν
  have hν' (w) (hw : w ∈ T.weylGroup) (hlam : w lam = lam) : w ν' = ν' := by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨w, hw, hlam⟩ : W)) _ _ fun _ ↦ rfl
  have h₁ : ∑ w : W, T.wallSum lam (w.1 ν) = 0 := by
    simp only [wallSum, finsum_mem_weights_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    split_ifs with h₀
    · have h₂ : pairing χ ν' = ∑ w : W, pairing χ (w.1 ν) := by
        simp only [DiagonalizableGroup.pairing_def, ← toAdd_prod]
        exact congrArg Multiplicative.toAdd (map_prod (MonoidHom.eval χ) _ _)
      rw [← Finset.mul_sum, ← h₂, pairing_eq_zero_of_forall_apply_eq h𝒢 hν' ((Set.Finite.mem_toFinset _).mp hχ) h₀,
        mul_zero]
    · exact Finset.sum_const_zero
  -- the sum of these weights has the same value at all translates of `ν`
  rw [Finset.sum_congr rfl fun w _ ↦ wallSum_weylGroup_apply h𝒢 w.2.1 w.2.2 ν, Finset.sum_const, smul_eq_zero] at h₁
  exact h₁.resolve_left (Finset.card_ne_zero_of_mem (Finset.mem_univ 1))

/-- **The sums of the positive weights on opposite sides of a cocharacter.** Let `ψ` and `ψ'` be near `lam`, on opposite
sides. Then the sum of the weights that are positive on `ψ` and the sum of the weights that are positive on `ψ'` add up
to twice the sum of the weights that are positive on `lam`. All weights are counted with the ranks of their weight
spaces. -/
theorem weightSum_add_weightSum (h𝒢 : 𝒢.IsReductive) (h : T.IsOpposite lam ψ ψ') (ν : T.CocharacterGroup) :
    T.weightSum ψ ν + T.weightSum ψ' ν = 2 * T.weightSum lam ν := by
  rw [weightSum_add_weightSum_eq_add_wallSum h, wallSum_eq_zero h𝒢, add_zero]

end Functoriality.MaximalSplitTorus
