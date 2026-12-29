/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Group.CocharacterLimit
import Functoriality.Local.ReductiveModel.Weights
import Functoriality.Local.SatakeUniqueness.Contraction
import Functoriality.Local.SatakeUniqueness.Wall
import Functoriality.Local.SatakeUniqueness.WallWeights
import Functoriality.Local.SatakeUniqueness.WeylGroup

/-!
# The Satake transform does not depend on the chamber

Let `𝒢` be a reductive model over the ring of integers of a nonarchimedean local field `F`, let `K` be the group of
integral points, let `T` be a maximal split torus of `𝒢`, and let `ϖ` be a uniformizer. The coefficients
`T.satakeCoefficient ϖ ψ g μ` of the Satake transform of a double coset `K g K` are defined with a regular cocharacter
`ψ`, that is, with a Borel subgroup `P(ψ)`. This file shows that they do not depend on `ψ`
(`MaximalSplitTorus.satakeCoefficient_eq`), and that they are invariant under the relative Weyl group
(`MaximalSplitTorus.satakeCoefficient_weylGroup_apply`).

## The proof

**1. The Weyl group acts on both arguments.** An element `w` of the relative Weyl group is induced by an element `n` of
`K` with `n μ(ϖ) n⁻¹ = (w μ)(ϖ)`, and `n U(ψ) n⁻¹ = U(w ψ)`. The left multiplication with `n` carries the cosets that
are counted for `ψ` and `μ` to the cosets that are counted for `w ψ` and `w μ`. So the coefficient for `w ψ` at `w μ` is
the coefficient for `ψ` at `μ`. Therefore the second result follows from the first.

**2. From `ψ` to a chamber for which `μ` is dominant.** We write the group of cocharacters additively and consider the
half-line of the points `ψ + r μ` with rational numbers `r ≥ 0`. Let `lam` be the first point of it that lies on a wall,
multiplied by a positive integer such that it is a cocharacter. A weight that vanishes on `lam` has opposite signs on
`ψ` and on `μ`, because it is not zero on `ψ`. The cocharacter `ψ` and the points just behind `lam` lie on opposite
sides of `lam`. In this situation the coefficients at `μ` are equal (`Functoriality.Local.SatakeUniqueness.Wall`). The
point `lam` may lie on several walls at the same time, so that no assumption on the position of `ψ` is necessary. Behind
`lam` there are fewer weights that have opposite signs on the cocharacter and on `μ`. If there are no such weights, then
`μ` is dominant.

**3. Two chambers for which `μ` is dominant.** Some element `w` of the relative Weyl group maps the chamber of `ψ` to
the chamber of `ψ'`. If `μ` is dominant for both, then `w μ = μ` (`MaximalSplitTorus.weylGroup_apply_eq_self`). So the
coefficients for `ψ` and `ψ'` at `μ` are equal by step 1.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open DiagonalizableGroup (pairing)

namespace Functoriality.MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}
  {ψ ψ' : T.CocharacterGroup} {ϖ : 𝒪[F]} {u : Fˣ}

/-! ### The action of the relative Weyl group on both arguments -/

/-- The coefficients of the Satake transform do not change if the relative Weyl group acts on both cocharacters. -/
private theorem satakeCoefficient_weylGroup_apply_apply {w : MulAut T.CocharacterGroup} (hw : w ∈ T.weylGroup)
    (ψ : T.CocharacterGroup) (g : WithConv (H →ₐ[F] F)) (μ : T.CocharacterGroup) :
    T.satakeCoefficient u (w ψ) g (w μ) = T.satakeCoefficient u ψ g μ := by
  obtain ⟨n, hn, h⟩ := T.mem_weylGroup_iff.mp hw
  -- the conjugation with `n` maps `U(ψ)(F)` to `U(w ψ)(F)`
  have hU (x : WithConv (H →ₐ[F] F)) :
      n * x * n⁻¹ ∈ Cocharacter.unipotent F (T.generic (w ψ)) ↔ x ∈ Cocharacter.unipotent F (T.generic ψ) := by
    have h' := BialgHom.conj_mem_unipotent_conjCocharacter_iff (T.generic ψ) n x
    rwa [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, h] at h'
  rw [satakeCoefficient, satakeCoefficient, modulus, modulus, weightSum_weylGroup_apply hw, ← h μ,
    BialgHom.pointsHom_self_conjCocharacter, cosetCount_mul_mul_inv hn hn hU]

/-- The coefficients of the Satake transform for `ψ` depend only on the set of the weights that are positive on `ψ`. -/
private theorem satakeCoefficient_congr (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, 0 < pairing χ ψ ↔ 0 < pairing χ ψ') (g : WithConv (H →ₐ[F] F)) (μ : T.CocharacterGroup) :
    T.satakeCoefficient u ψ g μ = T.satakeCoefficient u ψ' g μ := by
  have h₁ : Cocharacter.unipotent F (T.generic ψ) = Cocharacter.unipotent F (T.generic ψ') :=
    le_antisymm (unipotent_generic_le h𝒢 fun χ hχ ↦ (h χ hχ).mp) (unipotent_generic_le h𝒢 fun χ hχ ↦ (h χ hχ).mpr)
  have h₂ : T.weightSum ψ μ = T.weightSum ψ' μ :=
    finsum_mem_congr (Set.ext fun χ ↦ and_congr_right (h χ)) fun _ _ ↦ rfl
  rw [satakeCoefficient, satakeCoefficient, modulus, modulus, h₁, h₂]

/-- The coefficients at `μ` are equal for two regular cocharacters `ψ` and `ψ'` if `μ` is dominant for both. -/
private theorem satakeCoefficient_eq_of_isDominant (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ'))
    {μ : T.CocharacterGroup} (hμ : T.IsDominant ψ μ) (hμ' : T.IsDominant ψ' μ) (g : WithConv (H →ₐ[F] F)) :
    T.satakeCoefficient u ψ g μ = T.satakeCoefficient u ψ' g μ := by
  obtain ⟨w, hw, h⟩ := exists_mem_weylGroup_pairing_pos_iff h𝒢 hψ hψ'
  have h₁ := satakeCoefficient_weylGroup_apply_apply (u := u) hw ψ g μ
  rw [weylGroup_apply_eq_self h𝒢 hψ' hw h hμ hμ'] at h₁
  rw [← h₁]
  exact satakeCoefficient_congr h𝒢 h g μ

/-! ### From a chamber to a chamber for which `μ` is dominant -/

/-- Let `ψ` be a regular cocharacter such that some weight has opposite signs on `ψ` and on `μ`. Then there is a
cocharacter `lam` such that no weight has opposite signs on `ψ` and on `lam`, some weight vanishes on `lam`, and every
weight that vanishes on `lam` has opposite signs on `ψ` and on `μ`. It is a multiple of the first point on a wall of the
half-line from `ψ` in the direction of `μ`. -/
private theorem exists_wall_of_isRegularCocharacter (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {μ : T.CocharacterGroup}
    (h : ∃ χ ∈ T.weights, 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ) :
    ∃ lam : T.CocharacterGroup, (∃ χ ∈ T.weights, pairing χ lam = 0) ∧ ∀ χ ∈ T.weights,
      (0 < pairing χ ψ → 0 ≤ pairing χ lam) ∧ (pairing χ ψ < 0 → pairing χ lam ≤ 0) ∧
      (pairing χ lam = 0 → 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ) := by
  obtain ⟨lam, a, ha, b, hb, hlam, ⟨χ₀, hχ₀, h₀⟩, hE⟩ := exists_first_wall
    (E := {χ ∈ T.weights | 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ})
    ((Derivation.finite_nontrivialAdjointWeights T.coordinateMap).subset (Set.sep_subset _ _)) h fun _ hχ ↦ hχ.2
  refine ⟨lam, ⟨χ₀, hχ₀.1, h₀⟩, fun χ hχ ↦ ?_⟩
  by_cases h₁ : 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ
  · have h₂ := hE χ ⟨hχ, h₁⟩
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h₂ h, fun h ↦ nonpos_of_mul_nonneg_right h₂ h, fun _ ↦ h₁⟩
  · -- a weight without opposite signs on `ψ` and on `μ` does not vanish on the half-line
    rw [hlam]
    rcases ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ).lt_or_gt with h₂ | h₂
    · have h₃ : a * pairing χ ψ + b * pairing χ μ < 0 :=
        add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h₂) (mul_nonpos_of_nonneg_of_nonpos hb.le (by omega))
      omega
    · have h₃ : 0 < a * pairing χ ψ + b * pairing χ μ :=
        add_pos_of_pos_of_nonneg (mul_pos ha h₂) (mul_nonneg hb.le (by omega))
      omega

/-- For every regular cocharacter `ψ` there is a regular cocharacter `ψ'` for which `μ` is dominant, such that the
coefficients at `μ` for `ψ` and for `ψ'` are equal. -/
private theorem exists_isDominant_satakeCoefficient_eq (h𝒢 : 𝒢.IsReductive) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (g : WithConv (H →ₐ[F] F)) (μ : T.CocharacterGroup) :
    ∃ ψ', IsRegularCocharacter 𝒢 (T.cocharacter ψ') ∧ T.IsDominant ψ' μ ∧
      T.satakeCoefficient u ψ g μ = T.satakeCoefficient u ψ' g μ := by
  -- induction on the number of the weights that have opposite signs on `ψ` and on `μ`
  let E (ψ : T.CocharacterGroup) : Set T.CharacterGroup :=
    {χ ∈ T.weights | 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ}
  have hE (ψ : T.CocharacterGroup) : (E ψ).Finite :=
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap).subset fun _ h ↦ h.1
  induction hn : (E ψ).ncard using Nat.strong_induction_on generalizing ψ with
  | _ n ih =>
  rcases (E ψ).eq_empty_or_nonempty with h₀ | h₀
  · refine ⟨ψ, hψ, fun χ hχ hpos ↦ ?_, rfl⟩
    by_contra! hneg
    exact h₀.subset (show χ ∈ E ψ from ⟨hχ, .inl ⟨hpos, hneg⟩⟩)
  -- the first wall `lam` on the way to `μ`, and a regular cocharacter `ψ₁` just behind it
  have hψ₀ := (isRegularCocharacter_iff h𝒢).mp hψ
  obtain ⟨lam, ⟨χ₀, hχ₀, hlam₀⟩, hlam⟩ := exists_wall_of_isRegularCocharacter h𝒢 hψ h₀
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul lam μ
  replace ha := ha a le_rfl
  set ψ₁ := lam ^ a * μ
  have hψ₁ : IsRegularCocharacter 𝒢 (T.cocharacter ψ₁) := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ ↦ by
    have h₁ := ha χ hχ
    have h₂ := hlam χ hχ
    omega
  have hopp : T.IsOpposite lam ψ ψ₁ := fun χ hχ ↦ by
    have h₁ := ha χ hχ
    have h₂ := hlam χ hχ
    have h₃ := hψ₀ χ hχ
    omega
  have h₁ := satakeCoefficient_eq_of_isOpposite h𝒢 hϖ hu hopp (fun χ hχ ↦ (hlam χ hχ).2.2) g
  -- the set of `ψ₁` is a subset of the set of `ψ`, and it does not contain the weights that vanish on `lam`
  have hlt : (E ψ₁).ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun χ hχ ↦ ⟨hχ.1, ?_⟩, fun h ↦ ?_⟩ (hE ψ)
    · have h₁ := ha χ hχ.1
      have h₂ := hlam χ hχ.1
      have h₃ := hψ₀ χ hχ.1
      have h₄ := hχ.2
      omega
    · have h₁ := ha χ₀ hχ₀
      have h₂ := (h ⟨hχ₀, (hlam χ₀ hχ₀).2.2 hlam₀⟩).2
      omega
  obtain ⟨ψ', hψ', hμ, h₂⟩ := ih _ hlt hψ₁ rfl
  exact ⟨ψ', hψ', hμ, h₁.trans h₂⟩

/-! ### The main results -/

/-- **The Satake transform does not depend on the Borel subgroup**: the coefficients for two regular cocharacters `ψ`
and `ψ'` are equal. -/
theorem satakeCoefficient_eq (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ')) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (g : WithConv (H →ₐ[F] F)) (μ : T.CocharacterGroup) :
    T.satakeCoefficient u ψ g μ = T.satakeCoefficient u ψ' g μ := by
  obtain ⟨φ, hφ, hμ, h⟩ := exists_isDominant_satakeCoefficient_eq h𝒢 hϖ hu hψ g μ
  obtain ⟨φ', hφ', hμ', h'⟩ := exists_isDominant_satakeCoefficient_eq h𝒢 hϖ hu hψ' g μ
  rw [h, h', satakeCoefficient_eq_of_isDominant h𝒢 hφ hφ' hμ hμ']

/-- **The Satake transform is invariant under the relative Weyl group.** -/
theorem satakeCoefficient_weylGroup_apply (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {w : MulAut T.CocharacterGroup} (hw : w ∈ T.weylGroup)
    (g : WithConv (H →ₐ[F] F)) (μ : T.CocharacterGroup) :
    T.satakeCoefficient u ψ g (w μ) = T.satakeCoefficient u ψ g μ := by
  rw [satakeCoefficient_eq h𝒢 hψ (isRegularCocharacter_weylGroup_apply h𝒢 hψ hw) hϖ hu g (w μ),
    satakeCoefficient_weylGroup_apply_apply hw]

end Functoriality.MaximalSplitTorus
