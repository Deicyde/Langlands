/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Functoriality.Group.UnipotentCompact
import Functoriality.Lemmas.Coinvariants
import Functoriality.Local.ReductiveModel.Cartan
import Functoriality.Local.ReductiveModel.Iwasawa
import Functoriality.Local.ReductiveModel.Weights
import Functoriality.Local.SatakeExistence.JacquetNonzero
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# A vector fixed by the integral points survives in a Jacquet module

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field, with a split torus `T`, and let `w ≠ 0` be
a vector fixed by `𝒢(𝒪[F])` in a smooth representation of `G(F)`. This file shows that `w` has a nonzero image in the
coinvariants of `U(ψ)(F)` for some regular cocharacter `ψ` of the split torus. No irreducibility or admissibility is
needed.

## The proof

Among the cocharacters `λ` of the split torus such that `w` has a nonzero image in the coinvariants `V_λ` of `U(λ)(F)`,
for example the trivial one, choose one with the largest number of weights that do not pair to zero with `λ`. If `λ` is
not regular, then `exists_coinvariantsMk_ne_zero` for the group `M = Z(λ)(F)` and its representation on `V_λ` gives a
cocharacter `y` such that `w` has a nonzero image in the coinvariants of `U(y)(F) ∩ M` on `V_λ`, and a weight that pairs
to zero with `λ` but not with `y`. For large `a` the group `U(λ ^ a * y)` is the product of `U(y) ∩ Z(λ)` and `U(λ)`. So
`w` has a nonzero image in its coinvariants, and `λ ^ a * y` has more weights with a nonzero pairing.
-/

@[expose] public section

open CategoryTheory TauCeti Topology ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}

/-! ### Conjugation with the values of cocharacters at a uniformizer -/

/-- The powers of a uniformizer tend to zero. -/
private theorem tendsto_pow_uniformizer {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ n) Filter.atTop (Filter.comap Units.val (𝓝 0)) := by
  rw [Filter.tendsto_comap_iff]
  intro s hs
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff _).mp hs
  have h₁ : valuation F ϖ < 1 := Valuation.integer.v_irreducible_lt_one hϖ
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt₀ h₁ γ
  refine Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨n₀, fun n hn ↦ hγ ?_⟩)
  simp only [Function.comp_apply, Units.val_pow_eq_pow_val, hu, Set.mem_ofPred_eq, map_pow]
  exact (pow_le_pow_right_of_le_one h₁.le hn).trans_lt hn₀

/-- Conjugation with high powers of `y(ϖ)` maps a compact subset of `U(y)(F)` to integral points. -/
private theorem exists_forall_conj_mem_integralPoints {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ)
    (y : T.CocharacterGroup) {S : Set (WithConv (H →ₐ[F] F))} (hS : IsCompact S)
    (hSU : S ⊆ Cocharacter.unipotent F (T.generic y)) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g ∈ S,
      Cocharacter.pointsHom F (T.generic (y ^ n)) u * g * (Cocharacter.pointsHom F (T.generic (y ^ n)) u)⁻¹ ∈
        𝒢.integralPoints := by
  let P : ParabolicSubgroup H := ⟨T.generic y⟩
  have hS' : IsCompact (Subtype.val ⁻¹' S : Set (P.unipotentPoints F)) := by
    refine Subtype.isCompact_iff.mpr ?_
    convert hS
    exact (Subtype.image_preimage_coe _ _).trans (Set.inter_eq_right.mpr hSU)
  have h := (tendsto_pow_uniformizer hϖ hu).eventually
    (P.eventually_forall_conj_mem (𝒢.isOpen_integralPoints.mem_nhds (one_mem _)) hS')
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨n₀, fun n hn g hg ↦ ?_⟩
  rw [MaximalSplitTorus.pointsHom_generic_pow, ← map_pow]
  exact hn₀ n hn ⟨g, hSU hg⟩ hg

/-- Every compact subset of `U(y)(F) ∩ Z(λ)(F)` lies in a compact subgroup of this group. -/
private theorem exists_isCompact_subgroup (y lam : T.CocharacterGroup) {S : Set (WithConv (H →ₐ[F] F))}
    (hS : IsCompact S)
    (hSU : S ⊆ (Cocharacter.unipotent F (T.generic y) ⊓ Cocharacter.levi F (T.generic lam) : Subgroup _)) :
    ∃ N ≤ Cocharacter.unipotent F (T.generic y) ⊓ Cocharacter.levi F (T.generic lam),
      S ⊆ N ∧ IsCompact (N : Set (WithConv (H →ₐ[F] F))) := by
  let P : ParabolicSubgroup H := ⟨T.generic y⟩
  let Q : ParabolicSubgroup H := ⟨T.generic lam⟩
  have hS' : IsCompact (Subtype.val ⁻¹' S : Set (P.unipotentPoints F)) := by
    refine Subtype.isCompact_iff.mpr ?_
    convert hS
    exact (Subtype.image_preimage_coe _ _).trans (Set.inter_eq_right.mpr fun x hx ↦ (hSU hx).1)
  have hF : ∃ᶠ t in 𝓝 (0 : F), IsUnit t := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
    have h := tendsto_pow_uniformizer hϖ (u := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)) rfl
    exact (Filter.tendsto_comap_iff.mp h).frequently (.of_forall fun n ↦ (_ ^ n : Fˣ).isUnit)
  obtain ⟨C, hC, -, hSC⟩ := P.exists_isCompact_isOpen_subgroup hF hS'
  refine ⟨C.map (P.unipotentPoints F).subtype ⊓ Q.leviPoints F, ?_, ?_, ?_⟩
  · exact inf_le_inf_right _ (Subgroup.map_subtype_le C)
  · exact fun x hx ↦ ⟨⟨⟨x, (hSU hx).1⟩, hSC hx, rfl⟩, (hSU hx).2⟩
  · exact (hC.image continuous_subtypeVal).inter_right (Q.isClosed_leviPoints F)

/-- Let every weight that pairs to zero with `λ` and has a positive pairing with `y` have a nonnegative pairing with
`z`. Then conjugation with `z(ϖ)` maps the integral points of `U(y) ∩ Z(λ)` to integral points. -/
private theorem conj_mem_integralPoints (h𝒢 : 𝒢.IsReductive) {ϖ : 𝒪[F]} {u : Fˣ} (hu : (u : F) = ϖ)
    {lam y z : T.CocharacterGroup} (h : ∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam = 0 →
      0 < DiagonalizableGroup.pairing χ y → 0 ≤ DiagonalizableGroup.pairing χ z) {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.unipotent F (T.generic y)) (hg' : g ∈ Cocharacter.levi F (T.generic lam))
    (hgK : g ∈ 𝒢.integralPoints) : Cocharacter.pointsHom F (T.generic z) u * g *
      (Cocharacter.pointsHom F (T.generic z) u)⁻¹ ∈ 𝒢.integralPoints := by
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul lam y
  obtain ⟨b, hb⟩ := exists_forall_pairing_pow_mul lam z
  have h₁ := (mem_unipotent_generic_pow_mul_iff a hg').mpr hg
  have h₂ : Cocharacter.unipotent F (T.generic (lam ^ a * y)) ≤ Cocharacter.parabolic F (T.generic (lam ^ b * z)) := by
    refine unipotent_generic_le_parabolic_generic h𝒢 fun χ hχ hpos ↦ ?_
    rcases (ha a le_rfl χ hχ).1.mp hpos with h' | ⟨h', h''⟩
    · exact ((hb b le_rfl χ hχ).1.mpr (.inl h')).le
    · rcases (h χ hχ h' h'').lt_or_eq with h₀ | h₀
      · exact ((hb b le_rfl χ hχ).1.mpr (.inr ⟨h', h₀⟩)).le
      · exact ((hb b le_rfl χ hχ).2.mpr ⟨h', h₀.symm⟩).ge
  exact pointsHom_mul_mul_inv_mem_integralPoints hgK ((mem_parabolic_generic_pow_mul_iff b hg').mp (h₂ h₁)) hu

/-! ### The coinvariants of the unipotent group of a cocharacter -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The span of the vectors `ρ u x - x` with `u ∈ U(λ)(F)`. The quotient by it is the space of coinvariants. -/
private noncomputable abbrev coinvariantsKer (ρ : Representation ℂ (WithConv (H →ₐ[F] F)) V)
    (lam : T.CocharacterGroup) : Submodule ℂ V :=
  Representation.Coinvariants.ker (ρ.comp (Cocharacter.unipotent F (T.generic lam)).subtype)

/-- **The inductive step.** Let `w` have a nonzero image in the coinvariants of `U(λ)(F)`, and let some weight pair to
zero with `λ`. Then there is a cocharacter `λ'` with the same property that pairs to zero with fewer weights. -/
private theorem exists_notMem_coinvariantsKer (h𝒢 : 𝒢.IsReductive) (ρ : Representation ℂ (WithConv (H →ₐ[F] F)) V)
    [ρ.IsSmooth] {w : V} (hw : ∀ k ∈ 𝒢.integralPoints, ρ k w = w) {lam : T.CocharacterGroup}
    (hlam : w ∉ coinvariantsKer ρ lam) {χ₀ : T.CharacterGroup} (hχ₀ : χ₀ ∈ T.weights)
    (h₀ : DiagonalizableGroup.pairing χ₀ lam = 0) : ∃ lam' : T.CocharacterGroup, w ∉ coinvariantsKer ρ lam' ∧
      (∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam ≠ 0 → DiagonalizableGroup.pairing χ lam' ≠ 0) ∧
      ∃ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam = 0 ∧ DiagonalizableGroup.pairing χ lam' ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := T.exists_isRegularCocharacter
  have hreg := (isRegularCocharacter_iff h𝒢).mp hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, (u : F) = ϖ := ⟨Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero), rfl⟩
  -- the group `M = Z(λ)(F)` with its compact open subgroup `K` and the torus `S = Z(ψ)(F)`
  let M : Subgroup (WithConv (H →ₐ[F] F)) := Cocharacter.levi F (T.generic lam)
  have hM : IsClosed (M : Set (WithConv (H →ₐ[F] F))) :=
    ParabolicSubgroup.isClosed_leviPoints F (P := ⟨T.generic lam⟩)
  let K : Subgroup M := 𝒢.integralPoints.subgroupOf M
  let S : Subgroup M := (Cocharacter.levi F (T.generic ψ)).subgroupOf M
  let t : Multiplicative (Additive T.CocharacterGroup) →* M :=
    { toFun y := ⟨Cocharacter.pointsHom F (T.generic y.toAdd.toMul) u,
        MaximalSplitTorus.pointsHom_generic_mem_levi _ _ _⟩
      map_one' := Subtype.ext (MaximalSplitTorus.pointsHom_generic_one u)
      map_mul' y z := Subtype.ext (MaximalSplitTorus.pointsHom_generic_mul _ _ u) }
  -- the weights that pair to zero with `λ`, as homomorphisms on the group of cocharacters
  have hfin : T.weights.Finite := Derivation.finite_nontrivialAdjointWeights T.coordinateMap
  let β (χ : T.CharacterGroup) : Additive T.CocharacterGroup →+ ℤ :=
    { toFun y := DiagonalizableGroup.pairing χ y.toMul
      map_zero' := DiagonalizableGroup.pairing_one_right _
      map_add' y z := DiagonalizableGroup.pairing_mul_right _ _ _ }
  let R : Finset (Additive T.CocharacterGroup →+ ℤ) :=
    (hfin.toFinset.filter fun χ ↦ DiagonalizableGroup.pairing χ lam = 0).image β
  have hR {χ : T.CharacterGroup} (hχ : χ ∈ T.weights) (h : DiagonalizableGroup.pairing χ lam = 0) : β χ ∈ R :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hχ, h⟩)
  let U (y : Additive T.CocharacterGroup) : Subgroup M := (Cocharacter.unipotent F (T.generic y.toMul)).subgroupOf M
  obtain ⟨L, hL⟩ := hψ.exists_leadingTerm h𝒢 lam
  have hK : IsCompact (K : Set M) := hM.isClosedEmbedding_subtypeVal.isCompact_preimage 𝒢.isCompact_integralPoints
  have hKo : IsOpen (K : Set M) := 𝒢.isOpen_integralPoints.preimage continuous_subtypeVal
  -- the representation of `M` on the coinvariants of `U(λ)(F)`
  have hD {m : WithConv (H →ₐ[F] F)} (hm : m ∈ M) :
      coinvariantsKer ρ lam ≤ (coinvariantsKer ρ lam).comap (ρ m) :=
    coinvariantsKer_le_comap ρ fun _ ↦ Cocharacter.conj_mem_unipotent (Cocharacter.levi_le_parabolic hm)
  let ρ' : Representation ℂ M (V ⧸ coinvariantsKer ρ lam) := Representation.quotient (ρ.comp M.subtype) _ fun m ↦ hD m.2
  have hρ' : ρ'.IsSmooth := Representation.IsSmooth.of_surjective (ρ := ρ.comp M.subtype) (σ := ρ')
    ⟨(coinvariantsKer ρ lam).mkQ, fun _ ↦ rfl⟩ (Submodule.mkQ_surjective _)
  have key : ∃ y, (∃ b ∈ R, b y ≠ 0) ∧
      Representation.Coinvariants.mk (ρ'.comp (U y).subtype) ((coinvariantsKer ρ lam).mkQ w) ≠ 0 := by
    refine exists_coinvariantsMk_ne_zero (K := K) (T := S) (ψ := Additive.ofMul ψ) hK hKo t
      (fun y ↦ MaximalSplitTorus.pointsHom_generic_mem_levi _ _ _) R U ⟨β χ₀, hR hχ₀ h₀, hreg _ hχ₀⟩ L
      (hψ.exists_eq_mul_mul_subgroupOf h𝒢 lam) (fun z hz ↦ ?_) (fun m ↦ ?_) (fun y N hN hNc ↦ ?_)
      (fun y z hyz g hg hgK ↦ ?_) (fun y z g hg ↦ ?_) (fun y C hC hCc ↦ ?_) ρ' hρ' (fun k hk ↦ ?_) ?_
    · -- the values of a cocharacter that pairs to zero with all weights in `R` are central
      refine ⟨Subgroup.mem_center_iff.mpr fun g ↦ Subtype.ext ?_,
        fun s ↦ hL z.toMul (fun χ hχ h ↦ hz _ (hR hχ h)) u s _ rfl⟩
      exact BialgHom.commute_pointsHom_of_mem_levi _ (levi_generic_le h𝒢 (fun χ hχ h ↦ hz _ (hR hχ h)) g.2) u
    · -- the Cartan decomposition
      obtain ⟨k, hk, y, k', hk', h⟩ :=
        T.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints_of_mem_levi h𝒢 hϖ hu m.2
      exact ⟨⟨k, hk.2⟩, hk.1, .ofMul y, ⟨k', hk'.2⟩, hk'.1, Subtype.ext h⟩
    · -- the powers of a uniformizer contract
      obtain ⟨n₀, hn₀⟩ := exists_forall_conj_mem_integralPoints hϖ hu y.toMul (hNc.image continuous_subtypeVal)
        (by rintro _ ⟨g, hg, rfl⟩; exact hN hg)
      exact ⟨n₀, fun n hn g hg ↦ hn₀ n hn _ ⟨g, hg, rfl⟩⟩
    · exact conj_mem_integralPoints h𝒢 hu (fun χ hχ h h' ↦ hyz _ (hR hχ h) h') hg g.2 hgK
    · exact Cocharacter.conj_mem_unipotent
        (Cocharacter.levi_le_parabolic (MaximalSplitTorus.pointsHom_generic_mem_levi _ _ _)) hg
    · -- compact subsets of the unipotent groups lie in compact subgroups
      obtain ⟨N, hN, hCN, hNc⟩ := exists_isCompact_subgroup y.toMul lam (hCc.image continuous_subtypeVal)
        (by rintro _ ⟨g, hg, rfl⟩; exact ⟨hC hg, g.2⟩)
      exact ⟨N.subgroupOf M, fun g hg ↦ (hN hg).1, fun g hg ↦ hCN ⟨g, hg, rfl⟩,
        hM.isClosedEmbedding_subtypeVal.isCompact_preimage hNc⟩
    · exact congrArg (coinvariantsKer ρ lam).mkQ (hw k hk)
    · exact (Submodule.Quotient.mk_eq_zero _).not.mpr hlam
  obtain ⟨y, ⟨b, hb, hby⟩, hy⟩ := key
  obtain ⟨a₀, ha₀⟩ := exists_forall_unipotent_generic_pow_mul h𝒢 lam y.toMul
  obtain ⟨a₁, ha₁⟩ := exists_forall_pairing_pow_mul lam y.toMul
  refine ⟨lam ^ max a₀ a₁ * y.toMul, fun hmem ↦ hy ?_, fun χ hχ h h' ↦ h ?_, ?_⟩
  · -- the image of `ρ u x - x` in `V_λ` lies in the span for `U(y) ∩ M`
    let pr := Representation.Coinvariants.mk (ρ'.comp (U y).subtype) ∘ₗ (coinvariantsKer ρ lam).mkQ
    refine (Submodule.span_le (p := LinearMap.ker pr)).mpr ?_ hmem
    rintro _ ⟨⟨⟨v, hv⟩, x⟩, rfl⟩
    obtain ⟨m, ⟨hm, hmM⟩, u', hu', rfl⟩ := ha₀ _ (le_max_left _ _) v hv
    have h₁ : ρ (m * u') x - x = ρ m (ρ u' x - x) + (ρ m x - x) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]; abel
    have h₂ : (coinvariantsKer ρ lam).mkQ (ρ m (ρ u' x - x)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (hD hmM (Representation.Coinvariants.sub_mem_ker
        (ρ := ρ.comp (Cocharacter.unipotent F (T.generic lam)).subtype) ⟨u', hu'⟩ x))
    refine (congrArg pr h₁).trans ?_
    rw [map_add, LinearMap.comp_apply, h₂, map_zero, zero_add]
    exact (Representation.Coinvariants.mk_eq_zero _).mpr (Representation.Coinvariants.sub_mem_ker
      (ρ := ρ'.comp (U y).subtype) ⟨⟨m, hmM⟩, hm⟩ ((coinvariantsKer ρ lam).mkQ x))
  · exact ((ha₁ _ (le_max_right _ _) χ hχ).2.mp h').1
  · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hχ, h⟩ := Finset.mem_filter.mp hχ
    have hχ' := hfin.mem_toFinset.mp hχ
    exact ⟨χ, hχ', h, fun h' ↦ hby ((ha₁ _ (le_max_right _ _) χ hχ').2.mp h').2⟩

/-- **A vector fixed by the integral points of a reductive model survives in the coinvariants of the unipotent radical
of a Borel subgroup** `P(ψ)`, for some regular cocharacter `ψ` of the split torus. -/
theorem exists_isRegularCocharacter_coinvariantsMk_ne_zero (h𝒢 : 𝒢.IsReductive) (T : MaximalSplitTorus 𝒢)
    (ρ : Representation ℂ (WithConv (H →ₐ[F] F)) V) (hρ : ρ.IsSmooth) {w : V}
    (hw : ∀ k ∈ 𝒢.integralPoints, ρ k w = w) (hw0 : w ≠ 0) :
    ∃ ψ : T.CocharacterGroup, IsRegularCocharacter 𝒢 (T.cocharacter ψ) ∧
      Representation.Coinvariants.mk (ρ.comp (Cocharacter.unipotent F (T.generic ψ)).subtype) w ≠ 0 := by
  have hfin : T.weights.Finite := Derivation.finite_nontrivialAdjointWeights T.coordinateMap
  -- induction on the number of weights that pair to zero with the cocharacter
  have key (n : ℕ) : ∀ lam : T.CocharacterGroup,
      {χ ∈ T.weights | DiagonalizableGroup.pairing χ lam = 0}.ncard ≤ n → w ∉ coinvariantsKer ρ lam →
        ∃ ψ : T.CocharacterGroup, IsRegularCocharacter 𝒢 (T.cocharacter ψ) ∧ w ∉ coinvariantsKer ρ ψ := by
    induction n with
    | zero =>
      intro lam hn hlam
      refine ⟨lam, (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦ ?_, hlam⟩
      have h₀ := (Set.ncard_eq_zero (hfin.subset (Set.sep_subset _ _))).mp (Nat.le_zero.mp hn)
      exact Set.eq_empty_iff_forall_notMem.mp h₀ χ ⟨hχ, h⟩
    | succ n ih =>
      intro lam hn hlam
      by_cases h : ∃ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam = 0
      · obtain ⟨χ₀, hχ₀, h₀⟩ := h
        obtain ⟨lam', hlam', h₁, χ, hχ, h₂, h₃⟩ := exists_notMem_coinvariantsKer h𝒢 ρ hw hlam hχ₀ h₀
        refine ih lam' (Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard ?_ ?_) hn)) hlam'
        swap
        · exact hfin.subset (Set.sep_subset _ _)
        exact ⟨fun χ' hχ' ↦ ⟨hχ'.1, by_contra fun h ↦ h₁ χ' hχ'.1 h hχ'.2⟩, fun h ↦ h₃ (h ⟨hχ, h₂⟩).2⟩
      · exact ⟨lam, (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h' ↦ h ⟨χ, hχ, h'⟩, hlam⟩
  -- the group for the trivial cocharacter is trivial
  obtain ⟨ψ, hψ, h⟩ := key _ 1 le_rfl fun hmem ↦ hw0 ((Submodule.mem_bot ℂ).mp (Submodule.span_le.mpr (by
    rintro _ ⟨⟨⟨u, hu⟩, x⟩, rfl⟩
    have hu₁ : u = 1 := Cocharacter.eq_one_of_mem_unipotent_of_mem_levi hu
      (by rw [MaximalSplitTorus.levi_generic_one]; exact Subgroup.mem_top u)
    simp [hu₁]) hmem))
  exact ⟨ψ, hψ, (Representation.Coinvariants.mk_eq_zero _).not.mpr h⟩

end Functoriality
