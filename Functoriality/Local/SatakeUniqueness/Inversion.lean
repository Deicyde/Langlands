/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Modulus
public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Group.UnipotentCompact
import Functoriality.Local.SatakeUniqueness.Contraction
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.MeasureTheory.Group.Contracting
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Counting cosets and inversion

Let `P` be a parabolic subgroup of an algebraic group `G` over a nonarchimedean local field `F`, with the unipotent
group `N`, and let `K` be a compact open subgroup of `G(F)`. For `g ∈ G(F)` and `p ∈ P(F)` the number
`cosetCount K N(F) g p` counts the cosets `x K ⊆ K g K` with a representative `x ∈ p N(F)`.

* `cosetCount_inv_inv`: the number for `g⁻¹` and `p⁻¹` is the number for `g` and `p`, multiplied by the value of the
  modulus character of `P(F)` at `p`.
* `ParabolicSubgroup.eventually_forall_pow_conj_mem`: conjugation with high powers of `l(ϖ)`, where `l` is the
  cocharacter of `P` and `ϖ` is a uniformizer, contracts `N(F)`, uniformly on compact sets.

Both are used in `Functoriality.Local.SatakeUniqueness.Wall` in order to compare the Satake transforms for two Borel
subgroups. The conjugation with an element of the torus can contract the unipotent group on one side of a wall and
expand the one on the other side. With the first statement one can pass to the inverse element, so that it is sufficient
to understand contractions.

## The proof

Let `V = N(F) ∩ K`. The number `cosetCount K N(F) g p` is the number of the cosets of `V` in the set `E` of all
`v ∈ N(F)` with `p v ∈ K g K`, that is, the quotient of the Haar measures of `E` and of `V`. The set for `g⁻¹` and `p⁻¹`
consists of the inverses of the elements of `p E p⁻¹`. Inversion preserves the Haar measure of `N(F)`, because this
group is unimodular, and the conjugation with `p` multiplies it by the value of the modulus character.
-/

@[expose] public section

open Filter MeasureTheory Measure TauCeti Topology ValuativeRel
open scoped ENNReal NNReal Pointwise TauCeti.PointTopology

namespace Functoriality

/-- The measure of a finite union of cosets of a measurable subgroup `V`. -/
private theorem measure_preimage_mk {N : Type*} [Group N] [MeasurableSpace N] [MeasurableMul N] (μ : Measure N)
    [μ.IsMulLeftInvariant] {V : Subgroup N} (hV : MeasurableSet (V : Set N)) {S : Set (N ⧸ V)} (hS : S.Finite) :
    μ (((↑) : N → N ⧸ V) ⁻¹' S) = S.ncard * μ V := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert q S hq hS ih =>
    have h : ((↑) : N → N ⧸ V) ⁻¹' {q} = (fun x ↦ q.out⁻¹ * x) ⁻¹' V := by
      ext x
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
      exact QuotientGroup.eq
    rw [Set.insert_eq, Set.preimage_union, measure_union', ih, h, measure_preimage_mul, ← Set.insert_eq,
      Set.ncard_insert_of_notMem hq hS, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · exact Disjoint.preimage _ (Set.disjoint_singleton_left.mpr hq)
    · rw [h]
      exact measurable_const_mul _ hV

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-- **Conjugation with high powers of the value at a uniformizer of the cocharacter of `P` contracts `N(F)`**, uniformly
on compact sets. -/
theorem ParabolicSubgroup.eventually_forall_pow_conj_mem {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ)
    {V : Set (Points G F)} (hV : V ∈ 𝓝 1) {S : Set (Points G F)} (hS : IsCompact S)
    (hS' : S ⊆ P.unipotentPoints F) : ∀ᶠ j : ℕ in atTop, ∀ n ∈ S,
      Cocharacter.pointsHom F P.cocharacter u ^ j * n * (Cocharacter.pointsHom F P.cocharacter u ^ j)⁻¹ ∈ V := by
  have h₁ : Tendsto (fun j : ℕ ↦ u ^ j) atTop (comap Units.val (𝓝 0)) := by
    simpa [tendsto_comap_iff, Function.comp_def, hu, IsTopologicallyNilpotent] using hϖ.isTopologicallyNilpotent_coe
  have h₂ : IsCompact (((↑) : P.unipotentPoints F → Points G F) ⁻¹' S) :=
    (P.isClosed_unipotentPoints F).isClosedEmbedding_subtypeVal.isCompact_preimage hS
  filter_upwards [h₁.eventually (P.eventually_forall_conj_mem hV h₂)] with j hj n hn
  rw [← map_pow]
  exact hj ⟨n, hS' hn⟩ hn

/-- The group `N(F)` of a parabolic subgroup is unimodular, because a cocharacter contracts it. -/
private theorem isMulRightInvariant_unipotentPoints [MeasurableSpace (P.unipotentPoints F)]
    [BorelSpace (P.unipotentPoints F)] (μ : Measure (P.unipotentPoints F)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let u : Fˣ := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)
  let l : P.points F := ⟨Cocharacter.pointsHom F P.cocharacter u,
    P.leviPoints_le_points F (Cocharacter.pointsHom_mem_levi u)⟩
  refine isMulRightInvariant_of_tendsto_iterate_symm (D := (P.conjUnipotentPoints F l).symm) μ fun v ↦ ?_
  have h₁ (n : ℕ) : (P.conjUnipotentPoints F l)^[n] v = P.conjUnipotentPoints F (l ^ n) v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', map_mul]
      rfl
  refine tendsto_subtype_rng.mpr fun V hV ↦ ?_
  refine mem_map.mpr ?_
  filter_upwards [P.eventually_forall_pow_conj_mem hϖ (u := u) rfl hV isCompact_singleton
    (Set.singleton_subset_iff.mpr v.2)] with n hn
  rw [ContinuousMulEquiv.symm_symm, Set.mem_preimage, h₁, P.coe_conjUnipotentPoints_apply, Subgroup.coe_pow]
  exact hn v rfl

/-- **Counting cosets and inversion.** Let `P` be a parabolic subgroup of an algebraic group `G` over a local field `F`,
with the unipotent group `N`, and let `K` be a compact open subgroup of `G(F)`. For `p ∈ P(F)`, the number of the cosets
`x K` in the double coset of `g⁻¹` with a representative `x ∈ p⁻¹ N(F)` is the number of the cosets in the double coset
of `g` with a representative in `p N(F)`, multiplied by the value of the modulus character of `P` at `p`. -/
theorem cosetCount_inv_inv {K : Subgroup (Points G F)} (hK : IsCompact (K : Set (Points G F)))
    (hK' : IsOpen (K : Set (Points G F))) (g : Points G F) (p : P.points F) :
    (cosetCount K (P.unipotentPoints F) g⁻¹ (p : Points G F)⁻¹ : ℝ) =
      P.modulus F p * cosetCount K (P.unipotentPoints F) g p := by
  let _ : MeasurableSpace (P.unipotentPoints F) := borel _
  have : BorelSpace (P.unipotentPoints F) := ⟨rfl⟩
  let μ : Measure (P.unipotentPoints F) := haar
  have : μ.IsMulRightInvariant := isMulRightInvariant_unipotentPoints P μ
  -- the subgroup `V = N(F) ∩ K` is compact and open in `N(F)`
  let V : Subgroup (P.unipotentPoints F) := K.subgroupOf (P.unipotentPoints F)
  have hV : IsOpen (V : Set (P.unipotentPoints F)) := hK'.preimage continuous_subtypeVal
  have hV' : IsCompact (V : Set (P.unipotentPoints F)) :=
    (P.isClosed_unipotentPoints F).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  -- the two sets of elements of `N(F)` and the cosets of `V` in them
  let E (g t : Points G F) : Set (P.unipotentPoints F) := {v | t * v ∈ DoubleCoset.doubleCoset g K K}
  have hE (g t : Points G F) : ((↑) : _ → P.unipotentPoints F ⧸ V) ⁻¹' (((↑) : _ → P.unipotentPoints F ⧸ V) '' E g t) =
      E g t := preimage_image_subgroup_doubleCoset g t
  have hcount (g t : Points G F) : cosetCount K (P.unipotentPoints F) g t =
    (((↑) : _ → P.unipotentPoints F ⧸ V) '' E g t).ncard := cosetCount_eq_ncard g t
  have hfin (g t : Points G F) : (((↑) : _ → P.unipotentPoints F ⧸ V) '' E g t).Finite :=
    finite_image_subgroup_doubleCoset (finite_image_doubleCoset hK hK' g) t
  -- the first set consists of the inverses of the conjugates by `p` of the elements of the second set
  have h₁ : (E g⁻¹ (p : Points G F)⁻¹)⁻¹ = P.conjUnipotentPoints F p '' E g p := by
    ext v
    obtain ⟨w, rfl⟩ := (P.conjUnipotentPoints F p).surjective v
    rw [Set.mem_inv, (P.conjUnipotentPoints F p).injective.mem_set_image]
    change (p : Points G F)⁻¹ * (P.conjUnipotentPoints F p w : Points G F)⁻¹ ∈ DoubleCoset.doubleCoset g⁻¹ K K ↔
      (p : Points G F) * w ∈ DoubleCoset.doubleCoset g K K
    rw [← DoubleCoset.inv_mem_doubleCoset_inv_iff (x := (p : Points G F) * w), P.coe_conjUnipotentPoints_apply]
    simp [mul_assoc]
  have h₂ := measure_preimage_mk μ.inv hV.measurableSet (hfin g⁻¹ (p : Points G F)⁻¹)
  have h₃ := measure_preimage_mk μ hV.measurableSet (hfin g p)
  rw [hE, ← hcount, Measure.inv_apply] at h₂
  rw [hE, ← hcount] at h₃
  rw [h₁, P.measure_image_conjUnipotentPoints, h₃, Measure.inv_apply, inv_coe_set] at h₂
  have h₄ : (μ V).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hV.measure_pos μ ⟨1, V.one_mem⟩).ne' hV'.measure_lt_top.ne).ne'
  have h₅ := congrArg ENNReal.toReal h₂
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast] at h₅
  exact mul_right_cancel₀ h₄ (by rw [← h₅, mul_assoc])

end Functoriality
