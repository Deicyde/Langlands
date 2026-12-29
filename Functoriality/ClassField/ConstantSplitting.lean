/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.CupClass
public import Functoriality.FunctionField.Basic
import Functoriality.ClassField.Tsen
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup

/-!
# Brauer classes of characters are split by constants

Let `F` be a global function field with field of constants `k`, let `χ` be a character of its absolute Galois group and
`a ∈ Fˣ`. The Brauer class `a ∪ δχ` vanishes over an extension of `F` by finitely many constants.

* `exists_le_finiteDimensional_brBaseChange_eq_zero`: a Brauer class of a field `K` that is split by a separable
  algebraic extension `L` of `K` is split by a finite extension of `K` in `L`.
* `exists_finite_brBaseChange_cupClass_eq_zero`: the class `a ∪ δχ` is split by finitely many constants.

*Proof.* Let `κ` be the separable closure of `k` in the separable closure `Fˢ` of `F`. It is algebraically closed,
because `k` is perfect. So the compositum `L = F κ` is a function field over an algebraically closed field, and by
Tsen's theorem every element of `L` is a norm from every finite extension of `L`. By the norm criterion
(`cupClass_eq_zero_iff`) the class `a ∪ δχ` vanishes over `L`, that is, on the closed subgroup `Gal(Fˢ/L)` of the
absolute Galois group. Then it vanishes on an open subgroup that contains `Gal(Fˢ/L)`, which means over a finite
extension `E` of `F` in `L`. A primitive element of `E` lies in the extension of `F` by finitely many elements of `κ`.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory ContCohomology

namespace Functoriality

section Descent

/-- A cohomology class of degree two that vanishes on a closed subgroup of a profinite group vanishes on an open
subgroup that contains it. -/
private theorem exists_openSubgroup_le_explicitRes2_eq_zero {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {x : H2 G M} (hx : explicitRes2 G M H x = 0) :
    ∃ V : OpenSubgroup G, H ≤ V ∧ explicitRes2 G M V.toSubgroup x = 0 := by
  obtain ⟨y, rfl⟩ := (discreteH2Equiv G M).surjective x
  -- the restriction to a compact subgroup vanishes exactly if it vanishes in Mathlib's continuous cohomology
  have key (S : Subgroup G) [CompactSpace S] :
      (TauCeti.ContinuousCohomology.res S (ofDiscreteModule ℤ G M) 2).hom
        ((explicitH2IsoContinuousCohomology G M).hom y) = 0 ↔ explicitRes2 G M S (discreteH2Equiv G M y) = 0 := by
    have h := explicitIso_res2 G M S y
    rw [explicitH2IsoContinuousCohomology_hom_apply S, AddEquiv.apply_symm_apply] at h
    exact (Eq.congr_left h).trans EmbeddingLike.map_eq_zero_iff
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  obtain ⟨V, hHV, hV⟩ := TauCeti.ContinuousCohomology.exists_openSubgroup_le_res_eq_zero
    (ofDiscreteModule_isSmoothDiscrete ℤ G M) hH ((key H).2 hx)
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  exact ⟨V, hHV, (key V.toSubgroup).1 hV⟩

variable {K : Type} [Field K]

/-- A Brauer class of `K` vanishes over an extension `L` that is embedded into the separable closure by `σ` exactly if
it vanishes on the subgroup of the absolute Galois group that fixes `σ(L)`. -/
private theorem brBaseChange_eq_zero_iff_explicitRes2 {L : Type} [Field L] [Algebra K L]
    (σ : L →ₐ[K] SeparableClosure K) (x : Br K) :
    brBaseChange K L x = 0 ↔ explicitRes2 (AbsoluteGaloisGroup K) (UnitsCoeff K) σ.fieldRange.fixingSubgroup
      ((unitsRepH2Equiv K).symm x) = 0 := by
  rw [brBaseChange_eq_brRes K L σ, brRes_apply, EmbeddingLike.map_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← explicitMap2_unitsCoeffMapSymm_explicitMap2_unitsCoeffMap K L σ (explicitRes2 _ _ _ _), h, map_zero]

/-- A Brauer class of `K` that is split by a separable algebraic extension `L` of `K` is split by a finite extension of
`K` in `L`. -/
theorem exists_le_finiteDimensional_brBaseChange_eq_zero {L : IntermediateField K (SeparableClosure K)} {x : Br K}
    (hx : brBaseChange K L x = 0) : ∃ E ≤ L, FiniteDimensional K E ∧ brBaseChange K E x = 0 := by
  rw [brBaseChange_eq_zero_iff_explicitRes2 L.val] at hx
  obtain ⟨V, hLV, hV⟩ :=
    exists_openSubgroup_le_explicitRes2_eq_zero (InfiniteGalois.fixingSubgroup_isClosed L.val.fieldRange) hx
  -- `E` is the fixed field of the open subgroup `V`
  refine ⟨IntermediateField.fixedField V.toSubgroup, ?_, inferInstance, ?_⟩
  · rw [L.fieldRange_val] at hLV
    exact (IntermediateField.fixedField_antitone hLV).trans_eq (InfiniteGalois.fixedField_fixingSubgroup L)
  · rw [brBaseChange_eq_zero_iff_explicitRes2 (IntermediateField.val _), IntermediateField.fieldRange_val]
    rwa [toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := V) rfl] at hV

end Descent

/-- By Tsen's theorem, the class `a ∪ δχ` vanishes over a function field over an algebraically closed field. -/
private theorem cupClass_eq_zero_of_isAlgClosed {κ K : Type} [Field κ] [IsAlgClosed κ] [Field K] [Algebra κ K]
    (hK : IsFunctionField κ K) (χ : GaloisCharacter K) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K))))
    (a : Kˣ) : cupClass χ hχ a = 0 :=
  have := GaloisCharacter.finiteDimensional_field hχ
  (cupClass_eq_zero_iff χ hχ a).2 (exists_norm_eq_of_isAlgClosed hK _)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- **The Brauer class of a character of a global function field is split by finitely many constants.** -/
theorem exists_finite_brBaseChange_cupClass_eq_zero (χ : GaloisCharacter F)
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F)))) (a : Fˣ) :
    ∃ S : Set (SeparableClosure F), S.Finite ∧ (∀ x ∈ S, IsAlgebraic k x) ∧
      brBaseChange F (IntermediateField.adjoin F S) (cupClass χ hχ a) = 0 := by
  -- the separable closure `κ` of `k` in the separable closure of `F` is algebraically closed
  have : Finite k := IsGlobalFunctionField.finite F
  let κ := separableClosure k (SeparableClosure F)
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  have : PerfectField κ := Algebra.IsAlgebraic.perfectField k
  -- the compositum `L` of `F` and `κ` is a function field over `κ`
  let L := constantCompositum F κ (SeparableClosure F)
  let : Algebra κ L := constantCompositumAlgebra F κ (SeparableClosure F)
  have : IsScalarTower κ L (SeparableClosure F) := isScalarTower_constantCompositum F κ (SeparableClosure F)
  have : IsScalarTower k κ L := isScalarTower_base_constantCompositum k F κ (SeparableClosure F)
  have hL : IsFunctionField κ L := (IsGlobalFunctionField.isFunctionField k F).of_constantCompositum_eq_top
    ((constantCompositum_eq_top_iff F κ (SeparableClosure F) L).2 rfl)
  -- so the class vanishes over `L`, and over a finite extension `E` of `F` in `L`
  obtain ⟨E, hEL, _, hE⟩ := exists_le_finiteDimensional_brBaseChange_eq_zero (L := L)
    ((brBaseChange_cupClass IsSepClosed.lift χ hχ a).trans (cupClass_eq_zero_of_isAlgClosed hL _ _ _))
  -- a primitive element `α` of `E` lies in the extension of `F` by a finite subset `S` of `κ`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hαL : (α : SeparableClosure F) ∈ constantCompositum F κ (SeparableClosure F) := hEL α.2
  rw [constantCompositum_def] at hαL
  obtain ⟨S, hS, hαS⟩ := IntermediateField.exists_finset_of_mem_adjoin hαL
  have hES : E ≤ IntermediateField.adjoin F S := by
    rw [← IntermediateField.lift_top F E, ← hα, IntermediateField.lift_adjoin_simple]
    exact IntermediateField.adjoin_simple_le_iff.2 hαS
  refine ⟨S, S.finite_toSet, fun x hx ↦ ?_, brBaseChange_eq_zero_of_algHom (IntermediateField.inclusion hES) hE⟩
  obtain ⟨c, rfl⟩ := hS hx
  exact (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap

end Functoriality
