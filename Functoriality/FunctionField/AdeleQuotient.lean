/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Adele
import TauCeti.FieldTheory.FunctionField.Repartition.IndexOfSpecialty
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# The adeles modulo the function field are compact

Let `F` be a global function field. By Riemann's theorem there is a divisor `D` such that every adele is the sum of an
element of `F` and an adele whose poles are bounded by `D`. The adeles with poles bounded by `D` are a compact open
subgroup of `𝔸`, so the quotient `𝔸 / F` is compact.

* `exists_isCompact_isOpen_forall_exists_sub_mem`: there is a compact open subgroup `C` of `𝔸` with `𝔸 = F + C`.
* `compactSpace_quotient_range_algebraMap`: the quotient `𝔸 / F` is compact.
* `isOpen_filtration`, `isCompact_filtration`: the elements of order at least `n` in the completion at a place are a
  compact open subgroup.
-/

@[expose] public section

open TauCeti Topology
open scoped RestrictedProduct PlaceCompletionExtension

namespace Functoriality.Adele

section Filtration

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The elements of order at least `n` in the completion at `v` are a multiple of the ring of integers. -/
private theorem exists_ne_zero_filtration_eq (v : Place k F) (n : ℤ) : ∃ s : v.Completion, s ≠ 0 ∧
    (v.completionPlace.filtration n : Set v.Completion) = (s * ·) ⁻¹' v.completionPlace.integers := by
  obtain ⟨s, h0, hs⟩ := v.completionPlace.exists_ne_zero_ord_eq (-n)
  refine ⟨s, h0, Set.ext fun x ↦ ?_⟩
  simpa using (v.completionPlace.forall_mem_filtration_iff_mul_mem_iff h0 (a := n) (b := 0)).2 (by omega) x

/-- The elements of order at least `n` in the completion at `v` are an open subgroup. -/
theorem isOpen_filtration (v : Place k F) (n : ℤ) :
    IsOpen (v.completionPlace.filtration n : Set v.Completion) := by
  obtain ⟨s, -, hs⟩ := exists_ne_zero_filtration_eq v n
  exact hs ▸ v.isOpen_completionPlace_integers.preimage (continuous_const_mul s)

/-- The elements of order at least `n` in the completion at `v` are a compact subgroup. -/
theorem isCompact_filtration [IsGlobalFunctionField k F] (v : Place k F) (n : ℤ) :
    IsCompact (v.completionPlace.filtration n : Set v.Completion) := by
  obtain ⟨s, h0, hs⟩ := exists_ne_zero_filtration_eq v n
  exact hs ▸ (Homeomorph.mulLeft₀ s h0).isCompact_preimage.2 (isCompact_iff_compactSpace.2 (compactSpace_integers v))

end Filtration

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- There is a compact open subgroup `C` of the adeles with `𝔸 = F + C`. -/
theorem exists_isCompact_isOpen_forall_exists_sub_mem : ∃ C : AddSubgroup (Adele k F),
    IsCompact (C : Set (Adele k F)) ∧ IsOpen (C : Set (Adele k F)) ∧
      ∀ a : Adele k F, ∃ x : F, a - algebraMap F (Adele k F) x ∈ C := by
  -- by Riemann's theorem every repartition is the sum of a constant one and one with poles bounded by `E`
  obtain ⟨E, h0, -, hE⟩ := exists_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace
    (IsGlobalFunctionField.isFunctionField k F) (IsGlobalFunctionField.isIntegrallyClosedIn k F) 0
  -- `C` consists of the adeles with poles bounded by `E`
  let B (v : Place k F) : AddSubgroup v.Completion := (v.completionPlace.filtration (-E.coeff v)).toAddSubgroup
  let C : AddSubgroup (Adele k F) := ⨅ v, (B v).comap (RestrictedProduct.evalAddMonoidHom _ v)
  have hC : (C : Set (Adele k F)) = RestrictedProduct.box (R := Place.Completion) fun v ↦ B v := by
    ext a
    simp only [C, SetLike.mem_coe, AddSubgroup.mem_iInf, RestrictedProduct.mem_box]
    rfl
  have hB : ∀ᶠ v in Filter.cofinite, (B v : Set v.Completion) = v.completionPlace.integers := by
    filter_upwards [E.support.finite_toSet.compl_mem_cofinite] with v hv
    ext x
    have h : E.coeff v = 0 := not_not.1 (mt AlgebraicGeometry.WeilDivisor.mem_support_iff.2 hv)
    simp [B, h]
  refine ⟨C, hC ▸ RestrictedProduct.isCompact_box (fun v ↦ isCompact_filtration v _) (hB.mono fun _ h ↦ h.le),
    hC ▸ RestrictedProduct.isOpen_box (fun v ↦ isOpen_filtration v _) (hB.mono fun _ h ↦ h.ge), fun a ↦ ?_⟩
  -- `a` differs from a repartition `x` by an integral adele
  choose x hx using fun v : Place k F ↦ v.exists_sub_completionEmbedding_mem_filtration (a v) 0
  have hx' : x ∈ repartitionSpace k F := by
    refine mem_repartitionSpace_iff_integers.2 (a.eventually.mono fun v hv ↦ ?_)
    rw [← Place.mem_filtration_zero_iff, ← v.completionEmbedding_mem_filtration_iff]
    simpa using sub_mem ((Place.mem_filtration_zero_iff _).2 hv) (hx v)
  obtain ⟨f, hf⟩ := mem_adeleFiltration_sup_diagonalRepartitions_iff.1 (hE.ge hx')
  refine ⟨f, AddSubgroup.mem_iInf.2 fun v ↦ ?_⟩
  -- so the poles of `a - f = (a - x) + (x - f)` are bounded by `E`
  have h1 := v.completionPlace.filtration_antitone
    (neg_nonpos.2 (AlgebraicGeometry.WeilDivisor.coeff_le_coeff h0 v)) (hx v)
  have h2 := v.completionEmbedding_mem_filtration_iff.2 <|
    v.mem_filtration_iff.2 ((mem_adeleFiltration_iff.1 hf v).trans_eq (by rw [neg_neg]))
  have h := add_mem h1 h2
  rw [map_sub, sub_add_sub_cancel, ← v.algebraMap_completion, ← algebraMap_apply] at h
  exact h

/-- The quotient `𝔸 / F` is compact. -/
instance compactSpace_quotient_range_algebraMap :
    CompactSpace (Adele k F ⧸ (algebraMap F (Adele k F) : F →+ Adele k F).range) := by
  obtain ⟨C, hC, -, h⟩ := exists_isCompact_isOpen_forall_exists_sub_mem k F
  refine ⟨Set.eq_univ_of_forall (fun q ↦ ?_) ▸ hC.image QuotientAddGroup.continuous_mk⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨x, hx⟩ := h a
  exact ⟨_, hx, by simp⟩

end Functoriality.Adele
