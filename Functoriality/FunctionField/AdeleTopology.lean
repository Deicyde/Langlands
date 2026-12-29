/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Adele
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.RestrictedProduct.SecondCountable
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Two facts on the topology of the adeles

* A global function field has only finitely many places of a given degree, so it has countably many places
  (`countable_place`), and its ring of adeles is second countable (`Adele.secondCountableTopology`).
* In a field that is not discrete, and in the ring of adeles, `0` is a limit of units
  (`neBot_nhdsWithin_isUnit`, `Adele.neBot_nhdsWithin_isUnit`). For the adeles, note that the units are not dense.

The second fact is what makes the contraction argument for a cocharacter `λ` work: `λ(t)` for units `t` near `0`
contracts the unipotent radical of the parabolic subgroup of `λ` (`Functoriality/Group/Modulus.lean`).
-/

@[expose] public section

open Filter TauCeti Topology
open scoped PlaceCompletionExtension RestrictedProduct

namespace Functoriality

/-- In a field that is not discrete, `0` is a limit of units. -/
instance neBot_nhdsWithin_isUnit {K : Type*} [Field K] [TopologicalSpace K] [h : (𝓝[≠] (0 : K)).NeBot] :
    (𝓝[{a : K | IsUnit a}] 0).NeBot := by
  rwa [show {a : K | IsUnit a} = {0}ᶜ from Set.ext fun a ↦ isUnit_iff_ne_zero]

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- A global function field has countably many places. -/
instance countable_place : Countable (Place k F) := by
  have := IsGlobalFunctionField.finite (k := k) F
  have h : (Set.univ : Set (Place k F)) = ⋃ r : ℕ, {v | v.degree ≤ r} := by
    ext v
    simpa using ⟨v.degree, le_rfl⟩
  exact Set.countable_univ_iff.1 (h ▸ Set.countable_iUnion fun r ↦
    (Place.finite_setOf_degree_le (IsGlobalFunctionField.isFunctionField k F) r).countable)

/-- The completion of a global function field at a place is second countable. -/
instance secondCountableTopology_completion (v : Place k F) : SecondCountableTopology v.Completion :=
  inferInstance

/-- The ring of adeles is second countable. -/
instance Adele.secondCountableTopology : SecondCountableTopology (Adele k F) :=
  inferInstance

/-- In the ring of adeles, `0` is a limit of units. -/
instance Adele.neBot_nhdsWithin_isUnit : (𝓝[{a : Adele k F | IsUnit a}] 0).NeBot := by
  classical
  refine neBot_iff.2 fun h ↦ ?_
  obtain ⟨t, ht, ht'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h ▸ mem_bot : ∅ ∈ 𝓝[{a : Adele k F | IsUnit a}] 0)
  -- a neighbourhood of `0` contains a box in the product of the rings of integers
  let O (v : Place k F) := v.completionPlace.integers
  let s : (∀ v, O v) → Adele k F := RestrictedProduct.structureMap _ _ _
  have h₀ : s ⁻¹' t ∈ 𝓝 (0 : ∀ v, O v) :=
    RestrictedProduct.isEmbedding_structureMap.continuous.continuousAt.preimage_mem_nhds ht
  rw [nhds_pi, mem_pi'] at h₀
  obtain ⟨S, U, hU, hUt⟩ := h₀
  have hx (v : Place k F) : ∃ x : O v, (x : v.Completion) ≠ 0 ∧ x ∈ U v := by
    have h₁ : ((↑) : O v → v.Completion) '' U v ∈ 𝓝 (0 : v.Completion) :=
      (v.isOpen_completionPlace_integers.isOpenEmbedding_subtypeVal.image_mem_nhds (x := 0)).2 (hU v)
    obtain ⟨_, ⟨x, hx, rfl⟩, hx₀⟩ := (inferInstance : (𝓝[≠] (0 : v.Completion)).NeBot).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds h₁) self_mem_nhdsWithin)
    exact ⟨x, hx₀, hx⟩
  choose x hx₀ hxU using hx
  -- the idele in this box with entries `x v` for `v ∈ S` and `1` elsewhere
  let y (v : Place k F) : O v := if v ∈ S then x v else 1
  have hy₀ (v : Place k F) : (y v : v.Completion) ≠ 0 := by
    by_cases hv : v ∈ S <;> simp [y, hv, hx₀]
  have hy : ∀ᶠ v in cofinite, (y v : v.Completion)⁻¹ ∈ O v := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    simp [y, show v ∉ S from hv]
  refine ht' ⟨show s y ∈ t from hUt fun v hv ↦ ?_, IsUnit.of_mul_eq_one ⟨fun v ↦ (y v : v.Completion)⁻¹, hy⟩ ?_⟩
  · simpa [y, show v ∈ S from hv] using hxU v
  · exact RestrictedProduct.ext _ _ fun v ↦ mul_inv_cancel₀ (hy₀ v)

end Functoriality
