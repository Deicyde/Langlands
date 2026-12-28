/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Points
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Rational points are discrete in the adelic points

A global function field `F` is a discrete and closed subring of its ring of adeles `𝔸`: an element of `F` that is
integral at all places is a constant, and there are only finitely many constants. For an affine algebraic group `G`
over `F` it follows that `G(F)` is a discrete and closed subgroup of `G(𝔸)`.
-/

@[expose] public section

open TauCeti Topology
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

namespace Adele

/-- Only finitely many elements of `F` are integral at all places. They are constants, that is, elements of `k`; this is
how the proof shows that there are finitely many. -/
theorem finite_setOf_forall_mem_integers :
    {x : F | ∀ v : Place k F, algebraMap F (Adele k F) x v ∈ v.completionPlace.integers}.Finite := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : IsIntegrallyClosedIn k F := IsGlobalFunctionField.isIntegrallyClosedIn k F
  refine (Set.finite_range (algebraMap k F)).subset fun x hx ↦ ?_
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral (IsAlgebraic.isIntegral (mem_algebraicClosure_iff.1
    ((Place.mem_algebraicClosure_iff_forall_mem_integers (IsGlobalFunctionField.isFunctionField k F)).2 fun v ↦ ?_)))
  have h := hx v
  rwa [algebraMap_apply, v.algebraMap_completion, Place.mem_integers_iff_ord_nonneg, Place.ord_completionEmbedding,
    ← Place.mem_integers_iff_ord_nonneg] at h

/-- The ring of adeles is not the zero ring, since a function field has places. -/
instance nontrivial : Nontrivial (Adele k F) :=
  have ⟨v⟩ := Place.nonempty (IsGlobalFunctionField.isFunctionField k F)
  (eval (k := k) (F := F) v).toRingHom.domain_nontrivial

/-- The diagonal embedding `F → 𝔸` has discrete image. -/
private theorem discreteTopology_range_algebraMap :
    DiscreteTopology (algebraMap F (Adele k F) : F →+ Adele k F).range := by
  -- the adeles that are integral at all places are an open neighbourhood of `0` with finitely many elements of `F`
  refine AddMonoidHom.discreteTopology_range_of_finite_preimage _
    ((RestrictedProduct.isOpen_forall_mem fun v ↦ v.isOpen_completionPlace_integers).mem_nhds fun v ↦ ?_)
    (finite_setOf_forall_mem_integers k F)
  exact zero_mem v.completionPlace.integers

/-- The function field is discrete in its ring of adeles. -/
theorem isDiscrete_range_algebraMap : IsDiscrete (Set.range (algebraMap F (Adele k F))) :=
  ⟨discreteTopology_range_algebraMap k F⟩

/-- The function field is closed in its ring of adeles. -/
theorem isClosed_range_algebraMap : IsClosed (Set.range (algebraMap F (Adele k F))) :=
  have := discreteTopology_range_algebraMap k F
  AddSubgroup.isClosed_of_discreteTopology (U := (algebraMap F (Adele k F) : F →+ Adele k F).range)

end Adele

namespace Points

variable {F} (G : FiniteTypeCommHopfAlgCat.{0, 0} F)

/-- The group `G(F)` is a subgroup of `G(𝔸)`. -/
theorem rational_injective : Function.Injective (rational k G) :=
  AlgHom.mapValue_injective (algebraMap F (Adele k F)).injective

/-- The group `G(F)` is discrete in `G(𝔸)`. -/
theorem isDiscrete_range_rational : IsDiscrete (Set.range (rational k G)) :=
  AlgHom.isDiscrete_range_mapValue (algebraMap F (Adele k F)).injective (Adele.isDiscrete_range_algebraMap k F)

/-- The group `G(F)` is closed in `G(𝔸)`. -/
theorem isClosed_range_rational : IsClosed (Set.range (rational k G)) :=
  AlgHom.isClosed_range_mapValue (algebraMap F (Adele k F)).injective (Adele.isClosed_range_algebraMap k F)

end Points

end Functoriality
