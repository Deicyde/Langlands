/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# The ring of adeles of a function field

`Adele k F` is the restricted product of the completions `v.Completion` over **all** places `v` of `F`, with respect
to their rings of integers. A function field has no archimedean place, so nothing is left out. It is a topological
ring and an `F`-algebra through the diagonal embedding.

`Adele.eval v` is the projection to the completion at `v`.
-/

@[expose] public section

open TauCeti
open scoped RestrictedProduct PlaceCompletionExtension

namespace Functoriality

/-- The **ring of adeles** of `F`: families `(a_v)` of elements of the completions, integral at almost all places. -/
abbrev Adele (k F : Type) [Field k] [Field F] [Algebra k F] : Type :=
  Πʳ v : Place k F, [v.Completion, v.completionPlace.integers]

namespace Adele

section Topology

variable (k F : Type) [Field k] [Field F] [Algebra k F]

/-- The rings of integers are open, so the adeles are a topological ring. -/
instance fact_isOpen_integers :
    Fact (∀ v : Place k F, IsOpen (v.completionPlace.integers : Set v.Completion)) :=
  ⟨fun v ↦ v.isOpen_completionPlace_integers⟩

example : IsTopologicalRing (Adele k F) := inferInstance

end Topology

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An element of a global function field is integral at almost all places, since it has only finitely many poles. -/
theorem eventually_mem_integers (x : F) :
    ∀ᶠ v : Place k F in Filter.cofinite, v.completionEmbedding x ∈ v.completionPlace.integers := by
  have h := Place.finite_setOf_ord_neg (IsGlobalFunctionField.isFunctionField k F) x
  refine Filter.mem_of_superset h.compl_mem_cofinite fun v hv ↦ ?_
  change v.completionEmbedding x ∈ v.completionPlace.integers
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_completionEmbedding]
  simpa using hv

/-- The **diagonal embedding** of a global function field in its adeles. -/
noncomputable def diagonal : F →+* Adele k F where
  toFun x := ⟨fun v ↦ v.completionEmbedding x, eventually_mem_integers k F x⟩
  map_one' := RestrictedProduct.ext _ _ fun v ↦ map_one v.completionEmbedding
  map_mul' x y := RestrictedProduct.ext _ _ fun v ↦ map_mul v.completionEmbedding x y
  map_zero' := RestrictedProduct.ext _ _ fun v ↦ map_zero v.completionEmbedding
  map_add' x y := RestrictedProduct.ext _ _ fun v ↦ map_add v.completionEmbedding x y

/-- The adeles are an algebra over the function field through the diagonal embedding. -/
noncomputable instance instAlgebra : Algebra F (Adele k F) := (diagonal k F).toAlgebra

variable {k F}

@[simp]
theorem algebraMap_apply (x : F) (v : Place k F) :
    algebraMap F (Adele k F) x v = algebraMap F v.Completion x :=
  (v.algebraMap_completion x).symm

/-- The projection of the adeles to the completion at the place `v`. -/
noncomputable def eval (v : Place k F) : Adele k F →ₐ[F] v.Completion where
  __ := RestrictedProduct.evalRingHom _ v
  commutes' x := algebraMap_apply x v

@[simp]
theorem eval_apply (v : Place k F) (a : Adele k F) : eval v a = a v := rfl

theorem continuous_eval (v : Place k F) : Continuous (eval (k := k) (F := F) v) :=
  RestrictedProduct.continuous_eval v

open scoped ValuativeRel in
/-- The rings of integers are compact, so the adeles are locally compact. -/
instance compactSpace_integers (v : Place k F) : CompactSpace v.completionPlace.integers := by
  have h : CompactSpace 𝒪[v.Completion] := inferInstance
  rwa [v.integer_completion_eq] at h

example : LocallyCompactSpace (Adele k F) := inferInstance

end Adele

end Functoriality
