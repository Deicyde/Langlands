/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Global function fields

The base field of the whole project. `IsGlobalFunctionField k F` says that `F` is a function field in one variable
over the finite field `k`, and that `k` is its exact field of constants. A place of `F` is a
`TauCeti.Place k F`, that is, a closed point of the smooth projective curve with function field `F`. Its completion
`v.Completion` is a nonarchimedean local field.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

/-- `F` is a **global function field** with exact field of constants `k`: the field `k` is finite, `F` is a finite
extension of `k(x)` for some transcendental `x`, and `k` is algebraically closed in `F`. -/
class IsGlobalFunctionField (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  /-- The field of constants is finite. -/
  finite (F) : Finite k
  /-- `F` is an algebraic function field in one variable over `k`. -/
  isFunctionField (k F) : IsFunctionField k F
  /-- The constants are algebraically closed in `F`. -/
  isIntegrallyClosedIn (k F) : IsIntegrallyClosedIn k F

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The constants act on the completion through the function field. -/
instance isScalarTower_completion (v : Place k F) : IsScalarTower k F v.Completion :=
  .of_algebraMap_eq fun x ↦ by
    rw [v.algebraMap_completion]
    exact (v.completionEmbedding.commutes x).symm

variable [IsGlobalFunctionField k F]

/-- The residue field of a place of a global function field is finite. -/
instance finite_residueField (v : Place k F) : Finite v.ResidueField :=
  have : Finite k := IsGlobalFunctionField.finite F
  have := v.finiteDimensional_residueField (IsGlobalFunctionField.isFunctionField k F)
  Module.finite_of_finite k

/-- The completion of a global function field at a place is a nonarchimedean local field. -/
example (v : Place k F) : IsNonarchimedeanLocalField v.Completion := inferInstance

end Functoriality
