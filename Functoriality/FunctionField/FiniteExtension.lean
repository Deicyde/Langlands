/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Finite extensions of global function fields

A finite extension `F'` of a global function field `F` is a global function field. The constants of `F'` are the
elements that are algebraic over the field `k` of constants of `F`, so they form the field `algebraicClosure k F'`.

* `isGlobalFunctionField_ratFunc`: the field `k(t)` of rational functions over a finite field `k` is a global function
  field. All others are finite extensions of such a field.
* `isGlobalFunctionField_algebraicClosure`: the statement for an arbitrary finite extension.
* For a finite extension that is a subfield of a larger field, for example of the separable closure of `F`, the
  statement is an instance.
* The scope `ConstantFieldExtension` has the instances for towers. If `F'' / F'` is an extension of fields that contain
  `k`, then `algebraicClosure k F''` is an algebra over `algebraicClosure k F'`.

*How to use this.* The statements on an extension `F' / F`, for example on the norm of ideles and on the Weil groups,
are for arbitrary fields of constants `k'` and `k`. For a finite extension `E` of `F` take `k' = algebraicClosure k E`,
always over the same field `k`. With `open scoped ConstantFieldExtension` this works also for the extension of `E` by a
larger field, so the statements on towers apply.

*Two subfields.* Let `E ≤ E'` be two subfields of the same larger field that are finite extensions of `F`. To apply a
statement on towers to them, define the structure of an algebra over `E` on `E'` by `IntermediateField.inclusion`. Then
the actions of `k`, `F` and `E` are compatible by `IsScalarTower.of_algebraMap_eq fun _ ↦ rfl`, and `E'` is finite over
`E` by `Module.Finite.right F E E'`.
-/

@[expose] public section

namespace Functoriality

/-- **The simplest example**: the field `k(t)` of rational functions over a finite field `k` is a global function
field. -/
instance isGlobalFunctionField_ratFunc (k : Type) [Field k] [Finite k] : IsGlobalFunctionField k (RatFunc k) where
  finite := inferInstance
  isFunctionField := .ratFunc k
  isIntegrallyClosedIn := inferInstance

/-- **Finite extensions**: let `F'` be a finite extension of a global function field `F`. Then `F'` is a global function
field, and its field of constants is the algebraic closure of `k` in `F'`. -/
theorem isGlobalFunctionField_algebraicClosure (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [IsGlobalFunctionField k F] :
    IsGlobalFunctionField (algebraicClosure k F') F' :=
  have hF' : TauCeti.IsFunctionField k F' := (IsGlobalFunctionField.isFunctionField k F).finite_extension
  { finite :=
      have : Finite k := IsGlobalFunctionField.finite F
      have := hF'.finiteDimensional_algebraicClosure
      Module.finite_of_finite k
    isFunctionField := hF'.algebraicClosure
    isIntegrallyClosedIn := inferInstance }

/-- A subfield `E` of a field `K` that is a finite extension of a global function field `F` is a global function
field. -/
instance {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [IsGlobalFunctionField k F] (E : IntermediateField F K) [FiniteDimensional F E] :
    IsGlobalFunctionField (algebraicClosure k E) E :=
  isGlobalFunctionField_algebraicClosure k F E

namespace ConstantFieldExtension

variable (k F' F'' : Type*) [Field k] [Field F'] [Field F''] [Algebra k F'] [Algebra k F''] [Algebra F' F'']
  [IsScalarTower k F' F'']

/-- **The constants in a tower**: in an extension `F'' / F'`, the elements of `F'` that are algebraic over `k` go to
elements of `F''` that are algebraic over `k`.

This is not a global instance, because for `F'' = F'` there is also the structure of an algebra over itself. The two are
equal, but only by unfolding the definitions. -/
scoped instance algebraAlgebraicClosure : Algebra (algebraicClosure k F') (algebraicClosure k F'') :=
  (((IsScalarTower.toAlgHom k F' F'').comp (algebraicClosure k F').val).codRestrict
    (algebraicClosure k F'').toSubalgebra
    fun x ↦ (map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom k F' F'')).2 x.2).toRingHom.toAlgebra

/-- As an element of `F''`, the image of a constant `x` of `F'` is the image of the element `x` of `F'`. -/
@[simp]
theorem coe_algebraMap_algebraicClosure (x : algebraicClosure k F') :
    (algebraMap (algebraicClosure k F') (algebraicClosure k F'') x : F'') = algebraMap F' F'' x := rfl

/-- The constants of `F'` act on `F''` through the constants of `F''`. -/
scoped instance isScalarTower_algebraicClosure :
    IsScalarTower (algebraicClosure k F') (algebraicClosure k F'') F'' := .of_algebraMap_eq fun _ ↦ rfl

end ConstantFieldExtension

end Functoriality
