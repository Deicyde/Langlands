/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global

/-!
# Existence of geometric Frobenius elements
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Every place has a geometric Frobenius element.

*Proof idea.* Choose an embedding `F̄ → F̄_v` and an element of degree `-1` of the local Weil group
(`TauCeti.ClassFieldTheory.surjective_weilDegree`). Its restriction to `F̄` acts on the algebraic closure of the
constants as the power `-deg v` of the arithmetic Frobenius, because this closure embeds in the maximal unramified
extension of `F_v`, and the residue field at `v` has degree `deg v` over the constants. So the restriction belongs to
the Weil group of `F`. -/
theorem nonempty_geometricFrobenius (v : Place k F) : Nonempty (GeometricFrobenius v) := by
  sorry

end Functoriality
