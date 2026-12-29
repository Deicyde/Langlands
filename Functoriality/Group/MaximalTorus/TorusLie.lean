/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# The differentials of the characters of a torus

Let `K` be a field and `M` a finitely generated torsion-free commutative group, written multiplicatively. The group
algebra `K[M]` is the coordinate ring of the split torus `T` with the character group `M`. We show in every
characteristic:

* `smooth_monoidAlgebra`: the torus `T` is smooth.
* `cotangentMap_single_ne_zero`: the differential of a character of `T` is not zero if the character is not divisible by
  the characteristic of `K`.

The Lie algebra of `T` is the dual of the cotangent space `Bialgebra.CotangentSpace K (MonoidAlgebra K M)`, and the
differential of a character `α` is the image of `α` in this cotangent space.
-/

@[expose] public section

open TauCeti
open scoped TensorProduct

namespace Functoriality

universe u

/-- A split torus is smooth. This is TauCeti's theorem `GroupScheme.algebraSmooth_monoidAlgebra`, for a character group
that is written multiplicatively. -/
theorem smooth_monoidAlgebra (K M : Type u) [Field K] [CommGroup M] [Group.FG M] [IsMulTorsionFree M] :
    Algebra.Smooth K (MonoidAlgebra K M) :=
  GroupScheme.algebraSmooth_monoidAlgebra (Additive M) K

variable {K : Type u} [Field K]

/-- The differential of a character of a torus is not zero if the character is not divisible by the characteristic of
the field. In characteristic zero this condition says that the character is not trivial. -/
theorem cotangentMap_single_ne_zero {M : Type u} [CommGroup M] [Group.FG M] [IsMulTorsionFree M] {α : M}
    (hα : ∀ x : M, α ≠ x ^ ringChar K) : Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1) ≠ 0 := by
  intro h0
  have := IsMulTorsionFree.hasUniqueRoots (M := M)
  have : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let b := Module.Free.chooseBasis ℤ (Additive M)
  -- In a basis of the character group, every coordinate of `α` is divisible by the characteristic.
  have h1 : (1 : K) ⊗ₜ[ℤ] Additive.ofMul α = 0 := by
    rw [← DiagonalizableGroup.cotangentSpaceEquiv_symm_cotangentMap_single, h0, map_zero]
  have hdvd (i) : (ringChar K : ℤ) ∣ b.repr (Additive.ofMul α) i := by
    rw [← CharP.intCast_eq_zero_iff K]
    have := congr((b.baseChange K).repr $h1 i)
    simpa using this
  choose c hc using hdvd
  refine hα (Additive.toMul (∑ i, c i • b i)) (Additive.ofMul.injective ?_)
  rw [ofMul_pow, ofMul_toMul, ← b.sum_repr (Additive.ofMul α), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hc, mul_smul, natCast_zsmul]

end Functoriality
