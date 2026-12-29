/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.UnramifiedCharacter
public import Functoriality.Weil.Character
import Functoriality.Ramification
import Functoriality.Weil.LocalRestriction

/-!
# The square root of the norm on the Weil group

Let `F` be a global function field with the field of constants `k`. The norm of an element `w` of the Weil group is
`|w| = |k| ^ deg(w)`, for the number `|k|` of constants and the degree with the value `1` at the elements that act on
the constants as the arithmetic Frobenius. This file defines the character `w ↦ |w| ^ (1/2)`, for the positive square
root. It occurs in L-homomorphisms, because the normalized principal series are defined with a square root of the
modulus character.

* `WeilGroup.sqrtNorm k F`: the character `w ↦ |w| ^ (1/2)`.
* `GeometricFrobenius.sqrtNorm_element`: its value at a geometric Frobenius element `Φ` at the place `v` is `1 / √q_v`,
  for the number `q_v` of elements of the residue field. So `|Φ| = q_v⁻¹`, and this is also the absolute value of a
  uniformizer of `F_v`.
* `IsInertiaElement.sqrtNorm_eq_one`: it is trivial on the inertia groups.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}

variable (k F) in
/-- The **square root of the norm** on the Weil group: the character `w ↦ |w| ^ (1/2)`, where `|w| = |k| ^ deg(w)`. The
degree is normalized arithmetically. So a geometric Frobenius element at `v` has the norm `q_v⁻¹`, as a uniformizer of
`F_v` has (`GeometricFrobenius.sqrtNorm_element`). -/
noncomputable def WeilGroup.sqrtNorm : WeilGroup k F →ₜ* ℂˣ :=
  WeilGroup.degreeCharacter k F (.mk0 (Real.sqrt (Nat.card k) : ℂ) (by
    have : Finite k := IsGlobalFunctionField.finite F
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))))

/-- The value of the square root of the norm at `w` is `√|k| ^ deg(w)`. -/
theorem WeilGroup.val_sqrtNorm (w : WeilGroup k F) :
    (WeilGroup.sqrtNorm k F w : ℂ) = (Real.sqrt (Nat.card k) : ℂ) ^ (WeilGroup.degree k F w).toAdd := by
  rw [sqrtNorm, degreeCharacter_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- At a geometric Frobenius element at `v` the square root of the norm is `1 / √q`, for the number `q` of elements of
the residue field at `v`. -/
theorem GeometricFrobenius.sqrtNorm_element (Φ : GeometricFrobenius v) :
    WeilGroup.sqrtNorm k F Φ.element = (sqrtResidueCard v)⁻¹ := by
  have : Finite k := IsGlobalFunctionField.finite F
  have h : Nat.card v.ResidueField = Nat.card k ^ v.degree := v.natCard_residueField
  refine Units.ext ?_
  rw [WeilGroup.val_sqrtNorm, Φ.degree_element, toAdd_ofAdd, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    val_sqrtResidueCard, h, Nat.cast_pow, ← Complex.ofReal_pow]
  congr 2
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]) |>.symm

/-- The square root of the norm is trivial on the inertia groups. -/
theorem IsInertiaElement.sqrtNorm_eq_one {w : WeilGroup k F} (hw : IsInertiaElement v w) :
    WeilGroup.sqrtNorm k F w = 1 :=
  Units.ext (by rw [WeilGroup.val_sqrtNorm, hw.degree_eq_one, toAdd_one, zpow_zero, Units.val_one])

end Functoriality
