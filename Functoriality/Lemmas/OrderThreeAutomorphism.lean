/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# An automorphism of order three and traces in characteristic three

Let `R` be a commutative ring with an element `ζ` such that `1 + ζ + ζ² = 0`, for example a domain with a primitive
cube root of unity `ζ`, or a ring of characteristic three with `ζ = 1`. The fractional linear map
`r ↦ r / (ζ + r)` has order three, also when `3` is not invertible in `R`, and modulo `ζ - 1` it is the translation
`1 / r ↦ 1 / r + 1`. This file defines the automorphism `moebius` of the power series ring `R⟦r⟧` that it gives, and
extends it to the cubic extension

  `B = R⟦r⟧[u] / (u³ - T f u - ε T)`, where `ε ∈ R`, `f = r² + (ζ - 1) r`, `T = P⁻²`, `P = (ζ + r) (ζ² + (1 + ζ) r)`,

by `u ↦ b u` with `b = (ζ + r)² ζ⁻¹`. This is possible because `b` is a cocycle: with `σ` for `moebius` it satisfies
`b σ(b) σ²(b) = 1`. The extension is the automorphism `cubicAut` of the `R`-algebra `B`; it has order three, too.

The series `z = r³ / P` is equal to `r σ(r) σ²(r)`, so it is fixed by `σ`, and so are all power series in `z`. With
`R = ℤ₃[ζ]⟦ε⟧` this gives an action of the cyclic group of order three on a finite algebra over `ℤ₃[ζ]⟦z, ε⟧`, which is
the example at the end of Theorem 11.6. The point `r = u = ε = 0` in characteristic three is fixed
(`exists_comp_cubicAut_eq`).

The last section shows what a fixed point does to traces. Let a finite group `Γ` act on a ring `B`, and let `x` be a
ring homomorphism from `B` to a field of characteristic `p` that is invariant under an element `g` of `p`-power order.
If `g` moves all cosets of a subgroup `Γ₁`, then `x` vanishes on the sums `∑ γ • c` over `γ ∈ Γ ⧸ Γ₁`, for all `c` that
are fixed by `Γ₁`: the terms for the cosets in an orbit of `g` have the same value, and the number of these cosets is
divisible by `p`. In Theorem 11.6 the group `Γ` is cyclic of order three or the symmetric group on three letters, and
the order of `Γ₁` is one or two, so an element of order three moves all cosets (`smul_quotient_ne_self`).

## Main results

* `moebius_X_mul`, `moebius_pow_three`, `orderOf_moebius`: the automorphism of `R⟦r⟧` and its order.
* `moebius_invariantSeries`, `moebius_subst_invariantSeries`: the series `z` and all series in `z` are fixed.
* `cocycle_mul_moebius_nodeSeries`, `moebius_coeffSeries`, `cocycle_mul_mul_eq_one`: the images of `f` and `T`, and the
  cocycle `b`.
* `cubic_map_comp`: the substitution multiplies the cubic polynomial by the unit `b³`, so it preserves its ideal.
* `cubicAut_of`, `cubicAut_root`, `cubicAut_pow_three`, `orderOf_cubicAut`: the automorphism of `B` and its order.
* `map_add_add_eq_zero`, `map_sum_out_smul_eq_zero`, `sum_out_smul_ne_one`: sums of translates vanish at fixed points,
  so they are never `1`.

Used for Theorem 11.6.
-/

@[expose] public section

open PowerSeries

namespace Functoriality

namespace OrderThree

variable {R : Type*} [CommRing R] {ζ : R}

/-! ### The automorphism of the power series ring -/

/-- An element `ζ` with `1 + ζ + ζ² = 0` is a unit, with the inverse `ζ²`. -/
private theorem isUnit_of_eq_zero (hζ : 1 + ζ + ζ ^ 2 = 0) : IsUnit ζ :=
  .of_mul_eq_one (ζ ^ 2) (by linear_combination (ζ - 1) * hζ)

/-- The relation `1 + ζ + ζ² = 0` for the constant power series `ζ`. -/
private theorem one_add_C_add_C_sq (hζ : 1 + ζ + ζ ^ 2 = 0) : (1 + C ζ + C ζ ^ 2 : R⟦X⟧) = 0 := by
  rw [← map_pow, ← map_one C, ← map_add, ← map_add, hζ, map_zero]

/-- The unit `ζ + r` of `R⟦r⟧`, where `1 + ζ + ζ² = 0`. It is the quotient of `r` by its first translate. -/
noncomputable def denom (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simpa using isUnit_of_eq_zero hζ) : IsUnit (C ζ + X : R⟦X⟧)).unit

/-- The unit `ζ² + (1 + ζ) r` of `R⟦r⟧`, where `1 + ζ + ζ² = 0`. It is the quotient of `r` by its second translate. -/
noncomputable def denomSq (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simpa using isUnit_of_eq_zero hζ) :
    IsUnit (C (ζ ^ 2) + C (1 + ζ) * X : R⟦X⟧)).unit

/-- The value of the unit `denom`. -/
theorem coe_denom (hζ : 1 + ζ + ζ ^ 2 = 0) : (denom hζ : R⟦X⟧) = C ζ + X := rfl

/-- The value of the unit `denomSq`. -/
theorem coe_denomSq (hζ : 1 + ζ + ζ ^ 2 = 0) : (denomSq hζ : R⟦X⟧) = C (ζ ^ 2) + C (1 + ζ) * X := rfl

/-- The series `r / (ζ + r)` has no constant term, so it can be substituted. -/
private theorem hasSubst (hζ : 1 + ζ + ζ ^ 2 = 0) : HasSubst (X * (denom hζ)⁻¹.val) :=
  .of_constantCoeff_zero' (by simp)

/-- The endomorphism `r ↦ r / (ζ + r)` of the `R`-algebra `R⟦r⟧`. It is the map underlying `moebius`. -/
noncomputable def moebiusHom (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (a := X * (denom hζ)⁻¹.val) (by exact hasSubst hζ)

/-- The image of `r`. -/
private theorem moebiusHom_X (hζ : 1 + ζ + ζ ^ 2 = 0) : moebiusHom hζ X = X * (denom hζ)⁻¹.val :=
  substAlgHom_X (hasSubst hζ)

/-- Constants are fixed. -/
private theorem moebiusHom_C (hζ : 1 + ζ + ζ ^ 2 = 0) (a : R) : moebiusHom hζ (C a) = C a :=
  (moebiusHom hζ).commutes a

/-- The image of `r` times `ζ + r` is `r`. -/
private theorem moebiusHom_X_mul (hζ : 1 + ζ + ζ ^ 2 = 0) : moebiusHom hζ X * (C ζ + X) = X := by
  rw [moebiusHom_X, ← coe_denom hζ, Units.inv_mul_cancel_right]

/-- The image of the unit `ζ + r`. -/
private theorem map_moebiusHom_denom (hζ : 1 + ζ + ζ ^ 2 = 0) :
    Units.map (moebiusHom hζ : R⟦X⟧ →* R⟦X⟧) (denom hζ) = denomSq hζ * (denom hζ)⁻¹ := by
  rw [_root_.eq_mul_inv_iff_mul_eq]
  ext1
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, coe_denom, coe_denomSq, map_add, moebiusHom_C,
    map_pow, map_one]
  linear_combination moebiusHom_X_mul hζ

/-- The image of the unit `ζ² + (1 + ζ) r`. -/
private theorem map_moebiusHom_denomSq (hζ : 1 + ζ + ζ ^ 2 = 0) :
    Units.map (moebiusHom hζ : R⟦X⟧ →* R⟦X⟧) (denomSq hζ) = (denom hζ)⁻¹ := by
  rw [_root_.eq_inv_iff_mul_eq_one]
  ext1
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, coe_denom, coe_denomSq, map_add, moebiusHom_C,
    map_pow, map_one, map_mul, Units.val_one]
  linear_combination (1 + C ζ) * moebiusHom_X_mul hζ + (C ζ - 1 + X) * one_add_C_add_C_sq hζ

/-- The second translate of `r`. -/
private theorem moebiusHom_moebiusHom_X (hζ : 1 + ζ + ζ ^ 2 = 0) :
    moebiusHom hζ (moebiusHom hζ X) = X * (denomSq hζ)⁻¹.val := by
  have h : moebiusHom hζ (denom hζ)⁻¹.val = (denom hζ * (denomSq hζ)⁻¹).val := by
    simpa using congrArg (fun v : R⟦X⟧ˣ ↦ v⁻¹.val) (map_moebiusHom_denom hζ)
  rw [moebiusHom_X, map_mul, h, moebiusHom_X, Units.val_mul, ← mul_assoc, Units.inv_mul_cancel_right]

/-- The third translate of `r` is `r`. -/
private theorem moebiusHom_moebiusHom_moebiusHom_X (hζ : 1 + ζ + ζ ^ 2 = 0) :
    moebiusHom hζ (moebiusHom hζ (moebiusHom hζ X)) = X := by
  have h : moebiusHom hζ (denomSq hζ)⁻¹.val = denom hζ := by
    simpa using congrArg (fun v : R⟦X⟧ˣ ↦ v⁻¹.val) (map_moebiusHom_denomSq hζ)
  rw [moebiusHom_moebiusHom_X, map_mul, h, moebiusHom_X, Units.inv_mul_cancel_right]

/-- An endomorphism of the `R`-algebra `R⟦r⟧` that fixes `r` is the identity. -/
private theorem eq_id_of_apply_X {φ : R⟦X⟧ →ₐ[R] R⟦X⟧} (hφ : φ X = X) : φ = AlgHom.id R R⟦X⟧ := by
  refine AlgHom.ext fun g ↦ ?_
  have h := algHom_subst φ (HasSubst.X' : HasSubst (X : R⟦X⟧)) (hφ.symm ▸ HasSubst.X') g
  rwa [hφ, X_subst] at h

/-- The automorphism `r ↦ r / (ζ + r)` of the `R`-algebra `R⟦r⟧`, where `1 + ζ + ζ² = 0`. Its inverse is its square. -/
noncomputable def moebius (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ ≃ₐ[R] R⟦X⟧ :=
  .ofAlgHom (moebiusHom hζ) ((moebiusHom hζ).comp (moebiusHom hζ))
    (by exact eq_id_of_apply_X (moebiusHom_moebiusHom_moebiusHom_X hζ))
    (by exact eq_id_of_apply_X (moebiusHom_moebiusHom_moebiusHom_X hζ))

/-- The automorphism `moebius` maps `r` to `r / (ζ + r)`. -/
theorem moebius_X (hζ : 1 + ζ + ζ ^ 2 = 0) : moebius hζ X = X * (denom hζ)⁻¹.val :=
  moebiusHom_X hζ

/-- The automorphism `moebius` maps `r` to `r / (ζ + r)`, stated without a quotient. -/
theorem moebius_X_mul (hζ : 1 + ζ + ζ ^ 2 = 0) : moebius hζ X * (C ζ + X) = X :=
  moebiusHom_X_mul hζ

/-- The automorphism `moebius` is the substitution of `r / (ζ + r)`. -/
theorem moebius_apply (hζ : 1 + ζ + ζ ^ 2 = 0) (g : R⟦X⟧) :
    moebius hζ g = g.subst (X * (denom hζ)⁻¹.val) :=
  congrFun (coe_substAlgHom (hasSubst hζ)) g

/-- The automorphism `moebius` does not change the constant term. -/
theorem constantCoeff_moebius (hζ : 1 + ζ + ζ ^ 2 = 0) (g : R⟦X⟧) :
    constantCoeff (moebius hζ g) = constantCoeff g := by
  rw [moebius_apply, constantCoeff_subst_of_constantCoeff_zero' (by simp), Algebra.algebraMap_self, RingHom.id_apply]

/-- The square of `moebius` maps `r` to `r / (ζ² + (1 + ζ) r)`. -/
theorem moebius_moebius_X (hζ : 1 + ζ + ζ ^ 2 = 0) : moebius hζ (moebius hζ X) = X * (denomSq hζ)⁻¹.val :=
  moebiusHom_moebiusHom_X hζ

/-- Three applications of `moebius` give the identity. -/
theorem moebius_moebius_moebius (hζ : 1 + ζ + ζ ^ 2 = 0) (g : R⟦X⟧) :
    moebius hζ (moebius hζ (moebius hζ g)) = g :=
  (moebius hζ).apply_symm_apply g

/-- The third power of the automorphism `r ↦ r / (ζ + r)` is the identity. -/
theorem moebius_pow_three (hζ : 1 + ζ + ζ ^ 2 = 0) : moebius hζ ^ 3 = 1 :=
  AlgEquiv.ext (moebius_moebius_moebius hζ)

/-- The automorphism `r ↦ r / (ζ + r)` is not the identity if `R` is not zero. This includes the case `ζ = 1` in
characteristic three. -/
theorem moebius_X_ne [Nontrivial R] (hζ : 1 + ζ + ζ ^ 2 = 0) : moebius hζ X ≠ X := by
  intro h
  have h1 := moebius_X_mul hζ
  rw [h] at h1
  -- the coefficient of `r²` in `r (ζ + r) = r` is `1 = 0`
  have h2 := congrArg (coeff 2) h1
  simp [mul_add, coeff_X, ← pow_two, coeff_X_pow, mul_comm X (C ζ)] at h2

/-- The automorphism `r ↦ r / (ζ + r)` has order three. -/
theorem orderOf_moebius [Nontrivial R] (hζ : 1 + ζ + ζ ^ 2 = 0) : orderOf (moebius hζ) = 3 :=
  orderOf_eq_prime (moebius_pow_three hζ) fun h ↦ moebius_X_ne hζ (by rw [h, AlgEquiv.one_apply])

/-! ### The fixed series and the cocycle -/

/-- The image of the unit `ζ + r` is `(ζ² + (1 + ζ) r) / (ζ + r)`. -/
theorem map_moebius_denom (hζ : 1 + ζ + ζ ^ 2 = 0) :
    Units.map (moebius hζ : R⟦X⟧ →* R⟦X⟧) (denom hζ) = denomSq hζ * (denom hζ)⁻¹ :=
  map_moebiusHom_denom hζ

/-- The image of the unit `ζ² + (1 + ζ) r` is `1 / (ζ + r)`. -/
theorem map_moebius_denomSq (hζ : 1 + ζ + ζ ^ 2 = 0) :
    Units.map (moebius hζ : R⟦X⟧ →* R⟦X⟧) (denomSq hζ) = (denom hζ)⁻¹ :=
  map_moebiusHom_denomSq hζ

/-- The series `z = r³ / P` with `P = (ζ + r) (ζ² + (1 + ζ) r)`. -/
noncomputable def invariantSeries (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ :=
  X ^ 3 * (denom hζ * denomSq hζ)⁻¹.val

/-- The series `z = r³ / P` is equal to `r σ(r) σ²(r)` for the automorphism `σ = moebius`. -/
theorem invariantSeries_eq_mul (hζ : 1 + ζ + ζ ^ 2 = 0) :
    invariantSeries hζ = X * moebius hζ X * moebius hζ (moebius hζ X) := by
  rw [moebius_moebius_X, moebius_X, invariantSeries, mul_inv, Units.val_mul]
  ring

/-- The series `z = r³ / P` is fixed. -/
theorem moebius_invariantSeries (hζ : 1 + ζ + ζ ^ 2 = 0) :
    moebius hζ (invariantSeries hζ) = invariantSeries hζ := by
  rw [invariantSeries_eq_mul, map_mul, map_mul, moebius_moebius_moebius]
  ring

/-- The series `z` has no constant term. -/
theorem hasSubst_invariantSeries (hζ : 1 + ζ + ζ ^ 2 = 0) : HasSubst (invariantSeries hζ) :=
  .of_constantCoeff_zero' (by simp [invariantSeries])

/-- All power series in `z` are fixed. So `moebius` is linear over the ring `R⟦z⟧`. -/
theorem moebius_subst_invariantSeries (hζ : 1 + ζ + ζ ^ 2 = 0) (g : R⟦X⟧) :
    moebius hζ (g.subst (invariantSeries hζ)) = g.subst (invariantSeries hζ) := by
  have h := algHom_subst (moebius hζ : R⟦X⟧ →ₐ[R] R⟦X⟧) (hasSubst_invariantSeries hζ)
    (by exact (moebius_invariantSeries hζ).symm ▸ hasSubst_invariantSeries hζ) g
  exact h.trans (congrArg (subst · g) (moebius_invariantSeries hζ))

/-- The unit `a = ζ + r` satisfies `a σ(a) σ²(a) = 1` for the automorphism `σ = moebius`. -/
private theorem denom_mul_mul_eq_one (hζ : 1 + ζ + ζ ^ 2 = 0) :
    (C ζ + X) * moebius hζ (C ζ + X) * moebius hζ (moebius hζ (C ζ + X)) = 1 := by
  let σ := Units.map (moebius hζ : R⟦X⟧ →* R⟦X⟧)
  have h : denom hζ * σ (denom hζ) * σ (σ (denom hζ)) = 1 := by
    simp only [σ, map_moebius_denom, map_moebius_denomSq, map_mul, map_inv]
    rw [← mul_inv, mul_mul_inv_cancel'_right, mul_inv_cancel]
  exact congrArg Units.val h

/-- The series `f = r² + (ζ - 1) r`. -/
noncomputable def nodeSeries (ζ : R) : R⟦X⟧ := X ^ 2 + C (ζ - 1) * X

/-- The series `T = P⁻²` with `P = (ζ + r) (ζ² + (1 + ζ) r)`. -/
noncomputable def coeffSeries (hζ : 1 + ζ + ζ ^ 2 = 0) : R⟦X⟧ := (denom hζ * denomSq hζ)⁻¹.val ^ 2

/-- The series `b = (ζ + r)² / ζ`, written with `1 / ζ = ζ²`. -/
noncomputable def cocycle (ζ : R) : R⟦X⟧ := C (ζ ^ 2) * (C ζ + X) ^ 2

/-- The cocycle relation `b σ(b) σ²(b) = 1` for `b = (ζ + r)² / ζ` and the automorphism `σ = moebius`. -/
theorem cocycle_mul_mul_eq_one (hζ : 1 + ζ + ζ ^ 2 = 0) :
    cocycle ζ * moebius hζ (cocycle ζ) * moebius hζ (moebius hζ (cocycle ζ)) = 1 := by
  have hC (a : R) : moebius hζ (C a) = C a := (moebius hζ).commutes a
  have h3 : (C ζ ^ 3 : R⟦X⟧) = 1 := by linear_combination (C ζ - 1) * one_add_C_add_C_sq hζ
  have h := denom_mul_mul_eq_one hζ
  simp only [cocycle, map_mul, map_pow, hC] at h ⊢
  linear_combination (C ζ ^ 3 + 1) * h3 + C ζ ^ 6 * (congrArg (· ^ 2) h)

/-- The image of `f = r² + (ζ - 1) r` is `f / b`. -/
theorem cocycle_mul_moebius_nodeSeries (hζ : 1 + ζ + ζ ^ 2 = 0) :
    cocycle ζ * moebius hζ (nodeSeries ζ) = nodeSeries ζ := by
  have hC (a : R) : moebius hζ (C a) = C a := (moebius hζ).commutes a
  have h3 : (C ζ ^ 3 : R⟦X⟧) = 1 := by linear_combination (C ζ - 1) * one_add_C_add_C_sq hζ
  have h := moebius_X_mul hζ
  simp only [cocycle, nodeSeries, map_add, map_mul, map_pow, map_sub, map_one, hC]
  linear_combination C ζ ^ 2 * (moebius hζ X * (C ζ + X) + X + (C ζ - 1) * (C ζ + X)) * h +
    (X ^ 2 + (C ζ - 1) * X) * h3

/-- The image of `T = P⁻²` is `b³ T`. -/
theorem moebius_coeffSeries (hζ : 1 + ζ + ζ ^ 2 = 0) :
    moebius hζ (coeffSeries hζ) = cocycle ζ ^ 3 * coeffSeries hζ := by
  have h3 : (C ζ ^ 3 : R⟦X⟧) = 1 := by linear_combination (C ζ - 1) * one_add_C_add_C_sq hζ
  -- the image of `P⁻¹` is `(ζ + r)³ P⁻¹`
  have h : Units.map (moebius hζ : R⟦X⟧ →* R⟦X⟧) (denom hζ * denomSq hζ)⁻¹ =
      denom hζ ^ 3 * (denom hζ * denomSq hζ)⁻¹ := by
    rw [map_inv, map_mul, map_moebius_denom, map_moebius_denomSq, _root_.eq_mul_inv_iff_mul_eq,
      _root_.inv_mul_eq_iff_eq_mul, mul_comm (denom hζ)]
    group
  replace h : moebius hζ (denom hζ * denomSq hζ)⁻¹.val = (C ζ + X) ^ 3 * (denom hζ * denomSq hζ)⁻¹.val :=
    congrArg Units.val h
  rw [coeffSeries, cocycle, map_pow, h, map_pow]
  linear_combination (- (C ζ ^ 3 + 1) * (C ζ + X) ^ 6 * (denom hζ * denomSq hζ)⁻¹.val ^ 2) * h3

/-! ### The automorphism of the cubic extension -/

/-- The cubic polynomial `u³ - T f u - ε T` over `R⟦r⟧`. -/
noncomputable def cubic (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) : Polynomial R⟦X⟧ :=
  .X ^ 3 - .C (coeffSeries hζ * nodeSeries ζ) * .X - .C (C ε * coeffSeries hζ)

/-- The cubic polynomial is monic. -/
theorem monic_cubic (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) : (cubic hζ ε).Monic := by
  unfold cubic; monicity!

/-- The degree of the cubic polynomial is three. -/
theorem natDegree_cubic [Nontrivial R] (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) : (cubic hζ ε).natDegree = 3 := by
  unfold cubic; compute_degree!

/-- The substitution of `r / (ζ + r)` for `r` and of `b u` for `u` multiplies the cubic polynomial by the unit `b³`.
In particular it preserves the ideal that the polynomial generates. -/
theorem cubic_map_comp (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    ((cubic hζ ε).map (moebius hζ : R⟦X⟧ →+* R⟦X⟧)).comp (.C (cocycle ζ) * .X) =
      .C (cocycle ζ ^ 3) * cubic hζ ε := by
  have hC (a : R) : moebius hζ (C a) = C a := (moebius hζ).commutes a
  have hf := congrArg (Polynomial.C) (cocycle_mul_moebius_nodeSeries hζ)
  simp [cubic, moebius_coeffSeries, hC] at hf ⊢
  linear_combination (- Polynomial.C (cocycle ζ) ^ 3 * Polynomial.C (coeffSeries hζ) * Polynomial.X) * hf

/-- The endomorphism `r ↦ r / (ζ + r)`, `u ↦ b u` of the `R`-algebra `R⟦r⟧[u] / (u³ - T f u - ε T)`. It is the map
underlying `cubicAut`. -/
noncomputable def cubicHom (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    AdjoinRoot (cubic hζ ε) →ₐ[R] AdjoinRoot (cubic hζ ε) :=
  AdjoinRoot.liftAlgHom _ ((AdjoinRoot.ofAlgHom R _).comp (moebius hζ : R⟦X⟧ →ₐ[R] R⟦X⟧))
    (AdjoinRoot.of _ (cocycle ζ) * AdjoinRoot.root _) <| by
      have h := congrArg (Polynomial.eval₂ (AdjoinRoot.of (cubic hζ ε)) (AdjoinRoot.root _)) (cubic_map_comp hζ ε)
      rw [Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, mul_zero, Polynomial.eval₂_comp, Polynomial.eval₂_map,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
      exact h

/-- The endomorphism `cubicHom` on the coefficients. -/
private theorem cubicHom_of (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) (g : R⟦X⟧) :
    cubicHom hζ ε (AdjoinRoot.of _ g) = AdjoinRoot.of _ (moebius hζ g) :=
  AdjoinRoot.liftAlgHom_of ..

/-- The endomorphism `cubicHom` on the root. -/
private theorem cubicHom_root (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    cubicHom hζ ε (AdjoinRoot.root _) = AdjoinRoot.of _ (cocycle ζ) * AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root ..

/-- The third power of `cubicHom` is the identity. -/
private theorem cubicHom_comp_comp (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    (cubicHom hζ ε).comp ((cubicHom hζ ε).comp (cubicHom hζ ε)) = AlgHom.id R _ := by
  refine AdjoinRoot.algHom_ext' (AlgHom.ext fun g ↦ ?_) ?_
  · simp [cubicHom_of, moebius_moebius_moebius]
  · have h := congrArg (AdjoinRoot.of (cubic hζ ε)) (cocycle_mul_mul_eq_one hζ)
    simp only [map_mul, map_one] at h
    simp only [AlgHom.comp_apply, cubicHom_root, map_mul, cubicHom_of, AlgHom.id_apply]
    linear_combination (AdjoinRoot.root _) * h

/-- The automorphism `r ↦ r / (ζ + r)`, `u ↦ (ζ + r)² ζ⁻¹ u` of the `R`-algebra `R⟦r⟧[u] / (u³ - T f u - ε T)`, where
`f = r² + (ζ - 1) r`, `T = P⁻²` and `P = (ζ + r) (ζ² + (1 + ζ) r)`. Its inverse is its square. -/
noncomputable def cubicAut (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    AdjoinRoot (cubic hζ ε) ≃ₐ[R] AdjoinRoot (cubic hζ ε) :=
  .ofAlgHom (cubicHom hζ ε) ((cubicHom hζ ε).comp (cubicHom hζ ε))
    (by exact cubicHom_comp_comp hζ ε) (by exact cubicHom_comp_comp hζ ε)

/-- The automorphism `cubicAut` extends `moebius`. -/
@[simp]
theorem cubicAut_of (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) (g : R⟦X⟧) :
    cubicAut hζ ε (AdjoinRoot.of _ g) = AdjoinRoot.of _ (moebius hζ g) :=
  cubicHom_of hζ ε g

/-- The automorphism `cubicAut` maps `u` to `b u` with `b = (ζ + r)² / ζ`. -/
@[simp]
theorem cubicAut_root (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) :
    cubicAut hζ ε (AdjoinRoot.root _) = AdjoinRoot.of _ (cocycle ζ) * AdjoinRoot.root _ :=
  cubicHom_root hζ ε

/-- The third power of the automorphism `cubicAut` is the identity. -/
theorem cubicAut_pow_three (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) : cubicAut hζ ε ^ 3 = 1 :=
  AlgEquiv.ext fun c ↦ DFunLike.congr_fun (cubicHom_comp_comp hζ ε) c

/-- The automorphism `cubicAut` has order three. -/
theorem orderOf_cubicAut [Nontrivial R] (hζ : 1 + ζ + ζ ^ 2 = 0) (ε : R) : orderOf (cubicAut hζ ε) = 3 := by
  refine orderOf_eq_prime (cubicAut_pow_three hζ ε) fun h ↦ moebius_X_ne hζ ?_
  refine AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_cubic hζ ε)
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [natDegree_cubic]; norm_num)) ?_
  rw [← cubicAut_of, h, AlgEquiv.one_apply]

/-- The point `r = u = ε = 0` is fixed: a ring homomorphism `φ : R → k` with `φ ε = 0` extends to a ring homomorphism
from the cubic extension to `k` that maps `r` and `u` to `0` and is invariant under `cubicAut`. -/
theorem exists_comp_cubicAut_eq {k : Type*} [CommRing k] (hζ : 1 + ζ + ζ ^ 2 = 0) {ε : R} (φ : R →+* k) (hε : φ ε = 0) :
    ∃ x : AdjoinRoot (cubic hζ ε) →+* k, (∀ g, x (AdjoinRoot.of _ g) = φ (constantCoeff g)) ∧
      x (AdjoinRoot.root _) = 0 ∧ ∀ c, x (cubicAut hζ ε c) = x c := by
  let x : AdjoinRoot (cubic hζ ε) →+* k := AdjoinRoot.lift (φ.comp constantCoeff) 0 (by simp [cubic, hε])
  have hx : x.comp (cubicAut hζ ε : AdjoinRoot (cubic hζ ε) →+* AdjoinRoot (cubic hζ ε)) = x :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun g ↦ by simp [x, constantCoeff_moebius]) (by simp [x])
  exact ⟨x, fun g ↦ by simp [x], by simp [x], DFunLike.congr_fun hx⟩

end OrderThree

/-! ### Sums of translates at a fixed point -/

/-- Let `σ` be a self-map of `B`, and let `x` be an additive map from `B` to a ring of characteristic three with
`x ∘ σ = x`, for example a ring homomorphism. Then `x` vanishes on all sums `c + σ c + σ² c`. -/
theorem map_add_add_eq_zero {B k F : Type*} [Add B] [Ring k] [CharP k 3] [FunLike F B k] [AddHomClass F B k]
    (x : F) {σ : B → B} (hσ : ∀ b, x (σ b) = x b) (c : B) : x (c + σ c + σ (σ c)) = 0 := by
  have h3 : (3 : k) = 0 := mod_cast CharP.cast_eq_zero k 3
  rw [map_add, map_add, hσ, hσ, hσ, ← two_mul, ← add_one_mul, two_add_one_eq_three, h3, zero_mul]

variable {Γ B k : Type*} [Group Γ] {Γ₁ : Subgroup Γ}

/-- An element `g ≠ 1` whose order is prime to the order of the subgroup `Γ₁` has no fixed point on `Γ ⧸ Γ₁`. -/
theorem smul_quotient_ne_self {g : Γ} (hg : g ≠ 1) (hc : (orderOf g).Coprime (Nat.card Γ₁)) (q : Γ ⧸ Γ₁) :
    g • q ≠ q := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  intro h
  -- a conjugate of `g⁻¹` lies in `Γ₁`
  have h1 : MulAut.conj a⁻¹ g⁻¹ ∈ Γ₁ := by simpa [mul_assoc] using QuotientGroup.eq.mp h
  have h2 : orderOf g ∣ Nat.card Γ₁ := by
    rw [← orderOf_inv, ← MulEquiv.orderOf_eq (MulAut.conj a⁻¹)]
    exact Subgroup.orderOf_dvd_natCard Γ₁ h1
  exact hg (orderOf_eq_one_iff.mp (hc.eq_one_of_dvd h2))

/-- Let a group `Γ` act on `B`, let `Γ₁` be a subgroup of finite index, and let `g ∈ Γ` be an element of `p`-power order
that has no fixed point on `Γ ⧸ Γ₁`. Let `x` be an additive map from `B` to a ring of characteristic `p` that is
invariant under `g`. If `c` is fixed by `Γ₁`, then `x` vanishes on the sum of the translates of `c` by the cosets in
`Γ ⧸ Γ₁`. -/
theorem map_sum_out_smul_eq_zero {F : Type*} [AddCommMonoid B] [MulAction Γ B] [Fintype (Γ ⧸ Γ₁)] [NonAssocSemiring k]
    {p n : ℕ} [Fact p.Prime] [CharP k p] [FunLike F B k] [AddMonoidHomClass F B k] {g : Γ} (hg : g ^ p ^ n = 1)
    (hfree : ∀ q : Γ ⧸ Γ₁, g • q ≠ q) (x : F) (hx : ∀ b, x (g • b) = x b) {c : B} (hc : ∀ γ ∈ Γ₁, γ • c = c) :
    x (∑ q : Γ ⧸ Γ₁, q.out • c) = 0 := by
  classical
  -- the translate by a coset does not depend on the representative
  have hout (γ : Γ) : (γ : Γ ⧸ Γ₁).out • c = γ • c := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ₁ γ
    rw [hh, mul_smul, hc _ h.2]
  rw [map_sum, Equiv.Perm.sum_eq_sum_filter_apply_eq_self_of_pow_eq_one (p := p) (n := n)
    (MulAction.toPerm g : Equiv.Perm (Γ ⧸ Γ₁)), Finset.sum_eq_zero]
  · exact fun q hq ↦ absurd (Finset.mem_filter.mp hq).2 (hfree q)
  · rw [← MulAction.toPermHom_apply, ← map_pow, hg, map_one]
  · exact fun a ↦ by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, hout, hout, smul_eq_mul, mul_smul, hx]

/-- In the situation of `map_sum_out_smul_eq_zero`, let `B` be a ring and `x` a ring homomorphism to a ring `k ≠ 0`. No
sum of the translates of a `Γ₁`-invariant element by the cosets in `Γ ⧸ Γ₁` is equal to `1`. So the map `c ↦ ∑ γ • c`
from the invariants of `Γ₁` to the invariants of `Γ` is not surjective. -/
theorem sum_out_smul_ne_one [Semiring B] [MulAction Γ B] [Fintype (Γ ⧸ Γ₁)] [NonAssocSemiring k] [Nontrivial k]
    {p n : ℕ} [Fact p.Prime] [CharP k p] {g : Γ} (hg : g ^ p ^ n = 1) (hfree : ∀ q : Γ ⧸ Γ₁, g • q ≠ q)
    (x : B →+* k) (hx : ∀ b, x (g • b) = x b) {c : B} (hc : ∀ γ ∈ Γ₁, γ • c = c) :
    ∑ q : Γ ⧸ Γ₁, q.out • c ≠ 1 := by
  intro h
  have h0 := map_sum_out_smul_eq_zero hg hfree x hx hc
  rw [h, map_one] at h0
  exact one_ne_zero h0

end Functoriality
