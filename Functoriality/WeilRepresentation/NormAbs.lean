/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.LocalField.Haar.Module

/-!
# The absolute value of the norm and linear changes of variables

Let `L` be a finite algebra over a nonarchimedean local field `K`. The absolute value `|x|_L = |Nm x|_K` (`normAbs K x`)
is multiplicative and positive on units. If `L` is a quadratic algebra, then its value at an element `d` of `K` is
`|d|_K ^ 2` (`normAbs_algebraMap`).

The group `GL_k(L)` acts on `L^k`. For every additive Haar measure, the substitution `u ↦ a u` in an integral over `L^k`
gives the factor `|det a|_L⁻¹` (`integral_comp_mulVec`).
-/

@[expose] public section

open Matrix MeasureTheory TauCeti

namespace Functoriality

/-- The absolute value `|x|_L = |Nm x|_K` on a finite algebra `L` over a nonarchimedean local field `K`. -/
noncomputable def normAbs (K : Type*) {L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (x : L) : ℝ :=
  normalizedAbsoluteValue K (Algebra.norm K x)

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L]
  [Algebra K L]

/-- The absolute value on `L` is nonnegative. -/
theorem normAbs_nonneg (x : L) : 0 ≤ normAbs K x := NNRat.cast_nonneg _

/-- The absolute value of `1` is `1`. -/
@[simp]
theorem normAbs_one : normAbs K (1 : L) = 1 := by simp [normAbs]

/-- The absolute value on `L` is multiplicative. -/
theorem normAbs_mul (x y : L) : normAbs K (x * y) = normAbs K x * normAbs K y := by simp [normAbs]

/-- The absolute value of a unit of `L` is positive. -/
theorem normAbs_pos (x : Lˣ) : 0 < normAbs K (x : L) :=
  (normAbs_nonneg _).lt_of_ne' fun h ↦ zero_ne_one (α := ℝ) <| by
    rw [← normAbs_one (K := K) (L := L), ← x.mul_inv, normAbs_mul, h, zero_mul]

/-- The absolute value of the inverse of a unit of `L`. -/
theorem normAbs_inv (x : Lˣ) : normAbs K ((x⁻¹ : Lˣ) : L) = (normAbs K (x : L))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← normAbs_mul, x.inv_mul, normAbs_one])

/-- The conjugation of a quadratic étale algebra preserves the absolute value. -/
theorem normAbs_star [StarRing L] [IsQuadraticEtale K L] (x : L) : normAbs K (star x) = normAbs K x := by
  rw [normAbs, normAbs, IsQuadraticEtale.norm_star]

/-- If `L` is quadratic over `K`, then the absolute value on `L` of an element `d` of `K` is `|d|_K ^ 2`. -/
theorem normAbs_algebraMap [Algebra.IsQuadraticExtension K L] (d : K) :
    normAbs K (algebraMap K L d) = (normalizedAbsoluteValue K d : ℝ) ^ 2 := by
  rw [normAbs, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, map_pow, NNRat.cast_pow]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
variable (K) in
/-- The determinant over `K` of the map `u ↦ a u` on `L^ι` is the norm of `det a`. -/
theorem det_restrictScalars_mulVecLin (a : Matrix ι ι L) :
    (a.mulVecLin.restrictScalars K).det = Algebra.norm K a.det := by
  rw [LinearMap.det_restrictScalars, det_mulVecLin]

/-- **Linear changes of variables.** For every additive Haar measure on `L^ι` and every `a ∈ GL_k(L)`, the integral of
`f(a u)` is `|det a|_L⁻¹` times the integral of `f`. -/
theorem integral_comp_mulVec [Module.Finite K L] [TopologicalSpace L] [IsModuleTopology K L]
    [MeasurableSpace (ι → L)] [BorelSpace (ι → L)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (ι → L)) [μ.IsAddHaarMeasure] (a : GL ι L) (f : (ι → L) → F) :
    ∫ u, f ((a : Matrix ι ι L) *ᵥ u) ∂μ = (normAbs K (a : Matrix ι ι L).det)⁻¹ • ∫ u, f u ∂μ := by
  let e : (ι → L) ≃ₗ[K] (ι → L) := (GeneralLinearGroup.toLin a).toLinearEquiv.restrictScalars K
  have h := Measure.integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField μ e f
  rwa [show LinearMap.det (e : (ι → L) →ₗ[K] (ι → L)) = _ from det_restrictScalars_mulVecLin K _] at h

end Matrix

end Functoriality
