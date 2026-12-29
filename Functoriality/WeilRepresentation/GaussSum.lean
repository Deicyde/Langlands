/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.HermitianForm
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
public import TauCeti.RingTheory.Norm.Character
import Functoriality.WeilRepresentation.NormForm
import Functoriality.WeilRepresentation.WeilIndex
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Inv
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Norm

/-!
# Weil indices of Hermitian forms over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `L` a quadratic étale algebra over `K` with the quadratic character `η` of
`Kˣ`, which is trivial exactly on the norms from `Lˣ`, and let `ψ` be a nontrivial continuous additive character of `K`.
An invertible Hermitian matrix `T` of size `j` over `L` defines the nondegenerate quadratic form `v ↦ -v* T v` over `K`
on `L^j`. Its Weil index is

`c^{-j} η(det T)`

for a constant `c` that depends only on `L` and `ψ` (`weilIndex_neg_hermitianForm`). The constant `c` has absolute value
one, its square is `η(-1)`, and `c = 1` if `L` is not a field.

## The constant

TauCeti has the Weil index `AddChar.weilIndex` of a quadratic form in coordinates over `K`. It is the stabilized
integral of `ψ ∘ Q` for the measure that is self-dual for the polar form of `Q`, that is, the common value of the
integrals over all sufficiently large compact subgroups. The constant `c` is defined as the Weil index of the norm form
`x ↦ x * bar x` of `L` in some basis of `L` over `K` (`weilConstant`). It does not depend on the basis
(`weilConstant_eq`). The stabilized integral of `ψ(-x * bar x)` over `L` is then `c⁻¹`.

All statements follow from two facts: Hermitian matrices can be diagonalized, and the Weil index of `x ↦ t * x * bar x`
is `η(t) c` for `t ∈ Kˣ` (`weilIndex_smul_normForm`).

The definition uses the Borel measurable structure of `K` and not one from the context. The statements hold for every
choice of a Borel measurable structure. The integrals themselves are the subject of
`Functoriality.WeilRepresentation.GaussIntegral`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 168–173).
-/

@[expose] public section

open AddChar Matrix MeasureTheory Module TauCeti

namespace Functoriality

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [Fintype ι]

/-! ### The constant `c` -/

variable (L) in
/-- The constant `c` of an additive character `ψ` of `K` and a quadratic étale `K`-algebra `L`: the Weil index of the
norm form `x ↦ x * bar x`. -/
noncomputable def weilConstant (ψ : AddChar K Circle) : ℂ :=
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  ψ.weilIndex ((IsQuadraticEtale.normForm K L).comp (finBasis K L).equivFun.symm.toLinearMap)

section Basis

variable [MeasurableSpace K] [BorelSpace K] {κ : Type*} [Fintype κ] [DecidableEq κ] {ψ : AddChar K Circle}

/-- The constant `c` can be computed in every basis of `L` over `K`. -/
theorem weilConstant_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1) (b : Basis κ K L) :
    weilConstant L ψ = ψ.weilIndex ((IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap) := by
  obtain rfl : ‹MeasurableSpace K› = borel K := BorelSpace.measurable_eq
  let _ := borel K
  have : BorelSpace K := ⟨rfl⟩
  exact weilIndex_comp_equivFun_symm_eq hψ h1 (.refl _) _ b

end Basis

section Constant

variable {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
include hψ h1

/-- The constant `c` has absolute value one. -/
theorem norm_weilConstant : ‖weilConstant L ψ‖ = 1 := by
  borelize K
  rw [weilConstant_eq hψ h1 (finBasis K L)]
  exact norm_weilIndex hψ h1 ((QuadraticMap.isometryEquivOfCompLinearEquiv _ _).nondegenerate_polarBilin_iff.1
    (IsQuadraticEtale.nondegenerate_polarBilin_normForm K L))

/-- The number `η(-1) c` is the inverse of `c`: it is the Weil index of `x ↦ -x * bar x`. -/
private theorem normCharacter_mul_weilConstant :
    ((normCharacter K L (-1) : ℤˣ) : ℤ) * weilConstant L ψ = (weilConstant L ψ)⁻¹ := by
  borelize K
  have h : (((-1 : Kˣ) : K) • IsQuadraticEtale.normForm K L).comp (finBasis K L).equivFun.symm.toLinearMap =
      -(IsQuadraticEtale.normForm K L).comp (finBasis K L).equivFun.symm.toLinearMap := by
    ext v
    simp
  rw [weilConstant_eq hψ h1 (finBasis K L), ← weilIndex_smul_normForm hψ h1, h, weilIndex_neg_eq_inv hψ h1]

/-- The square of `c` is `η(-1)`. -/
theorem weilConstant_sq : weilConstant L ψ ^ 2 = ((normCharacter K L (-1) : ℤˣ) : ℤ) := by
  have h2 : weilConstant L ψ ≠ 0 := fun h ↦ by simpa [h] using norm_weilConstant (L := L) hψ h1
  have h3 : (((normCharacter K L (-1) : ℤˣ) : ℤ) : ℂ) * ((normCharacter K L (-1) : ℤˣ) : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  linear_combination ((normCharacter K L (-1) : ℤˣ) : ℤ) *
    (weilConstant L ψ * normCharacter_mul_weilConstant (L := L) hψ h1 + mul_inv_cancel₀ h2) - weilConstant L ψ ^ 2 * h3

/-- If `L` is split, then `c = 1`. -/
theorem weilConstant_eq_one_of_not_isField (hL : ¬IsField L) : weilConstant L ψ = 1 := by
  borelize K
  -- in the coordinates of `K × K` the norm form is the hyperbolic plane `(x, y) ↦ x * y`
  obtain ⟨e, he⟩ := (IsQuadraticEtale.isField_or_exists_algEquiv K L).resolve_left hL
  have h (x : L) : Algebra.norm K x = (e x).1 * (e x).2 := by
    simpa [he] using congrArg (fun y ↦ (e y).1) (IsQuadraticEtale.algebraMap_norm K x)
  rw [weilConstant_eq hψ h1 ((Basis.finTwoProd K).map e.symm.toLinearEquiv), ← weilIndex_proj_zero_one hψ h1]
  congr 1
  ext v
  simp [h, Basis.equivFun_symm_apply]

end Constant

/-! ### Hermitian matrices of any size -/

/-- The Weil index of the form `v ↦ -v* T v` is `c^{-j} η(det T)`, for an invertible Hermitian matrix `T` of size `j`
with determinant `d ∈ K`. -/
theorem weilIndex_neg_hermitianForm [MeasurableSpace K] [BorelSpace K] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) (b : Basis κ K (ι → L))
    {T : Matrix ι ι L} (hT : T.IsHermitian) {d : Kˣ} (hd : algebraMap K L d = T.det) :
    ψ.weilIndex ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap) =
      (weilConstant L ψ)⁻¹ ^ Fintype.card ι * ((normCharacter K L d : ℤˣ) : ℤ) := by
  -- the matrix `a* T a` is diagonal with entries `e i`, so the form is isometric to an orthogonal sum
  obtain ⟨a, e, ha⟩ := hT.exists_conjTranspose_mul_mul_eq_diagonal K
    ((isUnit_iff_isUnit_det _).2 (hd ▸ d.isUnit.map (algebraMap K L)))
  let E : (QuadraticMap.pi fun i ↦ ((-e i : Kˣ) : K) • IsQuadraticEtale.normForm K L).IsometryEquiv
      (-hermitianForm K T) :=
    ⟨(GeneralLinearGroup.toLin a).toLinearEquiv.restrictScalars K, fun v ↦ by
      change (-hermitianForm K T) ((a : Matrix ι ι L) *ᵥ v) = _
      rw [_root_.neg_apply, hermitianForm_mulVec, ha, hermitianForm_diagonal]
      simp⟩
  rw [← weilIndex_comp_equivFun_symm_eq hψ h1 E (finBasis K (ι → L)) b, weilIndex_pi hψ h1 _ _ (finBasis K L)]
  -- the Weil index of the summand with the coefficient `-e i` is `η(-e i) c = c⁻¹ η(e i)`
  have h (i : ι) : ((normCharacter K L (-e i) : ℤˣ) : ℤ) * weilConstant L ψ =
      (weilConstant L ψ)⁻¹ * ((normCharacter K L (e i) : ℤˣ) : ℤ) := by
    rw [← normCharacter_mul_weilConstant hψ h1, ← neg_one_mul, map_mul]
    push_cast
    ring
  simp only [weilIndex_smul_normForm hψ h1, ← weilConstant_eq hψ h1, h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  -- the product of the entries `e i` is the determinant of `T` times the norm of the determinant of `a`
  have hdet : ∏ i, e i = Algebra.normUnits K (GeneralLinearGroup.det a) * d := by
    refine Units.ext (IsQuadraticEtale.algebraMap_injective K L ?_)
    have h := congrArg det ha
    rw [det_diagonal, det_mul, det_mul, det_conjTranspose, ← hd, ← map_prod] at h
    rw [Units.coe_prod, ← h, Units.val_mul, map_mul, Algebra.coe_normUnits, IsQuadraticEtale.algebraMap_norm,
      GeneralLinearGroup.val_det_apply]
    ring
  rw [← Int.cast_prod, ← Units.coe_prod, ← map_prod, hdet, map_mul, normCharacter_normUnits, one_mul]

end Functoriality
