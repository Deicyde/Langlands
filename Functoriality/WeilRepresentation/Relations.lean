/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.Operators
public import Functoriality.WeilRepresentation.Schroedinger
import Functoriality.WeilRepresentation.GaussIntegral
import Functoriality.WeilRepresentation.LocalTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.LocalField.AddChar.PairingSelfDual
import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure

/-!
# Relations of the Weil operators

The operators `M(a)`, `N(B)` and `𝒲` of `Functoriality.WeilRepresentation.Operators` satisfy the same relations as the
elements `m(a)`, `n(B)` and `w₀` of the unitary group. The relations `M(a a') = M(a) M(a')` and `N(B + B') = N(B) N(B')`
are proved there. This file contains

* `M(a) N(B) = N(a^{-*} B a⁻¹) M(a)` (`leviOp_mul_unipOp`),
* `𝒲 M(a) = M(a^{-*}) 𝒲` (`weylOp_mul_leviOp`), where the restriction of `Υ` to `Kˣ` is used,
* `𝒲 N(T) 𝒲 = N(-T⁻¹) M(T) 𝒲 N(-T⁻¹)` for an invertible Hermitian matrix `T` (`weylOp_mul_unipOp_mul_weylOp`), where the
  Gauss sum of `T` is used.

Moreover, all operators preserve the inner product of `L²(L^ι)`, and each of them implements the action of its group
element `g` on the Heisenberg group: it satisfies `A ρ(h) = ρ(g h) A`, where `ρ` is the Schrödinger model for `ψ`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 219–224).
-/

@[expose] public section

open LocallyConstant Matrix MeasureTheory TauCeti

namespace Functoriality.WeilDatum

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L] [IsModuleTopology K L]
  [Fintype ι] [DecidableEq ι] (W : WeilDatum K L)

/-- The matrix `a⁻¹` is a left inverse of `a ∈ GL_k(L)`. -/
private theorem nonsing_inv_mul_coe {L ι : Type*} [CommRing L] [Fintype ι] [DecidableEq ι] (a : GL ι L) :
    (a : Matrix ι ι L)⁻¹ * (a : Matrix ι ι L) = 1 := by
  rw [← coe_units_inv, Units.inv_mul]

/-! ### Relations between the operators -/

/-- The relation `M(a) N(B) = N(a^{-*} B a⁻¹) M(a)`. -/
theorem leviOp_mul_unipOp (a : GL ι L) (B : selfAdjoint (Matrix ι ι L)) :
    W.leviOp a * W.unipOp B = W.unipOp (EvenUnitary.hermConj a B) * W.leviOp a := by
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, leviOp_apply, unipOp_apply, unipOp_apply, leviOp_apply,
    hermitianForm_mulVec, EvenUnitary.coe_hermConj, coe_units_inv]
  ring

omit [DecidableEq ι] in
/-- Fourier inversion: `F₊ F₊ Φ(u) = Φ(-u)`. -/
theorem fourierOp_fourierOp_apply (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.fourierOp (W.fourierOp Φ)).1 u = Φ.1 (-u) := by
  borelize K (ι → L)
  have hflip : (tracePairing K L ι).flip = tracePairing K L ι :=
    LinearMap.ext₂ fun u v ↦ tracePairing_comm K v u
  have hμ : W.ψ⁻¹.pairingSelfDualMeasure (tracePairing K L ι) =
      W.ψ.pairingSelfDualMeasure (tracePairing K L ι) := by
    rw [AddChar.pairingSelfDualMeasure_eq_smul_map _ _ (Module.finBasis K (ι → L)),
      AddChar.pairingSelfDualMeasure_eq_smul_map _ _ (Module.finBasis K (ι → L)), AddChar.selfDualMeasure_inv]
  have h := AddChar.fourierIntegral_flip_fourierIntegral_pairingSelfDualMeasure
    (AddChar.continuous_inv W.continuous_ψ) (inv_ne_one.2 W.ψ_ne_one) (nondegenerate_tracePairing K L ι)
    Φ.1.isLocallyConstant (mem_compactlySupported.1 Φ.2) u
  rw [hflip, hμ] at h
  rw [coe_fourierOp, coe_fourierOp]
  exact h

omit [DecidableEq ι] in
/-- The operator `𝒲` is invertible. -/
theorem isUnit_weylOp : IsUnit (W.weylOp : Module.End ℂ (TestFunction (ι → L))) := by
  have hF : IsUnit (W.fourierOp : Module.End ℂ (TestFunction (ι → L))) := by
    refine .of_pow_eq_one (n := 4) (LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_) (by norm_num)
    change (W.fourierOp (W.fourierOp (W.fourierOp (W.fourierOp Φ)))).1 u = Φ.1 u
    rw [fourierOp_fourierOp_apply, fourierOp_fourierOp_apply, neg_neg]
  have hc : weilConstant L W.ψ ≠ 0 := fun h ↦ by
    simpa [h] using norm_weilConstant (L := L) W.continuous_ψ W.ψ_ne_one
  exact hF.smul (Units.mk0 _ (pow_ne_zero _ hc))

/-- The relation `𝒲 M(a) = M(a^{-*}) 𝒲`. -/
theorem weylOp_mul_leviOp (a : GL ι L) : W.weylOp * W.leviOp a = W.leviOp (star a)⁻¹ * W.weylOp := by
  borelize K (ι → L)
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  suffices h : W.fourierOp * W.leviOp a = W.leviOp (star a)⁻¹ * W.fourierOp by
    rw [weylOp, smul_mul_assoc, h, mul_smul_comm]
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  have h0 : 0 < normAbs K (a : Matrix ι ι L).det := normAbs_pos (GeneralLinearGroup.det a)
  -- the determinant of `a^{-*}`, its absolute value, and the value of `Υ` at it
  have hdet : GeneralLinearGroup.det (star a)⁻¹ = (star (GeneralLinearGroup.det a))⁻¹ := by
    rw [map_inv]
    exact congrArg _ (Units.ext (det_conjTranspose _))
  have h1 : normAbs K (((star a)⁻¹ : GL ι L) : Matrix ι ι L).det = (normAbs K (a : Matrix ι ι L).det)⁻¹ := by
    rw [← GeneralLinearGroup.val_det_apply, hdet, normAbs_inv, Units.coe_star, normAbs_star,
      GeneralLinearGroup.val_det_apply]
  have h2 : W.Υ (GeneralLinearGroup.det (star a)⁻¹) = W.Υ (GeneralLinearGroup.det a) := by
    rw [hdet, map_inv, inv_eq_of_mul_eq_one_left (W.Υ_mul_star _)]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, fourierOp_apply, leviOp_apply, fourierOp_apply, h1, h2, inv_inv,
    Units.coe_star, star_eq_conjTranspose, Real.sqrt_inv, inv_inv, ← integral_const_mul]
  -- the change of variables `v ↦ a v`
  have h6 := integral_comp_mulVec (K := K) (W.ψ.pairingSelfDualMeasure (tracePairing K L ι)) a
    fun v ↦ (W.ψ (tracePairing K L ι u v) : ℂ) * (W.leviOp a Φ).1 v
  rw [eq_inv_smul_iff₀ h0.ne', ← integral_smul] at h6
  rw [← h6]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [leviOp_apply, coe_units_inv, mulVec_mulVec, nonsing_inv_mul_coe, one_mulVec, tracePairing_mulVec_right,
    Complex.real_smul]
  have h7 : ((normAbs K (a : Matrix ι ι L).det : ℝ) : ℂ) * ((√(normAbs K (a : Matrix ι ι L).det))⁻¹ : ℝ) =
      (√(normAbs K (a : Matrix ι ι L).det) : ℝ) := by
    rw [← Complex.ofReal_mul, ← div_eq_mul_inv, Real.div_sqrt]
  rw [← h7]
  ring

/-- The relation `𝒲 N(T) 𝒲 = N(-T⁻¹) M(T) 𝒲 N(-T⁻¹)` for an invertible Hermitian matrix `T`. -/
theorem weylOp_mul_unipOp_mul_weylOp (T : GL ι L) (hT : (T : Matrix ι ι L).IsHermitian) :
    W.weylOp * W.unipOp ⟨T, hT⟩ * W.weylOp =
      W.unipOp (-⟨(T : Matrix ι ι L)⁻¹, hT.inv⟩) * W.leviOp T * W.weylOp *
        W.unipOp (-⟨(T : Matrix ι ι L)⁻¹, hT.inv⟩) := by
  borelize K (ι → L)
  have := IsQuadraticEtale.nontrivial K L
  have := IsQuadraticEtale.isTopologicalRing K L
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  set S : selfAdjoint (Matrix ι ι L) := -⟨(T : Matrix ι ι L)⁻¹, hT.inv⟩ with hS
  set c := weilConstant L W.ψ with hc
  have hcc : c ^ Fintype.card ι * c⁻¹ ^ Fintype.card ι = 1 := by
    have h : c ≠ 0 := fun h ↦ by simpa [← hc, h] using norm_weilConstant (L := L) W.continuous_ψ W.ψ_ne_one
    rw [← mul_pow, mul_inv_cancel₀ h, one_pow]
  -- the determinant of `T` is an element `d` of `Kˣ`, and `Υ(det T) |det T|_L^{-1/2} = η(d) |d|⁻¹`
  obtain ⟨d, hd⟩ : ∃ d : Kˣ, algebraMap K L d = (T : Matrix ι ι L).det := by
    obtain ⟨d, hd⟩ := hT.exists_algebraMap_eq_det (K := K)
    have h : d ≠ 0 := by
      rintro rfl
      exact (GeneralLinearGroup.det T).ne_zero (by rw [GeneralLinearGroup.val_det_apply, ← hd, map_zero])
    exact ⟨.mk0 d h, hd⟩
  have hfactor : (W.Υ (GeneralLinearGroup.det T) : ℂ) * ((√(normAbs K (T : Matrix ι ι L).det))⁻¹ : ℝ) =
      ((normCharacter K L d : ℤˣ) : ℤ) * ((normalizedAbsoluteValue K d : ℝ) : ℂ)⁻¹ := by
    rw [show GeneralLinearGroup.det T = Units.map (algebraMap K L) d from Units.ext hd.symm, W.Υ_algebraMap, ← hd,
      normAbs_algebraMap, Real.sqrt_sq (NNRat.cast_nonneg _), Complex.ofReal_inv]
  have hN (v : ι → L) : -hermitianForm K (S : Matrix ι ι L) v = hermitianForm K (T : Matrix ι ι L)⁻¹ v := by
    rw [hS, NegMemClass.coe_neg, hermitianForm_neg, neg_apply, neg_neg]
  -- remove the constant from three of the four factors
  suffices h : c ^ Fintype.card ι • (W.fourierOp * W.unipOp ⟨T, hT⟩ * W.fourierOp) =
      W.unipOp S * W.leviOp T * W.fourierOp * W.unipOp S by
    simp only [weylOp, ← hc, smul_mul_assoc, mul_smul_comm, ← h]
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  set μ := W.ψ.pairingSelfDualMeasure (tracePairing K L ι) with hμ
  -- the Fourier transform of the translate of `Φ` by `u`
  have hF (v : ι → L) : VectorFourier.fourierIntegral W.ψ⁻¹ μ (tracePairing K L ι) (fun y ↦ Φ.1 (y - u)) v =
      W.ψ (tracePairing K L ι u v) * (W.fourierOp Φ).1 v := by
    rw [fourierOp_apply, VectorFourier.fourierIntegral, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_)) (integral_sub_right_eq_self _ u)
    simp only [AddChar.inv_apply, neg_neg, Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, tracePairing_comm K v, ← LinearMap.map_add₂,
      add_sub_cancel]
  -- the Gauss sum of `T`
  have hleft : ∫ v, (W.ψ (tracePairing K L ι u v) : ℂ) * (W.unipOp ⟨T, hT⟩ (W.fourierOp Φ)).1 v ∂μ =
      c⁻¹ ^ Fintype.card ι * ((normCharacter K L d : ℤˣ) : ℤ) * ((normalizedAbsoluteValue K d : ℝ) : ℂ)⁻¹ *
        ∫ y, (W.ψ (hermitianForm K (T : Matrix ι ι L)⁻¹ y) : ℂ) * Φ.1 (y - u) ∂μ := by
    have h := integral_addChar_neg_hermitianForm_mul_fourierIntegral (f := fun y ↦ Φ.1 (y - u)) W.continuous_ψ
      W.ψ_ne_one hT hd (Φ.1.isLocallyConstant.comp_continuous (continuous_id.sub continuous_const))
      ((mem_compactlySupported.1 Φ.2).comp_homeomorph (Homeomorph.subRight u))
    simp only [← hμ, hF] at h
    rw [hc, ← h]
    exact integral_congr_ae (.of_forall fun v ↦ mul_left_comm _ _ _)
  -- the change of variables `y ↦ y + u`
  have hright : ∫ y, (W.ψ (hermitianForm K (T : Matrix ι ι L)⁻¹ y) : ℂ) * Φ.1 (y - u) ∂μ =
      W.ψ (hermitianForm K (T : Matrix ι ι L)⁻¹ u) *
        ∫ v, (W.ψ (tracePairing K L ι ((T : Matrix ι ι L)⁻¹ *ᵥ u) v) : ℂ) * (W.unipOp S Φ).1 v ∂μ := by
    rw [← integral_const_mul, ← integral_add_right_eq_self _ u]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [add_sub_cancel_right, unipOp_apply, hN]
    rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, hermitianForm_apply_add K hT.inv, tracePairing_comm K _ v]
    refine congrArg (fun a ↦ (W.ψ a : ℂ) * Φ.1 v) ?_
    ring
  change c ^ Fintype.card ι * (W.fourierOp (W.unipOp ⟨T, hT⟩ (W.fourierOp Φ))).1 u =
    (W.unipOp S (W.leviOp T (W.fourierOp (W.unipOp S Φ)))).1 u
  rw [fourierOp_apply, unipOp_apply, leviOp_apply, fourierOp_apply, hfactor, hN, coe_units_inv, ← hμ, hleft, hright]
  linear_combination (((normCharacter K L d : ℤˣ) : ℤ) : ℂ) * ((normalizedAbsoluteValue K d : ℝ) : ℂ)⁻¹ *
    (W.ψ (hermitianForm K (T : Matrix ι ι L)⁻¹ u) * ∫ v, (W.ψ (tracePairing K L ι ((T : Matrix ι ι L)⁻¹ *ᵥ u) v) : ℂ) *
      (W.unipOp S Φ).1 v ∂μ) * hcc

/-! ### Unitarity -/

/-- The product of a complex number of absolute value one with its conjugate is `1`. -/
private theorem conj_mul_self (z : Circle) : (starRingEnd ℂ) (z : ℂ) * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]

omit [DecidableEq ι] in
/-- The Fourier transform `F₊` preserves the inner product for the self-dual measure. -/
private theorem integral_star_fourierOp_mul [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (ι → L)]
    [BorelSpace (ι → L)] (Φ Φ' : TestFunction (ι → L)) :
    ∫ u, star ((W.fourierOp Φ).1 u) * (W.fourierOp Φ').1 u ∂W.ψ.pairingSelfDualMeasure (tracePairing K L ι) =
      ∫ u, star (Φ.1 u) * Φ'.1 u ∂W.ψ.pairingSelfDualMeasure (tracePairing K L ι) := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.continuousStar K L
  have := IsQuadraticEtale.locallyCompactSpace K L
  have := IsQuadraticEtale.secondCountableTopology K L
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  set μ := W.ψ.pairingSelfDualMeasure (tracePairing K L ι) with hμ
  have hcont : Continuous fun p : (ι → L) × (ι → L) ↦ tracePairing K L ι p.1 p.2 :=
    (IsModuleTopology.continuous_of_linearMap (Algebra.trace K L)).comp
      ((continuous_star.comp continuous_fst).dotProduct continuous_snd)
  -- the conjugate of `F₊ Φ` is the inverse Fourier transform of the conjugate of `Φ`
  have h1 (u : ι → L) : star ((W.fourierOp Φ).1 u) =
      VectorFourier.fourierIntegral W.ψ μ (tracePairing K L ι) (fun v ↦ star (Φ.1 v)) u := by
    rw [fourierOp_apply, RCLike.star_def, ← integral_conj, VectorFourier.fourierIntegral]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [map_mul, Circle.smul_def, smul_eq_mul, tracePairing_comm K v u, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  -- Fourier inversion
  have h2 (u : ι → L) :
      VectorFourier.fourierIntegral W.ψ μ (tracePairing K L ι) (W.fourierOp Φ').1 u = Φ'.1 u := by
    have h := W.fourierOp_fourierOp_apply Φ' (-u)
    rw [neg_neg, coe_fourierOp] at h
    rw [← h, VectorFourier.fourierIntegral, VectorFourier.fourierIntegral]
    simp only [AddChar.inv_apply, neg_neg, map_neg]
    rfl
  have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := μ) (ν := μ) W.continuous_ψ hcont
    (f := fun v ↦ star (Φ.1 v)) (g := (W.fourierOp Φ').1)
    (Φ.1.continuous.star.integrable_of_hasCompactSupport ((mem_compactlySupported.1 Φ.2).comp_left (star_zero ℂ)))
    ((W.fourierOp Φ').1.continuous.integrable_of_hasCompactSupport (mem_compactlySupported.1 (W.fourierOp Φ').2))
  have hflip : LinearMap.flip (tracePairing K L ι) = tracePairing K L ι :=
    LinearMap.ext₂ fun u v ↦ tracePairing_comm K v u
  simp only [hflip, h2, ← h1, smul_eq_mul] at h3
  exact h3

section Unitary

variable [MeasurableSpace (ι → L)] [BorelSpace (ι → L)] (μ : Measure (ι → L)) [μ.IsAddHaarMeasure]
  (Φ Φ' : TestFunction (ι → L))

/-- The operators `M(a)` preserve the inner product of `L²(L^ι)`. -/
theorem integral_star_leviOp_mul (a : GL ι L) :
    ∫ u, star ((W.leviOp a Φ).1 u) * (W.leviOp a Φ').1 u ∂μ = ∫ u, star (Φ.1 u) * Φ'.1 u ∂μ := by
  set r := normAbs K (a : Matrix ι ι L).det with hr
  have h0 : 0 < r := normAbs_pos (GeneralLinearGroup.det a)
  have h1 : normAbs K ((a⁻¹ : GL ι L) : Matrix ι ι L).det = r⁻¹ := by
    rw [← GeneralLinearGroup.val_det_apply, map_inv, normAbs_inv, GeneralLinearGroup.val_det_apply]
  -- the integrand is `r⁻¹` times the function `star Φ * Φ'` at the point `a⁻¹ u`
  have h2 (u : ι → L) : star ((W.leviOp a Φ).1 u) * (W.leviOp a Φ').1 u = (r⁻¹ : ℝ) *
      (star (Φ.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u)) * Φ'.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u)) := by
    have h3 : (((√r)⁻¹ : ℝ) : ℂ) * ((√r)⁻¹ : ℝ) = (r⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0.le]
    rw [leviOp_apply, leviOp_apply, ← h3]
    simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
    linear_combination (((√r)⁻¹ : ℝ) : ℂ) * ((√r)⁻¹ : ℝ) *
      (starRingEnd ℂ) (Φ.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u)) * Φ'.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u) *
        conj_mul_self (W.Υ (GeneralLinearGroup.det a))
  simp_rw [h2]
  rw [integral_const_mul, integral_comp_mulVec (K := K) μ a⁻¹ (fun u ↦ star (Φ.1 u) * Φ'.1 u), h1, inv_inv,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne', Complex.ofReal_one, one_mul]

omit [DecidableEq ι] [BorelSpace (ι → L)] [μ.IsAddHaarMeasure] in
/-- The operators `N(B)` preserve the inner product of `L²(L^ι)`. -/
theorem integral_star_unipOp_mul (B : selfAdjoint (Matrix ι ι L)) :
    ∫ u, star ((W.unipOp B Φ).1 u) * (W.unipOp B Φ').1 u ∂μ = ∫ u, star (Φ.1 u) * Φ'.1 u ∂μ := by
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [unipOp_apply, star_mul', RCLike.star_def]
  linear_combination (starRingEnd ℂ) (Φ.1 u) * Φ'.1 u * conj_mul_self (W.ψ (-hermitianForm K (B : Matrix ι ι L) u))

omit [DecidableEq ι] in
/-- The operator `𝒲` preserves the inner product of `L²(L^ι)`. -/
theorem integral_star_weylOp_mul :
    ∫ u, star ((W.weylOp Φ).1 u) * (W.weylOp Φ').1 u ∂μ = ∫ u, star (Φ.1 u) * Φ'.1 u ∂μ := by
  borelize K
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.locallyCompactSpace K L
  have := IsQuadraticEtale.secondCountableTopology K L
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  set c := weilConstant L W.ψ ^ Fintype.card ι with hc
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc, norm_pow,
      norm_weilConstant W.continuous_ψ W.ψ_ne_one, one_pow, one_pow, Complex.ofReal_one]
  have h1 (u : ι → L) : star ((W.weylOp Φ).1 u) * (W.weylOp Φ').1 u =
      star ((W.fourierOp Φ).1 u) * (W.fourierOp Φ').1 u := by
    change star (c * (W.fourierOp Φ).1 u) * (c * (W.fourierOp Φ').1 u) = _
    simp only [star_mul', RCLike.star_def]
    linear_combination (starRingEnd ℂ) ((W.fourierOp Φ).1 u) * (W.fourierOp Φ').1 u * hcc
  -- an additive Haar measure is a multiple of the self-dual one
  simp_rw [h1]
  rw [Measure.isAddLeftInvariant_eq_smul μ (W.ψ.pairingSelfDualMeasure (tracePairing K L ι)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, W.integral_star_fourierOp_mul]

end Unitary

/-! ### Compatibility with the Heisenberg group -/

/-- The operator `M(a)` implements the action of `m(a)` on the Heisenberg group. -/
theorem leviOp_mul_schroedinger (a : GL ι L) (h : UnitaryHeisenberg ι L) :
    W.leviOp a * schroedinger ι L W.ψ W.isLocallyConstant_ψ h =
      schroedinger ι L W.ψ W.isLocallyConstant_ψ (EvenUnitary.levi a • h) * W.leviOp a := by
  have hx : (EvenUnitary.levi a • h).vec ∘ Sum.inl = (a : Matrix ι ι L) *ᵥ (h.vec ∘ Sum.inl) := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_levi, fromBlocks_mulVec]
    simp
  have hy : (EvenUnitary.levi a • h).vec ∘ Sum.inr = ((a : Matrix ι ι L)⁻¹)ᴴ *ᵥ (h.vec ∘ Sum.inr) := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_levi, fromBlocks_mulVec]
    simp
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  have hphase : (EvenUnitary.levi a • h).phase K u = h.phase K ((a : Matrix ι ι L)⁻¹ *ᵥ u) := by
    apply IsQuadraticEtale.algebraMap_injective K L
    rw [UnitaryHeisenberg.algebraMap_phase, UnitaryHeisenberg.algebraMap_phase, hx, hy, UnitaryHeisenberg.scalar_smul,
      star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_add, mulVec_mulVec, nonsing_inv_mul_coe,
      one_mulVec, star_mulVec, ← dotProduct_mulVec]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, leviOp_apply, schroedinger_apply, schroedinger_apply, leviOp_apply, hphase,
    hx, coe_units_inv, mulVec_add, mulVec_mulVec, nonsing_inv_mul_coe, one_mulVec]
  ring

/-- The operator `N(B)` implements the action of `n(B)` on the Heisenberg group. -/
theorem unipOp_mul_schroedinger (B : selfAdjoint (Matrix ι ι L)) (h : UnitaryHeisenberg ι L) :
    W.unipOp B * schroedinger ι L W.ψ W.isLocallyConstant_ψ h =
      schroedinger ι L W.ψ W.isLocallyConstant_ψ (EvenUnitary.unip B • h) * W.unipOp B := by
  have hx : (EvenUnitary.unip B • h).vec ∘ Sum.inl = h.vec ∘ Sum.inl := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_unip, fromBlocks_mulVec]
    simp
  have hy : (EvenUnitary.unip B • h).vec ∘ Sum.inr = (B : Matrix ι ι L) *ᵥ (h.vec ∘ Sum.inl) + h.vec ∘ Sum.inr := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_unip, fromBlocks_mulVec]
    simp
  have hB : (B : Matrix ι ι L)ᴴ = B := B.2
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  have hphase : (EvenUnitary.unip B • h).phase K u + -hermitianForm K (B : Matrix ι ι L) (u + h.vec ∘ Sum.inl) =
      -hermitianForm K (B : Matrix ι ι L) u + h.phase K u := by
    apply IsQuadraticEtale.algebraMap_injective K L
    rw [map_add (algebraMap K L), map_add (algebraMap K L), map_neg, map_neg, algebraMap_hermitianForm K hB,
      algebraMap_hermitianForm K hB, UnitaryHeisenberg.algebraMap_phase, UnitaryHeisenberg.algebraMap_phase, hx, hy,
      UnitaryHeisenberg.scalar_smul, star_add, star_mulVec, hB]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, star_add, ← dotProduct_mulVec]
    ring
  rw [mul_apply_eq_comp, mul_apply_eq_comp, unipOp_apply, schroedinger_apply, schroedinger_apply, unipOp_apply, hx,
    ← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    hphase]

/-- The operator `𝒲` implements the action of `w₀` on the Heisenberg group. -/
theorem weylOp_mul_schroedinger (h : UnitaryHeisenberg ι L) :
    W.weylOp * schroedinger ι L W.ψ W.isLocallyConstant_ψ h =
      schroedinger ι L W.ψ W.isLocallyConstant_ψ ((EvenUnitary.weyl : evenUnitaryGroup ι L) • h) * W.weylOp := by
  borelize K (ι → L)
  have := IsQuadraticEtale.isTopologicalRing K L
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  have hx : ((EvenUnitary.weyl : evenUnitaryGroup ι L) • h).vec ∘ Sum.inl = h.vec ∘ Sum.inr := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_weyl, fromBlocks_mulVec]
    simp
  have hy : ((EvenUnitary.weyl : evenUnitaryGroup ι L) • h).vec ∘ Sum.inr = -(h.vec ∘ Sum.inl) := by
    rw [UnitaryHeisenberg.vec_smul, EvenUnitary.toMatrix_weyl, fromBlocks_mulVec]
    simp [neg_mulVec]
  suffices hF : W.fourierOp * schroedinger ι L W.ψ W.isLocallyConstant_ψ h =
      schroedinger ι L W.ψ W.isLocallyConstant_ψ ((EvenUnitary.weyl : evenUnitaryGroup ι L) • h) * W.fourierOp by
    rw [weylOp, smul_mul_assoc, hF, mul_smul_comm]
  refine LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ ?_
  have hphase (v : ι → L) : tracePairing K L ι u v + h.phase K v =
      ((EvenUnitary.weyl : evenUnitaryGroup ι L) • h).phase K u +
        tracePairing K L ι (u + h.vec ∘ Sum.inr) (v + h.vec ∘ Sum.inl) := by
    apply IsQuadraticEtale.algebraMap_injective K L
    rw [map_add, map_add, algebraMap_tracePairing, algebraMap_tracePairing, UnitaryHeisenberg.algebraMap_phase,
      UnitaryHeisenberg.algebraMap_phase, hx, hy, UnitaryHeisenberg.scalar_smul]
    simp only [add_dotProduct, dotProduct_add, star_add, star_neg, neg_dotProduct, dotProduct_neg]
    ring
  rw [mul_apply_eq_comp, mul_apply_eq_comp, fourierOp_apply, schroedinger_apply, fourierOp_apply, hx,
    ← integral_const_mul]
  -- the change of variables `v ↦ v + x`
  refine Eq.trans (integral_congr_ae (.of_forall fun v ↦ ?_)) (integral_add_right_eq_self _ (h.vec ∘ Sum.inl))
  simp only [schroedinger_apply]
  rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, hphase]

end Functoriality.WeilDatum
