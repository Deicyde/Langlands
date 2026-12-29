/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.GaussSum
public import TauCeti.NumberTheory.LocalField.AddChar.PairingSelfDual
import Functoriality.WeilRepresentation.NormAbs
import TauCeti.LinearAlgebra.BilinearForm.Dual.Coordinates
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Distribution
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Gauss sums of Hermitian forms over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `L` a quadratic étale algebra over `K` with the quadratic character `η`, and
`ψ` a nontrivial continuous additive character of `K`. For an invertible Hermitian matrix `T` of size `j` over `L`, the
function `v ↦ ψ(-v* T v)` on `L^j` has a stabilized integral: its integrals over all sufficiently large compact
subgroups agree. The value is `c^{-j} η(det T) |det T|⁻¹` with the constant `c = weilConstant L ψ`
(`exists_setIntegral_addChar_neg_hermitianForm`). The measure is the one that is self-dual for the pairing
`ψ(Tr(u* v))`.

For the operators of the Weil representation one needs `ψ(-v* T v)` as a distribution on test functions:
`integral_addChar_neg_hermitianForm_mul_fourierIntegral` gives its Fourier transform.

Both statements are the translation of results of TauCeti about the Weil index from coordinates over `K` to `L^j`. In
the coordinates of a basis of `L^j` over `K` for which the trace pairing `Tr(u* v)` has the Gram matrix `G`, the
self-dual measure is `|det G|^{1/2}` times the product of the self-dual measures of `K`, and the polar form of
`v ↦ -v* T v` has a Gram matrix `A` with `|det A| = |det G| |det T|²`. This is the origin of the factor `|det T|⁻¹`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 219–224).
-/

@[expose] public section

open AddChar Matrix MeasureTheory Module TauCeti

namespace Functoriality

/-! ### The form `v ↦ -v* T v` in coordinates -/

section Coordinates

variable {K L ι κ : Type*} [Field K] [Fintype κ]

/-- An integral for the self-dual measure of a pairing `B`, in the coordinates of a basis `b`. -/
private theorem setIntegral_pairingSelfDualMeasure [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V]
    [IsModuleTopology K V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional K V] [DecidableEq κ]
    (ψ : AddChar K Circle) (B : LinearMap.BilinForm K V) (b : Basis κ K V) (s : Set V) (f : V → ℂ) :
    ∫ v in s, f v ∂ψ.pairingSelfDualMeasure B = (√(normalizedAbsoluteValue K (B.toMatrix b).det : ℝ) : ℝ) *
      ∫ t in b.equivFun.symm ⁻¹' s, f (b.equivFun.symm t) ∂Measure.pi fun _ ↦ ψ.selfDualMeasure := by
  have he : MeasurableEmbedding (b.equivFun.symm : (κ → K) → V) := by
    convert (TauCeti.ModuleTopology.equivFunHomeomorph b).symm.measurableEmbedding using 1
    exact (funext (TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply b)).symm
  rw [pairingSelfDualMeasure_eq_smul_map ψ B b, Measure.restrict_smul, integral_smul_measure, he.setIntegral_map,
    ENNReal.coe_toReal, Complex.real_smul, Real.coe_sqrt]
  rfl

variable [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [Fintype ι] (b : Basis κ K (ι → L))

/-- The polar form of `v ↦ -v* T v` in the coordinates of a basis. -/
private theorem polarBilin_neg_hermitianForm_apply {T : Matrix ι ι L} (hT : T.IsHermitian) (x y : κ → K) :
    QuadraticMap.polarBilin ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap) x y =
      -tracePairing K L ι (b.equivFun.symm x) (T *ᵥ b.equivFun.symm y) := by
  rw [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, QuadraticMap.polarBilin_apply_apply, FunLike.coe_neg,
    QuadraticMap.polar_neg, polar_hermitianForm K hT]
  rfl

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The square root of the absolute value of the Gram determinant of the trace pairing is positive. -/
private theorem sqrt_det_tracePairing_pos :
    0 < √(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix b (tracePairing K L ι)).det : ℝ) :=
  Real.sqrt_pos.2 (NNRat.cast_pos.2 ((normalizedAbsoluteValue K).pos
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 (nondegenerate_tracePairing K L ι))))

variable {T : Matrix ι ι L} (hT : T.IsHermitian) {d : Kˣ} (hd : algebraMap K L d = T.det)
include hT hd

/-- Let `A` and `G` be the Gram matrices of the polar form of `v ↦ -v* T v` and of the trace pairing in a basis `b`, and
let `d = det T`. Then `|det A| = |det G| |d|²`. The statement is about the square roots of these numbers. -/
private theorem sqrt_det_polarBilin_neg_hermitianForm :
    √(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin
        ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap))).det : ℝ) =
      √(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix b (tracePairing K L ι)).det : ℝ) *
        normalizedAbsoluteValue K d := by
  have h : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin
      ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap)) =
        -(LinearMap.BilinForm.toMatrix b (tracePairing K L ι) *
          LinearMap.toMatrix b b (T.mulVecLin.restrictScalars K)) := by
    rw [← LinearMap.BilinForm.toMatrix_compRight]
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply, polarBilin_neg_hermitianForm_apply b hT, Matrix.neg_apply,
      LinearMap.BilinForm.toMatrix_apply]
    simp
  have h1 : normalizedAbsoluteValue K (-1) = 1 := by simp
  rw [h, det_neg, det_mul, LinearMap.det_toMatrix, det_restrictScalars_mulVecLin, ← hd, Algebra.norm_algebraMap,
    Algebra.IsQuadraticExtension.finrank_eq_two, map_mul, map_mul, map_pow, map_pow, h1, one_pow, one_mul,
    NNRat.cast_mul, NNRat.cast_pow, Real.sqrt_mul (NNRat.cast_nonneg _), Real.sqrt_sq (NNRat.cast_nonneg _)]

/-- The polar form of `v ↦ -v* T v` is nondegenerate for an invertible Hermitian matrix `T`. -/
private theorem nondegenerate_polarBilin_neg_hermitianForm :
    (QuadraticMap.polarBilin ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap)).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.2 fun h ↦ ?_
  have h1 := sqrt_det_polarBilin_neg_hermitianForm b hT hd
  rw [h, map_zero, NNRat.cast_zero, Real.sqrt_zero] at h1
  exact (mul_pos (sqrt_det_tracePairing_pos b) (coe_normalizedAbsoluteValue_pos d)).ne h1

/-- Let `Q` be the form `v ↦ -v* T v` in the coordinates of a basis `b`, and `A` the Gram matrix of its polar form. Then
`-Q(A⁻¹ t) = v* T⁻¹ v` for the vector `v` with the coordinates `t` in the basis that is dual to `b` for the trace
pairing. -/
private theorem neg_hermitianForm_inv_mulVec (t : κ → K) :
    -((-hermitianForm K T).comp b.equivFun.symm.toLinearMap) ((LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin
        ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap)))⁻¹ *ᵥ t) =
      hermitianForm K T⁻¹
        (((tracePairing K L ι).dualBasis (nondegenerate_tracePairing K L ι) b).equivFun.symm t) := by
  have hB := nondegenerate_tracePairing K L ι
  have hA := isUnit_iff_ne_zero.2 (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.1
    (nondegenerate_polarBilin_neg_hermitianForm b hT hd))
  set x := (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin
    ((-hermitianForm K T).comp b.equivFun.symm.toLinearMap)))⁻¹ *ᵥ t with hx
  -- `v` and `-T w` have the same products with all vectors, where `w` has the coordinates `A⁻¹ t` in the basis `b`
  have h : ((tracePairing K L ι).dualBasis hB b).equivFun.symm t = -(T *ᵥ b.equivFun.symm x) := by
    refine eq_neg_of_add_eq_zero_left (hB.1 _ fun y ↦ ?_)
    have h1 := LinearMap.BilinForm.apply_inv_toMatrix'_mulVec hA (b.equivFun y) t
    rw [← hx, polarBilin_neg_hermitianForm_apply b hT, LinearEquiv.symm_apply_apply] at h1
    rw [map_add, LinearMap.add_apply, tracePairing_comm K (T *ᵥ _), neg_eq_iff_eq_neg.1 h1,
      LinearMap.BilinForm.apply_eq_sum_equivFun_dualBasis hB b, LinearEquiv.apply_symm_apply, dotProduct_comm]
    exact add_neg_cancel _
  rw [h, QuadraticMap.map_neg, hermitianForm_mulVec, hT.eq, mul_nonsing_inv _ (hd ▸ d.isUnit.map _), one_mul]
  exact neg_neg _

end Coordinates

/-! ### The Gauss sum -/

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L]
  [TopologicalSpace L] [IsModuleTopology K L] [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → L)] [BorelSpace (ι → L)]
  {ψ : AddChar K Circle}

/-- **Gauss sums of Hermitian forms.** Let `T` be an invertible Hermitian matrix of size `j` with determinant `d ∈ K`.
The integral of `ψ(-v* T v)` over a compact subgroup `D` of `L^ι` does not depend on `D`, as soon as `D` contains a
certain compact subgroup, and its value is `c^{-j} η(d) |d|⁻¹`. The measure is self-dual for `ψ(Tr(u* v))`. -/
theorem exists_setIntegral_addChar_neg_hermitianForm (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {T : Matrix ι ι L} (hT : T.IsHermitian) {d : Kˣ} (hd : algebraMap K L d = T.det) :
    ∃ D₀ : AddSubgroup (ι → L), IsCompact (D₀ : Set (ι → L)) ∧ ∀ D : AddSubgroup (ι → L),
      IsCompact (D : Set (ι → L)) → D₀ ≤ D →
        ∫ v in (D : Set (ι → L)), (ψ (-hermitianForm K T v) : ℂ) ∂ψ.pairingSelfDualMeasure (tracePairing K L ι) =
          (weilConstant L ψ)⁻¹ ^ Fintype.card ι * ((normCharacter K L d : ℤˣ) : ℤ) *
            ((normalizedAbsoluteValue K d : ℝ) : ℂ)⁻¹ := by
  let b := finBasis K (ι → L)
  have hQ := nondegenerate_polarBilin_neg_hermitianForm b hT hd
  have hdet := sqrt_det_polarBilin_neg_hermitianForm b hT hd
  have hγ := weilIndex_neg_hermitianForm hψ h1 b hT hd
  have hg := Complex.ofReal_ne_zero.2 (sqrt_det_tracePairing_pos b).ne'
  set Q := (-hermitianForm K T).comp b.equivFun.symm.toLinearMap
  -- the integral over a large box in the coordinates of the basis `b`
  obtain ⟨m₀, hm₀⟩ := exists_setIntegral_eq_quadraticGaussIntegral hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_quadraticGaussIntegral_eq_weilIndex_mul hψ h1 hQ
  have hm := hm₀ _ (valuationBox_anti (min_le_left m₀ m₁)) (isCompact_valuationBox _)
  rw [coe_valuationBox, ← quadraticGaussIntegral_def, hm₁ _ (min_le_right _ _), hγ, hdet, Complex.ofReal_mul,
    mul_inv] at hm
  refine ⟨(valuationBox K _ m₀).map b.equivFun.symm.toAddMonoidHom,
    (isCompact_valuationBox m₀).image (TauCeti.ModuleTopology.continuous_equivFun_symm b), fun D hD hle ↦ ?_⟩
  have hDc : IsCompact (b.equivFun.symm ⁻¹' (D : Set (ι → L))) := by
    rw [← b.equivFun.image_eq_preimage_symm]
    exact hD.image (TauCeti.ModuleTopology.continuous_equivFun b)
  rw [setIntegral_pairingSelfDualMeasure ψ (tracePairing K L ι) b]
  refine (congrArg _ ((hm₀ (D.comap b.equivFun.symm.toAddMonoidHom) (AddSubgroup.map_le_iff_le_comap.1 hle) hDc).trans
    hm.symm)).trans ?_
  field_simp

/-- **The Fourier transform of `v ↦ ψ(-v* T v)` as a distribution.** Let `T` be an invertible Hermitian matrix of size
`j` with determinant `d ∈ K`, and let `f` be a test function on `L^ι` with Fourier transform
`F₊ f(v) = ∫ f(y) ψ(Tr(y* v)) dy`. Then `∫ ψ(-v* T v) F₊ f(v) dv = c^{-j} η(d) |d|⁻¹ ∫ ψ(y* T⁻¹ y) f(y) dy`. -/
theorem integral_addChar_neg_hermitianForm_mul_fourierIntegral (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {T : Matrix ι ι L} (hT : T.IsHermitian) {d : Kˣ} (hd : algebraMap K L d = T.det) {f : (ι → L) → ℂ}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∫ v, (ψ (-hermitianForm K T v) : ℂ) *
        VectorFourier.fourierIntegral ψ⁻¹ (ψ.pairingSelfDualMeasure (tracePairing K L ι)) (tracePairing K L ι) f v
          ∂ψ.pairingSelfDualMeasure (tracePairing K L ι) =
      (weilConstant L ψ)⁻¹ ^ Fintype.card ι * ((normCharacter K L d : ℤˣ) : ℤ) *
        ((normalizedAbsoluteValue K d : ℝ) : ℂ)⁻¹ *
          ∫ y, (ψ (hermitianForm K T⁻¹ y) : ℂ) * f y ∂ψ.pairingSelfDualMeasure (tracePairing K L ι) := by
  let b := finBasis K (ι → L)
  have hB := nondegenerate_tracePairing K L ι
  have hQ := nondegenerate_polarBilin_neg_hermitianForm b hT hd
  have hdet := sqrt_det_polarBilin_neg_hermitianForm b hT hd
  have hγ := weilIndex_neg_hermitianForm hψ h1 b hT hd
  have hg := Complex.ofReal_ne_zero.2 (sqrt_det_tracePairing_pos b).ne'
  have hinv := neg_hermitianForm_inv_mulVec b hT hd
  set Q := (-hermitianForm K T).comp b.equivFun.symm.toLinearMap
  set c := (tracePairing K L ι).dualBasis hB b
  set g := √(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix b (tracePairing K L ι)).det : ℝ) with hgdef
  -- TauCeti's theorem on the distribution `ψ ∘ Q`, for the test function in the coordinates of the dual basis `c`
  have hfc' : HasCompactSupport (f ∘ c.equivFun.symm) := by
    simpa only [Function.comp_def, TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply] using
      hfc.comp_homeomorph (TauCeti.ModuleTopology.equivFunHomeomorph c).symm
  have key := integral_mul_fourierIntegral_eq_weilIndex_mul hψ h1 hQ
    (hf.comp_continuous (TauCeti.ModuleTopology.continuous_equivFun_symm c)) hfc'
  simp only [hinv, hγ, hdet, Function.comp_apply] at key
  set F := VectorFourier.fourierIntegral ψ⁻¹ (Measure.pi fun _ ↦ ψ.selfDualMeasure) (dotProductBilin K K)
    (f ∘ c.equivFun.symm)
  -- the Fourier transform in the coordinates of `b`
  have hF t : VectorFourier.fourierIntegral ψ⁻¹ (ψ.pairingSelfDualMeasure (tracePairing K L ι)) (tracePairing K L ι) f
      (b.equivFun.symm t) = (g⁻¹ : ℝ) * F t := by
    have h := fourierIntegral_pairingSelfDualMeasure_equivFun_symm ψ⁻¹ hB b f t
    rwa [pairingSelfDualMeasure_eq_smul_map _ _ b, selfDualMeasure_inv, ← pairingSelfDualMeasure_eq_smul_map _ _ b,
      Real.coe_sqrt, Complex.real_smul] at h
  -- the two integrals in the coordinates of `b` and `c`
  have hc : √(normalizedAbsoluteValue K (LinearMap.BilinForm.toMatrix c (tracePairing K L ι)).det : ℝ) = g⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left ((tracePairing K L ι).det_toMatrix_dualBasis_mul_det_toMatrix hB b), map_inv₀,
      NNRat.cast_inv, Real.sqrt_inv]
  have h2 : ∫ t, (ψ (-hermitianForm K T (b.equivFun.symm t)) : ℂ) * ((g⁻¹ : ℝ) * F t)
      ∂Measure.pi (fun _ ↦ ψ.selfDualMeasure) =
        (g⁻¹ : ℝ) * ∫ t, (ψ (Q t) : ℂ) * F t ∂Measure.pi fun _ ↦ ψ.selfDualMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t ↦ mul_left_comm _ _ _)
  rw [← setIntegral_univ, setIntegral_pairingSelfDualMeasure ψ _ b, ← setIntegral_univ (f := fun y ↦ _ * f y),
    setIntegral_pairingSelfDualMeasure ψ _ c, hc, ← hgdef, Set.preimage_univ, Set.preimage_univ, setIntegral_univ,
    setIntegral_univ]
  simp only [hF]
  rw [h2, key, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp

end Functoriality
