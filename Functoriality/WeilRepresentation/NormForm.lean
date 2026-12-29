/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
public import TauCeti.RingTheory.Norm.Character
import Functoriality.WeilRepresentation.IntegerRing
import Functoriality.WeilRepresentation.NormCharacter
import Functoriality.WeilRepresentation.WeilIndex
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index of multiples of the norm form

Let `K` be a nonarchimedean local field, `L` a quadratic étale algebra over `K` with the quadratic character `η` of
`Kˣ`, which is trivial exactly on the norms from `Lˣ`, and let `ψ` be a nontrivial continuous additive character of `K`.
This file proves that the Weil index of the quadratic form `x ↦ t * Nm(x)` on `L` is `η(t)` times the Weil index of the
norm form, for all `t ∈ Kˣ` (`weilIndex_smul_normForm`). This holds in every characteristic.

If `t` is a norm, then the two forms are isometric. If `t` is not a norm, then `L` is a field, and the claim is that the
two Weil indices have the sum zero. The reason is that every element of `Kˣ` is either a norm or `t` times a norm, so
that the integrals of `f(Nm x)` and of `|t| f(t * Nm x)` over `L` have as their sum a constant times the integral of `f`
over `K`. For a function `f` that is equal to `ψ` on a large ball and zero outside, the last integral vanishes.

The proof has three steps.

* Take the image of a Haar measure on `L` under `x ↦ Nm x`, and `|t|` times its image under `x ↦ t * Nm x`. The sum `ν`
  of these two measures on `K` scales like a Haar measure (`scales_normMeasure_add`).
* This property is enough for the vanishing of the integral of `ψ` with respect to `ν` over a ball on which `ψ` is not
  trivial (`Scales.setIntegral_addChar_eq_zero`): average over the units of the ring of integers. So it is not necessary
  to know that `ν` is a Haar measure.
* As `L` is a field, the elements of `L` whose norm lies in a given ball form a compact subgroup. Hence the integral of
  `ψ (c * Nm x)` over the elements for which `c * Nm x` lies in a large ball is `r / |c|` times the Weil index of the
  form `x ↦ c * Nm x`, where `r` does not depend on `c` (`exists_smul_setIntegral_normMeasure_eq`).

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 168–173).
-/

@[expose] public section

open MeasureTheory Module Set TauCeti ValuativeRel
open scoped ENNReal NNReal

namespace Functoriality

/-! ### Measures that scale like a Haar measure -/

section Scales

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The ball `{y | |y| ≤ q ^ (-m)}` in `K`, for the number `q` of elements of the residue field. -/
private abbrev ball (m : ℤ) : Set K := {y | valuation K y ≤ uniformizer K ^ m}

/-- The balls in `K` are compact. -/
private theorem isCompact_ball (m : ℤ) : IsCompact (ball K m) := by
  simpa [Valuation.coe_leAddSubgroup] using isCompact_leAddSubgroup K (uniformizer K ^ m)

/-- The balls in `K` are open. -/
private theorem isOpen_ball (m : ℤ) : IsOpen (ball K m) := by
  have h := ((valuation K).leAddSubgroup (uniformizer K ^ m)).isOpen_of_mem_nhds (g := 0) <| by
    simpa [Valuation.coe_leAddSubgroup] using
      (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem (i := m) trivial
  simpa [Valuation.coe_leAddSubgroup] using h

/-- The balls shrink as the exponent grows. -/
private theorem ball_anti : Antitone (ball K) :=
  fun _ _ h _ hy ↦ le_trans (mem_ofPred_eq ▸ hy) (uniformizer_zpow_anti h)

/-- The preimage of a ball under the multiplication by a unit is a ball. -/
private theorem preimage_mul_ball (a : Kˣ) (m : ℤ) :
    ((a : K) * ·) ⁻¹' ball K (m + (normalizedValuation K a).toAdd) = ball K m :=
  Set.ext fun y ↦ valuation_mul_le_uniformizer_zpow_iff a y m

variable [MeasurableSpace K] [BorelSpace K]

/-- The measure `ν` on `K` scales like a Haar measure under multiplication. -/
private abbrev Scales (ν : Measure K) : Prop :=
  ∀ a : Kˣ, ν.map ((a : K) * ·) = (normalizedAbsoluteValue K (a : K) : ℝ≥0)⁻¹ • ν

/-- If `ν` scales like a Haar measure, then the volumes of two consecutive balls have the same ratio as for a Haar
measure. -/
private theorem Scales.measureReal_ball {ν : Measure K} (hν : Scales ν) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (m : ℤ) :
    ν.real (ball K m) = (normalizedAbsoluteValue K (ϖ : K) : ℝ)⁻¹ * ν.real (ball K (m + 1)) := by
  have h := preimage_mul_ball ϖ m
  rw [(isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd] at h
  have h' := congrArg (fun ρ : Measure K ↦ ρ.real (ball K (m + 1))) (hν ϖ)
  simp only [measureReal_def] at h' ⊢
  rw [Measure.map_apply (measurable_const_mul _) (isCompact_ball _).isClosed.measurableSet, h] at h'
  rw [h']
  simp

/-- Let `ν` be a measure on `K` that scales like a Haar measure. Then the integral of a character `ψ` over a ball of
finite volume is zero, if `ψ` is not trivial on the ball. -/
private theorem Scales.setIntegral_addChar_eq_zero {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {ν : Measure K} [SFinite ν] (hν : Scales ν) {n : ℤ} (hfin : ν (ball K n) ≠ ∞) (hn : n < -ψ.conductorExponent) :
    ∫ y in ball K n, (ψ y : ℂ) ∂ν = 0 := by
  let μ := ψ.selfDualMeasure
  have hP (m : ℤ) : MeasurableSet (ball K m) := (isCompact_ball m).isClosed.measurableSet
  have hμ (m : ℤ) : μ (ball K m) ≠ ∞ := (isCompact_ball m).measure_ne_top
  have : IsFiniteMeasure (ν.restrict (ball K n)) := isFiniteMeasure_restrict.2 hfin
  have hint (m : ℤ) : Integrable (fun p : K × K ↦ (ψ (p.1 * p.2) : ℂ))
      ((μ.restrict (ball K m)).prod (ν.restrict (ball K n))) := by
    have : IsFiniteMeasure (μ.restrict (ball K m)) := isFiniteMeasure_restrict.2 (hμ m)
    exact .of_bound (C := 1) (by fun_prop) (.of_forall fun p ↦ by simp)
  -- the integral of `ψ (u * y)` over `u` in a ball `P ^ m` and over `y`
  have h2 (m : ℤ) (hm : n ≤ -ψ.conductorExponent - m) :
      ∫ u in ball K m, ∫ y in ball K n, (ψ (u * y) : ℂ) ∂ν ∂μ =
        μ.real (ball K m) * ν.real (ball K (-ψ.conductorExponent - m)) := by
    have h (y : K) : ∫ u in ball K m, (ψ (u * y) : ℂ) ∂μ =
        ((ball K (-ψ.conductorExponent - m)).indicator (fun _ ↦ μ.real (ball K m)) y : ℝ) := by
      simpa only [mul_comm] using AddChar.setIntegral_apply_mul_eq_indicator hψ h1 m y
    rw [integral_integral_swap (hint m), integral_congr_ae (.of_forall h), integral_complex_ofReal,
      setIntegral_indicator (hP _), inter_eq_right.2 (ball_anti hm), setIntegral_const, smul_eq_mul, mul_comm,
      Complex.ofReal_mul]
  -- for a unit `u` of the ring of integers the inner integral does not depend on `u`
  have h3 (u : K) (hu : u ∈ ball K 0 \ ball K 1) :
      ∫ y in ball K n, (ψ (u * y) : ℂ) ∂ν = ∫ y in ball K n, (ψ y : ℂ) ∂ν := by
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu.2 (by simp)
    lift u to Kˣ using hu0.isUnit
    have hv : (normalizedValuation K u).toAdd = 0 := by
      have h := hu.1
      have h' := hu.2
      simp only [mem_ofPred_eq, valuation_le_uniformizer_zpow_iff] at h h'
      omega
    have h := hν u
    rw [normalizedAbsoluteValue_coe, hv] at h
    have h4 := preimage_mul_ball u n
    rw [hv, add_zero] at h4
    have h5 := (MeasurableEquiv.mulLeft₀ (u : K) u.ne_zero).measurableEmbedding.setIntegral_map (μ := ν)
      (fun y ↦ (ψ y : ℂ)) (ball K n)
    simp only [MeasurableEquiv.coe_mulLeft₀, h4] at h5
    rw [← h5, h]
    simp
  -- the volumes of the balls
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have h4 : μ.real (ball K 0) * ν.real (ball K (-ψ.conductorExponent - 0)) =
      μ.real (ball K 1) * ν.real (ball K (-ψ.conductorExponent - 1)) := by
    have hμs : Scales μ := fun a ↦ Measure.map_addHaar_smul_eq_inv_normalizedAbsoluteValue_smul μ a.ne_zero
    rw [hμs.measureReal_ball hϖ, hν.measureReal_ball hϖ (-ψ.conductorExponent - 1)]
    simp only [zero_add, sub_add_cancel, sub_zero]
    ring
  have h5 : μ.real (ball K 0 \ ball K 1) • ∫ y in ball K n, (ψ y : ℂ) ∂ν = 0 := by
    rw [← setIntegral_const, ← setIntegral_congr_fun ((hP 0).diff (hP 1)) h3,
      setIntegral_sdiff (hP 1) (hint 0).integral_prod_left (ball_anti zero_le_one), h2 0 (by omega), h2 1 (by omega),
      sub_eq_zero]
    exact_mod_cast h4
  -- the units of the ring of integers have a positive volume
  refine (smul_eq_zero.1 h5).resolve_left (ENNReal.toReal_ne_zero.2 ⟨?_, ?_⟩)
  · exact ((isOpen_ball 0).sdiff (isCompact_ball 1).isClosed).measure_ne_zero μ
      ⟨1, by simp, by simp [uniformizer_lt_one]⟩
  · exact ne_top_of_le_ne_top (hμ 0) (measure_mono sdiff_subset)

end Scales

variable {K : Type} {L κ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [Fintype κ]

/-! ### Elements of bounded norm in a quadratic field extension -/

/-- The norm form of `L` in the coordinates of a basis of `L` over `K`. -/
private noncomputable abbrev normQ (b : Basis κ K L) : QuadraticForm K (κ → K) :=
  (IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap

/-- The multiples of the norm form are continuous. -/
private theorem continuous_mul_normQ (b : Basis κ K L) (c : K) : Continuous fun v ↦ c * normQ b v :=
  continuous_const.mul (QuadraticMap.continuous _)

/-- The norm of a quadratic field extension of `K` satisfies the ultrametric inequality. -/
private theorem valuation_norm_add_le (hL : IsField L) (x y : L) :
    valuation K (Algebra.norm K (x + y)) ≤
      max (valuation K (Algebra.norm K x)) (valuation K (Algebra.norm K y)) := by
  wlog h : valuation K (Algebra.norm K y) ≤ valuation K (Algebra.norm K x) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (le_of_not_ge h)
  rw [max_eq_left h]
  by_cases hx : x = 0
  · simpa [hx] using h
  -- `y / x` is integral, so `1 + y / x` is integral
  obtain ⟨z, hz⟩ := hL.mul_inv_cancel hx
  have h0 : valuation K (Algebra.norm K x) * valuation K (Algebra.norm K z) = 1 := by
    rw [← map_mul, ← map_mul, hz, map_one, map_one]
  have h1 : y * z ∈ IsQuadraticEtale.integerRing K L := by
    rw [IsQuadraticEtale.mem_integerRing_iff_norm_mem_integer hL, Valuation.mem_integer_iff, map_mul, map_mul, ← h0]
    exact mul_le_mul_left h _
  have h2 := (IsQuadraticEtale.mem_integerRing_iff_norm_mem_integer hL).1 (add_mem (one_mem _) h1)
  rw [Valuation.mem_integer_iff] at h2
  have h3 : x + y = x * (1 + y * z) := by linear_combination -y * hz
  rw [h3, map_mul, map_mul]
  exact mul_le_of_le_one_right' h2

/-- If `L` is a field, then the elements whose norm lies in a given ball form a subgroup. -/
private theorem exists_addSubgroup_coe_eq (hL : IsField L) (b : Basis κ K L) (m : ℤ) :
    ∃ D : AddSubgroup (κ → K), (D : Set (κ → K)) = normQ b ⁻¹' ball K m := by
  refine ⟨{ carrier := normQ b ⁻¹' ball K m, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · intro v w hv hw
    have h := valuation_norm_add_le (K := K) hL (b.equivFun.symm v) (b.equivFun.symm w)
    rw [← map_add] at h
    exact h.trans (max_le hv hw)
  · rw [mem_preimage, QuadraticMap.map_zero]
    simp
  · intro v hv
    rwa [mem_preimage, QuadraticMap.map_neg]

/-- If `L` is a field, then the elements whose norm lies in a given compact set form a compact set. -/
private theorem isCompact_preimage_normQ (hL : IsField L) (b : Basis κ K L) {S : Set K} (hS : IsCompact S) :
    IsCompact (normQ b ⁻¹' S) := by
  let _ : TopologicalSpace L := moduleTopology K L
  have : IsModuleTopology K L := ⟨rfl⟩
  -- the elements of `S` have at most the absolute value of `d`, where `1 ≤ |d|`
  obtain ⟨d, hd0, hd⟩ := (hS.union (isCompact_singleton (x := 1))).exists_ne_zero_forall_valuation_le
  have hd1 : 1 ≤ valuation K d := by simpa using hd 1 (by simp)
  -- hence the set is contained in the multiple by `d` of the ring of integers of `L`
  refine ((Submodule.IsFullLattice.isCompact (E := K) (Subalgebra.toSubmodule (IsQuadraticEtale.integerRing K L))).image
    (f := fun x ↦ b.equivFun (d • x)) (IsModuleTopology.continuous_of_linearMap
      (b.equivFun.toLinearMap ∘ₗ LinearMap.lsmul K L d))).of_isClosed_subset
      (hS.isClosed.preimage (QuadraticMap.continuous _)) fun v hv ↦ ⟨d⁻¹ • b.equivFun.symm v, ?_, ?_⟩
  · refine (IsQuadraticEtale.mem_integerRing_iff_norm_mem_integer hL).2 ?_
    have h : valuation K (normQ b v) ≤ valuation K d := hd _ (.inl hv)
    change valuation K (IsQuadraticEtale.normForm K L (d⁻¹ • b.equivFun.symm v)) ≤ 1
    rw [QuadraticMap.map_smul, smul_eq_mul, map_mul, map_mul, map_inv₀]
    calc (valuation K d)⁻¹ * (valuation K d)⁻¹ * valuation K (normQ b v)
      _ ≤ (valuation K d)⁻¹ * (valuation K d)⁻¹ * valuation K d := by gcongr
      _ = (valuation K d)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ (by simpa using hd0), mul_one]
      _ ≤ 1 := inv_le_one_of_one_le₀ hd1
  · change b.equivFun (d • d⁻¹ • b.equivFun.symm v) = v
    rw [smul_inv_smul₀ hd0, LinearEquiv.apply_symm_apply]

/-! ### The image of the Haar measure under the norm -/

variable [MeasurableSpace K] [BorelSpace K]

/-- The image of a measure on `L` under the map `x ↦ c * Nm x`, in the coordinates of a basis of `L`. -/
private noncomputable def normMeasure (b : Basis κ K L) (μ : Measure (κ → K)) (c : K) : Measure K :=
  μ.map fun v ↦ c * normQ b v

/-- The image of an s-finite measure is s-finite. -/
private instance (b : Basis κ K L) (μ : Measure (κ → K)) [SFinite μ] (c : K) : SFinite (normMeasure b μ c) :=
  inferInstanceAs (SFinite (μ.map _))

/-- The image of `normMeasure b μ c` under the multiplication by `a`. -/
private theorem map_mul_normMeasure (b : Basis κ K L) (μ : Measure (κ → K)) (a c : K) :
    (normMeasure b μ c).map (a * ·) = normMeasure b μ (a * c) := by
  rw [normMeasure, Measure.map_map (measurable_const_mul _) (continuous_mul_normQ b c).measurable]
  exact congrArg (μ.map ·) (funext fun v ↦ (mul_assoc a c _).symm)

/-- The substitution `x ↦ s * x` in the image of a Haar measure under `x ↦ c * Nm x`. -/
private theorem normMeasure_mul_norm (b : Basis κ K L) (μ : Measure (κ → K)) [μ.IsAddHaarMeasure] (c : K) (s : Lˣ) :
    normMeasure b μ (c * Algebra.norm K (s : L)) =
      (normalizedAbsoluteValue K (Algebra.norm K (s : L)) : ℝ≥0)⁻¹ • normMeasure b μ c := by
  let f : (κ → K) →ₗ[K] κ → K := b.equivFun.toLinearMap ∘ₗ Algebra.lmul K L s ∘ₗ b.equivFun.symm.toLinearMap
  have hf : f.det = Algebra.norm K (s : L) := LinearMap.det_conj _ _
  have h := Measure.map_linearMap_addHaar_of_isNonarchimedeanLocalField μ (f := f)
    (by rw [hf]; exact (s.isUnit.map (Algebra.norm K)).ne_zero)
  rw [hf] at h
  rw [normMeasure, normMeasure, ← Measure.map_smul _ (continuous_mul_normQ b c).aemeasurable, ← h,
    Measure.map_map (continuous_mul_normQ b c).measurable (IsModuleTopology.continuous_of_linearMap f).measurable]
  refine congrArg (μ.map ·) (funext fun v ↦ ?_)
  have hv : b.equivFun.symm (f v) = s * b.equivFun.symm v := b.equivFun.symm_apply_apply _
  simp only [normQ, Function.comp_apply, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, hv,
    IsQuadraticEtale.normForm_apply, map_mul, mul_assoc]

/-- **The image of the Haar measure under the norm.** If `t ∈ Kˣ` is not a norm, then the sum of the image of a Haar
measure on `L` under `x ↦ Nm x` and of `|t|` times its image under `x ↦ t * Nm x` scales like a Haar measure on `K`. -/
private theorem scales_normMeasure_add (b : Basis κ K L) (μ : Measure (κ → K)) [μ.IsAddHaarMeasure] {t : Kˣ}
    (ht : normCharacter K L t ≠ 1) :
    Scales (normMeasure b μ 1 + (normalizedAbsoluteValue K (t : K) : ℝ≥0) • normMeasure b μ t) := by
  intro a
  have hm (c : K) : Measurable (c * ·) := measurable_const_mul c
  rw [Measure.map_add _ _ (hm _), Measure.map_smul _ (hm _).aemeasurable, map_mul_normMeasure, map_mul_normMeasure,
    mul_one]
  by_cases ha : normCharacter K L a = 1
  · -- `a` is a norm
    obtain ⟨s, hs⟩ := (IsQuadraticEtale.normCharacter_eq_one_iff L a).1 ha
    rw [← hs, mul_comm _ (t : K), normMeasure_mul_norm b μ, ← one_mul (Algebra.norm K (s : L)),
      normMeasure_mul_norm b μ, one_mul, smul_add, smul_comm]
  · -- `a` is `t` times a norm, and `a * t` is a norm
    have hat : normCharacter K L (t⁻¹ * a) = 1 := by
      rw [map_mul, map_inv, (Int.units_eq_one_or _).resolve_left ht, (Int.units_eq_one_or _).resolve_left ha]
      rfl
    obtain ⟨s, hs⟩ := (IsQuadraticEtale.normCharacter_eq_one_iff L _).1 hat
    have h1 : (a : K) = t * Algebra.norm K (s : L) := by simp [hs]
    have h2 : 1 * Algebra.norm K ((Units.map (algebraMap K L).toMonoidHom t * s : Lˣ) : L) = a * t := by
      simp [h1, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two K L]
      ring
    have ht0 := coe_normalizedAbsoluteValue_ne_zero t.ne_zero
    have hs0 := coe_normalizedAbsoluteValue_ne_zero (s.isUnit.map (Algebra.norm K)).ne_zero
    rw [← h2, normMeasure_mul_norm b μ, ← one_mul (Algebra.norm K _), h2, h1, normMeasure_mul_norm b μ, smul_add,
      smul_smul, smul_smul, add_comm]
    simp only [map_mul, NNRat.cast_mul]
    congr 2 <;> field_simp

/-! ### The Weil index of multiples of the norm form -/

variable [DecidableEq κ] {ψ : AddChar K Circle}

/-- Suppose that `L` is a field, and let `c ∈ Kˣ`. Then `|c|` times the integral of `ψ (c * Nm x)` over the elements `x`
of `L` for which `c * Nm x` lies in a large ball is the Weil index of the form `x ↦ c * Nm x`, up to a factor that does
not depend on `c`. -/
private theorem exists_smul_setIntegral_normMeasure_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hL : IsField L)
    (b : Basis κ K L) : ∃ r : ℂ, r ≠ 0 ∧ ∀ c : Kˣ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
      normMeasure b (Measure.pi fun _ ↦ ψ.selfDualMeasure) c (ball K n) ≠ ∞ ∧
        (normalizedAbsoluteValue K (c : K) : ℝ≥0) •
            ∫ y in ball K n, (ψ y : ℂ) ∂normMeasure b (Measure.pi fun _ ↦ ψ.selfDualMeasure) c =
          ψ.weilIndex (((c : K) • IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap) * r := by
  -- the factor is the inverse of `|det A| ^ (1/2)` for the Gram matrix `A` of the norm form
  set A := LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (normQ b))
  have hA : A.det ≠ 0 := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.1 <|
    (QuadraticMap.isometryEquivOfCompLinearEquiv _ _).nondegenerate_polarBilin_iff.1
      (IsQuadraticEtale.nondegenerate_polarBilin_normForm K L)
  have hA' : 0 < √(normalizedAbsoluteValue K A.det : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (normalizedAbsoluteValue K).pos hA)
  refine ⟨(√(normalizedAbsoluteValue K A.det : ℝ) : ℂ)⁻¹, by simpa using hA'.ne', fun c ↦ ?_⟩
  set Q : QuadraticForm K (κ → K) := ((c : K) • IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap
  have hQA : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det = (c : K) ^ 2 * A.det := by
    rw [show Q = (c : K) • normQ b from rfl, QuadraticMap.polarBilin_smul, map_smul, Matrix.det_smul,
      ← finrank_eq_card_basis b, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hQ : (QuadraticMap.polarBilin Q).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.2 (hQA ▸ mul_ne_zero (pow_ne_zero 2 c.ne_zero) hA)
  -- the integral of `ψ ∘ Q` over a compact subgroup is the Weil index, if the subgroup contains a certain box
  obtain ⟨m₀, hm₀⟩ := AddChar.exists_setIntegral_eq_quadraticGaussIntegral hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := AddChar.exists_quadraticGaussIntegral_eq_weilIndex_mul hψ h1 hQ
  set m := min m₀ m₁
  have hG := hm₀ (valuationBox K κ m) (valuationBox_anti (min_le_left _ _)) (isCompact_valuationBox _)
  rw [coe_valuationBox, ← AddChar.quadraticGaussIntegral_def, hm₁ m (min_le_right _ _)] at hG
  have hc := continuous_mul_normQ b (c : K)
  obtain ⟨n₀, hn₀⟩ := ((isCompact_valuationBox m).image hc).exists_subset_setOf_valuation_le_uniformizer_zpow
  refine ⟨n₀, fun n hn ↦ ?_⟩
  -- the domain of integration is such a subgroup
  have hpre : (fun v ↦ (c : K) * normQ b v) ⁻¹' ball K n =
      normQ b ⁻¹' ball K (n - (normalizedValuation K c).toAdd) := by
    rw [← preimage_mul_ball c (n - _), sub_add_cancel]
    rfl
  obtain ⟨D, hD⟩ := exists_addSubgroup_coe_eq hL b (n - (normalizedValuation K c).toAdd)
  have hDc : IsCompact (D : Set (κ → K)) := hD ▸ isCompact_preimage_normQ hL b (isCompact_ball _)
  have hbox : valuationBox K κ m ≤ D := fun v hv ↦ by
    rw [← SetLike.mem_coe, hD, ← hpre]
    exact ball_anti hn (hn₀ (mem_image_of_mem _ hv))
  have hn := (isOpen_ball (K := K) n).measurableSet
  constructor
  · rw [normMeasure, Measure.map_apply hc.measurable hn, hpre, ← hD]
    exact hDc.measure_ne_top
  · rw [normMeasure, setIntegral_map hn (by fun_prop) hc.aemeasurable, hpre, ← hD]
    refine (congrArg _ ((hm₀ D ((valuationBox_anti (min_le_left _ _)).trans hbox) hDc).trans hG.symm)).trans ?_
    -- `|det (c • A)| ^ (1/2) = |c| * |det A| ^ (1/2)`
    have hc0 : ((normalizedAbsoluteValue K (c : K) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (normalizedAbsoluteValue K).ne_zero c.ne_zero
    rw [hQA, map_mul, map_pow, NNRat.cast_mul, NNRat.cast_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), NNReal.smul_def, Complex.real_smul, Complex.ofReal_mul, mul_inv, mul_left_comm]
    exact congrArg _ (mul_inv_cancel_left₀ hc0 _)

/-- **Multiples of the norm form.** The Weil index of the form `x ↦ t * Nm(x)` on a quadratic étale algebra is `η(t)`
times the Weil index of the norm form, for `t ∈ Kˣ` and the quadratic character `η` of the algebra. -/
theorem weilIndex_smul_normForm (hψ : Continuous ψ) (h1 : ψ ≠ 1) (b : Basis κ K L) (t : Kˣ) :
    ψ.weilIndex (((t : K) • IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap) =
      ((normCharacter K L t : ℤˣ) : ℤ) *
        ψ.weilIndex ((IsQuadraticEtale.normForm K L).comp b.equivFun.symm.toLinearMap) := by
  by_cases ht : normCharacter K L t = 1
  · -- if `t` is the norm of `s`, then the multiplication by `s` is an isometry between the two forms
    obtain ⟨s, hs⟩ := (IsQuadraticEtale.normCharacter_eq_one_iff L t).1 ht
    rw [ht, Units.val_one, Int.cast_one, one_mul]
    exact weilIndex_comp_equivFun_symm_eq hψ h1 ⟨Units.mulLeftLinearEquiv K L s, fun x ↦ by simp [hs]⟩ b b
  · have hL : IsField L := by
      by_contra hL
      exact ht (by rw [IsQuadraticEtale.normCharacter_eq_one_of_not_isField K L hL, one_apply])
    -- the integral of `ψ` over a large ball for the sum of the two measures is zero
    obtain ⟨r, hr, h⟩ := exists_smul_setIntegral_normMeasure_eq hψ h1 hL b
    obtain ⟨n₁, h₁⟩ := h 1
    obtain ⟨n₂, h₂⟩ := h t
    obtain ⟨n, hn, hn₁, hn₂⟩ : ∃ n : ℤ, n < -ψ.conductorExponent ∧ n ≤ n₁ ∧ n ≤ n₂ :=
      ⟨min (-ψ.conductorExponent - 1) (min n₁ n₂), by omega, by omega, by omega⟩
    obtain ⟨hf₁, h₁⟩ := h₁ n hn₁
    obtain ⟨hf₂, h₂⟩ := h₂ n hn₂
    simp only [Units.val_one, map_one, NNRat.cast_one, one_smul] at hf₁ h₁
    have h0 := (scales_normMeasure_add b (Measure.pi fun _ ↦ ψ.selfDualMeasure) ht).setIntegral_addChar_eq_zero
      hψ h1 (n := n) (by simp [hf₁, hf₂, ENNReal.mul_eq_top]) hn
    have hint {ν : Measure K} (hν : ν (ball K n) ≠ ∞) : IntegrableOn (fun y ↦ (ψ y : ℂ)) (ball K n) ν :=
      Measure.integrableOn_of_bounded (M := 1) hν (by fun_prop) (.of_forall fun p ↦ by simp)
    rw [Measure.restrict_add, Measure.restrict_smul, integral_add_measure, integral_smul_nnreal_measure, h₁, h₂,
      ← add_mul] at h0
    · rw [(Int.units_eq_one_or _).resolve_left ht]
      have := (mul_eq_zero.1 h0).resolve_right hr
      push_cast
      linear_combination this
    · exact hint hf₁
    · exact (hint hf₂).smul_measure_nnreal

end Functoriality
