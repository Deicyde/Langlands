/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.GaussSum
public import Functoriality.WeilRepresentation.NormAbs
public import Functoriality.WeilRepresentation.TestFunction
public import TauCeti.NumberTheory.LocalField.AddChar.Fourier
public import TauCeti.NumberTheory.LocalField.AddChar.PairingSelfDual
import Functoriality.WeilRepresentation.LocalTopology
import Functoriality.WeilRepresentation.Schroedinger
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# The Weil operators

Let `K` be a nonarchimedean local field and `L` a quadratic étale algebra over `K`. The Weil representation of the
quasi-split unitary group in `2k` variables depends on two characters (`WeilDatum K L`): a nontrivial continuous
additive character `ψ` of `K`, and a continuous unitary character `Υ` of `Lˣ` whose restriction to `Kˣ` is the quadratic
character `η` of `L/K`. This file defines the operators by which the generators of the group act on the space
`TestFunction (ι → L)` of locally constant functions on `L^k` with compact support:

* `WeilDatum.leviOp a = M(a)` for `a ∈ GL_k(L)`, with `M(a) Φ(u) = Υ(det a) |det a|_L^{-1/2} Φ(a⁻¹ u)`,
* `WeilDatum.unipOp B = N(B)` for a Hermitian matrix `B`, with `N(B) Φ(u) = ψ(-u* B u) Φ(u)`,
* `WeilDatum.weylOp = 𝒲 = c^k F₊`, with the Fourier transform `F₊ Φ(u) = ∫ Φ(v) ψ(Tr(u* v)) dv`
  (`WeilDatum.fourierOp`) for the self-dual measure and the constant `c = weilConstant L ψ`.

Here `|x|_L = |Nm x|_K` (`normAbs`). The operators `M(a)` and `N(B)` depend continuously on `a` and `B` in the sense
that every test function is fixed by all `M(a)` for `a` near `1` and by all `N(B)` for `B` near `0`
(`WeilDatum.eventually_leviOp_apply_eq`, `WeilDatum.eventually_unipOp_apply_eq`). The relations between the operators
are the subject of `Functoriality.WeilRepresentation.Relations`.

The definitions make sense for all data, also for the split algebra `L = K × K`, for which `η` is trivial and `Υ` is a
character of `Kˣ × Kˣ` that is trivial on the diagonal.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 219–224).
-/

@[expose] public section

open LocallyConstant Matrix MeasureTheory TauCeti Topology

namespace Functoriality

/-! ### The data -/

/-- The characters on which the Weil representation depends: a nontrivial continuous additive character `ψ` of the
nonarchimedean local field `K`, and a continuous unitary character `Υ` of `Lˣ` whose restriction to `Kˣ` is the
quadratic character `η` of `L/K`. -/
structure WeilDatum (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing L] [Algebra K L] [TopologicalSpace L] where
  /-- The additive character `ψ` of `K`. -/
  ψ : AddChar K Circle
  /-- The additive character is continuous. -/
  continuous_ψ : Continuous ψ
  /-- The additive character is nontrivial. -/
  ψ_ne_one : ψ ≠ 1
  /-- The unitary character `Υ` of `Lˣ`. -/
  Υ : Lˣ →ₜ* Circle
  /-- The restriction of `Υ` to `Kˣ` is the quadratic character of `L/K`. -/
  Υ_algebraMap (a : Kˣ) : (Υ (Units.map (algebraMap K L) a) : ℂ) = ((normCharacter K L a : ℤˣ) : ℤ)

namespace WeilDatum

section Factor

variable {K L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [Algebra K L] [TopologicalSpace L] [Fintype ι] [DecidableEq ι] (W : WeilDatum K L)

/-- The additive character `ψ` is locally constant. -/
theorem isLocallyConstant_ψ : IsLocallyConstant W.ψ := isLocallyConstant_addChar W.continuous_ψ

/-- The character `Υ` is trivial on norms from `L`. -/
theorem Υ_mul_star [StarRing L] [IsQuadraticEtale K L] (s : Lˣ) : W.Υ s * W.Υ (star s) = 1 := by
  have h : s * star s = Units.map (algebraMap K L : K →* L) (Algebra.normUnits K s) := by
    ext
    simp [IsQuadraticEtale.algebraMap_norm]
  rw [← map_mul, h]
  ext
  rw [W.Υ_algebraMap, normCharacter_normUnits]
  simp

/-- The factor `Υ(det a) |det a|_L^{-1/2}`. -/
noncomputable def leviFactor (a : GL ι L) : ℂ :=
  W.Υ (GeneralLinearGroup.det a) * ((√(normAbs K (a : Matrix ι ι L).det))⁻¹ : ℝ)

/-- The factor of the identity is `1`. -/
@[simp]
theorem leviFactor_one : W.leviFactor (1 : GL ι L) = 1 := by simp [leviFactor]

/-- The factor is multiplicative. -/
theorem leviFactor_mul (a b : GL ι L) : W.leviFactor (a * b) = W.leviFactor a * W.leviFactor b := by
  simp only [leviFactor, map_mul, Units.val_mul, det_mul, normAbs_mul, Real.sqrt_mul (normAbs_nonneg _), mul_inv,
    Complex.ofReal_mul, Circle.coe_mul]
  ring

section LocallyConstant

variable [StarRing L] [IsQuadraticEtale K L] [IsModuleTopology K L]

/-- The factor `Υ(det a) |det a|_L^{-1/2}` is a locally constant function of `a`. -/
theorem isLocallyConstant_leviFactor : IsLocallyConstant (W.leviFactor : GL ι L → ℂ) := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.nonarchimedeanGroup_units K L
  have hdet : Continuous (GeneralLinearGroup.det : GL ι L → Lˣ) := Matrix.GeneralLinearGroup.continuous_det
  have h1 : IsLocallyConstant fun s : Lˣ ↦ W.Υ s :=
    (W.Υ : Lˣ →* Circle).isLocallyConstant_of_isOpen_ker (W.Υ.isOpen_ker_of_nonarchimedean Circle.hasNoSmallSubgroups)
  have hnorm : Continuous (Units.map (Algebra.norm K) : Lˣ → Kˣ) :=
    Continuous.units_map _ (IsQuadraticEtale.continuous_norm K L)
  have h2 : IsLocallyConstant fun s : Lˣ ↦ normAbs K (s : L) :=
    ((isLocallyConstant_normalizedAbsoluteValue_units K).comp_continuous hnorm).comp fun r : ℚ≥0 ↦ (r : ℝ)
  have h3 : IsLocallyConstant fun a : GL ι L ↦ (W.Υ (GeneralLinearGroup.det a) : ℂ) :=
    (h1.comp ((↑) : Circle → ℂ)).comp_continuous hdet
  have h4 := (h2.comp fun r ↦ (((√r)⁻¹ : ℝ) : ℂ)).comp_continuous hdet
  simp only [Function.comp_def, GeneralLinearGroup.val_det_apply] at h4
  exact h3.mul h4

end LocallyConstant

end Factor

/-! ### The three operators -/

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L] [IsModuleTopology K L]
  [Fintype ι] (W : WeilDatum K L)

/-- The operators `M(a) Φ(u) = Υ(det a) |det a|_L^{-1/2} Φ(a⁻¹ u)`, for `a ∈ GL_k(L)`. -/
noncomputable def leviOp [DecidableEq ι] : Representation ℂ (GL ι L) (TestFunction (ι → L)) where
  toFun a := TestFunction.weightedComp (fun _ ↦ W.leviFactor a) (.const _)
    (have := IsQuadraticEtale.isTopologicalRing K L; Homeomorph.smul a⁻¹)
  map_one' := LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by simp
  map_mul' a b := LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by
    change W.leviFactor (a * b) * Φ.1 (((a * b)⁻¹ : GL ι L).1 *ᵥ u) =
      W.leviFactor a * (W.leviFactor b * Φ.1 ((b⁻¹ : GL ι L).1 *ᵥ (a⁻¹ : GL ι L).1 *ᵥ u))
    rw [leviFactor_mul, mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

/-- The formula for the operators `M(a)`. -/
theorem leviOp_apply [DecidableEq ι] (a : GL ι L) (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.leviOp a Φ).1 u = W.Υ (GeneralLinearGroup.det a) * ((√(normAbs K (a : Matrix ι ι L).det))⁻¹ : ℝ) *
      Φ.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u) := rfl

/-- The operators `N(B) Φ(u) = ψ(-u* B u) Φ(u)`, for a Hermitian matrix `B`. -/
noncomputable def unipOp (B : selfAdjoint (Matrix ι ι L)) : Module.End ℂ (TestFunction (ι → L)) :=
  TestFunction.weightedComp (fun u ↦ (W.ψ (-hermitianForm K (B : Matrix ι ι L) u) : ℂ))
    ((W.isLocallyConstant_ψ.comp _).comp_continuous (continuous_hermitianForm K _).neg) (.refl _)

/-- The formula for the operators `N(B)`. -/
theorem unipOp_apply (B : selfAdjoint (Matrix ι ι L)) (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.unipOp B Φ).1 u = W.ψ (-hermitianForm K (B : Matrix ι ι L) u) * Φ.1 u := rfl

/-- The operator `N(0)` is the identity. -/
@[simp]
theorem unipOp_zero : W.unipOp (0 : selfAdjoint (Matrix ι ι L)) = 1 :=
  LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by simp [unipOp]

/-- The relation `N(B + B') = N(B) N(B')`. -/
theorem unipOp_add (B B' : selfAdjoint (Matrix ι ι L)) : W.unipOp (B + B') = W.unipOp B * W.unipOp B' :=
  LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by
    simp [unipOp, hermitianForm_add, AddChar.map_add_eq_mul, mul_assoc, add_comm]

/-- Every test function is fixed by the operators `M(a)` for `a` near the identity. -/
theorem eventually_leviOp_apply_eq [DecidableEq ι] (Φ : TestFunction (ι → L)) :
    ∀ᶠ a in 𝓝 (1 : GL ι L), W.leviOp a Φ = Φ := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have h1 : Continuous fun p : GL ι L × (ι → L) ↦ ((p.1⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ p.2 :=
    (Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec continuous_snd
  have h2 : Continuous fun p : GL ι L × (ι → L) ↦ (p.1 : Matrix ι ι L) *ᵥ p.2 :=
    (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
  filter_upwards [Φ.eventually_forall_mul_apply_eq (y₀ := 1)
    (W.isLocallyConstant_leviFactor.comp_continuous continuous_fst) h1 h2
    (fun a u ↦ by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]) (fun u ↦ W.leviFactor_one)
    (fun u ↦ by simp only [inv_one, Units.val_one, one_mulVec])
    (fun u ↦ by simp only [Units.val_one, one_mulVec])] with a ha
  exact compactlySupported.ext ha

/-- Every test function is fixed by the operators `N(B)` for `B` near zero. -/
theorem eventually_unipOp_apply_eq (Φ : TestFunction (ι → L)) :
    ∀ᶠ B in 𝓝 (0 : selfAdjoint (Matrix ι ι L)), W.unipOp B Φ = Φ := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.continuousStar K L
  have h : Continuous fun p : selfAdjoint (Matrix ι ι L) × (ι → L) ↦
      -hermitianForm K (p.1 : Matrix ι ι L) p.2 :=
    ((IsQuadraticEtale.continuous_toBase K L).comp ((continuous_star.comp continuous_snd).dotProduct
      ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec continuous_snd))).neg
  filter_upwards [Φ.eventually_forall_mul_apply_eq (Y := selfAdjoint (Matrix ι ι L)) (y₀ := 0)
    (m := fun p ↦ (W.ψ (-hermitianForm K (p.1 : Matrix ι ι L) p.2) : ℂ))
    ((W.isLocallyConstant_ψ.comp ((↑) : Circle → ℂ)).comp_continuous h) continuous_snd
    continuous_snd (fun B u ↦ rfl) (fun u ↦ by simp) (fun u ↦ rfl) (fun u ↦ rfl)] with B hB
  exact compactlySupported.ext hB

/-- The Fourier transform `F₊ Φ(u) = ∫ Φ(v) ψ(Tr(u* v)) dv` on test functions on `L^ι`, for the measure that is
self-dual for the pairing `ψ(Tr(u* v))`. -/
noncomputable def fourierOp : Module.End ℂ (TestFunction (ι → L)) :=
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace (ι → L) := borel _
  haveI : BorelSpace (ι → L) := ⟨rfl⟩
  haveI := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  compactlySupportedFourier (ψ := W.ψ⁻¹) (AddChar.continuous_inv W.continuous_ψ) (inv_ne_one.2 W.ψ_ne_one)
    (nondegenerate_tracePairing K L ι) (W.ψ.pairingSelfDualMeasure (tracePairing K L ι))

/-- The Fourier transform `F₊` in terms of Mathlib's Fourier integral, for any choice of Borel measurable structures. -/
theorem coe_fourierOp [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (ι → L)] [BorelSpace (ι → L)]
    (Φ : TestFunction (ι → L)) :
    ⇑(W.fourierOp Φ).1 = VectorFourier.fourierIntegral W.ψ⁻¹ (W.ψ.pairingSelfDualMeasure (tracePairing K L ι))
      (tracePairing K L ι) Φ.1 := by
  borelize K (ι → L)
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  exact coe_compactlySupportedFourier_apply (AddChar.continuous_inv W.continuous_ψ) (inv_ne_one.2 W.ψ_ne_one)
    (nondegenerate_tracePairing K L ι) (W.ψ.pairingSelfDualMeasure (tracePairing K L ι)) Φ

/-- The Fourier transform `F₊` as an integral, for any choice of Borel measurable structures. -/
theorem fourierOp_apply [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (ι → L)] [BorelSpace (ι → L)]
    (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.fourierOp Φ).1 u = ∫ v, (W.ψ (tracePairing K L ι u v) : ℂ) * Φ.1 v
      ∂W.ψ.pairingSelfDualMeasure (tracePairing K L ι) := by
  rw [coe_fourierOp, VectorFourier.fourierIntegral]
  simp only [AddChar.inv_apply, neg_neg, tracePairing_comm K _ u, Circle.smul_def, smul_eq_mul]

/-- The operator `𝒲 = c^k F₊`, where `k` is the size of the matrices and `c` the constant of `ψ` and `L`. -/
noncomputable def weylOp : Module.End ℂ (TestFunction (ι → L)) := weilConstant L W.ψ ^ Fintype.card ι • W.fourierOp

end WeilDatum

end Functoriality
