/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.IntegerRing
public import Functoriality.WeilRepresentation.LocalTopology
public import Functoriality.WeilRepresentation.Operators
public import Functoriality.WeilRepresentation.Schroedinger
public import TauCeti.NumberTheory.LocalField.AddChar.Conductor
public import TauCeti.NumberTheory.LocalField.Lattice
import Functoriality.WeilRepresentation.Relations
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.NumberTheory.LocalField.AddChar.DualLattice
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.GaussSum
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The Weil operators at unramified places

Let `L` be a quadratic étale algebra over a nonarchimedean local field `K`. The characteristic function of the lattice
`𝒪_L^k` of integral vectors is a test function (`integralIndicator K L ι`). This file proves that it is fixed

* by the points of the Heisenberg group with integral entries, if the additive character `ψ` is trivial on the ring of
  integers `𝒪_K` of `K` (`schroedinger_integralIndicator`),
* by the operator `𝒲`, if `L` is unramified over `K` and the conductor of `ψ` is `𝒪_K`
  (`WeilDatum.weylOp_integralIndicator`). In this case the constant `c` is `1` (`weilConstant_eq_one_of_etale`), and
  the Fourier transform `F₊` also fixes this function (`WeilDatum.fourierOp_integralIndicator`).

The conductor of `ψ` is `𝒪_K` if `ψ` is trivial on `𝒪_K` and on no larger fractional ideal. In terms of TauCeti, this is
the condition `ψ.conductorExponent = 0`. The algebra `L` is unramified if its ring of integers is étale over `𝒪_K`; this
includes the split algebra. Then `𝒪_L^k` is its own dual lattice for the pairing `ψ(Tr(u* v))`
(`characterAnnihilator_integralLattice`).

The fixed vectors of the group are the subject of `Functoriality.WeilRepresentation.IntegralPoints`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 219–224).
-/

@[expose] public section

open Functoriality.IsQuadraticEtale LocallyConstant Matrix MeasureTheory Module Submodule TauCeti ValuativeRel

namespace Functoriality

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L] [IsModuleTopology K L]
  [Fintype ι]

/-! ### The characteristic function of the integral vectors -/

variable (K L ι) in
/-- The characteristic function of the lattice of integral vectors in `L^ι`, as a test function. -/
noncomputable def integralIndicator : TestFunction (ι → L) :=
  haveI := IsQuadraticEtale.t2Space K L
  letI C : TopologicalSpace.CompactOpens (ι → L) :=
    ⟨⟨integralLattice K L ι, IsFullLattice.isCompact _⟩, IsFullLattice.isOpen _⟩
  ⟨compactOpenIndicator C 1, compactOpenIndicator_mem_compactlySupported C 1⟩

/-- The values of the characteristic function of the integral vectors. -/
theorem integralIndicator_apply (u : ι → L) :
    (integralIndicator K L ι).1 u = (integralLattice K L ι : Set (ι → L)).indicator 1 u := by
  have := IsQuadraticEtale.t2Space K L
  exact congrFun (coe_compactOpenIndicator _ (1 : ℂ)) u

/-- The value at an integral vector is `1`. -/
theorem integralIndicator_apply_of_mem {u : ι → L} (hu : u ∈ integralLattice K L ι) :
    (integralIndicator K L ι).1 u = 1 := by
  rw [integralIndicator_apply, Set.indicator_of_mem hu, Pi.one_apply]

/-- The value at a vector that is not integral is `0`. -/
theorem integralIndicator_apply_of_notMem {u : ι → L} (hu : u ∉ integralLattice K L ι) :
    (integralIndicator K L ι).1 u = 0 := by
  rw [integralIndicator_apply, Set.indicator_of_notMem hu]

/-- **Integral points of the Heisenberg group.** If `ψ` is trivial on the ring of integers of `K`, then the elements
`(w, z)` of the Heisenberg group with integral entries fix the characteristic function of the integral vectors. -/
theorem schroedinger_integralIndicator [DecidableEq ι] {ψ : AddChar K Circle} (hψ : IsLocallyConstant ψ)
    (h0 : ∀ ⦃a⦄, a ∈ 𝒪[K] → ψ a = 1) {h : UnitaryHeisenberg ι L} (hw : ∀ i, h.vec i ∈ integerRing K L)
    (hz : h.scalar ∈ integerRing K L) :
    schroedinger ι L ψ hψ h (integralIndicator K L ι) = integralIndicator K L ι := by
  have hx : h.vec ∘ Sum.inl ∈ integralLattice K L ι := mem_integralLattice.2 fun i ↦ hw _
  have hy : h.vec ∘ Sum.inr ∈ integralLattice K L ι := mem_integralLattice.2 fun i ↦ hw _
  refine compactlySupported.ext fun u ↦ ?_
  rw [schroedinger_apply]
  by_cases hu : u ∈ integralLattice K L ι
  · -- at an integral vector the phase is integral, so the value of `ψ` is one
    have hphase : h.phase K u ∈ 𝒪[K] := by
      rw [← algebraMap_mem_integerRing_iff (L := L), UnitaryHeisenberg.algebraMap_phase]
      exact add_mem (add_mem hz (star_dotProduct_mem_integerRing hy (add_mem hu hx)))
        (star_dotProduct_mem_integerRing hu hy)
    rw [h0 hphase, integralIndicator_apply_of_mem hu, integralIndicator_apply_of_mem (add_mem hu hx), Circle.coe_one,
      one_mul]
  · -- a vector that is not integral stays so after the translation by an integral vector
    rw [integralIndicator_apply_of_notMem hu,
      integralIndicator_apply_of_notMem fun h ↦ hu ((add_mem_cancel_right hx).1 h), mul_zero]

/-! ### Unramified algebras -/

/-- If the conductor of `ψ` is the ring of integers of `K`, then `ψ` is trivial on the integers. -/
private theorem addChar_eq_one_of_mem_integer {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h0 : ψ.conductorExponent = 0) {a : K} (ha : a ∈ 𝒪[K]) : ψ a = 1 :=
  (AddChar.forall_eq_one_iff_neg_conductorExponent_le (AddChar.setOf_eq_one_mem_nhds_zero hψ) h1 0).2
    (by rw [h0, neg_zero]) a (by rw [zpow_zero]; exact ha)

section Unramified

variable [Algebra.Etale 𝒪[K] (integerRing K L)]

omit [TopologicalSpace L] [IsModuleTopology K L] in
/-- If the conductor of `ψ` is the ring of integers of `K`, then an element `y` of an unramified algebra `L` is integral
as soon as `ψ(Tr(x* y)) = 1` for all integral elements `x` of `L`. -/
private theorem mem_integerRing_of_forall_addChar_eq_one {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h0 : ψ.conductorExponent = 0) {y : L}
    (h : ∀ x ∈ integerRing K L, ψ (Algebra.trace K L (star x * y)) = 1) : y ∈ integerRing K L := by
  have h2 : y ∈ (Subalgebra.toSubmodule (integerRing K L)).characterAnnihilator ψ (Algebra.traceForm K L) :=
    Submodule.mem_characterAnnihilator.2 fun x hx ↦ by simpa using h (star x) (star_mem_integerRing hx)
  rw [mem_characterAnnihilator_iff_valuation_le (AddChar.setOf_eq_one_mem_nhds_zero hψ) h1, h0, neg_zero,
    zpow_zero] at h2
  exact mem_integerRing_of_forall_trace_mem_integer h2

omit [TopologicalSpace L] [IsModuleTopology K L] in
/-- **The lattice of integral vectors is its own dual lattice.** If `L` is unramified over `K` and the conductor of `ψ`
is the ring of integers of `K`, then a vector `v` is integral if and only if `ψ(Tr(u* v)) = 1` for all integral vectors
`u`. -/
theorem characterAnnihilator_integralLattice {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h0 : ψ.conductorExponent = 0) :
    (integralLattice K L ι).characterAnnihilator ψ (tracePairing K L ι) = integralLattice K L ι := by
  classical
  refine Submodule.ext fun v ↦ Submodule.mem_characterAnnihilator.trans ⟨fun h ↦ mem_integralLattice.2 fun i ↦ ?_,
    fun hv u hu ↦ addChar_eq_one_of_mem_integer hψ h1 h0 (trace_mem_integer (star_dotProduct_mem_integerRing hu hv))⟩
  -- the entry `v i` is tested with the vectors that have only one nonzero entry
  refine mem_integerRing_of_forall_addChar_eq_one hψ h1 h0 fun x hx ↦ ?_
  have hu : Pi.single i x ∈ integralLattice K L ι := mem_integralLattice.2 fun j ↦ by
    obtain rfl | hj := eq_or_ne j i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      exact zero_mem _
  simpa only [tracePairing_apply, ← Pi.single_star, single_dotProduct] using h _ hu

omit [TopologicalSpace L] [IsModuleTopology K L] in
/-- If `L` is unramified over `K` and the conductor of `ψ` is the ring of integers of `K`, then `c = 1`. -/
theorem weilConstant_eq_one_of_etale {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (h0 : ψ.conductorExponent = 0) : weilConstant L ψ = 1 := by
  borelize K
  let _ : TopologicalSpace L := moduleTopology K L
  have : IsModuleTopology K L := ⟨rfl⟩
  have := isTopologicalRing K L
  -- the norm form `Q` and the lattice `U` of integers in the coordinates of a basis
  let b := finBasis K L
  let Q := (normForm K L).comp b.equivFun.symm.toLinearMap
  have hQ : (QuadraticMap.polarBilin Q).Nondegenerate :=
    (QuadraticMap.isometryEquivOfCompLinearEquiv _ _).nondegenerate_polarBilin_iff.1
      (nondegenerate_polarBilin_normForm K L)
  let U : AddSubgroup (Fin (finrank K L) → K) :=
    (Subalgebra.toSubmodule (integerRing K L)).toAddSubgroup.comap b.equivFun.symm.toLinearMap.toAddMonoidHom
  have hUo : IsOpen (U : Set (Fin (finrank K L) → K)) :=
    (IsFullLattice.isOpen (Subalgebra.toSubmodule (integerRing K L))).preimage
      (IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap)
  -- the character `ψ ∘ Q` is trivial on `U`, and the dual lattice of `U` for the polar form of `Q` is contained in `U`
  have hU {x : Fin (finrank K L) → K} (hx : x ∈ U) : ψ (Q x) = 1 :=
    addChar_eq_one_of_mem_integer hψ h1 h0 (norm_mem_integer hx)
  have hA {x : Fin (finrank K L) → K} (hx : x ∈ U.characterAnnihilator ψ (QuadraticMap.polarBilin Q)) : x ∈ U := by
    refine mem_integerRing_of_forall_addChar_eq_one hψ h1 h0 fun y hy ↦ ?_
    have h := AddSubgroup.mem_characterAnnihilator.1 hx (b.equivFun y) <| by
      change b.equivFun.symm (b.equivFun y) ∈ integerRing K L
      rwa [LinearEquiv.symm_apply_apply]
    rwa [QuadraticMap.polarBilin_comp, LinearMap.compl₁₂_apply, QuadraticMap.polarBilin_apply_apply, polar_normForm,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
  -- so `c` is the volume of the dual lattice up to a positive factor, and it has absolute value one
  have hAm := (AddChar.isCompact_characterAnnihilator_polarBilin hψ h1 hQ hUo).isClosed.measurableSet
  have h := AddChar.weilIndex_eq_setIntegral_characterAnnihilator hψ h1 hQ hUo fun x ↦ hU
  rw [setIntegral_congr_fun (g := fun _ ↦ 1) hAm fun x hx ↦ by simp [hU (hA hx)], setIntegral_const,
    ← weilConstant_eq hψ h1 b, Complex.real_smul, mul_one, ← Complex.ofReal_mul] at h
  have h2 := norm_weilConstant (L := L) hψ h1
  rw [h, Complex.norm_of_nonneg (by positivity)] at h2
  rw [h, h2, Complex.ofReal_one]

namespace WeilDatum

variable (W : WeilDatum K L) (h0 : W.ψ.conductorExponent = 0)
include h0

omit [StarRing L] [IsQuadraticEtale K L] [IsModuleTopology K L] [Algebra.Etale 𝒪[K] (integerRing K L)] in
/-- If the conductor of `ψ` is the ring of integers of `K`, then `ψ` is trivial on the integers. -/
theorem ψ_eq_one_of_mem_integer {a : K} (ha : a ∈ 𝒪[K]) : W.ψ a = 1 :=
  addChar_eq_one_of_mem_integer W.continuous_ψ W.ψ_ne_one h0 ha

/-- If `L` is unramified over `K` and the conductor of `ψ` is the ring of integers of `K`, then the Fourier transform
`F₊` fixes the characteristic function of the integral vectors. -/
theorem fourierOp_integralIndicator : W.fourierOp (integralIndicator K L ι) = integralIndicator K L ι := by
  have := isTopologicalRing K L
  borelize K (ι → L)
  have := AddChar.isAddHaarMeasure_pairingSelfDualMeasure W.ψ (nondegenerate_tracePairing K L ι)
  -- the lattice is its own dual, so `F₊` multiplies its characteristic function by its volume `r`
  obtain ⟨r, hr, hF⟩ : ∃ r : ℝ, 0 ≤ r ∧ W.fourierOp (integralIndicator K L ι) = (r : ℂ) • integralIndicator K L ι := by
    refine ⟨(W.ψ.pairingSelfDualMeasure (tracePairing K L ι)).real (integralLattice K L ι), measureReal_nonneg,
      compactlySupported.ext fun u ↦ ?_⟩
    have h1 : ⇑(integralIndicator K L ι).1 =
        ((integralLattice K L ι).toAddSubgroup : Set (ι → L)).indicator fun _ ↦ (1 : ℂ) :=
      funext integralIndicator_apply
    rw [W.coe_fourierOp, h1, VectorFourier.fourierIntegral_indicator_addSubgroup _ _ _
      (IsFullLattice.isOpen (integralLattice K L ι)).measurableSet, ← Submodule.toAddSubgroup_characterAnnihilator,
      characterAnnihilator_integralLattice (AddChar.continuous_inv W.continuous_ψ) (inv_ne_one.2 W.ψ_ne_one)
        (by rw [AddChar.conductorExponent_inv, h0])]
    change _ = ((_ : ℝ) : ℂ) * (integralIndicator K L ι).1 u
    rw [h1, ← Set.indicator_const_mul]
    simp only [mul_one, Complex.real_smul]
    rfl
  -- by Fourier inversion the square of the volume is one
  have h1 := W.fourierOp_fourierOp_apply (integralIndicator K L ι) 0
  rw [hF, map_smul, hF, neg_zero] at h1
  replace h1 : (r : ℂ) * (r * (integralIndicator K L ι).1 0) = (integralIndicator K L ι).1 0 := h1
  rw [integralIndicator_apply_of_mem (zero_mem _), mul_one, ← Complex.ofReal_mul, Complex.ofReal_eq_one, ← sq,
    pow_eq_one_iff_of_nonneg hr two_ne_zero] at h1
  rw [hF, h1, Complex.ofReal_one, one_smul]

/-- If `L` is unramified over `K` and the conductor of `ψ` is the ring of integers of `K`, then the operator `𝒲` fixes
the characteristic function of the integral vectors. -/
theorem weylOp_integralIndicator : W.weylOp (integralIndicator K L ι) = integralIndicator K L ι := by
  rw [weylOp, weilConstant_eq_one_of_etale W.continuous_ψ W.ψ_ne_one h0, one_pow, one_smul,
    W.fourierOp_integralIndicator h0]

end WeilDatum

end Unramified

end Functoriality
