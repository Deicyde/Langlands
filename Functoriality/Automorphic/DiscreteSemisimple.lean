/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Functoriality.Automorphic.Admissible
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Subrepresentation.Orthogonal
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Semisimplicity of spaces of functions on the quotient by a discrete subgroup

Let `T` be a locally compact totally disconnected group whose topology has a countable basis, for example the group of
adelic points of an algebraic group over a global function field, and let `Δ` be a discrete subgroup of `T`. This file
shows that an admissible space `S` of functions on `T`, with right translation as the action of `T`, is a semisimple
representation if

* the functions in `S` have compact support modulo `Δ`, and
* the products `φ(x) conj(ψ(x)) ν(x)` for `φ, ψ ∈ S` are invariant under left translation by `Δ`, for a continuous
  homomorphism `ν` from `T` to the positive real numbers.

For `ν = 1` these are for instance the functions on which `Δ` acts by a unitary character. The factor `ν` is there for
the characters `χ` of `Δ` that are not unitary: they are allowed if `|χ|⁻²` is the restriction to `Δ` of such a
homomorphism `ν`.

## The proof

* **The inner product** (`exists_core_of_discrete`). The integral of `conj(φ) ψ ν` over a fundamental domain for `Δ`,
  with respect to a Haar measure of `T`, is an inner product on `S`. Right translation by `g` multiplies it by a
  positive number, the product of the value of the modular character of `T` at `g` and `ν(g)⁻¹`. In particular the inner
  product is invariant if `ν` is the modular character of `T`, for example if `T` is unimodular and `ν = 1`.
* **Complements** (`isSemisimpleRepresentation_of_core`). Let `ρ` be an admissible representation of `T` with an inner
  product that all `ρ g` preserve up to a factor. The orthogonal complement of a subrepresentation `W` is a
  subrepresentation. To see that it is a complement, let `v` be a vector that is fixed by the compact open subgroup `U`.
  The space of the vectors that are fixed by `U` has finite dimension, so `v = w + u`, where `w ∈ W` and `u` are fixed
  by `U`, and `u` is orthogonal to all vectors in `W` that are fixed by `U`. The projection onto the `U`-fixed vectors
  by averaging preserves `W` and is self-adjoint, so `u` is orthogonal to `W`.
-/

@[expose] public section

open MeasureTheory Representation TauCeti
open scoped ComplexConjugate NNReal Pointwise

namespace Functoriality

/-- **An admissible representation with an inner product that is preserved up to a factor is semisimple.** The factor
may depend on the group element. If `V` is not `0`, it is a homomorphism to the positive real numbers, and it is `1` on
compact subgroups because the representation is smooth. So there is no need to assume that it is continuous. -/
theorem isSemisimpleRepresentation_of_core {T V : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [LocallyCompactSpace T] [TotallyDisconnectedSpace T] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ T V}
    [ρ.IsAdmissible] (c : InnerProductSpace.Core ℂ V)
    (hc : ∀ g, ∃ r : ℂ, ∀ v w, c.inner (ρ g v) (ρ g w) = r * c.inner v w) : ρ.IsSemisimpleRepresentation := by
  choose r hr using hc
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  -- the inner product as a sesquilinear form, and the orthogonal complement of a subrepresentation `W`
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := innerₛₗ ℂ
  refine ⟨fun W ↦ ⟨W.leftOrthogonal B hr, ?_⟩⟩
  rw [← Subrepresentation.isCompl_toSubmodule, isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
  refine ⟨fun v hv hv' ↦ inner_self_eq_zero.1 (Subrepresentation.mem_leftOrthogonal.1 hv' v hv), fun v _ ↦ ?_⟩
  obtain rfl | hv := eq_or_ne v 0
  · exact zero_mem _
  -- let `v` be fixed by the compact open subgroup `U`; then the elements of `U` preserve the inner product
  obtain ⟨U, hU, hUv⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 (IsSmooth.mem_smoothVectors (ρ := ρ) v)
  have hr1 (u : U) : r u = 1 := by
    have h := hr u v v
    rw [mem_stabilizer.1 (hUv u.2)] at h
    exact mul_right_cancel₀ (fun h0 ↦ hv (inner_self_eq_zero.1 h0)) (h.symm.trans (one_mul _).symm)
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  let σ : Representation ℂ U V := ρ.comp (U : Subgroup T).subtype
  have : σ.IsSmooth := IsSmooth.comp continuous_subtypeVal
  have hσ : HasUnitProOrder ℂ U := hasUnitProOrder_complex U
  -- `v = w + u`, where `w ∈ W` is fixed by `U` and `u` is orthogonal to all such vectors
  have : FiniteDimensional ℂ (invariants σ) := IsAdmissible.finite_invariants U hU
  have : FiniteDimensional ℂ (W.toSubmodule ⊓ invariants σ : Submodule ℂ V) :=
    Submodule.finiteDimensional_inf_right _ _
  obtain ⟨w, ⟨hw, hwU⟩, u, hu, rfl⟩ := (W.toSubmodule ⊓ invariants σ).exists_add_mem_mem_orthogonal v
  refine Submodule.add_mem_sup hw (Subrepresentation.mem_leftOrthogonal.2 fun x hx ↦ ?_)
  have huU : u ∈ invariants σ :=
    add_sub_cancel_left w u ▸ sub_mem (mem_invariants_comp_subtype_iff.2 hUv) hwU
  -- averaging over `U` is self-adjoint and preserves `W`, so `u` is orthogonal to `W`
  have h : B u x = B u (σ.smoothAverage hσ x) := by
    have := σ.isSelfAdjoint_smoothAverage hσ B (fun k y z ↦ (hr k y z).trans (by rw [hr1, one_mul]; rfl)) x u
    simpa [σ.smoothAverage_apply_of_mem_invariants hσ huU] using this.symm
  rw [h]
  exact Submodule.inner_left_of_mem_orthogonal (K := W.toSubmodule ⊓ invariants σ)
    ⟨σ.smoothAverage_apply_mem hσ (W.res _) hx, σ.smoothAverage_apply_mem_invariants hσ x⟩ hu

section Discrete

variable {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T]

/-- A continuous `Δ`-invariant function with compact support modulo `Δ` is integrable on a fundamental domain. -/
private theorem integrableOn_of_isFundamentalDomain [MeasurableSpace T] [BorelSpace T] {Δ : Subgroup T}
    [DiscreteTopology Δ] {D : Set T} (hD : IsFundamentalDomain Δ D (.haar : Measure T)) {f : T → ℂ}
    (hf : Continuous f) (hfΔ : ∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) {C : Set T} (hC : IsCompact C)
    (hfC : ∀ x, f x ≠ 0 → ∃ δ ∈ Δ, δ * x ∈ C) : IntegrableOn f D .haar := by
  have : Countable Δ := countable_of_Lindelof_of_discrete
  -- `f` is bounded, because its values are `0` and the values on `C`
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  have hM' (x : T) : ‖f x‖ ≤ max M 0 := by
    by_cases hx : f x = 0
    · simp [hx]
    · obtain ⟨δ, hδ, h⟩ := hfC x hx
      exact hfΔ δ hδ x ▸ (hM _ h).trans (le_max_left _ _)
  -- the part of `D` in the translates of `C` has finite measure
  have h : IntegrableOn f ((⋃ g : Δ, g • C) ∩ D) .haar :=
    .of_bound ((hD.measure_iUnion_smul_inter_le C).trans_lt hC.measure_lt_top) hf.aestronglyMeasurable _
      (.of_forall hM')
  refine h.of_ae_sdiff_eq_zero hD.nullMeasurableSet (.of_forall fun x hx ↦ by_contra fun hne ↦ ?_)
  obtain ⟨δ, hδ, h⟩ := hfC x hne
  exact hx.2 ⟨Set.mem_iUnion.2 ⟨⟨δ, hδ⟩⁻¹, Set.mem_inv_smul_set_iff.2 h⟩, hx.1⟩

/-- Right translation by `g` multiplies integrals of `Δ`-invariant functions over `D` by the modular character. -/
private theorem setIntegral_mul_right_eq_modularCharacter_mul [MeasurableSpace T] [BorelSpace T] {Δ : Subgroup T}
    [DiscreteTopology Δ] {D : Set T} (hD : IsFundamentalDomain Δ D (.haar : Measure T)) {f : T → ℂ}
    (hfΔ : ∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) (g : T) :
    ∫ x in D, f (x * g) ∂.haar = (Measure.modularCharacter g : ℝ) * ∫ x in D, f x ∂.haar := by
  have : Countable Δ := countable_of_Lindelof_of_discrete
  -- `D g` is a fundamental domain, too
  have hDg : IsFundamentalDomain Δ ((· * g⁻¹) ⁻¹' D) (.haar : Measure T) :=
    hD.preimage_of_equiv (Measure.quasiMeasurePreserving_mul_right_of_regular _ g⁻¹) Function.bijective_id
      fun δ x ↦ smul_mul_assoc δ x g⁻¹
  have h := (measurableEmbedding_mulRight g).setIntegral_map (μ := .haar) f ((· * g⁻¹) ⁻¹' D)
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular, Measure.restrict_smul, integral_smul_nnreal_measure,
    hDg.setIntegral_eq hD fun δ ↦ hfΔ δ δ.2] at h
  simpa [Set.preimage_preimage, NNReal.smul_def] using h.symm

variable (Δ : Subgroup T) [DiscreteTopology Δ] {S : Subrepresentation (rightTranslation T)} {ν : T →* ℝ≥0}

/-- **The inner product on functions with compact support modulo a discrete subgroup** `Δ` of the locally compact group
`T`, whose topology has a countable basis. Let `S` be a space of continuous functions on `T` that is stable under right
translation, and let `ν` be a continuous homomorphism from `T` to the positive real numbers. If the functions in `S`
have compact support modulo `Δ`, and the functions `φ conj(ψ) ν` with `φ, ψ ∈ S` are invariant under left translation by
`Δ`, then `S` has an inner product such that right translation by `g` multiplies it by the product of `ν(g)⁻¹` and the
value at `g` of the modular character of `T`. -/
theorem exists_core_of_discrete [T2Space T] (hS : ∀ φ ∈ S, Continuous φ) (hν : Continuous ν)
    (hinv : ∀ φ ∈ S, ∀ ψ ∈ S, ∀ δ ∈ Δ, ∀ x, φ (δ * x) * conj (ψ (δ * x)) * (ν δ : ℝ) = φ x * conj (ψ x))
    (hsupp : ∀ φ ∈ S, ∃ C : Set T, IsCompact C ∧ ∀ x, φ x ≠ 0 → ∃ δ ∈ Δ, δ * x ∈ C) :
    ∃ c : InnerProductSpace.Core ℂ S.toSubmodule, ∀ g v w,
      c.inner (S.toRepresentation g v) (S.toRepresentation g w) =
        ((Measure.modularCharacter g * (ν g)⁻¹ : ℝ≥0) : ℝ) * c.inner v w := by
  borelize T
  have : Countable Δ := countable_of_Lindelof_of_discrete
  obtain ⟨D, -, hD⟩ := Δ.exists_isFundamentalDomain_mul_left .haar
  have hν0 (x : T) : ν x ≠ 0 := fun h ↦ by simpa [h] using map_mul ν x x⁻¹
  -- the inner product of `φ` and `ψ` is the integral over `D` of the function `F φ ψ`, which is invariant under `Δ`
  let F (φ ψ : T → ℂ) (x : T) : ℂ := conj (φ x) * ψ x * (ν x : ℝ)
  have hFc (φ ψ : S.toSubmodule) : Continuous (F φ ψ) := by
    have h1 := hS φ φ.2
    have h2 := hS ψ ψ.2
    fun_prop
  have hFΔ (φ ψ : S.toSubmodule) (δ : T) (hδ : δ ∈ Δ) (x : T) : F φ ψ (δ * x) = F φ ψ x := by
    simp only [F, map_mul, NNReal.coe_mul, Complex.ofReal_mul]
    linear_combination (ν x : ℂ) * hinv ψ ψ.2 φ φ.2 δ hδ x
  have hFi (φ ψ : S.toSubmodule) : IntegrableOn (F φ ψ) D .haar := by
    obtain ⟨C, hC, hφC⟩ := hsupp φ φ.2
    exact integrableOn_of_isFundamentalDomain hD (hFc φ ψ) (hFΔ φ ψ) hC fun x hx ↦ hφC x fun h ↦ hx (by simp [F, h])
  -- the values of `F φ φ = |φ|² ν` are real and not negative
  have hF (φ : S.toSubmodule) (x : T) : F φ φ x = ((‖φ.1 x‖ ^ 2 * ν x : ℝ) : ℂ) := by
    simp [F, Complex.conj_mul']
  have hF' (φ : S.toSubmodule) : ∫ x in D, F φ φ x ∂.haar = (∫ x in D, ‖φ.1 x‖ ^ 2 * ν x ∂.haar : ℝ) := by
    simp only [hF]
    exact integral_ofReal
  -- translation by `g` moves the fundamental domain
  have hFg (g : T) (φ ψ : S.toSubmodule) :
      ∫ x in D, F (S.toRepresentation g φ) (S.toRepresentation g ψ) x ∂.haar =
        ((Measure.modularCharacter g * (ν g)⁻¹ : ℝ≥0) : ℝ) * ∫ x in D, F φ ψ x ∂.haar := by
    have h (x : T) : F (S.toRepresentation g φ) (S.toRepresentation g ψ) x = (ν g : ℂ)⁻¹ * F φ ψ (x * g) := by
      have h0 : (ν g : ℂ) ≠ 0 := by simpa using hν0 g
      simp only [F, Subrepresentation.coe_toRepresentation_apply, rightTranslation_apply, map_mul, NNReal.coe_mul,
        Complex.ofReal_mul]
      field_simp
    simp only [h]
    rw [integral_const_mul, setIntegral_mul_right_eq_modularCharacter_mul hD (hFΔ φ ψ) g]
    push_cast
    ring
  refine ⟨{
    inner φ ψ := ∫ x in D, F φ ψ x ∂.haar
    conj_inner_symm φ ψ := ?_
    re_inner_nonneg φ := ?_
    add_left φ₁ φ₂ ψ := ?_
    smul_left φ ψ r := ?_
    definite φ hφ := ?_ }, hFg⟩
  · rw [← integral_conj]
    congr with x
    simp [F, mul_comm]
  · rw [hF']
    exact integral_nonneg fun x ↦ by positivity
  · rw [← integral_add (hFi φ₁ ψ) (hFi φ₂ ψ)]
    congr with x
    simp [F, add_mul]
  · rw [← integral_const_mul]
    congr with x
    simp [F, mul_assoc]
  · -- `F φ φ` vanishes almost everywhere on `D`, so almost everywhere on `T`, so everywhere because it is continuous
    have hi : IntegrableOn (fun x ↦ ‖φ.1 x‖ ^ 2 * (ν x : ℝ)) D .haar :=
      (hFi φ φ).re.congr (.of_forall fun x ↦ congrArg Complex.re (hF φ x))
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hi).1
      (Complex.ofReal_eq_zero.1 ((hF' φ).symm.trans hφ))
    have h2 : ∀ᵐ x ∂(.haar : Measure T), F φ φ x = 0 :=
      hD.ae_of_ae_restrict (fun δ x ↦ (hFΔ φ φ δ δ.2 x).congr_left) (h1.mono fun x hx ↦ by simpa [hF] using hx)
    have h3 := ((hFc φ φ).ae_eq_iff_eq .haar continuous_const).1 h2
    ext x
    simpa [F, hν0] using congrFun h3 x

/-- **Semisimplicity of spaces of functions with compact support modulo a discrete subgroup** `Δ` of the locally compact
totally disconnected group `T`, whose topology has a countable basis. Let `S` be an admissible space of functions on `T`
that have compact support modulo `Δ`, and let `ν` be a continuous homomorphism from `T` to the positive real numbers
such that the functions `φ conj(ψ) ν` with `φ, ψ ∈ S` are invariant under left translation by `Δ`. Then `S` is a
semisimple representation of `T`. -/
theorem isSemisimpleRepresentation_of_discrete [TotallyDisconnectedSpace T] (hS : S.toRepresentation.IsAdmissible)
    (hν : Continuous ν)
    (hinv : ∀ φ ∈ S, ∀ ψ ∈ S, ∀ δ ∈ Δ, ∀ x, φ (δ * x) * conj (ψ (δ * x)) * (ν δ : ℝ) = φ x * conj (ψ x))
    (hsupp : ∀ φ ∈ S, ∃ C : Set T, IsCompact C ∧ ∀ x, φ x ≠ 0 → ∃ δ ∈ Δ, δ * x ∈ C) :
    S.toRepresentation.IsSemisimpleRepresentation := by
  -- the functions in `S` are invariant under right translation by open subgroups, so they are locally constant
  have hcont (φ : T → ℂ) (hφ : φ ∈ S) : Continuous φ :=
    (isLocallyConstant_of_le_rightTranslationStabilizer (IsSmooth.isOpen_stabilizer (ρ := S.toRepresentation) ⟨φ, hφ⟩)
      fun u hu ↦ mem_rightTranslationStabilizer.2 fun x ↦
        congrFun (congrArg Subtype.val (mem_stabilizer.1 hu)) x).continuous
  obtain ⟨c, hc⟩ := exists_core_of_discrete Δ hcont hν hinv hsupp
  exact isSemisimpleRepresentation_of_core c fun g ↦ ⟨_, hc g⟩

end Discrete

end Functoriality
