/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Chebotarev.Density
public import Functoriality.Chebotarev.FrobeniusClass
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Functoriality.Chebotarev.DegreeDistribution
import Functoriality.Chebotarev.FixedField
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Chebotarev's theorem for an element that acts faithfully on the constants

Let `M / F` be a finite Galois extension of a global function field, and let `σ` be an element of its Galois group
such that a power of `σ` that fixes the constants of `M` is trivial. Then `M` is an extension of the constants of the
fixed field `E` of `σ`. So the Frobenius element in `M / E` of a place of `E` is determined by the degree of the
place, and the places with Frobenius element `σ` form a residue class of the degree. The equidistribution of the
degrees gives the density of the Frobenius class of `σ`.

* `hasStrongDirichletDensity_frobeniusPlaces_of_cyclic`: the density for the cyclic extension `M / E`.
* `hasStrongDirichletDensity_frobeniusPlaces_of_faithful`: the density for `M / F`.
-/

@[expose] public section

open TauCeti Filter Asymptotics
open scoped Topology

namespace Functoriality

/-- Let `k` be algebraically closed in `F`, let `M / F` be Galois, and let `K` be a finite normal extension of `k` in
`M`. Then every automorphism of `K / k` is the restriction of an automorphism of `M / F`. -/
theorem restrictRestrictAlgEquivMapHom_surjective_of_isIntegrallyClosedIn {k F K M : Type*} [Field k] [Field F]
    [Field K] [Field M] [Algebra k F] [Algebra k K] [Algebra k M] [Algebra F M] [Algebra K M] [IsScalarTower k F M]
    [IsScalarTower k K M] [IsIntegrallyClosedIn k F] [FiniteDimensional k K] [Normal k K] [IsGalois F M] :
    Function.Surjective (IntermediateField.restrictRestrictAlgEquivMapHom k K F M) := by
  -- an element of `K` that is fixed by all restrictions lies in `F`, and it is algebraic over `k`
  refine MonoidHom.range_eq_top.1 (IntermediateField.eq_top_of_fixedField_eq_bot (eq_bot_iff.2 fun x hx ↦ ?_))
  rw [IntermediateField.fixedField_range_restrictRestrictAlgEquivMapHom] at hx
  obtain ⟨y, hy⟩ : ∃ y : F, algebraMap F M y = algebraMap K M x := hx
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 <| isIntegral_algebraMap_iff.1 <|
    hy ▸ (Algebra.IsIntegral.isIntegral (R := k) x).algebraMap
  refine IntermediateField.mem_bot.2 ⟨c, (algebraMap K M).injective ?_⟩
  rw [← hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
  [FiniteDimensional F M]

/-- If the Galois group acts faithfully on the constants of `M`, then `M / F` is unramified. -/
private theorem isUnramified_of_faithful [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    (hM : ∀ τ τ' : M ≃ₐ[F] M, (∀ x : M, IsAlgebraic k x → τ x = τ' x) → τ = τ') (v : Place k F) :
    v.IsUnramified (k' := k) (F' := M) := by
  let K := algebraicClosure k M
  -- `F` and the constants generate `M`, because only the identity fixes both
  have hcomp : constantCompositum F K M = ⊤ :=
    IntermediateField.fixingSubgroup_eq_bot_iff.1 <| eq_bot_iff.2 fun τ hτ ↦ hM τ 1 fun x hx ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ <|
        algebraMap_mem_constantCompositum F K M ⟨x, mem_algebraicClosure_iff.2 hx⟩
  exact isUnramified_of_forall_ramificationIdx_eq_one hF fun P _ ↦ by
    simpa only [Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp (Place.constantsEquiv k K M P)

/-- If moreover `k` is algebraically closed in `F`, then the Frobenius of the constants generates the Galois group. -/
private theorem exists_frobenius_of_faithful [Finite k] (hF : IsFunctionField k F) [IsIntegrallyClosedIn k F]
    [IsGalois F M] (hM : ∀ τ τ' : M ≃ₐ[F] M, (∀ x : M, IsAlgebraic k x → τ x = τ' x) → τ = τ') :
    ∃ φ : M ≃ₐ[F] M, (∀ τ, τ ∈ Subgroup.zpowers φ) ∧
      ∀ (d : ℕ) (x : M), IsAlgebraic k x → (φ ^ d) x = x ^ Nat.card k ^ d := by
  let K := algebraicClosure k M
  have : FiniteDimensional k K := (hF.finite_extension (E := M)).finiteDimensional_algebraicClosure
  have : Finite K := Module.finite_of_finite k
  have := Fintype.ofFinite k
  -- the restriction to the constants is an isomorphism onto a group that the Frobenius generates
  let r := IntermediateField.restrictRestrictAlgEquivMapHom k K F M
  have hr (τ : M ≃ₐ[F] M) (x : K) : (r τ x : M) = τ x :=
    IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply τ x
  have hinj : Function.Injective r := fun τ τ' h ↦ hM τ τ' fun x hx ↦ by
    rw [← hr τ ⟨x, mem_algebraicClosure_iff.2 hx⟩, h, hr]
  obtain ⟨φ, hφ⟩ := restrictRestrictAlgEquivMapHom_surjective_of_isIntegrallyClosedIn (F := F) (M := M)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
  refine ⟨φ, fun τ ↦ ?_, fun d x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).2 (r τ)
    exact ⟨n, hinj (by rw [map_zpow, hφ, ← hn, zpow_natCast])⟩
  · rw [← hr (φ ^ d) ⟨x, mem_algebraicClosure_iff.2 hx⟩, map_pow, hφ, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]
    rfl

/-- Let `M / F` be cyclic with generator `σ`, and suppose that only the trivial power of `σ` fixes the constants of `M`.
Then the places with Frobenius element `σ` have density `1 / [M : F]`. The field `k` need not be the exact field of
constants of `F`. -/
theorem hasStrongDirichletDensity_frobeniusPlaces_of_cyclic [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    {σ : M ≃ₐ[F] M} (hgen : ∀ τ : M ≃ₐ[F] M, τ ∈ Subgroup.zpowers σ)
    (hσ : ∀ i : ℕ, (∀ x : M, IsAlgebraic k x → (σ ^ i) x = x) → σ ^ i = 1) :
    HasStrongDirichletDensity (frobeniusPlaces k M (ConjClasses.mk σ)) (1 / orderOf σ) := by
  -- the exact field of constants of `F`
  let k' := algebraicClosure k F
  have : FiniteDimensional k k' := hF.finiteDimensional_algebraicClosure
  have : Finite k' := Module.finite_of_finite k
  have : IsGlobalFunctionField k' F := ⟨‹_›, hF.algebraicClosure, inferInstance⟩
  -- by the hypothesis, automorphisms that agree on the constants of `M` are equal
  have hM (τ τ' : M ≃ₐ[F] M) (h : ∀ x : M, IsAlgebraic k x → τ x = τ' x) : τ = τ' := by
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hgen (τ'⁻¹ * τ)))
    refine (inv_mul_eq_one.1 (hi ▸ hσ i fun x hx ↦ ?_)).symm
    rw [hi, AlgEquiv.mul_apply, h x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨φ, hφ, hφ'⟩ := exists_frobenius_of_faithful (M := M) hF.algebraicClosure
    fun τ τ' h ↦ hM τ τ' fun x hx ↦ h x (hx.tower_top k')
  -- the Frobenius element at a place above `w` is `φ ^ deg w`, where the degree is the one over `k'`
  have key {P : Place k M} {τ : M ≃ₐ[F] M} (h : IsArithFrobeniusAt τ P) :
      φ ^ (Place.constantsEquiv k k' F (P.restrict k F)).degree = τ := hM _ _ fun x hx ↦ by
    rw [hφ' _ x (hx.tower_top k'), Module.natCard_eq_pow_finrank (K := k) (V := k'), ← pow_mul,
      finrank_mul_degree_constantsEquiv, h.apply_of_isAlgebraic hF hx]
  obtain ⟨u, hu⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hφ σ))
  have horder : orderOf σ = orderOf φ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, orderOf_eq_card_of_forall_mem_zpowers hφ]
  -- so the places with Frobenius element `σ = φ ^ u` are those of degree congruent to `u`
  have hset : frobeniusPlaces k M (ConjClasses.mk σ) =
      {w | (Place.constantsEquiv k k' F w).degree ≡ u [MOD orderOf σ]} := by
    ext w
    have hw := isUnramified_of_faithful hF hM w
    rw [mem_frobeniusPlaces_mk_iff, Set.mem_ofPred_eq, horder, ← pow_eq_pow_iff_modEq, hu]
    refine ⟨fun ⟨_, P, hP, h⟩ ↦ hP ▸ key h, fun h ↦ ⟨hw, ?_⟩⟩
    obtain ⟨P, rfl⟩ := hw.exists_restrict_eq
    obtain ⟨τ, hτ⟩ := exists_isArithFrobeniusAt hF P
    exact ⟨P, rfl, h.symm.trans (key hτ) ▸ hτ⟩
  rw [hset]
  exact hasStrongDirichletDensity_setOf_degree_constantsEquiv_modEq (orderOf_pos σ).ne' u

/-- If only the trivial power of `σ` fixes the constants of `M`, then the places with the Frobenius class of `σ` have
density `1 / |Z(σ)|`, where `Z(σ)` is the centralizer. This is the number of elements of the class divided by the order
of the Galois group. -/
theorem hasStrongDirichletDensity_frobeniusPlaces_of_faithful [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    {σ : M ≃ₐ[F] M} (hσ : ∀ i : ℕ, (∀ x : M, IsAlgebraic k x → (σ ^ i) x = x) → σ ^ i = 1) :
    HasStrongDirichletDensity (frobeniusPlaces k M (ConjClasses.mk σ)) (1 / Nat.card (Subgroup.centralizer {σ})) := by
  -- `σ'` is `σ` as an automorphism over its fixed field `E`
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  let σ' : M ≃ₐ[E] M := σ.toFixedFieldAlgEquiv
  have hres : σ'.restrictScalars F = σ := σ.restrictScalars_toFixedFieldAlgEquiv
  have hgen (τ : M ≃ₐ[E] M) : τ ∈ Subgroup.zpowers σ' := σ.zpowers_toFixedFieldAlgEquiv_eq_top ▸ Subgroup.mem_top τ
  have hpow (i : ℕ) : (σ' ^ i).restrictScalars F = σ ^ i := by
    rw [← AlgEquiv.restrictScalarsHom_apply, map_pow, AlgEquiv.restrictScalarsHom_apply, hres]
  have hσ' (i : ℕ) (hi : ∀ x : M, IsAlgebraic k x → (σ' ^ i) x = x) : σ' ^ i = 1 :=
    AlgEquiv.restrictScalars_injective F <| (hpow i).trans <| hσ i fun x hx ↦ hpow i ▸ hi x hx
  have h := (hasStrongDirichletDensity_frobeniusPlaces_of_cyclic (hF.finite_extension (E := E)) hgen
    hσ').frobeniusPlaces_restrictScalars hF hgen
  rwa [hres, mul_one_div_cancel (Nat.cast_ne_zero.2 (orderOf_pos σ').ne')] at h

end Functoriality
