/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Smooth.Locus

/-!
# Smoothness of almost all fibres

An algebra of finite type over a noetherian domain with a smooth generic fibre is smooth after inverting one element.
-/

@[expose] public section

open scoped TensorProduct

namespace Functoriality

universe u

/-- Let `A` be an algebra of finite type over a noetherian domain `O` whose generic fibre is smooth. There is a nonzero
element `s` of `O` such that the base change of `A` to every `O`-algebra in which `s` is invertible is smooth. -/
theorem exists_forall_smooth_baseChange {O : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O] (K : Type u)
    [Field K] [Algebra O K] [IsFractionRing O K] (A : Type u) [CommRing A] [Algebra O A] [Algebra.FiniteType O A]
    (h : Algebra.Smooth K (K ⊗[O] A)) :
    ∃ s : O, s ≠ 0 ∧ ∀ (R : Type u) [CommRing R] [Algebra O R], IsUnit (algebraMap O R s) →
      Algebra.Smooth R (R ⊗[O] A) := by
  have : Algebra.FinitePresentation O A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  -- The complement of the smooth locus of `A` is the zero locus of an ideal `I`.
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (Algebra.isOpen_smoothLocus (R := O) (A := A)).isClosed_compl
  -- `K ⊗ A` is a localization of `A` and formally smooth over `O`, so `I` generates the unit ideal in it.
  let _ : Algebra A (K ⊗[O] A) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors O)
  have : Algebra.FormallySmooth O K := .of_isLocalization (nonZeroDivisors O)
  have : Algebra.FormallySmooth O (K ⊗[O] A) := .comp O K _
  have hK : I.map (algebraMap A (K ⊗[O] A)) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hne
    let q := PrimeSpectrum.comap (algebraMap A (K ⊗[O] A)) ⟨m, hm.isPrime⟩
    have hq : q ∈ (Algebra.smoothLocus O A)ᶜ := hI ▸ Ideal.map_le_iff_le_comap.mp hIm
    have : IsLocalization.AtPrime (Localization.AtPrime m) q.asIdeal :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ m
    exact hq (.of_equiv ((IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime m) _).restrictScalars O))
  -- So `I` contains a nonzero element `s` of `O`, and `A[1/s]` is smooth over `O`.
  obtain ⟨_, ⟨s, hs, rfl⟩, hsI⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M (K ⊗[O] A) I 1).mp
    (hK ▸ Submodule.mem_top)
  rw [mul_one] at hsI
  have hsm : Algebra.Smooth O (Localization.Away (algebraMap O A s)) := by
    rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth, ← compl_compl (Algebra.smoothLocus O A), hI]
    exact fun p hp hpI ↦ hp (hpI hsI)
  refine ⟨s, nonZeroDivisors.ne_zero hs, fun R _ _ hsR ↦ ?_⟩
  -- If `s` is invertible in `R`, then the base change of `A` to `R` is that of `A[1/s]`.
  have : IsLocalization ((Submonoid.powers (algebraMap O A s)).map
      (Algebra.TensorProduct.includeRight : A →ₐ[O] R ⊗[O] A)) (R ⊗[O] A) := by
    refine .of_le_isUnit ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [IsUnit.mem_submonoid_iff, map_pow, AlgHom.commutes, IsScalarTower.algebraMap_apply O R]
    exact (hsR.map _).pow n
  exact .of_equiv (IsLocalization.tensorProductEquivOfMapIncludeRight O R (.powers (algebraMap O A s))
    (Localization.Away (algebraMap O A s)) (R ⊗[O] A))

end Functoriality
