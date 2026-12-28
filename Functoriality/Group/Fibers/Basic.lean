/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# Properties of almost all fibres

Let `O` be an integral domain. An `O`-algebra `L` that is a field is a field-valued point of `Spec O`.
`ForAlmostAllFibers O P` says that the property `P` holds for all such `L` over a nonempty open subset of `Spec O`:
there is a nonzero element `s` of `O` such that `P L` holds whenever the image of `s` in `L` is not zero.

For a property that does not change under extension of the field, one may replace `O` by a domain that is finitely
generated over it (`ForAlmostAllFibers.of_finiteType`). So one may assume that finitely many elements of the algebraic
closure of the fraction field are in `O`.
-/

@[expose] public section

namespace Functoriality

universe u

open scoped TensorProduct in
/-- **The image of a dominant map contains a nonempty open set.** Let `B` be an algebra of finite type over a domain `A`
that contains `A`. There is a nonzero element `s` of `A` such that every prime ideal of `A` without `s` is the trace of
a prime ideal of `B`. -/
theorem exists_basicOpen_subset_range_comap (A : Type*) [CommRing A] [IsDomain A] (B : Type*) [CommRing B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ s : A, s ≠ 0 ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) ⊆ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
  -- By generic freeness there is an `s` such that `B` is free at all primes without `s`.
  obtain ⟨_, ⟨s, rfl⟩, hs, hfree⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (Module.freeLocus_mem_nhds_bot (A := A) (B := B) B)
  refine ⟨s, by simpa using hs, fun p hp ↦ ?_⟩
  -- The localization of `B` at such a prime `p` is free and not zero, so the fibre over `p` is not zero.
  have : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl B) := hfree hp
  have : Nontrivial (LocalizedModule p.asIdeal.primeCompl B) := by
    rw [← not_subsingleton_iff_nontrivial, LocalizedModule.subsingleton_iff]
    intro h
    obtain ⟨r, hr, h⟩ := h 1
    rw [Algebra.smul_def, mul_one, FaithfulSMul.algebraMap_eq_zero_iff] at h
    exact hr (h ▸ p.asIdeal.zero_mem)
  rw [← PrimeSpectrum.nontrivial_iff_mem_rangeComap]
  have := (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl B).symm.toEquiv.nontrivial
  have := Module.Free.of_equiv (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl B)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime p.asIdeal) p.asIdeal.ResidueField B).symm.toEquiv.nontrivial

/-- The property `P` holds **for almost all fibres** of the domain `O`: there is a nonzero element `s` of `O` such that
`P L` holds for every field `L` over `O` in which `s` is not zero. -/
def ForAlmostAllFibers (O : Type u) [CommRing O] (P : ∀ (L : Type u) [Field L] [Algebra O L], Prop) : Prop :=
  ∃ s : O, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra O L], algebraMap O L s ≠ 0 → P L

namespace ForAlmostAllFibers

variable {O : Type u} [CommRing O] {P Q : ∀ (L : Type u) [Field L] [Algebra O L], Prop}

/-- A nonzero element of `O` is not zero in almost all fibres. -/
theorem algebraMap_ne_zero {a : O} (ha : a ≠ 0) :
    ForAlmostAllFibers O fun L _ _ ↦ algebraMap O L a ≠ 0 :=
  ⟨a, ha, fun _ _ _ h ↦ h⟩

theorem mono (h : ForAlmostAllFibers O P) (hPQ : ∀ (L : Type u) [Field L] [Algebra O L], P L → Q L) :
    ForAlmostAllFibers O Q :=
  let ⟨s, hs, hP⟩ := h
  ⟨s, hs, fun L _ _ hL ↦ hPQ L (hP L hL)⟩

theorem and [IsDomain O] (hP : ForAlmostAllFibers O P) (hQ : ForAlmostAllFibers O Q) :
    ForAlmostAllFibers O fun L _ _ ↦ P L ∧ Q L := by
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨t, ht, hQ⟩ := hQ
  refine ⟨s * t, mul_ne_zero hs ht, fun L _ _ hL ↦ ?_⟩
  rw [map_mul] at hL
  exact ⟨hP L (left_ne_zero_of_mul hL), hQ L (right_ne_zero_of_mul hL)⟩

open scoped TensorProduct in
/-- Let `A` be an algebra of finite type over a domain `O` that contains `O`. Almost all fibres of `A` are not zero. -/
theorem nontrivial_tensorProduct [IsDomain O] (A : Type u) [CommRing A] [Algebra O A] [FaithfulSMul O A]
    [Algebra.FiniteType O A] : ForAlmostAllFibers O fun L _ _ ↦ Nontrivial (L ⊗[O] A) := by
  obtain ⟨s, hs, hsA⟩ := exists_basicOpen_subset_range_comap O A
  refine ⟨s, hs, fun L _ _ hL ↦ ?_⟩
  obtain ⟨q, -⟩ : ⊥ ∈ Set.range (PrimeSpectrum.comap (algebraMap L (L ⊗[O] A))) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    exact hsA (by simpa using hL)
  exact q.nontrivial

open scoped TensorProduct in
/-- **Extension of field-valued points.** Let `O'` be a domain that contains `O` and is finitely generated over it, and
let `t` be a nonzero element of `O'`. Almost all fields `L` over `O` have an extension `L'` that is a field over `O'` in
which `t` is not zero. -/
theorem exists_extension [IsDomain O] {O' : Type u} [CommRing O'] [IsDomain O'] [Algebra O O'] [FaithfulSMul O O']
    [Algebra.FiniteType O O'] {t : O'} (ht : t ≠ 0) :
    ForAlmostAllFibers O fun L _ _ ↦ ∃ (L' : Type u) (_ : Field L') (_ : Algebra L L') (_ : Algebra O' L'),
      (algebraMap O' L').comp (algebraMap O O') = (algebraMap L L').comp (algebraMap O L) ∧ algebraMap O' L' t ≠ 0 := by
  -- For almost all `L` the open subset `t ≠ 0` of `Spec O'` has a nonempty fibre over `L`.
  let B := Localization.Away t
  have : FaithfulSMul O' B := (faithfulSMul_iff_algebraMap_injective O' B).mpr
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ht))
  have : FaithfulSMul O B := .trans O O' B
  refine (nontrivial_tensorProduct B).mono fun L _ _ _ ↦ ?_
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (L ⊗[O] B)) := inferInstance
  -- The residue field of a point of this fibre is the extension that we want.
  let f : B →ₐ[O] q.asIdeal.ResidueField :=
    (IsScalarTower.toAlgHom O (L ⊗[O] B) _).comp Algebra.TensorProduct.includeRight
  refine ⟨q.asIdeal.ResidueField, inferInstance, inferInstance, (f.toRingHom.comp (algebraMap O' B)).toAlgebra, ?_,
    ((IsLocalization.Away.algebraMap_isUnit (S := B) t).map f).ne_zero⟩
  ext x
  calc f (algebraMap O' B (algebraMap O O' x)) = algebraMap O _ x := by
        rw [← IsScalarTower.algebraMap_apply, f.commutes]
    _ = algebraMap L _ (algebraMap O L x) := IsScalarTower.algebraMap_apply O L _ x

/-- **Extension of the base.** Let `O'` be a domain that contains `O` and is finitely generated over it. If a property
that descends along field extensions holds for almost all fibres of `O'`, then it holds for almost all fibres of `O`. -/
theorem of_finiteType [IsDomain O] {O' : Type u} [CommRing O'] [IsDomain O'] [Algebra O O'] [FaithfulSMul O O']
    [Algebra.FiniteType O O']
    (hP : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra O L] [Algebra L L'] [Algebra O L'] [IsScalarTower O L L'],
      P L' → P L)
    (h : ForAlmostAllFibers O' fun L' _ _ ↦
      letI : Algebra O L' := ((algebraMap O' L').comp (algebraMap O O')).toAlgebra
      P L') :
    ForAlmostAllFibers O P := by
  obtain ⟨t, ht, h⟩ := h
  refine (exists_extension ht).mono fun L _ _ ⟨L', _, _, _, hL', htL'⟩ ↦ ?_
  let : Algebra O L' := ((algebraMap O' L').comp (algebraMap O O')).toAlgebra
  have : IsScalarTower O L L' := .of_algebraMap_eq' hL'
  exact hP L L' (h L' htL')

end ForAlmostAllFibers

end Functoriality
