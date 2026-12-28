/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Frobenius
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring

/-!
# Frobenius classes of the places in a finite Galois extension

Let `M / F` be a finite extension of function fields over a finite field `k`, let `P` be a place of `M`, and let `v` be
the place of `F` below it. An automorphism `σ` of `M / F` is an arithmetic Frobenius element at `P` if it acts on the
residue field at `P` as `x ↦ x ^ |v|`, where `|v|` is the number of elements of the residue field at `v`.

* `IsArithFrobeniusAt σ P`: the automorphism `σ` is an arithmetic Frobenius element at `P`.
* `frobeniusPlaces k M C`: the places of `F` that are unramified in `M` and whose Frobenius elements form the conjugacy
  class `C`.

The definition says that `σ` lies in the decomposition group of `P` and acts on the residue field in this way
(`isArithFrobeniusAt_iff_residueAut`). It agrees with the Frobenius elements of Mathlib at the prime ideal that belongs
to `P` (`isArithFrobeniusAt_iff_isArithFrobAt`).

If `M / F` is Galois, there is a Frobenius element at every place (`exists_isArithFrobeniusAt`). It is unique if `P` is
unramified over `F` (`IsArithFrobeniusAt.eq`), and its order is then the relative degree
(`IsArithFrobeniusAt.orderOf_eq`). So the sets `frobeniusPlaces k M C` are a partition of the unramified places.

The field `k` need not be the exact field of constants of `M`.
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
  [FiniteDimensional F M]

/-- The automorphism `σ` of `M / F` is an **arithmetic Frobenius element** at the place `P` of `M`: for every element
`x` of the valuation ring of `P` it maps `x` to `x ^ |v|` modulo the maximal ideal, where `|v|` is the number of
elements of the residue field of the place `v` of `F` below `P`. -/
def IsArithFrobeniusAt (σ : M ≃ₐ[F] M) (P : Place k M) : Prop :=
  ∀ x ∈ P.integers, P.valuation (σ x - x ^ Nat.card (P.restrict k F).ResidueField) < 1

/-- The residue fields of a function field over a finite field are finite. -/
private theorem finite_residueField_of_isFunctionField [Finite k] (hF : IsFunctionField k F) (v : Place k F) :
    Finite v.ResidueField :=
  have := v.finiteDimensional_residueField hF
  Module.finite_of_finite k

section FrobeniusElements

variable {σ τ : M ≃ₐ[F] M} {P : Place k M}

/-- The Frobenius elements at `P` are the elements of the decomposition group of `P` that act on the residue field at
`P` as `x ↦ x ^ |v|`. -/
theorem isArithFrobeniusAt_iff_residueAut :
    IsArithFrobeniusAt σ P ↔ ∃ hσ : σ ∈ P.integers.decompositionSubgroup F,
      ∀ x, Place.residueAut F P ⟨σ, hσ⟩ x = x ^ Nat.card (P.restrict k F).ResidueField := by
  -- for an element of the decomposition group, the two conditions say the same about the residues
  have key (hσ : σ ∈ P.integers.decompositionSubgroup F) : IsArithFrobeniusAt σ P ↔
      ∀ x, Place.residueAut F P ⟨σ, hσ⟩ x = x ^ Nat.card (P.restrict k F).ResidueField := by
    rw [IsLocalRing.residue_surjective.forall, Subtype.forall]
    refine forall₂_congr fun x hx ↦ ?_
    rw [Place.residueAut_residue, ← map_pow, ← sub_eq_zero, ← map_sub, Place.residue_eq_zero_iff_valuation_lt_one]
    rfl
  refine ⟨fun h ↦ ?_, fun ⟨hσ, h⟩ ↦ (key hσ).2 h⟩
  suffices hσ : σ ∈ P.integers.decompositionSubgroup F from ⟨hσ, (key hσ).1 h⟩
  rw [← Place.stabilizer_eq_decompositionSubgroup]
  refine Place.eq_of_integers_le fun y hy ↦ ?_
  -- if `x` lies in the valuation ring, then so does `σ x = (σ x - x ^ |v|) + x ^ |v|`
  have hx := (Place.mem_integers_smul_iff σ P).1 hy
  simpa using add_mem ((Place.mem_integers_iff _).2 (h _ hx).le) (pow_mem hx (Nat.card (P.restrict k F).ResidueField))

/-- The Frobenius elements at `P` are the ones of Mathlib for the prime ideal that belongs to `P` in the integral
closure of the valuation ring of `v` in `M`. -/
theorem isArithFrobeniusAt_iff_isArithFrobAt :
    IsArithFrobeniusAt σ P ↔
      IsArithFrobAt (P.restrict k F).integers σ (Place.centerIntegralClosure k F P).asIdeal := by
  have := TauCeti.integralClosure.isDedekindDomain (P.restrict k F).integers F M
  have hlt (x : M) : x ∈ P.integers.nonunits ↔ P.valuation x < 1 := by
    rw [P.integers_def, ValuationSubring.mem_nonunits_iff]
    exact (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm
  -- the valuation ring of `P` is the localization at this prime ideal
  have hP : P.integers.IsCenteredAt (Place.centerIntegralClosure k F P).asIdeal :=
    ⟨Place.algebraMap_mem_integers_of_mem_integralClosure k F P, fun x ↦ by
      rw [hlt, Place.centerIntegralClosure_def, Place.mem_center_asIdeal]⟩
  rw [hP.isArithFrobAt_iff_forall_smul_sub_pow_mem, ← Ideal.LiesOver.over
    (p := IsLocalRing.maximalIdeal (P.restrict k F).integers)]
  exact forall₂_congr fun x _ ↦ (hlt _).symm

/-- A Frobenius element at `P` fixes `P`. -/
theorem IsArithFrobeniusAt.smul_eq (h : IsArithFrobeniusAt σ P) : σ • P = P := by
  obtain ⟨hσ, -⟩ := isArithFrobeniusAt_iff_residueAut.1 h
  rwa [← Place.stabilizer_eq_decompositionSubgroup] at hσ

/-- A conjugate of a Frobenius element is a Frobenius element at the conjugate place. -/
theorem IsArithFrobeniusAt.conj (h : IsArithFrobeniusAt σ P) (τ : M ≃ₐ[F] M) :
    IsArithFrobeniusAt (τ * σ * τ⁻¹) (τ • P) := by
  intro x hx
  rw [Place.valuation_smul, Place.restrict_smul]
  simpa using h _ ((Place.mem_integers_smul_iff _ _).1 hx)

/-- There is a Frobenius element at every place of a finite Galois extension. -/
theorem exists_isArithFrobeniusAt [Finite k] (hF : IsFunctionField k F) [IsGalois F M] (P : Place k M) :
    ∃ σ : M ≃ₐ[F] M, IsArithFrobeniusAt σ P := by
  have := finite_residueField_of_isFunctionField hF (P.restrict k F)
  have := Fintype.ofFinite (P.restrict k F).ResidueField
  -- the decomposition group maps onto the automorphism group of the residue field
  obtain ⟨⟨σ, hσ⟩, h⟩ := Place.residueAut_surjective F P (FiniteField.frobeniusAlgEquivOfAlgebraic _ _)
  refine ⟨σ, isArithFrobeniusAt_iff_residueAut.2 ⟨hσ, fun x ↦ ?_⟩⟩
  rw [h, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- The decomposition group of an unramified place acts faithfully on the residue field. -/
private theorem residueAut_injective [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    (hP : P.ramificationIdx F = 1) : Function.Injective (Place.residueAut F P) := by
  have := finite_residueField_of_isFunctionField hF (P.restrict k F)
  rw [← MonoidHom.ker_eq_bot_iff, Place.ker_residueAut, ← Subgroup.card_eq_one, Place.card_inertiaSubgroup, hP]

/-- The Frobenius element at an unramified place is unique. -/
theorem IsArithFrobeniusAt.eq [Finite k] (hF : IsFunctionField k F) [IsGalois F M] (hP : P.ramificationIdx F = 1)
    (h : IsArithFrobeniusAt σ P) (h' : IsArithFrobeniusAt τ P) : σ = τ := by
  obtain ⟨hσ, h⟩ := isArithFrobeniusAt_iff_residueAut.1 h
  obtain ⟨hτ, h'⟩ := isArithFrobeniusAt_iff_residueAut.1 h'
  exact congrArg Subtype.val (residueAut_injective hF hP (AlgEquiv.ext fun x ↦ (h x).trans (h' x).symm))

/-- The order of the Frobenius element at an unramified place is the relative degree. -/
theorem IsArithFrobeniusAt.orderOf_eq [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    (hP : P.ramificationIdx F = 1) (h : IsArithFrobeniusAt σ P) : orderOf σ = P.relativeDegree k F := by
  have := finite_residueField_of_isFunctionField hF (P.restrict k F)
  have := finite_residueField_of_isFunctionField hF.finite_extension P
  have := Fintype.ofFinite (P.restrict k F).ResidueField
  obtain ⟨hσ, h⟩ := isArithFrobeniusAt_iff_residueAut.1 h
  have hfrob : Place.residueAut F P ⟨σ, hσ⟩ = FiniteField.frobeniusAlgEquivOfAlgebraic _ _ :=
    AlgEquiv.ext fun x ↦ by rw [h, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
  rw [Place.relativeDegree_def, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ← hfrob,
    orderOf_injective _ (residueAut_injective hF hP), Subgroup.orderOf_mk]

/-- The Frobenius element at an unramified place generates its decomposition group. -/
theorem IsArithFrobeniusAt.smul_eq_iff_mem_zpowers [Finite k] (hF : IsFunctionField k F) [IsGalois F M]
    (hP : P.ramificationIdx F = 1) (h : IsArithFrobeniusAt σ P) : τ • P = P ↔ τ ∈ Subgroup.zpowers σ := by
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (M ≃ₐ[F] M) P := Subgroup.zpowers_le.2 h.smul_eq
  -- both groups have the relative degree as their order
  have hcard : Nat.card (MulAction.stabilizer (M ≃ₐ[F] M) P) ≤ Nat.card (Subgroup.zpowers σ) := by
    rw [Nat.card_zpowers, h.orderOf_eq hF hP, Place.stabilizer_eq_decompositionSubgroup,
      Place.card_decompositionSubgroup, hP, one_mul]
  rw [Subgroup.eq_of_le_of_card_ge hle hcard, MulAction.mem_stabilizer_iff]

/-- A Frobenius element at `P` acts on the constants of `M` as `x ↦ x ^ q ^ deg v`, where `v` is the place of `F` below
`P`. -/
theorem IsArithFrobeniusAt.apply_of_isAlgebraic (hF : IsFunctionField k F) (h : IsArithFrobeniusAt σ P) {x : M}
    (hx : IsAlgebraic k x) : σ x = x ^ Nat.card k ^ (P.restrict k F).degree := by
  have := (P.restrict k F).finiteDimensional_residueField hF
  rw [← Place.natCard_residueField, ← sub_eq_zero]
  by_contra hne
  -- a nonzero constant has the valuation `1`
  have halg : IsAlgebraic k (σ x - x ^ Nat.card (P.restrict k F).ResidueField) :=
    (hx.algHom (σ.restrictScalars k).toAlgHom).sub (hx.pow _)
  exact (h x (P.mem_integers_of_mem_algebraicClosure (mem_algebraicClosure_iff.2 hx))).ne
    (P.valuation_eq_one_of_isAlgebraic halg hne)

end FrobeniusElements

section Tower

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [Algebra E M] [IsScalarTower k F E] [IsScalarTower F E M]
  [IsScalarTower k E M] [FiniteDimensional F E] [FiniteDimensional E M] {P : Place k M}

/-- The restriction of a Frobenius element to a normal subextension is a Frobenius element. -/
theorem IsArithFrobeniusAt.restrictNormal [Normal F E] {σ : M ≃ₐ[F] M} (h : IsArithFrobeniusAt σ P) :
    IsArithFrobeniusAt (σ.restrictNormal E) (P.restrict k E) := by
  intro x hx
  have := h (algebraMap E M x) ((Place.mem_integers_restrict_iff k E P x).1 hx)
  rw [← AlgEquiv.restrictNormal_commutes, ← map_pow, ← map_sub, Place.valuation_algebraMap_restrict k E P,
    pow_lt_one_iff (Place.ramificationIdx_pos E P).ne'] at this
  rwa [Place.restrict_restrict]

/-- Let `w` be the place below `P` of a field `E` between `F` and `M`. If the relative degree of `w` over `F` is `1`,
then the Frobenius elements at `P` over `E` are the automorphisms of `M / E` that are Frobenius elements over `F`. -/
theorem isArithFrobeniusAt_restrictScalars_iff {σ : M ≃ₐ[E] M} (hP : (P.restrict k E).relativeDegree k F = 1) :
    IsArithFrobeniusAt (σ.restrictScalars F) P ↔ IsArithFrobeniusAt σ P := by
  -- the places below `P` in `F` and in `E` have the same residue field
  rw [Place.relativeDegree_def, Algebra.finrank_eq_one_iff_bijective_algebraMap] at hP
  have hcard := Nat.card_eq_of_bijective _ hP
  rw [Place.restrict_restrict] at hcard
  simp only [IsArithFrobeniusAt, hcard, AlgEquiv.restrictScalars_apply]

end Tower

variable (k M) in
/-- The places of `F` that are unramified in `M` and whose Frobenius class is `C`. -/
def frobeniusPlaces (C : ConjClasses (M ≃ₐ[F] M)) : Set (Place k F) :=
  {v | v.IsUnramified (k' := k) (F' := M) ∧
    ∃ P : Place k M, P.restrict k F = v ∧ ∃ σ ∈ C.carrier, IsArithFrobeniusAt σ P}

section FrobeniusPlaces

/-- If `v` has the Frobenius class of `σ`, then `σ` itself is a Frobenius element at some place above `v`. -/
theorem mem_frobeniusPlaces_mk_iff {σ : M ≃ₐ[F] M} {v : Place k F} :
    v ∈ frobeniusPlaces k M (ConjClasses.mk σ) ↔
      v.IsUnramified (k' := k) (F' := M) ∧ ∃ P : Place k M, P.restrict k F = v ∧ IsArithFrobeniusAt σ P := by
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨P, hP, h⟩ ↦ ⟨P, hP, σ, ConjClasses.mem_carrier_mk, h⟩⟩
  rintro ⟨P, hP, τ, hτ, h⟩
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hτ))
  exact ⟨c • P, by rw [Place.restrict_smul, hP], h.conj c⟩

/-- The Frobenius class of an unramified place is well defined. -/
theorem pairwise_disjoint_frobeniusPlaces [Finite k] (hF : IsFunctionField k F) [IsGalois F M] :
    Pairwise (Function.onFun Disjoint (frobeniusPlaces k M : ConjClasses (M ≃ₐ[F] M) → Set (Place k F))) := by
  refine fun C D hCD ↦ Set.disjoint_left.2 fun v ⟨hv, P, hP, σ, hσ, h⟩ ⟨_, Q, hQ, τ, hτ, h'⟩ ↦ hCD ?_
  -- the places `P` and `Q` above `v` are conjugate, and so are their Frobenius elements `σ` and `τ`
  obtain ⟨c, rfl⟩ := Place.exists_smul_eq_of_restrict_eq (hP.trans hQ.symm)
  have hc : c * σ * c⁻¹ = τ := (h.conj c).eq hF (hv.ramificationIdx_eq_one hQ) h'
  rw [← ConjClasses.mem_carrier_iff_mk_eq.1 hσ, ← ConjClasses.mem_carrier_iff_mk_eq.1 hτ]
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, hc⟩)

/-- Every unramified place has a Frobenius class. -/
theorem iUnion_frobeniusPlaces [Finite k] (hF : IsFunctionField k F) [IsGalois F M] :
    ⋃ C : ConjClasses (M ≃ₐ[F] M), frobeniusPlaces k M C = {v : Place k F | v.IsUnramified (k' := k) (F' := M)} := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun C v hv ↦ hv.1) fun v hv ↦ ?_
  obtain ⟨P, hP⟩ := hv.exists_restrict_eq
  obtain ⟨σ, h⟩ := exists_isArithFrobeniusAt hF P
  exact Set.mem_iUnion.2 ⟨ConjClasses.mk σ, mem_frobeniusPlaces_mk_iff.2 ⟨hv, P, hP, h⟩⟩

/-- A place is unramified in a finite extension if all places above it have the ramification index `1`: over a finite
field of constants the residue fields are perfect. -/
theorem isUnramified_of_forall_ramificationIdx_eq_one [Finite k] (hF : IsFunctionField k F) {v : Place k F}
    (h : ∀ P : Place k M, P.restrict k F = v → P.ramificationIdx F = 1) : v.IsUnramified (k' := k) (F' := M) := by
  refine v.isUnramified_iff.2 ⟨Place.restrict_surjective_of_finiteDimensional hF hF.finite_extension v,
    fun P hP ↦ ⟨h P hP, ?_⟩⟩
  have := (P.restrict k F).perfectField_residueField hF
  infer_instance

/-- Only finitely many places ramify in a finite separable extension. -/
theorem finite_setOf_not_isUnramified [Finite k] (hF : IsFunctionField k F) [Algebra.IsSeparable F M] :
    {v : Place k F | ¬ v.IsUnramified (k' := k) (F' := M)}.Finite := by
  refine ((Place.finite_setOf_ramificationIdx_ne_one (k' := k) (F' := M) k F hF).image
    fun P ↦ P.restrict k F).subset fun v hv ↦ ?_
  by_contra h
  exact hv (isUnramified_of_forall_ramificationIdx_eq_one hF fun P hP ↦ by_contra fun he ↦ h ⟨P, he, hP⟩)

/-- The Frobenius class in a normal subextension is the image of the Frobenius class. -/
theorem frobeniusPlaces_mk_subset {E : Type} [Field E] [Algebra k E] [Algebra F E] [Algebra E M] [IsScalarTower k F E]
    [IsScalarTower F E M] [IsScalarTower k E M] [FiniteDimensional F E] [FiniteDimensional E M] [Normal F E]
    (hF : IsFunctionField k F) (σ : M ≃ₐ[F] M) :
    frobeniusPlaces k M (ConjClasses.mk σ) ⊆ frobeniusPlaces k E (ConjClasses.mk (σ.restrictNormal E)) := by
  intro v hv
  obtain ⟨hv, P, hP, h⟩ := mem_frobeniusPlaces_mk_iff.1 hv
  refine mem_frobeniusPlaces_mk_iff.2 ⟨?_, P.restrict k E, by rw [Place.restrict_restrict, hP], h.restrictNormal⟩
  exact ((Place.isUnramified_tower_iff (k₁ := k) (F₁ := E) hF.finite_extension v).1 hv).1

end FrobeniusPlaces

end Functoriality
