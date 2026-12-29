/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.RootSpaces.Levi
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import Functoriality.Group.RootSpaces.Parabolic
import Functoriality.Group.RootSpaces.PositiveRoots
import Functoriality.Group.RootSpaces.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Solvable
import TauCeti.Algebra.BigOperators.Finset.Periodic

/-!
# Borel subgroups that contain a maximal torus, in every characteristic

Let `G` be a connected reductive group over an algebraically closed field, and let `T` be a maximal torus of `G`. A
cocharacter `ψ` of `T` is called regular if `⟨α, ψ⟩ ≠ 0` for every root `α`. It defines the closed subgroup `P(ψ)` of
the elements `g` of `G` for which `ψ(t) g ψ(t)⁻¹` has a limit for `t → 0`. We prove:

* If `ψ` is regular, then `P(ψ)` is a Borel subgroup (`isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`).
  Every Borel subgroup that contains `T` is of this form (`exists_eq_parabolicDefiningHopfIdeal_cocharacter`).
* For every `ψ` the group `P(ψ)` contains `P(ψ')` for some regular `ψ'`
  (`exists_regular_parabolicDefiningHopfIdeal_le`). So `P(ψ)` is a parabolic subgroup
  (`isParabolicOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`).
* For a Borel subgroup that contains `T` and a root `α`, exactly one of `α` and `-α` is positive
  (`isPositiveRoot_neg_iff`).
* Let `w` be an automorphism of finite order of the characters of `T` such that all `ψ ∘ wⁱ` are regular and define the
  same group `P(ψ)`. Then `P(ψ) = P(μ)` for a regular `μ` that `w` fixes
  (`exists_comp_eq_self_of_forall_parabolicDefiningHopfIdeal_eq`). Here this is used for elements of the Weyl group. It
  is stated for all `w`, so that it also applies to the action of a Galois group on the characters.
* A point that normalizes both `T` and a Borel subgroup that contains `T` lies in `T`
  (`mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self`). So the Weyl group permutes the Borel subgroups that
  contain `T` simply transitively (`existsUnique_weylGroup_conjugate_eq`).
* A Borel subgroup `B` is its own normalizer, for points over the base field: a point `g` with `g B g⁻¹ = B` lies in `B`
  (`mem_quotientPointsSubgroup_of_conjugate_eq_self`).

The first theorem is the hypothesis `h` of `eventually_exists_isBorelOver_of_regular` in
`Functoriality.Group.BorelAtPlaces`. So this hypothesis holds for every connected reductive group over a global function
field, and such a group has a Borel subgroup over the completions at all but finitely many places. This is used in
`Functoriality.GoodPlaces`.

The closed subgroups are given by Hopf ideals, so inclusions are reversed: `B ≤ T.definingIdeal` says that the subgroup
`B` contains `T`.

## The proofs

*Regular cocharacters give Borel subgroups.* The group `P(ψ)` is smooth and connected. It is an extension of `Z(ψ)`,
which is `T` for regular `ψ`, by the unipotent group `U(ψ)`, so it is solvable. A root `α` is positive for `P(ψ)` if and
only if `⟨α, ψ⟩ > 0`, so one of `α` and `-α` is positive. For a smooth connected solvable group `B` that contains `P(ψ)`
they are not both positive (`not_isPositiveRoot_neg`), so `B` has the same positive roots as `P(ψ)`. Hence the two
groups have the same Lie algebra, and they are equal.

*Every Borel subgroup `B` that contains `T`* is conjugate to `P(φ)`, for some regular `φ`, by a point of the normalizer
of `T`. This point carries `φ` to another regular cocharacter `ψ` with `B = P(ψ)`.

*A Borel subgroup is its own normalizer.* All Borel subgroups are conjugate, so we may take one that contains `T`, say
`B = P(ψ)`. Let `g` be a point that normalizes `B`. The maximal tori `T` and `g T g⁻¹` of `B` are conjugate by a point
`b` of `B`, so `n = b g` normalizes both `T` and `B`. We show that `n` lies in `T`. The powers of `n` carry `ψ` to
finitely many cocharacters, and each of them defines the group `B`. So for every root `α` their pairings with `α` have
the same sign, and the sum `μ` of these cocharacters is regular. Since `n` fixes `μ`, it lies in `Z(μ) = T`.

TauCeti has the theorems on regular cocharacters and on normalizers in characteristic zero. Their proofs here are
adapted from `TauCeti/Algebra/AlgebraicGroup/Borel/Dynamic.lean` and
`TauCeti/Algebra/AlgebraicGroup/Borel/Normalizer.lean` (commit `cfcbe3f`), and the proof of
`exists_regular_parabolicDefiningHopfIdeal_le` is adapted from TauCeti's pull request 73231 (copyright 2026 The Tau Ceti
contributors, Apache-2.0). Instead of the facts on Lie algebras in characteristic zero they use the results on root
spaces and centralizers in `Functoriality.Group.RootSpaces`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11 to 14, in particular Theorem 11.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Chapters 6 to 8.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

section Dynamic

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-! ### Regular cocharacters and Borel subgroups -/

/-- The pairing of `-α` with a cocharacter is the negative of the pairing of `α`. -/
private theorem pairing_ofAdd_neg {σ : Type*} (α : σ →₀ ℤ) (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd (-α)) ψ =
      -DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ := by
  rw [DiagonalizableGroup.pairing_def, ofAdd_neg, map_inv, toAdd_inv, ← DiagonalizableGroup.pairing_def]

/-- If `⟨α, ψ⟩ ≠ 0` for every root `α` of a connected reductive group over an algebraically closed field, then the
dynamic subgroup `P(ψ)` is a Borel subgroup. -/
theorem isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) :
    HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H)
      (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  let P := Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)
  have hP := isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter hH T hψ
  have : Algebra.Smooth k (H ⧸ P.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  have hPT : P ≤ T.definingIdeal := parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal T ψ
  refine (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance, hP, fun B hB hBP ↦ ?_⟩
  -- it is enough that every positive root `α` of the larger group `B` is positive for `P(ψ)`
  refine (HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected hB.geometricallyConnected hBP ?_).ge
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, lieSubalgebra_eq_sup_iSup_isPositiveRoot hH T (hBP.trans hPT)]
  refine sup_le (HopfIdeal.lieSubalgebra_antitone hPT) ?_
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun α hα ↦ ?_
  have hw := ((T.isPositiveRoot_iff B α).mp hα).1
  refine ((T.isPositiveRoot_iff _ α).mp
    ((T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mpr ⟨hw, not_lt.mp fun hneg ↦ ?_⟩)).2
  -- otherwise `-α` is positive for `P(ψ)`, hence for `B`, together with `α`
  have hα' := (T.isPositiveRoot_iff _ _).mp
    ((T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ (α := -α)).mpr
      ⟨inv_mem_nontrivialAdjointWeights hH T hw, by rw [pairing_ofAdd_neg]; lia⟩)
  exact not_isPositiveRoot_neg hH T hB (hBP.trans hPT) hα ((T.isPositiveRoot_iff B _).mpr
    ⟨hα'.1, fun x hx ↦ HopfIdeal.lieSubalgebra_antitone hBP (hα'.2 x hx)⟩)

/-- Over an algebraically closed field, every Borel subgroup that contains the maximal torus is `P(ψ)` for a cocharacter
`ψ` with `⟨α, ψ⟩ ≠ 0` for every root `α`. -/
theorem exists_eq_parabolicDefiningHopfIdeal_cocharacter
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) ∧
        B = Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨φ, hφ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl
  -- a point `n` of the normalizer of `T` carries `P(φ)` to `B`, and the regular `φ` to another regular cocharacter
  obtain ⟨n, rfl⟩ := exists_normalizerPoints_conjugate_eq T
    (isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH T hφ) hB
    (parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal T φ) hBT
  exact ⟨φ.comp (BialgHom.normalizerCharacterHom _ T.surjective n⁻¹).toMonoidHom,
    BialgHom.pairing_comp_ne_zero_of_mem_weylGroup _ T.surjective
      ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨n⁻¹, rfl⟩) hφ,
    BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective n φ⟩

/-- For every cocharacter `ψ` of the maximal torus the group `P(ψ)` contains `P(ψ')` for some cocharacter `ψ'` with
`⟨α, ψ'⟩ ≠ 0` for every root `α`. Over an algebraically closed field `P(ψ')` is a Borel subgroup, by
`isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`. -/
theorem exists_regular_parabolicDefiningHopfIdeal_le
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    ∃ ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ' ≠ 0) ∧
        Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤
          Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ') := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have hfin := Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom
  obtain ⟨φ, hφ⟩ := SplitTorus.exists_forall_pairing_ne_zero hfin
    fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl
  obtain ⟨n, hn⟩ := (hfin.image fun α ↦ |DiagonalizableGroup.pairing α φ|).bddAbove
  -- since `|⟨α, φ⟩| ≤ n`, the pairing of `α` with `(n + 1) ψ + φ` has the sign of `⟨α, ψ⟩`, unless `⟨α, ψ⟩ = 0`
  have key (α) (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      DiagonalizableGroup.pairing α (ψ ^ (n + 1) * φ) ≠ 0 ∧
        (0 ≤ DiagonalizableGroup.pairing α (ψ ^ (n + 1) * φ) → 0 ≤ DiagonalizableGroup.pairing α ψ) := by
    have hα₀ := hφ α hα
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hn (Set.mem_image_of_mem _ hα))
    rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
    rcases lt_trichotomy (DiagonalizableGroup.pairing α ψ) 0 with ha | ha | ha
    · have : (n + 1) * DiagonalizableGroup.pairing α ψ + DiagonalizableGroup.pairing α φ < 0 := by nlinarith
      exact ⟨this.ne, fun h ↦ absurd h this.not_ge⟩
    · simpa [ha] using hα₀
    · have : 0 < (n + 1) * DiagonalizableGroup.pairing α ψ + DiagonalizableGroup.pairing α φ := by nlinarith
      exact ⟨this.ne', fun _ ↦ ha.le⟩
  exact ⟨ψ ^ (n + 1) * φ, fun α hα ↦ (key α hα).1,
    (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
      T.coordinateMap.hom _ _).mpr fun α hα ↦ (key α hα).2⟩

/-- Over an algebraically closed field the group `P(ψ)` is a parabolic subgroup for every cocharacter `ψ` of the maximal
torus, that is, it is smooth and contains a Borel subgroup. -/
theorem isParabolicOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    HopfIdeal.IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H)
      (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  have := hH.smooth
  obtain ⟨ψ', hψ', h⟩ := exists_regular_parabolicDefiningHopfIdeal_le hH T ψ
  exact (isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH T hψ').isParabolicOverAlgClosed.of_le h
    (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of k H) _)

/-- Over an algebraically closed field, let `B` be a Borel subgroup that contains the maximal torus, and let `α` be a
root. Then exactly one of `α` and `-α` is a positive root of `B`. -/
theorem isPositiveRoot_neg_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.IsPositiveRoot B (-α) ↔ ¬ T.IsPositiveRoot B α := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hB hBT
  have hα₀ := hψ _ hα
  have hα' : Multiplicative.ofAdd (-α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    inv_mem_nontrivialAdjointWeights hH T hα
  rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff,
    T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff, pairing_ofAdd_neg, and_iff_right hα',
    and_iff_right hα]
  lia

/-! ### The normalizer of the maximal torus -/

/-- **A regular cocharacter that an automorphism fixes.** Let `ψ` be a cocharacter of a split maximal torus of a smooth
connected affine group, and let `w` be an automorphism of finite order of the characters of the torus, for example an
element of the Weyl group. Suppose that `⟨α, ψ ∘ wⁱ⟩ ≠ 0` for every root `α` and every `i`, and that all `ψ ∘ wⁱ` define
the same group `P(ψ)`. Then there is a cocharacter `μ` that `w` fixes, with `⟨α, μ⟩ ≠ 0` for every root `α` and
`P(μ) = P(ψ)`. In the proof `μ` is the sum of the `ψ ∘ wⁱ` for `i` less than the order of `w`. -/
theorem exists_comp_eq_self_of_forall_parabolicDefiningHopfIdeal_eq [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hw : IsOfFinOrder w)
    (hreg : ∀ i : ℕ, ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) ≠ 0)
    (hP : ∀ i : ℕ,
      Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter (ψ.comp (w ^ i).toMonoidHom)) =
        Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) :
    ∃ μ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α μ ≠ 0) ∧
        Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter μ) =
          Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ∧
        μ.comp w.toMonoidHom = μ := by
  let μ := ∏ i ∈ Finset.range (orderOf w), ψ.comp (w ^ i).toMonoidHom
  have key (α) (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      DiagonalizableGroup.pairing α μ ≠ 0 ∧
        (0 ≤ DiagonalizableGroup.pairing α μ ↔ 0 ≤ DiagonalizableGroup.pairing α ψ) := by
    -- the summands of `⟨α, μ⟩` are nonzero, with the sign of `⟨α, ψ⟩`
    have hsign (i : ℕ) : 0 ≤ DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) ↔
        0 ≤ DiagonalizableGroup.pairing α ψ :=
      ⟨(BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
          T.coordinateMap.hom _ ψ).mp (hP i).ge α hα,
        (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
          T.coordinateMap.hom ψ _).mp (hP i).le α hα⟩
    have hsum : DiagonalizableGroup.pairing α μ =
        ∑ i ∈ Finset.range (orderOf w), DiagonalizableGroup.pairing α (ψ.comp (w ^ i).toMonoidHom) := by
      simp only [μ, DiagonalizableGroup.pairing_def, prod_apply, toAdd_prod]
    have hne : (Finset.range (orderOf w)).Nonempty := Finset.nonempty_range_iff.mpr hw.orderOf_pos.ne'
    rw [hsum]
    by_cases h : 0 ≤ DiagonalizableGroup.pairing α ψ
    · have := Finset.sum_pos (fun i _ ↦ lt_of_le_of_ne ((hsign i).mpr h) (hreg i α hα).symm) hne
      exact ⟨this.ne', iff_of_true this.le h⟩
    · have := Finset.sum_neg (fun i _ ↦ not_le.mp (mt (hsign i).mp h)) hne
      exact ⟨this.ne, iff_of_false this.not_ge h⟩
  refine ⟨μ, fun α hα ↦ (key α hα).1, le_antisymm ?_ ?_, ?_⟩
  · exact (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
      T.coordinateMap.hom ψ μ).mpr fun α hα ↦ (key α hα).2.mpr
  · exact (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
      T.coordinateMap.hom μ ψ).mpr fun α hα ↦ (key α hα).2.mp
  · -- the composition with `w` permutes the summands cyclically
    refine Finset.map_prod_range_eq_self_of_periodic (MonoidHom.compHom' w.toMonoidHom)
      (fun i ↦ ψ.comp (w ^ i).toMonoidHom) (by rw [pow_orderOf_eq_one, pow_zero]) fun i ↦ ?_
    ext x : 1
    simp only [MonoidHom.compHom'_apply_apply, MonoidHom.comp_apply, pow_succ, MulEquiv.coe_toMonoidHom,
      MulAut.mul_apply]

/-- Over an algebraically closed field, a point that normalizes the maximal torus and a Borel subgroup that contains it
is a point of the torus. -/
theorem mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {n : WithConv (H →ₐ[k] k)} (hnT : T.definingIdeal.conjugate n = T.definingIdeal)
    (hnB : B.conjugate n = B) :
    n ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨ψ, hψ, rfl⟩ := exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hB hBT
  let g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
    ⟨n, (BialgHom.mem_normalizerPoints _ T.surjective n).mpr (T.definingIdeal_eq_kerOfSurjective ▸ hnT)⟩
  -- the inverse of `n` acts on the characters by an element `w` of the Weyl group, which is a finite group
  let w := BialgHom.normalizerCharacterHom _ T.surjective g⁻¹
  have hwW (i : ℕ) : w ^ i ∈ BialgHom.weylGroup _ T.surjective :=
    pow_mem ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨g⁻¹, rfl⟩) i
  have hw : IsOfFinOrder w := by
    have := isOfFinOrder_of_finite (⟨w, pow_one w ▸ hwW 1⟩ : BialgHom.weylGroup _ T.surjective)
    exact Submonoid.isOfFinOrder_coe.mpr this
  obtain ⟨μ, hμ, -, hμw⟩ := exists_comp_eq_self_of_forall_parabolicDefiningHopfIdeal_eq T (ψ := ψ) hw
    (fun i ↦ BialgHom.pairing_comp_ne_zero_of_mem_weylGroup _ T.surjective (hwW i) hψ) fun i ↦ by
      have h := BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective (g ^ i) ψ
      rw [← inv_pow, map_pow] at h
      rw [← h]
      exact (HopfIdeal.smul_eq_conjugate ..).symm.trans <| MulAction.mem_stabilizer_iff.mp (pow_mem
        (MulAction.mem_stabilizer_iff.mpr ((HopfIdeal.smul_eq_conjugate ..).trans hnB)) i)
  -- so `n` lies in the centralizer of the regular cocharacter `μ`
  rw [← leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH T hμ]
  refine (Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ _).ge
    ((BialgHom.conjCocharacter_eq_self_iff _ n).mp ?_)
  exact (BialgHom.conjCocharacter_cocharacter _ T.surjective g μ).trans (congrArg _ hμw)

/-- Over an algebraically closed field, let `B` be a Borel subgroup that contains the maximal torus. Two points of the
normalizer of the torus carry `B` to the same subgroup if and only if they act in the same way on the characters of the
torus, that is, if they induce the same element of the Weyl group. -/
theorem conjugate_eq_conjugate_iff_normalizerCharacterHom_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) (m n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    B.conjugate (m : WithConv (H →ₐ[k] k)) = B.conjugate (n : WithConv (H →ₐ[k] k)) ↔
      BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective m =
        BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n := by
  refine ⟨fun h ↦ ?_, conjugate_eq_conjugate_of_normalizerCharacterHom_eq hH T hBT⟩
  -- `m⁻¹ n` normalizes both the torus and `B`, so it is a point of the torus
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul,
    normalizerCharacterHom_eq_one_iff_mem_quotientPointsSubgroup_definingIdeal hH T]
  refine mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self hH T hB hBT ?_ ?_
  · rw [T.definingIdeal_eq_kerOfSurjective]
    exact (BialgHom.mem_normalizerPoints _ T.surjective _).mp (m⁻¹ * n).property
  · rw [← HopfIdeal.smul_eq_conjugate, ← HopfIdeal.smul_eq_conjugate] at h
    rw [← HopfIdeal.smul_eq_conjugate, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff, h]

/-- Over an algebraically closed field, the Weyl group acts simply transitively on the Borel subgroups that contain the
maximal torus: for two such subgroups `B` and `C` there is exactly one element `w` of the Weyl group such that the
points of the normalizer of the torus that induce `w` carry `B` to `C`. -/
theorem existsUnique_weylGroup_conjugate_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B C : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) C) (hBT : B ≤ T.definingIdeal)
    (hCT : C ≤ T.definingIdeal) :
    ∃! w : BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective,
        BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n = w → B.conjugate n = C := by
  obtain ⟨n, rfl⟩ := exists_normalizerPoints_conjugate_eq T hB hC hBT hCT
  refine ⟨⟨_, (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨n, rfl⟩⟩,
    fun m hm ↦ (conjugate_eq_conjugate_iff_normalizerCharacterHom_eq hH T hB hBT m n).mpr hm, fun ⟨w, hw⟩ hwC ↦ ?_⟩
  obtain ⟨m, rfl⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mp hw
  exact Subtype.ext ((conjugate_eq_conjugate_iff_normalizerCharacterHom_eq hH T hB hBT m n).mp (hwC m rfl))

end Dynamic

/-- **Borel subgroups are their own normalizers**, for points over the base field: let `B` be a Borel subgroup of a
connected reductive group over an algebraically closed field `k`. Then every `k`-point `g` with `g B g⁻¹ = B` is a point
of `B`. -/
theorem mem_quotientPointsSubgroup_of_conjugate_eq_self {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B : HopfIdeal k H} (hH : reductiveCommHopfAlgProperty k H) (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    {g : WithConv (H →ₐ[k] k)} (hg : B.conjugate g = B) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := H.obj)
  have hT := T.isMaximalTorus_definingIdeal
  -- it is enough to treat one Borel subgroup `C`, which we take to contain a maximal torus `T`
  obtain ⟨C, hCT, hC⟩ := hT.exists_isBorelOverAlgClosed_le (H := H)
  refine hC.mem_quotientPointsSubgroup_of_conjugate_eq_self (fun g hg ↦ ?_) hB hg
  -- the maximal tori `g T g⁻¹` and `T` of `C` are conjugate by a point `b` of `C`
  obtain ⟨b, hb, hbT⟩ := (HopfIdeal.IsMaximalTorus.conjugate (H := H) hT
    g).exists_mem_quotientPointsSubgroup_conjugate_eq hT (hg.ge.trans (HopfIdeal.conjugate_mono g hCT)) hCT
  -- so `b g` normalizes both `T` and `C`
  have hbg := mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self (n := b * g) hH T hC hCT
    (by rw [HopfIdeal.conjugate_mul, hbT])
    (by rw [HopfIdeal.conjugate_mul, hg, HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb])
  exact (Subgroup.mul_mem_cancel_left _ hb).mp (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hCT _ hbg)

end Functoriality
