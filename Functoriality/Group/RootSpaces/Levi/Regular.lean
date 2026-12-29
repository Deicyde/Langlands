/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.Levi.UnipotentIntersection
import Functoriality.Group.RootSpaces.Parabolic
import Functoriality.Group.RootSpaces.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# Regular cocharacters and the Weyl group

Let `T` be a maximal torus of a connected reductive group `G` over an algebraically closed field. A cocharacter `ψ` of
`T` is regular if `⟨β, ψ⟩ ≠ 0` for all roots `β`. Then the group `P(ψ)` is connected and solvable, by
`Functoriality.Group.RootSpaces.Parabolic`, so it lies in a Borel subgroup.

## Main results

* `exists_pairing_pos_forall_pairing_ne_zero`: for every root `α` there is a regular cocharacter `ψ` with `⟨α, ψ⟩ > 0`.
* `exists_isBorelOverAlgClosed_le_parabolicDefiningHopfIdeal`: some Borel subgroup contains `P(ψ)` if `ψ` is regular.
* `eq_augmentation_of_unipotentDefiningHopfIdeal_le`: a smooth connected subgroup of a unipotent group `U(l)` that lies
  in every Borel subgroup containing `T` is trivial. This is the theorem of
  `Functoriality.Group.RootSpaces.Levi.UnipotentIntersection` for the subgroups of `U(l)`.
* `exists_normalizerCharacterHom_ne_one`: if there is a root `α`, then the Weyl group of `T` is not trivial. Otherwise
  only one Borel subgroup contains `T`. It contains `U(ψ)` for a regular `ψ` with `⟨α, ψ⟩ > 0`, so `U(ψ)` is trivial.
  But its Lie algebra contains the root space of `α`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 20.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- For every root `α` there is a cocharacter of the torus that is positive on `α` and does not vanish on any root. -/
theorem exists_pairing_pos_forall_pairing_ne_zero (T : SplitMaximalTorus k H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ, 0 < DiagonalizableGroup.pairing α ψ ∧
      ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing β ψ ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl
  rcases (hψ α hα).lt_or_gt with h | h
  · exact ⟨ψ⁻¹, (DiagonalizableGroup.pairing_inv_right α ψ).symm ▸ neg_pos.mpr h,
      fun β hβ ↦ (DiagonalizableGroup.pairing_inv_right β ψ).symm ▸ neg_ne_zero.mpr (hψ β hβ)⟩
  · exact ⟨ψ, h, hψ⟩

variable [IsAlgClosed k]

/-- Over an algebraically closed field, if no root pairs to zero with `ψ`, then some Borel subgroup contains the dynamic
subgroup `P(ψ)`. -/
theorem exists_isBorelOverAlgClosed_le_parabolicDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing β ψ ≠ 0) :
    ∃ B : HopfIdeal k H, HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B ∧
      B ≤ parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  obtain ⟨B, hBP, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate_le (FiniteTypeCommHopfAlgCat.of k H)
    (isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter hH T hψ)
  exact ⟨B, (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance, hB⟩, hBP⟩

/-- Let `l` be a cocharacter of a connected reductive group over an algebraically closed field. A smooth connected
subgroup of the unipotent group `U(l)` that lies in every Borel subgroup containing the maximal torus is trivial. -/
theorem eq_augmentation_of_unipotentDefiningHopfIdeal_le
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {l : H →ₐc[k] LaurentPolynomial k} {J : HopfIdeal k H} (hlJ : l.unipotentDefiningHopfIdeal ≤ J)
    (hJs : smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H J))
    (hJc : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H J))
    (hle : ∀ B, HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B → B ≤ T.definingIdeal → B ≤ J) :
    J = HopfIdeal.augmentation k H := by
  have := hH.smooth
  have hU := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    (BialgHom.smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of k H) l)).2
  exact eq_augmentation_of_forall_isBorelOverAlgClosed_le_definingIdeal hH T hJs hJc
    (hU.of_surjective (CommHopfAlgCat.quotientMapOfLe H hlJ).hom (CommHopfAlgCat.quotientMapOfLe_surjective H hlJ)) hle

/-- If a maximal torus of a connected reductive group over an algebraically closed field has a root, then its Weyl group
is not trivial. -/
theorem exists_normalizerCharacterHom_ne_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective,
      BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n ≠ 1 := by
  by_contra! h
  have := hH.smooth
  obtain ⟨ψ, hαψ, hψ⟩ := exists_pairing_pos_forall_pairing_ne_zero T hα
  obtain ⟨B, hB, hBP⟩ := exists_isBorelOverAlgClosed_le_parabolicDefiningHopfIdeal hH T hψ
  have hBT := hBP.trans (parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal T ψ)
  let l := T.coordinateMap.hom.cocharacter ψ
  -- If the Weyl group is trivial, then `B` is the only Borel subgroup that contains `T`, so `U(ψ)` is trivial.
  have hU : l.unipotentDefiningHopfIdeal = HopfIdeal.augmentation k H := by
    refine eq_augmentation_of_unipotentDefiningHopfIdeal_le hH T le_rfl
      (BialgHom.smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of k H) l)
      (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l) fun C hC hCT ↦ ?_
    obtain ⟨n, rfl⟩ := exists_normalizerPoints_conjugate_eq T hB hC hBT hCT
    rw [conjugate_eq_conjugate_of_normalizerCharacterHom_eq hH T hBT ((h n).trans (map_one _).symm), Subgroup.coe_one,
      B.conjugate_one]
    exact hBP.trans (BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
  -- But the Lie algebra of `U(ψ)` contains the root space of `α`.
  have hLie := BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule T.coordinateMap.hom ψ
  rw [hU, HopfIdeal.lieSubalgebra_augmentation, LieSubalgebra.bot_toSubmodule, eq_comm, Submodule.map_eq_bot_iff,
    iSup₂_eq_bot] at hLie
  exact ((Derivation.mem_nontrivialAdjointWeights ..).mp hα).2 (hLie α hαψ)

end Functoriality
