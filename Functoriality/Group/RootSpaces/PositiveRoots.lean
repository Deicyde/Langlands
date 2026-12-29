/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Positive roots of a subgroup that contains a maximal torus, in every characteristic

Let `T` be a split maximal torus of a connected reductive group `G` over a field, and let `B` be a closed subgroup of
`G` that contains `T`. A root `α` is positive for `B` if its root space lies in the Lie algebra of `B`; this is
`TauCeti.SplitMaximalTorus.IsPositiveRoot`. We prove two facts:

* The Lie algebra of `B` is the sum of the Lie algebra of `T` and of the root spaces of the positive roots
  (`lieSubalgebra_eq_sup_iSup_isPositiveRoot`).
* If `B` is smooth, connected and solvable, then `α` and `-α` are not both positive (`not_isPositiveRoot_neg`).

TauCeti has both facts in characteristic zero. The first one follows from the results on root spaces in
`Functoriality.Group.RootSpaces.Levi` in the same way as there. The proof of the second one is different. In
characteristic zero opposite root spaces have a nonzero bracket, but for `PGL₂` in characteristic two this bracket is
zero. So we argue with the groups.

*Proof of the second fact.* There is a cocharacter `ψ` of `T` such that `α` and `-α` are the only roots `β` with
`⟨β, ψ⟩ = 0` (`exists_pairing_eq_zero_forall_eq_or_eq_inv`). Let `Z(ψ)` be its centralizer. Its Lie algebra is the sum
of the Lie algebra of `T` and of the root spaces of `α` and `-α`. If both roots are positive for `B`, then this is
contained in the Lie algebra of `B`. In positive characteristic this alone does not give an inclusion of the groups. But
`B ∩ Z(ψ)` is the centralizer of `ψ` in `B`, so it is smooth. It has the same Lie algebra as the connected group `Z(ψ)`,
so the two are equal, and `B` contains `Z(ψ)`. Hence the reductive group `Z(ψ)` is solvable, so it is a torus. Since it
contains `T`, it is equal to `T`. This is a contradiction, because the Lie algebra of `T` does not contain the root
space of `α`.

The closed subgroups are given by Hopf ideals, so inclusions are reversed: `B ≤ T.definingIdeal` says that the subgroup
`B` contains `T`.

The proofs of `isPositiveRoot_of_mem_lieSubalgebra` and `lieSubalgebra_eq_sup_iSup_isPositiveRoot` are adapted from
TauCeti (`TauCeti/Algebra/AlgebraicGroup/Pinning/UnipotentRadical.lean`, commit `cfcbe3f`, copyright 2026 The Tau Ceti
contributors, Apache-2.0).

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Chapters 7 and 8.
-/

@[expose] public section

open CategoryTheory Module TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- A smooth closed subgroup that contains `T` contains the centralizer `Z(ψ)` as soon as its Lie algebra does. -/
private theorem le_leviDefiningHopfIdeal_of_lieSubalgebra_le [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} [Algebra.Smooth k (H ⧸ B.toIdeal)] (hBT : B ≤ T.definingIdeal)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (h : (Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).lieSubalgebra (B := k) ≤
      B.lieSubalgebra (B := k)) :
    B ≤ Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  let Z := Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)
  let q := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  let π : H ⧸ B.toIdeal →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    Bialgebra.Quotient.liftBialgHom B.toIdeal T.coordinateMap.hom fun x hx ↦ (T.mem_definingIdeal x).mp (hBT hx)
  have hπ : π.comp q = T.coordinateMap.hom := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  -- the intersection of `B` and `Z(ψ)` is the centralizer of `ψ` in `B`, so it is smooth
  have hs := BialgHom.smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.quotient (.of k H) B) (π.cocharacter ψ)
  rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective q (Bialgebra.Quotient.mkBialgHom_surjective _),
    BialgHom.cocharacter_comp, hπ, smoothCommHopfAlgProperty_iff] at hs
  have e : ((H ⧸ B.toIdeal) ⧸ (Z.map q).toIdeal) ≃ₐ[k] H ⧸ (Z ⊔ B).toIdeal := by
    rw [HopfIdeal.map_toIdeal, HopfIdeal.sup_toIdeal, sup_comm]
    exact DoubleQuot.quotQuotEquivQuotSupₐ k B.toIdeal Z.toIdeal
  have : Algebra.Smooth k (H ⧸ (Z ⊔ B).toIdeal) := @Algebra.Smooth.of_equiv _ _ _ _ _ _ _ _ hs e
  exact HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth
    (T.coordinateMap.hom.cocharacter
      ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal h

/-- If a connected solvable closed subgroup contains the centralizer `Z(ψ)`, then `⟨α, ψ⟩ ≠ 0` for every root `α`. -/
private theorem pairing_ne_zero_of_le_leviDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (h : B ≤ Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : DiagonalizableGroup.pairing α ψ ≠ 0 := by
  intro hαψ
  -- `Z(ψ)` is reductive and solvable, so it is a torus, and it is contained in the maximal torus `T`
  have hZ := (reductive_quotient_leviDefiningHopfIdeal_cocharacter hH T ψ).torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_surjective k (CommHopfAlgCat.quotientMapOfLe H h)
      (CommHopfAlgCat.quotientMapOfLe_surjective H h) hB.geometricallySolvable)
  have hTZ := ((HopfIdeal.isMaximalTorus_iff ..).mp T.isMaximalTorus_definingIdeal).2 _ hZ
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  -- so the root space of `α` lies in the Lie algebra of `T`, the weight space of the trivial character
  obtain ⟨hα₁, hα₀⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₀
  have hxZ : Derivation.cotangentLinearEquiv (B := k) x ∈ (Cocharacter.leviDefiningHopfIdeal
      (T.coordinateMap.hom.cocharacter ψ)).lieSubalgebra (B := k) := by
    rw [← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule]
    exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hαψ hx))
  have hx₁ := (mem_adjointWeightSpace_one_iff hH T).mpr (HopfIdeal.lieSubalgebra_antitone hTZ hxZ)
  exact hx₀ (Submodule.disjoint_def.mp ((iSupIndep_adjointWeightSpace _).pairwiseDisjoint hα₁) x hx hx₁)

/-- A smooth connected solvable closed subgroup `B` that contains the maximal torus, for example a Borel subgroup, does
not have a pair `α`, `-α` of positive roots. -/
theorem not_isPositiveRoot_neg
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    ¬ T.IsPositiveRoot B (-α) := by
  intro hα'
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have : Algebra.Smooth k (H ⧸ B.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hB.smooth
  obtain ⟨hw, hαB⟩ := (T.isPositiveRoot_iff B α).mp hα
  -- a cocharacter `ψ` such that `α` and `-α` are the only roots that pair to zero with it
  obtain ⟨ψ, hψ, hs⟩ := exists_pairing_eq_zero_forall_eq_or_eq_inv hH T hw
  refine pairing_ne_zero_of_le_leviDefiningHopfIdeal hH T hB
    (le_leviDefiningHopfIdeal_of_lieSubalgebra_le T hBT ψ ?_) hw hψ
  -- the Lie algebra of `Z(ψ)` is the sum of the weight spaces of the characters `1`, `α` and `-α`
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule, Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun χ hχ x hx ↦ ?_
  by_cases h₁ : χ = 1
  · exact HopfIdeal.lieSubalgebra_antitone hBT ((mem_adjointWeightSpace_one_iff hH T).mp (h₁ ▸ hx))
  by_cases hχw : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  · rcases hs χ hχw hχ with rfl | rfl
    · exact hαB x hx
    · exact ((T.isPositiveRoot_iff B _).mp hα').2 x hx
  · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h₁ hχw, Submodule.mem_bot] at hx
    exact hx ▸ zero_mem _

/-- A root is positive for `B` as soon as the Lie algebra of `B` contains one nonzero vector of its root space, because
root spaces are lines. -/
theorem isPositiveRoot_of_mem_lieSubalgebra
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0) {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx₀ : x ≠ 0) (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hxB : Derivation.cotangentLinearEquiv (B := k) x ∈ B.lieSubalgebra (B := k)) : T.IsPositiveRoot B α := by
  have hw : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h ↦ hα (ofAdd_eq_one.mp h), fun h ↦ hx₀ ((Submodule.eq_bot_iff _).mp h x hx)⟩
  refine (T.isPositiveRoot_iff B α).mpr ⟨hw, fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx⟩ (by simpa using hx₀)).mp
    (finrank_adjointWeightSpace_eq_one hH T hw) ⟨y, hy⟩
  obtain rfl : c • x = y := congrArg Subtype.val hc
  rw [map_smul]
  exact (B.lieSubalgebra (B := k)).smul_mem c hxB

/-- The Lie algebra of a closed subgroup that contains the maximal torus is the sum of the Lie algebra of the torus and
of the root spaces of the positive roots. -/
theorem lieSubalgebra_eq_sup_iSup_isPositiveRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal) :
    (B.lieSubalgebra (B := k)).toSubmodule =
      (T.definingIdeal.lieSubalgebra (B := k)).toSubmodule ⊔
        (⨆ α, ⨆ _ : T.IsPositiveRoot B α,
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap := by
  refine le_antisymm ?_ (sup_le (HopfIdeal.lieSubalgebra_antitone hBT) ?_)
  · rw [B.lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace T.coordinateMap.hom
      fun x hx ↦ (T.mem_definingIdeal x).mp (hBT hx)]
    refine iSup_le fun α ↦ ?_
    rintro _ ⟨hB, x, hx, rfl⟩
    by_cases hα : α = 1
    · exact Submodule.mem_sup_left ((mem_adjointWeightSpace_one_iff hH T).mp (hα ▸ hx))
    · refine Submodule.mem_sup_right (Submodule.mem_map_of_mem ?_)
      by_cases hx₀ : x = 0
      · exact hx₀ ▸ zero_mem _
      · have hpos : T.IsPositiveRoot B α.toAdd := isPositiveRoot_of_mem_lieSubalgebra hH T
          (fun h ↦ hα (congrArg Multiplicative.ofAdd h)) hx₀ hx hB
        exact Submodule.mem_iSup_of_mem α.toAdd (Submodule.mem_iSup_of_mem hpos hx)
  · rw [Submodule.map_le_iff_le_comap]
    exact iSup₂_le fun α hα x hx ↦ ((T.isPositiveRoot_iff B α).mp hα).2 x hx

end Functoriality
