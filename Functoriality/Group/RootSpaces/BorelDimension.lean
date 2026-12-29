/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Group.RootSpaces.Borel
import Functoriality.Group.RootSpaces.PositiveRoots
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The dimension of a Borel subgroup, in every characteristic

Let `T` be a split maximal torus of rank `r` of a connected reductive group `G` over a field. We compute the dimensions
of the closed subgroups that contain `T` from the roots:

* The Lie algebra of such a subgroup has the dimension `r` plus the number of its positive roots
  (`finrank_lieSubalgebra_eq_add_ncard_isPositiveRoot`). This is also the dimension of the subgroup, if it is smooth
  (`ringKrullDim_quotient_eq_add_ncard_isPositiveRoot`).
* The dimension of `G` is `r` plus the number of roots (`ringKrullDim_eq_add_ncard_nontrivialAdjointWeights`).
* Over an algebraically closed field, half of the roots are positive for a Borel subgroup that contains `T`
  (`ncard_nontrivialAdjointWeights_eq_two_mul_ncard_isPositiveRoot`). So the dimension of every Borel subgroup is `r`
  plus half the number of roots (`ringKrullDim_quotient_eq_add_ncard_nontrivialAdjointWeights_div_two`). In particular
  it depends only on `r` and on the dimension of `G`. So the Borel subgroups of two reductive groups with the same
  dimension and the same rank have the same dimension, also if the groups are defined over different fields.

The dimension of an affine group is the Krull dimension of its coordinate ring. A closed subgroup is given by a Hopf
ideal `B` of the coordinate ring `H` of `G`, so its dimension is that of `H ⧸ B.toIdeal`. The dimension of the torus `T`
is `r` (`ringKrullDim_quotient_definingIdeal`).

*Proof.* The Lie algebra is the direct sum of the Lie algebra of `T`, which has the dimension `r`, and of the root
spaces of the positive roots, which are lines. For a Borel subgroup that contains `T`, `α ↦ -α` is a bijection from the
positive roots to the other roots (`isPositiveRoot_neg_iff`). Every Borel subgroup is conjugate to one that contains
`T`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Chapters 7 and 8.
-/

@[expose] public section

open CategoryTheory Module TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The Lie algebra of a split maximal torus of rank `r` has the dimension `r`. -/
theorem finrank_lieSubalgebra_definingIdeal (T : SplitMaximalTorus k H r) :
    finrank k (T.definingIdeal.lieSubalgebra (B := k)) = r := by
  rw [T.definingIdeal_eq_kerOfSurjective, BialgHom.lieSubalgebra_kerOfSurjective]
  refine (LinearMap.finrank_range_of_inj (f := (derivationCompLieHom (B := k) T.coordinateMap.hom).toLinearMap)
    (derivationCompLieHom_injective_of_surjective _ T.surjective)).trans ?_
  rw [finrank_eq_card_basis (SplitTorus.tangentBasis (R := k) (B := k) (I := ULift.{u} (Fin r)))]
  simp

/-- A split maximal torus of rank `r` has the dimension `r`. -/
theorem ringKrullDim_quotient_definingIdeal (T : SplitMaximalTorus k H r) :
    ringKrullDim (H ⧸ T.definingIdeal.toIdeal) = r := by
  have : Algebra.Smooth k (H ⧸ T.definingIdeal.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp (T.splitTorus_quotient.torus k _).smooth
  rw [HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth, finrank_lieSubalgebra_definingIdeal]

/-- The dimension of the Lie algebra of a closed subgroup that contains the maximal torus is the rank of the torus plus
the number of positive roots of the subgroup. -/
theorem finrank_lieSubalgebra_eq_add_ncard_isPositiveRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal) :
    finrank k (B.lieSubalgebra (B := k)) = r + {α | T.IsPositiveRoot B α}.ncard := by
  let e := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
  let W (α : ULift.{u} (Fin r) →₀ ℤ) := Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)
  have hfin : {α | T.IsPositiveRoot B α}.Finite :=
    ((Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).preimage
      Multiplicative.ofAdd.injective.injOn).subset fun α hα ↦ ((T.isPositiveRoot_iff B α).mp hα).1
  have hW : iSupIndep W := (iSupIndep_adjointWeightSpace _).comp Multiplicative.ofAdd.injective
  have h0 : (0 : ULift.{u} (Fin r) →₀ ℤ) ∉ hfin.toFinset := fun h ↦
    (Derivation.mem_nontrivialAdjointWeights.mp ((T.isPositiveRoot_iff B 0).mp (hfin.mem_toFinset.mp h)).1).1 rfl
  -- the Lie algebra of the torus is the weight space of the trivial character
  have hT : (T.definingIdeal.lieSubalgebra (B := k)).toSubmodule = (W 0).map e.toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv]
    refine Iff.trans ?_ (mem_adjointWeightSpace_one_iff hH T).symm
    rw [LinearEquiv.apply_symm_apply, LieSubalgebra.mem_toSubmodule]
  have hW₀ : finrank k (W 0) = r := (e.finrank_map_eq (W 0)).symm.trans <|
    (congrArg (fun V : Submodule k _ ↦ finrank k V) hT.symm).trans (finrank_lieSubalgebra_definingIdeal T)
  have hsum : (⨆ α, ⨆ _ : T.IsPositiveRoot B α, W α) = ⨆ α ∈ hfin.toFinset, W α := by simp
  have hB : (B.lieSubalgebra (B := k)).toSubmodule = (⨆ α ∈ insert 0 hfin.toFinset, W α).map e.toLinearMap := by
    rw [lieSubalgebra_eq_sup_iSup_isPositiveRoot hH T hBT, hT, hsum, Finset.iSup_insert, Submodule.map_sup]
  calc finrank k (B.lieSubalgebra (B := k)) = finrank k ↥(⨆ α ∈ insert 0 hfin.toFinset, W α) :=
        (congrArg (fun V : Submodule k _ ↦ finrank k V) hB).trans (e.finrank_map_eq _)
    _ = r + ∑ α ∈ hfin.toFinset, 1 := by
        rw [finrank_biSup_eq_sum_finrank_of_iSupIndep hW, Finset.sum_insert h0, hW₀]
        exact congrArg (r + ·) (Finset.sum_congr rfl fun α hα ↦ finrank_adjointWeightSpace_eq_one hH T
          ((T.isPositiveRoot_iff B α).mp (hfin.mem_toFinset.mp hα)).1)
    _ = r + {α | T.IsPositiveRoot B α}.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hfin]

/-- The dimension of a smooth closed subgroup that contains the maximal torus is the rank of the torus plus the number
of positive roots of the subgroup. -/
theorem ringKrullDim_quotient_eq_add_ncard_isPositiveRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} [Algebra.Smooth k (H ⧸ B.toIdeal)] (hBT : B ≤ T.definingIdeal) :
    ringKrullDim (H ⧸ B.toIdeal) = r + {α | T.IsPositiveRoot B α}.ncard := by
  rw [B.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth,
    finrank_lieSubalgebra_eq_add_ncard_isPositiveRoot hH T hBT]
  norm_cast

/-- The dimension of a connected reductive group is the rank of a split maximal torus plus the number of roots. -/
theorem ringKrullDim_eq_add_ncard_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r) :
    ringKrullDim H = r + (Derivation.nontrivialAdjointWeights T.coordinateMap.hom).ncard := by
  have := hH.smooth
  have e : (H ⧸ (⊥ : HopfIdeal k H).toIdeal) ≃ₐ[k] H := by
    rw [HopfIdeal.bot_toIdeal]
    exact AlgEquiv.quotientBot k H
  have : Algebra.Smooth k (H ⧸ (⊥ : HopfIdeal k H).toIdeal) := .of_equiv e.symm
  -- the whole group is the closed subgroup of the zero ideal, and every root is positive for it
  have h (α : ULift.{u} (Fin r) →₀ ℤ) : T.IsPositiveRoot ⊥ α ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
    rw [T.isPositiveRoot_iff, HopfIdeal.lieSubalgebra_bot]
    exact and_iff_left fun _ _ ↦ trivial
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_quotient_eq_add_ncard_isPositiveRoot hH T bot_le]
  simp only [h]
  rfl

/-- Over an algebraically closed field, half of the roots are positive for a Borel subgroup that contains the maximal
torus. -/
theorem ncard_nontrivialAdjointWeights_eq_two_mul_ncard_isPositiveRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBT : B ≤ T.definingIdeal) :
    (Derivation.nontrivialAdjointWeights T.coordinateMap.hom).ncard = 2 * {α | T.IsPositiveRoot B α}.ncard := by
  let Φ : Set (ULift.{u} (Fin r) →₀ ℤ) :=
    {α | Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom}
  let P : Set (ULift.{u} (Fin r) →₀ ℤ) := {α | T.IsPositiveRoot B α}
  have hP : P ⊆ Φ := fun α hα ↦ ((T.isPositiveRoot_iff B α).mp hα).1
  -- the roots that are not positive are the negatives of the positive roots
  have hneg : Φ \ P = Neg.neg '' P := by
    ext α
    constructor
    · rintro ⟨hα, hα'⟩
      exact ⟨-α, (isPositiveRoot_neg_iff hH T hB hBT hα).mpr hα', neg_neg α⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨inv_mem_nontrivialAdjointWeights hH T (hP hβ),
        fun h ↦ (isPositiveRoot_neg_iff hH T hB hBT (hP hβ)).mp h hβ⟩
  have h : (Φ \ P).ncard + P.ncard = Φ.ncard := Set.ncard_sdiff_add_ncard_of_subset hP
    ((Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).preimage Multiplicative.ofAdd.injective.injOn)
  rw [hneg, Set.ncard_image_of_injective P neg_injective, ← two_mul] at h
  exact h.symm

/-- Over an algebraically closed field, the dimension of a Borel subgroup is the rank of a maximal torus plus half the
number of roots. The number of roots is even, by `ncard_nontrivialAdjointWeights_eq_two_mul_ncard_isPositiveRoot`. -/
theorem ringKrullDim_quotient_eq_add_ncard_nontrivialAdjointWeights_div_two
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B) :
    ringKrullDim (H ⧸ B.toIdeal) =
      r + ((Derivation.nontrivialAdjointWeights T.coordinateMap.hom).ncard / 2 : ℕ) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  -- `B` is conjugate to a Borel subgroup `C` that contains the torus
  obtain ⟨C, hCT, hC⟩ := T.isMaximalTorus_definingIdeal.exists_isBorelOverAlgClosed_le
    (H := FiniteTypeCommHopfAlgCat.of k H)
  obtain ⟨g, rfl⟩ := hC.exists_conjugate_eq hB
  have : Algebra.Smooth k (H ⧸ C.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hC).2.prop.smooth
  rw [ringKrullDim_eq_of_ringEquiv (C.quotientConjugationEquiv _ g rfl).toAlgEquiv.toRingEquiv,
    ringKrullDim_quotient_eq_add_ncard_isPositiveRoot hH T hCT,
    ncard_nontrivialAdjointWeights_eq_two_mul_ncard_isPositiveRoot hH T hC hCT, Nat.mul_div_cancel_left _ two_pos]

end Functoriality
