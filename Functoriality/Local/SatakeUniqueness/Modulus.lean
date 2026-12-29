/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Modulus
public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Group.ModulusDeterminant
import Functoriality.Group.RootSpaces.WeightSpaces
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# The modulus character on the split torus

Let `𝒢` be a smooth model over the ring of integers of a nonarchimedean local field `F`, and let `T` be a maximal split
torus of `𝒢`. For cocharacters `ψ` and `μ` of the torus and a unit `u` of `F` this file computes the modulus character
of `P(ψ)(F)` at the point `μ(u)`. It is `|u| ^ T.weightSum ψ μ`, where `T.weightSum ψ μ` is the sum of the pairings of
`μ` with the weights that are positive on `ψ`, counted with their multiplicities. This is the number
`MaximalSplitTorus.modulus` of `Functoriality.Local.SatakeUniqueness.Basic`.

The cocharacter `ψ` need not be regular. This is important, because the formula is also used for the parabolic subgroups
that contain two adjacent Borel subgroups.

The modulus character of `P(ψ)(F)` at `p` is the absolute value of the determinant of the adjoint action of `p` on the
Lie algebra of `U(ψ)` (`ParabolicSubgroup.modulus_eq_normalizedAbsoluteValue_det`). This Lie algebra is the sum of the
weight spaces of the weights that are positive on `ψ`, and `μ(u)` acts on the weight space of `χ` by `u ^ ⟨χ, μ⟩`.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped NNReal TauCeti.PointTopology TensorProduct

namespace Functoriality.MaximalSplitTorus

/-- Let a subspace `E` be the direct sum of the subspaces `W i` for the elements `i` of a finite set `s`. If an
endomorphism of `E` is on `W i` the multiplication with `c i`, then its determinant is the product of the numbers `c i`
to the power `dim (W i)`. -/
private theorem det_eq_prod_pow_finrank {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : ι → Submodule K V} (hW : iSupIndep W) (s : Finset ι) {E : Submodule K V} (hE : E = ⨆ i ∈ s, W i)
    {f : Module.End K E} {c : ι → K} (hf : ∀ i ∈ s, ∀ x : E, (x : V) ∈ W i → f x = c i • x) :
    LinearMap.det f = ∏ i ∈ s, c i ^ Module.finrank K (W i) := by
  classical
  subst hE
  -- in a basis of `E` that is composed of bases of the subspaces `W i`, the matrix is diagonal
  have hW' := DirectSum.isInternal_biSup_submodule_of_iSupIndep (s : Set ι) (hW.comp Subtype.val_injective)
  let b := hW'.collectedBasis fun i ↦ Module.finBasis K _
  have hb : LinearMap.toMatrix b b f = Matrix.diagonal fun i ↦ c i.1 := by
    ext i j
    have h : f (b j) = c j.1 • b j := hf j.1 j.1.2 _ (hW'.collectedBasis_mem _ j)
    rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [ite_eq_right h, ite_eq_right h]
  rw [← LinearMap.det_toMatrix b, hb, Matrix.det_diagonal, Fintype.prod_sigma,
    ← s.prod_coe_sort fun i ↦ c i ^ Module.finrank K (W i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine (Finset.prod_const (c i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, ((W i).comapSubtypeEquivOfLe (le_biSup W i.2)).finrank_eq]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}

/-- The weight spaces of the split torus on the Lie algebra of the group over `F` have the same dimensions as those on
the Lie algebra of the model. -/
private theorem finrank_adjointWeightSpace_genericMap (χ : T.CharacterGroup) :
    Module.finrank F (Derivation.adjointWeightSpace T.genericMap χ) =
      Module.finrank 𝒪[F] (Derivation.adjointWeightSpace T.coordinateMap χ) := by
  have hπ (h : 𝒢.coord) : T.fiberMap F (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom T.CharacterGroup (Algebra.ofId 𝒪[F] F) (T.coordinateMap h) := by
    rw [fiberMap, BialgHom.monoidAlgebraBaseChange_tmul, one_smul]
  have h := FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso 𝒢.genericFiberIso.symm
  rw [Iso.symm_hom] at h
  rw [← Derivation.finrank_adjointWeightSpace_baseChange T.coordinateMap (T.fiberMap F) hπ χ, genericMap, ← h]
  exact (Derivation.adjointWeightSpaceEquiv _ _ χ).finrank_eq.symm

/-- The determinant of the adjoint action of `μ(u)` on the Lie algebra of `U(ψ)`. -/
private theorem det_adjointUnipotent (ψ μ : T.CocharacterGroup) (u : Fˣ)
    {p : (⟨T.generic ψ⟩ : ParabolicSubgroup H).points F}
    (hp : (p : Points H F) = Cocharacter.pointsHom F (T.generic μ) u) :
    LinearMap.det ((⟨T.generic ψ⟩ : ParabolicSubgroup H).adjointUnipotent F p) = ((u ^ T.weightSum ψ μ : Fˣ) : F) := by
  let c := Derivation.cotangentLinearEquiv (R := F) (A := H.obj) (B := F)
  let V := Derivation.adjointWeightSpace T.genericMap
  have hs := T.finite_setOf_pairing_pos ψ
  have hW : iSupIndep fun χ ↦ (V χ).map c.toLinearMap :=
    (iSupIndep_adjointWeightSpace T.genericMap).map_orderIso (Submodule.orderIsoMapComap c)
  -- the Lie algebra of `U(ψ)` is the sum of the weight spaces of the weights that are positive on `ψ`
  have hE : ((⟨T.generic ψ⟩ : ParabolicSubgroup H).unipotentIdeal.lieSubalgebra (B := F)).toSubmodule =
      ⨆ χ ∈ hs.toFinset, (V χ).map c.toLinearMap := by
    rw [← T.cocharacter_genericMap, BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule,
      Submodule.map_iSup]
    refine iSup_congr fun χ ↦ ?_
    rw [Submodule.map_iSup]
    refine le_antisymm (iSup_le fun h ↦ ?_) (iSup_le fun h ↦ le_iSup_of_le (hs.mem_toFinset.mp h).2 le_rfl)
    by_cases hχ : χ ∈ T.weights
    · exact le_iSup_of_le (hs.mem_toFinset.mpr ⟨hχ, h⟩) le_rfl
    · have hχ1 : χ ≠ 1 := by
        rintro rfl
        exact h.ne' (DiagonalizableGroup.pairing_one_left ψ)
      rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχ1
        (T.nontrivialAdjointWeights_genericMap ▸ hχ), Submodule.map_bot]
      exact bot_le
  rw [det_eq_prod_pow_finrank hW hs.toFinset hE (c := fun χ ↦ ((u ^ DiagonalizableGroup.pairing χ μ : Fˣ) : F)) ?_]
  · rw [weightSum, finsum_mem_eq_finite_toFinset_sum _ hs]
    induction hs.toFinset using Finset.cons_induction with
    | empty => simp
    | cons χ s hχ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, zpow_add, Units.val_mul, ih, LinearEquiv.finrank_map_eq,
        finrank_adjointWeightSpace_genericMap, mul_comm (Nat.cast _), zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  · rintro χ - x ⟨y, hy, hxy⟩
    -- `μ(u)` acts on the weight space of `χ` by `u ^ ⟨χ, μ⟩`
    let _ := Derivation.adjointComodule (R := F) (H := H.obj)
    refine Subtype.ext ?_
    rw [ParabolicSubgroup.coe_adjointUnipotent_apply, hp, ← hxy]
    refine (Derivation.cotangentLinearEquiv_basePointsRepresentation _ y).symm.trans ?_
    have hy' : y ∈ Derivation.adjointWeightSpace T.genericMap χ := hy
    rw [Derivation.adjointWeightSpace_eq_weightSpace] at hy'
    rw [← T.cocharacter_genericMap, BialgHom.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace _ _
      (T.genericMap.weightSpace_le_cocharacterWeightSpace_cocharacter _ μ χ hy')]
    exact (map_smul c _ y).trans (congrArg _ hxy)

/-- **The modulus character of `P(ψ)` on the split torus.** The value at `μ(u)` of the modulus character of the group
`P(ψ)(F)`, the factor by which the conjugation with `μ(u)` scales Haar measure on `U(ψ)(F)`, is
`T.modulus u ψ μ = |u| ^ T.weightSum ψ μ`. The cocharacter `ψ` need not be regular. -/
theorem modulus_points_eq (ψ μ : T.CocharacterGroup) (u : Fˣ)
    {p : (⟨T.generic ψ⟩ : ParabolicSubgroup H).points F}
    (hp : (p : Points H F) = Cocharacter.pointsHom F (T.generic μ) u) :
    (((⟨T.generic ψ⟩ : ParabolicSubgroup H).modulus F p : ℝ≥0) : ℝ) = T.modulus u ψ μ := by
  have : Algebra.Smooth F H.obj := Algebra.Smooth.of_equiv (A := F ⊗[𝒪[F]] 𝒢.coord)
    (CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)).toAlgEquiv
  rw [ParabolicSubgroup.modulus_eq_normalizedAbsoluteValue_det, det_adjointUnipotent ψ μ u hp,
    Units.val_zpow_eq_zpow_val, map_zpow₀, modulus]
  push_cast
  rfl

end Functoriality.MaximalSplitTorus
