/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearDual
public import Functoriality.Group.PinnedForm
public import Functoriality.Local.PrincipalSeries
import Functoriality.Group.StandardSubgroup
import Functoriality.Group.StandardSubgroup.Bounded
import Functoriality.Group.StandardSubgroup.Points
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The pinned form of `GL_n` and its integral points

Let `F` be a global function field and `k` its field of constants. The main theorem takes a pinned form of the target
group as data. This is a split group over `k` for which a pinning is chosen, an action of the Galois group on it, and an
isomorphism with the target group over the algebraic closure of `F`. The pinned form determines a compact open subgroup
of the points over every completion `F_v`, the *standard subgroup*. This file treats `GL_n`.

* `generalLinearPinnedForm k F n` is the pinned form: the group `GL_n` over `k` with its standard pinning and the
  trivial action of the Galois group. The isomorphism with `GL_n` over `F` is the identity on the matrix entries
  (`generalLinearEquiv`), and it is defined over `F` (`generalLinearEquiv_one_tmul`).
* `generalLinearIntegralPoints n v` is the subgroup `GL_n(𝒪_v)` of `GL_n(F_v)`. A matrix belongs to it exactly if its
  entries are integral and its determinant has the order `0` (`mem_generalLinearIntegralPoints_iff_forall`).
* `standardSubgroup_generalLinearPinnedForm`: the standard subgroup at a place `v` is `GL_n(𝒪_v)`.
* `isHyperspecial_generalLinearIntegralPoints`: it is hyperspecial at every place `v`.

The definition of the standard subgroup refers to the algebraic closure of `F_v`: the functions on the split group have
values there that are integral over `𝒪_v`. For `GL_n` the values belong to `F_v`, and `𝒪_v` is integrally closed.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

section PinnedForm

variable (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ)

/-- The isomorphism of the groups `GL_n` over `k` and over `F`, over the algebraic closure of `F`: it is the identity on
the matrix entries. -/
noncomputable def generalLinearEquiv :
    AlgebraicClosure F ⊗[k] GeneralLinear.coordinateHopfAlgebra k n ≃ₐc[AlgebraicClosure F]
      AlgebraicClosure F ⊗[F] (generalLinear F n).obj :=
  (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k (AlgebraicClosure F) n).trans
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv F (AlgebraicClosure F) n).symm

/-- The isomorphism of the groups `GL_n` over `k` and over `F` is defined over `F`: it extends the scalars of the
functions. -/
theorem generalLinearEquiv_one_tmul (a : GeneralLinear.coordinateHopfAlgebra k n) :
    generalLinearEquiv k F n (1 ⊗ₜ a) =
      1 ⊗ₜ GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k F n (1 ⊗ₜ a) := by
  -- both sides are values of homomorphisms of algebras, and these agree on the matrix entries
  let φ : F ⊗[k] GeneralLinear.coordinateHopfAlgebra k n →ₐ[F] (generalLinear F n).obj :=
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k F n).toBialgHom
  have h : ((generalLinearEquiv k F n).toBialgHom : _ →ₐ[AlgebraicClosure F] _) =
      (Algebra.TensorProduct.map (.id _ _) φ).comp (Algebra.TensorProduct.cancelBaseChange k F (AlgebraicClosure F)
        (AlgebraicClosure F) (GeneralLinear.coordinateHopfAlgebra k n)).symm.toAlgHom := by
    refine GeneralLinear.coordinateHopfAlgebra_baseChange_algHom_ext k _ n fun i j ↦ ?_
    have h₁ : generalLinearEquiv k F n (1 ⊗ₜ GeneralLinear.genericMatrix k n i j) =
        1 ⊗ₜ GeneralLinear.genericMatrix F n i j := by
      refine (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv F (AlgebraicClosure F) n).symm_apply_eq.mpr ?_
      simp only [GeneralLinear.genericMatrix_apply]
      exact (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X ..).trans
        (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X ..).symm
    simp only [GeneralLinear.genericMatrix_apply] at h₁
    refine h₁.trans ((congrArg (1 ⊗ₜ[F] ·)
      (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X k F n i j).symm).trans ?_)
    simp [φ]
  exact (DFunLike.congr_fun h (1 ⊗ₜ a)).trans (by simp [φ])

/-- The **pinned form** of `GL_n`: the group `GL_n` over the field of constants `k` with its standard pinning and the
trivial action of the Galois group. -/
noncomputable def generalLinearPinnedForm : PinnedForm k (generalLinear F n) where
  split := GeneralLinear.coordinateHopfAlgebra k n
  rank := n
  pinning := generalLinearPinning k n
  action := 1
  isOpen_ker_action := by simp
  exists_reindex σ := ⟨.refl _, (Pinning.comapOfIso_refl _).trans (Pinning.reindex_refl _).symm⟩
  equiv := generalLinearEquiv k F n
  equiv_mem_range a := ⟨1 ⊗ₜ GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k F n (1 ⊗ₜ a), by
    rw [generalLinearEquiv_one_tmul]
    simp⟩
  smul_equiv σ a := by
    change _ = generalLinearEquiv k F n (1 ⊗ₜ a)
    rw [generalLinearEquiv_one_tmul, Field.absoluteGaloisGroup.smul_tmul, smul_one]

end PinnedForm

section IntegralPoints

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The group `GL_n(𝒪_v)` of **integral points** of `GL_n`: the points of `GL_n(F_v)` that come from invertible matrices
over the ring of integers. -/
noncomputable def generalLinearIntegralPoints (n : ℕ) (v : Place k F) :
    Subgroup (Points (generalLinear F n) v.Completion) :=
  (Matrix.GeneralLinearGroup.map (algebraMap v.completionPlace.integers v.Completion)).range.comap
    (generalLinearPoints F n v.Completion).toMulEquiv.toMonoidHom

variable {n : ℕ} {v : Place k F}

/-- A point of `GL_n(F_v)` is integral exactly if its matrix comes from an invertible matrix over the ring of
integers. -/
theorem mem_generalLinearIntegralPoints_iff {g : Points (generalLinear F n) v.Completion} :
    g ∈ generalLinearIntegralPoints n v ↔ ∃ h : GL (Fin n) v.completionPlace.integers,
      Matrix.GeneralLinearGroup.map (algebraMap v.completionPlace.integers v.Completion) h =
        GeneralLinear.pointsMulEquiv n g := by
  rw [generalLinearIntegralPoints, Subgroup.mem_comap, MonoidHom.mem_range]
  exact exists_congr fun h ↦ iff_of_eq (congrArg (_ = ·) (generalLinearPoints_apply g))

/-- A point of `GL_n(F_v)` is integral exactly if the entries of its matrix are integral and its determinant has the
order `0`. -/
theorem mem_generalLinearIntegralPoints_iff_forall {g : Points (generalLinear F n) v.Completion} :
    g ∈ generalLinearIntegralPoints n v ↔
      (∀ i j, (GeneralLinear.pointsMulEquiv n g).val i j ∈ v.completionPlace.integers) ∧
        v.completionPlace.ord (GeneralLinear.pointsMulEquiv n g).val.det = 0 := by
  refine mem_generalLinearIntegralPoints_iff.trans
    ((ValuationRing.integers v.completionPlace.integers v.Completion).mem_range_map_algebraMap_iff.trans ?_)
  refine and_congr (forall₂_congr fun i j ↦ v.completionPlace.integers.valuation_le_one_iff _) ?_
  exact (v.completionPlace.integers.mem_unitGroup_iff (Matrix.GeneralLinearGroup.det _)).symm.trans
    (v.completionPlace.mem_unitGroup_iff_ord_eq_zero _)

/-- All functions on `GL_n` over `k` have integral values at `g ∈ GL_n(F_v)` exactly if the matrix of `g` comes from an
invertible matrix over the ring of integers. -/
private theorem forall_ofConv_mem_integers_iff
    {g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] v.Completion)} :
    (∀ a, g.ofConv a ∈ v.completionPlace.integers) ↔ ∃ h : GL (Fin n) v.completionPlace.integers,
      Matrix.GeneralLinearGroup.map (algebraMap v.completionPlace.integers v.Completion) h =
        GeneralLinear.pointsMulEquiv n g := by
  let φ := IsScalarTower.toAlgHom k v.completionPlace.integers v.Completion
  have h₁ : (∀ a, g.ofConv a ∈ v.completionPlace.integers) ↔
      g ∈ MonoidHom.mrange (AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra k n) φ) := by
    rw [AlgHom.mem_mrange_mapValue_iff (φ := φ) Subtype.val_injective]
    exact forall_congr' fun a ↦ ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨b, hb⟩ ↦ hb ▸ b.2⟩
  rw [h₁, MonoidHom.mem_mrange]
  refine (GeneralLinear.pointsMulEquiv n).toEquiv.exists_congr fun h ↦ ?_
  rw [← (GeneralLinear.pointsMulEquiv n).apply_eq_iff_eq]
  exact iff_of_eq (congrArg (· = _) (GeneralLinear.pointsMulEquiv_mapValue n φ h))

/-- A point of `GL_n(F_v)` as a point of the group over the field of constants, with the same matrix. -/
private theorem exists_point_over_constants (g : Points (generalLinear F n) v.Completion) :
    ∃ g₀ : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] v.Completion),
      GeneralLinear.pointsMulEquiv n g₀ = GeneralLinear.pointsMulEquiv n g ∧
      ∀ a, g₀.ofConv a = g.ofConv (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k F n (1 ⊗ₜ a)) := by
  refine ⟨(AlgHom.baseChangePointsMulEquiv (k := k) (K := F) (A := GeneralLinear.coordinateHopfAlgebra k n)).symm
    (BialgHom.mapDomain (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv k F n).toBialgHom g), ?_, fun a ↦ ?_⟩
  · ext i j
    simp only [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply,
      AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply]
    exact congrArg g.ofConv (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X k F n i j)
  · simp

variable [IsGlobalFunctionField k F]

/-- The standard subgroup of the pinned form of `GL_n` at the place `v` is `GL_n(𝒪_v)`. -/
theorem standardSubgroup_generalLinearPinnedForm :
    (generalLinearPinnedForm k F n).standardSubgroup v = generalLinearIntegralPoints n v := by
  ext g
  obtain ⟨g₀, hg, hg₀⟩ := exists_point_over_constants g
  rw [PinnedForm.mem_standardSubgroup_iff _ IsAlgClosed.lift, mem_generalLinearIntegralPoints_iff, ← hg,
    ← forall_ofConv_mem_integers_iff]
  -- the values of the point of the split group are the values of `g₀`
  have h (a : GeneralLinear.coordinateHopfAlgebra k n) : ((generalLinearPinnedForm k F n).splitPoint
      IsAlgClosed.lift g).ofConv a = algebraMap v.Completion (AlgebraicClosure v.Completion) (g₀.ofConv a) := by
    rw [hg₀]
    refine ((generalLinearPinnedForm k F n).splitPoint_apply IsAlgClosed.lift g a).trans
      ((congrArg (Algebra.TensorProduct.productMap _ _) (generalLinearEquiv_one_tmul k F n a)).trans ?_)
    simp
  exact forall_congr' fun a ↦ (iff_of_eq (congrArg (· ∈ _) (h a))).trans PinnedForm.algebraMap_mem_closureIntegers_iff

/-- The group `GL_n(𝒪_v)` is **hyperspecial** at every place `v`. -/
theorem isHyperspecial_generalLinearIntegralPoints :
    IsHyperspecial (generalLinear F n) v (generalLinearIntegralPoints n v) := by
  rw [← standardSubgroup_generalLinearPinnedForm]
  exact PinnedForm.isHyperspecial_standardSubgroup_of_action_eq_one _ fun _ _ ↦ rfl

end IntegralPoints

end Functoriality
