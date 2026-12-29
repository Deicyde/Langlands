/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.OrthogonalSum

/-!
# Weil indices of quadratic forms on vector spaces

TauCeti's Weil index `AddChar.weilIndex` belongs to a quadratic form in coordinates, that is, to a quadratic form on
`κ → K` for a nonarchimedean local field `K`. For a quadratic form `Q` on a finite-dimensional vector space `V` over `K`
we use the Weil index of `Q.comp b.equivFun.symm.toLinearMap` for a basis `b` of `V`. This file proves that it depends
only on the isometry class of `Q` and not on `b` (`weilIndex_comp_equivFun_symm_eq`), and that it is multiplicative for
orthogonal sums of two forms (`weilIndex_prod`) and of finite families of forms (`weilIndex_pi`).
-/

@[expose] public section

open AddChar Module TauCeti

namespace Functoriality

variable {K κ κ' κ'' V V' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype κ'']
  [DecidableEq κ''] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {ψ : AddChar K Circle}
  (hψ : Continuous ψ) (h1 : ψ ≠ 1)
include hψ h1

/-- Isometric quadratic forms on two vector spaces have the same Weil index, for all bases of the two spaces. In
particular, the Weil index of a quadratic form does not depend on the basis. -/
theorem weilIndex_comp_equivFun_symm_eq {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} (e : Q.IsometryEquiv Q')
    (b : Basis κ K V) (b' : Basis κ' K V') :
    ψ.weilIndex (Q.comp b.equivFun.symm.toLinearMap) = ψ.weilIndex (Q'.comp b'.equivFun.symm.toLinearMap) :=
  weilIndex_eq_of_isometryEquiv hψ h1
    (((QuadraticMap.isometryEquivOfCompLinearEquiv Q b.equivFun.symm).symm.trans e).trans
      (QuadraticMap.isometryEquivOfCompLinearEquiv Q' b'.equivFun.symm))

/-- The Weil index of the orthogonal sum of two forms is the product of their Weil indices. -/
theorem weilIndex_prod (Q : QuadraticForm K V) (Q' : QuadraticForm K V') (b : Basis κ K V) (b' : Basis κ' K V')
    (b'' : Basis κ'' K (V × V')) :
    ψ.weilIndex ((Q.prod Q').comp b''.equivFun.symm.toLinearMap) =
      ψ.weilIndex (Q.comp b.equivFun.symm.toLinearMap) * ψ.weilIndex (Q'.comp b'.equivFun.symm.toLinearMap) := by
  rw [weilIndex_comp_equivFun_symm_eq hψ h1 (.refl _) b'' (b.prod b'), ← weilIndex_orthogonalSum hψ h1]
  congr 1
  ext v
  simp [Basis.equivFun_symm_apply, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum]

/-- The Weil index of the orthogonal sum of a finite family of forms on the same space is the product of their Weil
indices. -/
theorem weilIndex_pi {ι : Type*} [Fintype ι] (Q : ι → QuadraticForm K V) (b : Basis κ K (ι → V)) (b' : Basis κ' K V) :
    ψ.weilIndex ((QuadraticMap.pi Q).comp b.equivFun.symm.toLinearMap) =
      ∏ i, ψ.weilIndex ((Q i).comp b'.equivFun.symm.toLinearMap) := by
  have := b'.finiteDimensional_of_finite
  suffices h : ∀ Q : ι → QuadraticForm K V,
      ψ.weilIndex ((QuadraticMap.pi Q).comp (finBasis K (ι → V)).equivFun.symm.toLinearMap) =
        ∏ i, ψ.weilIndex ((Q i).comp b'.equivFun.symm.toLinearMap) by
    rw [← h, weilIndex_comp_equivFun_symm_eq hψ h1 (.refl _) b (finBasis K (ι → V))]
  clear Q b
  -- induction on the number of forms
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ Q : ι → QuadraticForm K V,
    ψ.weilIndex ((QuadraticMap.pi Q).comp (finBasis K (ι → V)).equivFun.symm.toLinearMap) =
      ∏ i, ψ.weilIndex ((Q i).comp b'.equivFun.symm.toLinearMap)) (fun α β _ e ih Q ↦ ?_) (fun Q ↦ ?_)
    (fun α _ ih Q ↦ ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← e.prod_comp, ← ih fun i ↦ Q (e i)]
    refine weilIndex_comp_equivFun_symm_eq hψ h1 ⟨LinearEquiv.funCongrLeft K V e, fun v ↦ ?_⟩ _ _
    simpa using e.sum_comp fun i ↦ Q i (v i)
  · rw [weilIndex_comp_equivFun_symm_eq hψ h1 (.refl _) _ (Basis.empty (ι := Empty) (PEmpty → V)),
      weilIndex_of_isEmpty]
    simp
  · rw [Fintype.prod_option, ← ih fun i ↦ Q (some i), ← weilIndex_prod hψ h1 _ _ b' _ (finBasis K (V × (α → V)))]
    refine weilIndex_comp_equivFun_symm_eq hψ h1 ⟨LinearEquiv.piOptionEquivProd K, fun v ↦ ?_⟩ _ _
    change Q none (v none) + QuadraticMap.pi (fun i ↦ Q (some i)) (fun i ↦ v (some i)) = _
    simp [Fintype.sum_option]

end Functoriality
