/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.HomOfTrivialAction
public import Functoriality.Examples.GeneralLinearDual
public import Functoriality.Examples.SplitTorusSatake
public import Functoriality.Weil.SqrtNorm
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# An L-homomorphism from the multiplicative group to `GL_n`

Let `F` be a global function field with the field of constants `k`. This file constructs the L-homomorphism

`z ⋊ w ↦ diag(z |w| ^ ((n - 1) / 2), z |w| ^ ((n - 3) / 2), …, z |w| ^ ((1 - n) / 2)) ⋊ w`

from the L-group of `𝔾ₘ` to the L-group of `GL_n`. For `n = 2` it is `z ⋊ w ↦ diag(z |w| ^ (1/2), z |w| ^ (-1/2)) ⋊ w`.
In `Functoriality.Examples.GeneralLinearLift` it is shown that the representation `ω ∘ det` of `GL_n(𝔸)` is a functorial
lift of a character `ω` along this L-homomorphism.

* `principalLHom k F n` is the L-homomorphism above, with its values in `principalLHom_apply` and `principalLHom_inr`.
  It is an example of `LHom.ofTrivialAction`: the algebraic part `generalLinearDualScalarHom` sends `z` to the scalar
  matrix `z`, and the other part `principalWeilHom` is a homomorphism from the Weil group to `GL_n(ℂ)`.
* `principalLHom_inr_of_isInertiaElement`: it is unramified at every place.

The powers of `|w| ^ (1/2)` are written with the character `WeilGroup.sqrtNorm` of `Functoriality.Weil.SqrtNorm`. For
`n ≥ 1` the homomorphism from the Weil group to `GL_n(ℂ)` in `principalLHom` is the composition of
`w ↦ diag(|w| ^ (1/2), |w| ^ (-1/2))` with the irreducible representation of `SL₂` of dimension `n`, which is called the
principal homomorphism `SL₂ → GL_n`. This explains the name; the group `SL₂` does not occur in the file.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ)

/-- The homomorphism `𝔾ₘ → GL_n` of algebraic groups over `ℂ` that sends `z` to the scalar matrix `z`, on the coordinate
rings: first the restriction of functions to the diagonal torus, and then the homomorphism `ℤⁿ → ℤ` of the characters
that sends `m` to the sum of its entries. -/
noncomputable def generalLinearDualScalarHom :
    (generalLinearDualGroup F n).coord →ₐc[ℂ] (splitTorusDualGroup F 1).coord :=
  (MonoidAlgebra.mapDomainBialgHom ℂ (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom
    fun _ : ULift.{0} (Fin n) ↦ (default : ULift.{0} (Fin 1))))).comp (generalLinearPinning ℂ n).torus.coordinateMap.hom

/-- The homomorphism `generalLinearDualScalarHom` sends `z` to the scalar matrix `z`. -/
theorem generalLinearDualPoints_mapDomain_scalarHom (g : (splitTorusDualGroup F 1).Points) :
    generalLinearDualPoints F n (BialgHom.mapDomain (generalLinearDualScalarHom F n) g) =
      Matrix.GeneralLinearGroup.diagonal fun _ ↦ gmPointsEquiv ℂ ℂ g := by
  refine (congrArg _ (DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) g)).trans
    ((generalLinearDualPoints_mapDomain F n _).trans (congrArg _ (funext fun i ↦ Units.ext ?_)))
  -- both sides are the value of `g` at the monomial `T`
  refine (SplitTorus.pointsMulEquiv_apply_coe _ _).trans ((BialgHom.mapDomain_apply_apply _ _ _).trans
    (Eq.trans (congrArg g.ofConv ?_) (gmPointsEquiv_apply_coe g).symm))
  exact (MonoidAlgebra.mapDomainBialgHom_single _ _ _).trans
    (congrArg (fun m ↦ MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) Finsupp.mapDomain_single)

variable [IsGlobalFunctionField k F]

/-- The homomorphism `w ↦ diag(|w| ^ ((n - 1) / 2), |w| ^ ((n - 3) / 2), …, |w| ^ ((1 - n) / 2))` from the Weil group to
the dual group of `GL_n`. -/
noncomputable def principalWeilHom : WeilGroup k F →ₜ* (generalLinearDualGroup F n).Points where
  toFun w := (generalLinearDualPoints F n).symm
    (Matrix.GeneralLinearGroup.diagonal fun i ↦ WeilGroup.sqrtNorm k F w ^ ((n : ℤ) - 1 - 2 * i))
  map_one' := by
    rw [map_one]
    simp only [one_zpow]
    exact (congrArg _ (map_one Matrix.GeneralLinearGroup.diagonal)).trans (map_one _)
  map_mul' a b := by
    rw [map_mul]
    simp only [mul_zpow]
    exact (congrArg _ (map_mul Matrix.GeneralLinearGroup.diagonal _ _)).trans (map_mul _ _ _)
  continuous_toFun := by exact (generalLinearDualPoints F n).symm.continuous.comp (continuous_diagGL.comp
    (continuous_pi fun i ↦ (map_continuous (WeilGroup.sqrtNorm k F)).zpow _))

/-- The homomorphism `principalWeilHom` in terms of matrices. -/
theorem generalLinearDualPoints_principalWeilHom (w : WeilGroup k F) :
    generalLinearDualPoints F n (principalWeilHom k F n w) =
      Matrix.GeneralLinearGroup.diagonal fun i : Fin n ↦ WeilGroup.sqrtNorm k F w ^ ((n : ℤ) - 1 - 2 * i) :=
  (generalLinearDualPoints F n).apply_symm_apply _

/-- The **L-homomorphism** `z ⋊ w ↦ diag(z |w| ^ ((n - 1) / 2), z |w| ^ ((n - 3) / 2), …, z |w| ^ ((1 - n) / 2)) ⋊ w`
from the L-group of the multiplicative group to the L-group of `GL_n`. Here `|w|` is the norm of the element `w` of the
Weil group, which is `q_v⁻¹` at a geometric Frobenius element at `v`. -/
noncomputable def principalLHom : LHom k (splitTorusDualGroup F 1) (generalLinearDualGroup F n) :=
  LHom.ofTrivialAction (fun _ ↦ rfl) generalLinearDualGroup_weilAction (generalLinearDualScalarHom F n)
    (principalWeilHom k F n) (fun g w ↦ by
      -- diagonal matrices commute
      refine (generalLinearDualPoints F n).injective ?_
      rw [map_mul, map_mul, generalLinearDualPoints_mapDomain_scalarHom,
        generalLinearDualPoints_principalWeilHom, ← map_mul, ← map_mul, mul_comm])
    fun _ ↦ isSemisimplePoint_generalLinearDualPoints_symm_diagonal F n _

/-- The L-homomorphism `principalLHom` sends `z ⋊ w` to `diag(z |w| ^ ((n + 1) / 2 - i))_i ⋊ w`, for `i = 1, …, n`. In
the statement the indices begin with `0`. -/
theorem principalLHom_apply (z : ℂˣ) (w : WeilGroup k F) :
    (principalLHom k F n).toMonoidHom
        (inl (N := (splitTorusDualGroup F 1).Points) ((gmPointsEquiv ℂ ℂ).symm z) * inr w) =
      generalLinearParameter (fun i ↦ z * WeilGroup.sqrtNorm k F w ^ ((n : ℤ) - 1 - 2 * i)) w := by
  refine (LHom.ofTrivialAction_apply _ _ _ _ _ _ _ w).trans
    (congrArg (inl · * inr w) ((generalLinearDualPoints F n).injective ?_))
  have h := (generalLinearDualPoints_mapDomain_scalarHom F n ((gmPointsEquiv ℂ ℂ).symm z)).trans
    (congrArg _ (funext fun _ ↦ (gmPointsEquiv ℂ ℂ).apply_symm_apply z))
  exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) h (generalLinearDualPoints_principalWeilHom k F n w)).trans
    ((map_mul Matrix.GeneralLinearGroup.diagonal _ _).symm.trans
      ((generalLinearDualPoints F n).apply_symm_apply _).symm))

/-- For `n = 2` the L-homomorphism `principalLHom` sends `z ⋊ w` to `diag(z |w| ^ (1/2), z |w| ^ (-1/2)) ⋊ w`. -/
theorem principalLHom_two_apply (z : ℂˣ) (w : WeilGroup k F) :
    (principalLHom k F 2).toMonoidHom
        (inl (N := (splitTorusDualGroup F 1).Points) ((gmPointsEquiv ℂ ℂ).symm z) * inr w) =
      generalLinearParameter ![z * WeilGroup.sqrtNorm k F w, z * (WeilGroup.sqrtNorm k F w)⁻¹] w := by
  rw [principalLHom_apply]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The L-homomorphism `principalLHom` on the Weil group: it sends `w` to `diag(|w| ^ ((n + 1) / 2 - i))_i ⋊ w`. -/
theorem principalLHom_inr (w : WeilGroup k F) : (principalLHom k F n).toMonoidHom (inr w) =
    generalLinearParameter (fun i ↦ WeilGroup.sqrtNorm k F w ^ ((n : ℤ) - 1 - 2 * i)) w :=
  LHom.ofTrivialAction_inr _ _ _ _ _ _ w

/-- The L-homomorphism `principalLHom` is unramified at every place. -/
theorem principalLHom_inr_of_isInertiaElement {v : Place k F} {w : WeilGroup k F} (hw : IsInertiaElement v w) :
    (principalLHom k F n).toMonoidHom (inr w) = inr w := by
  rw [principalLHom_inr, hw.sqrtNorm_eq_one]
  simp only [one_zpow]
  exact (congrArg (inl · * inr w) ((congrArg _ (map_one Matrix.GeneralLinearGroup.diagonal)).trans
    (map_one (generalLinearDualPoints F n).symm))).trans (by rw [map_one, one_mul])

end Functoriality
