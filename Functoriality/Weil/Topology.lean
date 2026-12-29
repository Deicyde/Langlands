/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import Mathlib.Topology.Maps.Proper.Basic
import Functoriality.Weil.Decomposition
import Functoriality.Weil.Density
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.FixedField

/-!
# The topology of the Weil group

Let `F` be a global function field with the field of constants `k`. The Weil group of `F` consists of the pairs `(σ, n)`
such that the element `σ` of the absolute Galois group of `F` acts on the constants as the `n`-th power of the
Frobenius. This file has two kinds of facts about it.

*The degree.*

* `surjective_constantAction`: the absolute Galois group of `F` maps onto the one of `k`, because `k` is algebraically
  closed in `F`. So the Weil group has elements of every degree (`WeilGroup.surjective_degree`).
* `WeilGroup.isProperMap_degree`: the degree is a proper map. In particular the group of the elements of degree zero is
  compact.

*Consequences of the density.* The Weil group is dense in the absolute Galois group (`WeilGroup.denseRange_toGalois`).

* `WeilGroup.smul_eq_of_forall_toGalois_smul_eq`: an element of the algebraic closure of `F` that is fixed by the Weil
  group is fixed by the absolute Galois group.
* `WeilGroup.map_eq_of_toGalois_eq_conj`: a continuous homomorphism from the Weil group to a commutative Hausdorff group
  has the same value at two elements that are conjugate in the absolute Galois group.
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The absolute Galois group acts on the constants by its action on the algebraic closure of `F`. -/
theorem coe_constantAction_apply (σ : Field.absoluteGaloisGroup F) (x : algebraicClosure k (AlgebraicClosure F)) :
    (constantAction k F σ x : AlgebraicClosure F) = σ • (x : AlgebraicClosure F) :=
  AlgEquiv.restrictNormal_commutes _ _ x

variable [IsGlobalFunctionField k F]

/-! ### The degree -/

/-- The absolute Galois group of `F` maps onto the absolute Galois group of the field of constants `k`, because `k` is
algebraically closed in `F`. -/
theorem surjective_constantAction : Function.Surjective (constantAction k F) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : IsIntegrallyClosedIn k F := IsGlobalFunctionField.isIntegrallyClosedIn k F
  have : T2Space Gal(algebraicClosure k (AlgebraicClosure F)/k) := krullTopology_t2
  -- the image is closed, so by Galois theory it is enough that its fixed field is `k`
  have hC : IsClosed ((constantAction k F).range : Set Gal(algebraicClosure k (AlgebraicClosure F)/k)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range continuous_constantAction).isClosed
  rw [← MonoidHom.range_eq_top, ← fixingSubgroup_fixedField hC, ← IntermediateField.fixingSubgroup_bot]
  congr 1
  refine eq_bot_iff.2 fun x hx ↦ ?_
  -- a fixed element `x` is separable over `F`, so it comes from `F`, and it is integral over `k`
  have hsep : IsSeparable k (x : AlgebraicClosure F) :=
    IsSeparable.map (algebraicClosure k (AlgebraicClosure F)).val Subtype.val_injective
      (Algebra.IsSeparable.isSeparable k x)
  obtain ⟨y, hy⟩ := mem_range_algebraMap_of_isSeparable_of_fixed (F := F) (hsep.tower_top F) fun σ ↦
    (coe_constantAction_apply σ x).symm.trans
      (congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ x).1 hx _ ⟨σ, rfl⟩))
  have hint : IsIntegral k (algebraMap F (AlgebraicClosure F) y) := hy ▸ hsep.isIntegral
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hint)
  exact IntermediateField.mem_bot.2 ⟨c, Subtype.ext ((IsScalarTower.algebraMap_apply k F _ c).trans hy)⟩

namespace WeilGroup

variable (k F) in
/-- The Weil group has elements of every degree, because the field of constants is algebraically closed in `F`. -/
theorem surjective_degree : Function.Surjective (degree k F) := fun n ↦
  have ⟨σ, hσ⟩ := surjective_constantAction (constantFrobenius k F ^ n.toAdd)
  ⟨⟨(σ, n), hσ⟩, rfl⟩

variable (k F) in
/-- The degree is a proper map on the Weil group, because the Weil group is closed in the product of the compact Galois
group and `ℤ`. -/
theorem isProperMap_degree : IsProperMap (degree k F) := by
  have h : IsClosed (((constantAction k F).comp (MonoidHom.fst _ (Multiplicative ℤ))).eqLocus
      ((zpowersHom _ (constantFrobenius k F)).comp (MonoidHom.snd (Field.absoluteGaloisGroup F) _)) :
        Set (Field.absoluteGaloisGroup F × Multiplicative ℤ)) := by
    have := krullTopology_t2 (K := k) (L := algebraicClosure k (AlgebraicClosure F))
    exact isClosed_eq (continuous_constantAction.comp continuous_fst)
      ((continuous_of_discreteTopology (f := zpowersHom _ (constantFrobenius k F))).comp continuous_snd)
  exact (isProperMap_snd_of_compactSpace (X := Field.absoluteGaloisGroup F)).comp
    h.isClosedEmbedding_subtypeVal.isProperMap

/-! ### Consequences of the density -/

/-- An element of the algebraic closure of `F` that is fixed by the Weil group is fixed by the absolute Galois group,
because the Weil group is dense there. -/
theorem smul_eq_of_forall_toGalois_smul_eq {x : AlgebraicClosure F} (h : ∀ w : WeilGroup k F, toGalois k F w • x = x)
    (σ : Field.absoluteGaloisGroup F) : σ • x = x :=
  denseRange_toGalois.induction_on (p := fun σ ↦ σ • x = x) σ
    ((IsIntegral.isLocallyConstant_apply (Algebra.IsIntegral.isIntegral x)).isClosed_fiber x) h

/-- A continuous homomorphism from the Weil group to a commutative Hausdorff group has the same value at two elements
that are conjugate in the absolute Galois group.

*Proof.* The elements of the absolute Galois group commute with the Frobenius of the constants, so the conjugations by
them preserve the Weil group. The value at the conjugate of `w` by `γ` is a continuous function of `γ`, and it is the
value at `w` if `γ` comes from the Weil group, which is dense. -/
theorem map_eq_of_toGalois_eq_conj {A : Type*} [CommMonoid A] [TopologicalSpace A] [T2Space A]
    (c : WeilGroup k F →ₜ* A) {w w' : WeilGroup k F} {γ : Field.absoluteGaloisGroup F}
    (h : toGalois k F w' = γ * toGalois k F w * γ⁻¹) : c w' = c w := by
  have hconj (γ : Field.absoluteGaloisGroup F) :
      constantAction k F (γ * toGalois k F w * γ⁻¹) = constantFrobenius k F ^ (degree k F w).toAdd := by
    have hγ : Commute (constantAction k F γ) (constantFrobenius k F) := by
      ext x
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, constantFrobenius_apply, constantFrobenius_apply, map_pow]
    rw [map_mul, map_mul, map_inv, constantAction_toGalois, (hγ.zpow_right _).eq, mul_inv_cancel_right]
  -- `f γ` is the conjugate of `w` by `γ`, as an element of the Weil group
  let f (γ : Field.absoluteGaloisGroup F) : WeilGroup k F := ⟨(γ * toGalois k F w * γ⁻¹, degree k F w), hconj γ⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hu (u : WeilGroup k F) : f (toGalois k F u) = u * w * u⁻¹ := toGalois_injective (by simp [f]; rfl)
  have key : c ∘ f = fun _ ↦ c w := by
    refine (denseRange_toGalois (k := k)).equalizer (c.continuous_toFun.comp hf) continuous_const ?_
    funext u
    simp only [Function.comp_apply, hu]
    rw [map_mul, mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hw' : w' = f γ := toGalois_injective h
  exact hw' ▸ congrFun key γ

end WeilGroup

end Functoriality
