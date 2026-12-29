/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.SemilinearAut
public import TauCeti.FieldTheory.Galois.Algebra.Descent
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.HopfAlgebra.Form.BaseChange

/-!
# Galois descent of Hopf algebras

Let `L / k` be a Galois extension, possibly of infinite degree, and let `H` be a commutative Hopf algebra over `L` with
a continuous semilinear action of `Gal(L/k)` by semilinear automorphisms of the bialgebra. Then `H` is the scalar
extension of a Hopf algebra over `k`, the algebra `H₀` of invariants. In other words, an affine group over `L` with such
an action comes from an affine group over `k`.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`235a8bcad0451ecd521ff94cf8368d8ea1c366b3`, file `TauCeti/Algebra/HopfAlgebra/GaloisDescent.lean`. That file is newer
than the version of TauCeti that this project uses. The proof that `H₀` is stable under the Hopf operations is the
original one. The original then uses results on forms of Hopf algebras that are new as well. Here the first two lemmas
and the proof of the main result replace them, and the Hopf algebra over `k` is `k ⊗[k] H₀` instead of `H₀`. This file
can be deleted when the project moves to a version of TauCeti with `TauCeti.galois_descent_hopfAlgebra`.

## Main result

* `galois_descent_hopfAlgebra`: a commutative Hopf algebra with such an action is equivariantly the scalar extension of
  a commutative Hopf algebra over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open TauCeti
open scoped TensorProduct

universe u v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace Functoriality

section Invariants

variable {k : Type u} {L : Type v} {H : Type w} [Field k] [Field L] [Algebra k L] [IsGalois k L] [CommRing H]
  [HopfAlgebra L H] [Algebra k H] [IsScalarTower k L H] {act : ContinuousSemilinearAction k L H}

variable (act) in
/-- The tensor square of `H` is the base change of the tensor square of the invariants. -/
private theorem isBaseChange_tensorSquareMap :
    IsBaseChange L (Subalgebra.tensorSquareMap L act.invariants).toLinearMap := by
  convert act.isBaseChange_invariants_val.tensorProduct act.isBaseChange_invariants_val
  exact TensorProduct.ext' fun x y ↦ by simp

variable (act) in
/-- The invariants are tensor separated: their tensor cube over `k` injects into that of the algebra over `L`. -/
private theorem isTensorSeparated_invariants : Subalgebra.IsTensorSeparated L act.invariants k where
  one_tmul_eq_zero t ht := by
    have h : IsBaseChange L (Subalgebra.tensorCubeMap L act.invariants) := by
      convert act.isBaseChange_invariants_val.tensorProduct (isBaseChange_tensorSquareMap act)
      exact TensorProduct.ext' fun x y ↦ by simp
    have := (LinearMap.injective_iff_tensorProduct_mk_injective h.liftBaseChange_injective).2
      (Module.Flat.tensorProduct_mk_injective _ _ _)
    rw [(map_eq_zero_iff _ this).1 ht, TensorProduct.tmul_zero]

/-- An element of `H ⊗[L] H` which is fixed by `φ ⊗ φ` for the semilinear automorphisms `φ` of the action comes from the
tensor square of the invariants. -/
private theorem mem_range_tensorSquareMap (φ : ∀ σ : L ≃ₐ[k] L, SemilinearAut H σ.toRingEquiv)
    (hφ : ∀ σ x, φ σ x = act.ρ σ x) {y : H ⊗[L] H} (hy : ∀ σ, TensorProduct.map (φ σ).toLinearEquiv.toLinearMap
      (φ σ).toLinearEquiv.toLinearMap y = y) :
    y ∈ (Subalgebra.tensorSquareMap L act.invariants).range := by
  have hbc := isBaseChange_tensorSquareMap act
  -- the tensor square of the action fixes the tensor square of the invariants
  have hfix (σ : L ≃ₐ[k] L) (t : act.invariants ⊗[k] act.invariants) :
      TensorProduct.map (φ σ).toLinearEquiv.toLinearMap (φ σ).toLinearEquiv.toLinearMap
        (Subalgebra.tensorSquareMap L act.invariants t) = Subalgebra.tensorSquareMap L act.invariants t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      rw [Subalgebra.tensorSquareMap_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
        SemilinearAut.coe_toLinearEquiv, hφ, hφ, act.ρ_coe_invariants, act.ρ_coe_invariants]
  -- so `L ⊗ (H₀ ⊗ H₀) ≃ H ⊗ H` carries the standard action to the tensor square of the action
  have heq (σ : L ≃ₐ[k] L) (z : L ⊗[k] (act.invariants ⊗[k] act.invariants)) :
      TensorProduct.map (φ σ).toLinearEquiv.toLinearMap (φ σ).toLinearEquiv.toLinearMap (hbc.equiv z) =
        hbc.equiv (σ • z) := by
    -- `ScalarAut` uses the explicit ring homomorphism, and `SemilinearAut` the coercion, which is equal by definition
    let f : H →ₛₗ[σ.toRingEquiv.toRingHom] H := (φ σ).toLinearEquiv.toLinearMap
    refine (ScalarAut.map_smul_eq_of_forall_one_tmul σ hbc.equiv.toLinearMap (TensorProduct.map f f)
      (fun t ↦ ?_) z).symm
    rw [LinearEquiv.coe_toLinearMap, IsBaseChange.equiv_tmul, one_smul, AlgHom.toLinearMap_apply]
    exact hfix σ t
  obtain ⟨z, rfl⟩ := hbc.equiv.surjective y
  obtain ⟨t, rfl⟩ := (ContinuousSemilinearAction.mem_invariants_standard z).1 <|
    (ContinuousSemilinearAction.mem_invariants _).2 fun σ ↦ by
      rw [ContinuousSemilinearAction.standard_ρ_apply]
      exact hbc.equiv.injective ((heq σ z).symm.trans (hy σ))
  exact (AlgHom.mem_range _).2 ⟨t, by rw [IsBaseChange.equiv_tmul, one_smul, AlgHom.toLinearMap_apply]⟩

/-- **The invariants are stable under the Hopf operations.** For a continuous semilinear action of `Gal(L/k)` on a Hopf
algebra by semilinear automorphisms of the bialgebra, the comultiplication, the counit and the antipode restrict to the
invariants. -/
private theorem isStableUnderHopfOps_invariants
    (h : ∀ σ : L ≃ₐ[k] L, ∃ φ : SemilinearAut H σ.toRingEquiv, ∀ x, φ x = act.ρ σ x) :
    act.invariants.IsStableUnderHopfOps L := by
  choose φ hφ using h
  have hfix {x : H} (hx : x ∈ act.invariants) (σ : L ≃ₐ[k] L) : φ σ x = x :=
    (hφ σ x).trans (act.mem_invariants.1 hx σ)
  refine ⟨fun x hx ↦ mem_range_tensorSquareMap φ hφ fun σ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← SemilinearAut.comul_apply, hfix hx]
  · refine Algebra.mem_bot.2 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_)
    rw [← AlgEquiv.coe_toRingEquiv, ← SemilinearAut.counit_apply, hfix hx]
  · refine act.mem_invariants.2 fun σ ↦ ?_
    rw [← hφ, ← SemilinearAut.antipode_apply, hfix hx]

end Invariants

/-- **Effectivity of Galois descent for affine groups, on coordinate algebras.** A commutative Hopf algebra over `L`
with a continuous semilinear action of `Gal(L/k)` by semilinear automorphisms of the bialgebra is equivariantly the
scalar extension of a commutative Hopf algebra over `k`. -/
theorem galois_descent_hopfAlgebra (k : Type u) (L : Type v) (H : Type w) [Field k] [Field L] [Algebra k L]
    [IsGalois k L] [CommRing H] [HopfAlgebra L H] (act : ContinuousSemilinearAction k L H)
    (h : ∀ σ : L ≃ₐ[k] L, ∃ φ : SemilinearAut H σ.toRingEquiv, ∀ x, φ x = act.ρ σ x) :
    ∃ (B : Type (max u w)) (_ : CommRing B) (_ : HopfAlgebra k B) (e : L ⊗[k] B ≃ₐc[L] H),
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] B), act.ρ σ (e x) = e (σ • x) := by
  let : Algebra k H := Algebra.restrictScalars k L H
  have : IsScalarTower k L H := IsScalarTower.restrictScalars k L H
  have hB := isStableUnderHopfOps_invariants h
  have := isTensorSeparated_invariants act
  have : Subalgebra.IsTensorSeparated L act.invariants L := .of_isScalarTower (S := k) L
  let := hB.baseChangeHopfAlgebra k
  let := hB.baseChangeHopfAlgebra L
  have he (b : act.invariants) : act.baseChangeEquiv (1 ⊗ₜ b) = b := by simp
  have he₂ (t : act.invariants ⊗[k] act.invariants) :
      Algebra.TensorProduct.map act.baseChangeEquiv.toAlgHom act.baseChangeEquiv.toAlgHom
        (Algebra.TensorProduct.baseChangeSquare k L _ t) = Subalgebra.tensorSquareMap L act.invariants t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  -- the isomorphism of algebras `L ⊗ H₀ ≃ H` is compatible with the counit and the comultiplication
  let e : L ⊗[k] act.invariants ≃ₐc[L] H := .ofAlgEquiv act.baseChangeEquiv
    (Algebra.TensorProduct.ext (by ext) <| AlgHom.ext fun b ↦ by
      change Coalgebra.counit (R := L) (act.baseChangeEquiv (1 ⊗ₜ b)) = hB.baseChangeCounit L (1 ⊗ₜ b)
      rw [he, hB.baseChangeCounit_tmul, ← Algebra.algebraMap_eq_smul_one, hB.algebraMap_counitAlgHom])
    (Algebra.TensorProduct.ext (by ext) <| AlgHom.ext fun b ↦ by
      obtain ⟨t, ht⟩ := hB.comul_mem b.2
      change Algebra.TensorProduct.map act.baseChangeEquiv.toAlgHom act.baseChangeEquiv.toAlgHom
        (hB.baseChangeComul L (1 ⊗ₜ b)) = Coalgebra.comul (R := L) (act.baseChangeEquiv (1 ⊗ₜ b))
      rw [hB.baseChangeComul_one_tmul L b t ht, he₂, he]
      exact ht)
  refine ⟨k ⊗[k] act.invariants, inferInstance, inferInstance, (hB.baseChangeCancelBialgEquiv k L).trans e,
    fun σ x ↦ ?_⟩
  have hσ : hB.baseChangeCancelBialgEquiv k L (σ • x) = σ • hB.baseChangeCancelBialgEquiv k L x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, hx, hy, map_add, ScalarAut.smul_add_tensor]
    | tmul c y =>
      obtain ⟨b, rfl⟩ := (Algebra.TensorProduct.lid k act.invariants).symm.surjective y
      simp [ScalarAut.smul_tmul]
  rw [BialgEquiv.trans_apply, BialgEquiv.trans_apply, hσ]
  exact act.ρ_baseChangeEquiv σ _

end Functoriality
