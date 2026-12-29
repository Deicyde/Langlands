/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# The highest weights of an affine group

Let `D(X) → G` be a homomorphism from a diagonalizable group into an affine group over a field, for instance the
inclusion of a split maximal torus, and let `ψ` be a cocharacter of `D(X)`. TauCeti defines when a character `x` is a
highest weight of a representation `V` of `G` with respect to `ψ` (`BialgHom.IsHighestWeight`): some nonzero vector of
weight `x` in `V` is fixed by the unipotent group `U(ψ)` of the characters that are positive on `ψ`.

`π.highestWeights ψ` is the set of all characters that are highest weights of finite-dimensional representations of `G`.
It is a submonoid of `X`, because the tensor product of two highest weight vectors is a highest weight vector.

As an example, a root on which `ψ` is maximal is a highest weight of the adjoint representation
(`BialgHom.mem_highestWeights_of_forall_pairing_le`). For `GL₂` or `SL₂` with the diagonal torus and a cocharacter `ψ`
that is positive on the root `α` of the upper triangular matrices this gives `α`, and for `-ψ` it gives `α⁻¹`.

The proof of the isomorphism theorem for split reductive groups (`Functoriality.Group.RootGroups`) needs one fact about
representations: if `π` is the inclusion of a split maximal torus of a reductive group and `ψ` is positive on the simple
roots, then every dominant character has a positive multiple in this monoid. This fact is not proved here.
-/

@[expose] public section

open TauCeti TauCeti.DiagonalizableGroup
open scoped TensorProduct

universe u

namespace Functoriality

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup X]

/-- A nonzero vector on which the group acts trivially is a highest weight vector of weight `1`. -/
private theorem isHighestWeight_trivial (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    letI : Comodule k H k := Comodule.trivial
    π.IsHighestWeight ψ k 1 := by
  let _ : Comodule k H k := Comodule.trivial
  have h : Comodule.coact (R := k) (C := H) (1 : k) = (1 : k) ⊗ₜ[k] (1 : H) := rfl
  refine BialgHom.isHighestWeight_iff.mpr ⟨1, one_ne_zero, ?_, ?_⟩
  · rw [mem_weightSpace, h, TensorProduct.map_tmul]
    exact congrArg _ ((map_one π).trans MonoidAlgebra.one_def)
  · rw [h, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]

/-- The **highest weights** of the affine group `G` with respect to a homomorphism `D(X) → G` and a cocharacter `ψ` of
`D(X)`: the characters that are the weight of a highest weight vector in some finite-dimensional representation of `G`.
They form a submonoid of `X`. -/
def _root_.BialgHom.highestWeights (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) : Submonoid X where
  carrier := {x | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V),
    Module.Finite k V ∧ π.IsHighestWeight ψ V x}
  one_mem' := by exact ⟨k, _, _, Comodule.trivial, inferInstance, isHighestWeight_trivial π ψ⟩
  mul_mem' := by
    rintro x y ⟨V, _, _, _, _, hx⟩ ⟨W, _, _, _, _, hy⟩
    exact ⟨V ⊗[k] W, inferInstance, inferInstance, Comodule.tensor k H V W, inferInstance, hx.tensor hy⟩

variable {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {x : X}

/-- A character is in `π.highestWeights ψ` if and only if it is a highest weight of a finite-dimensional
representation. -/
theorem _root_.BialgHom.mem_highestWeights : x ∈ π.highestWeights ψ ↔
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V),
      Module.Finite k V ∧ π.IsHighestWeight ψ V x := .rfl

/-- **The largest weight of the adjoint representation is a highest weight.** Let `x` be a weight of `D(X)` on the Lie
algebra of `G` such that no weight has a larger pairing with `ψ`. Then `x` is a highest weight of `G`. -/
theorem _root_.BialgHom.mem_highestWeights_of_forall_pairing_le [Module.Finite k (Bialgebra.CotangentSpace k H)]
    (hx : Derivation.adjointWeightSpace π x ≠ ⊥)
    (h : ∀ y, Derivation.adjointWeightSpace π y ≠ ⊥ → pairing y ψ ≤ pairing x ψ) :
    x ∈ π.highestWeights ψ := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  refine ⟨Module.Dual k (Bialgebra.CotangentSpace k H), inferInstance, inferInstance, inferInstance, inferInstance,
    (BialgHom.isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot hv0
      (by rwa [← Derivation.adjointWeightSpace_eq_weightSpace]) fun m hm ↦ ?_).isHighestWeight⟩
  rw [π.cocharacterWeightSpace_cocharacter, eq_bot_iff]
  refine iSup₂_le fun y hy ↦ ?_
  rw [← Derivation.adjointWeightSpace_eq_weightSpace, le_bot_iff]
  by_contra hne
  exact absurd (h y hne) (by lia)

end Functoriality
