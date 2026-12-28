/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices for the roots of a root datum

To construct a reductive group with a given root datum, one needs a faithful representation of its Lie algebra in which
the torus of the root datum acts, too. The structure `ChevalleyMatrices` collects what is used of such a representation:
a weight in the character lattice for every standard basis vector, and a matrix for every root.

The root datum enters only through the roots `α i`, the coroots `c i`, which are given as functions on the characters,
and the map `neg` with `α (neg i) = -α i`.
-/

@[expose] public section

open Matrix

namespace Functoriality

/-- **Matrices for the roots of a root datum.** The standard basis vectors of `kⁿ` have weights in the character lattice
`X`, and every root `α i` has a matrix. These matrices span, together with the diagonal matrices of the coroots, a Lie
algebra, and `kⁿ` is a sum of irreducible representations of it. -/
structure ChevalleyMatrices (k : Type*) [Field k] {ι X : Type*} [AddCommGroup X] (α : ι → X) (c : ι → X →+ ℤ)
    (neg : ι → ι) (n : ℕ) where
  /-- The weights of the standard basis vectors. -/
  weight : Fin n → X
  /-- The matrices of the roots. -/
  rootMatrix : ι → Matrix (Fin n) (Fin n) k
  /-- The weights generate the character lattice. -/
  closure_weight : AddSubgroup.closure (Set.range weight) = ⊤
  /-- The matrix of the root `α i` raises the weights by `α i`. -/
  weight_eq (i : ι) (a b : Fin n) : rootMatrix i a b ≠ 0 → weight a = weight b + α i
  /-- The bracket of the matrices of opposite roots is the diagonal matrix of the coroot. -/
  lie_neg (i : ι) : ⁅rootMatrix i, rootMatrix (neg i)⁆ = diagonal fun a ↦ (c i (weight a) : k)
  /-- The matrices of the roots and the diagonal matrices of the coroots span a Lie algebra. -/
  lie_mem (i j : ι) : ⁅rootMatrix i, rootMatrix j⁆ ∈
    Submodule.span k (Set.range rootMatrix ∪ Set.range fun l ↦ diagonal fun a ↦ (c l (weight a) : k))
  /-- Every standard basis vector lies in an irreducible subrepresentation that is spanned by basis vectors. -/
  exists_irreducible (a : Fin n) : ∃ U : Submodule k (Fin n → k), Pi.single a 1 ∈ U ∧
    (∀ i, ∀ u ∈ U, rootMatrix i *ᵥ u ∈ U) ∧ (∀ d : Fin n → k, ∀ u ∈ U, diagonal d *ᵥ u ∈ U) ∧
    ∀ U' ≤ U, (∀ i, ∀ u ∈ U', rootMatrix i *ᵥ u ∈ U') → U' = ⊥ ∨ U' = U

/-- The matrices for the roots of a root datum also belong to an isomorphic root datum. -/
def ChevalleyMatrices.map {k : Type*} [Field k] {ι X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {α : ι → X}
    {c : ι → X →+ ℤ} {neg : ι → ι} {n : ℕ} (M : ChevalleyMatrices k α c neg n) (φ : X ≃+ X') :
    ChevalleyMatrices k (fun i ↦ φ (α i)) (fun i ↦ (c i).comp φ.symm.toAddMonoidHom) neg n where
  weight a := φ (M.weight a)
  rootMatrix := M.rootMatrix
  closure_weight := by
    have h := congrArg (AddSubgroup.map φ.toAddMonoidHom) M.closure_weight
    rw [AddMonoidHom.map_closure, ← Set.range_comp, AddSubgroup.map_top_of_surjective _ φ.surjective] at h
    exact h
  weight_eq i a b h := by rw [M.weight_eq i a b h, map_add]
  lie_neg i := by simpa using M.lie_neg i
  lie_mem i j := by simpa using M.lie_mem i j
  exists_irreducible := M.exists_irreducible

end Functoriality
