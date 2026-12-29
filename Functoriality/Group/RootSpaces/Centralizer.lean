/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Ported.TauCeti.ReductiveTorusCentralizer
import Functoriality.Ported.TauCeti.RegularCocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent

/-!
# A split maximal torus is its own centralizer, in every characteristic

Let `G` be a connected reductive group over a field `k` of any characteristic, with a split maximal torus `T`. The torus
acts on the Lie algebra `𝔤` of `G` by the adjoint action, and the roots are its nontrivial weights. This file contains
three forms of one fact.

* The centralizer of `T` in `G` is `T` (`centralizerHopfIdeal_eq_definingIdeal`). This is an equality of closed
  subgroup schemes, so it says more than that `T(A)` is its own centralizer for fields `A`.
* The weight space of the trivial character in `𝔤` is `Lie T` (`mem_adjointWeightSpace_one_iff`), because the invariants
  of `T` in `𝔤` are the Lie algebra of the centralizer of `T`.
* If `⟨α, ψ⟩ ≠ 0` for all roots `α`, then the centralizer of the cocharacter `ψ` of `T` is `T`
  (`leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`), because it is equal to the centralizer of `T`.

TauCeti proves the second and the third statement in characteristic zero, where they can be read off the Lie algebra
(`TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff` and
`TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`). In positive characteristic the Lie
algebra does not decide this, and the order of the proof is reversed: first the group, then the Lie algebra. The proof
for the group is Luna's argument with the flag variety. It is the work of the contributors of TauCeti (pull request
73792) and is ported in `Functoriality.Ported.TauCeti.ReductiveTorusCentralizer`, whose module docstring
describes it. That pull request also derives the other two statements as it is done here.

As everywhere in the project, a closed subgroup of `G` is given by the Hopf ideal of the functions that vanish on it.
The torus is given by its coordinate map `T.coordinateMap`, from the coordinate ring of `G` to the group algebra of the
characters, and its Hopf ideal is `T.definingIdeal`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- A split maximal torus of a connected reductive group is its own centralizer. -/
theorem centralizerHopfIdeal_eq_definingIdeal (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) : BialgHom.centralizerHopfIdeal T.coordinateMap.hom = T.definingIdeal :=
  centralizerHopfIdeal_coordinateMap_eq_definingIdeal T hH

/-- The weight space of the trivial character in the Lie algebra of a connected reductive group is the Lie algebra of
the maximal torus. -/
theorem mem_adjointWeightSpace_one_iff (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Module.Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  -- the invariants of `T` are the Lie algebra of the centralizer of `T`
  rw [← centralizerHopfIdeal_eq_definingIdeal hH T]
  exact (BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff _ x).symm

/-- If `⟨α, ψ⟩ ≠ 0` for every root `α`, then the centralizer `Z(ψ)` of the cocharacter `ψ` is the maximal torus. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  exact (leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ).trans
    (centralizerHopfIdeal_eq_definingIdeal hH T)

end Functoriality
