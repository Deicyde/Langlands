/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.MaximalTorus.FiniteField
import Functoriality.Group.MaximalTorus.InfiniteField

/-!
# Maximal tori over the base field

Every connected reductive group `G` over a field `F` has a maximal torus that is defined over `F`. The field is
arbitrary: it may be finite, and it need not be perfect. This is a theorem of Grothendieck, and the maximal torus is
what one needs to define the root datum of `G` with the action of the Galois group of `F`.

## The statement

A closed subgroup of `G` over `F` is given by a Hopf ideal `I` of the coordinate ring of `G`. The theorem says that its
base change to the algebraic closure of `F` is a maximal torus. This is the strong form: a torus over `F` that is
maximal only among the tori over `F` exists for trivial reasons. By TauCeti's theorem
`HopfIdeal.IsMaximalTorus.of_baseChange_of_isAlgebraic`, the subgroup given by `I` is also a maximal torus over `F`.

## The proof

* If `F` is finite, then we take a Borel subgroup and a maximal torus of it over the algebraic closure. By Lang's
  theorem, this pair has a conjugate that the Frobenius automorphism fixes, and hence one that is defined over `F`. See
  `Functoriality.Group.MaximalTorus.FiniteField`.
* If `F` is infinite, then the torus is the preimage in `G` of the identity component of the centralizer of a generic
  element of the Lie algebra of the quotient of `G` by its center. Such an element exists over `F`, because `F` is
  infinite. See `Functoriality.Group.MaximalTorus.InfiniteField`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 18.2.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIV, Théorème 1.1.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

/-- **A maximal torus over the base field.** A connected reductive group over a field `F` has a torus over `F` that is a
maximal torus over the algebraic closure of `F`. -/
theorem exists_isMaximalTorus_baseChange {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hG : reductiveCommHopfAlgProperty F G) :
    ∃ I : HopfIdeal F G.obj, HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I) := by
  cases finite_or_infinite F
  · obtain ⟨_, T, _, _, hT⟩ := exists_isBorelOver_le_isMaximalTorus hG.geometricallyConnected
    exact ⟨T, hT⟩
  · exact exists_isMaximalTorus_baseChange_of_infinite hG

end Functoriality
