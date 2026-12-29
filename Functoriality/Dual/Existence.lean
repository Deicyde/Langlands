/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
import Functoriality.Dual.Construction
import Functoriality.Group.MaximalTorus
import Functoriality.Group.RootSpaces.RootDatum

/-!
# Existence of the root datum and of the dual group

The main theorem takes an absolute root datum and a dual group of each group as data. Here are the two existence
statements which show that the data can always be found.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **Standard result.** A connected reductive group over a field has an absolute root datum: a maximal torus, its
characters and cocharacters over the algebraic closure, the roots, a base, and a finite Galois extension that splits the
torus.

*Proof.* The torus is constructed in `Functoriality.Group.MaximalTorus`, and the root datum of a group with such a torus
in `Functoriality.Group.RootSpaces.RootDatum`.

*Reference.* B. Conrad, *Reductive group schemes*, §§1.4, 3.2 and 5.1. -/
theorem exists_absoluteRootData (hG : reductiveCommHopfAlgProperty F G) :
    ∃ (ι X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y), Nonempty (AbsoluteRootData G ι X Y) :=
  have ⟨_, hI⟩ := exists_isMaximalTorus_baseChange hG
  exists_absoluteRootData_of_isMaximalTorus hG hI

/-- **Standard result.** A dual group exists for every absolute root datum: a pinned connected reductive group over `ℂ`
with the dual based root datum, with the action of the Galois group by pinned automorphisms.

*Reference.* B. Conrad, *Reductive group schemes*, Theorem 6.1.16(2) (existence theorem) and Theorem 6.1.17 (isomorphism
theorem). TauCeti constructs Chevalley groups in `TauCeti.Algebra.AlgebraicGroup.Chevalley`. -/
theorem DualGroup.nonempty {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) :
    Nonempty (DualGroup D) :=
  DualGroup.nonempty_of_absoluteRootData D

end Functoriality
