/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Int
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology

/-!
# The Weil group of a global function field

Let `F` be a global function field with field of constants `k = 𝔽_q`, and let `k̄` be the algebraic closure of `k` in
`F̄`. An element of the absolute Galois group `Γ_F` acts on `k̄`, and `Gal(k̄/k) ≃ ℤ̂` is generated topologically by the
arithmetic Frobenius `x ↦ x ^ q`. The **Weil group** `W_F` consists of the elements that act on `k̄` as an integral
power of Frobenius. It is the fibre product of `Γ_F` and `ℤ` over `ℤ̂`, and its topology is the one of the fibre
product: the geometric Galois group, which is the kernel of the degree, is open and carries its profinite topology.

* `WeilGroup k F`: the Weil group, as the subgroup of `Γ_F × ℤ` just described.
* `WeilGroup.toGalois`: the homomorphism to `Γ_F`.
* `WeilGroup.degree`: the exponent of the arithmetic Frobenius. A **geometric** Frobenius element at a place `v` has
  degree `-deg v`.
* `IsWeilRestriction i w' w`: the element `w` of the global Weil group is the restriction of the element `w'` of the
  local Weil group at `v` along an embedding `i` of algebraic closures.
* `GeometricFrobenius v`: a choice of an embedding of algebraic closures and of a geometric Frobenius element at `v`.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

section Global

variable (k F : Type) [Field k] [Field F] [Algebra k F]

/-- The algebraic closure of the constants inside the algebraic closure of `F` is normal over the constants. -/
instance normal_algebraicClosure : Normal k (algebraicClosure k (AlgebraicClosure F)) :=
  IsAlgClosure.normal k _

/-- The action of the absolute Galois group of `F` on the algebraic closure of the field of constants. -/
noncomputable def constantAction :
    Field.absoluteGaloisGroup F →* Gal(algebraicClosure k (AlgebraicClosure F)/k) :=
  (AlgEquiv.restrictNormalHom (algebraicClosure k (AlgebraicClosure F))).comp
    (AlgEquiv.restrictScalarsHom k : Gal(AlgebraicClosure F/F) →* Gal(AlgebraicClosure F/k))

variable [IsGlobalFunctionField k F]

/-- The arithmetic Frobenius `x ↦ x ^ q` of the algebraic closure of the field of constants `k = 𝔽_q`. -/
noncomputable def constantFrobenius : Gal(algebraicClosure k (AlgebraicClosure F)/k) :=
  letI : Finite k := IsGlobalFunctionField.finite F
  letI : Fintype k := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k (algebraicClosure k (AlgebraicClosure F))

/-- The **Weil group** of a global function field: the pairs `(σ, n)` of an element `σ` of the absolute Galois group and
an integer `n` such that `σ` acts on the algebraic closure of the constants as the `n`-th power of the arithmetic
Frobenius. It has the topology of a subgroup of `Γ_F × ℤ`. -/
def WeilGroup : Type :=
  ((constantAction k F).comp (MonoidHom.fst _ (Multiplicative ℤ))).eqLocus
    ((zpowersHom _ (constantFrobenius k F)).comp (MonoidHom.snd (Field.absoluteGaloisGroup F) _))

namespace WeilGroup

noncomputable instance : Group (WeilGroup k F) :=
  inferInstanceAs (Group ↥(MonoidHom.eqLocus _ _))

instance : TopologicalSpace (WeilGroup k F) :=
  inferInstanceAs (TopologicalSpace ↥(MonoidHom.eqLocus _ _))

instance : IsTopologicalGroup (WeilGroup k F) :=
  inferInstanceAs (IsTopologicalGroup ↥(MonoidHom.eqLocus _ _))

/-- The homomorphism from the Weil group to the absolute Galois group. -/
noncomputable def toGalois : WeilGroup k F →* Field.absoluteGaloisGroup F :=
  (MonoidHom.fst _ _).comp (Subgroup.subtype _)

/-- The degree of an element of the Weil group: the power of the arithmetic Frobenius by which it acts on the constants.
-/
noncomputable def degree : WeilGroup k F →* Multiplicative ℤ :=
  (MonoidHom.snd _ _).comp (Subgroup.subtype _)

theorem continuous_toGalois : Continuous (toGalois k F) :=
  continuous_fst.comp continuous_subtypeVal

theorem continuous_degree : Continuous (degree k F) :=
  continuous_snd.comp continuous_subtypeVal

variable {k F}

/-- An element of the Weil group acts on the algebraic closure of the constants as the power of Frobenius given by its
degree. -/
theorem constantAction_toGalois (w : WeilGroup k F) :
    constantAction k F (toGalois k F w) = constantFrobenius k F ^ (degree k F w).toAdd :=
  w.2

end WeilGroup

end Global

section Local

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An embedding of the algebraic closure of `F` in an algebraic closure of the completion at `v`. Such an embedding
determines a decomposition group at `v`. -/
abbrev PlaceEmbedding (v : Place k F) : Type :=
  AlgebraicClosure F →ₐ[F] AlgebraicClosure v.Completion

/-- The element `w` of the Weil group of `F` is the **restriction** of the element `w'` of the Weil group of the
completion `F_v`, along the embedding `i` of algebraic closures. -/
def IsWeilRestriction {v : Place k F} (i : PlaceEmbedding v) (w' : ClassFieldTheory.WeilGroup v.Completion)
    (w : WeilGroup k F) : Prop :=
  ∀ x : AlgebraicClosure F,
    i (WeilGroup.toGalois k F w • x) = ClassFieldTheory.weilToAbsolute v.Completion w' • i x

/-- A **geometric Frobenius element** at the place `v` in the Weil group of `F`, together with the embedding of
algebraic closures through which it comes from the local Weil group. The local degree is normalized arithmetically, so a
geometric Frobenius has degree `-1`. -/
structure GeometricFrobenius (v : Place k F) where
  /-- The embedding of algebraic closures. -/
  embedding : PlaceEmbedding v
  /-- The Frobenius element in the local Weil group. -/
  localElement : ClassFieldTheory.WeilGroup v.Completion
  /-- The local element acts on the maximal unramified extension as the inverse of the arithmetic Frobenius. -/
  weilDegree_localElement : ClassFieldTheory.weilDegree v.Completion localElement = Multiplicative.ofAdd (-1)
  /-- The Frobenius element in the global Weil group. -/
  element : WeilGroup k F
  /-- The global element is the restriction of the local one. -/
  isWeilRestriction : IsWeilRestriction embedding localElement element

end Local

end Functoriality
