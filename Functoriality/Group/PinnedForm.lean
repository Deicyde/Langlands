/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Points
public import Functoriality.Weil.Global
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex

/-!
# Quasi-split groups by pinned descent, and their standard hyperspecial subgroups

A connected reductive group `H` over `F` is quasi-split exactly when it is a form of a split pinned group `H₀` for an
action of the Galois group by pinned automorphisms. Here `H₀` can be taken over the field of constants `k`, that is, as
a constant split group over the curve. `PinnedForm k H` is this data: the split group `H₀` with its pinning, the action,
and the isomorphism of `H` and `H₀` over the separable closure of `F`.

The isomorphism is written over the algebraic closure, together with the condition that it is defined over the separable
closure (`PinnedForm.equiv_mem_range`). The condition matters. The field `F` is not perfect, and the Galois group fixes
its perfect closure, so without it the data would determine `H` over the perfect closure only. For example the
multiplicative group of a quaternion algebra in characteristic two would then be a form of `GL₂` for the trivial action.

The data gives a standard compact open subgroup of `H(F_v)` at every place `v` (`PinnedForm.standardSubgroup`): the
elements whose image in `H₀(F̄_v)` is integral, that is, has coordinates in the valuation ring of `F̄_v`. At a place
where the action is unramified this is the group `H(𝒪_v)` of integral points of the reductive model obtained from `H₀`
by étale descent, a hyperspecial subgroup.

`PinnedForm.level S` is the subgroup of `H(𝔸)` with these components at the places in the set `S` and trivial
components at the other places. For the set `S` of closed points of an open subscheme `U` of the curve this is the group
`∏_{v ∈ U} H(𝒪_v)`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-- The structure of a **quasi-split** connected reductive group on `H`, by pinned descent from a constant split
group. -/
structure PinnedForm (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    (H : FiniteTypeCommHopfAlgCat.{0, 0} F) where
  /-- The coordinate ring of the split group `H₀` over the field of constants. -/
  split : _root_.CommHopfAlgCat.{0} k
  /-- The split group is of finite type. -/
  [finiteType : Algebra.FiniteType k split]
  /-- The split group is smooth. -/
  [smooth : Algebra.Smooth k split]
  /-- The rank of the split group. -/
  rank : ℕ
  /-- A pinning of the split group over the field of constants. In particular the group is split reductive. -/
  pinning : Pinning k split rank
  /-- The action of the absolute Galois group on the split group. -/
  action : Field.absoluteGaloisGroup F →* Aut split
  /-- An open subgroup of the Galois group acts trivially. -/
  isOpen_ker_action : IsOpen (action.ker : Set (Field.absoluteGaloisGroup F))
  /-- The Galois group acts by pinned automorphisms. -/
  exists_reindex (σ : Field.absoluteGaloisGroup F) :
    ∃ φ, pinning.comapOfIso (action σ).asIso = pinning.reindex φ
  /-- The isomorphism of `H` and `H₀` over the algebraic closure of `F`, on coordinate rings. -/
  equiv : AlgebraicClosure F ⊗[k] split ≃ₐc[AlgebraicClosure F] AlgebraicClosure F ⊗[F] H.obj
  /-- The isomorphism is defined over the separable closure of `F`. -/
  equiv_mem_range (a : split) : equiv (1 ⊗ₜ a) ∈
    (Algebra.TensorProduct.map (separableClosure F (AlgebraicClosure F)).val (AlgHom.id F H.obj)).range
  /-- The group `H` is the form of `H₀` for the given action. -/
  smul_equiv (σ : Field.absoluteGaloisGroup F) (a : split) :
    σ • equiv (1 ⊗ₜ a) = equiv (1 ⊗ₜ (action σ).asIso.hom a)

namespace PinnedForm

attribute [instance] PinnedForm.finiteType PinnedForm.smooth

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H)

section Points

variable (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra F Ω] [Algebra (AlgebraicClosure F) Ω]
  [IsScalarTower k (AlgebraicClosure F) Ω] [IsScalarTower F (AlgebraicClosure F) Ω]

/-- The identification of the points of `H` and of the split group `H₀` in an extension of `F̄`. -/
noncomputable def pointsEquiv : Points H Ω ≃* WithConv (P.split →ₐ[k] Ω) :=
  (AlgHom.baseChangePointsMulEquiv (k := F) (K := AlgebraicClosure F) (A := H.obj) (R := Ω)).trans
    ((BialgEquiv.mapDomainMulEquiv P.equiv).trans
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := AlgebraicClosure F) (A := P.split) (R := Ω)).symm)

end Points

variable [IsGlobalFunctionField k F]

/-- The point of the split group `H₀` over the algebraic closure of `F_v` that corresponds to a point of `H(F_v)`, for
an embedding `i` of `F̄` in this algebraic closure. -/
noncomputable def splitPoint {v : Place k F} (i : PlaceEmbedding v) :
    Points H v.Completion →* WithConv (P.split →ₐ[k] AlgebraicClosure v.Completion) :=
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  haveI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  haveI : IsScalarTower k (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ ((i.restrictScalars k).commutes x).symm
  (P.pointsEquiv (AlgebraicClosure v.Completion)).toMonoidHom.comp
    (AlgHom.mapValue ((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F))

/-- The valuation ring of the algebraic closure of `F_v`: the integral closure of the ring of integers of `F_v`. -/
noncomputable def closureIntegers (v : Place k F) : Subalgebra k (AlgebraicClosure v.Completion) :=
  (integralClosure v.completionPlace.integers (AlgebraicClosure v.Completion)).restrictScalars k

/-- The **standard compact open subgroup** of `H(F_v)`: the elements that are integral points of the split group `H₀`
over the valuation ring of the algebraic closure of `F_v`. At a place where the action is unramified this is the
hyperspecial subgroup `H(𝒪_v)`. The condition is the same for all embeddings of the algebraic closures. -/
noncomputable def standardSubgroup (v : Place k F) : Subgroup (Points H v.Completion) :=
  ⨅ i : PlaceEmbedding v, (AlgHom.mapValue (H := P.split) (closureIntegers v).val).range.comap (P.splitPoint i)

/-- The **level subgroup** `∏_{v ∈ S} H(𝒪_v)` of `H(𝔸)`: the components at the places in `S` belong to the standard
compact open subgroups, and the components at the other places are trivial. -/
noncomputable def level (S : Set (Place k F)) : Subgroup (Points H (Adele k F)) where
  carrier := {h | (∀ v ∈ S, Points.toLocal H v h ∈ P.standardSubgroup v) ∧ ∀ v ∉ S, Points.toLocal H v h = 1}
  one_mem' := ⟨fun v _ ↦ by simp, fun v _ ↦ map_one _⟩
  mul_mem' {a b} ha hb :=
    ⟨fun v hv ↦ by simpa using mul_mem (ha.1 v hv) (hb.1 v hv), fun v hv ↦ by simp [ha.2 v hv, hb.2 v hv]⟩
  inv_mem' {a} ha :=
    ⟨fun v hv ↦ by simpa using inv_mem (ha.1 v hv), fun v hv ↦ by simp [ha.2 v hv]⟩

end PinnedForm

end Functoriality
