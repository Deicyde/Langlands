/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Admissible
public import Functoriality.Group.QuasiSplit
public import Functoriality.Ramification
public import Functoriality.Statement
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.BorelAtPlaces
import Functoriality.Group.ReductiveModel
import Functoriality.Group.RootSpaces.Borel
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# All but finitely many places are good

The main theorem gives information at the good places of `r` and `π`. This file is about the claim that their complement
is finite, so that the good places are the closed points of a nonempty open subscheme of the curve. This claim is part
of Theorem 2.1 of the paper, and Theorem 3.1 proves it.

The claim is reduced to three independent statements, on the groups, on the L-homomorphism, and on the automorphic
representation.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Points G (Adele k F)) V}

/-- Inertia acts trivially on the based root datum at all but finitely many places, because the Galois group acts through
a finite quotient. -/
theorem finite_setOf_not_galoisAction_eq_one (D : AbsoluteRootData G ι X Y) :
    {v : Place k F | ¬ ∀ w : WeilGroup k F, IsInertiaElement v w →
      D.galoisAction (WeilGroup.toGalois k F w) = 1}.Finite := by
  refine (Filter.eventually_cofinite.1 (eventually_mem_fixingSubgroup (k := k)
    D.splittingField.toIntermediateField)).subset fun v hv h ↦ hv fun w hw ↦ ?_
  have : D.restrictSplittingField (WeilGroup.toGalois k F w) = 1 :=
    AlgEquiv.ext fun a ↦ Subtype.ext ((D.coe_restrictSplittingField_apply _ a).trans (h w hw a))
  rw [← D.splittingAction_restrictSplittingField, this, map_one]

/-- A connected reductive group with a Borel subgroup over the global function field `F` is unramified at all but
finitely many places. -/
theorem finite_setOf_not_isUnramifiedAt_of_isBorelOver (D : AbsoluteRootData G ι X Y) {B : HopfIdeal F G.obj}
    (hB : B.IsBorelOver F G.obj) : {v : Place k F | ¬ IsUnramifiedAt D v}.Finite :=
  (finite_setOf_not_galoisAction_eq_one (k := k) D).subset fun v hv h ↦ hv ⟨⟨_, hB.baseChange v.Completion⟩, h⟩

/-- A group with a pinned form is unramified at all but finitely many places. -/
theorem PinnedForm.finite_setOf_not_isUnramifiedAt (P : PinnedForm k G) (D : AbsoluteRootData G ι X Y) :
    {v : Place k F | ¬ IsUnramifiedAt D v}.Finite :=
  have ⟨_, hB⟩ := P.exists_isBorelOver
  finite_setOf_not_isUnramifiedAt_of_isBorelOver D hB

/-- A connected reductive group over a global function field is unramified at all but finitely many places, if over the
algebraic closure the dynamic subgroup `P(ψ)` is a Borel subgroup for every split maximal torus and every cocharacter
`ψ` of it with `⟨α, ψ⟩ ≠ 0` for all roots `α`. This hypothesis always holds, by the theorem
`isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter` in `Functoriality/Group/RootSpaces/Borel.lean`. -/
theorem finite_setOf_not_isUnramifiedAt_of_regular (D : AbsoluteRootData G ι X Y)
    (h : ∀ (r : ℕ) (T : SplitMaximalTorus (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj r)
      (ψ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) →
        HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange G)
          (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) :
    {v : Place k F | ¬ IsUnramifiedAt D v}.Finite := by
  refine Filter.eventually_cofinite.1 ?_
  filter_upwards [eventually_exists_isBorelOver_of_regular (k := k) D h,
    Filter.eventually_cofinite.2 (finite_setOf_not_galoisAction_eq_one (k := k) D)] with v hB hv
  exact ⟨hB, hv⟩

/-- A connected reductive group over a global function field is unramified at all but finitely many places.

*Proof.* This is `finite_setOf_not_isUnramifiedAt_of_regular`, and its hypothesis on the dynamic subgroups `P(ψ)` is the
theorem `isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter`. The idea is the following. The group has a smooth
reductive model over the complement of finitely many places. Over the integers of `F_v` such a model has a Borel
subgroup, because its reduction over the finite residue field has one. The action on the based root datum factors
through a finite Galois extension, and such an extension is unramified at almost all places. -/
theorem finite_setOf_not_isUnramifiedAt (D : AbsoluteRootData G ι X Y) :
    {v : Place k F | ¬ IsUnramifiedAt D v}.Finite :=
  -- the hypothesis on the dynamic subgroups `P(ψ)` is a theorem
  finite_setOf_not_isUnramifiedAt_of_regular D fun _ T _ hψ ↦
    isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter (D.reductive.baseChange (K := AlgebraicClosure F)) T hψ

/-- An L-homomorphism is trivial on inertia at all but finitely many places.

*Proof idea.* The group `Ĥ(ℂ)` has a neighbourhood of `1` that contains no nontrivial subgroup. So the cocycle of `r` is
trivial on an open subgroup of the geometric Galois group, and such a subgroup contains the inertia groups at almost all
places. -/
theorem LHom.finite_setOf_ramified (r : LHom k Gd Hd) :
    {v : Place k F | ¬ ∀ w, IsInertiaElement v w →
      r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w}.Finite := by
  obtain ⟨E, _, hE⟩ := r.exists_forall_mem_fixingSubgroup
  exact (Filter.eventually_cofinite.1 (eventually_mem_fixingSubgroup (k := k) E)).subset fun v hv h ↦
    hv fun w hw ↦ hE w hw.degree_eq_one (h w hw)

/-- A nonzero smooth representation of `G(𝔸)` has a nonzero vector fixed by a hyperspecial subgroup of `G(F_v)` at all
but finitely many places `v`.

*Proof idea.* A nonzero vector is fixed by an open subgroup of `G(𝔸)`. For a reductive model of `G` over the complement
of finitely many places, this open subgroup contains the integral points of the model at almost all places. -/
theorem finite_setOf_not_exists_fixed (hG : reductiveCommHopfAlgProperty F G) [Nontrivial V] (hπ : π.IsSmooth) :
    {v : Place k F | ¬ ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
      ∃ x ≠ 0, ∀ g ∈ K, π (Points.ofLocal G v g) x = x}.Finite := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨K, hK, hKU⟩ := exists_isHyperspecial_forall_openSubgroup (k := k) hG
  -- the stabilizer of `x` is open, so it contains almost all of the hyperspecial subgroups `K v`
  refine Filter.eventually_cofinite.1 ?_
  filter_upwards [hK, hKU ⟨π.stabilizer x, hπ.isOpen_stabilizer x⟩] with v hv hvx
  exact ⟨K v, hv, x, hx, fun g hg ↦ hvx ⟨g, hg, rfl⟩⟩

/-- **All but finitely many places are good** for an L-homomorphism and an automorphic representation. -/
theorem finite_compl_goodPlaces (r : LHom k Gd Hd) (hπ : IsAutomorphic π) : (goodPlaces r π)ᶜ.Finite := by
  have hsmooth := hπ.isAdmissible.toIsSmooth
  have := hπ.nontrivial
  refine (((finite_setOf_not_isUnramifiedAt (k := k) D).union (finite_setOf_not_isUnramifiedAt (k := k) D')).union
    (r.finite_setOf_ramified.union (finite_setOf_not_exists_fixed D.reductive hsmooth))).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hv ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- There are infinitely many good places, because a global function field has infinitely many places. So the open
subscheme of the curve whose closed points are the good places is not empty. -/
theorem infinite_goodPlaces (r : LHom k Gd Hd) (hπ : IsAutomorphic π) : (goodPlaces r π).Infinite := by
  have : Infinite (Place k F) := Place.infinite (IsGlobalFunctionField.isFunctionField k F)
  simpa only [compl_compl] using (finite_compl_goodPlaces r hπ).infinite_compl

end Functoriality
