/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.GroupTheory.Finiteness
import TauCeti.RingTheory.Invariant.Basic

/-!
# Characters with the same values on the invariants

Let `W` be a finite group of automorphisms of a commutative group `Y`. It acts on the group algebra `k[Y]` over a field
`k`. A homomorphism `θ : Y → kˣ` extends to a homomorphism of algebras `k[Y] → k`.

* `exists_mem_eq_comp_of_forall_lift_eq`: if the extensions of `θ` and `θ'` have the same values on the invariants of
  `W`, then `θ' = θ ∘ w` for some `w ∈ W`. This is a case of the theorem that a finite group acts transitively on the
  points of a commutative ring over a given point of the ring of invariants.
* `finite_of_forall_finite_setOf_apply`: a group of automorphisms of a finitely generated group is finite if all its
  orbits are finite.
-/

@[expose] public section

namespace Functoriality

/-- A group of automorphisms of a finitely generated group is finite if all its orbits are finite. -/
theorem finite_of_forall_finite_setOf_apply {Y : Type*} [Group Y] [Group.FG Y] {W : Subgroup (MulAut Y)}
    (h : ∀ y, {z | ∃ w ∈ W, w y = z}.Finite) : Finite W := by
  obtain ⟨S, hS, hS'⟩ := Group.fg_iff.mp (inferInstance : Group.FG Y)
  have := hS'.to_subtype
  have (s : S) : Finite {z | ∃ w ∈ W, w s = z} := (h s).to_subtype
  -- an automorphism is determined by its values on the generators
  refine Finite.of_injective (β := ∀ s : S, {z | ∃ w ∈ W, w s = z}) (fun w s ↦ ⟨w.1 s, w.1, w.2, rfl⟩) fun w w' hw ↦ ?_
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense hS fun s hs ↦ ?_))
  exact congrArg Subtype.val (congrFun hw ⟨s, hs⟩)

/-- **Characters with the same values on the invariants are conjugate.** Let `W` be a finite group of automorphisms of
a commutative group `Y`, and let `θ` and `θ'` be homomorphisms from `Y` to the units of a field `k`. If their extensions
to the group algebra `k[Y]` agree on all elements that are invariant under `W`, then `θ' = θ ∘ w` for some `w ∈ W`. -/
theorem exists_mem_eq_comp_of_forall_lift_eq {k Y : Type*} [Field k] [CommGroup Y] {W : Subgroup (MulAut Y)} [Finite W]
    {θ θ' : Y →* kˣ}
    (h : ∀ p ∈ FixedPoints.subalgebra k (MonoidAlgebra k Y) (W.map (MonoidAlgebra.domCongrAut (R := k) (A := k))),
      MonoidAlgebra.lift k k Y ((Units.coeHom k).comp θ) p = MonoidAlgebra.lift k k Y ((Units.coeHom k).comp θ') p) :
    ∃ w ∈ W, ∀ y, θ' y = θ (w y) := by
  let W' : Subgroup (MonoidAlgebra k Y ≃ₐ[k] MonoidAlgebra k Y) := W.map (MonoidAlgebra.domCongrAut (R := k) (A := k))
  have : Finite W' := (Set.toFinite (W : Set (MulAut Y))).image _
  let f (η : Y →* kˣ) : MonoidAlgebra k Y →+* k := MonoidAlgebra.lift k k Y ((Units.coeHom k).comp η)
  have h₁ : (f θ).comp (algebraMap (FixedPoints.subalgebra k (MonoidAlgebra k Y) W') _) =
      (f θ').comp (algebraMap _ _) := RingHom.ext fun p ↦ h p.1 p.2
  obtain ⟨⟨_, w, hw, rfl⟩, h₂⟩ := TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq _ W' _ _ h₁
  refine ⟨w, hw, fun y ↦ Units.ext ?_⟩
  have hf (η : Y →* kˣ) (y : Y) : f η (.single y 1) = η y := by simp [f]
  rw [← hf, ← hf, ← h₂]
  exact congrArg (f θ) (MonoidAlgebra.domCongr_single w y 1)

end Functoriality
