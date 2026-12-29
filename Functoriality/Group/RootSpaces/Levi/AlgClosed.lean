/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.Levi.RankOne
import Functoriality.Group.RootSpaces.Levi.Reductive
import Functoriality.Group.RootSpaces.Levi.Restrict
import Functoriality.Group.RootSpaces.OrthogonalCocharacter

/-!
# Root spaces over an algebraically closed field

Let `G` be a connected reductive group over an algebraically closed field with a maximal torus `T`, and let `α` be a
root. The root space of `α` is a line, `α⁻¹` is a root, and no roots other than `α` and `α⁻¹` are rational multiples of
`α` (`finrank_adjointWeightSpace_eq_one_and_inv_mem_of_isAlgClosed`).

This follows from the case of rank one in `Functoriality.Group.RootSpaces.Levi.RankOne`. There is a cocharacter `ψ` of
`T` that vanishes only on the roots that are rational multiples of `α`, and these are integral multiples of one
character (`Functoriality.Group.RootSpaces.OrthogonalCocharacter`). The centralizer `Z(ψ)` is reductive by
`Functoriality.Group.RootSpaces.Levi.Reductive`, and `T` is a maximal torus of `Z(ψ)`. The roots of `Z(ψ)` are the roots
on which `ψ` vanishes, with the same root spaces, by `Functoriality.Group.RootSpaces.Levi.Restrict`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.
-/

@[expose] public section

open CategoryTheory Multiplicative TauCeti TauCeti.Cocharacter

namespace Functoriality

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- Let `α` be a root of a connected reductive group over an algebraically closed field. Then its root space is a line,
`α⁻¹` is a root, and no roots other than `α` and `α⁻¹` are rational multiples of `α`. -/
theorem finrank_adjointWeightSpace_eq_one_and_inv_mem_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 ∧
      α⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
      ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∀ m n : ℤ, n ≠ 0 → α ^ m = β ^ n →
        β = α ∨ β = α⁻¹ := by
  -- Let `ψ` be a cocharacter that vanishes only on the roots that are rational multiples of `α`.
  obtain ⟨ψ, α₀, hαψ, h⟩ := exists_pairing_eq_zero_forall_exists_eq_zpow
    ((Derivation.mem_nontrivialAdjointWeights ..).mp hα).1
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
  -- The centralizer of `ψ` is reductive, and its roots are the roots that are rational multiples of `α`.
  have hL := reductive_quotient_leviDefiningHopfIdeal_cocharacter_of_isAlgClosed hH T ψ
  have hmem {χ} := mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff T (ψ := ψ) (χ := χ)
  obtain ⟨h₁, hinv, huniq⟩ := finrank_adjointWeightSpace_eq_one_and_forall_eq_or_eq_inv hL
    (splitMaximalTorusQuotient T (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ))
    (fun β hβ ↦ h β (hmem.mp hβ).1 (hmem.mp hβ).2) (hmem.mpr ⟨hα, hαψ⟩)
  refine ⟨(finrank_adjointWeightSpace_splitMaximalTorusQuotient_leviDefiningHopfIdeal T hαψ).symm.trans h₁,
    (hmem.mp hinv).1, fun β hβ m n hn hmn ↦ huniq β (hmem.mpr ⟨hβ, ?_⟩)⟩
  have h₂ := DiagonalizableGroup.pairing_zpow_left α m ψ
  rw [hmn, DiagonalizableGroup.pairing_zpow_left, show DiagonalizableGroup.pairing α ψ = 0 from hαψ, mul_zero] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left hn

end Functoriality
