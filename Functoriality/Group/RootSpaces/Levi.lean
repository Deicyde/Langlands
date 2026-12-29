/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Group.RootSpaces.Levi.AlgClosed
import Functoriality.Group.RootSpaces.Levi.Reductive
import Functoriality.Group.RootSpaces.OrthogonalCocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# Centralizers of cocharacters and root spaces, in every characteristic

Let `G` be a connected reductive group over a field `k` of any characteristic, with a split maximal torus `T`. The roots
are the nontrivial weights of `T` in the Lie algebra of `G`. This file contains the facts from which the theory of root
groups starts.

* The centralizer `Z(ψ)` of a cocharacter `ψ` of `T` is connected and reductive
  (`reductive_quotient_leviDefiningHopfIdeal_cocharacter`).
* The root spaces are lines (`finrank_adjointWeightSpace_eq_one`).
* If `α` is a root, then `α⁻¹` is a root (`inv_mem_nontrivialAdjointWeights`).
* The only roots that are rational multiples of a root `α` are `α` and `α⁻¹` (`eq_or_eq_inv_of_zpow_eq_zpow`).
* So for every root `α` there is a cocharacter `ψ` such that `α` and `α⁻¹` are the only roots of `Z(ψ)`
  (`exists_pairing_eq_zero_forall_eq_or_eq_inv`).

The group of characters is written multiplicatively, as in TauCeti. So `α⁻¹` is the root that is usually called `-α`.

TauCeti proves the second and the third statement in characteristic zero, where they can be read off the Lie algebra
(`TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_eq_one` and
`TauCeti.SplitMaximalTorus.ofAdd_neg_mem_nontrivialAdjointWeights_iff`). In positive characteristic the Lie algebra does
not decide them, and the proofs here use Borel subgroups and their fixed points instead. They do not depend on the
characteristic.

## The proof

The first four statements can be checked over an algebraic closure of `k`, and this is what this file does. The case of
an algebraically closed field is proved in the files of the folder `Functoriality.Group.RootSpaces.Levi`, in these
steps.

* `ClosedOrbit`: if a line `[m]` with a weight for `ψ` has a closed orbit under `G`, then it has a closed orbit under
  `Z(ψ)`.
* `UnipotentIntersection`: a connected unipotent group that lies in all Borel subgroups containing `T` is trivial. This
  is Luna's argument.
* `Reductive`: these two results show that the unipotent radical of `Z(ψ)` is trivial.
* `RankOne`: if there are roots, and all of them are multiples of one character, then the Weyl group has two elements.
  So the flag variety has dimension at most one. It follows that there are exactly two roots, with root spaces of
  dimension one.
* `AlgClosed`: the general case follows. For a root `α` there is a cocharacter `ψ` that vanishes exactly on the roots
  that are rational multiples of `α`. These are the roots of `Z(ψ)`, and `Z(ψ)` has rank one in the sense of the
  previous step.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 17, 20 and 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11 and 13.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Chapters 6 and 7.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The homomorphism of group algebras given by a cocharacter `ψ` of a diagonalizable group commutes with the extension
of the field. -/
private theorem mapAlgHom_cocharacter_id {X : Type*} [CommGroup X] (ψ : X →* Multiplicative ℤ) (K : Type u) [Field K]
    [Algebra k K] (y : MonoidAlgebra k X) :
    AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k K) ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ y) =
      (BialgHom.id K (MonoidAlgebra K X)).cocharacter ψ (MonoidAlgebra.mapAlgHom X (Algebra.ofId k K) y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single χ a => simp [BialgHom.cocharacter_id_single]

/-- The cocharacter `ψ` of a split maximal torus commutes with the extension of the field. -/
private theorem baseChangeCocharacter_cocharacter (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (K : Type u) [Field K] [Algebra k K] :
    (T.coordinateMap.hom.cocharacter ψ).baseChangeCocharacter K = (T.baseChange K).coordinateMap.hom.cocharacter ψ := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
  rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
  refine congrArg (s • ·) ?_
  refine ((T.coordinateMap.hom.cocharacter ψ).baseChangeCocharacter_tmul K 1 x).trans ?_
  rw [one_smul, ← T.coordinateMap.hom.cocharacter_id_comp ψ, ← (T.baseChange K).coordinateMap.hom.cocharacter_id_comp ψ]
  refine (mapAlgHom_cocharacter_id ψ K (T.coordinateMap.hom x)).trans ?_
  exact congrArg _ (T.baseChange_coordinateMap_hom_one_tmul K x).symm

/-- The centralizer `Z(ψ)` of a cocharacter `ψ` of a split maximal torus of a connected reductive group is connected and
reductive. -/
theorem reductive_quotient_leviDefiningHopfIdeal_cocharacter
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      (Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) := by
  let K := AlgebraicClosure k
  have h := reductive_quotient_leviDefiningHopfIdeal_cocharacter_of_isAlgClosed (hH.baseChange (K := K))
    (T.baseChange K) ψ
  rw [← baseChangeCocharacter_cocharacter, ← Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at h
  exact .of_baseChange (K := K) ((reductiveCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso _)) h)

/-- The root spaces of a connected reductive group are lines. -/
theorem finrank_adjointWeightSpace_eq_one (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 := by
  let K := AlgebraicClosure k
  rw [← T.nontrivialAdjointWeights_baseChange K] at hα
  rw [← T.finrank_adjointWeightSpace_baseChange K]
  exact (finrank_adjointWeightSpace_eq_one_and_inv_mem_of_isAlgClosed (hH.baseChange (K := K)) (T.baseChange K) hα).1

/-- The inverse of a root is a root. -/
theorem inv_mem_nontrivialAdjointWeights (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    α⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  let K := AlgebraicClosure k
  rw [← T.nontrivialAdjointWeights_baseChange K] at hα ⊢
  exact (finrank_adjointWeightSpace_eq_one_and_inv_mem_of_isAlgClosed (hH.baseChange (K := K)) (T.baseChange K) hα).2.1

/-- Two roots with a common nontrivial power are equal or inverse to each other. In particular the root system is
reduced. The condition `m ≠ 0` follows from `n ≠ 0`, because a root has infinite order. It is stated for symmetry. -/
theorem eq_or_eq_inv_of_zpow_eq_zpow (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α β : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hβ : β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {m n : ℤ} (_hm : m ≠ 0) (hn : n ≠ 0)
    (h : α ^ m = β ^ n) : β = α ∨ β = α⁻¹ := by
  let K := AlgebraicClosure k
  rw [← T.nontrivialAdjointWeights_baseChange K] at hα hβ
  exact (finrank_adjointWeightSpace_eq_one_and_inv_mem_of_isAlgClosed (hH.baseChange (K := K)) (T.baseChange K) hα).2.2
    β hβ m n hn h

/-- For a root `α` there is a cocharacter `ψ` of the maximal torus with `⟨α, ψ⟩ = 0` and `⟨β, ψ⟩ ≠ 0` for all roots `β`
except `α` and `α⁻¹`. The roots of the centralizer `Z(ψ)` are the roots that pair to zero with `ψ`
(`mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff`), so these are only `α` and `α⁻¹`.
-/
theorem exists_pairing_eq_zero_forall_eq_or_eq_inv
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ, DiagonalizableGroup.pairing α ψ = 0 ∧
      ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing β ψ = 0 → β = α ∨ β = α⁻¹ := by
  have hne {β} (hβ : β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : β ≠ 1 :=
    ((Derivation.mem_nontrivialAdjointWeights ..).mp hβ).1
  obtain ⟨ψ, α₀, hψ, h⟩ := exists_pairing_eq_zero_forall_exists_eq_zpow (hne hα)
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
  refine ⟨ψ, hψ, fun β hβ hβψ ↦ ?_⟩
  -- `α` and `β` are powers of the same character
  obtain ⟨m, rfl⟩ := h α hα hψ
  obtain ⟨n, rfl⟩ := h β hβ hβψ
  refine eq_or_eq_inv_of_zpow_eq_zpow hH T hα hβ (m := n) (n := m) ?_ ?_ (by rw [← zpow_mul, ← zpow_mul, mul_comm])
  · exact fun h₀ ↦ hne hβ (by rw [h₀, zpow_zero])
  · exact fun h₀ ↦ hne hα (by rw [h₀, zpow_zero])

end Functoriality
