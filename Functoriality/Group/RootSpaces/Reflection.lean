/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Group.RootSpaces.Levi.RankOne
import Functoriality.Group.RootSpaces.Levi.Regular
import Functoriality.Group.RootSpaces.Levi.Restrict

/-!
# The reflection of a root, in every characteristic

Let `T` be a maximal torus of a connected reductive group `G` over an algebraically closed field, and let `α` be a root.
The Weyl group of `T` contains the reflection of `α`: there are a homomorphism `c` from the characters of `T` to `ℤ`
with `c(α) = 2` and a point of `G` that normalizes `T` and acts on the characters by `χ ↦ χ - c(χ) α`
(`exists_reflection_mem_weylGroup`). The homomorphism `c` is the coroot of `α`.

## The proof

There is a cocharacter `ψ` of `T` such that `α` and `α⁻¹` are the only roots of the centralizer `Z(ψ)`, which is a
connected reductive group with the maximal torus `T`. As `Z(ψ)` has a root, its Weyl group has a nontrivial element
(`exists_normalizerCharacterHom_ne_one`). All roots of `Z(ψ)` are trivial on the kernel of `α`, so the Weyl group of
`Z(ψ)` acts trivially on this kernel (`weylGroup_le_centralizerKerWeylGroup`). TauCeti shows that a nontrivial element
with this property is a reflection of `α`
(`TauCeti.SplitMaximalTorus.existsUnique_reflection_of_mem_centralizerKerWeylGroup`).

TauCeti's pull request 73168 proves this theorem in characteristic zero by a different argument.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.1.
-/

@[expose] public section

open CategoryTheory Multiplicative TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- **The reflection of a root.** For a root `α` of a connected reductive group over an algebraically closed field there
are a homomorphism `c` from the characters of the maximal torus to `ℤ` with `c(α) = 2` and an element of the Weyl group
that acts on the characters by `χ ↦ χ - c(χ) α`. -/
theorem exists_reflection_mem_weylGroup (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, c α = 2 ∧ ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
        ∀ χ : ULift.{u} (Fin r) →₀ ℤ, (w (ofAdd χ)).toAdd = χ - c χ • α := by
  -- The only roots of the reductive group `Z(ψ)` with the maximal torus `T` are `α` and `α⁻¹`.
  obtain ⟨ψ, hαψ, hψ⟩ := exists_pairing_eq_zero_forall_eq_or_eq_inv hH T hα
  have hL := reductive_quotient_leviDefiningHopfIdeal_cocharacter hH T ψ
  let S := splitMaximalTorusQuotient T (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  have hmem {χ} : χ ∈ Derivation.nontrivialAdjointWeights S.coordinateMap.hom ↔ _ :=
    mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff T
  have hroots : ∀ β ∈ Derivation.nontrivialAdjointWeights S.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α) := by
    intro β hβ
    rcases hψ β (hmem.mp hβ).1 (hmem.mp hβ).2 with h | h
    · exact ⟨1, h.trans (by rw [one_smul])⟩
    · exact ⟨-1, h.trans (by rw [neg_one_smul, ofAdd_neg])⟩
  -- A nontrivial element of the Weyl group of `Z(ψ)` is a reflection of `α`.
  obtain ⟨n, hn⟩ := exists_normalizerCharacterHom_ne_one hL S (hmem.mpr ⟨hα, hαψ⟩)
  have hw := weylGroup_le_centralizerKerWeylGroup ((smoothCommHopfAlgProperty_iff _).mpr hL.smooth)
    hL.geometricallyConnected S hroots
    ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ S.surjective).mpr ⟨n, rfl⟩)
  obtain ⟨c, ⟨hcα, hc⟩, -⟩ := S.existsUnique_reflection_of_mem_centralizerKerWeylGroup α hw hn
  refine ⟨c, hcα, _, ?_, hc⟩
  -- A point of `Z(ψ)` that normalizes `T` is a point of `G` with the same action on the characters.
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp (S.centralizerKerWeylGroup_le_weylGroup α hw)
  let q := (CommHopfAlgCat.mkQuotient H (Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom
  have hSq : S.coordinateMap.hom.toAlgHom.comp q.toAlgHom = T.coordinateMap.hom.toAlgHom := by
    rw [← BialgHom.comp_toAlgHom, splitMaximalTorusQuotient_coordinateMap_comp]
  refine (BialgHom.mem_weylGroup_iff _ _).mpr ⟨BialgHom.mapDomain q g, ?_⟩
  rw [← hSq, AlgHom.comp_assoc, ← map_inv, BialgHom.comp_pointConjugationAlgHom_mapDomain, ← AlgHom.comp_assoc, hg,
    AlgHom.comp_assoc]

end Functoriality
