/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Ported.TauCeti.SplitRootDatum
import Functoriality.Ported.TauCeti.WeylGroupBaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# The root datum of a split reductive group under base change

Let `G` be a connected reductive group over a field `k` with a split maximal torus `T`, and let `K` be an extension
field of `k`. The torus `T_K` in `G_K` has the same character lattice as `T`, and the same roots. This file shows that
it has the same coroots (`exists_equiv_rootDatum_baseChange`). This is not true by definition: the coroots of
`SplitMaximalTorus.rootDatum` are read off from the Weyl group over an algebraic closure of the ground field, and the
two root data use the algebraic closures of two different fields.

The reason is that a reflection in the Weyl group determines the coroot. The reflection in a root `α` of `(G, T)` is
induced by a point of `G` over an algebraic closure of `k` that normalizes `T`. An embedding of this field into an
algebraic closure of `K` makes it a point over the larger field, which acts on the characters in the same way
(`mem_weylGroup_baseChange_iff`). So the same reflection belongs to the root `α` of `(G_K, T_K)`.

This works more generally. Let `G` be an affine group over a ring `O` with a closed split torus `D(X)`, and let `L` be a
field over `O` such that `G_L` is connected reductive with the maximal torus `D(X)_L`. If a point of `G` over `O` that
normalizes `D(X)` acts on the characters by the reflection formula `χ ↦ χ - ⟨χ, y⟩ α` for a root `α` of `G_L` with
`⟨α, y⟩ = 2`, then `y` is the coroot of `α` in the root datum of `G_L` (`coroot_rootDatum_eq_of_mem_weylGroup`). So the
coroots are the same in all fibres of `G` of this kind, if there are enough such points over `O`.

Root data with different index types are compared by a bijection of the indices that matches roots and coroots. The
bijection is unique, because the roots determine the index. So "the same root datum" means that every pair of a root and
its coroot in one is such a pair in the other.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u

namespace Functoriality.SplitMaximalTorus

/-- **The coroots of a fibre from Weyl elements over the base.** Let `D(X)` be a closed split torus of an affine group
over a ring `O`, given by `π`, and let `L` be a field over `O` such that the fibre over `L` is connected reductive with
the maximal torus `S = D(X)_L`. Let `α` be a root of the fibre and `y` a cocharacter with `⟨α, y⟩ = 2`. If the
reflection `χ ↦ χ - ⟨χ, y⟩ α` is in the Weyl group of `D(X)` over `O`, then `y` is the coroot of `α`. -/
theorem coroot_rootDatum_eq_of_mem_weylGroup {O : Type u} [CommRing O] [ConnectedSpace (PrimeSpectrum O)]
    {A : CommHopfAlgCat.{u} O} [Algebra.FiniteType O A] {r : ℕ}
    {π : A →ₐc[O] MonoidAlgebra O (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hπ : Function.Surjective π)
    {L : Type u} [Field L] [Algebra O L] {S : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) A) r}
    (hS : ∀ a, S.coordinateMap.hom (1 ⊗ₜ a) = MonoidAlgebra.mapAlgHom _ (Algebra.ofId O L) (π a))
    (hL : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) A)))
    (α : Derivation.nontrivialAdjointWeights S.coordinateMap.hom) {y : ULift.{u} (Fin r) → ℤ}
    (hy : SplitTorus.dotPairing ((rootDatum hL S).root α) y = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hw : w ∈ BialgHom.weylGroup π hπ)
    (h : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - SplitTorus.dotPairing χ y • (rootDatum hL S).root α) :
    (rootDatum hL S).coroot α = y :=
  -- the Weyl group over `O` is contained in that over `L`, and this in that over the algebraic closure of `L`
  coroot_rootDatum_eq_of_mem_weylGroup_baseChange hL S α hy
    (BialgHom.weylGroup_le_weylGroup_of_baseChange _ _ _
      (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure L) S)
      (BialgHom.weylGroup_le_weylGroup_of_baseChange π hπ S.surjective hS hw)) h

/-- **The Weyl group over an extension field `K`** consists of the automorphisms of the characters of `T` that are
induced by the points of `G` with values in `K`. -/
theorem mem_weylGroup_baseChange_iff {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (T : SplitMaximalTorus k H r) (K : Type u) [Field K] [Algebra k K]
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} :
    w ∈ BialgHom.weylGroup (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective ↔
      ∃ g : WithConv (H →ₐ[k] K), T.coordinateMap.hom.ConjugatesBy g w.toMonoidHom := by
  have h (g : WithConv (H →ₐ[k] K)) := BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff (n := g) (w := w.toMonoidHom)
    (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul K T)
  simp only [BialgHom.mem_weylGroup_iff, ← BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨AlgHom.baseChangePointsMulEquiv.symm g⁻¹, (h _).mp (by rwa [MulEquiv.apply_symm_apply])⟩
  · rintro ⟨g, hg⟩
    exact ⟨(AlgHom.baseChangePointsMulEquiv g)⁻¹, by rw [inv_inv]; exact (h g).mpr hg⟩

/-- An embedding `φ : E → L` of extension fields of `k` carries the Weyl group over `E` into that over `L`. Here the
torus over `L` is obtained in two steps, with an intermediate field `K`. -/
private theorem weylGroup_baseChange_le_weylGroup_baseChange_baseChange {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} (T : SplitMaximalTorus k H r) {E K L : Type u}
    [Field E] [Algebra k E] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (φ : E →ₐ[k] L) :
    BialgHom.weylGroup (T.baseChange E).coordinateMap.hom (T.baseChange E).surjective ≤
      BialgHom.weylGroup ((T.baseChange K).baseChange L).coordinateMap.hom
        ((T.baseChange K).baseChange L).surjective := by
  intro w hw
  obtain ⟨g, hg⟩ := (mem_weylGroup_baseChange_iff T E).mp hw
  exact (mem_weylGroup_baseChange_iff (T.baseChange K) L).mpr
    ⟨AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue φ g), (BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff
      (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul K T)).mpr (hg.mapValue φ)⟩

/-- **The root datum does not change under extensions of the field.** The root datum of `T_K` in `G_K` has the same
roots and the same coroots as that of `T` in `G`. -/
theorem exists_equiv_rootDatum_baseChange {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {r : ℕ} (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (K : Type u) [Field K] [Algebra k K]
    (hK : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K (CommHopfAlgCat.baseChange (K := K) H))) :
    ∃ e : Derivation.nontrivialAdjointWeights (T.baseChange K).coordinateMap.hom ≃
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∀ α,
      (rootDatum hK (T.baseChange K)).root α = (rootDatum hH T).root (e α) ∧
      (rootDatum hK (T.baseChange K)).coroot α = (rootDatum hH T).coroot (e α) := by
  let e : Derivation.nontrivialAdjointWeights (T.baseChange K).coordinateMap.hom ≃
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    Set.equivOfEq (T.nontrivialAdjointWeights_baseChange K)
  have he (α) : (rootDatum hK (T.baseChange K)).root α = (rootDatum hH T).root (e α) := by
    rw [rootDatum_root, rootDatum_root]
    rfl
  refine ⟨e, fun α ↦ ⟨he α, ?_⟩⟩
  -- the reflection in `e α` is induced by a point over the algebraic closure of `k`, and so by one over that of `K`
  refine coroot_rootDatum_eq_of_mem_weylGroup_baseChange hK (T.baseChange K) α ?_
    (weylGroup_baseChange_le_weylGroup_baseChange_baseChange T
      (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)
      (toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hH T (e α))) fun χ ↦ ?_
  · rw [he, ← rootDatum_toLinearMap hH T]
    exact (rootDatum hH T).root_coroot_two (e α)
  · rw [he, ← rootDatum_toLinearMap hH T]
    exact (rootDatum hH T).reflection_apply (e α) χ

end Functoriality.SplitMaximalTorus
