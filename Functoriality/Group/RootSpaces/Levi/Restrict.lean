/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Maximal tori and root spaces of a closed subgroup

Let `T` be a split maximal torus of an affine group `G` of finite type over a field `k`, and let `L` be a closed
subgroup of `G` that contains `T`. Then `T` is a split maximal torus of `L`, with the same group of characters. This is
`splitMaximalTorusQuotient`. The name refers to the coordinate ring of `L`, which is a quotient of the one of `G`.

The Lie algebra of `L` is a subspace of the Lie algebra of `G` that is stable under `T`. So the weight space of a
character in `Lie L` is the intersection of the weight space in `Lie G` with `Lie L`. If `L` is the centralizer `Z(ψ)`
of a cocharacter `ψ` of `T`, then `Lie L` is the sum of the weight spaces of the characters `χ` with `⟨χ, ψ⟩ = 0`. This
gives:

* `finrank_adjointWeightSpace_splitMaximalTorusQuotient_leviDefiningHopfIdeal`: if `⟨χ, ψ⟩ = 0`, then the weight spaces
  of `χ` in `Lie Z(ψ)` and in `Lie G` have the same dimension.
* `mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff`: the roots of `Z(ψ)` are the roots
  `χ` of `G` with `⟨χ, ψ⟩ = 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- Let the restriction of functions to the maximal torus `T` factor through the closed subgroup of `I`. Then `T` is a
maximal torus of this subgroup, on every geometric fiber. -/
private theorem isMaximalTorus_baseChangeHopfIdeal_kerOfSurjective (T : SplitMaximalTorus k H r) {I : HopfIdeal k H}
    {π : CommHopfAlgCat.quotient H I ⟶
      (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj}
    (hπ : Function.Surjective π.hom) (h : ∀ x, π.hom (CommHopfAlgCat.mkQuotient H I x) = T.coordinateMap.hom x)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H I))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (HopfIdeal.kerOfSurjective π.hom hπ)) := by
  let q := CommHopfAlgCat.mkQuotient H I
  have hq : Function.Surjective q.hom := CommHopfAlgCat.mkQuotient_surjective H I
  let f : FiniteTypeCommHopfAlgCat.of K (CommHopfAlgCat.baseChange (K := K) H) ⟶
      FiniteTypeCommHopfAlgCat.of K (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H I)) :=
    ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := K) q)
  refine .of_comapOfSurjective f (CommHopfAlgCat.baseChangeMap_surjective q hq) ?_
  have hker : (HopfIdeal.kerOfSurjective π.hom hπ).comapOfSurjective q.hom hq = T.definingIdeal := by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective, T.mem_definingIdeal]
    exact (congrArg (· = 0) (h x)).to_iff
  exact (CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective (K := K) _ q hq).symm.trans
    (congrArg (CommHopfAlgCat.baseChangeHopfIdeal (K := K)) hker) ▸ T.isMaximalTorus_geometricFiber K

/-- A split maximal torus `T` of `G`, seen as a split maximal torus of a closed subgroup of `G` that contains it. -/
noncomputable def splitMaximalTorusQuotient (T : SplitMaximalTorus k H r) {I : HopfIdeal k H}
    (hI : I ≤ T.definingIdeal) : SplitMaximalTorus k (CommHopfAlgCat.quotient H I) r where
  coordinateMap := CommHopfAlgCat.ofHom <| Bialgebra.Quotient.liftBialgHom I.toIdeal T.coordinateMap.hom
    fun x hx ↦ (T.mem_definingIdeal x).mp (hI hx)
  surjective y := by
    obtain ⟨x, hx⟩ := T.surjective y
    exact ⟨CommHopfAlgCat.mkQuotient H I x,
      (DFunLike.congr_fun (Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _) x).trans hx⟩
  maximal := by
    exact isMaximalTorus_baseChangeHopfIdeal_kerOfSurjective T _
      (DFunLike.congr_fun (Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _))

/-- Restriction of functions from `G` to the torus factors through the closed subgroup. -/
@[simp]
theorem splitMaximalTorusQuotient_coordinateMap_comp (T : SplitMaximalTorus k H r) {I : HopfIdeal k H}
    (hI : I ≤ T.definingIdeal) :
    (splitMaximalTorusQuotient T hI).coordinateMap.hom.comp (CommHopfAlgCat.mkQuotient H I).hom =
      T.coordinateMap.hom :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _

/-- The Lie algebra of the centralizer of a cocharacter `ψ` of the torus is, inside the Lie algebra of the group, the
sum of the weight spaces of the characters that pair to zero with `ψ`. -/
private theorem mem_range_dualCotangentMap_mkQuotient_iff (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
    (y : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    y ∈ LinearMap.range (Derivation.dualCotangentMap
        (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom) ↔
      y ∈ ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = 0), Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
  have hI := CommHopfAlgCat.mkQuotient_surjective H (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))
  have hker : HopfIdeal.kerOfSurjective _ hI = _ := HopfIdeal.kerOfSurjective_mkBialgHom _
  rw [mem_range_dualCotangentMap_iff hI, hker, ← LieSubalgebra.mem_toSubmodule,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

/-- A tangent vector of a closed subgroup that contains the torus has weight `χ` in the subgroup if and only if it has
weight `χ` in the whole group. -/
private theorem dualCotangentMap_mkQuotient_mem_adjointWeightSpace_iff (T : SplitMaximalTorus k H r) {I : HopfIdeal k H}
    (hI : I ≤ T.definingIdeal) (χ : SplitTorus.characterGroup (ULift.{u} (Fin r)))
    (z : Module.Dual k (Bialgebra.CotangentSpace k (CommHopfAlgCat.quotient H I))) :
    Derivation.dualCotangentMap (CommHopfAlgCat.mkQuotient H I).hom z ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom χ ↔
      z ∈ Derivation.adjointWeightSpace (splitMaximalTorusQuotient T hI).coordinateMap.hom χ := by
  rw [← splitMaximalTorusQuotient_coordinateMap_comp T hI]
  exact Derivation.dualCotangentMap_mem_adjointWeightSpace_iff _ (CommHopfAlgCat.mkQuotient_surjective H I) _ χ z

/-- For the characters that pair to zero with `ψ`, the weight spaces of the centralizer of the cocharacter `ψ` are those
of the whole group. -/
private theorem map_dualCotangentMap_adjointWeightSpace_leviDefiningHopfIdeal (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {χ : SplitTorus.characterGroup (ULift.{u} (Fin r))} (hχ : DiagonalizableGroup.pairing χ ψ = 0) :
    (Derivation.adjointWeightSpace (splitMaximalTorusQuotient T
        (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)).coordinateMap.hom χ).map
      (Derivation.dualCotangentMap (CommHopfAlgCat.mkQuotient H _).hom) =
      Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
  have hiff := dualCotangentMap_mkQuotient_mem_adjointWeightSpace_iff T
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) χ
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun z hz ↦ (hiff z).mpr hz) fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := (mem_range_dualCotangentMap_mkQuotient_iff T ψ y).mpr
    (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ hy))
  exact Submodule.mem_map_of_mem ((hiff z).mp hy)

/-- If a character `χ` pairs to zero with the cocharacter `ψ`, then its weight space has the same dimension for the
centralizer of `ψ` as for the whole group. -/
theorem finrank_adjointWeightSpace_splitMaximalTorusQuotient_leviDefiningHopfIdeal (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {χ : SplitTorus.characterGroup (ULift.{u} (Fin r))} (hχ : DiagonalizableGroup.pairing χ ψ = 0) :
    Module.finrank k (Derivation.adjointWeightSpace (splitMaximalTorusQuotient T
        (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)).coordinateMap.hom χ) =
      Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom χ) := by
  rw [← map_dualCotangentMap_adjointWeightSpace_leviDefiningHopfIdeal T hχ]
  exact (Submodule.equivMapOfInjective _
    (BialgHom.dualCotangentMap_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective H _)) _).finrank_eq

/-- The roots of the centralizer of a cocharacter `ψ` of the torus are the roots of the group that pair to zero with
`ψ`. -/
theorem mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    {χ : SplitTorus.characterGroup (ULift.{u} (Fin r))} :
    χ ∈ Derivation.nontrivialAdjointWeights (splitMaximalTorusQuotient T
        (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)).coordinateMap.hom ↔
      χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧ DiagonalizableGroup.pairing χ ψ = 0 := by
  have hinj := BialgHom.dualCotangentMap_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective H
    (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)))
  have hiff := dualCotangentMap_mkQuotient_mem_adjointWeightSpace_iff T
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) χ
  simp only [Derivation.mem_nontrivialAdjointWeights, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h, hχ⟩ hbot ↦ h ?_⟩
  · obtain ⟨z, hz, hz₀⟩ := (Submodule.ne_bot_iff _).mp h
    refine ⟨fun hbot ↦ hz₀ (hinj ?_), by_contra fun hχ ↦ hz₀ (hinj ?_)⟩
    · rw [map_zero]
      exact (Submodule.mem_bot k).mp (hbot ▸ (hiff z).mpr hz)
    · -- The weight spaces of the group are independent.
      rw [map_zero]
      have hdisj := (iSupIndep_adjointWeightSpace T.coordinateMap.hom).disjoint_biSup
        (y := {χ | DiagonalizableGroup.pairing χ ψ = 0}) hχ
      exact Submodule.disjoint_def.mp hdisj _ ((hiff z).mpr hz)
        ((mem_range_dualCotangentMap_mkQuotient_iff T ψ _).mp ⟨z, rfl⟩)
  · rw [← map_dualCotangentMap_adjointWeightSpace_leviDefiningHopfIdeal T hχ, hbot, Submodule.map_bot]

end Functoriality
