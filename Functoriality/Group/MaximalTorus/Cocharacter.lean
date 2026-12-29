/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable

/-!
# Cocharacters whose centralizer is a split maximal torus

A cocharacter of a group `G` that factors through a closed diagonalizable subgroup `D(X)` is given by a homomorphism
`X → ℤ` (`exists_cocharacter_eq_of_ker_le`). If the centralizer `Z(l)` of a cocharacter `l` of a connected reductive
group is a split maximal torus `T`, then this applies to `T`, and moreover every root pairs to a nonzero integer with
`l` (`exists_cocharacter_eq_of_definingIdeal_eq`): the root space of a root that is trivial on `l` would lie in the Lie
algebra of `Z(l) = T`.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

universe u v w

/-- A cocharacter that factors through a closed diagonalizable subgroup `D(X)` is given by a cocharacter of `D(X)`. -/
theorem exists_cocharacter_eq_of_ker_le {R : Type u} {H : Type v} {X : Type w} [CommRing R] [IsDomain R] [CommRing H]
    [HopfAlgebra R H] [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π)
    {l : H →ₐc[R] LaurentPolynomial R}
    (hl : RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker l.toAlgHom.toRingHom) :
    ∃ ψ : X →* Multiplicative ℤ, π.cocharacter ψ = l := by
  -- `l` factors through the coordinate ring of `D(X)`
  have hl' := (HopfIdeal.kerOfSurjective_toIdeal π hπ).le.trans hl
  let g : MonoidAlgebra R X →ₐc[R] LaurentPolynomial R :=
    (Bialgebra.Quotient.liftBialgHom (HopfIdeal.kerOfSurjective π hπ).toIdeal l hl').comp
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom
  have hg (x : H) : g (π x) = l x :=
    (congrArg (Bialgebra.Quotient.liftBialgHom _ l hl') (HopfIdeal.kerLiftBialgEquiv_symm_apply π hπ x)).trans
      (Bialgebra.Quotient.liftBialgHom_mk _ l hl' x)
  obtain ⟨ψ, hψ⟩ := MonoidAlgebra.mapDomainBialgHom_surjective R
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp g)
  refine ⟨ψ, BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective ?_⟩
  have h₁ := BialgHom.congr_fun (BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter π ψ) x
  have h₂ := BialgHom.congr_fun hψ (π x)
  exact h₁.trans (h₂.trans (congrArg (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ) (hg x)))

/-- If the centralizer `Z(l)` of a cocharacter `l` of a connected reductive group is a split maximal torus `T`, then `l`
is a cocharacter of `T`, and it pairs to a nonzero integer with every root. -/
theorem exists_cocharacter_eq_of_definingIdeal_eq {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {r : ℕ} (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {l : H →ₐc[k] LaurentPolynomial k}
    (hT : T.definingIdeal = Cocharacter.leviDefiningHopfIdeal l) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ, T.coordinateMap.hom.cocharacter ψ = l ∧
      ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0 := by
  obtain ⟨ψ, rfl⟩ := exists_cocharacter_eq_of_ker_le T.surjective (l := l) fun x hx ↦
    l.leviDefiningHopfIdeal_le_ker (HopfIdeal.mem_toIdeal.mpr
      (hT ▸ (T.mem_definingIdeal x).mpr (BialgHom.mem_ker_toAlgHom_toRingHom.mp hx)))
  refine ⟨ψ, rfl, fun α hα h ↦ ?_⟩
  obtain ⟨hα₁, hα₂⟩ := (Derivation.mem_nontrivialAdjointWeights ..).mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂
  -- the root space of `α` lies in the Lie algebra of `Z(l) = T`, so in the weight space of the trivial character
  have hx₁ : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    rw [mem_adjointWeightSpace_one_iff hH T, hT, ← LieSubalgebra.mem_toSubmodule,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule]
    exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem h hx))
  let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  exact hx₀ (Submodule.disjoint_def.mp ((Derivation.isInternal_adjointWeightSpace
    T.coordinateMap.hom).submodule_iSupIndep.pairwiseDisjoint hα₁) x hx hx₁)

end Functoriality
