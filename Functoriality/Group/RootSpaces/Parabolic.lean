/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.Solvable.Extension
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Solvable

/-!
# The parabolic group of a regular cocharacter is connected and solvable

Let `T` be a split maximal torus of a connected reductive group `G` over a field, and let `ψ` be a cocharacter of `T`
with `⟨α, ψ⟩ ≠ 0` for all roots `α`. Then the group `P(ψ)` is smooth, connected and solvable
(`isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter`). Indeed, it is an extension of `Z(ψ)` by the unipotent group
`U(ψ)`, and `Z(ψ) = T` in this case (`Functoriality.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`). So `P(ψ)` lies
in a Borel subgroup. In fact it is a Borel subgroup, but this is not needed here.

For every cocharacter `ψ` of `T` the group `P(ψ)` contains `T`
(`parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- If no root pairs to zero with the cocharacter `ψ` of the maximal torus of a connected reductive group, then the
dynamic subgroup `P(ψ)` is smooth, connected and solvable. -/
theorem isBorelCandidate_parabolicDefiningHopfIdeal_cocharacter
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) :
    HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H)
      (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  let l := T.coordinateMap.hom.cocharacter ψ
  refine .mk (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of k H) l)
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal ?_
  -- `P(ψ)` is an extension of the torus `Z(ψ)` by the unipotent group `U(ψ)`.
  refine geometricallySolvablePointsCommHopfAlgProperty_of_kernel k
    (BialgHom.parabolicLimitToLeviCoordinateMap l) ?_ ?_
  · rw [leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH T hψ]
    have := (T.splitTorus_quotient.torus k _).isCocomm
    exact geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _
  · have hU := (smoothUnipotentCommHopfAlgProperty_iff ..).mp
      (BialgHom.isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
        (H := FiniteTypeCommHopfAlgCat.of k H) l).smoothUnipotent
    exact ((geometricallyUnipotentPointsCommHopfAlgProperty_iff ..).mpr hU.2).geometricallySolvable

/-- The dynamic subgroup `P(ψ)` of a cocharacter `ψ` of the maximal torus contains the torus. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤ T.definingIdeal :=
  (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)

end Functoriality
