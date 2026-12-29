/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Levi.BorelLine
import Functoriality.Group.RootSpaces.Levi.ClosedOrbit
import Functoriality.Group.RootSpaces.Levi.SemiInvariant
import Functoriality.Group.RootSpaces.Levi.UnipotentIntersection
import Functoriality.Group.RootSpaces.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Solvable
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Centralizers of cocharacters are reductive, over an algebraically closed field

Let `G` be a connected reductive group over an algebraically closed field `k`, let `T` be a maximal torus of `G`, and
let `ψ` be a cocharacter of `T`. Then the centralizer `Z(ψ)` is connected and reductive
(`reductive_quotient_leviDefiningHopfIdeal_cocharacter_of_isAlgClosed`). The case of an arbitrary field is in
`Functoriality.Group.RootSpaces.Levi`.

## The proof

The group `L = Z(ψ)` is smooth and connected for every smooth connected group `G`. Let `U` be its unipotent radical. By
`Functoriality.Group.RootSpaces.Levi.UnipotentIntersection` it suffices that `U` lies in every Borel subgroup `B` of `G`
that contains `T`.

Let `B` be the stabilizer of a line `[m]` with a closed orbit under `G`. Since `B` contains `T`, the vector `m` has a
weight for `ψ`. So the orbit of `[m]` under `L` is closed, by `Functoriality.Group.RootSpaces.Levi.ClosedOrbit`. By the
fixed point theorem of Borel, `U` fixes a line `[g • m]` with `g` in `L`. Since `U` is normal in `L`, it fixes `[m]`. So
`U` lies in `B`.

This is the usual proof with the orbit of `[m]` in the place of the flag variety `G / B`. One does not need to know that
`B ∩ L` is a Borel subgroup of `L`. The root spaces of `G` cannot be used here, because what is known about them in
positive characteristic is a consequence of this theorem.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11 and 13.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Comodule WithConv

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The unipotent radical of a closed subgroup, seen as a closed subgroup of the whole group, is smooth, connected and
unipotent. -/
private theorem smooth_connected_unipotent_comapOfSurjective_unipotentRadicalDefiningIdeal (I : HopfIdeal k H) :
    let J := (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k H) I)).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
        (CommHopfAlgCat.mkQuotient_surjective _ _)
    smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) ∧
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) ∧
      unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) := by
  intro J
  let L := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I
  have hU := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal L
  let e : CommHopfAlgCat.quotient H J ≅ CommHopfAlgCat.quotient L.obj _ :=
    (CommHopfAlgCat.mkQuotient H I).quotientIsoOfSurjective (CommHopfAlgCat.mkQuotient_surjective _ _)
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal L)
  exact ⟨(smoothCommHopfAlgProperty k).prop_of_iso e.symm ((smoothCommHopfAlgProperty_iff _).mpr hU.smooth),
    (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm hU.geometricallyConnected,
    (unipotentCommHopfAlgProperty k).prop_of_iso e.symm hU.unipotent⟩

/-- The unipotent radical of a closed subgroup, seen as a closed subgroup of the whole group, is reduced. -/
private theorem isReduced_comapOfSurjective_unipotentRadicalDefiningIdeal (I : HopfIdeal k H) :
    IsReduced (CommHopfAlgCat.quotient H ((FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) I)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H I).hom (CommHopfAlgCat.mkQuotient_surjective _ _))) := by
  have := (smoothCommHopfAlgProperty_iff _).mp
    (smooth_connected_unipotent_comapOfSurjective_unipotentRadicalDefiningIdeal I).1
  exact isReduced_of_smooth k _

variable [IsAlgClosed k]

/-- The unipotent radical of the centralizer of a cocharacter of `T` lies in every Borel subgroup that contains `T`. -/
private theorem le_comapOfSurjective_unipotentRadicalDefiningIdeal [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B) (hBT : B ≤ T.definingIdeal) :
    B ≤ (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k H) (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)))).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H _).hom (CommHopfAlgCat.mkQuotient_surjective _ _) := by
  have : IsReduced H := isReduced_of_smooth k H
  let l := T.coordinateMap.hom.cocharacter ψ
  let L := CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)
  let q : H →ₐc[k] L := (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal l)).hom
  let U : HopfIdeal k L := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.of k L)
  have hU := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.of k L)
  -- The Borel subgroup `B` is the stabilizer of a line `[m]` with a closed orbit.
  obtain ⟨M, _, _, _, _, m, hm, -, hclosed, hstab⟩ :=
    exists_isClosed_range_projectiveOrbitMap_forall_mem_iff_of_isBorelOverAlgClosed hB
  -- Since `T` lies in `B`, the vector `m` has a weight for the cocharacter.
  obtain ⟨n, hn⟩ := exists_mem_cocharacterWeightSpace_of_forall_pointsHom (l := l) hm.ne_zero fun t ↦ by
    have h := (hstab _).mp (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hBT _
      (pointsHom_cocharacter_mem_quotientPointsSubgroup T ψ t))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self _)
    exact ⟨c, hc.symm⟩
  -- So the orbit of `[m]` under the centralizer `L` is closed, and the unipotent radical `U` of `L` fixes a line
  -- `[g • m]` in it.
  have hLclosed := isClosed_range_projectiveOrbitMap_leviDefiningHopfIdeal l hm hn hclosed
  let _ : Comodule k L M := Corestrict q.toCoalgHom
  obtain ⟨g, hg⟩ := exists_forall_mem_span_basePointsRepresentation_eq (H := L) (B := U)
    (.mk ((smoothCommHopfAlgProperty_iff _).mpr hU.smooth) hU.geometricallyConnected
      ((geometricallyUnipotentPointsCommHopfAlgProperty_iff ..).mpr
        ((smoothUnipotentCommHopfAlgProperty_iff ..).mp hU.smoothUnipotent).2).geometricallySolvable) hm hLclosed
  -- Since `U` is normal in `L`, it fixes `[m]`, that is, `U` lies in `B`.
  have := isReduced_comapOfSurjective_unipotentRadicalDefiningIdeal (leviDefiningHopfIdeal l)
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := k) fun x hx ↦ (hstab x).mpr ?_
  obtain ⟨u, hu, rfl⟩ := (q.quotientPointsSubgroup_comapOfSurjective_eq_map _ U (CommAlgCat.of k k)).le hx
  have := CommHopfAlgCat.quotientPointsSubgroup_normal L U hU.isNormal (CommAlgCat.of k k)
  have h := congrArg (Submodule.map (basePointsRepresentation (H := L) M g⁻¹)) (hg _ (this.conj_mem u hu g))
  rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton, Representation.inv_self_apply,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    show g⁻¹ * (g * u * g⁻¹) * g = u by group] at h
  rwa [← basePointsRepresentation_corestrict q u]

/-- Over an algebraically closed field, the centralizer of a cocharacter of a maximal torus of a connected reductive
group is connected reductive. -/
theorem reductive_quotient_leviDefiningHopfIdeal_cocharacter_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) := by
  have : Algebra.Smooth k H := hH.smooth
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  let l := T.coordinateMap.hom.cocharacter ψ
  let I := leviDefiningHopfIdeal l
  refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp <| BialgHom.smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of k H) l,
    l.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal, ?_⟩
  -- The unipotent radical of the centralizer lies in all Borel subgroups that contain `T`, so it is trivial.
  obtain ⟨hJs, hJc, hJ⟩ := smooth_connected_unipotent_comapOfSurjective_unipotentRadicalDefiningIdeal I
  have h := eq_augmentation_of_forall_isBorelOverAlgClosed_le_definingIdeal hH T hJs hJc hJ
    fun B hB hBT ↦ le_comapOfSurjective_unipotentRadicalDefiningIdeal T ψ hB hBT
  rwa [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ (CommHopfAlgCat.mkQuotient_surjective H I),
    HopfIdeal.comapOfSurjective_augmentation]

end Functoriality
