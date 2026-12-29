/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Levi.SemiInvariant
import Functoriality.Group.RootSpaces.TorusPoints
import Functoriality.Ported.TauCeti.ProjectiveOrbitTorusCentralizer
import Functoriality.Ported.TauCeti.SplitTorusCocharacter
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Torus
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.StabilizerDimension
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Dimensions of orbits of lines

Let `G` be a reduced affine group of finite type over an algebraically closed field `k`, let `M` be a finite-dimensional
representation of `G`, and let `[m]` be a line in `M`. This file contains two results on the dimension of the orbit of
`[m]`.

## Main results

* `topologicalKrullDim_range_projectiveOrbitMap_eq_ringKrullDim`: if the trivial group is the only smooth connected
  subgroup of `G` that fixes `[m]`, then the orbit has the dimension of `G`. Indeed, the dimension of the orbit and the
  dimension of the stabilizer add up to the dimension of `G`. The hypothesis says that the reduced stabilizer has the
  trivial identity component, so its dimension is zero.
* `add_one_le_card_weylGroup_of_le_topologicalKrullDim`: let `G` be connected and reductive, let the maximal torus `T`
  fix `[m]`, and let the orbit of `[m]` be closed of dimension at least `d`. Then the Weyl group of `T` has at least
  `d + 1` elements. Indeed, a torus has at least `d + 1` fixed points on a closed subset of dimension `d` of a
  projective space that it stabilizes. And the fixed points of `T` in the orbit of `[m]` are the translates of `[m]` by
  the normalizer of `T`. As `T` fixes `[m]`, such a translate depends only on the element of the Weyl group.

If `[m]` has a Borel subgroup as its stabilizer, then the second result says that the flag variety has dimension at most
`|W| - 1`, where `W` is the Weyl group. For a group of semisimple rank one this bound is one.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 20.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§10 and 13.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Comodule WithConv

namespace Functoriality

universe u

variable {k M : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [AddCommGroup M]
  [Module k M] [Comodule k H M] [Module.Finite k M]

/-- Let `G` be a reduced affine group over an algebraically closed field. If the trivial group is the only smooth
connected subgroup of `G` that fixes the line `[m]`, then the orbit of `[m]` has the dimension of `G`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_eq_ringKrullDim [IsReduced H] {m : M}
    (hm : Module.IsUnimodular k m)
    (h : ∀ V : HopfIdeal k H, smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H V) →
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H V) →
      (∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup H V (CommAlgCat.of k k),
        k ∙ basePointsRepresentation M g m = k ∙ m) → V = HopfIdeal.augmentation k H) :
    topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm)) = ringKrullDim H := by
  -- Let `D` be the reduced stabilizer of the line.
  let Γ := CommHopfAlgCat.quotientPointsSubgroup H ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k)
  let D : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k H) := HopfIdeal.vanishingIdeal Γ
  have hΓ (g : WithConv (H →ₐ[k] k)) : g ∈ Γ ↔ k ∙ basePointsRepresentation M g m = k ∙ m := by
    refine ((k ∙ m).mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff g).trans ?_
    rw [Submodule.map_span, Set.image_singleton]
  have hD : CommHopfAlgCat.quotientPointsSubgroup H D (CommAlgCat.of k k) = Γ :=
    le_antisymm (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H ((HopfIdeal.le_vanishingIdeal_iff _ _).mpr le_rfl) _)
      (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ)
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) D) :=
    HopfIdeal.isReduced_quotient_vanishingIdeal Γ
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) D) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  -- Its identity component is trivial, so it has dimension zero.
  have hV : D.identityComponent = HopfIdeal.augmentation k H :=
    h _ ((smoothCommHopfAlgProperty_iff _).mpr D.smooth_identityComponent) D.geometricallyConnected_identityComponent
      fun g hg ↦ (hΓ g).mp (hD.le (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H D.le_identityComponent _ hg))
  have hdim : ringKrullDim (H ⧸ D.toIdeal) = 0 := by
    refine (HopfIdeal.ringKrullDim_quotient_identityComponent_of_smooth D).symm.trans ?_
    let e := HopfIdeal.quotientAugmentationIso (FiniteTypeCommHopfAlgCat.of k H)
    rw [hV]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
      (ConcreteCategory.bijective_of_isIso e.hom))).trans (ringKrullDim_eq_zero_of_field k)
  have hdim' := topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_eq m hm D fun a ↦ by
    rw [← Bialgebra.ofConv_one_eq_counitAlgHom, projectiveOrbitMap_kernelPoint_eq_iff_span_eq, map_one,
      one_apply_eq_self, ← hΓ, ← hD]
    rfl
  rwa [hdim, add_zero] at hdim'

variable {r : ℕ}

/-- A nonzero vector that spans a line stable under the torus is a weight vector for the torus. -/
private theorem exists_mem_weightSpace_of_forall_span_eq (T : SplitMaximalTorus k H r) {v : M} (hv₀ : v ≠ 0)
    (hv : ∀ t ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k),
      k ∙ basePointsRepresentation M t v = k ∙ v) :
    ∃ χ, v ∈ DiagonalizableGroup.weightSpace M T.coordinateMap.hom.toCoalgHom χ := by
  obtain ⟨ψ, hψ⟩ := exists_injOn_pairing
    (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot M T.coordinateMap.hom.toCoalgHom)
  obtain ⟨n, hn⟩ := exists_mem_cocharacterWeightSpace_of_forall_pointsHom
    (l := T.coordinateMap.hom.cocharacter ψ) hv₀ fun t ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hv _ (pointsHom_cocharacter_mem_quotientPointsSubgroup T ψ t) ▸ Submodule.mem_span_singleton_self _)
      exact ⟨c, hc.symm⟩
  obtain ⟨χ, -, hχ⟩ := exists_mem_weightSpace_of_mem_cocharacterWeightSpace hψ hn hv₀
  exact ⟨χ, hχ⟩

/-- Let the maximal torus `T` of a connected reductive group over an algebraically closed field fix the line `[m]`, and
let the orbit of `[m]` be closed of dimension at least `d`. Then the Weyl group of `T` has at least `d + 1` elements. -/
theorem add_one_le_card_weylGroup_of_le_topologicalKrullDim
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r) {m : M}
    (hm : Module.IsUnimodular k m) (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)))
    (hT : ∀ t ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k),
      k ∙ basePointsRepresentation M t m = k ∙ m) {d : ℕ}
    (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm))) :
    (d : ℕ∞) + 1 ≤ ENat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  let X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)
  let π : H →ₐc[k] MonoidAlgebra k X := T.coordinateMap.hom
  let W := BialgHom.weylGroup π T.surjective
  let Z := Set.range (projectiveOrbitMap (H := H) m hm)
  let ρ := basePointsRepresentation (R := k) (H := H) M
  have hTmax : HopfIdeal.IsMaximalTorus k H (HopfIdeal.kerOfSurjective π T.surjective) :=
    T.definingIdeal_eq_kerOfSurjective ▸ T.isMaximalTorus_definingIdeal
  let _ : Comodule k (MonoidAlgebra k X) M := Corestrict π.toCoalgHom
  -- The orbit has at least `d + 1` closed points that are fixed by `T`.
  refine (hclosed.add_one_le_encard_fixed_of_le_topologicalKrullDim (X := X) (fun g ↦ ?_) d hd).trans ?_
  · rw [BialgHom.projectivePointTranslation_corestrict]
    exact Set.mapsTo_iff_image_subset.mpr
      (image_projectivePointTranslation_range_projectiveOrbitMap (BialgHom.mapDomain π g) m hm).subset
  -- For every element `w` of the Weyl group choose a point `n w` that represents it.
  choose n hn using fun w : W ↦ (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq π T.surjective).mp w.2
  have hsub : {x ∈ Z | x ∈ closedPoints _ ∧ ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x} ⊆ Set.range fun w : W ↦
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (n w : WithConv (H →ₐ[k] k)).ofConv) := by
    rintro _ ⟨hxZ, hxc, hx⟩
    obtain ⟨g, rfl⟩ := (range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints m hm).ge ⟨hxZ, hxc⟩
    -- A fixed point is the line of a weight vector `g • m`, so it is a translate of `[m]` by the normalizer of `T`.
    have hg : ∀ t ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k),
        k ∙ ρ t (ρ g m) = k ∙ ρ g m := by
      intro t ht
      obtain ⟨t, rfl⟩ := exists_mapDomain_eq_of_mem_quotientPointsSubgroup_definingIdeal T ht
      have h := hx t
      rwa [BialgHom.projectivePointTranslation_corestrict, projectivePointTranslation_projectiveOrbitMap_kernelPoint,
        projectiveOrbitMap_kernelPoint_eq_iff_span_eq, map_mul, mul_apply_eq_comp] at h
    obtain ⟨χ₁, h₁⟩ := exists_mem_weightSpace_of_forall_span_eq T hm.ne_zero hT
    obtain ⟨χ₂, h₂⟩ := exists_mem_weightSpace_of_forall_span_eq T
      ((isUnimodular_basePointsRepresentation_iff g m).mpr hm).ne_zero hg
    obtain ⟨ν, hν⟩ := exists_normalizerPoints_span_eq (H := FiniteTypeCommHopfAlgCat.of k H) (g₁ := 1) T.surjective
      hTmax (by rwa [map_one, one_apply_eq_self]) h₂
    rw [map_one, one_apply_eq_self] at hν
    -- Points of the normalizer with the same action on the characters differ by a point of `T`, which fixes `[m]`.
    let w : W := ⟨BialgHom.normalizerCharacterHom π T.surjective ν,
      (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq π T.surjective).mpr ⟨ν, rfl⟩⟩
    refine ⟨w, (projectiveOrbitMap_kernelPoint_eq_iff_span_eq m hm m hm _ g).mpr ?_⟩
    have h := hT _ ((normalizerCharacterHom_eq_one_iff_mem_quotientPointsSubgroup_definingIdeal hH T (ν⁻¹ * n w)).mp
      (by rw [map_mul, map_inv, hn w, inv_mul_cancel]))
    have h' := congrArg (Submodule.map (ρ ν)) h
    rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton, ← mul_apply_eq_comp,
      ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at h'
    exact h'.trans hν
  exact (Set.encard_le_encard hsub).trans (by
    rw [← Set.image_univ, ← Set.encard_univ]
    exact Set.encard_image_le _ _)

end Functoriality
