/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import Functoriality.Group.RootSpaces.Levi.Points
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Connected.Translation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.AlgebraicGeometry.AugmentationPoint.Dense
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# Rational points and the open cell of a cocharacter

Let `G` be a smooth connected affine group over an algebraically closed field `k`, and let `l` be a cocharacter of `G`.
The products `v z u` with `v` in `U(-l)`, `z` in the centralizer `Z(l)` and `u` in `U(l)` form a dense open subset of
`G`, the open cell of `l`. This file proves two facts about the rational points.

* `exists_eq_unipotent_mul_opposite_mul_levi_mul_unipotent`: every rational point of `G` is a product `u v z u'` with
  `u`, `u'` in `U(l)`, `v` in `U(-l)` and `z` in `Z(l)`. For a point `g` choose a point `q` of the open cell such that
  `q g` is also in the open cell. This is possible because `G` is irreducible. Then write `g = q⁻¹ (q g)`, and move the
  factor of `q` from `Z(l)` to the right.
* `ne_one_and_ne_one_of_conjCocharacter_eq_oppositeCocharacter`: if the point `u v z u'` conjugates `l` to `-l` and
  `U(l)` has a nontrivial rational point, then `u` and `v` are not trivial.

The group does not have to be reductive, and the characteristic is arbitrary.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.2.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}

/-- The open cell of a cocharacter `l` of a smooth group, as an open subscheme `Spec A` that contains the unit and has
only products of points of `U(-l)`, `Z(l)` and `U(l)` as rational points. -/
private theorem exists_openCell [Algebra.FiniteType k H] [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A) (c : H →ₐ[k] A),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom c.toRingHom)) ∧
      (∃ e : A →ₐ[k] k, e.comp c = Bialgebra.counitAlgHom k H) ∧
      ∀ p : A →ₐ[k] k, ∃ v ∈ unipotent k l.oppositeCocharacter, ∃ z ∈ levi k l, ∃ u ∈ unipotent k l,
        toConv (p.comp c) = v * z * u := by
  have hft (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
      [Algebra.FiniteType k B] : Algebra.FiniteType k (A ⊗[k] B) := .trans (S := A) inferInstance inferInstance
  have := hft (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) (H ⧸ (leviDefiningHopfIdeal l).toIdeal)
  refine ⟨l.TripleBigCellRing, inferInstance, inferInstance, hft _ _, l.tripleBigCellCoordinateMap,
    l.isOpenImmersion_specMap_tripleBigCellCoordinateMap, ⟨_, l.counitAlgHom_comp_tripleBigCellCoordinateMap⟩,
    fun p ↦ ⟨_, ?_, _, ?_, _, ?_, l.toConv_comp_tripleBigCellCoordinateMap p⟩⟩
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of k k)]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _

/-- Over an algebraically closed field, all rational points in some nonempty open subset of `G` are products of points
of `U(-l)`, `Z(l)` and `U(l)`. -/
private theorem exists_isOpen_forall_exists_eq_mul_mul [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ U : Set (PrimeSpectrum H), IsOpen U ∧ U.Nonempty ∧
      ∀ g : WithConv (H →ₐ[k] k), AlgHom.kernelPoint g.ofConv ∈ U →
        ∃ v ∈ unipotent k l.oppositeCocharacter, ∃ z ∈ levi k l, ∃ u ∈ unipotent k l, g = v * z * u := by
  obtain ⟨A, _, _, _, c, _, ⟨e, -⟩, h⟩ := exists_openCell l
  refine ⟨Set.range (PrimeSpectrum.comap c.toRingHom),
    (Spec.map (CommRingCat.ofHom c.toRingHom)).isOpenEmbedding.isOpen_range, ⟨_, AlgHom.kernelPoint e, rfl⟩, ?_⟩
  rintro g ⟨P, hP⟩
  have hc : c.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap k H)
    (c.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨p, hp⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker c hc g.ofConv P
    (PrimeSpectrum.ext ((congrArg PrimeSpectrum.asIdeal hP).trans (AlgHom.kernelPoint_asIdeal _)))
  obtain ⟨v, hv, z, hz, u, hu, h⟩ := h p
  exact ⟨v, hv, z, hz, u, hu, (congrArg toConv hp).symm.trans h⟩

/-- **Rational points and the open cell.** Let `l` be a cocharacter of a smooth connected affine group `G` over an
algebraically closed field. Every rational point of `G` is a product `u v z u'` with `u`, `u'` in `U(l)`, `v` in `U(-l)`
and `z` in the centralizer of `l`. -/
theorem exists_eq_unipotent_mul_opposite_mul_levi_mul_unipotent [IsAlgClosed k] [Algebra.FiniteType k H]
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k)
    (g : WithConv (H →ₐ[k] k)) :
    ∃ u ∈ unipotent k l, ∃ v ∈ unipotent k l.oppositeCocharacter, ∃ z ∈ levi k l, ∃ u' ∈ unipotent k l,
      g = u * v * z * u' := by
  obtain ⟨U, hU, hU₀, h⟩ := exists_isOpen_forall_exists_eq_mul_mul l
  have : IrreducibleSpace (PrimeSpectrum H) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace k H
  -- There is a point `q` such that `q` and `q g` lie in the open cell.
  let t : PrimeSpectrum H ≃ₜ PrimeSpectrum H := HopfAlgebra.rightTranslationHomeomorph g
  obtain ⟨q, hq, hqg⟩ := (denseRange_kernelPoint (k := k) (A := H)).exists_mem_open
    (hU.inter (hU.preimage t.continuous))
    (nonempty_preirreducible_inter (X := PrimeSpectrum H) hU (hU.preimage t.continuous) hU₀
      (t.surjective.nonempty_preimage.mpr hU₀))
  replace hqg : AlgHom.kernelPoint (toConv q * g).ofConv ∈ U :=
    HopfAlgebra.rightTranslationHomeomorph_kernelPoint (toConv q) g ▸ hqg
  obtain ⟨v₁, hv₁, z₁, hz₁, u₁, hu₁, h₁⟩ := h (toConv q) hq
  obtain ⟨v₂, hv₂, z₂, hz₂, u₂, hu₂, h₂⟩ := h _ hqg
  -- Then `g = u₁⁻¹ z₁⁻¹ v₁⁻¹ v₂ z₂ u₂`. Conjugation by `z₁⁻¹` preserves `U(-l)`.
  refine ⟨u₁⁻¹, inv_mem hu₁, z₁⁻¹ * (v₁⁻¹ * v₂) * z₁⁻¹⁻¹, conj_mem_unipotent (levi_le_parabolic ?_)
    (mul_mem (inv_mem hv₁) hv₂), z₁⁻¹ * z₂, mul_mem (inv_mem hz₁) hz₂, u₂, hu₂, ?_⟩
  · rw [levi_oppositeCocharacter]
    exact inv_mem hz₁
  · rw [← mul_right_inj (toConv q), h₂, h₁]
    group

/-- Let the point `u v z u'` conjugate the cocharacter `l` to its opposite, where `u`, `u'` lie in `U(l)`, `v` in
`U(-l)` and `z` in the centralizer of `l`. If `U(l)` has a nontrivial rational point, then `u` and `v` are not
trivial. -/
theorem ne_one_and_ne_one_of_conjCocharacter_eq_oppositeCocharacter {l : H →ₐc[k] LaurentPolynomial k}
    {u v z u' : WithConv (H →ₐ[k] k)} (hu : u ∈ unipotent k l) (hv : v ∈ unipotent k l.oppositeCocharacter)
    (hz : z ∈ levi k l) (hu' : u' ∈ unipotent k l)
    (h : l.conjCocharacter (u * v * z * u') = l.oppositeCocharacter) {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ unipotent k l) (hg' : g ≠ 1) : u ≠ 1 ∧ v ≠ 1 := by
  -- Conjugation by the point takes `U(l)` to `U(-l)`, and only the unit lies in both groups.
  have hconj {x : WithConv (H →ₐ[k] k)} (hx : x ∈ unipotent k l) :
      u * v * z * u' * x * (u * v * z * u')⁻¹ ∈ unipotent k l.oppositeCocharacter := by
    have hx' := (l.conj_mem_unipotent_conjCocharacter_iff (u * v * z * u') x).mpr hx
    rwa [h, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at hx'
  have hbot {x : WithConv (H →ₐ[k] k)} (hx : x ∈ unipotent k l) (hx' : x ∈ unipotent k l.oppositeCocharacter) :
      x = 1 :=
    Subgroup.disjoint_def.mp (disjoint_unipotent_parabolic_oppositeCocharacter l) hx (unipotent_le_parabolic hx')
  have hz' : z ∈ parabolic k l.oppositeCocharacter := levi_le_parabolic (levi_oppositeCocharacter (A := k) l ▸ hz)
  refine ⟨?_, ?_⟩
  · -- If `u = 1`, then the group `U(-l)` contains the conjugate of `g` by `v z`, so it contains `g`.
    rintro rfl
    have h₁ := hconj (conj_mem_unipotent (inv_mem (unipotent_le_parabolic hu')) hg)
    refine hg' (hbot hg ?_)
    have h₂ := conj_mem_unipotent (inv_mem (mul_mem (unipotent_le_parabolic hv) hz')) h₁
    convert h₂ using 1
    group
  · -- If `v = 1`, then the point lies in `P(l)`, so it normalizes `U(l)`.
    rintro rfl
    have h₁ := hbot (conj_mem_unipotent (mul_mem (mul_mem (mul_mem (unipotent_le_parabolic hu) (one_mem _))
      (levi_le_parabolic hz)) (unipotent_le_parabolic hu')) hg) (hconj hg)
    exact hg' (conj_eq_one_iff.mp h₁)

end Functoriality
