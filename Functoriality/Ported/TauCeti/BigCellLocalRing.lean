/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Rational translates of the dynamic big cell cover the points over a local ring

Let `λ` be a cocharacter of a smooth affine group `G` over a field `k`. Its big cell is the image of the open immersion
`U(λ) × P(-λ) → G`. If the rational points `G(k)` are Zariski dense in `G`, the translates `g U(λ) P(-λ)` with
`g ∈ G(k)` cover `G`, and even its points over every local `k`-algebra `A`:

`G(A) = G(k) U(λ)(A) P(-λ)(A)`

(`exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot`). It is enough to use the elements `g` of a fixed Zariski dense
subgroup of `G(k)`. The proof moves the closed point of `Spec A` into the cell by a rational translation. As `A` is
local, the whole translated point then factors through the cell.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`58c8fb57844d6e72b242340b412a83c4f991e3bb`, files `TauCeti/Algebra/AlgebraicGroup/Dynamic/BigCell/LocalRing.lean` and,
for `eq_zero_of_forall_mapValue_mul_apply_eq_zero`,
`TauCeti/Algebra/AlgebraicGroup/HopfIdeal/Points/Vanishing.lean`. Those versions are newer than the version of TauCeti
that this project uses. The proofs are the original ones, except for two private lemmas: the first, on the principal
open subsets in the image of an open immersion, and the second, on the two factors of a point of the big cell, replace
results that are new as well. This file can be deleted when the project moves to a version of TauCeti with
`BialgHom.exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot`.

## Main results

* `eq_zero_of_forall_mapValue_mul_apply_eq_zero`: a function vanishing at all the translates of a point by the elements
  of a Zariski dense subgroup of `G(k)` is zero.
* `exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot`: the decomposition `G(A) = G(k) U(λ)(A) P(-λ)(A)`.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Cocharacter TensorProduct WithConv

universe u v

namespace Functoriality

/-- **Rational translates over an arbitrary value algebra.** Let `S` be a Zariski dense subgroup of `G(k)` and `x` a
point of `G` with values in a nonzero `k`-algebra `A`. A function on `G` that vanishes at all the translates `g x` with
`g ∈ S` is zero. -/
theorem eq_zero_of_forall_mapValue_mul_apply_eq_zero {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {S : Subgroup (WithConv (H →ₐ[k] k))} (hS : HopfIdeal.vanishingIdeal S = ⊥) {A : Type*} [CommRing A] [Nontrivial A]
    [Algebra k A] (x : WithConv (H →ₐ[k] A)) {f : H}
    (hf : ∀ g ∈ S, (AlgHom.mapValue (Algebra.ofId k A) g * x).ofConv f = 0) : f = 0 := by
  -- Let `i` be the generic point of `G` over `H ⊗ A`. First, `f` vanishes at its translate `i x`.
  let i : WithConv (H →ₐ[k] H ⊗[k] A) := toConv Algebra.TensorProduct.includeLeft
  let r : A →ₐ[k] H ⊗[k] A := Algebra.TensorProduct.includeRight
  have hix : (i * AlgHom.mapValue r x).ofConv f = 0 := by
    refine tensor_eq_zero_of_forall_rTensor_eq_zero (fun g : S ↦ g.val.ofConv.toLinearMap)
      (fun h hh ↦ by rwa [← HopfIdeal.mem_bot (R := k), ← hS, HopfIdeal.mem_vanishingIdeal]) _ fun g ↦ ?_
    let e : H ⊗[k] A →ₐ[k] A := Algebra.TensorProduct.productMap ((Algebra.ofId k A).comp g.val.ofConv) (AlgHom.id k A)
    have he : AlgHom.mapValue e (i * AlgHom.mapValue r x) = AlgHom.mapValue (Algebra.ofId k A) g.val * x := by
      rw [map_mul]
      congr 1 <;> ext h <;> simp [e, i, r]
    have hl : (TensorProduct.lid k A).toLinearMap ∘ₗ g.val.ofConv.toLinearMap.rTensor A = e.toLinearMap := by
      ext h a
      simp [e, Algebra.smul_def]
    refine (TensorProduct.lid k A).injective ((DFunLike.congr_fun hl _).trans ?_)
    rw [map_zero, ← hf g g.property, ← he]
    simp
  -- Translation by `x⁻¹` is an endomorphism of `H ⊗ A` carrying `i x` to `i`.
  let Φ : H ⊗[k] A →ₐ[k] H ⊗[k] A :=
    Algebra.TensorProduct.lift (i * (AlgHom.mapValue r x)⁻¹).ofConv r fun _ _ ↦ Commute.all _ _
  have hi : AlgHom.mapValue Φ i = i * (AlgHom.mapValue r x)⁻¹ := by
    ext h
    simp [i, Φ]
  have hr : AlgHom.mapValue Φ (AlgHom.mapValue r x) = AlgHom.mapValue r x := by
    ext h
    simp [r, Φ]
  have hi0 : i.ofConv f = 0 := by
    have h : AlgHom.mapValue Φ (i * AlgHom.mapValue r x) = i := by
      rw [map_mul, hi, hr, inv_mul_cancel_right]
    rw [← h, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hix, map_zero]
  exact Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k A).injective (hi0.trans (map_zero _).symm)

/-- The image of an open immersion of affine schemes `Spec C → Spec H` with `C ≠ 0` contains a principal open subset
`f ≠ 0`: the localization `H → H_f` factors through `C`. -/
private theorem exists_comp_eq_algebraMap_away_of_isOpenImmersion {H C : Type u} [CommRing H] [CommRing C]
    [Nontrivial C] (φ : H →+* C) [hφ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] :
    ∃ f : H, f ≠ 0 ∧ ∃ ψ : C →+* Localization.Away f, ψ.comp φ = algebraMap H (Localization.Away f) := by
  set j := Spec.map (CommRingCat.ofHom φ) with hj
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum C) := inferInstance
  obtain ⟨_, ⟨f, rfl⟩, hP, hsub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := H)).exists_subset_of_mem_open
    (show j P ∈ Set.range j from ⟨P, rfl⟩) j.isOpenEmbedding.isOpen_range
  refine ⟨f, fun hf ↦ ?_, ?_⟩
  · subst hf
    simp at hP
    exact hP
  set g := Spec.map (CommRingCat.ofHom (algebraMap H (Localization.Away f))) with hg
  have hrange : Set.range g ⊆ Set.range j :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le.trans hsub
  obtain ⟨z, hz⟩ := Spec.map_surjective (IsOpenImmersion.lift j g hrange)
  have h : Spec.map (CommRingCat.ofHom φ ≫ z) = g := by
    rw [Spec.map_comp, hz, ← hj, IsOpenImmersion.lift_fac]
  exact ⟨z.hom, congrArg CommRingCat.Hom.hom (Spec.map_injective h)⟩

/-- A point of `G` that factors through the big cell is a product `u q` with `u ∈ U(λ)` and `q ∈ P(-λ)`. -/
private theorem exists_mul_eq_toConv_comp_bigCellCoordinateMap {R H : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) {A : Type v} [CommRing A] [Algebra R A]
    (d : (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[R]
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal) →ₐ[R] A) :
    ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter, u * q = toConv (d.comp l.bigCellCoordinateMap) := by
  refine ⟨_, ?_, _, ?_, (l.toConv_comp_bigCellCoordinateMap d).symm⟩
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := CommAlgCat.of R A) l,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro c hc
    change d (Ideal.Quotient.mk _ c ⊗ₜ 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc), zero_tmul, map_zero]
  · rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := CommAlgCat.of R A) l.oppositeCocharacter,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro c hc
    change d (1 ⊗ₜ Ideal.Quotient.mk _ c) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc), tmul_zero, map_zero]

/-- **Rational translates of the big cell cover the points over a local ring.** Let `λ` be a cocharacter of a smooth
affine group `G` over a field `k`, and `S` a Zariski dense subgroup of `G(k)`. Over a local `k`-algebra `A`, every point
of `G` is a product `g u q` with `g ∈ S`, `u ∈ U(λ)(A)` and `q ∈ P(-λ)(A)`. -/
theorem exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) {S : Subgroup (WithConv (H →ₐ[k] k))}
    (hS : HopfIdeal.vanishingIdeal S = ⊥) {A : Type v} [CommRing A] [IsLocalRing A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) :
    ∃ g ∈ S, ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter,
      AlgHom.mapValue (Algebra.ofId k A) g * u * q = x := by
  let C := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  -- The cell contains a nonempty principal open subset `f ≠ 0` of `G`.
  have := l.isOpenImmersion_specMap_bigCellCoordinateMap
  have : Nontrivial C := Bialgebra.nontrivial k
  obtain ⟨f, hf, ψ, hψ⟩ := exists_comp_eq_algebraMap_away_of_isOpenImmersion l.bigCellCoordinateMap.toRingHom
  -- A rational translate of `x` maps the closed point of `Spec A` into this open subset.
  obtain ⟨g, hg, hgf⟩ : ∃ g ∈ S, (AlgHom.mapValue (Algebra.ofId k A) g * x).ofConv f ∉ IsLocalRing.maximalIdeal A := by
    by_contra! h
    refine hf (eq_zero_of_forall_mapValue_mul_apply_eq_zero hS
      (AlgHom.mapValue (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) x) fun g hg ↦ ?_)
    rw [← AlgHom.mapValue_mapValue_ofId (IsScalarTower.toAlgHom k A _), ← map_mul]
    simpa using h g hg
  -- Hence the translate is a point `d` of the cell.
  let y := AlgHom.mapValue (Algebra.ofId k A) g * x
  let c : Localization.Away f →+* A := IsLocalization.Away.lift f (g := y.ofConv.toRingHom) (by simpa [y] using hgf)
  have hc : (c.comp ψ).comp l.bigCellCoordinateMap.toRingHom = y.ofConv.toRingHom := by
    rw [RingHom.comp_assoc, hψ, IsLocalization.Away.lift_comp]
  let d : C →ₐ[k] A := { c.comp ψ with
    commutes' r := by
      have h := DFunLike.congr_fun hc (algebraMap k H r)
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h
      exact h.trans (y.ofConv.commutes r) }
  have hd : y = toConv (d.comp l.bigCellCoordinateMap) :=
    WithConv.ext (AlgHom.ext fun h ↦ (DFunLike.congr_fun hc h).symm)
  obtain ⟨u, hu, q, hq, huq⟩ := exists_mul_eq_toConv_comp_bigCellCoordinateMap l d
  refine ⟨g⁻¹, inv_mem hg, u, hu, q, hq, ?_⟩
  rw [mul_assoc, huq, ← hd, map_inv, inv_mul_cancel_left]

end Functoriality
