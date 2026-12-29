/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicGL
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived

/-!
# Characters of an algebraic group

A character of the algebraic group `G` over `F` is a homomorphism `χ : G → 𝔾ₘ`, that is, a group-like element of the
coordinate ring of `G`. Its value at a point `g ∈ G(A)` is the unit `GroupLike.characterValue A χ g` of `A`.

* Characters are trivial on the unipotent radical `N` of a parabolic subgroup `P = M N`
  (`ParabolicSubgroup.characterValue_eq_one_of_mem_unipotentPoints`). For the proof, let `λ` be the cocharacter of `P`.
  Then `χ` has the same value at `λ(t) n λ(t)⁻¹` for all `t`, and these elements tend to `1` for `t → 0`.
* The characters of `GL_n` are the powers of the determinant (`exists_eq_determinantGroupLike_zpow`). For the proof, let
  `χ` be a character. The group `SL_n` has no nontrivial characters, by a theorem of TauCeti. So the value of `χ` at an
  invertible matrix depends only on the determinant of the matrix. It remains to look at the matrices
  `diag(u, 1, …, 1)`, and `u ↦ χ(diag(u, 1, …, 1))` is a character of `𝔾ₘ`, that is, a power of `u`.
-/

@[expose] public section

open TauCeti WithConv

namespace Functoriality

/-! ### Characters on the unipotent radicals of parabolic subgroups -/

/-- **Characters of `G` are trivial on `N(A)`**, for every parabolic subgroup `P = M N`. -/
theorem ParabolicSubgroup.characterValue_eq_one_of_mem_unipotentPoints {F : Type} [Field F]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G) {A : Type} [CommRing A] [Algebra F A]
    (χ : GroupLike F G.obj) {n : Points G A} (hn : n ∈ P.unipotentPoints A) : χ.characterValue A n = 1 := by
  obtain ⟨hnP, hlim⟩ := Cocharacter.mem_unipotent_iff.1 hn
  -- the value of `χ` at `λ(t) n λ(t)⁻¹` does not depend on `t`, and it is `1` in the limit `t → 0`
  have h := Cocharacter.limit_apply_eq_coeff_conjugate ⟨n, hnP⟩ (χ : G.obj)
  rw [hlim, BialgHom.conjugate_ofConv_groupLike] at h
  refine Units.ext ?_
  simpa using h.symm

/-! ### Characters of `GL_n` -/

variable {F : Type} [Field F] {n : ℕ} {A : Type} [CommRing A] [Algebra F A]

/-- The value of the character `det` of `GL_n` at a point is the determinant of the matrix. -/
theorem characterValue_determinantGroupLike (g : Points (generalLinear F n) A) :
    (GeneralLinear.determinantGroupLike F n).characterValue A g =
      Matrix.GeneralLinearGroup.det (GeneralLinear.pointsMulEquiv n g) := by
  refine Units.ext ?_
  rw [GroupLike.val_characterValue, Matrix.GeneralLinearGroup.val_det_apply, GeneralLinear.pointsMulEquiv_apply]
  exact GeneralLinear.point_apply_determinantGroupLike F n g

/-- A character of `GL_n` is trivial on the matrices of determinant one. -/
private theorem characterValue_eq_one_of_det_eq_one (χ : GroupLike F (generalLinear F n).obj)
    {g : Points (generalLinear F n) A} (hg : Matrix.GeneralLinearGroup.det (GeneralLinear.pointsMulEquiv n g) = 1) :
    χ.characterValue A g = 1 := by
  have hg' := congrArg Units.val ((characterValue_determinantGroupLike g).trans hg)
  rw [GroupLike.val_characterValue] at hg'
  -- the restriction of `χ` to `SL_n` is trivial, so `χ - 1` lies in the ideal of `SL_n`
  have h : (χ : GeneralLinear.coordinateHopfAlgebra F n) - 1 ∈ (SpecialLinear.definingHopfIdeal F n).toIdeal := by
    have := congrArg GroupLike.val
      (SpecialLinear.groupLike_eq_one F n ((SpecialLinear.coordinateMap F n).hom.mapGroupLike χ))
    rw [BialgHom.val_mapGroupLike, GroupLike.val_one] at this
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 this
  -- and `g` is a point of `SL_n`
  have h' := (SpecialLinear.definingHopfIdeal_toIdeal_le_ker_iff (R := F) (n := n)
    (g.ofConv : GeneralLinear.coordinateHopfAlgebra F n →+* A)).2 hg' h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h'
  exact Units.ext ((χ.val_characterValue g).trans h')

/-- **The characters of `GL_n` are the powers of the determinant.** -/
theorem exists_eq_determinantGroupLike_zpow (χ : GroupLike F (generalLinear F n).obj) :
    ∃ m : ℤ, χ = GeneralLinear.determinantGroupLike F n ^ m := by
  -- it is enough to compare the values, because a character is its own value at the generic point
  suffices h : ∃ m : ℤ, ∀ (A : Type) [CommRing A] [Algebra F A] (g : Points (generalLinear F n) A),
      χ.characterValue A g = (GeneralLinear.determinantGroupLike F n).characterValue A g ^ m from
    let ⟨m, hm⟩ := h
    ⟨m, GroupLike.val_injective <| by
      have := congrArg Units.val (hm _ (toConv (AlgHom.id F (generalLinear F n).obj)))
      rwa [← GroupLike.characterValue_zpow, GroupLike.val_characterValue, GroupLike.val_characterValue] at this⟩
  obtain _ | n := n
  · exact ⟨0, fun A _ _ g ↦ by rw [zpow_zero, characterValue_eq_one_of_det_eq_one χ (Units.ext Matrix.det_isEmpty)]⟩
  -- the character `u ↦ χ(diag(u, 1, …, 1))` of `𝔾ₘ` is a power
  let l := GeneralLinear.weightCocharacter (R := F) (Pi.single (0 : Fin (n + 1)) 1)
  obtain ⟨m, hm⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.1 (χ.isGroupLikeElem_val.map l)
  refine ⟨m, fun A _ _ g ↦ ?_⟩
  set u := (GeneralLinear.determinantGroupLike F (n + 1)).characterValue A g with hu
  have hχ : χ.characterValue A (Cocharacter.pointsHom A l u) = u ^ m := by
    refine Units.ext ?_
    rw [GroupLike.val_characterValue, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, ← hm]
    simp
  -- and `diag(u, 1, …, 1)⁻¹ * g` has determinant one for `u = det g`
  have h : χ.characterValue A ((Cocharacter.pointsHom A l u)⁻¹ * g) = 1 := by
    refine characterValue_eq_one_of_det_eq_one χ ?_
    rw [map_mul, map_mul, map_inv, map_inv, ← characterValue_determinantGroupLike g, ← hu, inv_mul_eq_one,
      GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter]
    refine Units.ext ?_
    simp [Pi.single_apply, apply_ite]
  rw [map_mul, map_inv, hχ, inv_mul_eq_one] at h
  exact h.symm

end Functoriality
