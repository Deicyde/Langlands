/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Reductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Parabolic subgroups of `GL_n`

This file works out the definitions of `Functoriality.Group.Parabolic` for the group `GL_n` over a field `F`, in every
characteristic.

A family of integers `w : Fin n → ℤ`, the weights, gives the cocharacter that maps `t` to the diagonal matrix with the
entries `t ^ w i`, and so the parabolic subgroup `ofWeight F w`. In terms of matrices `x` with entries in an
`F`-algebra:

* `P` is given by `x i j = 0` for `w i < w j`. If the weights decrease, these are block upper triangular matrices, with
  one block for each value of `w`.
* `M` is given by `x i j = 0` for `w i ≠ w j`; these are the block diagonal matrices.
* `N` consists of the elements of `P` with identity matrices as diagonal blocks.
* The projection `P → M` keeps the diagonal blocks and replaces the other entries by `0`.

Every parabolic subgroup is conjugate to one of these by a point of `GL_n(F)` (`exists_eq_smul_ofWeight`). So for `GL_n`
the definition by cocharacters agrees with the usual notions:

* Every `P` is parabolic in the sense of `TauCeti.HopfIdeal.IsParabolicOver`
  (`isParabolicOver_ideal_generalLinear`), the group `M` is reductive (`reductive_levi_generalLinear`), and `N` is the
  unipotent radical of `P` (`unipotentRadical_ideal_generalLinear`).
* Over any field, the subgroups `P` are exactly the reduced closed subgroups that contain a conjugate, by a point of
  `GL_n(F)`, of the group of upper triangular matrices (`exists_ideal_eq_iff_generalLinear`).
* Over an algebraically closed field, they are exactly the subgroups that are parabolic in the sense of
  `TauCeti.HopfIdeal.IsParabolicOver` (`isParabolicOver_iff_exists_ideal_eq_generalLinear`).

It is not proved here that a subgroup of `GL_n` that is parabolic in this sense over a field that is not algebraically
closed contains a conjugate of the group of upper triangular matrices by a point of `GL_n(F)`. For Borel subgroups this
is proved in `Functoriality.Examples.GeneralLinearBorelConjugacy`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapter 13.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv

namespace Functoriality

/-- The algebraic group `GL_n` over a field `F`. By `TauCeti.GeneralLinear.pointsMulEquiv` its points with values in an
`F`-algebra `A` are the invertible `n × n` matrices over `A`. This is the object
`TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra`, in a form in which Lean sees that the underlying Hopf algebra
is `TauCeti.GeneralLinear.coordinateHopfAlgebra F n`. -/
noncomputable abbrev generalLinear (F : Type) [Field F] (n : ℕ) : FiniteTypeCommHopfAlgCat.{0, 0} F :=
  FiniteTypeCommHopfAlgCat.of F (GeneralLinear.coordinateHopfAlgebra F n)

namespace ParabolicSubgroup

variable (F : Type) [Field F] {n : ℕ}

/-- The parabolic subgroup of `GL_n` for the cocharacter that maps `t` to the diagonal matrix with the entries
`t ^ w i`. For decreasing weights `w` it is a group of block upper triangular matrices. -/
noncomputable def ofWeight (w : Fin n → ℤ) : ParabolicSubgroup (generalLinear F n) where
  cocharacter := GeneralLinear.weightCocharacter (R := F) w

variable {F} {w : Fin n → ℤ} {A : Type} [CommRing A] [Algebra F A]

/-! ### Matrices -/

/-- The group `P(A)` consists of the invertible matrices whose entry at `(i, j)` vanishes for `w i < w j`. -/
theorem mem_points_ofWeight_iff {x : Points (generalLinear F n) A} :
    x ∈ (ofWeight F w).points A ↔ ∀ i j, w i < w j → (GeneralLinear.pointsMulEquiv n x).val i j = 0 := by
  refine (GeneralLinear.Dynamic.mem_parabolic_weightCocharacter_iff w x).trans ?_
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]

/-- The group `M(A)` consists of the invertible matrices whose entry at `(i, j)` vanishes for `w i ≠ w j`. -/
theorem mem_leviPoints_ofWeight_iff {x : Points (generalLinear F n) A} :
    x ∈ (ofWeight F w).leviPoints A ↔ ∀ i j, w i ≠ w j → (GeneralLinear.pointsMulEquiv n x).val i j = 0 :=
  GeneralLinear.Dynamic.mem_levi_weightCocharacter_iff w x

/-- The group `N(A)` consists of the matrices whose entry at `(i, j)` is that of the identity matrix for `w i ≤ w j`. -/
theorem mem_unipotentPoints_ofWeight_iff {x : Points (generalLinear F n) A} :
    x ∈ (ofWeight F w).unipotentPoints A ↔
      ∀ i j, w i ≤ w j → (GeneralLinear.pointsMulEquiv n x).val i j = (1 : Matrix (Fin n) (Fin n) A) i j := by
  refine (GeneralLinear.Dynamic.mem_unipotent_weightCocharacter_iff w x).trans ?_
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ h i j hij.le⟩⟩
  · obtain hij | hij := hij.lt_or_eq
    · rw [h.1 hij, Matrix.one_apply_ne (fun e ↦ hij.ne (congrArg w e))]
    · exact h.2 i j hij
  · rw [h i j hij.le, Matrix.one_apply_ne (fun e ↦ hij.ne (congrArg w e))]

/-- The projection `P(A) → M(A)` keeps the entries at `(i, j)` with `w i = w j` and replaces the others by `0`. -/
theorem toLevi_ofWeight_apply (p : (ofWeight F w).points A) (i j : Fin n) :
    (GeneralLinear.pointsMulEquiv n ((ofWeight F w).toLevi A p : Points (generalLinear F n) A)).val i j =
      if w i = w j then (GeneralLinear.pointsMulEquiv n (p : Points (generalLinear F n) A)).val i j else 0 := by
  rw [toLevi, Cocharacter.coe_limitToLevi_apply]
  exact GeneralLinear.Dynamic.pointsMulEquiv_limit_weightCocharacter_apply w p.1 p.2 i j

/-! ### All parabolic subgroups of `GL_n` -/

/-- Every parabolic subgroup of `GL_n` is conjugate, by a point of `GL_n(F)`, to one that is given by weights. -/
theorem exists_eq_smul_ofWeight (P : ParabolicSubgroup (generalLinear F n)) :
    ∃ (g : Points (generalLinear F n) F) (w : Fin n → ℤ), P = g • ofWeight F w := by
  obtain ⟨g, w, h⟩ := BialgHom.exists_eq_conjCocharacter_weightCocharacter P.cocharacter
  exact ⟨g, w, ParabolicSubgroup.ext h⟩

/-- The Hopf ideal of `ofWeight F w` is the ideal `weightParabolicDefiningHopfIdeal` of TauCeti, which is generated by
the matrix coordinates at `(i, j)` with `w i < w j`. -/
theorem ideal_ofWeight : (ofWeight F w).ideal = GeneralLinear.weightParabolicDefiningHopfIdeal F w :=
  GeneralLinear.Dynamic.parabolicDefiningHopfIdeal_weightCocharacter (R := F) w

/-- Every parabolic subgroup of `GL_n` given by a cocharacter is parabolic in the sense of
`TauCeti.HopfIdeal.IsParabolicOver`: over the algebraic closure it contains a Borel subgroup. -/
theorem isParabolicOver_ideal_generalLinear (P : ParabolicSubgroup (generalLinear F n)) :
    HopfIdeal.IsParabolicOver F (generalLinear F n).obj P.ideal := by
  obtain ⟨g, w, rfl⟩ := P.exists_eq_smul_ofWeight
  rw [ideal_smul, ideal_ofWeight]
  exact (GeneralLinear.isParabolic_weightParabolicDefiningHopfIdeal F w).isParabolicOver.conjugate g

/-- For every parabolic subgroup of `GL_n` the Levi quotient `M` is reductive. -/
theorem reductive_levi_generalLinear (P : ParabolicSubgroup (generalLinear F n)) :
    reductiveCommHopfAlgProperty F P.levi := by
  obtain ⟨g, w, rfl⟩ := P.exists_eq_smul_ofWeight
  refine (reductiveCommHopfAlgProperty F).prop_of_iso
    (HopfIdeal.quotientConjugationIso (ofWeight F w).leviIdeal _ g (leviIdeal_smul ..)).symm ?_
  have h : (ofWeight F w).leviIdeal = GeneralLinear.weightLeviDefiningHopfIdeal F w :=
    GeneralLinear.Dynamic.leviDefiningHopfIdeal_weightCocharacter (R := F) w
  rw [h]
  exact GeneralLinear.reductiveCommHopfAlgProperty_weightLeviFiniteTypeCoordinateHopfAlgebra F w

/-- For every parabolic subgroup of `GL_n` the group `N` is the unipotent radical of `P`. -/
theorem unipotentRadical_ideal_generalLinear (P : ParabolicSubgroup (generalLinear F n)) :
    P.ideal.unipotentRadical = P.unipotentIdeal :=
  P.unipotentRadical_ideal P.reductive_levi_generalLinear

/-- A closed subgroup of `GL_0` is the whole group. -/
private theorem hopfIdeal_generalLinear_zero_eq_bot (I : HopfIdeal F (generalLinear F 0).obj) : I = ⊥ := by
  refine le_bot_iff.1 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := GeneralLinear.algebraMap_coordinateHopfAlgebra_zero_surjective F x
  have hc : c = 0 := (Bialgebra.counit_algebraMap c).symm.trans (I.counit_eq_zero hx)
  rw [hc, map_zero]
  exact zero_mem _

/-- **The subgroups given by cocharacters of `GL_n` over any field**: these are exactly the reduced closed subgroups
that contain a conjugate, by a point of `GL_n(F)`, of the group of upper triangular matrices. -/
theorem exists_ideal_eq_iff_generalLinear {I : HopfIdeal F (generalLinear F n).obj} :
    (∃ P : ParabolicSubgroup (generalLinear F n), P.ideal = I) ↔
      IsReduced (CommHopfAlgCat.quotient (generalLinear F n).obj I) ∧
        ∃ g : Points (generalLinear F n) F,
          I ≤ (GeneralLinear.UpperTriangular.definingHopfIdeal F n).conjugate g := by
  constructor
  · rintro ⟨P, rfl⟩
    have hP : Algebra.Smooth F (CommHopfAlgCat.quotient (generalLinear F n).obj P.ideal) := P.smooth_group
    refine ⟨isReduced_of_smooth F _, ?_⟩
    obtain ⟨g, w, rfl⟩ := P.exists_eq_smul_ofWeight
    have hw := GeneralLinear.weightParabolicDefiningHopfIdeal_le_conjugate_upperTriangular_definingHopfIdeal F
      (Tuple.antitone_sortDesc w)
    have h := (ideal_smul (ofWeight F w) g).trans (congrArg (HopfIdeal.conjugate · g) ideal_ofWeight)
    exact ⟨_, h.trans_le ((HopfIdeal.conjugate_mono g hw).trans_eq (HopfIdeal.conjugate_mul _ g _).symm)⟩
  · rintro ⟨hI, g, hg⟩
    cases n with
    | zero => exact ⟨⊤, ideal_top.trans (hopfIdeal_generalLinear_zero_eq_bot I).symm⟩
    | succ n =>
      -- The conjugate of the subgroup by `g⁻¹` contains the upper triangular matrices.
      have hle := (HopfIdeal.conjugate_mono g⁻¹ hg).trans_eq (HopfIdeal.conjugate_inv_conjugate _ g)
      have hred : IsReduced (CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra F (n + 1))
          (I.conjugate g⁻¹)) :=
        isReduced_of_injective (I.quotientConjugationEquiv _ g⁻¹ rfl)
          (I.quotientConjugationEquiv _ g⁻¹ rfl).injective
      obtain ⟨w, -, hw⟩ := GeneralLinear.exists_antitone_eq_weightParabolicDefiningHopfIdeal hle
      refine ⟨g • ofWeight F w, ?_⟩
      rw [ideal_smul, ideal_ofWeight, ← hw, HopfIdeal.conjugate_conjugate_inv]

/-- **All parabolic subgroups of `GL_n` over an algebraically closed field are given by cocharacters**, and only
parabolic subgroups are. -/
theorem isParabolicOver_iff_exists_ideal_eq_generalLinear [IsAlgClosed F] {I : HopfIdeal F (generalLinear F n).obj} :
    HopfIdeal.IsParabolicOver F (generalLinear F n).obj I ↔
      ∃ P : ParabolicSubgroup (generalLinear F n), P.ideal = I := by
  refine ⟨fun hI ↦ exists_ideal_eq_iff_generalLinear.2 ?_, ?_⟩
  · have hsmooth := hI.smooth
    refine ⟨isReduced_of_smooth F _, ?_⟩
    obtain ⟨g, hg⟩ := (HopfIdeal.isParabolicOver_iff_isParabolicOverAlgClosed.1 hI).exists_conjugate_le
      (GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal F n)
    exact ⟨g⁻¹, (HopfIdeal.conjugate_inv_conjugate I g).symm.trans_le (HopfIdeal.conjugate_mono g⁻¹ hg)⟩
  · rintro ⟨P, rfl⟩
    exact P.isParabolicOver_ideal_generalLinear

end ParabolicSubgroup

end Functoriality
