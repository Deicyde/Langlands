/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Center
public import Functoriality.Dual.PinnedHom
public import Functoriality.Examples.GeneralLinear
public import Functoriality.Examples.ZExtension
public import Functoriality.Group.ZExtension.AbsoluteRootData
public import Functoriality.Group.ZExtension.Basic
public import Functoriality.Group.ZExtension.Split
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Basic
import Functoriality.Group.ZExtension.InducedTorus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple

/-!
# The projection from the general linear group to the projective linear group

This file tests the definitions for groups in `Functoriality/Group/ZExtension/Basic.lean` with the homomorphism
`GL_{r+1} → PGL_{r+1}` over a field `F` of any characteristic. TauCeti defines `PGL_n` as the group of automorphisms of
the algebra of `n × n` matrices, and the homomorphism maps a matrix to the conjugation by it.

* `hasSimplyConnectedDerivedGroup_generalLinear`: the derived group of `GL_n` is simply connected.
* `isZExtension_generalLinear`: the homomorphism `GL_{r+1} → PGL_{r+1}` is a z-extension.
* `not_hasSimplyConnectedDerivedGroup_projectiveGeneralLinear`: the derived group of `PGL_{r+1}` is not simply connected
  if `r ≥ 1`. In particular the identity of `PGL_{r+1}` is not a z-extension
  (`not_isZExtension_id_projectiveGeneralLinear`).
* `isInducedRootHom_projectiveRootHom`: the morphism of root data that is induced by `GL_{r+1} → PGL_{r+1}` is
  `projectiveRootHom r`, the explicit morphism in `Functoriality/Examples/ZExtension.lean`.
* `torus_center_dualGroup_generalLinear`, `not_connectedSpace_center_dualGroup_projectiveGeneralLinear`: the centre of
  the dual group of `GL_{r+1}` is a torus, and the centre of the dual group of `PGL_{r+1}` is not connected if `r ≥ 1`.
* `exists_isShortExact_dualGroup_generalLinear`: the dual group of `PGL_{r+1}` is the kernel of a character of the dual
  group of `GL_{r+1}`, which is `(1, …, 1)` on the maximal torus.

The dual groups of `GL_{r+1}` and `PGL_{r+1}` are known to be `GL_{r+1}` and `SL_{r+1}` over `ℂ`. Their centres are `𝔾ₘ`
and `μ_{r+1}`, and the character is the determinant. The results here are for every choice of dual groups in the sense
of `DualGroup`, and the identification with groups of matrices is not used.

The absolute root data are `generalLinearRootData`, from `Functoriality/Examples/GeneralLinear.lean`, and
`projectiveGeneralLinearRootData`. They belong to the diagonal tori and to the root data that TauCeti has for them.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

variable (F : Type) [Field F] (r : ℕ)

/-- **The derived group of the general linear group is simply connected.** -/
theorem hasSimplyConnectedDerivedGroup_generalLinear (n : ℕ) : HasSimplyConnectedDerivedGroup (generalLinear F n) :=
  (hasSimplyConnectedDerivedGroup_iff (generalLinearRootData F n)).2 (isTorsionFree_quotient_corootSpan_generalLinear n)

/-! ### The projection to the projective linear group -/

/-- The algebraic group `PGL_n` over a field `F`, the group of automorphisms of the algebra of `n × n` matrices. This is
the group `TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra n F`, in the same form as `generalLinear F n`. -/
noncomputable abbrev projectiveGeneralLinear (n : ℕ) : FiniteTypeCommHopfAlgCat.{0, 0} F :=
  FiniteTypeCommHopfAlgCat.of F (ProjectiveGeneralLinear.coordinateHopfAlgebra n F)

/-- The homomorphism `GL_{r+1} → PGL_{r+1}` that maps a matrix to the conjugation by it, on coordinate algebras. -/
noncomputable def generalLinearProjection : projectiveGeneralLinear F (r + 1) ⟶ generalLinear F (r + 1) :=
  ObjectProperty.homMk (ProjectiveGeneralLinear.conjugationMap (r + 1) F)

/-- The kernel of `GL_{r+1} → PGL_{r+1}` is central. -/
theorem isCentral_kernelHopfIdeal_generalLinearProjection :
    (CommHopfAlgCat.kernelHopfIdeal (generalLinearProjection F r).hom).IsCentral := by
  have h := ProjectiveGeneralLinear.kernelHopfIdeal_conjugationMap (r + 1) F
  exact h ▸ CommHopfAlgCat.isCentral_centerDefiningIdeal _

/-- The kernel of `GL_{r+1} → PGL_{r+1}` is a split torus: it is the multiplicative group of the scalar matrices. -/
theorem splitTorusCommHopfAlgProperty_kernel_generalLinearProjection :
    splitTorusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient (generalLinear F (r + 1))
      (CommHopfAlgCat.kernelHopfIdeal (generalLinearProjection F r).hom)) := by
  have h := ProjectiveGeneralLinear.kernelHopfIdeal_conjugationMap (r + 1) F
  refine (splitTorusCommHopfAlgProperty F).prop_of_iso (ObjectProperty.isoMk _ ?_)
    (splitTorusCommHopfAlgProperty_laurentPolynomial F)
  exact (GeneralLinear.centerCoordinateLaurentIso (r + 1) r.succ_pos).symm ≪≫ eqToIso (by rw [← h]; rfl)

/-- **The homomorphism `GL_{r+1} → PGL_{r+1}` is a z-extension** over every field. The proof checks the definition for
the groups. By `isZExtension_iff_isRootZExtension` and `isInducedRootHom_projectiveRootHom` the statement also follows
from the one for root data, `isRootZExtension_projectiveRootHom`. -/
theorem isZExtension_generalLinear : IsZExtension (generalLinearProjection F r) where
  faithfullyFlat := ProjectiveGeneralLinear.faithfullyFlat_conjugationMap (r + 1) F
  isCentral := isCentral_kernelHopfIdeal_generalLinearProjection F r
  isInduced := by
    have h := splitTorusCommHopfAlgProperty_kernel_generalLinearProjection F r
    exact ⟨h.torus F _, isInduced_of_split h⟩
  hasSimplyConnectedDerivedGroup := hasSimplyConnectedDerivedGroup_generalLinear F (r + 1)

/-! ### The diagonal tori -/

/-- The map on characters of the projection from `GL_{r+1}` to `PGL_{r+1}` on the weights of the matrix units. -/
private theorem weightMap_projectiveRootHom_diagonalTorusWeight (a : Fin ((r + 1) * (r + 1))) :
    (projectiveRootHom.{0} r).weightMap
        (Finsupp.equivFunOnFinite.symm (ProjectiveGeneralLinear.diagonalTorusWeight r a)) =
      Finsupp.single (.up (finProdFinEquiv.symm a).1) 1 - Finsupp.single (.up (finProdFinEquiv.symm a).2) 1 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [Equiv.symm_apply_apply]
  by_cases hij : i = j
  · have h : Finsupp.equivFunOnFinite.symm
        (ProjectiveGeneralLinear.diagonalTorusWeight.{0} r (finProdFinEquiv (i, j))) = 0 := by
      ext l
      simp [hij]
    rw [h, map_zero, hij, sub_self]
  · have h : Finsupp.equivFunOnFinite.symm
        (ProjectiveGeneralLinear.diagonalTorusWeight.{0} r (finProdFinEquiv (i, j))) =
          (ProjectiveGeneralLinear.diagonalRootDatum r).root ⟨(i, j), hij⟩ := by
      ext l
      simp
    rw [h, RootPairing.Hom.root_weightMap_apply]
    ext l
    simp [Finsupp.single_apply]

/-- The inverse of the generic matrix restricts to the inverse of the diagonal matrix of the coordinate characters. -/
private theorem map_inv_genericMatrix_diagonalTorusCoordinateMap (n : ℕ) :
    ((GeneralLinear.genericMatrix F n)⁻¹).map (GeneralLinear.diagonalTorusCoordinateMap (R := F) (N := n)).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single (Multiplicative.ofAdd (-Finsupp.single (.up i) 1)) 1 := by
  have h := GeneralLinear.map_inv_genericMatrix F n
    (GeneralLinear.diagonalTorusCoordinateMap (R := F) (N := n)).hom.toAlgHom
  have hdiag := GeneralLinear.map_genericMatrix_diagonalTorusCoordinateMap (R := F) (N := n)
  rw [BialgHom.coe_toAlgHom, hdiag] at h
  refine h.trans (Matrix.inv_eq_left_inv ?_)
  simp [Matrix.diagonal_mul_diagonal, ← MonoidAlgebra.one_def]

/-- **The diagonal tori.** The homomorphism `GL_{r+1} → PGL_{r+1}` maps the diagonal torus of `GL_{r+1}` to the one of
`PGL_{r+1}`, and on the characters it is the map in `projectiveRootHom r`. -/
theorem diagonalTorusCoordinateMap_comp_generalLinearProjection :
    (GeneralLinear.splitMaximalTorus F (r + 1)).coordinateMap.hom.comp (generalLinearProjection F r).hom.hom =
      (MonoidAlgebra.mapDomainBialgHom F (projectiveRootHom.{0} r).weightMap.toAddMonoidHom.toMultiplicative).comp
        (ProjectiveGeneralLinear.diagonalTorusCoordinateMap r F).hom := by
  rw [GeneralLinear.splitMaximalTorus_coordinateMap]
  -- the coordinate ring of `PGL_{r+1}` is a quotient of the one of `GL_N` with `N = (r + 1) ^ 2`
  let q := CommHopfAlgCat.mkQuotient _ (ProjectiveGeneralLinear.definingHopfIdeal (r + 1) F)
  have h : GeneralLinear.diagonalTorusCoordinateMap.hom.comp
      (q ≫ ProjectiveGeneralLinear.conjugationMap (r + 1) F).hom =
      (MonoidAlgebra.mapDomainBialgHom F (projectiveRootHom.{0} r).weightMap.toAddMonoidHom.toMultiplicative).comp
        (q ≫ ProjectiveGeneralLinear.diagonalTorusCoordinateMap r F).hom := by
    rw [ProjectiveGeneralLinear.mkQuotient_comp_diagonalTorusCoordinateMap]
    refine GeneralLinear.coordinateHopfAlgebra_bialgHom_ext _ _ fun a b ↦ ?_
    have hmatrix := congrArg (fun A ↦ A.map (GeneralLinear.diagonalTorusCoordinateMap (R := F) (N := r + 1)).hom)
      (ProjectiveGeneralLinear.map_genericMatrix_conjugationMap (r + 1) F)
    rw [ProjectiveGeneralLinear.conjugationMatrix_map, GeneralLinear.map_genericMatrix_diagonalTorusCoordinateMap,
      map_inv_genericMatrix_diagonalTorusCoordinateMap] at hmatrix
    have hab := congr($hmatrix a b)
    simp only [Matrix.map_apply, GeneralLinear.genericMatrix_apply] at hab
    rw [BialgHom.comp_apply, BialgHom.comp_apply, GeneralLinear.weightTorusCoordinateMap_X]
    refine hab.trans ?_
    rw [ProjectiveGeneralLinear.conjugationMatrix_apply]
    split_ifs with hij
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, MonoidAlgebra.single_mul_single, mul_one,
        MonoidAlgebra.mapDomainBialgHom_single]
      refine congrArg (MonoidAlgebra.single · 1) ?_
      exact ((congrArg Multiplicative.ofAdd (weightMap_projectiveRootHom_diagonalTorusWeight r a)).trans
        (congrArg Multiplicative.ofAdd (sub_eq_add_neg _ _))).symm
    · rw [map_zero]
      by_cases h₁ : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have h₂ : (finProdFinEquiv.symm b).2 ≠ (finProdFinEquiv.symm a).2 := fun h₂ ↦
          hij (finProdFinEquiv.symm.injective (Prod.ext h₁ h₂.symm))
        rw [Matrix.diagonal_apply_ne _ h₂, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ h₁, zero_mul]
  refine BialgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ _ x
  exact DFunLike.congr_fun h y

/-! ### The projective linear group -/

/-- The map on characters of the projection from `GL_{r+1}` to `PGL_{r+1}` is injective. -/
private theorem weightMap_projectiveRootHom_injective :
    Function.Injective (projectiveRootHom.{0} r).weightMap :=
  (isRootZExtension_projectiveRootHom r Unit).weightMap_injective

/-- The kernel of `GL_{r+1} → PGL_{r+1}` is a torus. -/
private theorem torusCommHopfAlgProperty_kernel_generalLinearProjection :
    torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient (generalLinear F (r + 1))
      (CommHopfAlgCat.kernelHopfIdeal (generalLinearProjection F r).hom)) :=
  (splitTorusCommHopfAlgProperty_kernel_generalLinearProjection F r).torus F _

/-- **The diagonal torus of `PGL_{r+1}`** as a split maximal torus. It is the image of the one of `GL_{r+1}`. -/
noncomputable def projectiveGeneralLinearSplitMaximalTorus :
    SplitMaximalTorus F (ProjectiveGeneralLinear.coordinateHopfAlgebra (r + 1) F) r :=
  splitMaximalTorusImage (p := generalLinearProjection F r) (GeneralLinear.splitMaximalTorus F (r + 1))
    (by exact ProjectiveGeneralLinear.faithfullyFlat_conjugationMap (r + 1) F)
    (by exact torusCommHopfAlgProperty_kernel_generalLinearProjection F r)
    (ProjectiveGeneralLinear.diagonalTorusCoordinateMap r F)
    (ProjectiveGeneralLinear.diagonalTorusCoordinateMap_surjective r F)
    (by exact weightMap_projectiveRootHom_injective r)
    (diagonalTorusCoordinateMap_comp_generalLinearProjection F r)

/-- The coordinates on the diagonal torus of `PGL_{r+1}`. -/
@[simp]
theorem projectiveGeneralLinearSplitMaximalTorus_coordinateMap :
    (projectiveGeneralLinearSplitMaximalTorus F r).coordinateMap =
      ProjectiveGeneralLinear.diagonalTorusCoordinateMap r F := rfl

/-- The roots of `PGL_{r+1}` are the nontrivial weights of the diagonal torus on the Lie algebra. -/
private theorem range_root_eq_nontrivialAdjointWeights_projectiveGeneralLinear :
    Set.range (fun i ↦ Multiplicative.ofAdd ((ProjectiveGeneralLinear.diagonalRootDatum.{0} r).root i)) =
      Derivation.nontrivialAdjointWeights (projectiveGeneralLinearSplitMaximalTorus F r).coordinateMap.hom :=
  range_root_eq_nontrivialAdjointWeights_of_hom (p := generalLinearProjection F r)
    (S := projectiveGeneralLinearSplitMaximalTorus F r) (T := GeneralLinear.splitMaximalTorus F (r + 1))
    (f := projectiveRootHom r) (diagonalTorusCoordinateMap_comp_generalLinearProjection F r)
    (weightMap_projectiveRootHom_injective r) (ProjectiveGeneralLinear.faithfullyFlat_conjugationMap (r + 1) F)
    (isCentral_kernelHopfIdeal_generalLinearProjection F r)
    (torusCommHopfAlgProperty_kernel_generalLinearProjection F r) (by
      rw [GeneralLinear.splitMaximalTorus_coordinateMap]
      exact GeneralLinear.range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)

/-- The reflections of `PGL_{r+1}` are induced by points of `PGL_{r+1}` over `F` that normalize the diagonal torus. -/
private theorem exists_mem_weylGroup_reflection_projectiveGeneralLinear
    (i : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    ∃ w ∈ BialgHom.weylGroup (projectiveGeneralLinearSplitMaximalTorus F r).coordinateMap.hom
      (projectiveGeneralLinearSplitMaximalTorus F r).surjective, ∀ m : ULift.{0} (Fin r) →₀ ℤ,
        w (Multiplicative.ofAdd m) =
          Multiplicative.ofAdd ((ProjectiveGeneralLinear.diagonalRootDatum r).reflection i m) :=
  exists_mem_weylGroup_reflection_of_hom (p := generalLinearProjection F r)
    (S := projectiveGeneralLinearSplitMaximalTorus F r) (T := GeneralLinear.splitMaximalTorus F (r + 1))
    (f := projectiveRootHom r) (diagonalTorusCoordinateMap_comp_generalLinearProjection F r)
    (weightMap_projectiveRootHom_injective r) (exists_mem_weylGroup_reflection_generalLinear F (r + 1) _)

/-- **The absolute root datum of the projective linear group** `PGL_{r+1}` over a field, for the diagonal torus and the
base of the roots `e_i - e_{i+1}`. -/
noncomputable def projectiveGeneralLinearRootData :
    AbsoluteRootData (projectiveGeneralLinear F (r + 1)) (SplitTorus.CoordinateRootIndex (Fin (r + 1)))
      (ULift.{0} (Fin r) →₀ ℤ) (ULift.{0} (Fin r) → ℤ) :=
  AbsoluteRootData.ofSplit
    (by exact ProjectiveGeneralLinear.reductiveCommHopfAlgProperty_coordinateHopfAlgebra (r + 1) F)
    (projectiveGeneralLinearSplitMaximalTorus F r) (ProjectiveGeneralLinear.diagonalRootDatum r)
    (ProjectiveGeneralLinear.diagonalRootBase r)
    (by exact range_root_eq_nontrivialAdjointWeights_projectiveGeneralLinear F r)
    (by exact fun i _ ↦ exists_mem_weylGroup_reflection_projectiveGeneralLinear F r i)

/-- The root datum of `PGL_{r+1}` is the coordinate root datum of TauCeti. -/
theorem projectiveGeneralLinearRootData_rootDatum :
    (projectiveGeneralLinearRootData F r).rootDatum = ProjectiveGeneralLinear.diagonalRootDatum r := rfl

/-- The Galois group acts trivially on the root datum of `PGL_{r+1}`. -/
theorem projectiveGeneralLinearRootData_galoisAction : (projectiveGeneralLinearRootData F r).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- **The induced morphism of root data.** The morphism of root data that is induced by `GL_{r+1} → PGL_{r+1}` is
`projectiveRootHom r`. -/
theorem isInducedRootHom_projectiveRootHom :
    IsInducedRootHom (generalLinearProjection F r) (projectiveGeneralLinearRootData F r)
      (generalLinearRootData F (r + 1)) (projectiveRootHom r) :=
  isInducedRootHom_ofSplit (p := generalLinearProjection F r) (S := projectiveGeneralLinearSplitMaximalTorus F r)
    (diagonalTorusCoordinateMap_comp_generalLinearProjection F r) _ _ _ _ _ _ _ _

/-- The projection from `GL_{r+1}` to `PGL_{r+1}` maps the base to the base: the simple roots of both groups are the
roots `e_i - e_{i+1}`. By `IsInducedRootHom.eq_of_support_eq`, `projectiveRootHom r` is the only induced morphism with
this property. -/
theorem support_base_generalLinearRootData : (generalLinearRootData F (r + 1)).base.support =
    (projectiveGeneralLinearRootData F r).base.support.map (projectiveRootHom r).indexEquiv.toEmbedding := by
  ext p
  have h (i : Fin r) : (projectiveRootHom.{0} r).indexEquiv (SpecialLinear.diagonalSimpleRootIndex r i) =
      GeneralLinear.diagonalSimpleRootIndex r i :=
    Subtype.ext (Prod.ext (by simp) (by simp))
  rw [Finset.mem_map]
  refine (GeneralLinear.mem_diagonalRootBase_support r p).trans ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (ProjectiveGeneralLinear.mem_diagonalRootBase_support r _).2 ⟨i, rfl⟩, h i⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := (ProjectiveGeneralLinear.mem_diagonalRootBase_support r q).1 hq
    exact ⟨i, (h i).symm⟩

/-- **The derived group of the projective linear group** `PGL_{r+1}` **is not simply connected** if `r ≥ 1`. -/
theorem not_hasSimplyConnectedDerivedGroup_projectiveGeneralLinear {r : ℕ} (hr : r ≠ 0) :
    ¬ HasSimplyConnectedDerivedGroup (projectiveGeneralLinear F (r + 1)) := fun h ↦
  not_isTorsionFree_quotient_corootSpan_projectiveGeneralLinear hr
    ((hasSimplyConnectedDerivedGroup_iff (projectiveGeneralLinearRootData F r)).1 h)

/-- The identity of `PGL_{r+1}` is not a z-extension if `r ≥ 1`. -/
theorem not_isZExtension_id_projectiveGeneralLinear {r : ℕ} (hr : r ≠ 0) :
    ¬ IsZExtension (𝟙 (projectiveGeneralLinear F (r + 1))) := fun h ↦
  not_hasSimplyConnectedDerivedGroup_projectiveGeneralLinear F hr h.hasSimplyConnectedDerivedGroup

/-! ### The dual groups -/

section Dual

attribute [local instance] DualGroup.finiteType

variable {F r} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- The centre of the dual group of `GL_{r+1}` is a torus. -/
theorem torus_center_dualGroup_generalLinear
    {D : AbsoluteRootData (generalLinear F (r + 1)) ι X Y} (Gd : DualGroup D) :
    torusCommHopfAlgProperty ℂ (.quotient (.of ℂ Gd.coord) (CommHopfAlgCat.centerDefiningIdeal Gd.coord)) :=
  (isZExtension_generalLinear F r).torus_center Gd

/-- The centre of the dual group of `PGL_{r+1}` is not connected if `r ≥ 1`. -/
theorem not_connectedSpace_center_dualGroup_projectiveGeneralLinear (hr : r ≠ 0)
    {D : AbsoluteRootData (projectiveGeneralLinear F (r + 1)) ι X Y} (Gd : DualGroup D) :
    ¬ ConnectedSpace
      (PrimeSpectrum (CommHopfAlgCat.quotient Gd.coord (CommHopfAlgCat.centerDefiningIdeal Gd.coord))) := fun h ↦
  not_hasSimplyConnectedDerivedGroup_projectiveGeneralLinear F hr (Gd.connectedSpace_center_iff.1 h)

/-- **The determinant.** The dual group of `PGL_{r+1}` is the kernel of a character `π` of the dual group of `GL_{r+1}`.
On the maximal torus of the dual group of `GL_{r+1}`, which has the characters `ℤ ^ (r + 1)`, this character is
`(1, …, 1)`. So it is the determinant if the dual group is the group `GL_{r+1}` over `ℂ` with its diagonal torus. -/
theorem exists_isShortExact_dualGroup_generalLinear (Pd : DualGroup (projectiveGeneralLinearRootData F r))
    (Gd : DualGroup (generalLinearRootData F (r + 1))) :
    ∃ (e : DualGroup.PinnedHom (D := projectiveGeneralLinearRootData F r)
        (D' := generalLinearRootData F (r + 1)) (projectiveRootHom r) Pd Gd)
      (π : CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)) ⟶ Gd.coord),
      (∀ x, Gd.torusRestriction (π.hom x) =
        MonoidAlgebra.mapDomainBialgHom ℂ (zmultiplesHom (ULift.{0} (Fin (r + 1)) → ℤ) 1).toMultiplicative x) ∧
      CommHopfAlgCat.IsShortExact π e.coordHom := by
  let e := DualGroup.pinnedHom (support_base_generalLinearRootData F r) Pd Gd
  refine ⟨e, e.exists_isShortExact (coweightMap_projectiveRootHom_surjective r) (fun m n h ↦ ?_) fun y ↦ ?_⟩
  · simpa using congr($h (.up (Fin.last r)))
  · refine coweightMap_projectiveRootHom_eq_zero_iff.trans ⟨fun h ↦ ⟨y (.up (Fin.last r)), ?_⟩, ?_⟩
    · exact funext fun i ↦ by simp [h i]
    · rintro ⟨n, rfl⟩ i
      simp

end Dual

end Functoriality
