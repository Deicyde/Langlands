/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
public import Functoriality.Dual.PinnedIso
public import Functoriality.Group.CentralCocharacter
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import Functoriality.ChoiceOfDualGroups
import Functoriality.Local.ChangeOfFrobenius
import Functoriality.Weil.Density

/-!
# Characters of the dual group

Let `Gd` be a dual group of a connected reductive group `G` with absolute root datum `D`. The characters `Ĝ → 𝔾ₘ` of the
dual group are the group-like elements of its coordinate ring. This file relates them to the centre of `G`: a character
of `Ĝ` that is invariant under the Weil group gives a central cocharacter of `G` over `F`.

* `Gd.coweight χ` is the restriction of the character `χ` to the maximal torus `T̂`. The characters of `T̂` are the
  cocharacters of the torus of `G`, so this is an element of `Y`.
* `DualGroup.toLinearMap_root_coweight`: it is orthogonal to all roots of `G`, because `χ` does not change under
  conjugation, and the reflections in the simple coroots are conjugations in `Ĝ`.
* `Gd.invariantCharacters k` is the group of the characters of `Ĝ` that are invariant under the Weil group. They extend
  to characters of the L-group that are trivial on the Weil group (`Gd.extendCharacter χ`).
* `Gd.centralCoweight χ`: for an invariant character `χ`, the cocharacter `Gd.coweight χ` is fixed by the Galois group,
  because the image of the Weil group is dense in it. So it is a central coweight, and
  `centralCocharacter (Gd.centralCoweight χ)` is a central cocharacter `𝔾ₘ → G` over `F`.

An L-homomorphism `r` from the L-group of `G` to the one of `H` pulls back the characters of the L-group of `H`. If `χ`
is an invariant character of `Ĥ`, then `χ ∘ r` is the product of an invariant character of `Ĝ` (`r.comapCharacter χ`)
and of a character of the Weil group (`r.comapWeilCharacter χ`), see `LHom.extendCharacter_apply`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

namespace DualGroup

variable (Gd : DualGroup D)

section Coweight

/-- The restriction of a character of the dual group to the maximal torus `T̂`, as an element of the lattice `Y` of the
characters of `T̂`. -/
noncomputable def coweight : GroupLike ℂ Gd.coord →* Multiplicative Y :=
  (TauCeti.MonoidAlgebra.groupLikeEquiv ℂ).toMonoidHom.comp Gd.torusRestriction.mapGroupLike

/-- The restriction of the character `χ` to the maximal torus is the character `Gd.coweight χ`. -/
theorem torusRestriction_groupLike (χ : GroupLike ℂ Gd.coord) :
    Gd.torusRestriction χ.val = MonoidAlgebra.single (Gd.coweight χ) 1 :=
  (BialgHom.val_mapGroupLike ..).symm.trans ((TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff ℂ _ _).mp rfl)

/-- The value of the character `χ` at the point `τ` of the maximal torus. -/
theorem characterValue_torusPoint (χ : GroupLike ℂ Gd.coord) (τ : Multiplicative Y →* ℂˣ) :
    χ.characterValue ℂ (Gd.torusPoint τ) = τ (Gd.coweight χ) := by
  ext
  rw [GroupLike.val_characterValue, Gd.torusPoint_apply, Gd.torusRestriction_groupLike,
    DiagonalizableGroup.point_single_one]

/-- A character does not change under conjugation. -/
private theorem pointConjugationAlgHom_groupLike {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (g : WithConv (A →ₐ[ℂ] ℂ)) (χ : GroupLike ℂ A) : HopfAlgebra.pointConjugationAlgHom g χ.val = χ.val := by
  have h := congrArg (χ.characterValue A) (HopfAlgebra.toConv_pointConjugationAlgHom g)
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul] at h
  simpa using congrArg Units.val h

/-- The Weyl group of a diagonalizable subgroup fixes the restrictions of the characters of the group. -/
private theorem apply_eq_self_of_mem_weylGroup {A M : Type} [CommRing A] [HopfAlgebra ℂ A] [CommGroup M]
    {π : A →ₐc[ℂ] MonoidAlgebra ℂ M} {hπ : Function.Surjective π} {w : MulAut M} (hw : w ∈ BialgHom.weylGroup π hπ)
    {χ : GroupLike ℂ A} {m : M} (hm : π χ.val = MonoidAlgebra.single m 1) : w m = m := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp hw
  have h := DFunLike.congr_fun hg χ.val
  simp only [AlgHom.comp_apply, pointConjugationAlgHom_groupLike] at h
  refine (MonoidAlgebra.of_injective (R := ℂ) (hm.symm.trans (h.trans ?_))).symm
  refine (congrArg _ hm).trans ?_
  simp

/-- The restriction of a character to the maximal torus is fixed by the simple coreflections, because these are
conjugations in the dual group. -/
private theorem coreflection_coweight (χ : GroupLike ℂ Gd.coord) {i : ι} (hi : i ∈ D.base.support) :
    D.rootDatum.coreflection i (Gd.coweight χ).toAdd = (Gd.coweight χ).toAdd := by
  let π := Gd.pinning.torus.coordinateMap.hom
  obtain ⟨m, hm⟩ : ∃ m, π χ.val = MonoidAlgebra.single m 1 :=
    ⟨_, (BialgHom.val_mapGroupLike π χ).symm.trans ((TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff ℂ _ _).mp rfl)⟩
  have h := Gd.torusRestriction_groupLike χ
  rw [torusRestriction, BialgHom.comp_apply, hm, MonoidAlgebra.mapDomainBialgHom_single] at h
  rw [← MonoidAlgebra.of_injective (R := ℂ) (M := Multiplicative Y) h]
  exact Gd.charEquiv.injective ((apply_eq_self_of_mem_weylGroup (Gd.reflection_mem_weylGroup i hi) hm).trans
    (Gd.charEquiv.apply_symm_apply _).symm)

/-- **The restriction of a character of the dual group to the maximal torus is orthogonal to all roots of `G`.** -/
theorem toLinearMap_root_coweight (χ : GroupLike ℂ Gd.coord) (i : ι) :
    D.rootDatum.toLinearMap (D.rootDatum.root i) (Gd.coweight χ).toAdd = 0 := by
  have h (j) (hj : j ∈ D.base.support) : D.rootDatum.root' j (Gd.coweight χ).toAdd = 0 := by
    have h := Gd.coreflection_coweight χ hj
    rw [RootPairing.coreflection_apply, sub_eq_self] at h
    have h' := congrArg (D.rootDatum.root' j) h
    rw [map_smul, map_zero, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same, smul_eq_mul] at h'
    omega
  -- the simple roots generate the lattice of all roots
  have hs : Submodule.span ℤ (D.rootDatum.root '' D.base.support) ≤
      LinearMap.ker (D.rootDatum.toLinearMap.flip (Gd.coweight χ).toAdd) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)
  exact hs (D.base.root_mem_span_int i)

end Coweight

variable (k : Type) [Field k] [Algebra k F] [IsGlobalFunctionField k F]

/-- The characters of the dual group that are **invariant** under the action of the Weil group. -/
def invariantCharacters : Subgroup (GroupLike ℂ Gd.coord) where
  carrier := {χ | ∀ (w : WeilGroup k F) (g : Gd.Points),
    χ.characterValue ℂ (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w g) = χ.characterValue ℂ g}
  one_mem' w g := by simp
  mul_mem' hχ hχ' w g := by simp [hχ w g, hχ' w g]
  inv_mem' hχ w g := by simp [hχ w g]

variable {Gd k}

/-- A character of the dual group is invariant if it has the same value at `w • g` as at `g`, for all elements `w` of
the Weil group and all points `g`. -/
theorem mem_invariantCharacters_iff {χ : GroupLike ℂ Gd.coord} : χ ∈ Gd.invariantCharacters k ↔
    ∀ (w : WeilGroup k F) (g : Gd.Points),
      χ.characterValue ℂ (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w g) = χ.characterValue ℂ g :=
  Iff.rfl

/-- **The extension of an invariant character to the L-group** that is trivial on the Weil group. -/
noncomputable def extendCharacter (χ : Gd.invariantCharacters k) : Gd.LGroup k →* ℂˣ :=
  SemidirectProduct.lift (χ.1.characterValue ℂ) 1 fun w ↦ MonoidHom.ext fun g ↦ by simpa using χ.2 w g

/-- The value of the extended character at an element of the L-group is the value at its component in the dual group. -/
theorem extendCharacter_apply (χ : Gd.invariantCharacters k) (x : Gd.LGroup k) :
    Gd.extendCharacter χ x = χ.1.characterValue ℂ x.left :=
  mul_one _

/-- The value of the extended character at a point of the dual group is the value of the character. -/
@[simp]
theorem extendCharacter_inl (χ : Gd.invariantCharacters k) (g : Gd.Points) :
    Gd.extendCharacter χ (inl g) = χ.1.characterValue ℂ g :=
  Gd.extendCharacter_apply χ _

/-- The extended character is trivial on the Weil group. -/
@[simp]
theorem extendCharacter_inr (χ : Gd.invariantCharacters k) (w : WeilGroup k F) :
    Gd.extendCharacter χ (inr w) = 1 :=
  (Gd.extendCharacter_apply χ _).trans (map_one _)

/-- The value of an extended character at an element `t ⋊ w`, for a point `t` of the dual torus, and at its conjugates
under the dual group. If the point `t` is given by `τ ∈ Hom(Y, ℂˣ)`, it is the value of `τ` at the central coweight that
belongs to the character. -/
theorem extendCharacter_conj_torusPoint (χ : Gd.invariantCharacters k) (g : Gd.Points) (τ : Multiplicative Y →* ℂˣ)
    (w : WeilGroup k F) : Gd.extendCharacter χ (inl g * (inl (Gd.torusPoint τ) * inr w) * (inl g)⁻¹) =
      τ (Gd.coweight χ.1) := by
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_mul, extendCharacter_inl, extendCharacter_inr, mul_one,
    characterValue_torusPoint]

/-- The points of the dual torus separate the elements of `Y`. -/
private theorem eq_of_forall_apply_eq (Gd : DualGroup D) {y y' : Y}
    (h : ∀ τ : Multiplicative Y →* ℂˣ, τ (.ofAdd y) = τ (.ofAdd y')) : y = y' := by
  refine Gd.charEquiv.injective (Finsupp.ext fun j ↦ ?_)
  have h₂ := h ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp
    (AddMonoidHom.toMultiplicative ((FunLike.evalAddMonoidHom _ j).comp Gd.charEquiv.toAddMonoidHom)))
  have h₃ : (2 : ℂ) ^ Gd.charEquiv y j = 2 ^ Gd.charEquiv y' j := by simpa using congrArg Units.val h₂
  have h₄ : (2 : ℝ) ^ Gd.charEquiv y j = 2 ^ Gd.charEquiv y' j := Complex.ofReal_injective (by simpa using h₃)
  exact zpow_right_injective₀ two_pos (by norm_num) h₄

/-- An invariant character of the dual group restricts to a central coweight. -/
theorem coweight_mem_centralCoweights {χ : GroupLike ℂ Gd.coord} (hχ : χ ∈ Gd.invariantCharacters k) :
    (Gd.coweight χ).toAdd ∈ centralCoweights D := by
  refine ⟨Gd.toLinearMap_root_coweight χ, ?_⟩
  -- the elements of the Galois group that fix the coweight form a closed subgroup, which contains the Weil group
  let S := (MulAction.stabilizer D.rootDatum.flip.Aut (Gd.coweight χ).toAdd).comap
    (RootPairing.dualGaloisAction D.galoisAction)
  have hS : IsClosed (S : Set (Field.absoluteGaloisGroup F)) :=
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (fun σ hσ ↦ by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hσ]
      exact one_mem _) D.isOpen_ker_dualGaloisAction)
  have hw (w : WeilGroup k F) : WeilGroup.toGalois k F w ∈ S := by
    refine (inv_mem_iff (H := S)).mp (eq_of_forall_apply_eq Gd fun τ ↦ ?_)
    have h := hχ w (Gd.torusPoint τ)
    have h' : CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w (Gd.torusPoint τ) = _ :=
      inl_injective ((inl_aut ..).trans ((congrArg _ (map_inv _ _)).trans (Gd.inr_mul_inl_torusPoint_mul_inv w τ)))
    rw [h', Gd.characterValue_torusPoint, Gd.characterValue_torusPoint] at h
    exact h
  exact fun σ ↦ hS.closure_subset_iff.mpr (Set.range_subset_iff.mpr hw) (WeilGroup.denseRange_toGalois σ)

/-- **The central coweight of an invariant character of the dual group**: the restriction of the character to the
maximal torus. -/
noncomputable def centralCoweight (χ : Gd.invariantCharacters k) : centralCoweights D :=
  ⟨(Gd.coweight χ.1).toAdd, coweight_mem_centralCoweights χ.2⟩

/-- An extended character is continuous. -/
theorem continuous_extendCharacter (χ : Gd.invariantCharacters k) : Continuous (Gd.extendCharacter χ) :=
  ((GroupLike.continuous_characterValue χ.1).comp continuous_left).congr fun x ↦ (Gd.extendCharacter_apply χ x).symm

end DualGroup

/-! ### Pullback along L-homomorphisms -/

namespace LHom

variable {k : Type} [Field k] [Algebra k F] [IsGlobalFunctionField k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι' X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D}
  {Hd : DualGroup D'} (r : LHom k Gd Hd)

/-- The value of a character of `Ĥ` at the image of a point `g` of `Ĝ` is the value of its pullback at `g`. -/
private theorem characterValue_mapGroupLike (χ : Hd.invariantCharacters k) (g : Gd.Points) :
    (r.exists_bialgHom.choose.mapGroupLike χ.1).characterValue ℂ g =
      Hd.extendCharacter χ (r.toMonoidHom (inl g)) := by
  rw [← GroupLike.characterValue_mapDomain, ← Hd.extendCharacter_inl]
  exact congrArg _ (r.exists_bialgHom.choose_spec g).symm

/-- **The pullback of invariant characters** along an L-homomorphism `r`: the restriction of the character `χ ∘ r` of
the L-group of `G` to `Ĝ`. -/
noncomputable def comapCharacter : Hd.invariantCharacters k →* Gd.invariantCharacters k :=
  (r.exists_bialgHom.choose.mapGroupLike.comp (Subgroup.subtype _)).codRestrict _ fun χ w g ↦ by
    -- `χ ∘ r` is a homomorphism to a commutative group, so it is invariant under conjugation
    refine (r.characterValue_mapGroupLike χ _).trans (.trans ?_ (r.characterValue_mapGroupLike χ g).symm)
    rw [inl_aut, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, mul_inv_cancel_comm]

/-- The pullback of a character `χ` along `r` has the value `χ(r(g))` at a point `g` of `Ĝ`. -/
theorem extendCharacter_comapCharacter_inl (χ : Hd.invariantCharacters k) (g : Gd.Points) :
    Gd.extendCharacter (r.comapCharacter χ) (inl g) = Hd.extendCharacter χ (r.toMonoidHom (inl g)) :=
  (Gd.extendCharacter_inl _ g).trans (r.characterValue_mapGroupLike χ g)

/-- **The character of the Weil group** that is given by an L-homomorphism `r` and an invariant character `χ` of `Ĥ`: it
sends `w` to `χ(r(w))`. -/
noncomputable def comapWeilCharacter (χ : Hd.invariantCharacters k) : WeilGroup k F →ₜ* ℂˣ where
  toMonoidHom := (Hd.extendCharacter χ).comp (r.toMonoidHom.comp inr)
  continuous_toFun := (Hd.continuous_extendCharacter χ).comp (r.continuous_toFun.comp continuous_inr)

/-- The value at `w` of the character of the Weil group that is given by `r` and `χ` is `χ(r(w))`. -/
theorem comapWeilCharacter_apply (χ : Hd.invariantCharacters k) (w : WeilGroup k F) :
    r.comapWeilCharacter χ w = Hd.extendCharacter χ (r.toMonoidHom (inr w)) :=
  rfl

/-- If `r` is trivial at an element `w` of the Weil group, then so are the characters of the Weil group that are given
by `r`. -/
theorem comapWeilCharacter_eq_one (χ : Hd.invariantCharacters k) {w : WeilGroup k F}
    (hw : r.toMonoidHom (inr w) = inr w) : r.comapWeilCharacter χ w = 1 := by
  rw [comapWeilCharacter_apply, hw, Hd.extendCharacter_inr]

/-- **The values of an L-homomorphism on the invariant characters**: the character `χ ∘ r` of the L-group of `G` is the
product of its restriction to `Ĝ` and of its restriction to the Weil group. -/
theorem extendCharacter_apply (χ : Hd.invariantCharacters k) (x : Gd.LGroup k) :
    Hd.extendCharacter χ (r.toMonoidHom x) =
      Gd.extendCharacter (r.comapCharacter χ) x * r.comapWeilCharacter χ x.right := by
  conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, map_mul]
  rw [← r.extendCharacter_comapCharacter_inl, Gd.extendCharacter_inl, Gd.extendCharacter_apply]
  rfl

end LHom

end Functoriality
