/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Hom
public import Functoriality.Dual.PinnedIso

/-!
# L-groups and L-homomorphisms for different choices of the dual groups

A pinned isomorphism between two dual groups `Gd` and `Gd'` of the same root datum commutes with the actions of the
Galois group. So it induces an isomorphism of the L-groups, and L-homomorphisms can be moved along such isomorphisms on
both sides.

## Main definitions

* `LHom.comp`: the composite of two admissible L-homomorphisms.
* `DualGroup.PinnedIso.toLHom`: the L-homomorphism of a pinned isomorphism.
* `LHom.congr`: the bijection between the L-homomorphisms for two choices of the dual groups.

## Main results

* `LHom.isSemisimple_apply`: an L-homomorphism maps every semisimple element to a semisimple element. The definition
  asks for this only at the elements of the Weil group. This is the reason why L-homomorphisms can be composed.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H K : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' ι'' X'' Y'' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {D'' : AbsoluteRootData K ι'' X'' Y''}

namespace LHom

variable {Gd : DualGroup D} {Hd : DualGroup D'} {Kd : DualGroup D''}

/-- An L-homomorphism is determined by its values. -/
@[ext]
theorem ext {r s : LHom k Gd Hd} (h : ∀ x, r.toMonoidHom x = s.toMonoidHom x) : r = s := by
  obtain ⟨r, _, _, _, _⟩ := r
  obtain ⟨s, _, _, _, _⟩ := s
  obtain rfl : r = s := MonoidHom.ext h
  rfl

/-- **An L-homomorphism maps semisimple elements to semisimple elements.** -/
theorem isSemisimple_apply (r : LHom k Gd Hd) {x : Gd.LGroup k} (hx : Langlands.LGroup.IsSemisimple x) :
    Langlands.LGroup.IsSemisimple (r.toMonoidHom x) := by
  -- For the order `n` of the automorphism by which `x` acts, the power `y = x ^ n` acts trivially on `Ĝ`.
  let n := orderOf (Gd.weilAction k x.right)
  have hn : (n : ℂ) ≠ 0 := by
    have h := orderOf_pos (⟨Gd.weilAction k x.right, x.right, rfl⟩ : (Gd.weilAction k).range)
    rw [← Subgroup.orderOf_coe] at h
    exact Nat.cast_ne_zero.2 h.ne'
  let y := x ^ n
  have hy : Gd.weilAction k y.right = 1 := by
    have h : y.right = x.right ^ n := map_pow SemidirectProduct.rightHom x n
    rw [h, map_pow, pow_orderOf_eq_one]
  -- So `y` is the product of a semisimple element of `Ĝ(ℂ)` and an element of the Weil group, and the two commute.
  have hleft := (Langlands.LGroup.isSemisimple_iff_of_map_right_eq_one hy).1 (hx.pow n)
  have hy' : CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ y.right = 1 :=
    MulEquiv.ext fun g ↦ by simp [CommHopfAlgCat.pointsAction_apply, hy]
  have hcomm : Commute (SemidirectProduct.inl y.left : Gd.LGroup k) (SemidirectProduct.inr y.right) :=
    SemidirectProduct.ext (by simp [hy']) (by simp)
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  have hl : r.toMonoidHom (SemidirectProduct.inl y.left) = SemidirectProduct.inl (BialgHom.mapDomain f y.left) :=
    hf y.left
  rw [← Langlands.LGroup.isSemisimple_pow_iff hn, ← map_pow]
  change Langlands.LGroup.IsSemisimple (r.toMonoidHom y)
  rw [← SemidirectProduct.inl_left_mul_inr_right y, map_mul]
  refine Langlands.LGroup.IsSemisimple.mul_of_commute ?_ (r.isSemisimple _) (hcomm.map _)
  rw [hl, Langlands.LGroup.isSemisimple_inl_iff]
  exact hleft.mapDomain f

/-- The composite of two admissible L-homomorphisms is an admissible L-homomorphism. -/
noncomputable def comp (s : LHom k Hd Kd) (r : LHom k Gd Hd) : LHom k Gd Kd where
  toMonoidHom := s.toMonoidHom.comp r.toMonoidHom
  continuous_toFun := s.continuous_toFun.comp r.continuous_toFun
  right_apply x := (s.right_apply _).trans (r.right_apply x)
  exists_bialgHom := by
    obtain ⟨f, hf⟩ := r.exists_bialgHom
    obtain ⟨f', hf'⟩ := s.exists_bialgHom
    refine ⟨f.comp f', fun g ↦ ?_⟩
    rw [BialgHom.mapDomain_comp]
    exact (congrArg s.toMonoidHom (hf g)).trans (hf' _)
  isSemisimple w := s.isSemisimple_apply (r.isSemisimple w)

@[simp]
theorem comp_apply (s : LHom k Hd Kd) (r : LHom k Gd Hd) (x : Gd.LGroup k) :
    (s.comp r).toMonoidHom x = s.toMonoidHom (r.toMonoidHom x) :=
  rfl

@[simp]
theorem id_apply (Gd : DualGroup D) (x : Gd.LGroup k) : (LHom.id Gd).toMonoidHom x = x :=
  rfl

end LHom

namespace DualGroup.PinnedIso

variable {Gd Gd' Gd'' : DualGroup D}

/-- A pinned isomorphism commutes with the actions of the Weil group. -/
theorem weilAction_comp (e : PinnedIso Gd Gd') (w : WeilGroup k F) :
    (Gd'.weilAction k w).asIso.hom ≫ e.coordIso.hom = e.coordIso.hom ≫ (Gd.weilAction k w).asIso.hom :=
  e.action_comp _

variable (k) in
/-- A pinned isomorphism of dual groups induces an L-homomorphism, which is the identity on the Weil group. -/
noncomputable def toLHom (e : PinnedIso Gd Gd') : LHom k Gd Gd' where
  toMonoidHom := Langlands.LGroup.map e.coordIso.hom (MonoidHom.id _) e.weilAction_comp ℂ
  continuous_toFun := Langlands.LGroup.continuous_map _ _ _ _ continuous_id
  right_apply x := Langlands.LGroup.map_right ..
  exists_bialgHom := ⟨e.coordIso.hom.hom, fun g ↦ Langlands.LGroup.map_inl ..⟩
  isSemisimple w := by
    change Langlands.LGroup.IsSemisimple (Langlands.LGroup.map e.coordIso.hom (MonoidHom.id _) e.weilAction_comp ℂ _)
    rw [Langlands.LGroup.map_inr]
    exact Langlands.LGroup.isSemisimple_inr w

@[simp]
theorem toLHom_inl (e : PinnedIso Gd Gd') (g : Gd.Points) : (e.toLHom k).toMonoidHom (SemidirectProduct.inl g) =
    SemidirectProduct.inl (BialgHom.mapDomain e.coordIso.hom.hom g) :=
  Langlands.LGroup.map_inl ..

@[simp]
theorem toLHom_inr (e : PinnedIso Gd Gd') (w : WeilGroup k F) :
    (e.toLHom k).toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w :=
  Langlands.LGroup.map_inr ..

/-- The identity gives the identity of the L-group. -/
@[simp]
theorem toLHom_refl (Gd : DualGroup D) : (PinnedIso.refl Gd).toLHom k = LHom.id Gd :=
  LHom.ext fun x ↦ by
    change Langlands.LGroup.map _ _ _ ℂ x = x
    exact DFunLike.congr_fun (Langlands.LGroup.map_id (σ := Gd.weilAction k) ℂ) x

/-- The composite of two pinned isomorphisms gives the composite of the L-homomorphisms. -/
theorem toLHom_trans (e : PinnedIso Gd Gd') (e' : PinnedIso Gd' Gd'') :
    (e.trans e').toLHom k = (e'.toLHom k).comp (e.toLHom k) :=
  LHom.ext fun x ↦ DFunLike.congr_fun (Langlands.LGroup.map_comp_map e.coordIso.hom (MonoidHom.id _)
    e.weilAction_comp ℂ e'.coordIso.hom (MonoidHom.id _) e'.weilAction_comp).symm x

@[simp]
theorem symm_trans (e : PinnedIso Gd Gd') : e.symm.trans e = PinnedIso.refl Gd' :=
  Subsingleton.elim _ _

@[simp]
theorem trans_symm (e : PinnedIso Gd Gd') : e.trans e.symm = PinnedIso.refl Gd :=
  Subsingleton.elim _ _

@[simp]
theorem toLHom_symm_toLHom (e : PinnedIso Gd Gd') (x : Gd'.LGroup k) :
    (e.toLHom k).toMonoidHom ((e.symm.toLHom k).toMonoidHom x) = x := by
  rw [← LHom.comp_apply, ← toLHom_trans, symm_trans, toLHom_refl, LHom.id_apply]

@[simp]
theorem symm_toLHom_toLHom (e : PinnedIso Gd Gd') (x : Gd.LGroup k) :
    (e.symm.toLHom k).toMonoidHom ((e.toLHom k).toMonoidHom x) = x := by
  rw [← LHom.comp_apply, ← toLHom_trans, trans_symm, toLHom_refl, LHom.id_apply]

end DualGroup.PinnedIso

namespace LHom

open DualGroup

variable {Gd Gd' : DualGroup D} {Hd Hd' : DualGroup D'}

/-- **L-homomorphisms do not depend on the choice of the dual groups.** Pinned isomorphisms `Ĝ ≅ Ĝ'` and `Ĥ ≅ Ĥ'` turn
an L-homomorphism from the L-group of `Ĝ` to that of `Ĥ` into one from the L-group of `Ĝ'` to that of `Ĥ'`. -/
noncomputable def congr (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd') : LHom k Gd Hd ≃ LHom k Gd' Hd' where
  toFun r := ((e'.toLHom k).comp r).comp (e.symm.toLHom k)
  invFun r := ((e'.symm.toLHom k).comp r).comp (e.toLHom k)
  left_inv r := LHom.ext fun x ↦ by simp
  right_inv r := LHom.ext fun x ↦ by simp

/-- The L-homomorphism `congr e e' r` is the conjugate of `r` by the isomorphisms of L-groups. -/
@[simp]
theorem congr_apply (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd') (r : LHom k Gd Hd) (x : Gd'.LGroup k) :
    (congr e e' r).toMonoidHom x =
      (e'.toLHom k).toMonoidHom (r.toMonoidHom ((e.symm.toLHom k).toMonoidHom x)) :=
  rfl

theorem congr_symm (e : PinnedIso Gd Gd') (e' : PinnedIso Hd Hd') :
    (congr e e').symm = congr (k := k) e.symm e'.symm :=
  rfl

end LHom

end Functoriality
