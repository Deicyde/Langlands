/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Hom
public import TauCeti.RepresentationTheory.Langlands.LGroup.Restriction
import Functoriality.Ramification
import Functoriality.Weil.Density
import TauCeti.GroupTheory.CrossedCocycle.DenseExtension
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# L-groups formed with the Galois group

Many texts form the L-group of a connected reductive group over `F` with the absolute Galois group `Γ_F` instead of the
Weil group `W_F`. This file defines L-groups and L-homomorphisms in this **Galois form**, and compares them with the
**Weil form** of `Functoriality.Dual.LGroup`. The main theorem for the Galois form is in `Functoriality.GaloisForm`.

* `Gd.GaloisLGroup` is the L-group `Ĝ(ℂ) ⋊ Γ_F` in its Galois form, and `Gd.toGaloisLGroup k` is the homomorphism
  `Ĝ(ℂ) ⋊ W_F → Ĝ(ℂ) ⋊ Γ_F` given by `W_F → Γ_F`.
* `GaloisLHom Gd Hd` is the type of L-homomorphisms `Ĝ(ℂ) ⋊ Γ_F → Ĥ(ℂ) ⋊ Γ_F`: continuous homomorphisms over `Γ_F`
  that are algebraic on `Ĝ(ℂ)`.
* `GaloisLHom.toLHom` restricts them to the Weil group.

## Semisimplicity is automatic

An L-homomorphism of the Weil form has to send the elements of `W_F` to semisimple elements. The definition of
`GaloisLHom` has no such condition, because it always holds (`GaloisLHom.isSemisimple`). Let `Δ` be the finite group of
automorphisms through which `Γ_F` acts on `Ĥ`. The group of complex points of the algebraic group `Ĥ ⋊ Δ` has no small
subgroups and `Γ_F` is profinite, so the image of `Γ_F` in it is finite, and elements of finite order are semisimple.
For the same reason an L-homomorphism of the Galois form is trivial on the Galois group of a finite extension of `F`
(`GaloisLHom.exists_forall_mem_fixingSubgroup`).

## Comparison of the two forms

Every L-homomorphism `r` of the Galois form gives one of the Weil form, its restriction `r.toLHom k`. This is the only
one that is compatible with `r` and the homomorphisms from `Ĝ(ℂ) ⋊ W_F` to `Ĝ(ℂ) ⋊ Γ_F` and from `Ĥ(ℂ) ⋊ W_F` to
`Ĥ(ℂ) ⋊ Γ_F` (`GaloisLHom.toLHom_eq_iff`). The identity restricts to the identity (`GaloisLHom.toLHom_id`). Conversely
the restriction determines `r`, because the Weil group is dense in the Galois group (`GaloisLHom.toLHom_injective`).

An L-homomorphism `s` of the Weil form is such a restriction exactly when its cocycle, which sends `w` to the component
of `s (1, w)` in `Ĥ(ℂ)`, takes finitely many values (`GaloisLHom.mem_range_toLHom_iff`). By
`TauCeti.Langlands.LGroup.finite_image_toFiniteForm_iff` this means that the image of `W_F` in `Ĥ ⋊ Δ` is finite.

*Remark.* So the Weil form is more general. For example, let `G` be the trivial group and `H = 𝔾ₘ`. Every `z ∈ ℂˣ`
gives an L-homomorphism `w ↦ (z ^ deg w, w)` of the Weil form, and it comes from the Galois form exactly when `z` is a
root of unity.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

namespace DualGroup

variable (Gd : DualGroup D)

/-- The **L-group** `Ĝ(ℂ) ⋊ Γ_F` in its Galois form. -/
abbrev GaloisLGroup : Type :=
  Langlands.LGroup Gd.action ℂ

/-- The L-group in its Galois form is a topological group, because an open subgroup of the Galois group acts trivially
on the dual group. -/
instance isTopologicalGroup_GaloisLGroup : IsTopologicalGroup Gd.GaloisLGroup :=
  Langlands.LGroup.isTopologicalGroup Gd.isOpen_ker_action ℂ

/-- The L-group in its Galois form is a Hausdorff space. -/
instance t2Space_GaloisLGroup : T2Space Gd.GaloisLGroup :=
  homeomorphProd.symm.t2Space

/-- The homomorphism from the L-group in its Galois form to the points of the algebraic group `Ĝ ⋊ Δ`, where `Δ` is the
finite group of automorphisms through which the Galois group acts. -/
private noncomputable abbrev toFiniteForm :
    Gd.GaloisLGroup →* WithConv ((ConstantGroup.action Gd.action.range.subtype).coordinateHopfAlgebra →ₐ[ℂ] ℂ) :=
  Langlands.LGroup.toFiniteForm Gd.action.subtype_comp_rangeRestrict

/-- The homomorphism to the points of `Ĝ ⋊ Δ` is continuous. -/
private theorem continuous_toFiniteForm : Continuous Gd.toFiniteForm :=
  Langlands.LGroup.continuous_toFiniteForm _ (by rw [MonoidHom.ker_rangeRestrict]; exact Gd.isOpen_ker_action)

/-- An element of the L-group with trivial image in `Ĝ ⋊ Δ` lies in the Galois group. -/
private theorem left_eq_one_of_toFiniteForm_eq_one {x : Gd.GaloisLGroup} (hx : Gd.toFiniteForm x = 1) :
    x.left = 1 := by
  rw [← MonoidHom.mem_ker, Langlands.LGroup.ker_toFiniteForm] at hx
  obtain ⟨σ, -, rfl⟩ := hx
  exact left_inr σ

variable (k : Type) [Field k] [Algebra k F] [IsGlobalFunctionField k F]

/-- The homomorphism from the L-group in its Weil form to the L-group in its Galois form. It sends `(g, w)` to `(g, σ)`,
where `σ` is the image of `w` in the Galois group. -/
noncomputable def toGaloisLGroup : Gd.LGroup k →* Gd.GaloisLGroup :=
  Langlands.LGroup.map (𝟙 Gd.coord) (WeilGroup.toGalois k F) (fun _ ↦ by simp [weilAction]) ℂ

/-- The comparison of the two forms of the L-group is the identity on the component in the dual group. -/
@[simp]
theorem toGaloisLGroup_left (x : Gd.LGroup k) : (Gd.toGaloisLGroup k x).left = x.left := by
  simp [toGaloisLGroup]

/-- The comparison of the two forms of the L-group is the map from the Weil group to the Galois group on the other
component. -/
@[simp]
theorem toGaloisLGroup_right (x : Gd.LGroup k) :
    (Gd.toGaloisLGroup k x).right = WeilGroup.toGalois k F x.right := by
  simp [toGaloisLGroup]

/-- The comparison of the two forms of the L-group is the identity on the dual group. -/
@[simp]
theorem toGaloisLGroup_inl (g : Gd.Points) : Gd.toGaloisLGroup k (inl g) = inl g := by
  simp [toGaloisLGroup]

/-- The comparison of the two forms of the L-group sends an element of the Weil group to its image in the Galois
group. -/
@[simp]
theorem toGaloisLGroup_inr (w : WeilGroup k F) :
    Gd.toGaloisLGroup k (inr w) = inr (WeilGroup.toGalois k F w) := by
  simp [toGaloisLGroup]

/-- The comparison of the two forms of the L-group is continuous. -/
theorem continuous_toGaloisLGroup : Continuous (Gd.toGaloisLGroup k) :=
  Langlands.LGroup.continuous_map _ _ _ _ (WeilGroup.continuous_toGalois k F)

/-- The comparison of the two forms of the L-group is injective. -/
theorem toGaloisLGroup_injective : Function.Injective (Gd.toGaloisLGroup k) :=
  Langlands.LGroup.map_injective _ _ _ _ Function.surjective_id WeilGroup.toGalois_injective

end DualGroup

/-- An **L-homomorphism** `r : ^LG → ^LH` between the Galois forms of the L-groups. The images of the elements of the
Galois group are semisimple by `GaloisLHom.isSemisimple`. -/
structure GaloisLHom (Gd : DualGroup D) (Hd : DualGroup D') extends Gd.GaloisLGroup →* Hd.GaloisLGroup where
  /-- The homomorphism is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The homomorphism is over the Galois group. -/
  right_apply (x : Gd.GaloisLGroup) : (toFun x).right = x.right
  /-- The restriction to the dual group is algebraic. -/
  exists_bialgHom : ∃ f : Hd.coord →ₐc[ℂ] Gd.coord, ∀ g : Gd.Points,
    toFun (SemidirectProduct.inl g) = SemidirectProduct.inl (BialgHom.mapDomain f g)

namespace GaloisLHom

/-- The identity of an L-group in its Galois form is an L-homomorphism. -/
noncomputable def id (Gd : DualGroup D) : GaloisLHom Gd Gd where
  toMonoidHom := MonoidHom.id _
  continuous_toFun := continuous_id
  right_apply _ := rfl
  exists_bialgHom := ⟨BialgHom.id ℂ Gd.coord, fun g ↦
    congrArg inl (WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by simp) : g = _)⟩

variable {Gd : DualGroup D} {Hd : DualGroup D'}

/-- An L-homomorphism of the Galois form is determined by its homomorphism of groups. -/
theorem toMonoidHom_injective :
    Function.Injective (toMonoidHom : GaloisLHom Gd Hd → Gd.GaloisLGroup →* Hd.GaloisLGroup) := fun r r' h ↦ by
  cases r; cases r'; congr

/-- The homomorphism from the Galois group to `(Ĥ ⋊ Δ)(ℂ)` given by `r` has an open kernel, because the Galois group is
profinite and `(Ĥ ⋊ Δ)(ℂ)` has no small subgroups. -/
private theorem isOpen_ker_toFiniteForm (r : GaloisLHom Gd Hd) :
    IsOpen ((Hd.toFiniteForm.comp (r.toMonoidHom.comp inr)).ker : Set (Field.absoluteGaloisGroup F)) := by
  have : Algebra.FiniteType ℂ (TensorProduct ℂ Hd.coord (ConstantGroup.coordinateRing ℂ Hd.action.range)) :=
    .trans (S := Hd.coord) inferInstance inferInstance
  have : Algebra.FiniteType ℂ (ConstantGroup.action Hd.action.range.subtype).coordinateHopfAlgebra :=
    .equiv this (ConstantGroup.action Hd.action.range.subtype).coordinateAlgEquiv.symm
  let f := Hd.toFiniteForm.comp (r.toMonoidHom.comp inr)
  have hf : Continuous f := Hd.continuous_toFiniteForm.comp (r.continuous_toFun.comp continuous_inr)
  exact ContinuousMonoidHom.isOpen_ker_of_hasNoSmallSubgroups ⟨f, hf⟩ (hasNoSmallSubgroups_points _)

/-- An L-homomorphism of the Galois form is trivial on the Galois group of some finite extension of `F`. -/
theorem exists_forall_mem_fixingSubgroup (r : GaloisLHom Gd Hd) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      ∀ σ ∈ (E.fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)), r.toMonoidHom (inr σ) = inr σ := by
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).1
    (r.isOpen_ker_toFiniteForm.mem_nhds (one_mem _))
  exact ⟨E, hE, fun σ hσ ↦ SemidirectProduct.ext (Hd.left_eq_one_of_toFiniteForm_eq_one (h hσ)) (r.right_apply _)⟩

/-- The cocycle of an L-homomorphism `r` of the Galois form, which sends `σ` to the component of `r (1, σ)` in `Ĥ(ℂ)`,
takes finitely many values. -/
theorem finite_range_left (r : GaloisLHom Gd Hd) :
    (Set.range fun σ : Field.absoluteGaloisGroup F ↦ (r.toMonoidHom (inr σ)).left).Finite := by
  have h := MonoidHom.finite_range_of_isOpen_ker _ r.isOpen_ker_toFiniteForm
  rwa [MonoidHom.coe_comp, Set.range_comp, Langlands.LGroup.finite_image_toFiniteForm_iff, ← Set.range_comp] at h

/-- An L-homomorphism of the Galois form sends the elements of the Galois group to **semisimple** elements, because
their images in `Ĥ ⋊ Δ` have finite order. -/
theorem isSemisimple (r : GaloisLHom Gd Hd) (σ : Field.absoluteGaloisGroup F) :
    Langlands.LGroup.IsSemisimple (r.toMonoidHom (inr σ)) := by
  refine Langlands.LGroup.isSemisimple_of_finite_image_left (S := (r.toMonoidHom.comp inr).range) ?_ ⟨σ, rfl⟩
  rw [MonoidHom.coe_range, ← Set.range_comp]
  exact r.finite_range_left

variable (k : Type) [Field k] [Algebra k F] [IsGlobalFunctionField k F]

/-- The compatibility of the restriction to the Weil group with the comparison of the two forms of the L-groups. -/
private theorem toGaloisLGroup_mk (r : GaloisLHom Gd Hd) (x : Gd.LGroup k) :
    Hd.toGaloisLGroup k ⟨(r.toMonoidHom (Gd.toGaloisLGroup k x)).left, x.right⟩ =
      r.toMonoidHom (Gd.toGaloisLGroup k x) :=
  SemidirectProduct.ext (Hd.toGaloisLGroup_left k _) <|
    ((Hd.toGaloisLGroup_right k _).trans (Gd.toGaloisLGroup_right k x).symm).trans (r.right_apply _).symm

/-- The **restriction to the Weil group** of an L-homomorphism `r` of the Galois form. It sends `(g, w)` to `(h, w)`,
where `h` is the component of `r (g, w)` in `Ĥ(ℂ)`. -/
noncomputable def toLHom (r : GaloisLHom Gd Hd) : LHom k Gd Hd where
  toFun x := ⟨(r.toMonoidHom (Gd.toGaloisLGroup k x)).left, x.right⟩
  map_one' := by simp
  map_mul' x y := Hd.toGaloisLGroup_injective k <| by
    rw [toGaloisLGroup_mk, map_mul, map_mul, map_mul, toGaloisLGroup_mk, toGaloisLGroup_mk]
  continuous_toFun := (continuous_left.comp
    (r.continuous_toFun.comp (Gd.continuous_toGaloisLGroup k))).semidirectProduct_mk continuous_right
  right_apply _ := rfl
  exists_bialgHom := by
    obtain ⟨f, hf⟩ := r.exists_bialgHom
    refine ⟨f, fun g ↦ Hd.toGaloisLGroup_injective k ?_⟩
    rw [toGaloisLGroup_mk, Gd.toGaloisLGroup_inl k, Hd.toGaloisLGroup_inl k]
    exact hf g
  isSemisimple w := by
    refine (Langlands.LGroup.isSemisimple_map_iff_of_surjective _ Function.surjective_id ?_).1
      (?_ : Langlands.LGroup.IsSemisimple (Hd.toGaloisLGroup k _))
    · exact Hd.action.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _)
    · rw [toGaloisLGroup_mk, Gd.toGaloisLGroup_inr k]
      exact r.isSemisimple _

/-- An L-homomorphism of the Galois form and its restriction to the Weil group are compatible with the comparison of the
two forms of the L-groups. -/
@[simp]
theorem toGaloisLGroup_toLHom (r : GaloisLHom Gd Hd) (x : Gd.LGroup k) :
    Hd.toGaloisLGroup k ((r.toLHom k).toMonoidHom x) = r.toMonoidHom (Gd.toGaloisLGroup k x) :=
  toGaloisLGroup_mk k r x

/-- The restriction to the Weil group is a restriction in the sense of `TauCeti.Langlands.LGroup.IsRestriction`. -/
theorem isRestriction_toLHom (r : GaloisLHom Gd Hd) :
    Langlands.LGroup.IsRestriction r.toMonoidHom (r.toLHom k).toMonoidHom (Gd.toGaloisLGroup k) where
  injective := Gd.toGaloisLGroup_injective k
  map_comp := MonoidHom.ext (r.toGaloisLGroup_toLHom k)
  mem_range x := by
    rintro ⟨w, hw⟩
    exact ⟨⟨x.left, w⟩, SemidirectProduct.ext (by simp) (by simpa using hw.trans (r.right_apply x))⟩
  exists_mul_eq σ := ⟨1, inr σ, by rw [map_one, one_mul]; exact r.right_apply _⟩

variable {k}

/-- An L-homomorphism of the Weil form is determined by its homomorphism of groups. -/
private theorem lHom_toMonoidHom_injective :
    Function.Injective (LHom.toMonoidHom : LHom k Gd Hd → Gd.LGroup k →* Hd.LGroup k) := fun s s' h ↦ by
  cases s; cases s'; congr

/-- **Characterization of the restriction to the Weil group** by its compatibility with the comparison of the two forms
of the L-groups. -/
theorem toLHom_eq_iff {r : GaloisLHom Gd Hd} {s : LHom k Gd Hd} :
    r.toLHom k = s ↔ (Hd.toGaloisLGroup k).comp s.toMonoidHom = r.toMonoidHom.comp (Gd.toGaloisLGroup k) := by
  refine ⟨fun h ↦ h ▸ MonoidHom.ext (r.toGaloisLGroup_toLHom k), fun h ↦ lHom_toMonoidHom_injective ?_⟩
  exact MonoidHom.ext fun x ↦ Hd.toGaloisLGroup_injective k <|
    (r.toGaloisLGroup_toLHom k x).trans (DFunLike.congr_fun h x).symm

/-- The identity of an L-group in its Galois form restricts to the identity of the Weil form. -/
@[simp]
theorem toLHom_id (Gd : DualGroup D) : (GaloisLHom.id Gd).toLHom k = LHom.id Gd :=
  toLHom_eq_iff.2 rfl

/-- The restriction of `r` is trivial at an element of the Weil group exactly when `r` is trivial at its image in the
Galois group. -/
theorem toLHom_inr_eq_iff (r : GaloisLHom Gd Hd) {w : WeilGroup k F} :
    (r.toLHom k).toMonoidHom (inr w) = inr w ↔
      r.toMonoidHom (inr (WeilGroup.toGalois k F w)) = inr (WeilGroup.toGalois k F w) := by
  rw [← (Hd.toGaloisLGroup_injective k).eq_iff, toGaloisLGroup_toLHom, Gd.toGaloisLGroup_inr, Hd.toGaloisLGroup_inr]

/-- An L-homomorphism of the Galois form is **determined by its restriction to the Weil group**, because the Weil group
is dense in the Galois group. -/
theorem toLHom_injective : Function.Injective (toLHom k : GaloisLHom Gd Hd → LHom k Gd Hd) := fun r r' h ↦ by
  have key := (toLHom_eq_iff.1 h).symm.trans (toLHom_eq_iff.1 rfl)
  refine toMonoidHom_injective (hom_ext (MonoidHom.ext fun g ↦ ?_) (MonoidHom.ext fun σ ↦ ?_))
  · simpa using DFunLike.congr_fun key (inl g)
  · refine congrFun ((WeilGroup.denseRange_toGalois (k := k)).equalizer (r.continuous_toFun.comp continuous_inr)
      (r'.continuous_toFun.comp continuous_inr) (funext fun w ↦ ?_)) σ
    simpa using DFunLike.congr_fun key (inr w)

/-- If the values of an L-homomorphism `s` of the Weil form on the Weil group extend to a continuous homomorphism `a`
from the Galois group to `Ĥ(ℂ) ⋊ Γ_F` over `Γ_F`, then `s` comes from the Galois form. -/
private theorem exists_toLHom_eq (s : LHom k Gd Hd) (a : Field.absoluteGaloisGroup F →* Hd.GaloisLGroup)
    (ha : Continuous a) (har : ∀ σ, (a σ).right = σ)
    (has : ∀ w, a (WeilGroup.toGalois k F w) = Hd.toGaloisLGroup k (s.toMonoidHom (inr w))) :
    ∃ r : GaloisLHom Gd Hd, r.toLHom k = s := by
  obtain ⟨f, hf⟩ := s.exists_bialgHom
  let b : Gd.Points →* Hd.GaloisLGroup := inl.comp (BialgHom.mapDomain f)
  have hb : Continuous b := continuous_inl.comp (BialgHom.continuous_mapDomain f)
  have hbs (g : Gd.Points) : b g = Hd.toGaloisLGroup k (s.toMonoidHom (inl g)) :=
    ((congrArg (Hd.toGaloisLGroup k) (hf g)).trans (Hd.toGaloisLGroup_inl k _)).symm
  -- by density, `b` and `a` are compatible with the action of the Galois group on the dual group
  have h (σ : Field.absoluteGaloisGroup F) : b.comp (CommHopfAlgCat.pointsAction Gd.action ℂ σ).toMonoidHom =
      (MulAut.conj (a σ)).toMonoidHom.comp b := by
    ext g : 1
    have h₁ : Continuous fun σ ↦ b (CommHopfAlgCat.pointsAction Gd.action ℂ σ g) :=
      hb.comp (continuous_action.comp (.prodMk_left g))
    have h₂ : Continuous fun σ ↦ a σ * b g * (a σ)⁻¹ := (ha.mul continuous_const).mul ha.inv
    refine congrFun ((WeilGroup.denseRange_toGalois (k := k)).equalizer h₁ h₂ (funext fun w ↦ ?_)) σ
    have hw := congrArg (fun x ↦ Hd.toGaloisLGroup k (s.toMonoidHom x))
      (inl_aut (φ := CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ) w g)
    simp only [map_mul, map_inv] at hw
    rw [← hbs, ← hbs, ← has, DualGroup.weilAction, CommHopfAlgCat.pointsAction_comp] at hw
    exact hw
  refine ⟨⟨lift b a h, continuous_lift hb ha, fun x ↦ ?_, f, lift_inl _ _ _⟩, toLHom_eq_iff.2 (hom_ext ?_ ?_)⟩
  · exact (mul_right _ _).trans (by rw [har]; exact one_mul _)
  · ext g : 1
    simp [← hbs]
  · ext w : 1
    simp [← has]

/-- **Which L-homomorphisms come from the Galois form.** An L-homomorphism `s` of the Weil form is the restriction of
one of the Galois form exactly when its cocycle, which sends `w` to the component of `s (1, w)` in `Ĥ(ℂ)`, takes
finitely many values.

*Proof.* The cocycle of a restriction takes finitely many values by `GaloisLHom.finite_range_left`. Conversely, if the
cocycle takes finitely many values, then the image of the Weil group in `Ĥ ⋊ Δ` is finite. So the cocycle is trivial on
an open subgroup of finite index, hence on the preimage of an open subgroup of the Galois group
(`WeilGroup.exists_openSubgroup_comap_toGalois_le`), and it extends to the Galois group by density. The extension is
compatible with the homomorphism `Ĝ(ℂ) → Ĥ(ℂ)` given by `s`, again by density. -/
theorem mem_range_toLHom_iff {s : LHom k Gd Hd} :
    s ∈ Set.range (toLHom k : GaloisLHom Gd Hd → LHom k Gd Hd) ↔
      (Set.range fun w : WeilGroup k F ↦ (s.toMonoidHom (inr w)).left).Finite := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨r, rfl⟩
    refine r.finite_range_left.subset (Set.range_subset_iff.2 fun w ↦ ⟨WeilGroup.toGalois k F w, ?_⟩)
    rw [← Hd.toGaloisLGroup_left k, toGaloisLGroup_toLHom, Gd.toGaloisLGroup_inr]
  let a : WeilGroup k F →* Hd.GaloisLGroup := (Hd.toGaloisLGroup k).comp (s.toMonoidHom.comp inr)
  have ha : Continuous a := (Hd.continuous_toGaloisLGroup k).comp (s.continuous_toFun.comp continuous_inr)
  have har : rightHom.comp a = WeilGroup.toGalois k F := MonoidHom.ext fun w ↦
    (Hd.toGaloisLGroup_right k _).trans (congrArg _ (s.right_apply (inr w)))
  -- the image in `Ĥ ⋊ Δ` is finite, so `a` is trivial over an open subgroup `V` of the Galois group
  have hf : (Set.range (Hd.toFiniteForm.comp a)).Finite := by
    rw [MonoidHom.coe_comp, Set.range_comp, Langlands.LGroup.finite_image_toFiniteForm_iff, ← Set.range_comp]
    simpa [a, Function.comp_def] using h
  have : Finite (Hd.toFiniteForm.comp a).range := hf
  obtain ⟨V, hV⟩ := WeilGroup.exists_openSubgroup_comap_toGalois_le
    ((Hd.toFiniteForm.comp a).isOpen_ker_of_finite_range (Hd.continuous_toFiniteForm.comp ha) hf)
  -- so the cocycle extends to a cocycle `c` on the Galois group
  obtain ⟨c, hc, hca⟩ := CrossedCocycle.exists_isLocallyConstant_comap_eq_of_denseRange
    (WeilGroup.denseRange_toGalois (k := k))
    (Subgroup.isOpen_mono (CommHopfAlgCat.ker_le_ker_pointsAction _ _) Hd.isOpen_ker_action)
    (CrossedCocycle.ofSemidirectHom a har) (V.isOpen.mem_nhds (one_mem V)) fun w hw ↦
      (CrossedCocycle.ofSemidirectHom_apply ..).trans (Hd.left_eq_one_of_toFiniteForm_eq_one (hV hw))
  refine exists_toLHom_eq s (CrossedCocycle.toSemidirectHom (η := .id _) c) (continuous_iff.2 ?_) (by simp) fun w ↦
    SemidirectProduct.ext ?_ ((CrossedCocycle.right_toSemidirectHom ..).trans (DFunLike.congr_fun har w).symm)
  · simpa using ⟨hc.continuous, continuous_id⟩
  · rw [CrossedCocycle.left_toSemidirectHom, ← CrossedCocycle.comap_apply, hca, CrossedCocycle.ofSemidirectHom_apply]
    rfl

end GaloisLHom

end Functoriality
