/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.ZariskiClosure
public import Functoriality.Lemmas.SubgroupPoints
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.RestrictActing
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct

/-!
# Closed subgroups of the affine group `D ⋊ Δ`

Let `D` be an affine group of finite type over a field `K`, with an action `ρ` of a finite group `Δ`. The affine group
`D ⋊ Δ` has the closed normal subgroup `D`, the kernel of the projection to `Δ`. This file relates the closed subgroups
of `D ⋊ Δ`, for example the Zariski closure of the image of a parameter, to the closed subgroups of `D`. As in
`Functoriality.Lemmas.SubgroupPoints`, closed subgroups are given by their Hopf ideals.

* `semidirectGroup ρ`: the affine group `D ⋊ Δ`, and `normalFactorIdeal ρ`: its closed subgroup `D`.
* `normalFactorIdeal_le_identityComponent`: the identity component of every closed subgroup of `D ⋊ Δ` lies in `D`.
* `inlPreimage J`: the intersection of a closed subgroup `J` of `D ⋊ Δ` with `D`, as a closed subgroup of `D`.
* `semidirectMap f hf`: the homomorphism `D ⋊ Δ → D' ⋊ Δ` that is given by a homomorphism `D → D'` that commutes with
  `Δ`. If `D → D'` is a closed immersion, then so is `D ⋊ Δ → D' ⋊ Δ` (`semidirectMap_surjective`).
* `semidirectFst H Q`: the projection `D ⋊ Δ → D`, a homomorphism if `Δ` acts trivially on `D`.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### The closed subgroup `D` -/

section NormalFactor

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q]

/-- The affine group `D ⋊ Δ`, for an action `ρ` of the finite group `Δ` on `D`. -/
noncomputable abbrev semidirectGroup (ρ : Q →* Aut H.obj) : FiniteTypeCommHopfAlgCat.{u, u} K :=
  .of K (action ρ).coordinateHopfAlgebra

/-- The closed subgroup `D` of `D ⋊ Δ`. -/
noncomputable def normalFactorIdeal (ρ : Q →* Aut H.obj) : HopfIdeal K (semidirectGroup ρ) :=
  HopfIdeal.kerOfSurjective (action ρ).coordinateInl.hom (action ρ).coordinateInl_surjective

/-- The points of the subgroup `D` of `D ⋊ Δ` are the points of `D`. -/
theorem subgroupPoints_normalFactorIdeal (ρ : Q →* Aut H.obj) :
    subgroupPoints (normalFactorIdeal ρ) = (inl (φ := pointsAction ρ K)).range.map (semidirectPoint ρ K) := by
  refine (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ _ _).trans ?_
  rw [← MonoidHom.range_comp]
  exact congrArg MonoidHom.range (MonoidHom.ext fun x ↦ (ConstantGroup.semidirectPoint_inl ρ x).symm)

variable {ρ : Q →* Aut H.obj}

/-- The identity component of a closed subgroup `J` of `D ⋊ Δ` lies in `D`. -/
theorem normalFactorIdeal_le_identityComponent (J : HopfIdeal K (semidirectGroup ρ)) :
    normalFactorIdeal ρ ≤ J.identityComponent := by
  -- the projection to the finite constant group `Δ` is trivial on a connected group
  rw [show normalFactorIdeal ρ = _ from (action ρ).kerOfSurjective_coordinateInl, ← HopfIdeal.toIdeal_le_toIdeal,
    ← CommHopfAlgCat.mkQuotient_ker _ J.identityComponent]
  exact (kernelHopfIdeal_toIdeal_le_ker_iff _ _).2 (congrArg BialgHom.toAlgHom
    (ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected Q J.geometricallyConnected_identityComponent.connectedSpace
      ((CommHopfAlgCat.mkQuotient _ J.identityComponent).hom.comp (action ρ).coordinateRightHom.hom)))

/-- The **intersection with `D`** of a closed subgroup of `D ⋊ Δ`, as a closed subgroup of `D`: the preimage under the
inclusion of `D` in `D ⋊ Δ`. -/
noncomputable def inlPreimage (J : HopfIdeal K (semidirectGroup ρ)) : HopfIdeal K H :=
  J.map (action ρ).coordinateInl.hom

/-- An element of `D(K)` is a point of the intersection of `J` with `D` if and only if it is a point of `J`. -/
theorem mem_subgroupPoints_inlPreimage_iff {J : HopfIdeal K (semidirectGroup ρ)} {g : WithConv (H →ₐ[K] K)} :
    g ∈ subgroupPoints (inlPreimage J) ↔ semidirectPoint ρ K (inl g) ∈ subgroupPoints J := by
  rw [ConstantGroup.semidirectPoint_inl]
  exact mem_quotientPointsSubgroup_map_iff (action ρ).coordinateInl J (.of K K) g

/-- A closed subgroup `J` of `D ⋊ Δ` that is contained in `D` is the image of its intersection with `D` under the
inclusion of `D`. -/
theorem comapOfSurjective_inlPreimage {J : HopfIdeal K (semidirectGroup ρ)} (hJ : normalFactorIdeal ρ ≤ J) :
    (inlPreimage J).comapOfSurjective (action ρ).coordinateInl.hom (action ρ).coordinateInl_surjective = J :=
  (HopfIdeal.comapOfSurjective_map _ _ _).trans (sup_eq_left.2 hJ)

/-- A property of affine groups that is invariant under isomorphisms holds for a closed subgroup `J` of `D ⋊ Δ` that is
contained in `D` if and only if it holds for `J` as a closed subgroup of `D`. -/
theorem prop_quotient_inlPreimage_iff (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} K))
    [P.IsClosedUnderIsomorphisms] {J : HopfIdeal K (semidirectGroup ρ)} (hJ : normalFactorIdeal ρ ≤ J) :
    P (FiniteTypeCommHopfAlgCat.quotient H (inlPreimage J)) ↔
      P (FiniteTypeCommHopfAlgCat.quotient (semidirectGroup ρ) J) := by
  rw [← prop_quotient_comapOfSurjective_iff (H := semidirectGroup ρ) (action ρ).coordinateInl
    (action ρ).coordinateInl_surjective P (inlPreimage J), comapOfSurjective_inlPreimage hJ]

/-- The points of a closed subgroup `J` of `D ⋊ Δ` that is contained in `D` are the points of `J` as a closed subgroup
of `D`. -/
theorem map_subgroupPoints_inlPreimage {J : HopfIdeal K (semidirectGroup ρ)} (hJ : normalFactorIdeal ρ ≤ J) :
    (subgroupPoints (inlPreimage J)).map ((semidirectPoint ρ K).comp inl) = subgroupPoints J := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact mem_subgroupPoints_inlPreimage_iff.1 hg
  · obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := (subgroupPoints_normalFactorIdeal ρ).le (subgroupPoints_antitone hJ hx)
    exact ⟨g, mem_subgroupPoints_inlPreimage_iff.2 hx, rfl⟩

/-- For a closed subgroup `J` of `D ⋊ Δ` that is contained in `D`, the intersection with `D` is compatible with
conjugation by the points of `D`. -/
theorem inlPreimage_conjugate {J : HopfIdeal K (semidirectGroup ρ)} (hJ : normalFactorIdeal ρ ≤ J)
    (g : WithConv (H →ₐ[K] K)) :
    inlPreimage (J.conjugate (semidirectPoint ρ K (inl g))) = (inlPreimage J).conjugate g := by
  have h := HopfIdeal.conjugate_comapOfSurjective (inlPreimage J) (action ρ).coordinateInl.hom
    (action ρ).coordinateInl_surjective g
  rw [comapOfSurjective_inlPreimage hJ] at h
  rw [ConstantGroup.semidirectPoint_inl, BialgHom.mapDomain_apply]
  exact (congrArg inlPreimage h).trans (HopfIdeal.map_comapOfSurjective _ _ _)

end NormalFactor

/-! ### The homomorphism of semidirect products of a homomorphism that commutes with `Δ` -/

section SemidirectMap

open scoped MonoidalCategory TensorProduct

variable {K : Type u} [CommRing K] {H H' : _root_.CommHopfAlgCat.{u} K} {Q : Type u} [Finite Q]

/-- The elements of `O(Δ) ⊗ O(D)` are the functions from `Δ` to `O(D)`, naturally in `D`. -/
private theorem coordinateRingTensorAlgEquiv_map (f : H' ⟶ H) (t : ConstantGroup.coordinateRing K Q ⊗[K] H') (q : Q) :
    ConstantGroup.coordinateRingTensorAlgEquiv K Q H (Algebra.TensorProduct.map
      (AlgHom.id K (ConstantGroup.coordinateRing K Q)) (f.hom : H' →ₐ[K] H) t) q =
        f.hom (ConstantGroup.coordinateRingTensorAlgEquiv K Q H' t q) := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a x => simp

/-- The elements of `O(D) ⊗ O(Δ)` are the functions from `Δ` to `O(D)`, naturally in `D`. -/
private theorem tensorCoordinateRingAlgEquiv_map (f : H' ⟶ H) (t : H' ⊗[K] ConstantGroup.coordinateRing K Q) (q : Q) :
    ConstantGroup.tensorCoordinateRingAlgEquiv K K H Q (Algebra.TensorProduct.map
      (f.hom : H' →ₐ[K] H) (AlgHom.id K (ConstantGroup.coordinateRing K Q)) t) q =
        f.hom (ConstantGroup.tensorCoordinateRingAlgEquiv K K H' Q t q) := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a x => simp

variable [Group Q] {ρ : Q →* Aut H} {ρ' : Q →* Aut H'} (f : H' ⟶ H)
  (hf : ∀ q, (ρ' q).asIso.hom ≫ f = f ≫ (ρ q).asIso.hom)

include hf in
/-- A homomorphism `D → D'` that commutes with the elements of `Δ` commutes with the actions of the affine group `Δ`. -/
private theorem action_hom_comp_grpObjMap : (action ρ).hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
    (CommHopfAlgCat.Hom.grpObjMap (𝟙 (_root_.CommHopfAlgCat.of K (ConstantGroup.coordinateRing K Q))) ⊗ₘ
      CommHopfAlgCat.Hom.grpObjMap f) ≫ (action ρ').hom := by
  have h (x : H') : ConstantGroup.coaction ρ (f.hom x) = Algebra.TensorProduct.map
      (AlgHom.id K (ConstantGroup.coordinateRing K Q)) (f.hom : H' →ₐ[K] H) (ConstantGroup.coaction ρ' x) := by
    apply (ConstantGroup.coordinateRingTensorAlgEquiv K Q H).injective
    ext q
    rw [coordinateRingTensorAlgEquiv_map, ConstantGroup.coordinateRingTensorAlgEquiv_coaction,
      ConstantGroup.coordinateRingTensorAlgEquiv_coaction]
    exact congr($(hf q⁻¹) x).symm
  rw [ConstantGroup.action_hom, ConstantGroup.action_hom]
  apply Quiver.Hom.unop_inj
  ext x
  simpa using h x

/-- The homomorphism `D ⋊ Δ → D' ⋊ Δ` of affine groups that is given by a homomorphism `D → D'` that commutes with
`Δ`. -/
noncomputable def semidirectMap : (action ρ').coordinateHopfAlgebra ⟶ (action ρ).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateMap (e := 𝟙 (_root_.CommHopfAlgCat.of K (ConstantGroup.coordinateRing K Q))) (f := f)
    (by exact action_hom_comp_grpObjMap f hf)

/-- On functions `(d, q) ↦ c(d, q)` the homomorphism `D ⋊ Δ → D' ⋊ Δ` is the homomorphism `D → D'` for every `q`. -/
private theorem semidirectProductAlgEquiv_semidirectMap (c : (action ρ').coordinateHopfAlgebra) (q : Q) :
    ConstantGroup.semidirectProductAlgEquiv ρ ((semidirectMap f hf).hom c) q =
      f.hom (ConstantGroup.semidirectProductAlgEquiv ρ' c q) := by
  rw [ConstantGroup.semidirectProductAlgEquiv_apply, ConstantGroup.semidirectProductAlgEquiv_apply, semidirectMap,
    GrpObj.Action.coordinateAlgEquiv_coordinateMap]
  exact tensorCoordinateRingAlgEquiv_map f _ q

/-- The homomorphism `D ⋊ Δ → D' ⋊ Δ` maps the point with the components `d` and `q` to the point with the components
`f(d)` and `q`. -/
theorem mapDomain_semidirectMap (x : WithConv (H →ₐ[K] K) ⋊[pointsAction ρ K] Q) :
    BialgHom.mapDomain (semidirectMap f hf).hom (semidirectPoint ρ K x) =
      semidirectPoint ρ' K ⟨BialgHom.mapDomain f.hom x.left, x.right⟩ := by
  ext c
  rw [mapDomain_apply_apply, ConstantGroup.ofConv_semidirectPoint_apply, ConstantGroup.ofConv_semidirectPoint_apply,
    semidirectProductAlgEquiv_semidirectMap, mapDomain_apply_apply]

/-- If `D → D'` is a closed immersion, then so is `D ⋊ Δ → D' ⋊ Δ`. -/
theorem semidirectMap_surjective (h : Function.Surjective f.hom) : Function.Surjective (semidirectMap f hf).hom :=
  fun d ↦ by
    choose c hc using fun q ↦ h (ConstantGroup.semidirectProductAlgEquiv ρ d q)
    refine ⟨(ConstantGroup.semidirectProductAlgEquiv ρ').symm c,
      (ConstantGroup.semidirectProductAlgEquiv ρ).injective (funext fun q ↦ ?_)⟩
    rw [semidirectProductAlgEquiv_semidirectMap, AlgEquiv.apply_symm_apply, hc]

end SemidirectMap

/-! ### The trivial action -/

section TrivialAction

variable {K : Type u} [CommRing K] (H : _root_.CommHopfAlgCat.{u} K) (Q : Type u) [Group Q] [Finite Q]

/-- If `Δ` is the trivial group, then the inclusion of `D` in `D ⋊ Δ` is an isomorphism. -/
private theorem bijective_coordinateInl :
    Function.Bijective (action (1 : PUnit.{u + 1} →* Aut H)).coordinateInl.hom := by
  rw [show ⇑(action (1 : PUnit.{u + 1} →* Aut H)).coordinateInl.hom =
    Equiv.funUnique PUnit H ∘ ConstantGroup.semidirectProductAlgEquiv 1 from
      funext fun c ↦ ConstantGroup.coordinateInl_apply 1 c]
  exact (Equiv.bijective _).comp (AlgEquiv.bijective _)

/-- If `Δ` acts trivially on `D`, then `D ⋊ Δ` is the product `D × Δ`. This is the **projection to `D`**, a homomorphism
of affine groups. With it the algebraic representations of `D` are algebraic representations of `D ⋊ Δ`. -/
noncomputable def semidirectFst : H ⟶ (action (1 : Q →* Aut H)).coordinateHopfAlgebra :=
  -- the homomorphism from `D ⋊ Δ` to the semidirect product with the trivial group, which is `D`
  _root_.CommHopfAlgCat.ofHom (BialgEquiv.ofBijective (action (1 : PUnit.{u + 1} →* Aut H)).coordinateInl.hom
    (by exact bijective_coordinateInl H)).symm.toBialgHom ≫ ConstantGroup.restrictActing 1 (1 : Q →* PUnit)

/-- The projection from `D ⋊ Δ` to `D` maps the point with the components `d` and `q` to `d`. -/
theorem mapDomain_semidirectFst (x : WithConv (H →ₐ[K] K) ⋊[pointsAction (1 : Q →* Aut H) K] Q) :
    BialgHom.mapDomain (semidirectFst H Q).hom (semidirectPoint 1 K x) = x.left := by
  ext c
  let e := BialgEquiv.ofBijective _ (bijective_coordinateInl H)
  have h := ConstantGroup.semidirectProductAlgEquiv_restrictActing (1 : PUnit.{u + 1} →* Aut H) (1 : Q →* PUnit)
    (e.symm c) x.right
  rw [mapDomain_apply_apply, ConstantGroup.ofConv_semidirectPoint_apply]
  exact congrArg _ (h.trans ((ConstantGroup.coordinateInl_apply _ _).symm.trans (e.apply_symm_apply c)))

end TrivialAction

end Functoriality
