/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import Functoriality.Lemmas.CompletelyReducible
import Functoriality.Lemmas.EllipticSubgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# The Zariski closure of a parameter

Let `K` be a field with a topology, for example `ℚ̄_ℓ`, let `D` be an affine group of finite type over `K` with an
action of a finite group `Δ`, and let `η : Γ → Δ` be a continuous homomorphism. The image of a parameter `φ` over `η`
(`Functoriality.Dual.Parameter`) consists of `K`-points of the affine group `D ⋊ Δ`. This file defines its Zariski
closure, a closed subgroup of `D ⋊ Δ`, and describes the semisimple, the irreducible and the elliptic parameters by it.

* `LParameter.zariskiClosure`: the Zariski closure of the image, given by its Hopf ideal.
* `LParameter.zariskiClosure_comap`: restriction along a homomorphism with dense image does not change the Zariski
  closure.
* `LParameter.isSemisimple_congr`, `LParameter.isIrreducible_congr`, `LParameter.isElliptic_congr`: these properties
  depend only on the Zariski closure.

The other results are for a reductive group `D` over an algebraically closed field `K` of characteristic zero.

* `LParameter.isSemisimple_iff_reductive_zariskiClosure`: a parameter is semisimple if and only if the identity
  component of the Zariski closure of its image is reductive.
* `LParameter.IsSemisimple.mapDomain`: the pushforward of a semisimple parameter along a homomorphism `D → D'` that
  commutes with `Δ` is semisimple.
* `LParameter.isElliptic_iff_isIrreducible`: a parameter is elliptic if and only if it is irreducible.

The theorems on subgroups of `J(K)` for an affine group `J` that are used here are in
`Functoriality.Lemmas.CompletelyReducible` and `Functoriality.Lemmas.EllipticSubgroup`. They apply to `J = D ⋊ Δ`,
because this group is linearly reductive (`linearlyReductive_coordinateHopfAlgebra`): it is an extension of the finite
group `Δ` by the reductive group `D`, and the characteristic is zero.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005).
* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004).
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)
open scoped MonoidalCategory TensorProduct

namespace Functoriality

universe u

/-! ### The affine group `D ⋊ Δ` -/

/-- The affine group `D ⋊ Δ` is of finite type if `D` is. -/
instance finiteType_action_coordinateHopfAlgebra {K : Type u} [CommRing K] {H : _root_.CommHopfAlgCat.{u} K}
    [Algebra.FiniteType K H] {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) :
    Algebra.FiniteType K (action ρ).coordinateHopfAlgebra :=
  have : Algebra.FiniteType K (Q → H) := .trans (S := H) inferInstance inferInstance
  .equiv this (ConstantGroup.semidirectProductAlgEquiv ρ).symm

section Semidirect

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

/-- The homomorphism `D ⋊ Δ → D' ⋊ Δ` of affine groups that is given by a homomorphism `D → D'`. -/
private noncomputable def semidirectMap :
    (action ρ').coordinateHopfAlgebra ⟶ (action ρ).coordinateHopfAlgebra :=
  GrpObj.Action.coordinateMap (action_hom_comp_grpObjMap f hf)

/-- The homomorphism `D ⋊ Δ → D' ⋊ Δ` maps the point with the components `d` and `q` to the point with the components
`f(d)` and `q`. -/
private theorem mapDomain_semidirectMap (x : WithConv (H →ₐ[K] K) ⋊[pointsAction ρ K] Q) :
    BialgHom.mapDomain (semidirectMap f hf).hom (semidirectPoint ρ K x) =
      semidirectPoint ρ' K ⟨BialgHom.mapDomain f.hom x.left, x.right⟩ := by
  ext c
  rw [mapDomain_apply_apply, ConstantGroup.ofConv_semidirectPoint_apply, ConstantGroup.ofConv_semidirectPoint_apply,
    ConstantGroup.semidirectProductAlgEquiv_apply, ConstantGroup.semidirectProductAlgEquiv_apply, semidirectMap,
    GrpObj.Action.coordinateAlgEquiv_coordinateMap, mapDomain_apply_apply]
  exact congrArg x.left.ofConv (tensorCoordinateRingAlgEquiv_map f _ x.right)

end Semidirect

section LinearlyReductive

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q]

/-- The Hopf ideal of the closed subgroup `D` of `D ⋊ Δ`. -/
private noncomputable def normalFactor (ρ : Q →* Aut H.obj) :
    HopfIdeal K (_root_.CommHopfAlgCat.of K (action ρ).coordinateHopfAlgebra) :=
  HopfIdeal.kerOfSurjective (action ρ).coordinateInl.hom (action ρ).coordinateInl_surjective

/-- The subgroup `D` of `D ⋊ Δ` is normal: it is the kernel of the projection to `Δ`. -/
private theorem isNormal_normalFactor (ρ : Q →* Aut H.obj) : (normalFactor ρ).IsNormal := by
  rw [show normalFactor ρ = _ from (action ρ).kerOfSurjective_coordinateInl]
  exact isNormal_kernelHopfIdeal _

/-- The subgroup `D` of `D ⋊ Δ` is linearly reductive if `D` is reductive. -/
private theorem linearlyReductive_quotient_normalFactor [CharZero K] (hD : reductiveCommHopfAlgProperty K H)
    (ρ : Q →* Aut H.obj) :
    linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.quotient (.of K (action ρ).coordinateHopfAlgebra)
      (normalFactor ρ)) :=
  (linearlyReductiveCommHopfAlgProperty K).prop_of_iso
    ((action ρ).coordinateInl.quotientKerOfSurjectiveIso (action ρ).coordinateInl_surjective).symm
    hD.linearlyReductive

/-- The points of the subgroup `D` of `D ⋊ Δ`. -/
private theorem quotientPointsSubgroup_normalFactor (ρ : Q →* Aut H.obj) :
    quotientPointsSubgroup (.of K (action ρ).coordinateHopfAlgebra) (normalFactor ρ) (.of K K) =
      (inl (φ := pointsAction ρ K)).range.map (semidirectPoint ρ K) := by
  refine (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ _ _).trans ?_
  rw [← MonoidHom.range_comp]
  exact congrArg MonoidHom.range (MonoidHom.ext fun x ↦ (ConstantGroup.semidirectPoint_inl ρ x).symm)

/-- Let `K` be algebraically closed of characteristic zero. If `D` is reductive, then the affine group `D ⋊ Δ` is
linearly reductive. -/
theorem linearlyReductive_coordinateHopfAlgebra [IsAlgClosed K] [CharZero K] (hD : reductiveCommHopfAlgProperty K H)
    (ρ : Q →* Aut H.obj) : linearlyReductiveCommHopfAlgProperty K (action ρ).coordinateHopfAlgebra := by
  let J : FiniteTypeCommHopfAlgCat.{u, u} K := .of K (action ρ).coordinateHopfAlgebra
  have : IsReduced J := HopfAlgebra.isReduced_of_charZero K _
  have : (quotientPointsSubgroup J.obj (normalFactor ρ) (.of K K)).FiniteIndex := by
    rw [show quotientPointsSubgroup J.obj (normalFactor ρ) (.of K K) = _ from quotientPointsSubgroup_normalFactor ρ,
      range_inl_eq_ker_rightHom]
    exact .map_of_surjective _ (ConstantGroup.semidirectPoint_surjective ρ)
  exact .of_quotient_finiteIndex (H := J.obj) (normalFactor ρ) (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
    (linearlyReductive_quotient_normalFactor hD ρ)

end LinearlyReductive

namespace LParameter

/-! ### The Zariski closure of the image -/

section ZariskiClosure

variable {K : Type u} [Field K] [TopologicalSpace K] {H H' : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {ρ' : Q →* Aut H'.obj}
  {Γ Γ' : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {η : Γ →ₜ* Q} {η' : Γ' →ₜ* Q}

/-- The **Zariski closure of the image** of a parameter `φ`: the smallest closed subgroup of the affine group `D ⋊ Δ`
whose `K`-points contain all `(φ γ, η γ)` (`le_zariskiClosure_iff`). As in TauCeti, a closed subgroup is given by its
Hopf ideal, here the ideal of the functions on `D ⋊ Δ` that vanish at all `(φ γ, η γ)` (`mem_zariskiClosure_iff`). So
a larger ideal belongs to a smaller subgroup. -/
noncomputable def zariskiClosure (φ : LParameter ρ η K) :
    HopfIdeal K (FiniteTypeCommHopfAlgCat.of K (action ρ).coordinateHopfAlgebra) :=
  HopfIdeal.vanishingIdeal ((image φ).map (semidirectPoint ρ K))

variable {φ : LParameter ρ η K} {φ' : LParameter ρ η' K}

/-- The ideal of the Zariski closure consists of the functions on `D ⋊ Δ` that vanish at all points `(φ γ, η γ)`. -/
theorem mem_zariskiClosure_iff {c : (action ρ).coordinateHopfAlgebra} :
    c ∈ zariskiClosure φ ↔ ∀ γ, (semidirectPoint ρ K ⟨φ γ, η γ⟩).ofConv c = 0 := by
  refine (HopfIdeal.mem_vanishingIdeal _ c).trans
    ⟨fun h γ ↦ h ⟨_, Subgroup.mem_map_of_mem _ (mem_image_iff.2 ⟨γ, rfl, rfl⟩)⟩, ?_⟩
  rintro h ⟨_, x, hx, rfl⟩
  obtain ⟨γ, hl, hr⟩ := mem_image_iff.1 hx
  obtain rfl : x = ⟨φ γ, η γ⟩ := SemidirectProduct.ext hl.symm hr.symm
  exact h γ

/-- A closed subgroup of `D ⋊ Δ` contains the Zariski closure if and only if its `K`-points contain all
`(φ γ, η γ)`. -/
theorem le_zariskiClosure_iff {I : HopfIdeal K (FiniteTypeCommHopfAlgCat.of K (action ρ).coordinateHopfAlgebra)} :
    I ≤ zariskiClosure φ ↔ ∀ γ, semidirectPoint ρ K ⟨φ γ, η γ⟩ ∈
      quotientPointsSubgroup (.of K (action ρ).coordinateHopfAlgebra) I (.of K K) := by
  have h (γ : Γ) := mem_quotientPointsSubgroup_iff (.of K (action ρ).coordinateHopfAlgebra) I (.of K K)
    (semidirectPoint ρ K ⟨φ γ, η γ⟩)
  exact ⟨fun hI γ ↦ (h γ).2 fun c hc ↦ mem_zariskiClosure_iff.1 (hI hc) γ,
    fun hI c hc ↦ mem_zariskiClosure_iff.2 fun γ ↦ (h γ).1 (hI γ) c hc⟩

/-- The Zariski closure for a restriction of `φ` is a subgroup of the Zariski closure for `φ`. -/
theorem zariskiClosure_le_comap (φ : LParameter ρ η K) (f : Γ' →ₜ* Γ) :
    zariskiClosure φ ≤ zariskiClosure (φ.comap f) := fun c hc ↦
  mem_zariskiClosure_iff.2 fun γ ↦ by simpa using mem_zariskiClosure_iff.1 hc (f γ)

/-- **Restriction along a homomorphism with dense image does not change the Zariski closure**, for the parameters of a
locally compact group `Γ` and a discrete group `Δ`. This applies to the homomorphism from the Weil group of an open
subset of a curve to the fundamental group (`WeilGroupOutside.denseRange_toGalois`). -/
theorem zariskiClosure_comap [IsTopologicalRing K] [T1Space K] [DiscreteTopology Q] [WeaklyLocallyCompactSpace Γ]
    (φ : LParameter ρ η K) {f : Γ' →ₜ* Γ} (hf : DenseRange f) : zariskiClosure (φ.comap f) = zariskiClosure φ := by
  refine le_antisymm (fun c hc ↦ mem_zariskiClosure_iff.2 ?_) (zariskiClosure_le_comap φ f)
  have h₁ : Continuous fun p : WithConv (H →ₐ[K] K) × Q ↦
      p.1.ofConv (ConstantGroup.semidirectProductAlgEquiv ρ c p.2) :=
    continuous_prod_of_discrete_right.2 fun q ↦
      PointTopology.continuous_eval_ofConv (ConstantGroup.semidirectProductAlgEquiv ρ c q)
  have h : Continuous fun γ ↦ (semidirectPoint ρ K ⟨φ γ, η γ⟩).ofConv c := by
    simp only [ConstantGroup.ofConv_semidirectPoint_apply]
    exact h₁.comp ((continuous φ).prodMk η.continuous)
  exact isClosed_property hf (isClosed_singleton.preimage h) fun γ ↦ by simpa using mem_zariskiClosure_iff.1 hc γ

/-- Parameters whose images have the same Zariski closure have their images in the same closed subgroups. -/
private theorem map_image_le_iff (h : zariskiClosure φ = zariskiClosure φ')
    (I : HopfIdeal K (FiniteTypeCommHopfAlgCat.of K (action ρ).coordinateHopfAlgebra)) :
    (image φ).map (semidirectPoint ρ K) ≤ quotientPointsSubgroup (.of K (action ρ).coordinateHopfAlgebra) I (.of K K) ↔
      (image φ').map (semidirectPoint ρ K) ≤
        quotientPointsSubgroup (.of K (action ρ).coordinateHopfAlgebra) I (.of K K) := by
  rw [← HopfIdeal.le_vanishingIdeal_iff, ← HopfIdeal.le_vanishingIdeal_iff]
  exact iff_of_eq (congrArg (I ≤ ·) h)

/-- An element `g` centralizes the image of `φ` if and only if the image lies in the centralizer of `g`, which is a
closed subgroup. -/
private theorem mem_centralizer_image_iff {g : WithConv (H →ₐ[K] K) ⋊[pointsAction ρ K] Q} :
    g ∈ Subgroup.centralizer (image φ : Set (_ ⋊[pointsAction ρ K] Q)) ↔ (image φ).map (semidirectPoint ρ K) ≤
      quotientPointsSubgroup (.of K (action ρ).coordinateHopfAlgebra)
        (HopfIdeal.pointCentralizer {semidirectPoint ρ K g}) (.of K K) := by
  rw [HopfIdeal.quotientPointsSubgroup_pointCentralizer, Subgroup.map_le_iff_le_comap, Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, ← map_mul,
    (ConstantGroup.semidirectPoint_injective ρ).eq_iff]

/-- Whether a parameter is semisimple depends only on the Zariski closure of its image. -/
theorem isSemisimple_congr (h : zariskiClosure φ = zariskiClosure φ') : IsSemisimple φ ↔ IsSemisimple φ' := by
  simp only [isSemisimple_iff, Subgroup.isGCompletelyReducible_iff]
  refine forall_congr' fun l ↦ imp_congr ?_ (exists_congr fun p ↦ and_congr_right fun _ ↦ ?_)
  · rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact map_image_le_iff h _
  · rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of K K)]
    exact map_image_le_iff h _

/-- Whether a parameter is irreducible depends only on the Zariski closure of its image. -/
theorem isIrreducible_congr (h : zariskiClosure φ = zariskiClosure φ') : IsIrreducible φ ↔ IsIrreducible φ' := by
  refine forall_congr' fun l ↦ imp_congr_left ?_
  rw [dynamicParabolic, ← Subgroup.map_le_iff_le_comap, ← Subgroup.map_le_iff_le_comap,
    ← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact map_image_le_iff h _

/-- Whether a parameter is elliptic depends only on the Zariski closure of its image. -/
theorem isElliptic_congr (h : zariskiClosure φ = zariskiClosure φ') : IsElliptic φ ↔ IsElliptic φ' := by
  have hC : Subgroup.centralizer (image φ : Set (_ ⋊[pointsAction ρ K] Q)) =
      Subgroup.centralizer (image φ' : Set (_ ⋊[pointsAction ρ K] Q)) :=
    Subgroup.ext fun g ↦ by rw [mem_centralizer_image_iff, mem_centralizer_image_iff, map_image_le_iff h]
  have hE : (image φ).IsEllipticIn (inl (φ := pointsAction ρ K)).range ↔
      (image φ').IsEllipticIn (inl (φ := pointsAction ρ K)).range := by
    rw [Subgroup.isEllipticIn_def, hC, Subgroup.isEllipticIn_def]
  exact ⟨fun h' ↦ ⟨(isSemisimple_congr h).1 h'.1, hE.1 h'.2⟩, fun h' ↦ ⟨(isSemisimple_congr h).2 h'.1, hE.2 h'.2⟩⟩

variable [IsAlgClosed K] [CharZero K]

/-- **A parameter with reductive Zariski closure is semisimple.** Let `K` be algebraically closed of characteristic
zero. If the identity component of the Zariski closure of the image of `φ` is reductive, then `φ` is semisimple. This
holds for every affine group `D` of finite type. -/
theorem isSemisimple_of_reductive_zariskiClosure
    (h : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient _ (zariskiClosure φ).identityComponent)) :
    IsSemisimple φ :=
  isSemisimple_iff.2 <| isGCompletelyReducible_of_linearlyReductive (H := .of K (action ρ).coordinateHopfAlgebra) <|
    (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).2 <|
      HopfIdeal.reductive_quotient_identityComponent_iff.1 h

/-- **Semisimple parameters are those with reductive Zariski closure.** Let `D` be reductive, and let `K` be
algebraically closed of characteristic zero. Then `φ` is semisimple if and only if the identity component of the Zariski
closure of its image is reductive. -/
theorem isSemisimple_iff_reductive_zariskiClosure (hD : reductiveCommHopfAlgProperty K H) : IsSemisimple φ ↔
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient _ (zariskiClosure φ).identityComponent) := by
  refine ⟨fun h ↦ HopfIdeal.reductive_quotient_identityComponent_iff.2 ?_, isSemisimple_of_reductive_zariskiClosure⟩
  exact (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).1 <|
    linearlyReductive_quotient_vanishingIdeal (H := .of K (action ρ).coordinateHopfAlgebra)
      (linearlyReductive_coordinateHopfAlgebra hD ρ) (isSemisimple_iff.1 h)

/-- **Pushforward preserves semisimple parameters.** Let `D` be reductive, and let `K` be algebraically closed of
characteristic zero. Then the pushforward of a semisimple parameter along a homomorphism `D → D'` that commutes with
`Δ` is semisimple.

*Proof.* The image of the pushforward is the image under the homomorphism `D ⋊ Δ → D' ⋊ Δ`. The Zariski closure of the
image of `φ` is linearly reductive, and this homomorphism maps it to a completely reducible subgroup. -/
theorem IsSemisimple.mapDomain (h : IsSemisimple φ) (hD : reductiveCommHopfAlgProperty K H) (f : H'.obj ⟶ H.obj)
    (hf : ∀ q, (ρ' q).asIso.hom ≫ f = f ≫ (ρ q).asIso.hom) : IsSemisimple (mapDomain f hf φ) := by
  have h₁ := isGCompletelyReducible_map (H := .of K (action ρ).coordinateHopfAlgebra)
    (linearlyReductive_coordinateHopfAlgebra hD ρ) (isSemisimple_iff.1 h) (semidirectMap f hf).hom
  rw [Subgroup.map_map] at h₁
  rw [isSemisimple_iff, image_mapDomain, Subgroup.map_map]
  refine (congrArg (fun F ↦ ((image φ).map F).IsGCompletelyReducible) (MonoidHom.ext fun x ↦ ?_)).mp h₁
  exact mapDomain_semidirectMap f hf x

end ZariskiClosure

/-! ### Irreducible parameters are elliptic -/

section Elliptic

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [TopologicalSpace K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj}
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {φ : LParameter ρ η K}

/-- **Irreducible parameters are elliptic** if `D` is reductive and `K` is algebraically closed of characteristic zero.
The converse `IsElliptic.isIrreducible` holds for every affine group `D` over an infinite field.

*Proof.* This is `isEllipticIn_of_le_parabolic` for the affine group `D ⋊ Δ` and its normal subgroup `D`, because `P_λ`
is the whole group only if `λ` is central in `D ⋊ Δ`. -/
theorem IsIrreducible.isElliptic (hD : reductiveCommHopfAlgProperty K H) (h : IsIrreducible φ) : IsElliptic φ := by
  refine ⟨h.isSemisimple hD, ?_⟩
  have he : (ConstantGroup.semidirectPointsMulEquiv ρ K : _ →* _) = semidirectPoint ρ K :=
    MonoidHom.ext (ConstantGroup.semidirectPointsMulEquiv_apply ρ)
  rw [← Subgroup.isEllipticIn_map_iff (ConstantGroup.semidirectPointsMulEquiv ρ K), he,
    ← quotientPointsSubgroup_normalFactor]
  refine isEllipticIn_of_le_parabolic (H := .of K (action ρ).coordinateHopfAlgebra) (isNormal_normalFactor ρ)
    (fun L _ hL ↦ ?_) (linearlyReductive_coordinateHopfAlgebra hD ρ) (linearlyReductive_quotient_normalFactor hD ρ)
  -- the cocharacters of `D ⋊ Δ` are those of `D`
  obtain ⟨l, rfl⟩ := (ConstantGroup.cocharacter_comp_coordinateInl_bijective ρ).2 L
  exact (dynamicParabolic_eq_top_iff_levi_eq_top hD).1 (h l (Subgroup.map_le_iff_le_comap.1 hL))

/-- **Elliptic is the same as irreducible** if `D` is reductive and `K` is algebraically closed of characteristic
zero. -/
theorem isElliptic_iff_isIrreducible (hD : reductiveCommHopfAlgProperty K H) : IsElliptic φ ↔ IsIrreducible φ :=
  ⟨IsElliptic.isIrreducible, IsIrreducible.isElliptic hD⟩

end Elliptic

end LParameter

end Functoriality
