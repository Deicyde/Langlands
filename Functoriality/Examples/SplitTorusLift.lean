/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Hom
public import Functoriality.Examples.SplitTorusSatake
public import Functoriality.Statement
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Admissible
import Functoriality.Automorphic.Character
import Functoriality.Group.Density
import Functoriality.IsomorphismInvariance
import Functoriality.Local.Hyperspecial
import Functoriality.Local.HyperspecialTorus
import Functoriality.Weil.Frobenius
import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Functorial lifts between split tori

Let `T = 𝔾ₘⁿ` be the split torus over a global function field `F`. Since `T(𝔸)` is commutative, every automorphic
representation of it is the one-dimensional representation through a character `χ` of `T(𝔸)`, up to isomorphism
(`IsAutomorphic.exists_equiv_ofLinearCharacter`). This file describes the global definitions in the statement of the
main theorem in terms of `χ`.

* `isAutomorphic_splitTorus_iff`: the representation through `χ` is automorphic exactly if `χ` has an open kernel and is
  trivial on `T(F)`.
* `isHyperspecial_splitTorus_iff`: the group `T(𝒪_v)` of integral points is the only hyperspecial subgroup of `T(F_v)`.
* `standardSubgroup_splitTorusPinnedForm`: the standard compact open subgroup of `T(F_v)`, given by the pinned form of
  `T`, is the group `T(𝒪_v)`.
* `isUnramifiedAt_splitTorus`: the split torus is unramified at every place.
* `isGoodPlace_splitTorus_iff`: a place is good for `χ` and an L-homomorphism `r` exactly if `χ`, `r` and the target
  group are unramified there.
* `isSatakeParameterAt_splitTorus_iff`: if `χ` is unramified at a place, then its only Satake parameter there is
  `t ⋊ Φ` for the parameter `t` of the local component of `χ`. Otherwise there is none.
* `isFunctorialLift_splitTorus_iff`: an automorphic character `χ'` of a second split torus is a functorial lift of `χ`
  along `r` exactly if at every good place it is unramified and `r` sends the parameter of `χ` to the parameter of `χ'`.
* `isFunctorialLift_id_splitTorus`: every automorphic representation of a split torus is a functorial lift of itself
  along the identity of the L-group.

A functorial lift has a vector that is fixed by the product of the groups `T(𝒪_v)` over all good places. For a character
`χ'` this follows from the conditions at the single places: the kernel of `χ'` is open, so it is closed, and it contains
the product if it contains all the factors (`Points.mem_of_forall_ofLocal_toLocal_mem`).
-/

@[expose] public section

open TauCeti WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

section IntegralPoints

/-- The group `T(𝒪_v)` of integral points is the only **hyperspecial** subgroup of `T(F_v)`. -/
theorem isHyperspecial_splitTorus_iff {K : Subgroup (Points (splitTorus F n) v.Completion)} :
    IsHyperspecial (splitTorus F n) v K ↔ K = splitTorusIntegralPoints n v :=
  ⟨fun hK ↦ hK.eq_of_splitTorus ((SplitTorus.splitTorus_coordinateRing F _).baseChange _)
    isHyperspecial_splitTorusIntegralPoints, fun h ↦ h ▸ isHyperspecial_splitTorusIntegralPoints⟩

/-- A point of the split torus is integral exactly if all characters have integral values at it. -/
private theorem mem_splitTorusIntegralPoints_iff_forall {g : Points (splitTorus F n) v.Completion} :
    g ∈ splitTorusIntegralPoints n v ↔ ∀ m : ULift.{0} (Fin n) →₀ ℤ,
      g.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) ∈ v.completionPlace.integers := by
  obtain ⟨c, rfl⟩ := (SplitTorus.pointsMulEquiv (R := F)).symm.surjective g
  have hc (m : ULift.{0} (Fin n) →₀ ℤ) : ((SplitTorus.pointsMulEquiv (R := F)).symm c).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) = (m.prod fun i a ↦ c i ^ a : v.Completionˣ) := by
    rw [SplitTorus.pointsMulEquiv_symm_apply, ofConv_toConv, DiagonalizableGroup.point_single_one,
      freeAbelianCharEquiv_symm_apply_ofAdd]
  refine mem_splitTorusIntegralPoints_iff.trans (.trans ?_
    (forall_congr' fun m ↦ iff_of_eq (congrArg (· ∈ v.completionPlace.integers) (hc m)).symm))
  simp only [MulEquiv.apply_symm_apply, v.completionPlace.mem_integers_iff_ord_nonneg]
  refine ⟨fun h m ↦ ?_, fun h i ↦ ?_⟩
  · exact ((v.completionPlace.mem_unitGroup_iff_ord_eq_zero _).mp (Subgroup.prod_mem _ fun i _ ↦
      zpow_mem ((v.completionPlace.mem_unitGroup_iff_ord_eq_zero _).mpr (h i)) _)).ge
  · have h₁ := h (Finsupp.single i 1)
    have h₂ := h (Finsupp.single i (-1))
    rw [Finsupp.prod_single_index (zpow_zero _)] at h₁ h₂
    rw [zpow_one] at h₁
    rw [zpow_neg_one, Units.val_inv_eq_inv_val, Place.ord_inv] at h₂
    omega

/-- The point of the split torus over `k` that corresponds to a point `g` of `T(F_v)` has the same values as `g`. -/
private theorem splitPoint_splitTorusPinnedForm (i : PlaceEmbedding v) (g : Points (splitTorus F n) v.Completion)
    (m : Multiplicative (ULift.{0} (Fin n) →₀ ℤ)) :
    ((splitTorusPinnedForm k F n).splitPoint i g).ofConv (MonoidAlgebra.single m (1 : k)) =
      algebraMap v.Completion (AlgebraicClosure v.Completion) (g.ofConv (MonoidAlgebra.single m (1 : F))) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  have : IsScalarTower k (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ ((i.restrictScalars k).commutes x).symm
  have h : splitTorusEquiv k F n (1 ⊗ₜ MonoidAlgebra.single m (1 : k)) = 1 ⊗ₜ MonoidAlgebra.single m (1 : F) := by
    rw [splitTorusEquiv_one_tmul]
    simp
  refine (AlgHom.baseChangePointsMulEquiv_symm_apply _ _).trans
    ((DFunLike.congr_fun (congrArg ofConv (BialgEquiv.mapDomainMulEquiv_apply _ _)) _).trans
      ((BialgHom.mapDomain_apply_apply _ _ _).trans ((congrArg _ h).trans
        ((AlgHom.baseChangePointsMulEquiv_apply_tmul _ _ _).trans ?_))))
  rw [one_smul, AlgHom.mapValue_apply]
  rfl

/-- The **standard compact open subgroup** of the split torus at a place `v` is the group `T(𝒪_v)` of integral
points. -/
theorem standardSubgroup_splitTorusPinnedForm (v : Place k F) :
    (splitTorusPinnedForm k F n).standardSubgroup v = splitTorusIntegralPoints n v := by
  have h (i : PlaceEmbedding v) : (AlgHom.mapValue (H := (splitTorusPinnedForm k F n).split)
      (PinnedForm.closureIntegers v).val).range.comap ((splitTorusPinnedForm k F n).splitPoint i) =
        splitTorusIntegralPoints n v := by
    ext g
    -- the ring of integers is integrally closed
    have h (m : ULift.{0} (Fin n) →₀ ℤ) : ((splitTorusPinnedForm k F n).splitPoint i g).ofConv
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : k)) ∈ PinnedForm.closureIntegers v ↔
          g.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) ∈ v.completionPlace.integers :=
      (iff_of_eq (congrArg (· ∈ PinnedForm.closureIntegers v) (splitPoint_splitTorusPinnedForm i g _))).trans
        ((isIntegral_algebraMap_iff (R := v.completionPlace.integers) (A := v.Completion)
          (B := AlgebraicClosure v.Completion)).trans
            (IsIntegrallyClosed.isIntegral_iff.trans ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hy ↦ ⟨⟨_, hy⟩, rfl⟩⟩))
    refine .trans ⟨?_, fun hm ↦ ?_⟩
      (mem_splitTorusIntegralPoints_iff_forall.trans (forall_congr' fun m ↦ (h m).symm)).symm
    · rintro ⟨p, hp⟩ m
      rw [← hp, AlgHom.mapValue_apply]
      exact (p.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : k))).2
    · let p : MonoidAlgebra k (Multiplicative (ULift.{0} (Fin n) →₀ ℤ)) →ₐ[k] AlgebraicClosure v.Completion :=
        ((splitTorusPinnedForm k F n).splitPoint i g).ofConv
      refine ⟨toConv (p.codRestrict (PinnedForm.closureIntegers v) fun a ↦ ?_), AlgHom.mapValue_apply _ _⟩
      induction a using MonoidAlgebra.induction_on with
      | of m => exact hm m
      | add a b ha hb => exact (map_add p a b).symm ▸ add_mem ha hb
      | smul r a ha => exact (map_smul p r a).symm ▸ Subalgebra.smul_mem _ ha r
  have : Nonempty (PlaceEmbedding v) := ⟨IsAlgClosed.lift⟩
  rw [PinnedForm.standardSubgroup, iInf_congr h, iInf_const]

end IntegralPoints

variable [IsGlobalFunctionField k F] {χ : Points (splitTorus F n) (Adele k F) →* ℂˣ}

/-- The one-dimensional representation through a character `χ` of `T(𝔸)` is **automorphic** exactly if `χ` has an open
kernel and is trivial on `T(F)`. -/
theorem isAutomorphic_splitTorus_iff : IsAutomorphic (Representation.ofLinearCharacter χ) ↔
    IsSmoothCharacter χ ∧ ∀ γ : Points (splitTorus F n) F, χ (Points.rational k _ γ) = 1 := by
  refine ⟨fun h ↦ ⟨isSmooth_ofLinearCharacter_iff.mp h.isAdmissible.toIsSmooth, fun γ ↦ ?_⟩,
    fun h ↦ isAutomorphic_ofLinearCharacter h.1 h.2⟩
  -- the group is commutative, so automorphic forms are also invariant under right translation by `T(F)`
  obtain ⟨S, hS, f, hf⟩ := h.exists_quotient
  obtain ⟨φ, hφ⟩ := hf 1
  have hγ : S.toRepresentation (Points.rational k _ γ) φ = φ := Subtype.ext (funext fun x ↦
    (congrArg φ.1 (mul_comm x _)).trans ((hS φ φ.2).left_invariant γ x))
  have h' := Representation.IntertwiningMap.isIntertwining _ _ f (Points.rational k _ γ) φ
  rw [hγ, hφ, Representation.ofLinearCharacter_apply, mul_one] at h'
  exact Units.ext h'.symm

section GoodPlaces

/-- The split torus is unramified at every place. -/
theorem isUnramifiedAt_splitTorus (v : Place k F) : IsUnramifiedAt (splitTorusRootData F n) v where
  exists_isBorelOver := ⟨⊥,
    (isBorelOver_iff_eq_bot_of_torus ((SplitTorus.splitTorus_coordinateRing F _).baseChange _).torus).mpr rfl⟩
  galoisAction_eq_one w _ := by rw [splitTorusRootData_galoisAction, one_apply]

/-- A place is **good** for the character `χ` of `T(𝔸)` and an L-homomorphism `r` exactly if the target group, `r` and
`χ` are unramified there. -/
theorem isGoodPlace_splitTorus_iff {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X]
    [AddCommGroup Y] {D : AbsoluteRootData H ι X Y} {Hd : DualGroup D} {r : LHom k (splitTorusDualGroup F n) Hd} :
    IsGoodPlace r (Representation.ofLinearCharacter χ) v ↔ IsUnramifiedAt D v ∧
      (∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w) ∧
        IsUnramifiedCharacter (χ.comp (Points.ofLocal _ v)) := by
  refine ⟨fun h ↦ ⟨h.target, h.lHom, ?_⟩, fun ⟨hH, hr, h⟩ ↦ ⟨isUnramifiedAt_splitTorus v, hH, hr,
    _, isHyperspecial_splitTorusIntegralPoints, 1, one_ne_zero, fun g hg ↦ ?_⟩⟩
  · obtain ⟨K, hK, z, hz, hfix⟩ := h.exists_fixed
    obtain rfl := isHyperspecial_splitTorus_iff.mp hK
    exact isUnramifiedCharacter_splitTorus_iff.mpr fun g hg ↦ Units.ext ((mul_eq_right₀ hz).mp
      ((Representation.ofLinearCharacter_apply χ _ z).symm.trans (hfix g hg)))
  · have h : χ (Points.ofLocal _ v g) = 1 := isUnramifiedCharacter_splitTorus_iff.mp h g hg
    rw [Representation.ofLinearCharacter_apply, h, Units.val_one, one_mul]

/-- For the identity of the L-group, a place is **good** exactly if the character `χ` is unramified there. -/
theorem isGoodPlace_id_splitTorus_iff :
    IsGoodPlace (LHom.id (splitTorusDualGroup F n)) (Representation.ofLinearCharacter χ) v ↔
      IsUnramifiedCharacter (χ.comp (Points.ofLocal _ v)) :=
  isGoodPlace_splitTorus_iff.trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨isUnramifiedAt_splitTorus v, fun _ _ ↦ rfl, h⟩⟩

/-- **The Satake parameters of a character of `T(𝔸)`**: if `χ` is unramified at the place `v`, then the element `t ⋊ Φ`
for the parameter `t` of its component at `v` is the only Satake parameter at `v`. Otherwise there is none. -/
theorem isSatakeParameterAt_splitTorus_iff {Φ : GeometricFrobenius v} {x : (splitTorusDualGroup F n).LGroup k}
    {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameterAt (splitTorusDualGroup F n) (Representation.ofLinearCharacter χ) Φ x ↔
      IsUnramifiedCharacter (χ.comp (Points.ofLocal _ v)) ∧ x = inl ((splitTorusDualGroup F n).torusPoint
        (splitTorusParameter (χ.comp (Points.ofLocal _ v)) ϖ)) * inr Φ.element := by
  rw [← isSatakeParameter_splitTorus_iff hϖ, ← Representation.ofLinearCharacter_comp]
  have : Representation.IsIrreducible ((Representation.ofLinearCharacter χ).comp (Points.ofLocal _ v)) := by
    rw [Representation.ofLinearCharacter_comp]
    infer_instance
  constructor
  · rintro ⟨W, _, _, σ, ⟨_, _, f, hf⟩, hx⟩
    exact hx.of_equiv (f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf))
  · refine fun hx ↦ ⟨ℂ, _, _, _, ⟨this, ?_, .id _, fun h ↦ one_ne_zero (α := ℂ) (DFunLike.congr_fun h 1)⟩, hx⟩
    rw [Representation.ofLinearCharacter_comp] at hx ⊢
    exact isSmooth_ofLinearCharacter_iff.mpr (isSmoothCharacter_iff.mpr (Subgroup.isOpen_mono
      (isUnramifiedCharacter_splitTorus_iff.mp ((isSatakeParameter_splitTorus_iff hϖ).mp hx).1)
        isHyperspecial_splitTorusIntegralPoints.isOpen))

end GoodPlaces

section Lifts

/-- A character of `T(𝔸)` with open kernel that is unramified at all places in `S` is trivial on the level subgroup
`∏_{v ∈ S} T(𝒪_v)`. -/
theorem apply_eq_one_of_mem_level_splitTorus {S : Set (Place k F)} (hχ : IsSmoothCharacter χ)
    (h : ∀ v ∈ S, IsUnramifiedCharacter (χ.comp (Points.ofLocal _ v))) {g : Points (splitTorus F n) (Adele k F)}
    (hg : g ∈ (splitTorusPinnedForm k F n).level S) : χ g = 1 := by
  -- the kernel of `χ` is closed, and it contains all local components of `g`
  refine MonoidHom.mem_ker.mp (Points.mem_of_forall_ofLocal_toLocal_mem
    (Subgroup.isClosed_of_isOpen _ (isSmoothCharacter_iff.mp hχ)) fun v ↦ ?_)
  by_cases hv : v ∈ S
  · exact isUnramifiedCharacter_splitTorus_iff.mp (h v hv) _ (standardSubgroup_splitTorusPinnedForm v ▸ hg.1 v hv)
  · rw [hg.2 v hv, map_one]
    exact one_mem _

omit [IsGlobalFunctionField k F] in
/-- The completion at a place has a uniformizer. -/
private theorem exists_ord_eq_one (v : Place k F) : ∃ ϖ : v.Completionˣ, v.completionPlace.ord (ϖ : v.Completion) = 1 :=
  let ⟨ϖ, hϖ⟩ := v.completionPlace.ord_surjective 1
  ⟨.mk0 ϖ (by rintro rfl; simp at hϖ), hϖ⟩

/-- **Functorial lifts between split tori**: let `χ` and `χ'` be characters of `T(𝔸)` and `T'(𝔸)`, for two split tori
`T` and `T'`, and let `r` be an L-homomorphism. The representation through `χ'` is a functorial lift of the one through
`χ` exactly if it is automorphic and if at every good place `χ'` is unramified and `r` sends the parameter `t ⋊ Φ` of
`χ` to the parameter `t' ⋊ Φ` of `χ'`. -/
theorem isFunctorialLift_splitTorus_iff {m : ℕ} {r : LHom k (splitTorusDualGroup F n) (splitTorusDualGroup F m)}
    {χ' : Points (splitTorus F m) (Adele k F) →* ℂˣ} :
    IsFunctorialLift (splitTorusPinnedForm k F m) r (Representation.ofLinearCharacter χ)
        (Representation.ofLinearCharacter χ') ↔
      IsAutomorphic (Representation.ofLinearCharacter χ') ∧
        ∀ v ∈ goodPlaces r (Representation.ofLinearCharacter χ), IsUnramifiedCharacter (χ'.comp (Points.ofLocal _ v)) ∧
          ∀ (Φ : GeometricFrobenius v) (ϖ : v.Completionˣ), v.completionPlace.ord (ϖ : v.Completion) = 1 →
            r.toMonoidHom (inl ((splitTorusDualGroup F n).torusPoint
              (splitTorusParameter (χ.comp (Points.ofLocal _ v)) ϖ)) * inr Φ.element) =
                inl ((splitTorusDualGroup F m).torusPoint
                  (splitTorusParameter (χ'.comp (Points.ofLocal _ v)) ϖ)) * inr Φ.element := by
  constructor
  · refine fun h ↦ ⟨h.isAutomorphic, fun v hv ↦ ?_⟩
    have h' (Φ : GeometricFrobenius v) {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :=
      (isSatakeParameterAt_splitTorus_iff hϖ).mp (h.map_parameter v hv Φ _
        ((isSatakeParameterAt_splitTorus_iff hϖ).mpr ⟨(isGoodPlace_splitTorus_iff.mp hv).2.2, rfl⟩))
    obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    obtain ⟨ϖ, hϖ⟩ := exists_ord_eq_one v
    exact ⟨(h' Φ hϖ).1, fun Φ ϖ hϖ ↦ (h' Φ hϖ).2⟩
  · refine fun ⟨h, h'⟩ ↦ ⟨h, h.isAdmissible, ⟨1, one_ne_zero, fun g hg ↦ ?_⟩, fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩
    · rw [Representation.ofLinearCharacter_apply, apply_eq_one_of_mem_level_splitTorus
        (isAutomorphic_splitTorus_iff.mp h).1 (fun v hv ↦ (h' v hv).1) hg, Units.val_one, one_mul]
    · obtain ⟨ϖ, hϖ⟩ := exists_ord_eq_one v
      exact ⟨_, (isSatakeParameterAt_splitTorus_iff hϖ).mpr ⟨(isGoodPlace_splitTorus_iff.mp hv).2.2, rfl⟩⟩
    · obtain ⟨ϖ, hϖ⟩ := exists_ord_eq_one v
      obtain ⟨-, rfl⟩ := (isSatakeParameterAt_splitTorus_iff hϖ).mp hx
      exact (isSatakeParameterAt_splitTorus_iff hϖ).mpr ⟨(h' v hv).1, (h' v hv).2 Φ ϖ hϖ⟩

/-- **The identity lift**: every automorphic representation of a split torus is a functorial lift of itself along the
identity of the L-group. -/
theorem isFunctorialLift_id_splitTorus {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (splitTorus F n) (Adele k F)) V} (hπ : IsAutomorphic π) :
    IsFunctorialLift (splitTorusPinnedForm k F n) (LHom.id (splitTorusDualGroup F n)) π π := by
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hπ.exists_equiv_ofLinearCharacter
  exact (isFunctorialLift_splitTorus_iff.mpr ⟨hχ, fun v hv ↦
    ⟨isGoodPlace_id_splitTorus_iff.mp hv, fun _ _ _ ↦ rfl⟩⟩).of_equiv e.symm e.symm

end Lifts

end Functoriality
