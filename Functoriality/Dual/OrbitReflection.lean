/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
import Functoriality.Dual.PinnedHom
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Lemmas.DivisibleCharacters
import Functoriality.Lemmas.OrbitReflections
import Functoriality.Lemmas.PinnedReflection
import Functoriality.Local.ChangeOfFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Perm.Basic

/-!
# Reflections in a coset of the dual torus

Let `Ĝ` be the dual group of a reductive group over a global function field with the root datum `D`, and let `Y` be the
lattice of cocharacters in `D`. The elements of `Y` are the characters of the dual torus, so a homomorphism `τ : Y → ℂˣ`
gives a point `t_τ` of the dual torus. We study the conjugation with elements of `Ĝ` on the elements `t_τ ⋊ w` of the
L-group, for a fixed element `w` of the Weil group. This element acts on `Y` by an automorphism of finite order that
permutes the simple coroots.

## Main results

* `DualGroup.exists_conj_of_forall_smul_eq`: if `τ` and `τ'` have the same values on the elements of `Y` that are fixed
  by `w`, then `t_τ ⋊ w` and `t_τ' ⋊ w` are conjugate by an element of the dual torus.
* `DualGroup.exists_conj_of_orbitSum`: let `β` be the sum of the coroots in the orbit of a simple coroot `α^∨` under
  `w`, and let `c` be an integer with `c * ⟨α, β⟩ = 2`. If `τ' y = τ (y - c ⟨α, y⟩ β)` for all elements `y` of `Y` that
  are fixed by `w`, then `t_τ ⋊ w` and `t_τ' ⋊ w` are conjugate under `Ĝ`.
* `DualGroup.exists_reflectionPoint`: the point `n` of `Ĝ` that is used for the second result. It is fixed by the action
  of `w`. If `τ` is invariant under `w`, then `n` conjugates `t_τ` to such a point `t_τ'`.

The point `n` comes from the theorem on reflections in pinned groups (`IsPinnedBy.exists_reflectionPoint`). For the
second result we first replace `τ` by a homomorphism that is invariant under `w` and has the same values on the fixed
elements of `Y`. This is possible by the first result.

The coroots of `D` are the roots of the root datum `D.rootDatum.flip`. So the number `⟨α i, y⟩` appears in the
statements as `D.rootDatum.flip.coroot' i y`, and the sum `β` as `D.rootDatum.flip.orbitSum`.
-/

@[expose] public section

open CategoryTheory SemidirectProduct TauCeti

namespace Functoriality.DualGroup

attribute [local instance] DualGroup.finiteType DualGroup.smooth

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type}
  [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y}

/-! ### The reflection for an orbit of simple coroots -/

/-- On the torus of the pinning the action of the Galois group is given by its action on `Y`. -/
private theorem coordinateMap_comp_action (Gd : DualGroup D) (s : Field.absoluteGaloisGroup F) :
    Gd.pinning.torus.coordinateMap.hom.comp (Gd.action s).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom ℂ (Gd.charEquiv.symm.trans ((DistribMulAction.toAddEquiv Y
        (RootPairing.dualGaloisAction D.galoisAction s)).trans Gd.charEquiv)).toAddMonoidHom.toMultiplicative).comp
          Gd.pinning.torus.coordinateMap.hom := by
  have h := congrArg (fun P ↦ P.torus.coordinateMap.hom) (Gd.comapOfIso_action s)
  simp only [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
    SplitMaximalTorus.reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom] at h
  exact h

/-- The sum of the roots in an orbit is invariant under the action on `Y`. -/
private theorem sum_root'_smul [Finite ι] (s : Field.absoluteGaloisGroup F) (i : ι) (y : Y) :
    ∑ j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i,
        D.rootDatum.root' j (RootPairing.dualGaloisAction D.galoisAction s • y) =
      ∑ j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i, D.rootDatum.root' j y := by
  refine (Finset.sum_equiv (D.galoisAction s).indexEquiv
    (fun _ ↦ RootPairing.indexEquiv_mem_orbitIndices_iff.symm) fun j _ ↦ ?_).symm
  have h := RootPairing.Equiv.coroot'_weightEquiv (RootPairing.Equiv.autFlip D.rootDatum (D.galoisAction s)) j y
  rw [RootPairing.Equiv.indexEquiv_autFlip] at h
  rw [RootPairing.dualGaloisAction_apply]
  exact h.symm

/-- The sum of the root vectors for the simple coroots in an orbit is invariant under the action on the dual group. -/
private theorem dualCotangentMap_action_sum_rootVector [Finite ι] (Gd : DualGroup D) (s : Field.absoluteGaloisGroup F)
    {i : ι} {O : Finset D.base.support}
    (hO : ∀ j : D.base.support, j ∈ O ↔ (j : ι) ∈ D.rootDatum.orbitIndices (D.galoisAction s) i) :
    Derivation.dualCotangentMap (Gd.action s).asIso.hom.hom (∑ j ∈ O, Gd.rootVector j.2) =
      ∑ j ∈ O, Gd.rootVector j.2 := by
  rw [map_sum]
  refine (Finset.sum_equiv (D.base.basedAutSupportPerm ⟨_, D.galoisAction_mem_basedAut s⟩) (fun j ↦ ?_)
    fun j _ ↦ ?_).symm
  · rw [hO, hO, RootPairing.Base.coe_basedAutSupportPerm_apply]
    exact RootPairing.indexEquiv_mem_orbitIndices_iff.symm
  · have h (l : D.base.support) (hl : (l : ι) = (D.galoisAction s).indexEquiv j) : Gd.rootVector j.2 =
        Derivation.dualCotangentMap (Gd.action s).asIso.hom.hom (Gd.rootVector l.2) := by
      obtain ⟨_, hl'⟩ := l
      subst hl
      exact (Gd.dualCotangentMap_action_rootVector s j.2 hl').symm
    exact h _ (RootPairing.Base.coe_basedAutSupportPerm_apply ..)

/-- If `τ` is invariant under the action on `Y`, then it has the same value at all coroots in an orbit. -/
private theorem apply_coroot_eq [Finite ι] {s : Field.absoluteGaloisGroup F} {τ : Multiplicative Y →* ℂˣ}
    (hτ : ∀ y, τ (.ofAdd (RootPairing.dualGaloisAction D.galoisAction s • y)) = τ (.ofAdd y)) {i j : ι}
    (hj : j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i) :
    τ (.ofAdd (D.rootDatum.coroot j)) = τ (.ofAdd (D.rootDatum.coroot i)) := by
  refine (Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fun j ↦ τ (.ofAdd (D.rootDatum.coroot j)))
    (RootPairing.mem_orbitIndices.1 hj) fun l ↦ ?_).symm
  rw [← RootPairing.dualGaloisRepresentation_coroot, RootPairing.dualGaloisRepresentation_apply]
  exact hτ _

/-- For an invariant homomorphism `τ` and a fixed element `y`, the sum over the orbit can be taken over the coroots
instead of the roots. -/
private theorem apply_sub_sum_smul_coroot [Finite ι] {s : Field.absoluteGaloisGroup F} {τ : Multiplicative Y →* ℂˣ}
    (hτ : ∀ y, τ (.ofAdd (RootPairing.dualGaloisAction D.galoisAction s • y)) = τ (.ofAdd y)) (i : ι) (c : ℤ) {y : Y}
    (hy : RootPairing.dualGaloisAction D.galoisAction s • y = y) :
    τ (.ofAdd (y - (c * ∑ j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i, D.rootDatum.root' j y) •
        D.rootDatum.coroot i)) =
      τ (.ofAdd (y - (c * D.rootDatum.flip.coroot' i y) •
        D.rootDatum.flip.orbitSum (RootPairing.dualGaloisAction D.galoisAction s) i)) := by
  rw [RootPairing.dualGaloisAction_apply] at hy
  have h (j) (hj : j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i) :
      D.rootDatum.root' j y = D.rootDatum.root' i y :=
    RootPairing.coroot'_eq_of_mem_orbitIndices (P := D.rootDatum.flip)
      (σ := RootPairing.Equiv.autFlip D.rootDatum (D.galoisAction s)) (by rwa [RootPairing.orbitIndices_autFlip])
      (LinearMap.mem_fixedSubmodule_iff.2 hy)
  rw [Finset.sum_congr rfl h, Finset.sum_const, RootPairing.dualGaloisAction_apply, RootPairing.orbitSum_autFlip,
    ofAdd_sub, ofAdd_sub, map_div, map_div, ofAdd_zsmul, ofAdd_zsmul, ofAdd_sum, map_zpow, map_zpow, map_prod,
    Finset.prod_congr rfl fun j ↦ apply_coroot_eq hτ, Finset.prod_const, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul,
    mul_left_comm, RootPairing.flip_coroot']

/-- **The reflection for an orbit of simple coroots, as an element of the dual group.** Let `s` be an element of the
Galois group, let `β` be the sum of the coroots in the orbit of a simple coroot `α i^∨` under `s`, and let `c` be an
integer with `c * ⟨α i, β⟩ = 2`. Then the dual group has a point `n` with the following properties. It is fixed by the
action of `s`. If a homomorphism `τ : Y → ℂˣ` is invariant under `s`, then the conjugation with `n` maps the point `t_τ`
of the dual torus to a point `t_τ'` with `τ' y = τ (y - c ⟨α i, y⟩ β)` for all elements `y` of `Y` that are fixed by
`s`. -/
theorem exists_reflectionPoint [Finite ι] (Gd : DualGroup D) (s : Field.absoluteGaloisGroup F) {i : ι}
    (hi : i ∈ D.base.support) {c : ℤ} (hc : c * D.rootDatum.flip.coroot' i
      (D.rootDatum.flip.orbitSum (RootPairing.dualGaloisAction D.galoisAction s) i) = 2) :
    ∃ n : Gd.Points, BialgHom.mapDomain (Gd.action s).asIso.hom.hom n = n ∧
      ∀ τ : Multiplicative Y →* ℂˣ,
        (∀ y, τ (.ofAdd (RootPairing.dualGaloisAction D.galoisAction s • y)) = τ (.ofAdd y)) →
        ∃ τ' : Multiplicative Y →* ℂˣ, n * Gd.torusPoint τ * n⁻¹ = Gd.torusPoint τ' ∧
          ∀ y : Y, RootPairing.dualGaloisAction D.galoisAction s • y = y →
            τ' (.ofAdd y) = τ (.ofAdd (y - (c * D.rootDatum.flip.coroot' i y) •
              D.rootDatum.flip.orbitSum (RootPairing.dualGaloisAction D.galoisAction s) i)) := by
  classical
  -- the orbit as a set of simple roots, and sums over it
  let O := (D.rootDatum.orbitIndices (D.galoisAction s) i).subtype (· ∈ D.base.support)
  have hO (j : D.base.support) : j ∈ O ↔ (j : ι) ∈ D.rootDatum.orbitIndices (D.galoisAction s) i := Finset.mem_subtype
  have hiO : ⟨i, hi⟩ ∈ O := (hO _).2 (D.rootDatum.self_mem_orbitIndices _ i)
  have hsum (f : ι → ℤ) : ∑ j ∈ O, f j = ∑ j ∈ D.rootDatum.orbitIndices (D.galoisAction s) i, f j :=
    Finset.sum_subtype_of_mem f fun j hj ↦ D.base.orbitIndices_subset_support
      (RootPairing.Base.mem_basedAut_iff_forall_mem_support.1 (D.galoisAction_mem_basedAut s)) hi hj
  -- the simple coroots of the dual group are the simple roots of the root datum
  have hroot (l : ι) (y : Y) : ((D.rootDatum.root' l).toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom)
      (Gd.charEquiv y) = D.rootDatum.root' l y := congrArg (D.rootDatum.root' l) (Gd.charEquiv.symm_apply_apply y)
  have hm (j) (hj : j ∈ O) : c * ∑ l ∈ O, ((D.rootDatum.root' l).toAddMonoidHom.comp
      Gd.charEquiv.symm.toAddMonoidHom) (Gd.charEquiv (D.rootDatum.coroot j)) = 2 := by
    rw [Finset.sum_congr rfl fun (l : D.base.support) _ ↦ hroot l _, hsum fun l ↦ D.rootDatum.root' l _, ← hc,
      RootPairing.dualGaloisAction_apply, RootPairing.orbitSum_autFlip, map_sum]
    exact congrArg (c * ·) (sum_pairing_orbitIndices_eq (D.galoisAction s) ((hO j).1 hj)
      (D.rootDatum.self_mem_orbitIndices _ i))
  obtain ⟨n, hn, hn'⟩ := Gd.isPinnedBy.exists_reflectionPoint ⟨_, hiO⟩ hm
  refine ⟨n, hn _ _ (Gd.coordinateMap_comp_action s) (fun χ ↦ ?_) (Gd.dualCotangentMap_action_sum_rootVector s hO),
    fun τ hτ ↦ ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) ((hsum fun j ↦ D.rootDatum.root' j _).trans
      ((sum_root'_smul s i (Gd.charEquiv.symm χ)).trans (hsum fun j ↦ D.rootDatum.root' j _).symm))
    exact congrArg (D.rootDatum.root' j) (Gd.charEquiv.symm_apply_apply _)
  · let δ : Y →+ Y := AddMonoidHom.id Y - (zmultiplesHom Y (D.rootDatum.coroot i)).comp
      (c • ∑ j ∈ O, (D.rootDatum.root' j).toAddMonoidHom)
    have hδ (y : Y) : δ y = y - (c * ∑ j ∈ O, D.rootDatum.root' j y) • D.rootDatum.coroot i := by
      simp [δ]
    refine ⟨τ.comp δ.toMultiplicative, ?_, fun y hy ↦ ?_⟩
    · -- the points of the dual torus as points of the torus of the pinning
      have h (τ : Multiplicative Y →* ℂˣ) (y : Y) :
          τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom (.ofAdd (Gd.charEquiv y)) = τ (.ofAdd y) :=
        congrArg (fun y ↦ τ (.ofAdd y)) (Gd.charEquiv.symm_apply_apply y)
      refine hn' (τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom)
        ((τ.comp δ.toMultiplicative).comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom) _ hiO
        (fun j hj ↦ by rw [h, h, apply_coroot_eq hτ ((hO j).1 hj)]) fun χ ↦ ?_
      obtain ⟨y, rfl⟩ := Gd.charEquiv.surjective χ
      rw [Finset.sum_congr rfl fun (l : D.base.support) _ ↦ hroot l y, ← map_zsmul, ← map_sub, h, h]
      exact congrArg (fun y ↦ τ (.ofAdd y)) (hδ y)
    · refine (congrArg (fun y ↦ τ (.ofAdd y)) (hδ y)).trans ?_
      rw [hsum fun j ↦ D.rootDatum.root' j y, apply_sub_sum_smul_coroot hτ i c hy]

/-! ### Conjugacy in a coset of the dual torus -/

variable [IsGlobalFunctionField k F]

/-- **Points of the dual torus with the same values on the fixed cocharacters.** Let `w` be an element of the Weil
group. If `τ` and `τ'` have the same values on the elements of `Y` that are fixed by `w`, then the elements `t_τ ⋊ w`
and `t_τ' ⋊ w` of the L-group are conjugate by a point of the dual torus. -/
theorem exists_conj_of_forall_smul_eq (Gd : DualGroup D) (w : WeilGroup k F) {τ τ' : Multiplicative Y →* ℂˣ}
    (h : ∀ y : Y, RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w) • y = y →
      τ' (.ofAdd y) = τ (.ofAdd y)) :
    ∃ g : Gd.Points, (inl (Gd.torusPoint τ') * inr w : Gd.LGroup k) =
      inl g * (inl (Gd.torusPoint τ) * inr w) * (inl g)⁻¹ := by
  let φ : Multiplicative Y →* Multiplicative Y := (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y
    (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹))).toMonoidHom
  have hφ (y : Multiplicative Y) (hy : φ y = y) : (τ' / τ) y = 1 := by
    have hy' : RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹ • y.toAdd = y.toAdd := hy
    rw [map_inv, inv_smul_eq_iff] at hy'
    exact div_eq_one.2 (h y.toAdd hy'.symm)
  -- the quotient of `τ'` and `τ` is of the form `y ↦ σ y / σ (φ y)`
  obtain ⟨σ, hσ⟩ := exists_forall_div_eq_of_forall_eq_one φ hφ
  have h₁ : σ * τ = τ' * σ.comp φ := MonoidHom.ext fun y ↦ div_eq_div_iff_mul_eq_mul.1 (hσ y)
  have h₂ : (inl (Gd.torusPoint σ) * inl (Gd.torusPoint τ) : Gd.LGroup k) =
      inl (Gd.torusPoint τ') * (inr w * inl (Gd.torusPoint σ) * (inr w)⁻¹) := by
    rw [Gd.inr_mul_inl_torusPoint_mul_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, h₁]
  refine ⟨Gd.torusPoint σ, ?_⟩
  rw [← mul_assoc, h₂]
  group

/-- **Conjugation with the reflection for an orbit of simple coroots.** Let `w` be an element of the Weil group, let
`β` be the sum of the coroots in the orbit of a simple coroot `α i^∨` under `w`, and let `c` be an integer with
`c * ⟨α i, β⟩ = 2`. If `τ' y = τ (y - c ⟨α i, y⟩ β)` for all elements `y` of `Y` that are fixed by `w`, then the
elements `t_τ ⋊ w` and `t_τ' ⋊ w` of the L-group are conjugate by an element of the dual group. -/
theorem exists_conj_of_orbitSum [Finite ι] (Gd : DualGroup D) (w : WeilGroup k F) {i : ι} (hi : i ∈ D.base.support)
    {c : ℤ} (hc : c * D.rootDatum.flip.coroot' i (D.rootDatum.flip.orbitSum
      (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)) i) = 2)
    {τ τ' : Multiplicative Y →* ℂˣ}
    (h : ∀ y : Y, RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w) • y = y →
      τ' (.ofAdd y) = τ (.ofAdd (y - (c * D.rootDatum.flip.coroot' i y) • D.rootDatum.flip.orbitSum
        (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)) i))) :
    ∃ g : Gd.Points, (inl (Gd.torusPoint τ') * inr w : Gd.LGroup k) =
      inl g * (inl (Gd.torusPoint τ) * inr w) * (inl g)⁻¹ := by
  let φ := RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)
  have hφ : φ ^ Nat.card (RootPairing.dualGaloisAction D.galoisAction).range = 1 := congrArg Subtype.val
    (pow_card_eq_one' (x := (RootPairing.dualGaloisAction D.galoisAction).rangeRestrict (WeilGroup.toGalois k F w)))
  have : HasUniqueRoots (Multiplicative Y) :=
    Function.Injective.hasUniqueRoots (AddEquiv.toMultiplicative Gd.charEquiv).toMonoidHom
      (AddEquiv.toMultiplicative Gd.charEquiv).injective
  -- a homomorphism `τ₁` that is invariant under `w` and has the same values as `τ` on the fixed elements
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := exists_invariant_forall_eq
    (φ := (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y φ)).toMonoidHom) Nat.card_pos.ne'
    (fun y ↦ (congrFun (smul_iterate φ _) y.toAdd).trans (by rw [hφ, one_smul]; rfl)) τ
  obtain ⟨g₁, hg₁⟩ := Gd.exists_conj_of_forall_smul_eq w (τ := τ) (τ' := τ₁) fun y hy ↦ hτ₁' (.ofAdd y) hy
  -- the reflection commutes with `w`, and it conjugates `t_τ₁` to `t_τ₂`
  obtain ⟨n, hn, hn'⟩ := Gd.exists_reflectionPoint _ hi hc
  have hfix : n = CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w n :=
    (MulEquiv.symm_apply_eq _).1 ((CommHopfAlgCat.pointsAction_symm_apply ..).trans hn)
  have hcomm : Commute (inr w : Gd.LGroup k) (inl n) := by
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← map_inv, ← SemidirectProduct.inl_aut, ← hfix]
  obtain ⟨τ₂, h₂, hτ₂⟩ := hn' τ₁ fun y ↦ hτ₁ (.ofAdd y)
  have h₃ : (inl (Gd.torusPoint τ₂) * inr w : Gd.LGroup k) =
      inl n * (inl (Gd.torusPoint τ₁) * inr w) * (inl n)⁻¹ := by
    rw [← h₂, map_mul, map_mul, map_inv, mul_assoc _ (inl n)⁻¹, ← hcomm.inv_right.eq, ← mul_assoc, ← mul_assoc]
  -- the homomorphisms `τ₂` and `τ'` have the same values on the fixed elements
  obtain ⟨g₂, hg₂⟩ := Gd.exists_conj_of_forall_smul_eq w (τ := τ₂) (τ' := τ') fun y hy ↦ by
    have hO : φ • D.rootDatum.flip.orbitSum φ i = D.rootDatum.flip.orbitSum φ i :=
      D.rootDatum.flip.orbitSum_mem_fixedSubmodule φ i
    rw [h y hy, hτ₂ y hy]
    refine (hτ₁' (.ofAdd _) (congrArg Multiplicative.ofAdd ?_)).symm
    change φ • (y - _ • D.rootDatum.flip.orbitSum φ i) = y - _ • D.rootDatum.flip.orbitSum φ i
    rw [smul_sub, smul_comm, hO, hy]
  refine ⟨g₂ * n * g₁, ?_⟩
  rw [hg₂, h₃, hg₁, map_mul, map_mul]
  group

end Functoriality.DualGroup
