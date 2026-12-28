/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
public import Functoriality.Lemmas.PinnedLieAlgebra
import Functoriality.Lemmas.ChevalleyGroup
import Functoriality.Lemmas.ChevalleyMatricesExistence
import Functoriality.Lemmas.PinnedAutomorphisms
import Functoriality.Lemmas.PinnedIsomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Construction of the dual group

Every absolute root datum `D` has a dual group (`DualGroup.nonempty_of_absoluteRootData`).

*Proof.* The dual root datum of `D` has Chevalley matrices over `ℂ` (`exists_chevalleyMatrices`), and these give a
pinned connected reductive group whose simple roots are the simple coroots of `D`
(`ChevalleyMatrices.exists_isPinnedBy`, `exists_isPinnedBy_of_absoluteRootData`).

An element `σ` of the Galois group permutes the simple coroots of `D` and the simple roots of `D` in the same way. So it
comes from an automorphism of the pinned group (`IsPinnedBy.exists_comapOfIso_eq_reindex`, from the isomorphism theorem
`IsPinnedBy.exists_iso_of_addEquiv`). This automorphism is unique, because only the identity fixes the pinning
(`comapOfIso_injective`). Hence the automorphisms for all `σ` form an action, and the elements that act trivially on the
root datum act trivially on the group. They form an open subgroup.
-/

@[expose] public section

open TauCeti CategoryTheory Module

universe u

namespace Functoriality

section Pinned

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {A : CommHopfAlgCat.{u} k} [Algebra.FiniteType k A]
  {r : ℕ} {S : Type*}

omit [CharZero k] [IsAlgClosed k] in
/-- The simple roots of a pinned group can be numbered in another way. -/
theorem IsPinnedBy.comp_equiv {T : SplitMaximalTorus k A r} {B : HopfIdeal k A} {a : S → ULift.{u} (Fin r) →₀ ℤ}
    {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} {e : S → Dual k (Bialgebra.CotangentSpace k A)}
    (h : IsPinnedBy T B a c e) {S' : Type*} (p : S' ≃ S) :
    IsPinnedBy T B (fun i ↦ a (p i)) (fun i ↦ c (p i)) fun i ↦ e (p i) where
  reductive := h.reductive
  isBorelOver := h.isBorelOver
  borel_le := h.borel_le
  isSimpleRoot_iff χ := (h.isSimpleRoot_iff χ).trans
    ⟨fun ⟨i, hi⟩ ↦ ⟨p.symm i, by rw [p.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ ↦ ⟨p i, hi⟩⟩
  apply_self i := h.apply_self (p i)
  linearIndependent := h.linearIndependent.comp p p.injective
  reflection i := h.reflection (p i)
  rootVector_mem i := h.rootVector_mem (p i)
  rootVector_ne_zero i := h.rootVector_ne_zero (p i)

/-- **Pinned automorphisms.** An automorphism `w` of the characters that permutes the simple roots and the simple
coroots of a pinned group comes from an automorphism of the group that respects the pinning. -/
theorem IsPinnedBy.exists_comapOfIso_eq_reindex [Finite S] [Algebra.Smooth k A] {P : Pinning k A r}
    {a : S → ULift.{u} (Fin r) →₀ ℤ} {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
    {e : S → Dual k (Bialgebra.CotangentSpace k A)} (h : IsPinnedBy P.torus P.borel a c e)
    (he : ∀ i (hi : P.torus.IsSimpleRoot P.borel (a i)), P.rootVector ⟨a i, hi⟩ = e i)
    (w : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) (p : S ≃ S) (ha : ∀ i, w (a i) = a (p i))
    (hc : ∀ i χ, c (p i) (w χ) = c i χ) :
    ∃ E : A ≅ A, P.comapOfIso E = P.reindex w := by
  obtain ⟨E, hE, hB, hv⟩ := h.exists_iso_of_addEquiv (h.comp_equiv p.symm) w
    (fun i ↦ by rw [ha, p.apply_symm_apply]) (fun i χ ↦ by rw [← hc (p.symm i) χ, p.apply_symm_apply])
  refine ⟨E, Pinning.ext_rootVector ?_ ?_ fun χ h₁ h₂ ↦ ?_⟩
  · refine SplitMaximalTorus.ext ?_
    rw [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
      SplitMaximalTorus.reindex_coordinateMap]
    exact hE
  · refine HopfIdeal.ext fun x ↦ ?_
    rw [Pinning.comapOfIso_borel, HopfIdeal.mem_comapOfSurjective, Pinning.reindex_borel]
    exact hB x
  · obtain ⟨i, rfl⟩ := (h.isSimpleRoot_iff χ).mp ((P.isSimpleRoot_comapOfIso_iff E _).mp h₁)
    rw [Pinning.comapOfIso_rootVector, Pinning.reindex_rootVector, he, hv, ← he]
    · refine congrArg P.rootVector (Subtype.ext ?_)
      exact (w.symm_apply_eq.mpr (by rw [ha, p.apply_symm_apply])).symm
    · exact (h.isSimpleRoot_iff _).mpr ⟨_, rfl⟩

end Pinned

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- The cocharacters in a root datum form a finitely generated group. -/
private theorem finite_cocharacters_of_absoluteRootData (D : AbsoluteRootData G ι X Y) : Module.Finite ℤ Y := by
  have hX : Module.Finite ℤ X := Module.Finite.equiv D.characterEquiv.symm
  exact .of_injective D.rootDatum.flip.toLinearMap D.rootDatum.flip.toPerfPair.injective

/-- **The split group with the dual root datum.** For every absolute root datum there is a pinned connected reductive
group over `ℂ` whose simple roots are the simple coroots, and whose simple coroots are the simple roots. -/
theorem exists_isPinnedBy_of_absoluteRootData (D : AbsoluteRootData G ι X Y) :
    ∃ (r : ℕ) (φ : Y ≃+ (ULift.{0} (Fin r) →₀ ℤ)) (A : CommHopfAlgCat.{0} ℂ) (_ : Algebra.FiniteType ℂ A)
      (T : SplitMaximalTorus ℂ A r) (B : HopfIdeal ℂ A)
      (e : D.base.support → Dual ℂ (Bialgebra.CotangentSpace ℂ A)),
      IsPinnedBy T B (fun i : D.base.support ↦ φ (D.rootDatum.coroot i))
        (fun i ↦ (D.rootDatum.root' i).toAddMonoidHom.comp φ.symm.toAddMonoidHom) e := by
  have := D.finite_index
  have hY := finite_cocharacters_of_absoluteRootData D
  let P := D.rootDatum.flip
  let b : P.Base := D.base.flip
  have : Module.IsReflexive ℤ Y := .of_isPerfPair D.rootDatum.flip.toLinearMap
  have : P.IsReduced := D.rootDatum.flip_isReduced
  let φ : Y ≃+ (ULift.{0} (Fin (finrank ℤ Y)) →₀ ℤ) :=
    (Module.finBasis ℤ Y).repr.toAddEquiv.trans (Finsupp.domCongr Equiv.ulift.symm)
  obtain ⟨n, ⟨M⟩⟩ := exists_chevalleyMatrices ℂ P b
  -- a function on the cocharacters that is positive on the positive coroots
  let ψ : Y →+ ℤ := (D.rootDatum.toLinearMap (twoWeylVector D.rootDatum D.base)).toAddMonoidHom
  have hψ (i) : ψ (P.root i) = 2 * b.height i := coroot'_twoWeylVector_eq_two_mul_height_flip D.rootDatum D.base i
  have hpos (i) : 0 < ψ (φ.symm (φ (P.root i))) ↔ b.IsPos i := by
    rw [φ.symm_apply_apply, hψ, RootPairing.Base.isPos_iff]
    omega
  refine ⟨_, φ, (M.map φ).exists_isPinnedBy (fun i ↦ ?_) (fun i ↦ ?_) (ψ.comp φ.symm.toAddMonoidHom) (fun i ↦ ?_)
    (D.base.support : Set ι) (fun i ↦ ?_) ?_⟩
  · exact (congrArg (P.coroot' i) (φ.symm_apply_apply _)).trans (P.root_coroot_two i)
  · rw [RootPairing.root_reflectionPerm_self, map_neg]
  · refine fun h ↦ b.height_ne_zero i ?_
    have h' : ψ (φ.symm (φ (P.root i))) = 0 := h
    rw [φ.symm_apply_apply, hψ] at h'
    omega
  · refine (mem_support_iff_isPos_and_forall_ne_add (P := P) (b := b)).trans
      (and_congr (hpos i).symm (forall₂_congr fun j l ↦ imp_congr (hpos j).symm (imp_congr (hpos l).symm ?_)))
    exact not_congr (φ.injective.eq_iff.symm.trans (by rw [map_add φ]))
  · let g : ((ULift.{0} (Fin (finrank ℤ Y)) →₀ ℤ) →+ ℤ) →ₗ[ℤ] (Y →ₗ[ℤ] ℤ) := AddMonoidHom.toIntLinearMap
      { toFun := fun c ↦ (c.comp φ.toAddMonoidHom).toIntLinearMap
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    refine LinearIndependent.of_comp g ?_
    convert D.base.linearIndepOn_root.linearIndependent.map' D.rootDatum.toLinearMap
      (LinearMap.ker_eq_bot.mpr (LinearMap.IsPerfPair.bijective_left _).injective) using 1
    exact funext fun i ↦ LinearMap.ext fun y ↦ congrArg (D.rootDatum.root' i) (φ.symm_apply_apply y)

/-- **A dual group exists for every absolute root datum.** The Galois group permutes the simple roots, and by the
isomorphism theorem every such permutation comes from exactly one pinned automorphism. -/
theorem DualGroup.nonempty_of_absoluteRootData (D : AbsoluteRootData G ι X Y) : Nonempty (DualGroup D) := by
  have := D.finite_index
  obtain ⟨r, φ, A, hA, T, B, e₀, h₀⟩ := exists_isPinnedBy_of_absoluteRootData D
  have := h₀.reductive.smooth
  obtain ⟨P, rfl, rfl⟩ := T.exists_pinning h₀.reductive h₀.isBorelOver h₀.borel_le
  have hs (i : D.base.support) : P.torus.IsSimpleRoot P.borel (φ (D.rootDatum.coroot i)) :=
    (h₀.isSimpleRoot_iff _).mpr ⟨i, rfl⟩
  have h : IsPinnedBy P.torus P.borel (fun i : D.base.support ↦ φ (D.rootDatum.coroot i))
      (fun i ↦ (D.rootDatum.root' i).toAddMonoidHom.comp φ.symm.toAddMonoidHom) fun i ↦ P.rootVector ⟨_, hs i⟩ :=
    { h₀ with
      rootVector_mem := fun i ↦ P.rootVector_mem ⟨_, hs i⟩
      rootVector_ne_zero := fun i h ↦ one_ne_zero (P.smul_rootVector_injective ⟨_, hs i⟩
        ((smul_eq_zero_of_right 1 h).trans (smul_eq_zero_of_right 0 h).symm)) }
  let w (σ : Field.absoluteGaloisGroup F) : (ULift.{0} (Fin r) →₀ ℤ) ≃+ (ULift.{0} (Fin r) →₀ ℤ) :=
    φ.symm.trans ((DistribMulAction.toAddEquiv Y (RootPairing.dualGaloisAction D.galoisAction σ)).trans φ)
  have hE (σ) : ∃ E : A ≅ A, P.comapOfIso E = P.reindex (w σ) := by
    let g := RootPairing.dualGaloisAction D.galoisAction σ
    let p : D.base.support ≃ D.base.support :=
      D.base.flip.basedAutSupportPerm ⟨g, D.dualGaloisAction_mem_basedAut_flip σ⟩
    have hp (i : D.base.support) : (p i : ι) = g.indexEquiv i :=
      RootPairing.Base.coe_basedAutSupportPerm_apply (b := D.base.flip) ⟨g, D.dualGaloisAction_mem_basedAut_flip σ⟩ i
    refine h.exists_comapOfIso_eq_reindex (fun i hi ↦ rfl) (w σ) p (fun i ↦ ?_) (fun i χ ↦ ?_)
    · change φ (g • φ.symm (φ (D.rootDatum.coroot i))) = φ (D.rootDatum.coroot (p i))
      rw [φ.symm_apply_apply, hp]
      exact congrArg φ (RootPairing.Equiv.root_indexEquiv_eq_smul (P := D.rootDatum.flip) i g).symm
    · change D.rootDatum.flip.coroot' (p i) (φ.symm (φ (g • φ.symm χ))) = D.rootDatum.flip.coroot' i (φ.symm χ)
      rw [φ.symm_apply_apply, RootPairing.coroot'_smul, hp, Equiv.symm_apply_apply]
  choose E hE using hE
  have hw₁ : w 1 = AddEquiv.refl _ := by
    refine AddEquiv.ext fun x ↦ ?_
    change φ (RootPairing.dualGaloisAction D.galoisAction 1 • φ.symm x) = x
    rw [map_one, one_smul, φ.apply_symm_apply]
  have hw₂ (σ τ) : w (σ * τ) = (w τ).trans (w σ) := by
    refine AddEquiv.ext fun x ↦ ?_
    change φ (RootPairing.dualGaloisAction D.galoisAction (σ * τ) • φ.symm x) =
      φ (RootPairing.dualGaloisAction D.galoisAction σ • φ.symm
        (φ (RootPairing.dualGaloisAction D.galoisAction τ • φ.symm x)))
    rw [map_mul, mul_smul, φ.symm_apply_apply]
  -- a pinned automorphism is determined by its effect on the characters
  have hE₁ (σ) (hσ : w σ = AddEquiv.refl _) : E σ = Iso.refl A :=
    comapOfIso_injective P <| by
      change P.comapOfIso _ = P.comapOfIso _
      rw [hE, hσ, Pinning.reindex_refl, Pinning.comapOfIso_refl]
  let action : Field.absoluteGaloisGroup F →* Aut A :=
    { toFun := fun σ ↦ .of (E σ)
      map_one' := Aut.ext (hE₁ 1 hw₁)
      map_mul' := fun σ τ ↦ Aut.ext <| comapOfIso_injective P <| by
        change P.comapOfIso (E (σ * τ)) = P.comapOfIso (E τ ≪≫ E σ)
        rw [← Pinning.comapOfIso_comapOfIso, hE, hE, Pinning.comapOfIso_reindex, hE, Pinning.reindex_reindex, hw₂] }
  exact ⟨{
    coord := A
    rank := r
    pinning := P
    charEquiv := φ
    isSimpleRoot_iff := fun y ↦ (h.isSimpleRoot_iff _).trans
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.2, φ.injective hi⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i, hi⟩, congrArg φ hy⟩⟩
    reflection_mem_weylGroup := fun i hi ↦ by
      obtain ⟨v, hv, hvW⟩ := h.reflection ⟨i, hi⟩
      convert hvW using 2
      refine AddEquiv.ext fun χ ↦ ?_
      rw [hv]
      change φ (D.rootDatum.coreflection i (φ.symm χ)) = _
      rw [RootPairing.coreflection_apply, map_sub, map_zsmul, φ.apply_symm_apply]
      rfl
    action := action
    isOpen_ker_action := by
      refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) D.isOpen_ker_dualGaloisAction
      refine Aut.ext (hE₁ σ (AddEquiv.ext fun x ↦ ?_))
      change φ (RootPairing.dualGaloisAction D.galoisAction σ • φ.symm x) = x
      rw [MonoidHom.mem_ker.mp hσ, one_smul, φ.apply_symm_apply]
    comapOfIso_action := hE }⟩

end Functoriality
