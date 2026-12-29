/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.AbsoluteRootDatum
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import Functoriality.Lemmas.PinningRootDatum
import Functoriality.Lemmas.RootDatumConjugacy
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Isomorphisms of based root data with Galois action

Absolute root data `D` of a reductive group over `F` (`TauCeti.AbsoluteRootData`) consist of a maximal torus, a root
datum with an identification of its weights with the characters of the torus, and a base. The Galois group acts on the
based root datum. The dual group and the L-group depend only on this action.

* `RootDataIso D₁ D₂` is an isomorphism between the based root data of `D₁` and `D₂` that respects the actions of the
  Galois group. The two groups may be different, for example inner forms of each other.
* `RootDataIso.IsInner`: for two absolute root data of the same group, the isomorphism is induced by conjugation by a
  point of the group over the algebraic closure.
* `exists_rootDataIso_isInner`: **two absolute root data of the same group are isomorphic**, by an inner isomorphism.
* `RootDataIso.IsInner.eq`: there is only one inner isomorphism. So all absolute root data of a group are canonically
  isomorphic.

*Proof of the existence.* The two maximal tori are conjugate over the algebraic closure, and after a change by an
element of the Weyl group the bases correspond to each other. The Galois actions on the characters of the two tori then
correspond to each other up to the Weyl group (`ActsThrough.mem_weylGroup`), and the action on the based root datum is
the only one in this class that preserves the base.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

universe u v w

variable {F X₁ X₂ X₃ : Type u} {ι₁ ι₂ ι₃ : Type v} {Y₁ Y₂ Y₃ : Type w} [Field F]
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₃] [AddCommGroup Y₃]

section RootDataIso

variable {G₁ G₂ G₃ : FiniteTypeCommHopfAlgCat.{u, u} F}

/-- An **isomorphism of based root data with Galois action** between absolute root data of two groups over `F`. -/
structure RootDataIso (D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁) (D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂) where
  /-- The isomorphism of the root data. -/
  equiv : D₁.rootDatum.Equiv D₂.rootDatum
  /-- The simple roots correspond to each other. -/
  mem_support_iff (i : ι₁) : equiv.indexEquiv i ∈ D₂.base.support ↔ i ∈ D₁.base.support
  /-- The actions of the Galois group correspond to each other. -/
  autCongr_galoisAction (σ : Field.absoluteGaloisGroup F) : equiv.autCongr (D₁.galoisAction σ) = D₂.galoisAction σ

namespace RootDataIso

variable {D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁} {D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂} {D₃ : AbsoluteRootData G₃ ι₃ X₃ Y₃}

/-- An isomorphism is determined by the isomorphism of the root data. -/
@[ext]
theorem ext {e e' : RootDataIso D₁ D₂} (h : e.equiv = e'.equiv) : e = e' := by
  cases e
  cases e'
  congr

/-- The identity. -/
@[simps]
def refl (D : AbsoluteRootData G₁ ι₁ X₁ Y₁) : RootDataIso D D where
  equiv := RootPairing.Equiv.id _
  mem_support_iff _ := Iff.rfl
  autCongr_galoisAction _ := by rw [RootPairing.Equiv.autCongr_id, MulEquiv.refl_apply]

/-- The inverse isomorphism. -/
noncomputable def symm (e : RootDataIso D₁ D₂) : RootDataIso D₂ D₁ where
  equiv := RootPairing.Equiv.symm _ _ e.equiv
  mem_support_iff i := by
    rw [← e.mem_support_iff]
    exact iff_of_eq (congrArg (· ∈ D₂.base.support) (e.equiv.indexEquiv.apply_symm_apply i))
  autCongr_galoisAction σ := by
    rw [← e.autCongr_galoisAction, ← MulEquiv.trans_apply, ← RootPairing.Equiv.autCongr_comp,
      RootPairing.Equiv.symm_comp_self, RootPairing.Equiv.autCongr_id, MulEquiv.refl_apply]

/-- The composite of two isomorphisms. -/
def trans (e : RootDataIso D₁ D₂) (e' : RootDataIso D₂ D₃) : RootDataIso D₁ D₃ where
  equiv := RootPairing.Equiv.comp e'.equiv e.equiv
  mem_support_iff i := (e'.mem_support_iff _).trans (e.mem_support_iff i)
  autCongr_galoisAction σ := by
    rw [RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply, e.autCongr_galoisAction, e'.autCongr_galoisAction]

/-- The isomorphism of the character lattices, for the characters in multiplicative notation. -/
noncomputable def characterMulEquiv (e : RootDataIso D₁ D₂) : Multiplicative X₁ ≃* Multiplicative X₂ :=
  AddEquiv.toMultiplicative e.equiv.weightEquiv.toAddEquiv

/-- The isomorphism of the cocharacter lattices. -/
noncomputable def cocharacterEquiv (e : RootDataIso D₁ D₂) : Y₁ ≃+ Y₂ :=
  e.equiv.coweightEquiv.symm.toAddEquiv

/-- The identity of the root data is the identity on characters. -/
@[simp]
theorem characterMulEquiv_refl (D : AbsoluteRootData G₁ ι₁ X₁ Y₁) :
    (refl D).characterMulEquiv = MulEquiv.refl (Multiplicative X₁) :=
  MulEquiv.ext fun _ ↦ rfl

/-- The map on characters is compatible with composition. -/
@[simp]
theorem characterMulEquiv_trans (e : RootDataIso D₁ D₂) (e' : RootDataIso D₂ D₃) :
    (e.trans e').characterMulEquiv = e.characterMulEquiv.trans e'.characterMulEquiv :=
  MulEquiv.ext fun _ ↦ rfl

/-- The map on characters is compatible with inverses. -/
@[simp]
theorem characterMulEquiv_symm (e : RootDataIso D₁ D₂) : e.symm.characterMulEquiv = e.characterMulEquiv.symm :=
  MulEquiv.ext fun _ ↦ rfl

/-- The map on cocharacters is compatible with inverses. -/
@[simp]
theorem cocharacterEquiv_symm (e : RootDataIso D₁ D₂) : e.symm.cocharacterEquiv = e.cocharacterEquiv.symm :=
  AddEquiv.ext fun _ ↦ (LinearEquiv.symm_apply_eq _).mpr (e.cocharacterEquiv.apply_symm_apply _).symm

/-- The isomorphism respects the pairing of characters and cocharacters. -/
theorem toLinearMap_weightEquiv_cocharacterEquiv (e : RootDataIso D₁ D₂) (x : X₁) (y : Y₁) :
    D₂.rootDatum.toLinearMap (e.equiv.weightEquiv x) (e.cocharacterEquiv y) = D₁.rootDatum.toLinearMap x y :=
  (e.equiv.toLinearMap_weightEquiv x _).trans (congrArg _ (e.equiv.coweightEquiv.apply_symm_apply y))

/-- The isomorphism carries coroots to coroots. -/
theorem cocharacterEquiv_coroot (e : RootDataIso D₁ D₂) (i : ι₁) :
    e.cocharacterEquiv (D₁.rootDatum.coroot i) = D₂.rootDatum.coroot (e.equiv.indexEquiv i) := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

/-- The isomorphism carries coreflections to coreflections. -/
theorem cocharacterEquiv_coreflection (e : RootDataIso D₁ D₂) (i : ι₁) (y : Y₁) :
    e.cocharacterEquiv (D₁.rootDatum.coreflection i y) =
      D₂.rootDatum.coreflection (e.equiv.indexEquiv i) (e.cocharacterEquiv y) := by
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  rw [RootPairing.Equiv.coweightEquiv_coreflection, Equiv.symm_apply_apply]
  exact congrArg _ (e.equiv.coweightEquiv.apply_symm_apply y).symm

/-- The isomorphism respects the actions of the Galois group on the cocharacters. -/
theorem cocharacterEquiv_dualGaloisAction_smul (e : RootDataIso D₁ D₂) (σ : Field.absoluteGaloisGroup F) (y : Y₁) :
    e.cocharacterEquiv (RootPairing.dualGaloisAction D₁.galoisAction σ • y) =
      RootPairing.dualGaloisAction D₂.galoisAction σ • e.cocharacterEquiv y := by
  rw [RootPairing.dualGaloisAction_apply, RootPairing.dualGaloisAction_apply, ← e.autCongr_galoisAction,
    RootPairing.Equiv.autFlip_smul_coweight, RootPairing.Equiv.autFlip_smul_coweight]
  refine ((LinearEquiv.symm_apply_eq _).mpr ?_).symm
  rw [RootPairing.Equiv.coweightEquiv_autCongr_apply]
  refine (congrArg e.equiv.coweightEquiv.symm ?_).symm
  refine (congrArg _ (e.equiv.coweightEquiv.apply_symm_apply _)).trans ?_
  exact (D₁.galoisAction σ).coweightEquiv.apply_symm_apply y

/-- The simple coroots correspond to each other. -/
theorem exists_mem_support_coroot_eq_iff (e : RootDataIso D₁ D₂) (y : Y₂) :
    (∃ i ∈ D₂.base.support, D₂.rootDatum.coroot i = y) ↔
      ∃ i ∈ D₁.base.support, D₁.rootDatum.coroot i = e.cocharacterEquiv.symm y := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ := e.equiv.indexEquiv.surjective i
    exact ⟨i, (e.mem_support_iff i).mp hi, e.cocharacterEquiv.eq_symm_apply.mpr (e.cocharacterEquiv_coroot i)⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨e.equiv.indexEquiv i, (e.mem_support_iff i).mpr hi,
      (e.cocharacterEquiv_coroot i).symm.trans (e.cocharacterEquiv.eq_symm_apply.mp h)⟩

end RootDataIso

end RootDataIso

/-! ### Two absolute root data of the same group -/

section Inner

variable {G : FiniteTypeCommHopfAlgCat.{u, u} F} {D₁ : AbsoluteRootData G ι₁ X₁ Y₁} {D₂ : AbsoluteRootData G ι₂ X₂ Y₂}
  {D₃ : AbsoluteRootData G ι₃ X₃ Y₃}

/-- An isomorphism between two absolute root data of the same group is **inner** if it is induced by conjugation by a
point of the group over the algebraic closure, which carries the torus of the one to the torus of the other. -/
def RootDataIso.IsInner (e : RootDataIso D₁ D₂) : Prop :=
  ∃ g : WithConv (AlgebraicClosure F ⊗[F] G.obj →ₐ[AlgebraicClosure F] AlgebraicClosure F), ∀ x,
    reindexTorus (torusCoordinate D₁ :) e.characterMulEquiv (HopfAlgebra.pointConjugationAlgHom g x) =
      torusCoordinate D₂ x

/-- **Two absolute root data of the same group are isomorphic**: there is an isomorphism of the based root data, with
the actions of the Galois group, that is induced by conjugation by a point over the algebraic closure. -/
theorem exists_rootDataIso_isInner (D₁ : AbsoluteRootData G ι₁ X₁ Y₁) (D₂ : AbsoluteRootData G ι₂ X₂ Y₂) :
    ∃ e : RootDataIso D₁ D₂, e.IsInner := by
  have := D₁.finite_index
  have hG := D₁.reductive.baseChange (K := AlgebraicClosure F)
  have := hG.smooth
  have := (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace (AlgebraicClosure F) _).mp
    hG.geometricallyConnected
  obtain ⟨e, he, g, hg⟩ := (hasRootDatum_torusCoordinate D₁).exists_equiv_pointConjugation
    (hasRootDatum_torusCoordinate D₂) D₁.base D₂.base
  refine ⟨⟨e, he, fun σ ↦ ?_⟩, g, hg⟩
  -- the actions on the characters of the two tori correspond to each other up to the Weyl group
  have hW := (actsThrough_torusCoordinate D₁ σ).mem_weylGroup (actsThrough_torusCoordinate D₂ σ)
    (torusCoordinate_surjective D₁) hg
  obtain ⟨w, hw, hwu⟩ := (hasRootDatum_torusCoordinate D₁).exists_smul_of_mem_weylGroup D₁.base hW
  have hτ : e.autCongr (D₁.torusGaloisAction σ * w) = D₂.torusGaloisAction σ := by
    refine RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun x₂ ↦ ?_)
    obtain ⟨x, rfl⟩ := e.weightEquiv.surjective x₂
    refine (e.autCongr_smul _ x).trans ?_
    rw [mul_smul]
    have h := (MulEquiv.symm_apply_eq _).mp ((MulEquiv.trans_apply ..).symm.trans (hwu x))
    exact (congrArg Multiplicative.toAdd ((MulEquiv.symm_apply_eq _).mp ((MulEquiv.trans_apply ..).symm.trans h))).symm
  -- the based actions are determined by them
  obtain ⟨u, hu, huσ⟩ := D₁.exists_weylGroup_mul_eq_galoisAction σ
  refine ((D₂.galoisAction_eq_iff ?_).mpr ⟨e.autCongr (u * (D₁.torusGaloisAction σ * w⁻¹ * (D₁.torusGaloisAction σ)⁻¹)),
    ?_, ?_⟩).symm
  · refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
    rw [RootPairing.Equiv.indexEquiv_autCongr_apply, he]
    refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mp (D₁.galoisAction_mem_basedAut σ) _ ?_
    rwa [← he, Equiv.apply_symm_apply]
  · rw [← e.map_weylGroup]
    exact Subgroup.mem_map_of_mem _ (mul_mem hu (RootPairing.weylGroup_normal.conj_mem _ (inv_mem hw) _))
  · rw [← hτ, ← map_mul, ← huσ]
    congr 1
    group

namespace RootDataIso.IsInner

/-- The identity is inner. -/
theorem refl (D : AbsoluteRootData G ι₁ X₁ Y₁) : (RootDataIso.refl D).IsInner :=
  ⟨1, fun x ↦ by
    rw [HopfAlgebra.pointConjugationAlgHom_one, characterMulEquiv_refl, reindexTorus_apply, MonoidAlgebra.domCongr_refl]
    rfl⟩

/-- The inverse of an inner isomorphism is inner. -/
theorem symm {e : RootDataIso D₁ D₂} (he : e.IsInner) : e.symm.IsInner := by
  obtain ⟨g, hg⟩ := he
  refine ⟨g⁻¹, fun x ↦ ?_⟩
  have h := hg (HopfAlgebra.pointConjugationAlgHom g⁻¹ x)
  rw [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv] at h
  rw [e.characterMulEquiv_symm, reindexTorus_apply, ← h, ← reindexTorus_apply, reindexTorus_reindexTorus,
    MulEquiv.self_trans_symm, reindexTorus_apply, MonoidAlgebra.domCongr_refl]
  rfl

/-- The composite of two inner isomorphisms is inner. -/
theorem trans {e : RootDataIso D₁ D₂} {e' : RootDataIso D₂ D₃} (he : e.IsInner) (he' : e'.IsInner) :
    (e.trans e').IsInner := by
  obtain ⟨g, hg⟩ := he
  obtain ⟨g', hg'⟩ := he'
  refine ⟨g' * g, fun x ↦ ?_⟩
  rw [HopfAlgebra.pointConjugationAlgHom_mul, characterMulEquiv_trans, ← reindexTorus_reindexTorus,
    AlgHom.comp_apply, reindexTorus_apply, hg, ← reindexTorus_apply, hg']

/-- **The inner isomorphism is unique**, so two absolute root data of the same group are canonically isomorphic: two
inner isomorphisms differ by an element of the Weyl group that preserves the base. -/
theorem eq {e e' : RootDataIso D₁ D₂} (he : e.IsInner) (he' : e'.IsInner) : e = e' := by
  have := D₁.finite_index
  have hG := D₁.reductive.baseChange (K := AlgebraicClosure F)
  have := hG.smooth
  have := (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace (AlgebraicClosure F) _).mp
    hG.geometricallyConnected
  obtain ⟨g, hg⟩ := he
  obtain ⟨g', hg'⟩ := he'
  -- the difference of the two isomorphisms belongs to the Weyl group
  have hW : e'.characterMulEquiv.trans e.characterMulEquiv.symm ∈
      BialgHom.weylGroup (torusCoordinate D₁ :) (torusCoordinate_surjective D₁) := by
    refine (BialgHom.mem_weylGroup_iff ..).mpr ⟨(g'⁻¹ * g)⁻¹, AlgHom.ext fun x ↦ ?_⟩
    have h := hg' (HopfAlgebra.pointConjugationAlgHom g'⁻¹ x)
    rw [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv, ← hg] at h
    have h' := congrArg (MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F) e.characterMulEquiv.symm) h
    simp only [← reindexTorus_apply] at h'
    rw [reindexTorus_reindexTorus, reindexTorus_reindexTorus, MulEquiv.self_trans_symm] at h'
    rw [inv_inv, HopfAlgebra.pointConjugationAlgHom_mul]
    refine Eq.trans ?_ h'.symm
    rw [reindexTorus_apply, MonoidAlgebra.domCongr_refl]
    rfl
  obtain ⟨w, hw, hwx⟩ := (hasRootDatum_torusCoordinate D₁).exists_smul_of_mem_weylGroup D₁.base hW
  have hw' : RootPairing.Equiv.comp (RootPairing.Equiv.symm _ _ e.equiv) e'.equiv = w :=
    RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun x ↦ congrArg Multiplicative.toAdd (hwx x))
  -- it preserves the base, so it is trivial
  have hb : w ∈ D₁.base.basedAut := by
    refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
    rw [← hw', ← e.mem_support_iff]
    have hi' : e.equiv.indexEquiv ((RootPairing.Equiv.comp (RootPairing.Equiv.symm _ _ e.equiv)
      e'.equiv).indexEquiv i) = e'.equiv.indexEquiv i := e.equiv.indexEquiv.apply_symm_apply _
    rw [hi']
    exact (e'.mem_support_iff i).mpr hi
  have hw₁ : w = 1 := Subgroup.disjoint_def.mp
    (RootPairing.Base.isComplement'_weylGroup_basedAut D₁.base).disjoint hw hb
  refine RootDataIso.ext ?_
  have h := congrArg (RootPairing.Equiv.comp e.equiv) (hw'.trans hw₁)
  rw [← RootPairing.Equiv.comp_assoc, RootPairing.Equiv.self_comp_symm, RootPairing.Equiv.comp_id] at h
  exact (RootPairing.Equiv.id_comp _ _ _).symm.trans h.symm

end RootDataIso.IsInner

end Inner

end Functoriality
