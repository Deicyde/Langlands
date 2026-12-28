/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.PinnedIso
public import Functoriality.Lemmas.PinnedIsomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The dual group is unique up to a unique pinned isomorphism

Between any two dual groups of the same absolute root datum there is exactly one pinned isomorphism.

## Main results

* `DualGroup.isPinnedBy`: in terms of the root datum `D`, the simple roots of a dual group are the simple coroots of
  `D`, and its simple coroots are the simple roots of `D`.
* `DualGroup.pinnedIso`: the pinned isomorphism between two dual groups. It exists by the isomorphism theorem for pinned
  groups (`IsPinnedBy.exists_iso_of_addEquiv`).
* `DualGroup.PinnedIso.instUnique`: it is the only one. By `DualGroup.PinnedIso.action_comp` it commutes with the
  actions of the Galois group.

`Functoriality/ChoiceOfDualGroups.lean` has the consequence for the main theorem.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality.DualGroup

attribute [local instance] DualGroup.finiteType DualGroup.smooth

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

/-- The simple roots of a dual group are the simple coroots of the root datum, and its simple coroots are the simple
roots of the root datum. -/
theorem isPinnedBy (Gd : DualGroup D) :
    IsPinnedBy Gd.pinning.torus Gd.pinning.borel
      (fun i : D.base.support ↦ Gd.charEquiv (D.rootDatum.coroot i))
      (fun i ↦ (D.rootDatum.root' i).toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom)
      (fun i ↦ Gd.rootVector i.2) where
  reductive := Gd.pinning.reductive.reductiveCommHopfAlgProperty
  isBorelOver := Gd.pinning.isBorel
  borel_le := Gd.pinning.borel_le_torus
  isSimpleRoot_iff χ := by
    refine ⟨fun hχ ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Gd.exists_eq_charEquiv_coroot hχ
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (Gd.isSimpleRoot_iff _).2 ⟨i, i.2, rfl⟩
  apply_self i := by
    refine Eq.trans ?_ (D.rootDatum.root_coroot_two i)
    exact congrArg (D.rootDatum.root' i) (Gd.charEquiv.symm_apply_apply _)
  linearIndependent := by
    let g : ((ULift.{0} (Fin Gd.rank) →₀ ℤ) →+ ℤ) →ₗ[ℤ] (Y →ₗ[ℤ] ℤ) := AddMonoidHom.toIntLinearMap
      { toFun := fun c ↦ (c.comp Gd.charEquiv.toAddMonoidHom).toIntLinearMap
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    refine LinearIndependent.of_comp g ?_
    convert D.base.linearIndepOn_root.linearIndependent.map' D.rootDatum.toLinearMap
      (LinearMap.ker_eq_bot.mpr (LinearMap.IsPerfPair.bijective_left _).injective) using 1
    exact funext fun i ↦ LinearMap.ext fun y ↦ congrArg (D.rootDatum.root' i) (Gd.charEquiv.symm_apply_apply y)
  reflection i := by
    refine ⟨_, fun χ ↦ ?_, Gd.reflection_mem_weylGroup i i.2⟩
    change Gd.charEquiv (D.rootDatum.coreflection i (Gd.charEquiv.symm χ)) = _
    rw [RootPairing.coreflection_apply, map_sub, map_zsmul, Gd.charEquiv.apply_symm_apply]
    rfl
  rootVector_mem i := Gd.pinning.rootVector_mem
    ⟨Gd.charEquiv (D.rootDatum.coroot i), (Gd.isSimpleRoot_iff _).2 ⟨i, i.2, rfl⟩⟩
  rootVector_ne_zero i h₀ := by
    have h := Gd.pinning.smul_rootVector_injective
      ⟨Gd.charEquiv (D.rootDatum.coroot i), (Gd.isSimpleRoot_iff _).2 ⟨i, i.2, rfl⟩⟩
    exact one_ne_zero (h ((smul_eq_zero_of_right 1 h₀).trans (smul_eq_zero_of_right 0 h₀).symm))

/-- **Any two dual groups of a root datum are isomorphic** by an isomorphism that respects the pinnings. -/
theorem nonempty_pinnedIso (Gd Gd' : DualGroup D) : Nonempty (PinnedIso Gd Gd') := by
  obtain ⟨E, hE, hB, he⟩ := Gd.isPinnedBy.exists_iso_of_addEquiv Gd'.isPinnedBy
    (Gd'.charEquiv.symm.trans Gd.charEquiv) (fun i ↦ congrArg Gd.charEquiv (Gd'.charEquiv.symm_apply_apply _))
    (fun i χ ↦ congrArg (D.rootDatum.root' i) (Gd.charEquiv.symm_apply_apply _))
  refine ⟨⟨E, fun a ↦ ?_, hB, fun {i} hi ↦ he ⟨i, hi⟩⟩⟩
  have h : Gd.pinning.torus.coordinateMap.hom (E.hom.hom a) = MonoidAlgebra.mapDomainBialgHom ℂ
      (AddEquiv.toMultiplicative (Gd'.charEquiv.symm.trans Gd.charEquiv)).toMonoidHom
        (Gd'.pinning.torus.coordinateMap.hom a) := by
    have h₁ := congrArg (fun f ↦ f.hom a) hE
    rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, SplitTorus.hom_characterCoordinateRingIso_hom] at h₁
    exact h₁
  rw [torusRestriction, torusRestriction, BialgHom.comp_apply, BialgHom.comp_apply, h,
    MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  refine congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f _) (MonoidHom.ext fun x ↦ ?_)
  exact congrArg Multiplicative.ofAdd (Gd.charEquiv.symm_apply_apply (Gd'.charEquiv.symm x.toAdd))

/-- **The pinned isomorphism** between two dual groups of a root datum. -/
noncomputable def pinnedIso (Gd Gd' : DualGroup D) : PinnedIso Gd Gd' :=
  (nonempty_pinnedIso Gd Gd').some

/-- **Two dual groups of a root datum are isomorphic by exactly one pinned isomorphism.** -/
noncomputable instance PinnedIso.instUnique (Gd Gd' : DualGroup D) : Unique (PinnedIso Gd Gd') where
  default := pinnedIso Gd Gd'
  uniq e := Subsingleton.elim e _

end Functoriality.DualGroup
