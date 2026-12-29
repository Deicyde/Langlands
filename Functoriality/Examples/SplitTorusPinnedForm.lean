/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorusLift
import Functoriality.Group.StandardSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange

/-!
# The pinned forms of a split torus

A pinned form of the split torus `T = 𝔾ₘᵐ` over `F` consists of a split group `H₀` over the field of constants, an
action of the Galois group on `H₀`, and an isomorphism of `T` with `H₀` over the algebraic closure of `F`. The example
`splitTorusPinnedForm` is not the only one, since `H₀` and the isomorphism can be changed. This file shows that the
choice does not matter:

* the Galois group acts trivially on `H₀` (`PinnedForm.action_splitTorus`),
* the standard compact open subgroup of `T(F_v)` is the group `T(𝒪_v)` (`PinnedForm.standardSubgroup_splitTorus`),
* all pinned forms of `T` give the same functorial lifts (`isFunctorialLift_iff_of_splitTorus_target`).
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}

/-- The split group of a pinned form of the split torus is equal to the torus of its pinning. -/
private theorem bijective_coordinateMap (P : PinnedForm k (splitTorus F m)) :
    Function.Bijective P.pinning.torus.coordinateMap.hom := by
  refine ⟨?_, P.pinning.torus.surjective⟩
  rw [← HopfIdeal.kerOfSurjective_eq_bot_iff _ P.pinning.torus.surjective]
  -- over the algebraic closure `K` of `F` the split group is a torus, and a torus is its own maximal torus
  let K := AlgebraicClosure F
  let S : FiniteTypeCommHopfAlgCat.{0, 0} K :=
    ⟨CommHopfAlgCat.baseChange (K := K) P.split, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  have hS : torusCommHopfAlgProperty K S := (torusCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk P.equiv.symm))
    ((SplitTorus.splitTorus_coordinateRing F _).torus.baseChange K)
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact le_antisymm (((HopfIdeal.isMaximalTorus_iff _ _ _).1 (P.pinning.torus.maximal K)).2 ⊥
    (HopfIdeal.isMaximalTorus_bot hS).torus bot_le) bot_le

/-- The Galois group **acts trivially** on the split group of every pinned form of the split torus. -/
theorem PinnedForm.action_splitTorus (P : PinnedForm k (splitTorus F m)) : P.action = 1 := by
  let e := BialgEquiv.ofBijective P.pinning.torus.coordinateMap.hom (bijective_coordinateMap P)
  refine MonoidHom.ext fun σ ↦ Aut.ext (Iso.ext (_root_.CommHopfAlgCat.hom_ext (_root_.BialgHom.ext fun a ↦ ?_)))
  change (P.action σ).asIso.hom a = a
  -- the split group is a torus, so it suffices to look at its characters
  obtain ⟨b, rfl⟩ := EquivLike.surjective e.symm a
  induction b using MonoidAlgebra.induction_on with
  | add b c hb hc => rw [map_add, map_add, hb, hc]
  | smul r b hb => rw [map_smul, map_smul, hb]
  | of x =>
    have ha := (MonoidAlgebra.isGroupLikeElem_of (R := k) (A := k) x).map e.symm
    generalize e.symm (MonoidAlgebra.of k _ x) = a at ha ⊢
    -- a character `a` of the split group belongs to a character of `T`, and this is fixed by the Galois group
    obtain ⟨y, hy⟩ : ∃ y, 1 ⊗ₜ MonoidAlgebra.single y (1 : F) = P.equiv (1 ⊗ₜ a) := by
      let e' := MonoidAlgebra.scalarTensorBialgEquiv F (AlgebraicClosure F)
        (G := Multiplicative (ULift.{0} (Fin m) →₀ ℤ))
      obtain ⟨y, hy⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
        ((((isGroupLikeElem_one_tmul_iff a).2 ha).map P.equiv).map e')
      exact ⟨y, e'.injective (.trans (by simp [e']) hy)⟩
    have h := P.smul_equiv σ a
    rw [← hy, Field.absoluteGaloisGroup.smul_tmul, smul_one, hy] at h
    exact (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective k (AlgebraicClosure F))
      (P.equiv.injective h)).symm

variable [IsGlobalFunctionField k F]

/-- The **standard compact open subgroup** of every pinned form of the split torus is the group `T(𝒪_v)` of integral
points. -/
theorem PinnedForm.standardSubgroup_splitTorus (P : PinnedForm k (splitTorus F m)) (v : Place k F) :
    P.standardSubgroup v = splitTorusIntegralPoints m v :=
  isHyperspecial_splitTorus_iff.1 (P.isHyperspecial_standardSubgroup_of_action_eq_one fun w _ ↦ by
    rw [P.action_splitTorus, one_apply])

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData (splitTorus F m) ι' X' Y'}
  {Gd : DualGroup D} {Hd : DualGroup D'} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- **The functorial lifts to a split torus do not depend on the pinned form.** -/
theorem isFunctorialLift_iff_of_splitTorus_target (P P' : PinnedForm k (splitTorus F m)) {r : LHom k Gd Hd}
    {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points (splitTorus F m) (Adele k F)) V'} :
    IsFunctorialLift P r π π' ↔ IsFunctorialLift P' r π π' := by
  have h (S) : P.level S = P'.level S := by
    ext g
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [PinnedForm.standardSubgroup_splitTorus]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h _ ▸ h₃, h₄, h₅⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h _ ▸ h₃, h₄, h₅⟩⟩

end Functoriality
