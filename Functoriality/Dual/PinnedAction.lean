/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
import Functoriality.Lemmas.PinnedAutomorphisms
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The action on the dual group is determined by the action on the based root datum

The Galois group acts on a dual group by automorphisms that preserve the pinning, up to the action on the characters of
the torus (`DualGroup.comapOfIso_action`). An element that acts trivially on the based root datum fixes the pinning, so
it acts trivially on the dual group: only the identity fixes a pinning (`eq_refl_of_comapOfIso_eq`).
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality.DualGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type}
  [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} (Gd : DualGroup D)

/-- An element of the absolute Galois group that acts trivially on the based root datum **acts trivially on the dual
group**. -/
theorem action_eq_one {s : Field.absoluteGaloisGroup F} (hs : D.galoisAction s = 1) : Gd.action s = 1 := by
  have h₁ : RootPairing.dualGaloisAction D.galoisAction s = 1 := by
    rw [RootPairing.dualGaloisAction_apply, hs, map_one]
  have h₂ : Gd.charEquiv.symm.trans ((DistribMulAction.toAddEquiv Y
      (RootPairing.dualGaloisAction D.galoisAction s)).trans Gd.charEquiv) = AddEquiv.refl _ := by
    ext1 x
    simp [h₁]
  have h := Gd.comapOfIso_action s
  rw [h₂, Pinning.reindex_refl] at h
  exact Aut.ext (eq_refl_of_comapOfIso_eq h)

/-- An element of the Weil group that acts trivially on the based root datum acts trivially on the dual group. -/
theorem weilAction_eq_one [IsGlobalFunctionField k F] {w : WeilGroup k F}
    (hw : D.galoisAction (WeilGroup.toGalois k F w) = 1) : Gd.weilAction k w = 1 :=
  Gd.action_eq_one hw

end Functoriality.DualGroup
