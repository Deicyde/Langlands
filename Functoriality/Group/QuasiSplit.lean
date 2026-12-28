/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement

/-!
# Pinned forms and quasi-split groups

The main theorem takes a pinned form of the target group as data. The statements in this file show that this is the
hypothesis *quasi-split*, and that the level subgroups in the conclusion are hyperspecial.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- A group with a pinned form is quasi-split: it has a Borel subgroup over `F`.

*Proof idea.* The Galois group acts by pinned automorphisms, so it preserves the Borel subgroup of the pinning, which
descends along the separable closure of `F`. -/
theorem PinnedForm.exists_isBorelOver (P : PinnedForm k H) : ∃ B : HopfIdeal F H.obj, B.IsBorelOver F H.obj := by
  sorry

/-- A quasi-split connected reductive group has a pinned form.

*Proof idea.* Over the separable closure of `F` choose a pinning for the given Borel subgroup and for a maximal torus of
it over `F`. By Hilbert's theorem 90 the root vectors can be chosen so that the Galois group permutes them. By the
existence and isomorphism theorems the group is isomorphic, over the separable closure, to a split pinned group over the
constants with the same based root datum.

*Reference.* B. Conrad, *Reductive group schemes*, §§6.1 and 7.2. -/
theorem PinnedForm.nonempty_of_isBorelOver (hH : reductiveCommHopfAlgProperty F H) {B : HopfIdeal F H.obj}
    (hB : B.IsBorelOver F H.obj) : Nonempty (PinnedForm k H) := by
  sorry

/-- A connected reductive group over `F` has a pinned form exactly when it is **quasi-split**. -/
theorem nonempty_pinnedForm_iff (hH : reductiveCommHopfAlgProperty F H) :
    Nonempty (PinnedForm k H) ↔ ∃ B : HopfIdeal F H.obj, B.IsBorelOver F H.obj :=
  ⟨fun ⟨P⟩ ↦ P.exists_isBorelOver, fun ⟨_, hB⟩ ↦ PinnedForm.nonempty_of_isBorelOver hH hB⟩

/-- At a place where `H` is unramified, the standard subgroup of a pinned form is **hyperspecial**.

*Proof idea.* Inertia acts trivially on the split pinned group, so the action factors through the Galois group of the
maximal unramified extension, and the split group over the integers descends to a reductive model of `H` over the
integers of `F_v`. Its integral points are the points of `H(F_v)` that are integral over the algebraic closure. -/
theorem PinnedForm.isHyperspecial_standardSubgroup [IsGlobalFunctionField k F] (P : PinnedForm k H) {ι X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y) {v : Place k F} (hv : IsUnramifiedAt D v) :
    IsHyperspecial H v (P.standardSubgroup v) := by
  sorry

end Functoriality
