/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorus
public import Functoriality.Statement
import Functoriality.Automorphic.SatakeParameter
import Functoriality.Examples.SplitTorusTarget
import Functoriality.Examples.TrivialTarget

/-!
# The main theorem for split tori and for the trivial group as target groups

Let `G` be any connected reductive group over a global function field `F`, not necessarily split or quasi-split. This
file proves the statement of the main theorem `langlands_functoriality` for two kinds of target groups, without a
further hypothesis:

* `langlands_functoriality_to_splitTorus`: every automorphic representation of `G(𝔸)` has a functorial lift to every
  split torus along every L-homomorphism.
* `langlands_functoriality_to_trivialGroup`: the same if the target group is trivial.

The lifts are constructed in `Functoriality.Examples.SplitTorusTarget` and `Functoriality.Examples.TrivialTarget` for
representations that have Satake parameters at the good places. An automorphic representation has them by
`IsGoodPlace.exists_isSatakeParameterAt`.
-/

public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Langlands functoriality to a split torus** over a global function field: every automorphic representation of
`G(𝔸)`, for a connected reductive group `G`, has a functorial lift to every split torus, along every L-homomorphism.
This is the statement of the main theorem for a split torus as the target group, with its standard root datum and with
all choices of the dual groups and of the pinned form. -/
theorem langlands_functoriality_to_splitTorus {Gd : DualGroup D} {m : ℕ}
    {Hd : DualGroup (splitTorusRootData F m)} (P : PinnedForm k (splitTorus F m)) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
      (π' : Representation ℂ (Points (splitTorus F m) (Adele k F)) V'), IsFunctorialLift P r π π' := by
  obtain ⟨χ, hχ⟩ := exists_isLiftOn_splitTorus (S := goodPlaces r π) P r hπ (fun v hv ↦ hv.lHom)
    fun v hv Φ ↦ hv.exists_isSatakeParameterAt hπ Φ
  exact ⟨ℂ, _, _, _, isFunctorialLift_iff_isLiftOn.mpr hχ⟩

/-- **Langlands functoriality to the trivial group** over a global function field: every automorphic representation of
`G(𝔸)`, for a connected reductive group `G`, has a functorial lift to every group `H` on which all functions are
constant. This is the statement of the main theorem for such a target group. -/
theorem langlands_functoriality_to_trivialGroup {Gd : DualGroup D} {Hd : DualGroup D'}
    (hH : Function.Surjective (algebraMap F H.obj)) (P : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLift P r π π' :=
  langlands_functoriality_of_trivial_target hH P r π fun _ hv Φ ↦ hv.exists_isSatakeParameterAt hπ Φ

end Functoriality
