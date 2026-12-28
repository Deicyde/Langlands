/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement

/-!
# The main theorem

The goal of the project: Theorem 1.1 (Theorem 2.1) of Jihao Liu, *Global Langlands functoriality over function
fields*, liuxiv:2612.0205v1.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

/-- **Global Langlands functoriality over function fields.** Take two connected reductive groups `G` and `H` over a
global function field `F`, where `H` is quasi-split, an admissible L-homomorphism `r : ^LG → ^LH`, and an automorphic
representation `π` of `G(𝔸)`. There is an automorphic representation `π'` of `H(𝔸)` with a nonzero vector fixed by the
standard hyperspecial subgroups at all good places, whose Satake parameter at every good place is the image under `r` of
the Satake parameter of `π`. -/
theorem langlands_functoriality {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
    (P : PinnedForm k H) (r : LHom k Gd Hd)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLift P r π π' := by
  sorry

end Functoriality
