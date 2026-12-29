/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
import Functoriality.Automorphic.Admissible
import Functoriality.Automorphic.LocalComponent
import Functoriality.Local.Hyperspecial
import Functoriality.Local.SatakeExistence.Main

/-!
# Satake parameters of an automorphic representation

An automorphic representation `π` of `G(𝔸)` has a Satake parameter at every place `v` at which it has a nonzero vector
that is fixed by a hyperspecial subgroup of `G(F_v)` (`IsAutomorphic.exists_isSatakeParameterAt`), in particular at
every good place (`IsGoodPlace.exists_isSatakeParameterAt`). So the condition `IsFunctorialLift.exists_parameter` in the
conclusion of the main theorem holds for every automorphic `π`.

The proof combines three facts: `π` has a local component at `v` (`exists_isLocalComponent`), this component has a
nonzero vector that is fixed by the same hyperspecial subgroup (`IsLocalComponent.exists_ne_zero_forall_apply_eq`), and
an irreducible smooth representation with such a vector has a Satake parameter
(`exists_isSatakeParameter_of_isHyperspecial`).
-/

public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Points G (Adele k F)) V}

/-- **An automorphic representation has a Satake parameter at every place `v` at which it is unramified**, that is, at
which it has a nonzero vector that is fixed by a hyperspecial subgroup of `G(F_v)`. -/
theorem IsAutomorphic.exists_isSatakeParameterAt (hπ : IsAutomorphic π) (Gd : DualGroup D) {v : Place k F}
    (Φ : GeometricFrobenius v) (h : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
      ∃ x ≠ 0, ∀ g ∈ K, π (Points.ofLocal G v g) x = x) :
    ∃ x, IsSatakeParameterAt Gd π Φ x := by
  obtain ⟨W, _, _, σ, hσ⟩ := exists_isLocalComponent hπ.irreducible hπ.isAdmissible v
  -- the local component has a nonzero vector that is fixed by the same hyperspecial subgroup
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨x, hx⟩ := exists_isSatakeParameter_of_isHyperspecial Gd Φ hσ.irreducible hσ.smooth
    ⟨K, hK, hσ.exists_ne_zero_forall_apply_eq hπ.irreducible hπ.isAdmissible.toIsSmooth hK.isCompact h⟩
  exact ⟨x, W, _, _, σ, hσ, hx⟩

/-- **An automorphic representation has a Satake parameter at every good place.** -/
theorem IsGoodPlace.exists_isSatakeParameterAt {Gd : DualGroup D} {Hd : DualGroup D'} {r : LHom k Gd Hd} {v : Place k F}
    (hv : IsGoodPlace r π v) (hπ : IsAutomorphic π) (Φ : GeometricFrobenius v) :
    ∃ x, IsSatakeParameterAt Gd π Φ x :=
  hπ.exists_isSatakeParameterAt Gd Φ hv.exists_fixed

end Functoriality
