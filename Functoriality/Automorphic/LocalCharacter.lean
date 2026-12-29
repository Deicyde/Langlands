/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.IsomorphismInvariance
import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Local components and Satake parameters of characters

Let `G` be a group over a global function field `F` and `χ` a character of `G(𝔸)` with an open kernel. This file
describes the local components and the Satake parameters of the one-dimensional representation of `G(𝔸)` through `χ` in
terms of the restrictions of `χ` to the groups `G(F_v)`.

* `isLocalComponent_ofLinearCharacter`: the representation of `G(F_v)` through the restriction of `χ` is a local
  component at `v`.
* `isSatakeParameterAt_ofLinearCharacter_iff`: the Satake parameters at `v` are the ones of this representation.

For the automorphy of these representations see `Functoriality.Automorphic.Character`.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D} {χ : Points G (Adele k F) →* ℂˣ} {v : Place k F}

/-- The one-dimensional representation of `G(𝔸)` through a character `χ` with open kernel has the local component at `v`
through the restriction of `χ` to `G(F_v)`. -/
theorem isLocalComponent_ofLinearCharacter (hχ : IsSmoothCharacter χ) (v : Place k F) :
    IsLocalComponent (Representation.ofLinearCharacter χ) v
      (Representation.ofLinearCharacter (χ.comp (Points.ofLocal G v))) where
  irreducible := inferInstance
  smooth := isSmooth_ofLinearCharacter_iff.mpr (hχ.comp (Points.continuous_ofLocal G v))
  exists_ne_zero := by
    rw [Representation.ofLinearCharacter_comp]
    exact ⟨.id _, fun h ↦ one_ne_zero (α := ℂ) (DFunLike.congr_fun h 1)⟩

/-- The **Satake parameters of a character** `χ` of `G(𝔸)` with open kernel at a place `v` are the ones of its
restriction to `G(F_v)`. -/
theorem isSatakeParameterAt_ofLinearCharacter_iff (hχ : IsSmoothCharacter χ) {Φ : GeometricFrobenius v}
    {x : Gd.LGroup k} : IsSatakeParameterAt Gd (Representation.ofLinearCharacter χ) Φ x ↔
      IsSatakeParameter Gd Φ (Representation.ofLinearCharacter (χ.comp (Points.ofLocal G v))) x := by
  refine ⟨?_, fun hx ↦ ⟨ℂ, _, _, _, isLocalComponent_ofLinearCharacter hχ v, hx⟩⟩
  rintro ⟨W, _, _, σ, ⟨_, _, f, hf⟩, hx⟩
  -- a nonzero homomorphism between irreducible representations is bijective
  have : Representation.IsIrreducible ((Representation.ofLinearCharacter χ).comp (Points.ofLocal G v)) := by
    rw [Representation.ofLinearCharacter_comp]
    infer_instance
  rw [← Representation.ofLinearCharacter_comp]
  exact hx.of_equiv (f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf))

end Functoriality
