/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter

/-!
# Cocharacters of a split torus that separate characters

A finite set of characters of a split torus has a cocharacter whose pairings with the members of the set are pairwise
distinct.

This file is ported from [TauCeti](https://github.com/TauCetiProject/TauCeti), pull request 73792, commit
`f072085d3b2e6643364538d2dde8f711c23c9c13`, file `TauCeti/Algebra/AlgebraicGroup/SplitTorus/Cocharacter.lean`. It
contains only the theorem that the pull request adds to that file. It can be deleted when the project moves to a version
of TauCeti with `TauCeti.SplitTorus.exists_injOn_pairing`.

## Main result

* `exists_injOn_pairing`: some cocharacter separates finitely many characters of a split torus.
-/

public section

open TauCeti

namespace Functoriality

universe w

/-- **Some cocharacter separates finitely many characters** of a split torus: its pairings with the members of a finite
set of characters are pairwise distinct. -/
theorem exists_injOn_pairing {σ : Type w} {s : Set (Multiplicative (σ →₀ ℤ))} (hs : s.Finite) :
    ∃ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ, s.InjOn (DiagonalizableGroup.pairing · ψ) := by
  -- Take `ψ` regular for the nontrivial quotients `χ / χ'` of members of `s`.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero (s := Set.image2 (· / ·) s s \ {1})
    (hs.image2 _ hs).sdiff fun h ↦ h.2 rfl
  refine ⟨ψ, fun χ hχ χ' hχ' h ↦ by_contra fun hne ↦
    hψ (χ / χ') ⟨Set.mem_image2_of_mem hχ hχ', fun h₁ ↦ hne (div_eq_one.mp h₁)⟩ ?_⟩
  rw [DiagonalizableGroup.pairing_div_left, sub_eq_zero]
  exact h

end Functoriality
