/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RingTheory.Norm.Character
import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter

/-!
# The quadratic character of a quadratic étale algebra over a local field

Let `L` be a quadratic étale algebra over a nonarchimedean local field `K`. The character `η` of `Kˣ` that belongs to
`L` is TauCeti's `normCharacter K L`: its value is `1` on the norms from `Lˣ` and `-1` on all other elements. This is a
homomorphism, because the index of the group of norms is `1` or `2`. If `L` is a field, then the index is two by local
class field theory, which holds in every characteristic. If `L` is not a field, then it is isomorphic to `K × K`, every
element of `Kˣ` is a norm, and `η` is trivial.

This file proves that the kernel of `η` is the group of norms (`IsQuadraticEtale.ker_normCharacter`) and that `η` is
continuous (`IsQuadraticEtale.continuous_normCharacter`).

## Implementation notes

The field `K` is in `Type` and not in an arbitrary universe, because TauCeti states the theorem of local class field
theory for such fields. All results that depend on this file have the same restriction.
-/

@[expose] public section

open TauCeti

namespace Functoriality.IsQuadraticEtale

variable (K : Type) (L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L]

/-- The norms from a quadratic étale algebra over a nonarchimedean local field form a subgroup of index at most two, by
local class field theory. -/
theorem index_normGroup_dvd_two : (normGroup K L).index ∣ 2 := by
  obtain hL | ⟨e, -⟩ := isField_or_exists_algEquiv K L
  · obtain ⟨_, rfl⟩ : ∃ F : Field L, F.toCommRing = ‹CommRing L› := ⟨hL.toField, rfl⟩
    have : Algebra.IsSeparable K L := Algebra.FormallyUnramified.isSeparable K L
    exact (ClassFieldTheory.index_normGroup_eq_two K L).dvd
  · rw [e.normGroup_eq, normGroup_prod_self]
    simp

/-- The kernel of the character `η` of a quadratic étale algebra is the group of norms. -/
theorem ker_normCharacter : (normCharacter K L).ker = normGroup K L :=
  TauCeti.ker_normCharacter (index_normGroup_dvd_two K L)

variable {K} in
/-- The character `η` of a quadratic étale algebra is trivial on `a` if and only if `a` is a norm. -/
theorem normCharacter_eq_one_iff (a : Kˣ) :
    normCharacter K L a = 1 ↔ ∃ s : Lˣ, Algebra.norm K (s : L) = a := by
  rw [TauCeti.normCharacter_eq_one_iff (index_normGroup_dvd_two K L), mem_normGroup_iff]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If `L` is not a field, then every unit of `K` is a norm, and `η` is trivial. -/
theorem normCharacter_eq_one_of_not_isField (hL : ¬IsField L) : normCharacter K L = 1 := by
  obtain ⟨e, -⟩ := (isField_or_exists_algEquiv K L).resolve_left hL
  rw [e.normCharacter_eq, normCharacter_prod_self]

/-- The character `η` of a quadratic étale algebra is continuous. -/
theorem continuous_normCharacter : Continuous (normCharacter K L) := by
  by_cases hL : IsField L
  · obtain ⟨_, rfl⟩ : ∃ F : Field L, F.toCommRing = ‹CommRing L› := ⟨hL.toField, rfl⟩
    have : Algebra.IsSeparable K L := Algebra.FormallyUnramified.isSeparable K L
    exact continuous_normCharacter_of_isSeparable K L
  · rw [normCharacter_eq_one_of_not_isField K L hL]
    exact continuous_const

end Functoriality.IsQuadraticEtale
