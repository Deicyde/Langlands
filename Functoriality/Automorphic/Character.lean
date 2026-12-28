/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Admissible
import Functoriality.Automorphic.Space
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Automorphic characters

* `isAutomorphic_ofLinearCharacter`: if a character of `G(𝔸)` has an open kernel and is trivial on `G(F)`, then the
  one-dimensional representation through it is automorphic, by Frobenius reciprocity.
* `IsAutomorphic.exists_equiv_ofLinearCharacter`: if `G(𝔸)` is commutative, then every automorphic representation is
  isomorphic to the one through a character. This is Schur's lemma for irreducible admissible representations.
-/

@[expose] public section

open TauCeti Representation
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- The one-dimensional representation through a character of `G(𝔸)` with open kernel that is trivial on `G(F)` is
**automorphic**. -/
theorem isAutomorphic_ofLinearCharacter {χ : Points G (Adele k F) →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (h : ∀ γ : Points G F, χ (Points.rational k G γ) = 1) : IsAutomorphic (ofLinearCharacter χ) := by
  have : IsSmooth (ofLinearCharacter χ) := isSmooth_ofLinearCharacter_iff.mpr hχ
  exact .of_dual_ne_zero inferInstance .of_isNoetherian (ℓ := .id) (one_ne_zero (α := Module.End ℂ ℂ)) fun γ z ↦ by
    simp [h]

/-- If `G(𝔸)` is commutative, then every **automorphic representation** is isomorphic to the one-dimensional
representation through a character, which is automorphic as well. -/
theorem IsAutomorphic.exists_equiv_ofLinearCharacter [IsMulCommutative (Points G (Adele k F))] {V : Type}
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Points G (Adele k F)) V} (hπ : IsAutomorphic π) :
    ∃ χ : Points G (Adele k F) →* ℂˣ, IsAutomorphic (ofLinearCharacter χ) ∧
      Nonempty (π.Equiv (ofLinearCharacter χ)) := by
  have := hπ.irreducible
  have := hπ.isAdmissible
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  -- by Schur's lemma, the group acts by scalars and the representation is one-dimensional
  obtain ⟨U, hU⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := Points G (Adele k F))).ex_mem
  have h := IsIrreducible.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_bijective
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible (ρ := π) ⟨U, hU⟩)
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨χ, hχ⟩ := IsIrreducible.exists_linearCharacter_of_commute π fun g h ↦ Commute.map (mul_comm' g h) π
  obtain ⟨e⟩ := (hπ.irreducible.nonempty_equiv_ofLinearCharacter_iff χ).mpr hχ
  exact ⟨χ, hπ.of_equiv e, ⟨e⟩⟩

end Functoriality
