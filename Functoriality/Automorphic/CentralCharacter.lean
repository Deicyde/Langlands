/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.CentralCharacter
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Admissible
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.CentralCharacter
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The central character of an automorphic representation

An automorphic representation `π` of `G(𝔸)` is irreducible and admissible. So by Schur's lemma the endomorphisms of `π`
are the scalars, and the centre of `G(𝔸)` acts on `π` through a character, the **central character**
`IsAutomorphic.centralCharacter`. It is smooth, which means that its kernel is open, and it is trivial on the elements
of `G(F)` that lie in the centre. If `π` is realized in a space of functions on `G(𝔸)`, then these functions satisfy
`φ(g z) = ω(z) φ(g)` for `z` in the centre and the central character `ω` of `π` (`IsAutomorphic.hasCentralCharacter`).

The centre is here the centre of the group `G(𝔸)`. It contains `Z(𝔸)`, where `Z` is the centre of the algebraic group
`G`.
-/

@[expose] public section

open Representation TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Points G (Adele k F)) V} {σ : Representation ℂ (Points G (Adele k F)) W}

/-- **Schur's lemma**: the endomorphisms of an automorphic representation are the scalars. -/
theorem IsAutomorphic.algebraMap_intertwiningMap_bijective (hπ : IsAutomorphic π) :
    Function.Bijective (algebraMap ℂ (π.IntertwiningMap π)) := by
  have := hπ.irreducible
  have := hπ.isAdmissible
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  obtain ⟨U, hU⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := Points G (Adele k F))).ex_mem
  exact IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible (ρ := π) ⟨U, hU⟩

/-- The **central character** of an automorphic representation: the character through which the centre of `G(𝔸)`
acts. -/
noncomputable def IsAutomorphic.centralCharacter (hπ : IsAutomorphic π) :
    Subgroup.center (Points G (Adele k F)) →* ℂˣ :=
  π.centralCharacterOfBijectiveAlgebraMap hπ.algebraMap_intertwiningMap_bijective

/-- The centre of `G(𝔸)` acts through the central character. -/
theorem IsAutomorphic.apply_eq_centralCharacter_smul (hπ : IsAutomorphic π)
    (z : Subgroup.center (Points G (Adele k F))) (v : V) : π z v = (hπ.centralCharacter z : ℂ) • v :=
  apply_eq_centralCharacterOfBijectiveAlgebraMap_smul _ z v

/-- The central character is the only character through which the centre of `G(𝔸)` acts. -/
theorem IsAutomorphic.eq_centralCharacter_iff (hπ : IsAutomorphic π)
    {ω : Subgroup.center (Points G (Adele k F)) →* ℂˣ} : ω = hπ.centralCharacter ↔
      ∀ (z : Subgroup.center (Points G (Adele k F))) v, π z v = (ω z : ℂ) • v :=
  eq_centralCharacterOfBijectiveAlgebraMap_iff _

/-- The central character has an open kernel. -/
theorem IsAutomorphic.isSmoothCharacter_centralCharacter (hπ : IsAutomorphic π) :
    IsSmoothCharacter hπ.centralCharacter :=
  have := hπ.isAdmissible
  isSmoothCharacter_centralCharacterOfBijectiveAlgebraMap _

/-- Isomorphic automorphic representations have the same central character. -/
theorem IsAutomorphic.centralCharacter_eq_of_equiv (hπ : IsAutomorphic π) (hσ : IsAutomorphic σ) (e : π.Equiv σ) :
    hπ.centralCharacter = hσ.centralCharacter :=
  e.centralCharacterOfBijectiveAlgebraMap_eq _ _

/-- Let `f` be an intertwining map from an automorphic representation `π` to the functions on `G(𝔸)`. Then its values
transform under the centre of `G(𝔸)` through the central character of `π`. -/
theorem IsAutomorphic.hasCentralCharacter (hπ : IsAutomorphic π) (f : π.IntertwiningMap (rightTranslation _)) (v : V) :
    HasCentralCharacter (Subgroup.center (Points G (Adele k F))) hπ.centralCharacter (f v) :=
  hasCentralCharacter_iff.2 fun z g ↦ by
    have h := congrFun (IntertwiningMap.isIntertwining π _ f z v) g
    rw [hπ.apply_eq_centralCharacter_smul, map_smul] at h
    exact h.symm

/-- The elements of `G(F)` that lie in the centre of `G(𝔸)` act trivially on an automorphic representation. -/
theorem IsAutomorphic.apply_rational_eq_self (hπ : IsAutomorphic π) {γ : Points G F}
    (hγ : Points.rational k G γ ∈ Subgroup.center (Points G (Adele k F))) (v : V) :
    π (Points.rational k G γ) v = v := by
  obtain ⟨S, hS, f, hf⟩ := hπ.exists_quotient
  obtain ⟨φ, rfl⟩ := hf v
  -- right translation by a central element is left translation, and `φ` is invariant under left translation by `γ`
  have h : S.toRepresentation (Points.rational k G γ) φ = φ := Subtype.ext <| funext fun x ↦
    (congrArg φ.1 (Subgroup.mem_center_iff.1 hγ x)).trans ((hS φ.1 φ.2).left_invariant γ x)
  rw [← IntertwiningMap.isIntertwining, h]

/-- The central character is trivial on the elements of `G(F)` that lie in the centre of `G(𝔸)`. -/
theorem IsAutomorphic.centralCharacter_rational (hπ : IsAutomorphic π) {γ : Points G F}
    (hγ : Points.rational k G γ ∈ Subgroup.center (Points G (Adele k F))) : hπ.centralCharacter ⟨_, hγ⟩ = 1 :=
  MonoidHom.mem_ker.1 <| (mem_ker_centralCharacterOfBijectiveAlgebraMap_iff _).2 <|
    LinearMap.ext (hπ.apply_rational_eq_self hγ)

end Functoriality
