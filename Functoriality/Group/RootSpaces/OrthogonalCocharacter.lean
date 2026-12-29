/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter

/-!
# A cocharacter that is orthogonal to one character

Let `α` be a nontrivial character of a split torus `T`, and let `s` be a finite set of characters of `T`. There is a
cocharacter `ψ` of `T` with `⟨α, ψ⟩ = 0` that is generic otherwise: if `β` is in `s` and `⟨β, ψ⟩ = 0`, then `β` is a
rational multiple of `α`. All these `β` are integral multiples of one character
(`exists_pairing_eq_zero_forall_exists_eq_zpow`).

In the project, `s` is the set of the roots of a reductive group with the maximal torus `T`, and `α` is a root. Then the
roots of the centralizer `Z(ψ)` are the roots that are rational multiples of `α`. This is how the structure theory gets
from a general reductive group to groups of semisimple rank one.

The group of characters is `Multiplicative (σ →₀ ℤ)`, as in TauCeti. So the multiples of a character are its powers.
-/

@[expose] public section

open Multiplicative TauCeti

namespace Functoriality

/-- For a nontrivial character `α` of a split torus and a finite set `s` of characters there is a cocharacter `ψ` with
`⟨α, ψ⟩ = 0` such that the elements `β` of `s` with `⟨β, ψ⟩ = 0` are powers of one character `α₀`. -/
theorem exists_pairing_eq_zero_forall_exists_eq_zpow {σ : Type*} {α : Multiplicative (σ →₀ ℤ)} (hα : α ≠ 1)
    {s : Set (Multiplicative (σ →₀ ℤ))} (hs : s.Finite) :
    ∃ (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (α₀ : Multiplicative (σ →₀ ℤ)),
      DiagonalizableGroup.pairing α ψ = 0 ∧
        ∀ β ∈ s, DiagonalizableGroup.pairing β ψ = 0 → ∃ n : ℤ, β = α₀ ^ n := by
  let a := α.toAdd
  obtain ⟨e, he⟩ : ∃ e, a e ≠ 0 := by
    by_contra! h
    exact hα (toAdd.injective (Finsupp.ext h))
  -- The endomorphism `b ↦ a_e b - b_e a` vanishes exactly on the rational multiples of `a`.
  let f : (σ →₀ ℤ) →+ (σ →₀ ℤ) :=
    { toFun := fun b ↦ a e • b - b e • a
      map_zero' := by simp
      map_add' := fun b c ↦ by
        rw [add_apply, add_smul, smul_add]
        abel }
  have hf (b : σ →₀ ℤ) : f b = a e • b - b e • a := rfl
  -- Its kernel is cyclic, because it is embedded into `ℤ` by the coordinate `b ↦ b_e`.
  have hinj : Function.Injective ((FunLike.evalAddMonoidHom (σ →₀ ℤ) e).comp f.ker.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨b, hb⟩ hbe
    have h₀ : a e • b - b e • a = 0 := hb
    rw [show b e = 0 from hbe, zero_smul, sub_zero] at h₀
    exact Subtype.ext ((smul_eq_zero.mp h₀).resolve_left he)
  have := isAddCyclic_of_injective _ hinj
  obtain ⟨a₀, ha₀⟩ := IsAddCyclic.exists_generator (α := f.ker)
  -- A cocharacter that does not vanish on the nonzero elements of `f(s)`, composed with `f`, has the property.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero ((hs.image f.toMultiplicative).sdiff (t := {1}))
    fun h ↦ h.2 rfl
  have hcomp (β : Multiplicative (σ →₀ ℤ)) : DiagonalizableGroup.pairing β (ψ.comp f.toMultiplicative) =
      DiagonalizableGroup.pairing (ofAdd (f β.toAdd)) ψ := by
    rw [DiagonalizableGroup.pairing_def, DiagonalizableGroup.pairing_def]
    rfl
  refine ⟨ψ.comp f.toMultiplicative, ofAdd (a₀ : σ →₀ ℤ), ?_, fun β hβ hβψ ↦ ?_⟩
  · rw [hcomp, hf, sub_self, ofAdd_zero, DiagonalizableGroup.pairing_one_left]
  · have h₀ : f β.toAdd = 0 := by
      by_contra hne
      exact hψ (ofAdd (f β.toAdd)) ⟨⟨β, hβ, rfl⟩, hne⟩ ((hcomp β).symm.trans hβψ)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha₀ ⟨β.toAdd, h₀⟩)
    exact ⟨n, congrArg (fun x : f.ker ↦ ofAdd (x : σ →₀ ℤ)) hn.symm⟩

end Functoriality
