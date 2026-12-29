/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import Functoriality.Group.StandardSubgroup.Points

/-!
# Regular functions are bounded on the standard subgroups

Let `P` be a pinned form of a group `H` over a global function field `F`, and let `v` be a place. The standard subgroup
of `H(F_v)` is defined through the points of the split group over the algebraic closure of `F_v`. No condition on the
place is assumed here, so the subgroup need not be hyperspecial.

* `PinnedForm.algebraMap_mem_closureIntegers_iff`: an element of `F_v` that is integral in the algebraic closure of
  `F_v` belongs to the ring of integers `𝒪_v`.
* `PinnedForm.exists_forall_mul_mem_integers`: every regular function on `H` is bounded on the standard subgroup, that
  is, its values have a common denominator.
* `PinnedForm.ord_characterValue_of_mem_standardSubgroup`: the values of a character of `H` on the standard subgroup are
  units of `𝒪_v`. Indeed, the values at all powers of an element are bounded.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct
open scoped PlaceCompletionExtension

namespace Functoriality.PinnedForm

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- An element of `F_v` belongs to the ring of integers exactly if it is integral over this ring as an element of the
algebraic closure of `F_v`. -/
theorem algebraMap_mem_closureIntegers_iff {v : Place k F} {x : v.Completion} :
    algebraMap v.Completion (AlgebraicClosure v.Completion) x ∈ closureIntegers v ↔
      x ∈ v.completionPlace.integers := by
  change IsIntegral v.completionPlace.integers (algebraMap v.Completion (AlgebraicClosure v.Completion) x) ↔ _
  rw [isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

variable [IsGlobalFunctionField k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H) {v : Place k F}

/-- Every regular function `b` on a group with a pinned form is **bounded** on the standard subgroup at a place `v`:
there is a common denominator `s` of its values. -/
theorem exists_forall_mul_mem_integers (v : Place k F) (b : H.obj) : ∃ s : v.completionPlace.integers, s ≠ 0 ∧
    ∀ h ∈ P.standardSubgroup v, (s : v.Completion) * h.ofConv b ∈ v.completionPlace.integers := by
  let i : PlaceEmbedding v := IsAlgClosed.lift
  let e (h : Points H v.Completion) : AlgebraicClosure F ⊗[F] H.obj →ₐ[F] AlgebraicClosure v.Completion :=
    Algebra.TensorProduct.productMap i
      (((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F).comp h.ofConv)
  -- the functions on `H` over the algebraic closure come from functions on the split group, whose values are integral
  have key (z : AlgebraicClosure F ⊗[k] P.split) : ∃ s : v.completionPlace.integers, s ≠ 0 ∧
      ∀ h ∈ P.standardSubgroup v, algebraMap v.completionPlace.integers (AlgebraicClosure v.Completion) s *
        e h (P.equiv z) ∈ closureIntegers v := by
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have hc : IsAlgebraic v.completionPlace.integers (i c) :=
        (IsFractionRing.isAlgebraic_iff v.completionPlace.integers v.Completion (AlgebraicClosure v.Completion)).mpr
          (Algebra.IsAlgebraic.isAlgebraic _)
      obtain ⟨s, hs, hsc⟩ := hc.exists_integral_multiple
      refine ⟨s, hs, fun h hh ↦ ?_⟩
      have h₁ : e h (P.equiv (c ⊗ₜ a)) = i c * (P.splitPoint i h).ofConv a := by
        have h₂ : P.equiv (c ⊗ₜ a) = c • P.equiv (1 ⊗ₜ a) := by
          rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h₂, Algebra.smul_def, map_mul, P.splitPoint_apply, Algebra.TensorProduct.algebraMap_apply]
        exact congrArg (· * _) (by simp [e])
      rw [h₁, ← mul_assoc, ← Algebra.smul_def]
      exact mul_mem hsc ((P.mem_standardSubgroup_iff i).mp hh a)
    | add x y hx hy =>
      obtain ⟨s, hs, h₁⟩ := hx
      obtain ⟨t, ht, h₂⟩ := hy
      have hO (s : v.completionPlace.integers) :
          algebraMap v.completionPlace.integers (AlgebraicClosure v.Completion) s ∈ closureIntegers v :=
        isIntegral_algebraMap
      refine ⟨s * t, mul_ne_zero hs ht, fun h hh ↦ ?_⟩
      convert add_mem (mul_mem (hO t) (h₁ h hh)) (mul_mem (hO s) (h₂ h hh)) using 1
      rw [map_add, map_add, map_mul]
      ring
  obtain ⟨s, hs, hs'⟩ := key (P.equiv.symm (1 ⊗ₜ b))
  refine ⟨s, hs, fun h hh ↦ algebraMap_mem_closureIntegers_iff.mp ?_⟩
  have h₁ : e h (1 ⊗ₜ b) = algebraMap v.Completion (AlgebraicClosure v.Completion) (h.ofConv b) := by simp [e]
  have h₂ := hs' h hh
  rw [BialgEquiv.apply_symm_apply, h₁] at h₂
  rw [map_mul]
  exact h₂

/-- If all integers `N + m * d` are nonnegative, then `d = 0`. -/
private theorem eq_zero_of_forall_nonneg_add_mul {N d : ℤ} (h : ∀ m : ℤ, 0 ≤ N + m * d) : d = 0 := by
  by_contra hd
  have h₁ := h (-(N + 1) * d)
  have h₂ := h 0
  have h₃ : 0 < d * d := mul_self_pos.mpr hd
  nlinarith

/-- The value of a character `χ` of a group with a pinned form at an element of the standard subgroup is a unit of the
ring of integers of `F_v`. -/
theorem ord_characterValue_of_mem_standardSubgroup (χ : GroupLike F H.obj) {h : Points H v.Completion}
    (hh : h ∈ P.standardSubgroup v) : v.completionPlace.ord (χ.characterValue v.Completion h : v.Completion) = 0 := by
  -- the orders of the values at the powers of `h` are bounded from below
  obtain ⟨s, hs, hs'⟩ := P.exists_forall_mul_mem_integers v (χ : H.obj)
  refine eq_zero_of_forall_nonneg_add_mul (N := v.completionPlace.ord (s : v.Completion)) fun m ↦ ?_
  have h₁ := hs' (h ^ m) (zpow_mem hh m)
  rwa [← GroupLike.val_characterValue, map_zpow, Place.mem_integers_iff_ord_nonneg,
    Place.ord_mul _ (fun h ↦ hs (Subtype.ext h)) (Units.ne_zero _), Units.val_zpow_eq_zpow_val, Place.ord_zpow] at h₁

end Functoriality.PinnedForm
