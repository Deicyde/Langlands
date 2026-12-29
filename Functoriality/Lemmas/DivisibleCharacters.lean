/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Homomorphisms to a divisible group and the fixed points of an endomorphism

Let `φ` be an endomorphism of an abelian group `A`, and let `C` be a divisible abelian group, for example the group of
units of an algebraically closed field. We compare the homomorphisms from `A` to `C` with their restrictions to the
group of the fixed points of `φ`.

* `exists_forall_div_eq_of_forall_eq_one`: a homomorphism that is trivial on the fixed points is of the form
  `a ↦ σ a / σ (φ a)` for a homomorphism `σ`.
* `exists_invariant_forall_eq`: if `A` has no torsion and `φ` has finite order, then every homomorphism agrees on the
  fixed points with a homomorphism that is invariant under `φ`.

Both follow from the extension of homomorphisms to divisible groups. For the second result let `n` be the order of `φ`.
We extend the homomorphism `τ` along the injective map `a ↦ a ^ n` and evaluate the extension at the product of the
elements `φ^[i] a` for `i < n`. For a fixed point `a` this product is `a ^ n`.
-/

@[expose] public section

namespace Functoriality

variable {A C : Type*} [CommGroup A] [CommGroup C] [IsRootableBy C ℕ]

/-- A homomorphism from an abelian group to a divisible abelian group that is trivial on the fixed points of an
endomorphism `φ` is of the form `a ↦ σ a / σ (φ a)`. -/
theorem exists_forall_div_eq_of_forall_eq_one (φ : A →* A) {ρ : A →* C} (h : ∀ a, φ a = a → ρ a = 1) :
    ∃ σ : A →* C, ∀ a, σ a / σ (φ a) = ρ a := by
  obtain ⟨σ, hσ⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy (MonoidHom.id A / φ) ρ).2
    fun a ha ↦ h a (div_eq_one.1 ha).symm
  exact ⟨σ, fun a ↦ (map_div σ a (φ a)).symm.trans (DFunLike.congr_fun hσ a)⟩

/-- Let `φ` be an endomorphism of finite order of an abelian group without torsion. Every homomorphism from this group
to a divisible abelian group agrees on the fixed points of `φ` with a homomorphism that is invariant under `φ`. -/
theorem exists_invariant_forall_eq [HasUniqueRoots A] {φ : A →* A} {n : ℕ} (hn : n ≠ 0) (hφ : ∀ a, φ^[n] a = a)
    (τ : A →* C) : ∃ τ' : A →* C, (∀ a, τ' (φ a) = τ' a) ∧ ∀ a, φ a = a → τ' a = τ a := by
  obtain ⟨σ, hσ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy (f := powMonoidHom n)
    (pow_left_injective hn) τ
  let N : A →* A :=
    { toFun a := ∏ i ∈ Finset.range n, φ^[i] a
      map_one' := Finset.prod_eq_one fun i _ ↦ iterate_map_one φ i
      map_mul' a b := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ iterate_map_mul φ i a b }
  have hN (a : A) : N a = ∏ i ∈ Finset.range n, φ^[i] a := rfl
  refine ⟨σ.comp N, fun a ↦ congrArg σ ?_, fun a ha ↦ ?_⟩
  · -- the product is invariant, because `φ^[n] a = φ^[0] a`
    have h := (Finset.prod_range_succ' (fun i ↦ φ^[i] a) n).symm.trans (Finset.prod_range_succ _ n)
    simp only [hφ, Function.iterate_zero_apply, Function.iterate_succ_apply] at h
    exact mul_right_cancel h
  · rw [MonoidHom.comp_apply, hN, Finset.prod_congr rfl fun i _ ↦ Function.iterate_fixed ha i, Finset.prod_const,
      Finset.card_range]
    exact DFunLike.congr_fun hσ a

end Functoriality
