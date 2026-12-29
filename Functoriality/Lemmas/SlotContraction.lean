/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SymplecticContraction
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Symmetric
public import TauCeti.LinearAlgebra.PiTensorProduct.Contraction
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.IotaMulti
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Pairing two slots of an antisymmetric tensor

A bilinear form `β` on a module `M` pairs two slots of a tensor power of `M` and leaves the other slots alone
(`LinearMap.contractTensorPair`). The antisymmetrization `exteriorPower.toTensorPower` embeds the exterior power `⋀ⁿ M`
in the tensor power. This file compares this pairing with the contraction of the exterior power by an alternating form
(`contractForm`):

* `contractTensorPair_toTensorPower_eq_zero_iff`: let `M` be flat, for example a vector space. The pairing of two slots
  of `x ∈ ⋀ⁿ M` by `β` is zero if and only if the contraction of `x` by the alternating form `β(v, w) - β(w, v)` is
  zero. So this condition does not depend on the two slots, and it does not change if a symmetric form is added to `β`;
* `eq_zero_of_contractTensorPair_toTensorPower_eq_zero`: over a field of characteristic zero, let `M` have dimension
  `2 n` and let `β(v, w) - β(w, v)` be nondegenerate. Then an antisymmetric tensor of degree `m > n` is zero if the
  pairing of two of its slots by `β` is zero.

This is used for Theorem 33.13. If `β` pairs only the vectors of a direct factor of `M`, then the first statement can be
combined with `prodEquivTensor_apply_eq_zero_of_contractForm_eq_zero`, which bounds the degree of `x` in this factor.

*Proof.*
* The antisymmetrization of `v₀ ∧ ⋯ ∧ vₙ₊₁` is the sum of `sign σ • v_{σ 0} ⊗ ⋯ ⊗ v_{σ (n + 1)}` over all permutations
  `σ`. Sort this sum by the entry in slot `0`, then by the entry in slot `1`. The pairing of these two slots gives the
  antisymmetrization of `∑ⱼ (-1)ʲ β(vⱼ, ·) ⌟ (v₀ ∧ ⋯ ∧ vₙ₊₁ without vⱼ)`. This is the contraction of `v₀ ∧ ⋯ ∧ vₙ₊₁` by
  `β(v, w) - β(w, v)` (`contractForm_sub_flip_ιMulti`).
* A permutation of the slots changes an antisymmetric tensor by a sign, which gives all other pairs of slots.
* The antisymmetrization is injective because `M` is flat. The second statement now follows from
  `exists_contractForm_eq_zero_iff_of_nondegenerate`.
-/

@[expose] public section

open CliffordAlgebra Module
open scoped TensorProduct

namespace Functoriality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The contraction by `β(v, w) - β(w, v)` of a product of vectors is
`Λ (v₀ ∧ ⋯ ∧ vₙ) = ∑ⱼ (-1)ʲ β(vⱼ, ·) ⌟ (v₀ ∧ ⋯ ∧ vₙ without vⱼ)`. -/
theorem contractForm_sub_flip_ιMulti (β : LinearMap.BilinForm R M) {n : ℕ} (v : Fin (n + 1) → M) :
    contractForm (β - β.flip) β.isAlt_sub_flip (ExteriorAlgebra.ιMulti R (n + 1) v) =
      ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) •
        contractLeft (Q := (0 : QuadraticForm R M)) (β (v j)) (ExteriorAlgebra.ιMulti R n (j.removeNth v)) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_succ_apply]
  | succ n ih =>
    have h (i : Fin (n + 1)) : (-1 : R) ^ (i.succ : ℕ) • contractLeft (Q := (0 : QuadraticForm R M)) (β (v i.succ))
        (ExteriorAlgebra.ιMulti R (n + 1) (i.succ.removeNth v)) =
        -(((-1) ^ (i : ℕ) * β.flip (v 0) (Matrix.vecTail v i)) •
            ExteriorAlgebra.ιMulti R n (i.removeNth (Matrix.vecTail v))) +
          ExteriorAlgebra.ι R (v 0) * ((-1 : R) ^ (i : ℕ) • contractLeft (Q := (0 : QuadraticForm R M))
            (β (Matrix.vecTail v i)) (ExteriorAlgebra.ιMulti R n (i.removeNth (Matrix.vecTail v)))) := by
      rw [ExteriorAlgebra.ιMulti_succ_removeNth_succ, contractLeft_ι_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        smul_sub, mul_smul_comm, mul_smul, neg_sub, neg_add_eq_sub]
      rfl
    rw [ExteriorAlgebra.ιMulti_succ_apply, contractForm_ι_mul, ih, Fin.sum_univ_succ (n := n + 1), LinearMap.sub_apply,
      map_sub, LinearMap.sub_apply, TauCeti.ExteriorAlgebra.contractLeft_ιMulti (β.flip (v 0)),
      Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Fin.val_zero,
      pow_zero, one_smul, Fin.removeNth_zero, ← add_assoc, ← sub_eq_add_neg]
    rfl

/-! ### The first two slots -/

/-- The slots of `Fin (n + 2)` other than `0` and `1`, numbered from `0`. -/
private noncomputable def slotEquiv (n : ℕ) : {a : Fin (n + 2) // a ≠ 0 ∧ a ≠ 1} ≃ Fin n := by
  refine (Equiv.ofBijective (fun k : Fin n ↦ ⟨k.succ.succ, Fin.succ_ne_zero _, fun h ↦
    Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))⟩) ⟨fun k l h ↦ ?_, ?_⟩).symm
  · exact Fin.succ_injective _ (Fin.succ_injective _ (congrArg Subtype.val h))
  · rintro ⟨a, h0, h1⟩
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := b) fun h ↦ h1 (by rw [h, Fin.succ_zero_eq_one])
    exact ⟨c, rfl⟩

/-- The pairing of the slots `0` and `1`, with the other slots numbered from `0`. -/
private noncomputable def contractFirst (β : LinearMap.BilinForm R M) (n : ℕ) : (⨂[R]^(n + 2) M) →ₗ[R] ⨂[R]^n M :=
  (PiTensorProduct.reindex R (fun _ ↦ M) (slotEquiv n)).toLinearMap ∘ₗ β.contractTensorPair 0 1 zero_ne_one

/-- The map `contractFirst` on pure tensors. -/
private theorem contractFirst_tprod (β : LinearMap.BilinForm R M) (n : ℕ) (w : Fin (n + 2) → M) :
    contractFirst β n (PiTensorProduct.tprod R w) =
      β (w 0) (w 1) • PiTensorProduct.tprod R fun k : Fin n ↦ w k.succ.succ := by
  rw [contractFirst, LinearMap.comp_apply, LinearMap.contractTensorPair_tprod, map_smul]
  exact congrArg _ (PiTensorProduct.reindex_tprod _ _)

/-- Pairing the slots `0` and `1` of an antisymmetric tensor by `β` is the contraction by `β(v, w) - β(w, v)`. -/
private theorem contractFirst_toTensorPower (β : LinearMap.BilinForm R M) (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    contractFirst β n (exteriorPower.toTensorPower R M (n + 2) x) =
      exteriorPower.toTensorPower R M n (contractFormPower (β - β.flip) β.isAlt_sub_flip n x) := by
  suffices h : contractFirst β n ∘ₗ exteriorPower.toTensorPower R M (n + 2) =
      exteriorPower.toTensorPower R M n ∘ₗ contractFormPower (β - β.flip) β.isAlt_sub_flip n from
    LinearMap.congr_fun h x
  refine LinearMap.ext_on (exteriorPower.ιMulti_span R (n + 2) M) ?_
  rintro _ ⟨v, rfl⟩
  have h1 : contractFormPower (β - β.flip) β.isAlt_sub_flip n (exteriorPower.ιMulti R (n + 2) v) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * β (v j) (j.removeNth v k)) •
        exteriorPower.ιMulti R n (k.removeNth (j.removeNth v)) := by
    refine Subtype.ext ?_
    rw [coe_contractFormPower_apply, exteriorPower.ιMulti_apply_coe, contractForm_sub_flip_ιMulti]
    simp only [TauCeti.ExteriorAlgebra.contractLeft_ιMulti, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      exteriorPower.ιMulti_apply_coe]
  have hz (k : ℕ) (y : ⨂[R]^n M) : (-1 : ℤ) ^ k • y = (-1 : R) ^ k • y := by
    rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- Expand the sum over all permutations by the entries that come first and second.
  have h2 (u : Fin (n + 1) → M) (m : M) : ∑ τ : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign τ •
      (β m ((u ∘ τ) 0) • PiTensorProduct.tprod R fun k : Fin n ↦ (u ∘ τ) k.succ) =
      ∑ k : Fin (n + 1), ((-1) ^ (k : ℕ) * β m (u k)) •
        exteriorPower.toTensorPower R M n (exteriorPower.ιMulti R n (k.removeNth u)) := by
    rw [TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
      (fun w : Fin (n + 1) → M ↦ β m (w 0) • PiTensorProduct.tprod R fun k : Fin n ↦ w k.succ) u]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hz, mul_smul, exteriorPower.toTensorPower_apply_ιMulti, Finset.smul_sum (r := β m (u k))]
    exact congrArg _ (Finset.sum_congr rfl fun ρ _ ↦ smul_comm _ _ _)
  have h3 (σ : Equiv.Perm (Fin (n + 2))) :
      contractFirst β n (Equiv.Perm.sign σ • PiTensorProduct.tprod R fun i ↦ v (σ i)) = Equiv.Perm.sign σ •
        (β ((v ∘ σ) 0) ((v ∘ σ) 1) • PiTensorProduct.tprod R fun k : Fin n ↦ (v ∘ σ) k.succ.succ) := by
    rw [Units.smul_def, map_zsmul, contractFirst_tprod]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, exteriorPower.toTensorPower_apply_ιMulti, map_sum, map_sum,
    Finset.sum_congr rfl fun σ _ ↦ h3 σ, TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
      (fun w : Fin (n + 2) → M ↦ β (w 0) (w 1) • PiTensorProduct.tprod R fun k : Fin n ↦ w k.succ.succ) v]
  simp_rw [map_smul, map_sum, map_smul, ← h2]
  exact Finset.sum_congr rfl fun j _ ↦ hz _ _

/-! ### Two arbitrary slots -/

/-- A permutation of the slots multiplies an antisymmetric tensor by the sign of the permutation. -/
private theorem reindex_toTensorPower {n : ℕ} (e : Equiv.Perm (Fin n)) (x : ⋀[R]^n M) :
    PiTensorProduct.reindex R (fun _ ↦ M) e (exteriorPower.toTensorPower R M n x) =
      Equiv.Perm.sign e • exteriorPower.toTensorPower R M n x := by
  suffices h : (PiTensorProduct.reindex R (fun _ ↦ M) e).toLinearMap ∘ₗ exteriorPower.toTensorPower R M n =
      ((Equiv.Perm.sign e : ℤ) : R) • exteriorPower.toTensorPower R M n from
    (LinearMap.congr_fun h x).trans (Int.cast_smul_eq_zsmul R _ _)
  refine LinearMap.ext_on (exteriorPower.ιMulti_span R n M) ?_
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.smul_apply, exteriorPower.toTensorPower_apply_ιMulti, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight e⁻¹) _ _ fun σ ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, Units.smul_def, map_zsmul, PiTensorProduct.reindex_tprod, Int.cast_smul_eq_zsmul,
    Units.smul_def, smul_smul, ← Units.val_mul, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    mul_left_comm, Int.units_mul_self, mul_one]
  rfl

/-- **Pairing two slots of an antisymmetric tensor.** Let `β` be a bilinear form on a flat module `M`, for example on a
vector space, and let `x` be an element of `⋀ⁿ M`, embedded in the tensor power as an antisymmetric tensor. The pairing
of any two different slots of `x` by `β` is zero if and only if the contraction of `x` by the alternating form
`β(v, w) - β(w, v)` is zero. -/
theorem contractTensorPair_toTensorPower_eq_zero_iff [Module.Flat R M] (β : LinearMap.BilinForm R M) {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (x : ⋀[R]^n M) :
    β.contractTensorPair i j hij (exteriorPower.toTensorPower R M n x) = 0 ↔
      contractForm (β - β.flip) β.isAlt_sub_flip x = 0 := by
  obtain _ | _ | n := n
  · exact i.elim0
  · exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
  -- Move the slots `i` and `j` to the slots `0` and `1`.
  have := Equiv.Perm.isMultiplyPretransitive (Fin (n + 2)) 2
  obtain ⟨e, he0, he1⟩ := MulAction.is_two_pretransitive_iff.1 this (zero_ne_one : (0 : Fin (n + 2)) ≠ 1) hij
  obtain rfl : e 0 = i := he0
  obtain rfl : e 1 = j := he1
  have h := β.contractTensorPair_reindex 0 1 zero_ne_one e (exteriorPower.toTensorPower R M (n + 2) x)
  rw [reindex_toTensorPower, Units.smul_def, map_zsmul, ← Units.smul_def] at h
  replace h := congrArg (· = 0) h
  simp only [LinearEquiv.map_eq_zero_iff] at h
  have h0 : β.contractTensorPair (e 0) (e 1) hij (exteriorPower.toTensorPower R M (n + 2) x) = 0 ↔
      β.contractTensorPair 0 1 zero_ne_one (exteriorPower.toTensorPower R M (n + 2) x) = 0 := by
    rw [← h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h1 | h1 <;> simp [h1]
  rw [h0, ← LinearEquiv.map_eq_zero_iff (PiTensorProduct.reindex R (fun _ ↦ M) (slotEquiv n))]
  change contractFirst β n (exteriorPower.toTensorPower R M (n + 2) x) = 0 ↔ _
  rw [contractFirst_toTensorPower, map_eq_zero_iff _ exteriorPower.toTensorPower_injective_of_flat,
    ← coe_contractFormPower_apply, ZeroMemClass.coe_eq_zero]

/-- Let `V` be a space of dimension `2 n` over a field of characteristic zero, and let `β` be a bilinear form on `V`
such that the alternating form `β(v, w) - β(w, v)` is nondegenerate. An antisymmetric tensor of degree `m > n` is zero
if the pairing of two of its slots by `β` is zero. -/
theorem eq_zero_of_contractTensorPair_toTensorPower_eq_zero {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {β : LinearMap.BilinForm K V} (hβ : (β - β.flip).Nondegenerate) {n m : ℕ}
    (hn : finrank K V = 2 * n) (hm : n < m) {i j : Fin m} (hij : i ≠ j) {x : ⋀[K]^m V}
    (h : β.contractTensorPair i j hij (exteriorPower.toTensorPower K V m x) = 0) : x = 0 := by
  by_contra hx
  exact hm.not_ge <| (exists_contractForm_eq_zero_iff_of_nondegenerate _ β.isAlt_sub_flip hβ hn).1
    ⟨x, x.2, fun h0 ↦ hx (Subtype.ext h0), (contractTensorPair_toTensorPower_eq_zero_iff β hij x).1 h⟩

end Functoriality
