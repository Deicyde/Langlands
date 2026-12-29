/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator

/-!
# Contraction of exterior powers by an alternating form

Let `ω` be an alternating form on a module `M`. The contraction `Λ` by `ω` lowers the degree in the exterior algebra of
`M` by two. This file defines it over every commutative ring (`contractForm`, and `contractFormPower` for the maps
`⋀ᵐ⁺² M → ⋀ᵐ M`) and finds its kernel in the following sense, over fields of characteristic zero:

* `exists_contractForm_eq_zero_iff_of_nondegenerate`: if `ω` is a nondegenerate form on a space of dimension `2 n`, then
  `Λ` kills a nonzero multivector of degree `m` if and only if `m ≤ n`;
* `exists_contractForm_eq_zero_iff`: for every alternating form `ω` on a space `V` of finite dimension the condition is
  `2 m ≤ dim V + dim (rad ω)`;
* `injective_contractFormPower_iff_of_nondegenerate` and `injective_contractFormPower_iff`: the same results as
  criteria for the injectivity of the maps `⋀ᵐ⁺² V → ⋀ᵐ V`;
* `prodEquivTensor_apply_eq_zero_of_contractForm_eq_zero`: let `ω` be a form on `V × U` that has `U` in its radical and
  is nondegenerate on the space `V` of dimension `2 n`. If `Λ x = 0` for some `x ∈ ⋀ᵐ (V × U)`, then the component of
  `x` in `⋀ⁱ V ⊗ ⋀ᵐ⁻ⁱ U` is zero for every `i > n`.

This is used for Theorem 33.13. The file `Functoriality.Lemmas.SlotContraction` compares `Λ` with the pairing of two
slots of an antisymmetric tensor.

*Proof.*
* Let `pᵢ, qᵢ` for `i = 1, …, n` be a symplectic basis with `ω(qᵢ, pᵢ) = 1`, and let `τ = ∑ qᵢ ∧ pᵢ`. Then
  `Λ (τ ∧ x) = (n - m) x + τ ∧ Λ x` for `x` of degree `m` (`contractForm_bivector_mul`). If `Λ x = 0`, it follows that
  `Λ (τᵏ⁺¹ ∧ x) = (k + 1) (n - m - k) τᵏ ∧ x` (`contractForm_bivector_pow_mul`). If also `x ≠ 0`, take the least `k`
  with `τᵏ⁺¹ ∧ x = 0`. Then `n - m - k = 0`, so `m ≤ n`.
* A form `ω` with radical `N` extends to a nondegenerate form on `V ⊕ N*`, a space of dimension `dim V + dim N`, and the
  inclusion of `V` commutes with the contractions (`contractForm_map`).
* Conversely, `Λ` vanishes on the exterior algebra of an isotropic subspace `A` (`contractForm_map_subtype_eq_zero`). A
  maximal one satisfies `2 dim A = dim V + dim N`, so `⋀ᵐ A` contains a nonzero element of the kernel if
  `2 m ≤ dim V + dim N`. This half holds over every field (`exists_contractForm_eq_zero`).
* If `U` lies in the radical of a form on `V × U`, then the contraction of `⋀ (V × U) = ⋀ V ⊗ ⋀ U` is the contraction of
  the first factor (`contractForm_mul_map`). It is injective wherever the contraction of `⋀ V` is injective, because
  `⋀ U` is flat.

The condition on the characteristic is needed. For example, in characteristic two and for `n = 3` the contraction kills
the element `∑ qᵢ ∧ pᵢ ∧ qⱼ ∧ pⱼ` of degree four, where the sum is over `i < j`.
-/

@[expose] public section

open CliffordAlgebra Module
open scoped TensorProduct

namespace Functoriality

/-! ### The contraction -/

section Contraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The contraction `Λ` of the exterior algebra of `M` by an alternating form `ω`: the linear map with `Λ 1 = 0` and
`Λ (v ∧ x) = ω(v, ·) ⌟ x + v ∧ Λ x` (`contractForm_ι_mul`). In particular `Λ (u ∧ v) = ω(u, v)`. -/
noncomputable def contractForm (ω : LinearMap.BilinForm R M) (hω : ω.IsAlt) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  foldr' (0 : QuadraticForm R M)
    ((contractLeft ∘ₗ ω).compl₂ (LinearMap.fst R _ _) +
      ((Algebra.lmul R (ExteriorAlgebra R M)).toLinearMap ∘ₗ ExteriorAlgebra.ι R).compl₂ (LinearMap.snd R _ _))
    (fun v x fx ↦ by
      have h : ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R v * fx) = 0 := by
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      simp [contractLeft_ι_mul, hω.self_eq_zero, mul_add, h])
    0

variable (ω : LinearMap.BilinForm R M) (hω : ω.IsAlt)

/-- The contraction by a form vanishes on scalars. -/
@[simp]
theorem contractForm_algebraMap (r : R) : contractForm ω hω (algebraMap R _ r) = 0 :=
  (foldr'_algebraMap _ _ _ _ _).trans (smul_zero r)

/-- The recursion that defines the contraction by a form. -/
theorem contractForm_ι_mul (v : M) (x : ExteriorAlgebra R M) :
    contractForm ω hω (ExteriorAlgebra.ι R v * x) =
      contractLeft (Q := (0 : QuadraticForm R M)) (ω v) x + ExteriorAlgebra.ι R v * contractForm ω hω x :=
  foldr'_ι_mul _ _ _ _ _ _

/-- The contraction by a form vanishes on vectors. -/
@[simp]
theorem contractForm_ι (v : M) : contractForm ω hω (ExteriorAlgebra.ι R v) = 0 := by
  have h1 : contractForm ω hω 1 = 0 := by simpa using contractForm_algebraMap ω hω 1
  simpa [h1] using contractForm_ι_mul ω hω v 1

/-- The contraction of a product with two vectors in front. -/
theorem contractForm_ι_mul_ι_mul (u v : M) (x : ExteriorAlgebra R M) :
    contractForm ω hω (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * x) =
      ω u v • x - ExteriorAlgebra.ι R v * contractLeft (Q := (0 : QuadraticForm R M)) (ω u) x +
        ExteriorAlgebra.ι R u * contractLeft (Q := (0 : QuadraticForm R M)) (ω v) x +
          ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * contractForm ω hω x := by
  rw [mul_assoc, contractForm_ι_mul, contractForm_ι_mul, contractLeft_ι_mul, mul_add, mul_assoc, add_assoc]

/-- The contraction of `u ∧ v` by `ω` is `ω(u, v)`. -/
theorem contractForm_ι_mul_ι (u v : M) :
    contractForm ω hω (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = algebraMap R _ (ω u v) := by
  simp [contractForm_ι_mul]

/-- The contraction by a form vanishes in degrees `0` and `1`. -/
theorem contractForm_eq_zero_of_lt_two {m : ℕ} (hm : m < 2) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^m M) :
    contractForm ω hω x = 0 := by
  interval_cases m
  · rw [ExteriorAlgebra.exteriorPower, pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    exact contractForm_algebraMap ω hω r
  · rw [← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hx, contractForm_ι]

/-- The contraction by a form lowers the degree by two. -/
theorem contractForm_mem_exteriorPower {m : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(m + 2) M) :
    contractForm ω hω x ∈ ⋀[R]^m M := by
  suffices h : ∀ i, ∀ x ∈ ⋀[R]^i M, contractForm ω hω x ∈ ⋀[R]^(i - 2) M from h _ x hx
  intro i x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    obtain _ | _ | i := i
    · rw [contractForm_eq_zero_of_lt_two ω hω (m := 1) one_lt_two
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v hx)]
      exact zero_mem _
    · rw [contractForm_ι_mul, contractForm_eq_zero_of_lt_two ω hω one_lt_two hx, mul_zero, add_zero]
      exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hx
    · rw [contractForm_ι_mul]
      exact add_mem (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hx)
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower v ih)

/-- The contraction by an alternating form as a map `⋀ᵐ⁺² M → ⋀ᵐ M`. -/
noncomputable def contractFormPower (m : ℕ) : ⋀[R]^(m + 2) M →ₗ[R] ⋀[R]^m M :=
  (contractForm ω hω).restrict fun _ ↦ contractForm_mem_exteriorPower ω hω

/-- The map `contractFormPower` is the restriction of `contractForm`. -/
@[simp]
theorem coe_contractFormPower_apply (m : ℕ) (x : ⋀[R]^(m + 2) M) :
    (contractFormPower ω hω m x : ExteriorAlgebra R M) = contractForm ω hω x :=
  rfl

/-- **Naturality.** A linear map that respects two alternating forms commutes with the contractions by these forms. -/
theorem contractForm_map {N : Type*} [AddCommGroup N] [Module R N] (ω' : LinearMap.BilinForm R N) (hω' : ω'.IsAlt)
    (f : M →ₗ[R] N) (hf : ∀ x y, ω' (f x) (f y) = ω x y) (x : ExteriorAlgebra R M) :
    contractForm ω' hω' (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (contractForm ω hω x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, contractForm_algebraMap, contractForm_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    have h : ω' (f v) ∘ₗ f = ω v := LinearMap.ext (hf v)
    change contractForm ω' hω' (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) =
      ExteriorAlgebra.map f (contractForm ω hω (ExteriorAlgebra.ι R v * x))
    rw [map_mul, ExteriorAlgebra.map_apply_ι, contractForm_ι_mul, contractForm_ι_mul, hx,
      ExteriorAlgebra.contractLeft_map, h, map_add, map_mul, ExteriorAlgebra.map_apply_ι]

/-- **Isotropic subspaces.** The contraction by `ω` vanishes on the exterior algebra of a submodule `A` on which `ω` is
zero. -/
theorem contractForm_map_subtype_eq_zero {A : Submodule R M} (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (x : ExteriorAlgebra R A) : contractForm ω hω (ExteriorAlgebra.map A.subtype x) = 0 := by
  have h0 (x : ExteriorAlgebra R A) : contractForm (0 : LinearMap.BilinForm R A) (fun _ ↦ rfl) x = 0 := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact contractForm_algebraMap _ _ r
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | ι_mul x v hx => exact (contractForm_ι_mul _ _ v x).trans (by simp [hx])
  rw [contractForm_map 0 (fun _ ↦ rfl) ω hω A.subtype (fun x y ↦ hA x x.2 y y.2), h0, map_zero]

/-- **Factors from the radical.** The contraction by `ω` is linear over the exterior algebra of the radical of `ω`: it
satisfies `Λ (x ∧ y) = Λ x ∧ y` if `y` comes from a module that maps to the radical. -/
theorem contractForm_mul_map {N : Type*} [AddCommGroup N] [Module R N] (f : N →ₗ[R] M) (hf : ω ∘ₗ f = 0)
    (x : ExteriorAlgebra R M) (y : ExteriorAlgebra R N) :
    contractForm ω hω (x * ExteriorAlgebra.map f y) = contractForm ω hω x * ExteriorAlgebra.map f y := by
  have hf' (v : M) (w : N) : ω v (f w) = 0 := by
    rw [← hω.neg_eq, show ω (f w) = 0 from LinearMap.congr_fun hf w, LinearMap.zero_apply, neg_zero]
  have h1 (v : M) (y : ExteriorAlgebra R N) :
      contractLeft (Q := (0 : QuadraticForm R M)) (ω v) (ExteriorAlgebra.map f y) = 0 := by
    rw [ExteriorAlgebra.contractLeft_map, show ω v ∘ₗ f = 0 from LinearMap.ext (hf' v), map_zero, LinearMap.zero_apply,
      map_zero]
  have h2 (y : ExteriorAlgebra R N) : contractForm ω hω (ExteriorAlgebra.map f y) = 0 := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap r => rw [AlgHom.commutes, contractForm_algebraMap]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | ι_mul x v hx =>
      change contractForm ω hω (ExteriorAlgebra.map f (ExteriorAlgebra.ι R v * x)) = 0
      rw [map_mul, ExteriorAlgebra.map_apply_ι, contractForm_ι_mul, h1, hx, mul_zero, add_zero]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [← Algebra.smul_def, map_smul, h2, contractForm_algebraMap, smul_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | ι_mul x v hx =>
    change contractForm ω hω (ExteriorAlgebra.ι R v * x * ExteriorAlgebra.map f y) =
      contractForm ω hω (ExteriorAlgebra.ι R v * x) * ExteriorAlgebra.map f y
    rw [mul_assoc, contractForm_ι_mul, contractForm_ι_mul, hx, contractLeft_mul, h1, mul_zero, add_zero, add_mul,
      mul_assoc]

end Contraction

/-! ### The dual bivector -/

section Bivector

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  (ω : LinearMap.BilinForm R M) (hω : ω.IsAlt) (b : Basis (ι ⊕ ι) R M)

/-- Let `pᵢ = b (inl i)` and `qᵢ = b (inr i)` be a symplectic basis for `ω`, with `ω(qᵢ, pᵢ) = 1`, and let
`τ = ∑ qᵢ ∧ pᵢ`. On the exterior power of degree `m` the contraction `Λ` by `ω` satisfies
`Λ (τ ∧ x) = (card ι - m) x + τ ∧ Λ x`. -/
theorem contractForm_bivector_mul (hb : LinearMap.BilinForm.toMatrix b ω = Matrix.J ι R) {m : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^m M) :
    contractForm ω hω ((∑ i, ExteriorAlgebra.ι R (b (.inr i)) * ExteriorAlgebra.ι R (b (.inl i))) * x) =
      ((Fintype.card ι : R) - m) • x +
        (∑ i, ExteriorAlgebra.ι R (b (.inr i)) * ExteriorAlgebra.ι R (b (.inl i))) * contractForm ω hω x := by
  have h1 (i : ι) : ω (b (.inr i)) = b.coord (.inl i) := LinearMap.BilinForm.apply_inr_eq_coord_of_toMatrix_eq_J hb i
  have h2 (i : ι) : ω (b (.inl i)) = -b.coord (.inr i) :=
    LinearMap.BilinForm.apply_inl_eq_neg_coord_of_toMatrix_eq_J hb i
  have h3 (i : ι) : ω (b (.inr i)) (b (.inl i)) = 1 := by simp [h1]
  -- The two middle terms of `contractForm_ι_mul_ι_mul` add up to the number operator.
  have h4 := b.sum_ι_mul_contractLeft_coord hx
  rw [Fintype.sum_sum_type] at h4
  simp_rw [Finset.sum_mul, map_sum, contractForm_ι_mul_ι_mul, h3, h1, h2, map_neg, LinearMap.neg_apply, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← h4]
  simp only [one_smul, Finset.sum_const, Finset.card_univ]
  abel

/-- The iterated form of `contractForm_bivector_mul`:
`Λ (τᵏ⁺¹ ∧ x) = (k + 1) (card ι - m - k) τᵏ ∧ x` if `Λ x = 0` and `x` has degree `m`. -/
theorem contractForm_bivector_pow_mul (hb : LinearMap.BilinForm.toMatrix b ω = Matrix.J ι R) {m : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^m M) (h0 : contractForm ω hω x = 0) (k : ℕ) :
    contractForm ω hω
        ((∑ i, ExteriorAlgebra.ι R (b (.inr i)) * ExteriorAlgebra.ι R (b (.inl i))) ^ (k + 1) * x) =
      ((k + 1 : R) * (Fintype.card ι - m - k)) •
        ((∑ i, ExteriorAlgebra.ι R (b (.inr i)) * ExteriorAlgebra.ι R (b (.inl i))) ^ k * x) := by
  set τ := ∑ i, ExteriorAlgebra.ι R (b (.inr i)) * ExteriorAlgebra.ι R (b (.inl i)) with hτ
  have hτ2 : τ ∈ ⋀[R]^2 M := sum_mem fun i _ ↦ TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _
  induction k with
  | zero => simpa [h0] using contractForm_bivector_mul ω hω b hb hx
  | succ k ih =>
    have hmem : τ ^ (k + 1) * x ∈ ⋀[R]^((k + 1) • 2 + m) M :=
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (k + 1) hτ2) hx
    rw [pow_succ', mul_assoc, contractForm_bivector_mul ω hω b hb hmem, ← hτ, ih, mul_smul_comm, ← mul_assoc,
      ← pow_succ', ← add_smul]
    congr 1
    push_cast [smul_eq_mul]
    ring

end Bivector

/-! ### The kernel -/

section Kernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ω : LinearMap.BilinForm K V)
  (hω : ω.IsAlt)

/-- An alternating form on a space of dimension `N` with radical of dimension `d` has a nonzero multivector of degree
`m` in the kernel of its contraction if `2 m ≤ N + d`. This holds in every characteristic: a maximal isotropic subspace
`A` has dimension `(N + d) / 2`, and the contraction vanishes on `⋀ᵐ A`. -/
theorem exists_contractForm_eq_zero {m : ℕ} (hm : 2 * m ≤ finrank K V + finrank K (LinearMap.ker ω)) :
    ∃ x ∈ ⋀[K]^m V, x ≠ 0 ∧ contractForm ω hω x = 0 := by
  obtain ⟨A, -, hA⟩ := hω.exists_le_eq_orthogonal (bot_le : (⊥ : Submodule K V) ≤ _)
  have hker : LinearMap.ker ω ≤ A := by
    rw [hA]
    intro x hx
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun y _ ↦ ?_
    change ω y x = 0
    rw [← hω.neg_eq, LinearMap.mem_ker.1 hx, LinearMap.zero_apply, neg_zero]
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := ω) A
  rw [← hA, inf_eq_right.2 hker] at hdim
  let v : Fin m → A := fun i ↦ finBasis K A (Fin.castLE (by lia) i)
  have hv : LinearIndependent K v := (finBasis K A).linearIndependent.comp _ (Fin.castLE_injective _)
  refine ⟨exteriorPower.map m A.subtype (exteriorPower.ιMulti K m v), Subtype.property _, ?_, ?_⟩
  · rw [Ne, ZeroMemClass.coe_eq_zero, exteriorPower.map_apply_ιMulti, ← Ne, exteriorPower.ιMulti_ne_zero_iff]
    exact hv.map' A.subtype A.ker_subtype
  · rw [exteriorPower.coe_map]
    refine contractForm_map_subtype_eq_zero ω hω (fun x hx y hy ↦ ?_) _
    exact LinearMap.BilinForm.mem_orthogonal_iff.1 (hA.le hy) x hx

/-- The dimension bound for nondegenerate forms, by the relation of `contractForm_bivector_pow_mul`. -/
private theorem two_mul_le_of_nondegenerate [CharZero K] (hnd : ω.Nondegenerate) {m : ℕ} {x : ExteriorAlgebra K V}
    (hx : x ∈ ⋀[K]^m V) (hx0 : x ≠ 0) (h : contractForm ω hω x = 0) : 2 * m ≤ finrank K V := by
  obtain ⟨n, b, hb⟩ := hω.exists_basis_toMatrix_eq_J hnd
  have hn : finrank K V = 2 * n := by simp [finrank_eq_card_basis b, two_mul]
  set τ := ∑ i, ExteriorAlgebra.ι K (b (.inr i)) * ExteriorAlgebra.ι K (b (.inl i)) with hτ
  have hτ2 : τ ∈ ⋀[K]^2 V := sum_mem fun i _ ↦ TauCeti.ExteriorAlgebra.ι_mul_ι_mem_exteriorPower_two _ _
  -- The products `τᵏ ∧ x` vanish for large `k`. Take the first `k` for which this happens.
  have hex : ∃ k, τ ^ k * x = 0 := by
    have hmem : τ ^ (n + 1) * x ∈ ⋀[K]^((n + 1) • 2 + m) V :=
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (n + 1) hτ2) hx
    refine ⟨n + 1, ZeroMemClass.coe_eq_zero.2 (exteriorPower.eq_zero_of_finrank_lt _ ?_ ⟨_, hmem⟩)⟩
    rw [hn, smul_eq_mul]
    lia
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ hx0 (by simpa [h0] using Nat.find_spec hex)
  have hk0 : τ ^ (k + 1) * x = 0 := hk ▸ Nat.find_spec hex
  have hk1 : τ ^ k * x ≠ 0 := Nat.find_min hex (by lia)
  -- The contraction of `τᵏ⁺¹ ∧ x = 0` is `(k + 1) (n - m - k) τᵏ ∧ x`, so `n = m + k`.
  have hrel := contractForm_bivector_pow_mul ω hω b hb hx h k
  rw [← hτ, hk0, map_zero, eq_comm, smul_eq_zero_iff_left hk1, Fintype.card_fin, mul_eq_zero_iff_left
    (Nat.cast_add_one_ne_zero k), sub_sub, sub_eq_zero] at hrel
  have : n = m + k := by exact_mod_cast hrel
  lia

include hω in
omit [FiniteDimensional K V] in
/-- Every alternating form extends to a nondegenerate alternating form on the sum of the space with the dual of its
radical. -/
private theorem exists_nondegenerate_extension :
    ∃ ω' : LinearMap.BilinForm K (V × Dual K (LinearMap.ker ω)), ω'.IsAlt ∧ ω'.Nondegenerate ∧
      ∀ x y, ω' (LinearMap.inl K _ _ x) (LinearMap.inl K _ _ y) = ω x y := by
  obtain ⟨π, hπ⟩ := (LinearMap.ker ω).subtype.exists_leftInverse_of_injective (LinearMap.ker ω).ker_subtype
  have hπ' (z : LinearMap.ker ω) : π z = z := LinearMap.congr_fun hπ z
  let ω' : LinearMap.BilinForm K (V × Dual K (LinearMap.ker ω)) :=
    LinearMap.mk₂ K (fun x y ↦ ω x.1 y.1 + (y.2 (π x.1) - x.2 (π y.1)))
      (fun x x' y ↦ by simp; ring) (fun c x y ↦ by simp; ring) (fun x y y' ↦ by simp; ring) (fun c x y ↦ by simp; ring)
  have h' (x y) : ω' x y = ω x.1 y.1 + (y.2 (π x.1) - x.2 (π y.1)) := rfl
  have halt : ω'.IsAlt := fun x ↦ by simp [h', hω.self_eq_zero]
  refine ⟨ω', halt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).2 fun x hx ↦ ?_, fun x y ↦ by
    simp [h']⟩
  -- Pairing with the dual of the radical shows that `x.1` has no component in the radical.
  have h1 : π x.1 = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun f ↦ ?_
    simpa [h'] using hx (0, f)
  -- Pairing with the radical shows that `x.2 = 0`, and then `x.1` lies in the radical.
  have h2 : x.2 = 0 := by
    ext z
    have hz : ω x.1 z = 0 := by rw [← hω.neg_eq, LinearMap.mem_ker.1 z.2, LinearMap.zero_apply, neg_zero]
    simpa [h', hz, hπ'] using hx (z, 0)
  have h3 : x.1 ∈ LinearMap.ker ω := LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ by simpa [h', h2] using hx (y, 0))
  have h4 : x.1 = 0 := by simpa [h1] using (congrArg Subtype.val (hπ' ⟨x.1, h3⟩)).symm
  exact Prod.ext h4 h2

/-- **The kernel of the contraction by an alternating form.** Let `ω` be an alternating form on a space `V` of finite
dimension over a field of characteristic zero. The contraction by `ω` kills a nonzero multivector of degree `m` if and
only if `2 m ≤ dim V + dim (rad ω)`. -/
theorem exists_contractForm_eq_zero_iff [CharZero K] {m : ℕ} :
    (∃ x ∈ ⋀[K]^m V, x ≠ 0 ∧ contractForm ω hω x = 0) ↔ 2 * m ≤ finrank K V + finrank K (LinearMap.ker ω) := by
  refine ⟨fun ⟨x, hx, hx0, h⟩ ↦ ?_, exists_contractForm_eq_zero ω hω⟩
  obtain ⟨ω', halt, hnd, hext⟩ := exists_nondegenerate_extension ω hω
  have h' := two_mul_le_of_nondegenerate ω' halt hnd (LinearMap.exteriorAlgebra_map_mem_exteriorPower _ hx)
    (fun h0 ↦ hx0 ?_) (by rw [contractForm_map ω hω ω' halt _ hext, h, map_zero])
  · rwa [finrank_prod, Subspace.dual_finrank_eq] at h'
  · exact ExteriorAlgebra.map_injective_field (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)
      (h0.trans (map_zero _).symm)

/-- **The kernel of the contraction by a symplectic form.** Let `ω` be a nondegenerate alternating form on a space of
dimension `2 n` over a field of characteristic zero. The contraction by `ω` kills a nonzero multivector of degree `m` if
and only if `m ≤ n`. -/
theorem exists_contractForm_eq_zero_iff_of_nondegenerate [CharZero K] (hnd : ω.Nondegenerate) {n : ℕ}
    (hn : finrank K V = 2 * n) {m : ℕ} :
    (∃ x ∈ ⋀[K]^m V, x ≠ 0 ∧ contractForm ω hω x = 0) ↔ m ≤ n := by
  rw [exists_contractForm_eq_zero_iff, hnd.ker_eq_bot, finrank_bot, hn]
  lia

/-- Let `ω` be an alternating form on a space `V` of finite dimension over a field of characteristic zero. The
contraction `⋀ᵐ⁺² V → ⋀ᵐ V` by `ω` is injective if and only if `dim V + dim (rad ω) < 2 (m + 2)`. -/
theorem injective_contractFormPower_iff [CharZero K] {m : ℕ} :
    Function.Injective (contractFormPower ω hω m) ↔ finrank K V + finrank K (LinearMap.ker ω) < 2 * (m + 2) := by
  rw [← not_le, ← exists_contractForm_eq_zero_iff ω hω, injective_iff_map_eq_zero]
  refine ⟨fun h ⟨x, hx, hx0, h0⟩ ↦ hx0 ?_, fun h x h0 ↦ ?_⟩
  · exact congrArg Subtype.val (h ⟨x, hx⟩ (Subtype.ext h0))
  · by_contra hx0
    exact h ⟨x, x.2, fun h' ↦ hx0 (Subtype.ext h'), congrArg Subtype.val h0⟩

/-- Let `ω` be a nondegenerate alternating form on a space `V` of dimension `2 n` over a field of characteristic zero.
The contraction `⋀ᵐ⁺² V → ⋀ᵐ V` by `ω` is injective if and only if the degree `m + 2` is larger than `n`. -/
theorem injective_contractFormPower_iff_of_nondegenerate [CharZero K] (hnd : ω.Nondegenerate) {n : ℕ}
    (hn : finrank K V = 2 * n) {m : ℕ} : Function.Injective (contractFormPower ω hω m) ↔ n < m + 2 := by
  rw [injective_contractFormPower_iff, hnd.ker_eq_bot, finrank_bot, hn]
  lia

end Kernel

/-! ### Forms that vanish on a direct factor -/

section Prod

/-- The contraction by a form is homogeneous of degree `-2`. -/
private theorem contractFormPower_homogeneousProj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ω : LinearMap.BilinForm R M) (hω : ω.IsAlt) (m : ℕ) (x : ExteriorAlgebra R M) :
    contractFormPower ω hω m (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) (m + 2) x) =
      TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) m (contractForm ω hω x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun k ↦ ⋀[R]^k M) with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous i x =>
    obtain hi | hi := lt_or_ge i 2
    · rw [TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) x.2 (by lia),
        contractForm_eq_zero_of_lt_two ω hω hi x.2, map_zero, map_zero]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have h := contractForm_mem_exteriorPower ω hω x.2
      obtain rfl | hj := eq_or_ne j m
      · rw [TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) x.2,
          TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) h]
        rfl
      · rw [TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) x.2 (by lia), map_zero,
          TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) h hj]

/-- Let `ω` be an alternating form on `M × N` with `N` in its radical. Then the contraction of
`⋀ (M × N) = ⋀ M ⊗ ⋀ N` by `ω` is the contraction of the factor `⋀ M` by the restriction of `ω`. -/
private theorem contractForm_prodEquivTensor_symm {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : LinearMap.BilinForm R (M × N)) (hω : ω.IsAlt) (hN : ω ∘ₗ .inr R M N = 0)
    (hM : (ω.comp (.inl R M N) (.inl R M N)).IsAlt) (y : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :
    contractForm ω hω ((ExteriorAlgebra.prodEquivTensor R M N).symm (GradedTensorProduct.of R _ _ y)) =
      (ExteriorAlgebra.prodEquivTensor R M N).symm
        (GradedTensorProduct.of R _ _ ((contractForm _ hM).rTensor (ExteriorAlgebra R N) y)) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul]
    change contractForm ω hω (ExteriorAlgebra.map (.inl R M N) a * ExteriorAlgebra.map (.inr R M N) b) =
      ExteriorAlgebra.map (.inl R M N) (contractForm _ hM a) * ExteriorAlgebra.map (.inr R M N) b
    rw [contractForm_mul_map ω hω _ hN, contractForm_map _ hM ω hω _ fun x y ↦ rfl]

/-- **Other factors.** Let `ω` be an alternating form on `V × U` over a field of characteristic zero, where `V` has
dimension `2 n`. Assume that `U` lies in the radical of `ω` and that the restriction of `ω` to `V` is nondegenerate. If
the contraction by `ω` kills `x ∈ ⋀ᵐ (V × U)`, then the component of `x` in `⋀ⁱ V ⊗ ⋀ᵐ⁻ⁱ U` is zero for every
`i > n`. -/
theorem prodEquivTensor_apply_eq_zero_of_contractForm_eq_zero {K V U : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U] (ω : LinearMap.BilinForm K (V × U))
    (hω : ω.IsAlt) (hU : ω ∘ₗ .inr K V U = 0) (hV : (ω.comp (.inl K V U) (.inl K V U)).Nondegenerate) {n : ℕ}
    (hn : finrank K V = 2 * n) {m : ℕ} {x : ⋀[K]^m (V × U)} (h : contractForm ω hω x = 0) {i : Fin (m + 1)}
    (hi : n < i) : TauCeti.exteriorPower.prodEquivTensor K V U m x i = 0 := by
  have halt : (ω.comp (.inl K V U) (.inl K V U)).IsAlt := fun v ↦ hω.self_eq_zero (v, 0)
  -- Let `y` be the element of `⋀ V ⊗ ⋀ U` that corresponds to `x`. The contraction of its first factor is zero.
  set y := (GradedTensorProduct.of K _ _).symm (ExteriorAlgebra.prodEquivTensor K V U x) with hy
  have hy0 : (contractForm _ halt).rTensor (ExteriorAlgebra K U) y = 0 := by
    rw [← (ExteriorAlgebra.prodEquivTensor K V U).symm_apply_apply x, ← GradedTensorProduct.symm_of_of _ _
      (ExteriorAlgebra.prodEquivTensor K V U x), contractForm_prodEquivTensor_symm ω hω hU halt, ← hy] at h
    simpa using h
  -- The contraction of `⋀ᵏ V` is injective for `k > n`, so the component of `y` of degree `k` in `⋀ V` is zero.
  have key (k : ℕ) (hk : n < k) :
      (TauCeti.homogeneousProj (fun k ↦ ⋀[K]^k V) k).rTensor (ExteriorAlgebra K U) y = 0 := by
    obtain hk2 | hk2 := lt_or_ge k 2
    · have : TauCeti.homogeneousProj (fun k ↦ ⋀[K]^k V) k = 0 :=
        LinearMap.ext fun z ↦ exteriorPower.eq_zero_of_finrank_lt _ (by lia) _
      rw [this, LinearMap.rTensor_zero, LinearMap.zero_apply]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      refine Module.Flat.rTensor_preserves_injective_linearMap (M := ExteriorAlgebra K U) _
        ((injective_contractFormPower_iff_of_nondegenerate _ halt hV hn).2 hk) ?_
      rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show contractFormPower _ halt l ∘ₗ _ = TauCeti.homogeneousProj (fun k ↦ ⋀[K]^k V) l ∘ₗ contractForm _ halt from
          LinearMap.ext (contractFormPower_homogeneousProj _ halt l), LinearMap.rTensor_comp, LinearMap.comp_apply, hy0,
        map_zero]
  rw [TauCeti.exteriorPower.prodEquivTensor_apply, ← hy, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
    key i hi, map_zero]

end Prod

end Functoriality
