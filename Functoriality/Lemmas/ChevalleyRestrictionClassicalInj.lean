/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.Algebra.DualNumber.Matrix
public import TauCeti.RingTheory.MvPolynomial.Dominant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# All-degree injectivity and full `AlgEquiv`s for classical Chevalley restriction

For every natural number `n` and every infinite field `K` (`[Field K] [Infinite K]`) with
`(2 : K) ≠ 0`, this file proves all-degree injectivity of the Chevalley restriction homomorphism
on the intrinsic coordinate rings of the split classical Lie algebras `sp_{2n}(K)` (type `C_n`),
`so_{2n+1}(K)` (type `B_n`), and `so_{2n}(K)` (type `D_n`, for both `SO_{2n}(K)` and `O_{2n}(K)`),
and combines injectivity with all-degree surjectivity to obtain full `K`-algebra isomorphisms
(`AlgEquiv`) in all degrees (supporting Theorem 4.8 Piece `4.8b`):

* **Part 1 — Shared unipotent root-group & dominant conjugation engine
  (`unipMat`, `unipGL`, `det_unipMat_eq_one`, `unipMat_conj_inr_snd`, `ClassicalLieBasisData`,
  `lieCoordEquiv`, `eq_zero_of_unip_invariant_of_restrict_eq_zero`)**:
  constructs the quadratic unipotent root-group family `unipMat R X t = 1 + t X + (t^2 / 2) X^2`
  requiring only `(2 : K) ≠ 0` (valid in every odd characteristic, including characteristic `3`)
  for any `X ∈ 𝔤(S)` with `X^3 = 0` (reducing to `1 + t X` when `X^2 = 0`), proves `g(t)ᵀ S g(t) = S`
  and `det g(t) = 1`, computes its dual-number conjugation derivative `[X, H] = X H - H X`, and
  applies `TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt` at a regular
  diagonal Cartan element to prove all-degree injectivity of Cartan restriction on root-group
  invariants.
* **Part 2 — Classical Weyl invariant rings (`WeylBC`, `WeylBCInvariants`, `weylBCFreePolyEquiv`,
  `WeylD`, `WeylDInvariants`) and generic `FormLieInvariants` / `charpoly` bridge**:
  establishes the free polynomial structure of `W(B_n) = W(C_n)`-invariants and unifies
  conjugation-invariant subalgebras, Weyl equivariance, dominant injectivity, and `charpoly`
  surjectivity across classical bilinear forms.
* **Part 3 — Split symplectic `sp_{2n}(K)` (`spChevalleyRestrict_injective`,
  `spChevalleyRestrict_surjective`, `spChevalleyAlgEquiv`, `spChevalleyFreePolyEquiv`)**:
  verifies the `2n^2`-root + `n`-Cartan basis of `sp_{2n}(K)` (`E_α^2 = 0`) and deduces all-degree
  injectivity and full `AlgEquiv` onto `W(C_n)`-invariants.
* **Part 4 — Split even orthogonal `so_{2n}(K)` (`soEvenChevalleyRestrict_injective`,
  `oEvenChevalleyRestrict_injective`, `oEvenChevalleyAlgEquiv`, `oEvenChevalleyFreePolyEquiv`,
  `soEvenChevalleyAlgEquivOfSurjective`)**:
  verifies the `2n(n - 1)`-root + `n`-Cartan basis of `so_{2n}(K)` (`E_α^2 = 0`) and deduces
  all-degree injectivity for both `SO_{2n}(K)` and `O_{2n}(K)` together with full `AlgEquiv`s.
* **Part 5 — Split odd orthogonal `so_{2n+1}(K)` (`soOddChevalleyRestrict_injective`,
  `soOddChevalleyRestrict_surjective`, `soOddChevalleyAlgEquiv`, `soOddChevalleyFreePolyEquiv`)**:
  combines the `2n(n - 1)` long roots (`E_α^2 = 0`) lifted from `so_{2n}(K)` with the `2n` short
  roots (`E_α^3 = 0`) of `so_{2n+1}(K)` to deduce all-degree injectivity and full `AlgEquiv` onto
  `W(B_n)`-invariants.
-/

@[expose] public section

open scoped Matrix

namespace Functoriality.ClassicalChevalley

/-! ### Part 1: Shared unipotent root-group & dominant polynomial conjugation engine -/

section UnipotentDominantEngine

/-- Elementary matrix unit with `1` at `(i, j)` and `0` elsewhere. -/
def stdMat {m R : Type*} [DecidableEq m] [Zero R] [One R] (i j : m) : Matrix m m R :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0

@[simp]
theorem stdMat_apply {m R : Type*} [DecidableEq m] [Zero R] [One R] (i j r c : m) :
    (stdMat i j : Matrix m m R) r c = if r = i ∧ c = j then 1 else 0 :=
  rfl

@[simp]
theorem stdMat_transpose {m R : Type*} [DecidableEq m] [Zero R] [One R] (i j : m) :
    (stdMat i j : Matrix m m R)ᵀ = stdMat j i := by
  ext r c
  simp [stdMat, and_comm]

theorem stdMat_mul {m R : Type*} [Fintype m] [DecidableEq m] [Semiring R] (i j k l : m) :
    (stdMat i j : Matrix m m R) * stdMat k l = if j = k then stdMat i l else 0 := by
  ext r c
  simp only [Matrix.mul_apply, stdMat, Matrix.of_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc]
    · intro x _ hx
      simp [hx]
    · intro hnot
      exact (hnot (Finset.mem_univ j)).elim
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxj : x = j
    · subst hxj; simp [hjk]
    · simp [hxj]

theorem stdMat_comm_diagonal {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (i j : m) (d : m → R) :
    stdMat i j * Matrix.diagonal d - Matrix.diagonal d * stdMat i j = (d j - d i) • stdMat i j := by
  ext r c
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, stdMat_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : r = i ∧ c = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

theorem stdMat_sub_comm_diagonal {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (i₁ j₁ i₂ j₂ : m) (d : m → R) (c : R) (h1 : d j₁ - d i₁ = c) (h2 : d j₂ - d i₂ = c) :
    (stdMat i₁ j₁ - stdMat i₂ j₂) * Matrix.diagonal d -
      Matrix.diagonal d * (stdMat i₁ j₁ - stdMat i₂ j₂) = c • (stdMat i₁ j₁ - stdMat i₂ j₂) := by
  calc (stdMat i₁ j₁ - stdMat i₂ j₂) * Matrix.diagonal d -
          Matrix.diagonal d * (stdMat i₁ j₁ - stdMat i₂ j₂)
    _ = (stdMat i₁ j₁ * Matrix.diagonal d - Matrix.diagonal d * stdMat i₁ j₁) -
        (stdMat i₂ j₂ * Matrix.diagonal d - Matrix.diagonal d * stdMat i₂ j₂) := by
        simp only [sub_mul, mul_sub]; abel
    _ = c • (stdMat i₁ j₁ - stdMat i₂ j₂) := by
        rw [stdMat_comm_diagonal, stdMat_comm_diagonal, h1, h2, smul_sub]

theorem stdMat_add_comm_diagonal {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (i₁ j₁ i₂ j₂ : m) (d : m → R) (c : R) (h1 : d j₁ - d i₁ = c) (h2 : d j₂ - d i₂ = c) :
    (stdMat i₁ j₁ + stdMat i₂ j₂) * Matrix.diagonal d -
      Matrix.diagonal d * (stdMat i₁ j₁ + stdMat i₂ j₂) = c • (stdMat i₁ j₁ + stdMat i₂ j₂) := by
  calc (stdMat i₁ j₁ + stdMat i₂ j₂) * Matrix.diagonal d -
          Matrix.diagonal d * (stdMat i₁ j₁ + stdMat i₂ j₂)
    _ = (stdMat i₁ j₁ * Matrix.diagonal d - Matrix.diagonal d * stdMat i₁ j₁) +
        (stdMat i₂ j₂ * Matrix.diagonal d - Matrix.diagonal d * stdMat i₂ j₂) := by
        simp only [add_mul, mul_add]; abel
    _ = c • (stdMat i₁ j₁ + stdMat i₂ j₂) := by
        rw [stdMat_comm_diagonal, stdMat_comm_diagonal, h1, h2, smul_add]

/-- Entrywise scalar extension `Matrix m m K → Matrix m m R` for a `K`-algebra `R`. -/
def matAlgMap {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R]
    (X : Matrix m m K) : Matrix m m R :=
  X.map (algebraMap K R)

@[simp]
theorem matAlgMap_apply {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R]
    (X : Matrix m m K) (i j : m) :
    matAlgMap R X i j = algebraMap K R (X i j) :=
  rfl

@[simp]
theorem matAlgMap_zero {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R] :
    matAlgMap R (0 : Matrix m m K) = 0 := by
  ext i j; simp

theorem matAlgMap_add {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R]
    (X Y : Matrix m m K) :
    matAlgMap R (X + Y) = matAlgMap R X + matAlgMap R Y := by
  ext i j; simp

theorem matAlgMap_sub {m K : Type*} (R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    (X Y : Matrix m m K) :
    matAlgMap R (X - Y) = matAlgMap R X - matAlgMap R Y := by
  ext i j; simp

theorem matAlgMap_neg {m K : Type*} (R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    (X : Matrix m m K) :
    matAlgMap R (-X) = -matAlgMap R X := by
  ext i j; simp

theorem matAlgMap_smul {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R]
    (c : K) (X : Matrix m m K) :
    matAlgMap R (c • X) = c • matAlgMap R X := by
  ext i j
  simp [Algebra.smul_def]

theorem matAlgMap_mul {m K : Type*} (R : Type*) [Fintype m] [CommSemiring K] [CommSemiring R]
    [Algebra K R] (X Y : Matrix m m K) :
    matAlgMap R (X * Y) = matAlgMap R X * matAlgMap R Y := by
  ext i j
  simp [Matrix.mul_apply]

theorem matAlgMap_transpose {m K : Type*} (R : Type*) [CommSemiring K] [CommSemiring R]
    [Algebra K R] (X : Matrix m m K) :
    matAlgMap R Xᵀ = (matAlgMap R X)ᵀ := by
  ext i j; rfl

@[simp]
theorem matAlgMap_self {m K : Type*} [CommSemiring K] (X : Matrix m m K) :
    matAlgMap K X = X := by
  ext i j; simp

theorem map_algHom_matAlgMap {m K R R' : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
    [CommSemiring R'] [Algebra K R'] (φ : R →ₐ[K] R') (X : Matrix m m K) :
    (matAlgMap R X).map φ = matAlgMap R' X := by
  ext i j
  simp [AlgHom.commutes]

theorem matrix_map_mul_hom {α : Type*} [Fintype α] {R S F : Type*}
    [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  simp [Matrix.mul_apply]

theorem matrix_map_add_hom {α : Type*} {R S F : Type*}
    [AddMonoid R] [AddMonoid S] [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M + N).map f = M.map f + N.map f := by
  ext i j
  simp

theorem matrix_map_transpose {α R S : Type*} (f : R → S) (M : Matrix α α R) :
    Mᵀ.map f = (M.map f)ᵀ := by
  ext _ _; rfl

/-- Over any `K`-algebra `R` where `K` is a field with `(2 : K) ≠ 0`, `a + a = 0` implies `a = 0`. -/
theorem eq_zero_of_add_self_eq_zero {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) {a : R} (ha : a + a = 0) : a = 0 := by
  have h2a : algebraMap K R 2 * a = 0 := by
    rw [map_ofNat, two_mul, ha]
  calc a
    _ = algebraMap K R ((2 : K)⁻¹ * 2) * a := by rw [inv_mul_cancel₀ h2, map_one, one_mul]
    _ = algebraMap K R (2 : K)⁻¹ * (algebraMap K R 2 * a) := by rw [map_mul, mul_assoc]
    _ = 0 := by rw [h2a, mul_zero]

/-- Quadratic unipotent exponential `I + t X + (t^2 / 2) X^2` over any `K`-algebra `R`, defined
using only `(2 : K)⁻¹` so that it applies uniformly in every characteristic other than `2`
(including characteristic `3`) whenever `X^3 = 0`. -/
noncomputable def unipMat {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (X : Matrix m m K) (t : R) : Matrix m m R :=
  1 + t • matAlgMap R X + (t ^ 2 * algebraMap K R (2 : K)⁻¹) • matAlgMap R (X * X)

/-- When `X * X = 0`, `unipMat R X t` reduces to the linear Cayley/unipotent factor `1 + t X`. -/
theorem unipMat_of_sq_zero {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] {X : Matrix m m K} (hX2 : X * X = 0) (t : R) :
    unipMat R X t = 1 + t • matAlgMap R X := by
  simp [unipMat, hX2]

@[simp]
theorem unipMat_zero {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (X : Matrix m m K) :
    unipMat R X (0 : R) = 1 := by
  simp [unipMat]

theorem map_unipMat {m K R R' : Type*} [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    (φ : R →ₐ[K] R') (X : Matrix m m K) (t : R) :
    (unipMat R X t).map φ = unipMat R' X (φ t) := by
  ext i j
  simp [unipMat, Matrix.one_apply, apply_ite φ, AlgHom.commutes]

/-- For any `X` with `X^3 = 0` and `(2 : K) ≠ 0`, `unipMat R X t * unipMat R X (-t) = 1`. -/
theorem unipMat_mul_neg {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (h2 : (2 : K) ≠ 0)
    {X : Matrix m m K} (hX3 : X * X * X = 0) (t : R) :
    unipMat R X t * unipMat R X (-t) = 1 := by
  let X₁ : Matrix m m R := matAlgMap R X
  let X₂ : Matrix m m R := matAlgMap R (X * X)
  let c : R := t ^ 2 * algebraMap K R (2 : K)⁻¹
  have h12 : X₁ * X₂ = 0 := by
    dsimp only [X₁, X₂]
    rw [← matAlgMap_mul, ← mul_assoc, hX3, matAlgMap_zero]
  have h21 : X₂ * X₁ = 0 := by
    dsimp only [X₁, X₂]
    rw [← matAlgMap_mul, hX3, matAlgMap_zero]
  have h22 : X₂ * X₂ = 0 := by
    have hX2 : X₂ = X₁ * X₁ := matAlgMap_mul R X X
    rw [hX2, mul_assoc X₁ X₁ (X₁ * X₁), ← hX2, h12, mul_zero]
  have h11 : X₁ * X₁ = X₂ := (matAlgMap_mul R X X).symm
  have hc_neg : (-t) ^ 2 * algebraMap K R (2 : K)⁻¹ = c := by simp [c]
  change (1 + t • X₁ + c • X₂) *
    (1 + (-t) • X₁ + ((-t) ^ 2 * algebraMap K R (2 : K)⁻¹) • X₂) = 1
  rw [hc_neg]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h11, h12, h21, h22, smul_zero, add_zero]
  have hlin : t • X₁ + (-t) • X₁ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  have hquad : c + ((-t * t) + c) = 0 := by
    dsimp only [c]
    have hhalf : algebraMap K R (2 : K)⁻¹ + algebraMap K R (2 : K)⁻¹ = 1 := by
      rw [← map_add]
      have hK : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
        calc (2 : K)⁻¹ + (2 : K)⁻¹
          _ = (2 : K)⁻¹ * 2 := (mul_two _).symm
          _ = 1 := inv_mul_cancel₀ h2
      rw [hK, map_one]
    calc t ^ 2 * algebraMap K R (2 : K)⁻¹ + (-t * t + t ^ 2 * algebraMap K R (2 : K)⁻¹)
      _ = t ^ 2 * (algebraMap K R (2 : K)⁻¹ + algebraMap K R (2 : K)⁻¹) - t ^ 2 := by ring
      _ = 0 := by rw [hhalf, mul_one, sub_self]
  calc 1 + t • X₁ + c • X₂ + ((-t) • X₁ + (-t * t) • X₂) + c • X₂
    _ = 1 + (t • X₁ + (-t) • X₁) + (c + ((-t * t) + c)) • X₂ := by
        simp only [add_smul]
        abel
    _ = 1 := by rw [hlin, hquad, zero_smul, add_zero, add_zero]

theorem unipMat_neg_mul {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (h2 : (2 : K) ≠ 0)
    {X : Matrix m m K} (hX3 : X * X * X = 0) (t : R) :
    unipMat R X (-t) * unipMat R X t = 1 := by
  simpa using unipMat_mul_neg R h2 hX3 (-t)

/-- General linear group element `unipGL R X h2 hX3 t : GL m R` with explicit polynomial inverse
`unipMat R X (-t)`. -/
noncomputable def unipGL {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (X : Matrix m m K)
    (h2 : (2 : K) ≠ 0) (hX3 : X * X * X = 0) (t : R) : GL m R where
  val := unipMat R X t
  inv := unipMat R X (-t)
  val_inv := unipMat_mul_neg R h2 hX3 t
  inv_val := unipMat_neg_mul R h2 hX3 t

/-- If `S * X + Xᵀ * S = 0`, then `(unipMat R X t)ᵀ * S_R = S_R * unipMat R X (-t)`. -/
theorem unipMat_transpose_mul_form {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] {S X : Matrix m m K}
    (hXS : S * X + Xᵀ * S = 0) (t : R) :
    (unipMat R X t)ᵀ * matAlgMap R S = matAlgMap R S * unipMat R X (-t) := by
  have hXtS : Xᵀ * S = -(S * X) := eq_neg_of_add_eq_zero_right hXS
  have hX2tS : (X * X)ᵀ * S = S * (X * X) := by
    rw [Matrix.transpose_mul, mul_assoc, hXtS, mul_neg, ← mul_assoc, hXtS, neg_mul, neg_neg,
      mul_assoc]
  have h1 : (matAlgMap R X)ᵀ * matAlgMap R S = -(matAlgMap R S * matAlgMap R X) := by
    rw [← matAlgMap_transpose, ← matAlgMap_mul, hXtS, matAlgMap_neg, matAlgMap_mul]
  have h2' :
      (matAlgMap R (X * X))ᵀ * matAlgMap R S =
        matAlgMap R S * matAlgMap R (X * X) := by
    rw [← matAlgMap_transpose, ← matAlgMap_mul, hX2tS, matAlgMap_mul]
  dsimp only [unipMat]
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_smul, add_mul, add_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul,
    h1, h2', mul_add, mul_add, mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_neg, ← neg_smul,
    neg_sq]

/-- **Classical bilinear form preservation**: if `S * X + Xᵀ * S = 0` and `X^3 = 0` (`(2 : K) ≠ 0`),
then `(unipMat R X t)ᵀ * S_R * unipMat R X t = S_R` over every `K`-algebra `R`. -/
theorem unipMat_transpose_mul_form_mul {m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (h2 : (2 : K) ≠ 0) {S X : Matrix m m K}
    (hXS : S * X + Xᵀ * S = 0) (hX3 : X * X * X = 0) (t : R) :
    (unipMat R X t)ᵀ * matAlgMap R S * unipMat R X t = matAlgMap R S := by
  rw [unipMat_transpose_mul_form R hXS t, mul_assoc, unipMat_neg_mul R h2 hX3 t, mul_one]

/-- **Polynomial-unit determinant theorem**: for any `X : Matrix m m K` with `X^3 = 0` over a field
`K` with `(2 : K) ≠ 0`, `(unipMat K X t).det = 1` for every `t : K`. -/
theorem det_unipMat_eq_one {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (h2 : (2 : K) ≠ 0) {X : Matrix m m K} (hX3 : X * X * X = 0) (t : K) :
    (unipMat K X t).det = 1 := by
  let P : Polynomial K := (unipMat (Polynomial K) X Polynomial.X).det
  let Q : Polynomial K := (unipMat (Polynomial K) X (-Polynomial.X)).det
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← Matrix.det_mul, unipMat_mul_neg (Polynomial K) h2 hX3 Polynomial.X, Matrix.det_one]
  have hunit : IsUnit P := IsUnit.of_mul_eq_one Q hPQ
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 hunit
  have heval (s : K) : (Polynomial.aeval s) P = (unipMat K X s).det := by
    dsimp only [P]
    rw [AlgHom.map_det]
    congr 1
    simpa using map_unipMat (Polynomial.aeval s) X (Polynomial.X : Polynomial K)
  have hc1 : c = 1 := by
    have h0 := heval 0
    rw [← hc, Polynomial.aeval_C, unipMat_zero, Matrix.det_one] at h0
    exact h0
  have hPt := heval t
  rw [← hc, hc1, map_one, map_one] at hPt
  exact hPt.symm

/-- Over dual numbers `TrivSqZeroExt K K`, `unipMat _ X (inr w) = 1 + (w • X).map inr`. -/
theorem unipMat_inr {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (X : Matrix m m K) (w : K) :
    unipMat (TrivSqZeroExt K K) X (TrivSqZeroExt.inr w) =
      1 + (w • X).map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) := by
  have hsq : (TrivSqZeroExt.inr w : TrivSqZeroExt K K) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  ext i j <;> simp [unipMat, hsq, matAlgMap, TrivSqZeroExt.algebraMap_eq_inl]

theorem unipMat_neg_inr {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (X : Matrix m m K) (w : K) :
    unipMat (TrivSqZeroExt K K) X (-(TrivSqZeroExt.inr w : TrivSqZeroExt K K)) =
      1 + ((-w) • X).map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) := by
  have hneg : -(TrivSqZeroExt.inr w : TrivSqZeroExt K K) = TrivSqZeroExt.inr (-w) := by
    ext <;> simp
  rw [hneg, unipMat_inr]

private theorem map_inl_mul_map_inr {m K : Type*} [Fintype m] [CommRing K]
    (A B : Matrix m m K) :
    A.map (TrivSqZeroExt.inl : K → TrivSqZeroExt K K) *
      B.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]

private theorem map_inr_mul_map_inl {m K : Type*} [Fintype m] [CommRing K]
    (A B : Matrix m m K) :
    A.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) *
      B.map (TrivSqZeroExt.inl : K → TrivSqZeroExt K K) =
      (A * B).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, mul_comm]

/-- Infinitesimal dual-number conjugation formula `(1 + ε U) (H₀ + ε H₁) (1 - ε U) =
H₀ + ε (H₁ + [U, H₀])`. -/
theorem one_add_inr_conj_inl_add_inr {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (U H₀ H₁ : Matrix m m K) :
    (1 + U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) *
      (H₀.map TrivSqZeroExt.inl + H₁.map TrivSqZeroExt.inr) *
      (1 + (-U).map TrivSqZeroExt.inr) =
      H₀.map TrivSqZeroExt.inl + (H₁ + (U * H₀ - H₀ * U)).map TrivSqZeroExt.inr := by
  have h1 :
      (1 + U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) *
        (H₀.map TrivSqZeroExt.inl + H₁.map TrivSqZeroExt.inr) =
        H₀.map TrivSqZeroExt.inl + (H₁ + U * H₀).map TrivSqZeroExt.inr := by
    rw [add_mul, one_mul, mul_add, Matrix.map_inr_mul_map_inr, add_zero, map_inr_mul_map_inl,
      add_assoc, ← Matrix.map_add _ (TrivSqZeroExt.inr_add K)]
  rw [h1, mul_add, mul_one, add_mul, Matrix.map_inr_mul_map_inr, add_zero, map_inl_mul_map_inr,
    add_assoc, ← Matrix.map_add _ (TrivSqZeroExt.inr_add K)]
  congr 2
  rw [mul_neg, ← sub_eq_add_neg, add_sub_assoc]

/-- Derivative at `t = 0` of `unipMat X t * H * unipMat X (-t)` equals the matrix commutator
`[X, H] = X * H - H * X`. -/
theorem unipMat_conj_inr_snd {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (X H : Matrix m m K) (i j : m) :
    ((unipMat (TrivSqZeroExt K K) X (TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K) *
      H.map (TrivSqZeroExt.inl : K → TrivSqZeroExt K K) *
      unipMat (TrivSqZeroExt K K) X (-(TrivSqZeroExt.inr (1 : K) : TrivSqZeroExt K K))) i j).snd =
      (X * H - H * X) i j := by
  have hH0 : H.map (TrivSqZeroExt.inl : K → TrivSqZeroExt K K) =
      H.map TrivSqZeroExt.inl + (0 : Matrix m m K).map TrivSqZeroExt.inr := by
    ext r c <;> simp
  rw [unipMat_inr, unipMat_neg_inr, one_smul, neg_one_smul, hH0,
    one_add_inr_conj_inl_add_inr, zero_add]
  simp

/-- Ordered product `∏_{a ∈ l} unipMat R (E a) (t a)` along a list of root indices `l : List α`. -/
noncomputable def prodUnip {α m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (E : α → Matrix m m K) (l : List α) (t : α → R) :
    Matrix m m R :=
  (l.map fun a ↦ unipMat R (E a) (t a)).prod

/-- Reversed inverse product `∏_{a ∈ l.reverse} unipMat R (E a) (-t a)`. -/
noncomputable def prodUnipInv {α m K : Type*} (R : Type*) [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] (E : α → Matrix m m K) (l : List α) (t : α → R) :
    Matrix m m R :=
  (l.reverse.map fun a ↦ unipMat R (E a) (-t a)).prod

theorem map_prodUnip {α m K R R' : Type*} [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    (φ : R →ₐ[K] R') (E : α → Matrix m m K) (l : List α) (t : α → R) :
    (prodUnip R E l t).map φ = prodUnip R' E l (φ ∘ t) := by
  induction l with
  | nil =>
    ext i j
    simp [prodUnip, Matrix.one_apply, apply_ite φ]
  | cons a as ih =>
    simp only [prodUnip, List.map_cons, List.prod_cons] at ih ⊢
    rw [matrix_map_mul_hom, map_unipMat, ih]
    rfl

theorem map_prodUnipInv {α m K R R' : Type*} [Fintype m] [DecidableEq m]
    [Field K] [CommRing R] [Algebra K R] [CommRing R'] [Algebra K R']
    (φ : R →ₐ[K] R') (E : α → Matrix m m K) (l : List α) (t : α → R) :
    (prodUnipInv R E l t).map φ = prodUnipInv R' E l (φ ∘ t) := by
  induction l with
  | nil =>
    ext i j
    simp [prodUnipInv, Matrix.one_apply, apply_ite φ]
  | cons a as ih =>
    simp only [prodUnipInv, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [matrix_map_mul_hom, ih, map_unipMat, map_neg]
    rfl

theorem prodUnip_inr {α m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (E : α → Matrix m m K) (l : List α) (w : α → K) :
    prodUnip (TrivSqZeroExt K K) E l (fun a ↦ TrivSqZeroExt.inr (w a)) =
      1 + (l.map fun a ↦ w a • E a).sum.map TrivSqZeroExt.inr := by
  dsimp only [prodUnip]
  have hmap :
      (l.map fun a ↦ unipMat (TrivSqZeroExt K K) (E a) (TrivSqZeroExt.inr (w a))) =
        l.map fun a ↦ 1 + (w a • E a).map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) :=
    List.map_congr_left fun a _ ↦ unipMat_inr (E a) (w a)
  rw [hmap, List.prod_map_one_add_map_inr]

private theorem list_reverse_neg_smul_sum {α m K : Type*} [Ring K]
    (E : α → Matrix m m K) (w : α → K) :
    ∀ l : List α, (l.reverse.map fun a ↦ (-w a) • E a).sum = -(l.map fun a ↦ w a • E a).sum
  | [] => by simp
  | a :: as => by
    rw [List.reverse_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, list_reverse_neg_smul_sum E w as,
      List.map_cons, List.sum_cons, neg_smul]
    abel

theorem prodUnipInv_inr {α m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (E : α → Matrix m m K) (l : List α) (w : α → K) :
    prodUnipInv (TrivSqZeroExt K K) E l (fun a ↦ TrivSqZeroExt.inr (w a)) =
      1 + (-(l.map fun a ↦ w a • E a).sum).map TrivSqZeroExt.inr := by
  dsimp only [prodUnipInv]
  have hmap :
      (l.reverse.map fun a ↦
        unipMat (TrivSqZeroExt K K) (E a) (-(TrivSqZeroExt.inr (w a) : TrivSqZeroExt K K))) =
        l.reverse.map fun a ↦
          1 + ((-w a) • E a).map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) :=
    List.map_congr_left fun a _ ↦ unipMat_neg_inr (E a) (w a)
  rw [hmap, List.prod_map_one_add_map_inr, list_reverse_neg_smul_sum]

/-- Existence of a regular `n`-tuple `x : Fin n → K` over any infinite field `K` with all
coordinates nonzero and pairwise distinct up to sign (`x i ≠ ± x j` for `i ≠ j`). -/
theorem exists_regular_tuple (K : Type*) [Field K] [Infinite K] :
    ∀ n : ℕ, ∃ x : Fin n → K,
      (∀ i : Fin n, x i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → x i ≠ x j ∧ x i ≠ -x j)
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1 => by
    classical
    obtain ⟨x, hx0, hxne⟩ := exists_regular_tuple K n
    let bad : Finset K :=
      insert (0 : K) (Finset.univ.image x ∪ Finset.univ.image (fun i ↦ -x i))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ Finset.mem_insert_self 0 _)
    have hcx (j : Fin n) : c ≠ x j := fun h ↦
      hc (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h.symm⟩)))
    have hcnx (j : Fin n) : c ≠ -x j := fun h ↦
      hc (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h.symm⟩)))
    refine ⟨Fin.cons c x, ?_, ?_⟩
    · intro i
      exact Fin.cases hc0 (fun j ↦ hx0 j) i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' => exact ⟨hcx j', hcnx j'⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          exact ⟨fun h ↦ hcx i' h.symm, fun h ↦ hcnx i' (by rw [h, neg_neg])⟩
        | succ j' =>
          exact hxne i' j' fun heq ↦ hij (congrArg Fin.succ heq)

/-- Generic `m × m` matrix of coordinate variables `X (i, j)`. -/
noncomputable def genericIdxMatrix (m K : Type*) [CommSemiring K] :
    Matrix m m (MvPolynomial (m × m) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[simp]
theorem genericIdxMatrix_apply {m K : Type*} [CommSemiring K] (i j : m) :
    genericIdxMatrix m K i j = MvPolynomial.X (i, j) :=
  rfl

/-- Evaluation of `p : MvPolynomial (m × m) K` at a matrix `A : Matrix m m K`. -/
noncomputable def evalIdxMatrix {m K : Type*} [CommSemiring K] (A : Matrix m m K) :
    MvPolynomial (m × m) K →ₐ[K] K :=
  MvPolynomial.aeval fun ij : m × m ↦ A ij.1 ij.2

@[simp]
theorem map_evalIdxMatrix_genericIdxMatrix {m K : Type*} [CommSemiring K] (A : Matrix m m K) :
    (genericIdxMatrix m K).map (evalIdxMatrix A) = A := by
  ext i j
  simp [genericIdxMatrix, evalIdxMatrix]

/-- Pullback of polynomial functions on `Matrix m m K` along `GL m K`-conjugation
`A ↦ g * A * g⁻¹`. -/
noncomputable def idxConjAlgHom {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (g : GL m K) : MvPolynomial (m × m) K →ₐ[K] MvPolynomial (m × m) K :=
  let G : Matrix m m (MvPolynomial (m × m) K) :=
    matAlgMap (MvPolynomial (m × m) K) (g : Matrix m m K)
  let Ginv : Matrix m m (MvPolynomial (m × m) K) :=
    matAlgMap (MvPolynomial (m × m) K) (↑g⁻¹ : Matrix m m K)
  MvPolynomial.aeval fun ij : m × m ↦ (G * genericIdxMatrix m K * Ginv) ij.1 ij.2

theorem map_idxConjAlgHom_genericIdxMatrix {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (g : GL m K) :
    (genericIdxMatrix m K).map (idxConjAlgHom g) =
      matAlgMap (MvPolynomial (m × m) K) (g : Matrix m m K) * genericIdxMatrix m K *
        matAlgMap (MvPolynomial (m × m) K) (↑g⁻¹ : Matrix m m K) := by
  ext i j
  simp [genericIdxMatrix, idxConjAlgHom]

@[simp]
theorem evalIdxMatrix_idxConjAlgHom {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (g : GL m K) (A : Matrix m m K) (p : MvPolynomial (m × m) K) :
    evalIdxMatrix A (idxConjAlgHom g p) =
      evalIdxMatrix ((g : Matrix m m K) * A * (↑g⁻¹ : Matrix m m K)) p := by
  change (evalIdxMatrix A).comp (idxConjAlgHom g) p = _
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp [idxConjAlgHom, evalIdxMatrix, Matrix.mul_apply]

/-- Linear relation polynomials `(S * X + Xᵀ * S)_{i, j}` cutting out `𝔤(S)`. -/
noncomputable def formRelPoly {m K : Type*} [Fintype m] [CommRing K]
    (S : Matrix m m K) (ij : m × m) : MvPolynomial (m × m) K :=
  (matAlgMap (MvPolynomial (m × m) K) S * genericIdxMatrix m K +
    (genericIdxMatrix m K)ᵀ * matAlgMap (MvPolynomial (m × m) K) S) ij.1 ij.2

/-- Defining ideal of `𝔤(S) = {X | S * X + Xᵀ * S = 0}` inside `MvPolynomial (m × m) K`. -/
noncomputable def formDefiningIdeal {m K : Type*} [Fintype m] [CommRing K]
    (S : Matrix m m K) : Ideal (MvPolynomial (m × m) K) :=
  Ideal.span (Set.range (formRelPoly S))

/-- Intrinsic affine coordinate ring `K[𝔤(S)] = MvPolynomial (m × m) K ⧸ formDefiningIdeal S`. -/
abbrev FormLieCoordRing {m K : Type*} [Fintype m] [CommRing K] (S : Matrix m m K) : Type _ :=
  MvPolynomial (m × m) K ⧸ formDefiningIdeal S

/-- Pointwise evaluation of `f : FormLieCoordRing S` at `A : Matrix m m K` with
`S * A + Aᵀ * S = 0`. -/
noncomputable def evalFormLieMatrix {m K : Type*} [Fintype m] [CommRing K]
    {S : Matrix m m K} (A : Matrix m m K) (hA : S * A + Aᵀ * S = 0) :
    FormLieCoordRing S →ₐ[K] K :=
  Ideal.Quotient.liftₐ (formDefiningIdeal S) (evalIdxMatrix A) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (evalIdxMatrix A).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hmat :
            (matAlgMap (MvPolynomial (m × m) K) S * genericIdxMatrix m K +
              (genericIdxMatrix m K)ᵀ * matAlgMap (MvPolynomial (m × m) K) S).map
              (evalIdxMatrix A) = S * A + Aᵀ * S := by
          rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_transpose,
            map_evalIdxMatrix_genericIdxMatrix, map_algHom_matAlgMap, matAlgMap_self]
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change evalIdxMatrix A (formRelPoly S (i, j)) = 0
        rw [formRelPoly, hij, hA, Matrix.zero_apply]) ha

@[simp]
theorem evalFormLieMatrix_mk {m K : Type*} [Fintype m] [CommRing K]
    {S : Matrix m m K} (A : Matrix m m K) (hA : S * A + Aᵀ * S = 0)
    (p : MvPolynomial (m × m) K) :
    evalFormLieMatrix A hA (Ideal.Quotient.mk (formDefiningIdeal S) p) = evalIdxMatrix A p :=
  rfl

/-- Conjugation by any `g : GL m K` satisfying `gᵀ * S * g = S` preserves `formDefiningIdeal S`. -/
theorem idxConjAlgHom_mem_formDefiningIdeal {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    {S : Matrix m m K} {g : GL m K}
    (hg : (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S) (ij : m × m) :
    idxConjAlgHom g (formRelPoly S ij) ∈ formDefiningIdeal S := by
  let P := MvPolynomial (m × m) K
  let SC : Matrix m m P := matAlgMap P S
  let G : Matrix m m P := matAlgMap P (g : Matrix m m K)
  let Ginv : Matrix m m P := matAlgMap P (↑g⁻¹ : Matrix m m K)
  let Rmat : Matrix m m P :=
    SC * genericIdxMatrix m K + (genericIdxMatrix m K)ᵀ * SC
  have hGtSG : Gᵀ * SC * G = SC := by
    dsimp only [G, SC]
    rw [← matAlgMap_transpose, ← matAlgMap_mul, ← matAlgMap_mul, hg]
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matAlgMap_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  have hSG : SC * G = Ginvᵀ * SC := by
    calc SC * G
      _ = (G * Ginv)ᵀ * (SC * G) := by rw [hGGinv, Matrix.transpose_one, one_mul]
      _ = Ginvᵀ * (Gᵀ * SC * G) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = Ginvᵀ * SC := by rw [hGtSG]
  have hGtS : Gᵀ * SC = SC * Ginv := by
    calc Gᵀ * SC
      _ = Gᵀ * SC * (G * Ginv) := by rw [hGGinv, mul_one]
      _ = (Gᵀ * SC * G) * Ginv := by simp only [mul_assoc]
      _ = SC * Ginv := by rw [hGtSG]
  have hmat : Rmat.map (idxConjAlgHom g) = Ginvᵀ * Rmat * Ginv := by
    dsimp only [Rmat, SC]
    rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_transpose,
      map_algHom_matAlgMap, map_idxConjAlgHom_genericIdxMatrix]
    change SC * (G * genericIdxMatrix m K * Ginv) +
      (G * genericIdxMatrix m K * Ginv)ᵀ * SC = Ginvᵀ * Rmat * Ginv
    have ht : (G * genericIdxMatrix m K * Ginv)ᵀ =
        Ginvᵀ * (genericIdxMatrix m K)ᵀ * Gᵀ := by
      simp [Matrix.transpose_mul, mul_assoc]
    rw [ht]
    calc SC * (G * genericIdxMatrix m K * Ginv) +
            Ginvᵀ * (genericIdxMatrix m K)ᵀ * Gᵀ * SC
      _ = (SC * G) * genericIdxMatrix m K * Ginv +
            Ginvᵀ * (genericIdxMatrix m K)ᵀ * (Gᵀ * SC) := by simp only [mul_assoc]
      _ = Ginvᵀ * SC * genericIdxMatrix m K * Ginv +
            Ginvᵀ * (genericIdxMatrix m K)ᵀ * (SC * Ginv) := by rw [hSG, hGtS]
      _ = Ginvᵀ * Rmat * Ginv := by
          dsimp only [Rmat]
          simp only [mul_add, add_mul, mul_assoc]
  have hij := congrFun₂ hmat ij.1 ij.2
  simp only [Matrix.map_apply] at hij
  rw [formRelPoly]
  change idxConjAlgHom g (Rmat ij.1 ij.2) ∈ formDefiningIdeal S
  rw [hij]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦ ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(b, a), rfl⟩))

/-- Conjugation automorphism on `FormLieCoordRing S` induced by `g : GL m K` preserving `S`. -/
noncomputable def formLieConjAlgHom {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    {S : Matrix m m K} (g : GL m K)
    (hg : (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S) :
    FormLieCoordRing S →ₐ[K] FormLieCoordRing S :=
  let φ := (Ideal.Quotient.mkₐ K (formDefiningIdeal S)).comp (idxConjAlgHom g)
  Ideal.Quotient.liftₐ (formDefiningIdeal S) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ ⟨ij, rfl⟩
        change Ideal.Quotient.mk (formDefiningIdeal S) (idxConjAlgHom g (formRelPoly S ij)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (idxConjAlgHom_mem_formDefiningIdeal hg ij)) ha

@[simp]
theorem formLieConjAlgHom_mk {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    {S : Matrix m m K} (g : GL m K)
    (hg : (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S)
    (p : MvPolynomial (m × m) K) :
    formLieConjAlgHom g hg (Ideal.Quotient.mk (formDefiningIdeal S) p) =
      Ideal.Quotient.mk (formDefiningIdeal S) (idxConjAlgHom g p) :=
  rfl

theorem conj_mem_formLie {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    {S : Matrix m m K} {g : GL m K}
    (hg : (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S)
    {A : Matrix m m K} (hA : S * A + Aᵀ * S = 0) :
    S * ((g : Matrix m m K) * A * (↑g⁻¹ : Matrix m m K)) +
      ((g : Matrix m m K) * A * (↑g⁻¹ : Matrix m m K))ᵀ * S = 0 := by
  let G : Matrix m m K := g
  let Ginv : Matrix m m K := ↑g⁻¹
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hSG : S * G = Ginvᵀ * S := by
    calc S * G
      _ = (G * Ginv)ᵀ * (S * G) := by rw [hGGinv, Matrix.transpose_one, one_mul]
      _ = Ginvᵀ * (Gᵀ * S * G) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = Ginvᵀ * S := by rw [hg]
  have hGtS : Gᵀ * S = S * Ginv := by
    calc Gᵀ * S
      _ = Gᵀ * S * (G * Ginv) := by rw [hGGinv, mul_one]
      _ = (Gᵀ * S * G) * Ginv := by simp only [mul_assoc]
      _ = S * Ginv := by rw [hg]
  change S * (G * A * Ginv) + (G * A * Ginv)ᵀ * S = 0
  have ht : (G * A * Ginv)ᵀ = Ginvᵀ * Aᵀ * Gᵀ := by
    simp [Matrix.transpose_mul, mul_assoc]
  rw [ht]
  calc S * (G * A * Ginv) + Ginvᵀ * Aᵀ * Gᵀ * S
    _ = (S * G) * A * Ginv + Ginvᵀ * Aᵀ * (Gᵀ * S) := by simp only [mul_assoc]
    _ = Ginvᵀ * (S * A + Aᵀ * S) * Ginv := by
        rw [hSG, hGtS]
        simp only [mul_add, add_mul, mul_assoc]
    _ = 0 := by rw [hA, mul_zero, zero_mul]

@[simp]
theorem evalFormLieMatrix_formLieConjAlgHom {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    {S : Matrix m m K} (g : GL m K)
    (hg : (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S)
    (A : Matrix m m K) (hA : S * A + Aᵀ * S = 0) (f : FormLieCoordRing S) :
    evalFormLieMatrix A hA (formLieConjAlgHom g hg f) =
      evalFormLieMatrix ((g : Matrix m m K) * A * (↑g⁻¹ : Matrix m m K))
        (conj_mem_formLie hg hA) f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [formLieConjAlgHom_mk, evalFormLieMatrix_mk, evalIdxMatrix_idxConjAlgHom,
    evalFormLieMatrix_mk]

/-- Root-and-Cartan basis package for a classical matrix Lie algebra `𝔤(S) = {X | S X + Xᵀ S = 0}`
with direct matrix-entry coordinate extraction `readIdx : α ⊕ Fin n → m × m`. -/
structure ClassicalLieBasisData.{u} (m α : Type) [Fintype m] [DecidableEq m]
    [Fintype α] [DecidableEq α] (n : ℕ) (K : Type u) [Field K] where
  /-- Defining bilinear form matrix `S`. -/
  S : Matrix m m K
  /-- Nonzero characteristic condition `(2 : K) ≠ 0`. -/
  two_ne_zero : (2 : K) ≠ 0
  /-- Root basis vectors `E a ∈ 𝔤(S)`. -/
  E : α → Matrix m m K
  /-- Cartan basis vectors `H i ∈ 𝔤(S)`. -/
  H : Fin n → Matrix m m K
  /-- Entry position `(r, c)` reading off the `b`-th basis coordinate of any `Y ∈ 𝔤(S)`. -/
  readIdx : α ⊕ Fin n → m × m
  /-- Root functional values `α(x)` on diagonal Cartan parameters `x : Fin n → K`. -/
  rootVal : (Fin n → K) → α → K
  /-- Every root and Cartan basis matrix lies in `𝔤(S)`. -/
  basis_mem : ∀ b : α ⊕ Fin n, S * Sum.elim E H b + (Sum.elim E H b)ᵀ * S = 0
  /-- Dual-entry triangularity/orthogonality of `Sum.elim E H` at `readIdx`. -/
  basis_readIdx : ∀ b b' : α ⊕ Fin n,
    Sum.elim E H b (readIdx b').1 (readIdx b').2 = if b = b' then 1 else 0
  /-- Universal basis expansion of every `Y ∈ 𝔤(S_R)` over an arbitrary `K`-algebra `R`. -/
  eq_sum_basis : ∀ {R : Type u} [CommRing R] [Algebra K R] (Y : Matrix m m R),
    matAlgMap R S * Y + Yᵀ * matAlgMap R S = 0 →
      Y = ∑ b : α ⊕ Fin n, Y (readIdx b).1 (readIdx b).2 • matAlgMap R (Sum.elim E H b)
  /-- Every root basis matrix satisfies `E a ^ 3 = 0` (covering both `E^2 = 0` and `E^3 = 0`). -/
  root_cube_zero : ∀ a : α, E a * E a * E a = 0
  /-- Root-vector commutation relation `[E a, ∑_i x_i H_i] = -rootVal x a • E a`. -/
  root_bracket : ∀ (x : Fin n → K) (a : α),
    E a * (∑ i : Fin n, x i • H i) - (∑ i : Fin n, x i • H i) * E a = (-rootVal x a) • E a
  /-- Existence of a regular Cartan tuple `x₀` over `[Infinite K]` on which no root vanishes. -/
  exists_regular : ∀ [Infinite K], ∃ x₀ : Fin n → K, ∀ a : α, rootVal x₀ a ≠ 0

namespace ClassicalLieBasisData

variable {m α : Type} [Fintype m] [DecidableEq m] [Fintype α] [DecidableEq α]
  {n : ℕ} {K : Type*} [Field K] (D : ClassicalLieBasisData m α n K)

/-- Combined basis `α ⊕ Fin n → Matrix m m K` of `𝔤(D.S)`. -/
def basis (b : α ⊕ Fin n) : Matrix m m K :=
  Sum.elim D.E D.H b

/-- Cartan matrix `∑ i : Fin n, x i • H i` over any `K`-algebra `R`. -/
def cartanMat {R : Type*} [CommRing R] [Algebra K R] (x : Fin n → R) : Matrix m m R :=
  ∑ i : Fin n, x i • matAlgMap R (D.H i)

theorem cartanMat_mem {R : Type*} [CommRing R] [Algebra K R] (x : Fin n → R) :
    matAlgMap R D.S * D.cartanMat x + (D.cartanMat x)ᵀ * matAlgMap R D.S = 0 := by
  dsimp only [cartanMat]
  rw [Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : D.S * D.H i + (D.H i)ᵀ * D.S = 0 := D.basis_mem (Sum.inr i)
  rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add,
    ← matAlgMap_transpose, ← matAlgMap_mul, ← matAlgMap_mul, ← matAlgMap_add,
    hi, matAlgMap_zero, smul_zero]

/-- Ambient polynomial evaluation at the generic `𝔤(D.S)` matrix
`∑ b : α ⊕ Fin n, X b • basis b`. -/
noncomputable def ambientToFreeHom :
    MvPolynomial (m × m) K →ₐ[K] MvPolynomial (α ⊕ Fin n) K :=
  let M : Matrix m m (MvPolynomial (α ⊕ Fin n) K) :=
    ∑ b : α ⊕ Fin n,
      (MvPolynomial.X b : MvPolynomial (α ⊕ Fin n) K) •
        matAlgMap (MvPolynomial (α ⊕ Fin n) K) (D.basis b)
  MvPolynomial.aeval fun ij : m × m ↦ M ij.1 ij.2

theorem ambientToFreeHom_vanishes_on_rel (ij : m × m) :
    D.ambientToFreeHom (formRelPoly D.S ij) = 0 := by
  let P := MvPolynomial (α ⊕ Fin n) K
  let M : Matrix m m P :=
    ∑ b : α ⊕ Fin n, (MvPolynomial.X b : P) • matAlgMap P (D.basis b)
  have hM : matAlgMap P D.S * M + Mᵀ * matAlgMap P D.S = 0 := by
    dsimp only [M]
    rw [Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hb : D.S * D.basis b + (D.basis b)ᵀ * D.S = 0 := D.basis_mem b
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add,
      ← matAlgMap_transpose, ← matAlgMap_mul, ← matAlgMap_mul, ← matAlgMap_add,
      hb, matAlgMap_zero, smul_zero]
  have hmap : (genericIdxMatrix m K).map D.ambientToFreeHom = M := by
    ext r c; simp [genericIdxMatrix, ambientToFreeHom, M, P]
  have hmat :
      (matAlgMap (MvPolynomial (m × m) K) D.S * genericIdxMatrix m K +
        (genericIdxMatrix m K)ᵀ * matAlgMap (MvPolynomial (m × m) K) D.S).map
        D.ambientToFreeHom = matAlgMap P D.S * M + Mᵀ * matAlgMap P D.S := by
    rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_transpose,
      map_algHom_matAlgMap, hmap]
  have hij := congrFun₂ hmat ij.1 ij.2
  simp only [Matrix.map_apply] at hij
  rw [formRelPoly]
  rw [hij, hM, Matrix.zero_apply]

@[simp]
theorem ambientToFreeHom_X (ij : m × m) :
    D.ambientToFreeHom (MvPolynomial.X ij) =
      ∑ b : α ⊕ Fin n,
        (MvPolynomial.X b : MvPolynomial (α ⊕ Fin n) K) *
          algebraMap K (MvPolynomial (α ⊕ Fin n) K) (D.basis b ij.1 ij.2) := by
  simp [ambientToFreeHom, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.algebraMap_eq]

/-- Forward homomorphism `FormLieCoordRing D.S →ₐ[K] MvPolynomial (α ⊕ Fin n) K`. -/
noncomputable def toFreeAlgHom :
    FormLieCoordRing D.S →ₐ[K] MvPolynomial (α ⊕ Fin n) K :=
  Ideal.Quotient.liftₐ (formDefiningIdeal D.S) D.ambientToFreeHom fun a ha ↦
    (Ideal.span_le (I := RingHom.ker D.ambientToFreeHom.toRingHom)).2
      (by rintro _ ⟨ij, rfl⟩; exact D.ambientToFreeHom_vanishes_on_rel ij) ha

@[simp]
theorem toFreeAlgHom_mk (p : MvPolynomial (m × m) K) :
    D.toFreeAlgHom (Ideal.Quotient.mk (formDefiningIdeal D.S) p) = D.ambientToFreeHom p :=
  rfl

/-- Inverse homomorphism `MvPolynomial (α ⊕ Fin n) K →ₐ[K] FormLieCoordRing D.S` reading the
designated matrix coordinates `D.readIdx b`. -/
noncomputable def fromFreeAlgHom :
    MvPolynomial (α ⊕ Fin n) K →ₐ[K] FormLieCoordRing D.S :=
  MvPolynomial.aeval fun b : α ⊕ Fin n ↦
    Ideal.Quotient.mk (formDefiningIdeal D.S) (MvPolynomial.X (D.readIdx b))

@[simp]
theorem fromFreeAlgHom_X (b : α ⊕ Fin n) :
    D.fromFreeAlgHom (MvPolynomial.X b) =
      Ideal.Quotient.mk (formDefiningIdeal D.S) (MvPolynomial.X (D.readIdx b)) := by
  simp [fromFreeAlgHom]

/-- **Free polynomial coordinate ring isomorphism**
`FormLieCoordRing D.S ≃ₐ[K] MvPolynomial (α ⊕ Fin n) K`. -/
noncomputable def lieCoordEquiv :
    FormLieCoordRing D.S ≃ₐ[K] MvPolynomial (α ⊕ Fin n) K :=
  AlgEquiv.ofAlgHom D.toFreeAlgHom D.fromFreeAlgHom
    (by
      apply MvPolynomial.algHom_ext
      intro b
      rw [AlgHom.comp_apply, AlgHom.id_apply, D.fromFreeAlgHom_X, D.toFreeAlgHom_mk,
        D.ambientToFreeHom_X]
      rw [Finset.sum_eq_single b]
      · have hbb := D.basis_readIdx b b
        simp only [↓reduceIte] at hbb
        rw [basis, hbb, map_one, mul_one]
      · intro b' _ hb'
        have hbb := D.basis_readIdx b' b
        simp only [hb', ↓reduceIte] at hbb
        rw [basis, hbb, map_zero, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ b)).elim)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      rintro ⟨i, j⟩
      let Q := FormLieCoordRing D.S
      let π : MvPolynomial (m × m) K →ₐ[K] Q := Ideal.Quotient.mkₐ K (formDefiningIdeal D.S)
      let XQ : Matrix m m Q := (genericIdxMatrix m K).map π
      have hXQ_rel : matAlgMap Q D.S * XQ + XQᵀ * matAlgMap Q D.S = 0 := by
        ext r c
        have hrc : π (formRelPoly D.S (r, c)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(r, c), rfl⟩)
        have hmat :
            (matAlgMap (MvPolynomial (m × m) K) D.S * genericIdxMatrix m K +
              (genericIdxMatrix m K)ᵀ * matAlgMap (MvPolynomial (m × m) K) D.S).map π =
              matAlgMap Q D.S * XQ + XQᵀ * matAlgMap Q D.S := by
          rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_transpose,
            map_algHom_matAlgMap]
        have hm := congrFun₂ hmat r c
        simp only [Matrix.map_apply] at hm
        rw [← hm]
        exact hrc
      have hexp := congrFun₂ (D.eq_sum_basis XQ hXQ_rel) i j
      simp only [XQ, Matrix.map_apply, genericIdxMatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, matAlgMap_apply, π, smul_eq_mul] at hexp
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
        D.toFreeAlgHom_mk, D.ambientToFreeHom_X, map_sum, map_mul, AlgHom.commutes,
        D.fromFreeAlgHom_X, basis]
      exact hexp.symm)

theorem eval_toFreeAlgHom {A : Matrix m m K} (hA : D.S * A + Aᵀ * D.S = 0)
    (f : FormLieCoordRing D.S) :
    MvPolynomial.eval (fun b ↦ A (D.readIdx b).1 (D.readIdx b).2) (D.toFreeAlgHom f) =
      evalFormLieMatrix A hA f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  change (MvPolynomial.aeval (fun b ↦ A (D.readIdx b).1 (D.readIdx b).2)).comp D.ambientToFreeHom p =
    evalIdxMatrix A p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, D.ambientToFreeHom_X, evalIdxMatrix, MvPolynomial.aeval_X,
    map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, basis]
  have hexp := congrFun₂ (D.eq_sum_basis A (by simpa using hA)) i j
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hexp.symm

/-- Intrinsic Cartan restriction `FormLieCoordRing D.S →ₐ[K] MvPolynomial (Fin n) K` evaluating at
`D.cartanMat MvPolynomial.X`. -/
noncomputable def restrictCartan :
    FormLieCoordRing D.S →ₐ[K] MvPolynomial (Fin n) K :=
  let φ : MvPolynomial (m × m) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun ij : m × m ↦
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ij.1 ij.2
  Ideal.Quotient.liftₐ (formDefiningIdeal D.S) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hX : (genericIdxMatrix m K).map φ =
            D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
          ext r c; simp [genericIdxMatrix, φ]
        have hmat :
            (matAlgMap (MvPolynomial (m × m) K) D.S * genericIdxMatrix m K +
              (genericIdxMatrix m K)ᵀ * matAlgMap (MvPolynomial (m × m) K) D.S).map φ =
              matAlgMap (MvPolynomial (Fin n) K) D.S *
                D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) +
                (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))ᵀ *
                  matAlgMap (MvPolynomial (Fin n) K) D.S := by
          rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_transpose,
            map_algHom_matAlgMap, hX]
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change φ (formRelPoly D.S (i, j)) = 0
        rw [formRelPoly, hij, D.cartanMat_mem, Matrix.zero_apply]) ha

theorem eval_restrictCartan (x : Fin n → K) (f : FormLieCoordRing D.S) :
    MvPolynomial.eval x (D.restrictCartan f) =
      evalFormLieMatrix (D.cartanMat x) (by simpa using D.cartanMat_mem x) f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  change (MvPolynomial.aeval x).comp
    (MvPolynomial.aeval fun ij : m × m ↦
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ij.1 ij.2) p =
    evalIdxMatrix (D.cartanMat x) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp [cartanMat, evalIdxMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Root unipotent `unipGL K (D.E a) D.two_ne_zero (D.root_cube_zero a) t : GL m K`. -/
noncomputable def rootUnipGL (a : α) (t : K) : GL m K :=
  unipGL K (D.E a) D.two_ne_zero (D.root_cube_zero a) t

theorem rootUnipGL_preserves_S (a : α) (t : K) :
    (D.rootUnipGL a t : Matrix m m K)ᵀ * D.S * (D.rootUnipGL a t : Matrix m m K) = D.S := by
  simpa [rootUnipGL, unipGL] using
    unipMat_transpose_mul_form_mul K D.two_ne_zero (D.basis_mem (Sum.inl a))
      (D.root_cube_zero a) t

theorem det_rootUnipGL (a : α) (t : K) :
    (D.rootUnipGL a t : Matrix m m K).det = 1 :=
  det_unipMat_eq_one D.two_ne_zero (D.root_cube_zero a) t

/-- Polynomial conjugation map `(α ⊕ Fin n) → MvPolynomial (α ⊕ Fin n) K` sending `(t, x)` to the
`readIdx` coordinates of `(∏_a unipMat (E a) (t a)) * cartanMat x * (∏_a unipMat (E a) (t a))⁻¹`. -/
noncomputable def conjParamPoly : α ⊕ Fin n → MvPolynomial (α ⊕ Fin n) K :=
  let P := MvPolynomial (α ⊕ Fin n) K
  let l : List α := Finset.univ.toList
  let tVar : α → P := fun a ↦ MvPolynomial.X (Sum.inl a)
  let xVar : Fin n → P := fun i ↦ MvPolynomial.X (Sum.inr i)
  let M := prodUnip P D.E l tVar * D.cartanMat xVar * prodUnipInv P D.E l tVar
  fun b ↦ M (D.readIdx b).1 (D.readIdx b).2

/-- Surjectivity of `(TauCeti.jacobiMatrixAt D.conjParamPoly (Sum.elim 0 x₀)).mulVec` at any
regular Cartan tuple `x₀` (`∀ a : α, D.rootVal x₀ a ≠ 0`). -/
theorem jacobiMatrixAt_conjParamPoly_mulVec_surjective {x₀ : Fin n → K}
    (hx₀ : ∀ a : α, D.rootVal x₀ a ≠ 0) :
    (TauCeti.jacobiMatrixAt D.conjParamPoly (Sum.elim 0 x₀)).mulVec.Surjective := by
  intro y
  let w : α ⊕ Fin n → K :=
    Sum.elim (fun a ↦ y (Sum.inl a) * (-D.rootVal x₀ a)⁻¹) (fun i ↦ y (Sum.inr i))
  refine ⟨w, funext fun b ↦ ?_⟩
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
  let ψ : MvPolynomial (α ⊕ Fin n) K →ₐ[K] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun c ↦ TrivSqZeroExt.inl (Sum.elim (0 : α → K) x₀ c) +
      TrivSqZeroExt.inr (w c)
  let l : List α := Finset.univ.toList
  let tVar : α → MvPolynomial (α ⊕ Fin n) K := fun a ↦ MvPolynomial.X (Sum.inl a)
  let xVar : Fin n → MvPolynomial (α ⊕ Fin n) K := fun i ↦ MvPolynomial.X (Sum.inr i)
  have ht_ψ : ψ ∘ tVar = fun a : α ↦ (TrivSqZeroExt.inr (w (Sum.inl a)) : TrivSqZeroExt K K) := by
    funext a; simp [ψ, tVar]
  have hx_ψ :
      (D.cartanMat xVar).map ψ =
        (D.cartanMat x₀).map TrivSqZeroExt.inl +
          (D.cartanMat (w ∘ Sum.inr)).map TrivSqZeroExt.inr := by
    ext r c
    · simp [cartanMat, ψ, xVar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [cartanMat, ψ, xVar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
  have hM_ψ :
      (prodUnip (MvPolynomial (α ⊕ Fin n) K) D.E l tVar * D.cartanMat xVar *
        prodUnipInv (MvPolynomial (α ⊕ Fin n) K) D.E l tVar).map ψ =
        (D.cartanMat x₀).map TrivSqZeroExt.inl +
          (D.cartanMat (w ∘ Sum.inr) +
            ((l.map fun a ↦ w (Sum.inl a) • D.E a).sum * D.cartanMat x₀ -
              D.cartanMat x₀ * (l.map fun a ↦ w (Sum.inl a) • D.E a).sum)).map
            TrivSqZeroExt.inr := by
    rw [matrix_map_mul_hom, matrix_map_mul_hom, map_prodUnip, map_prodUnipInv, ht_ψ, hx_ψ,
      prodUnip_inr, prodUnipInv_inr, one_add_inr_conj_inl_add_inr]
  have hU_eq : (l.map fun a ↦ w (Sum.inl a) • D.E a).sum = ∑ a : α, w (Sum.inl a) • D.E a := by
    dsimp only [l]
    rw [← Finset.sum_map_toList]
  have hH0_eq : D.cartanMat x₀ = ∑ i : Fin n, x₀ i • D.H i := by
    simp [cartanMat]
  have hcomm :
      (l.map fun a ↦ w (Sum.inl a) • D.E a).sum * D.cartanMat x₀ -
        D.cartanMat x₀ * (l.map fun a ↦ w (Sum.inl a) • D.E a).sum =
        ∑ a : α, (w (Sum.inl a) * (-D.rootVal x₀ a)) • D.E a := by
    rw [hU_eq, hH0_eq, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, D.root_bracket x₀ a, smul_smul]
  have hentry := congrFun₂ hM_ψ (D.readIdx b).1 (D.readIdx b).2
  simp only [Matrix.map_apply] at hentry
  change (ψ (D.conjParamPoly b)).snd = y b
  dsimp only [conjParamPoly]
  rw [hentry]
  simp only [Matrix.add_apply, Matrix.map_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add, hcomm]
  have hH1_eq : D.cartanMat (w ∘ Sum.inr) = ∑ i : Fin n, w (Sum.inr i) • D.H i := by
    simp [cartanMat]
  rw [hH1_eq]
  cases b with
  | inl a =>
    have h1 : (∑ i : Fin n, w (Sum.inr i) • D.H i) (D.readIdx (Sum.inl a)).1
        (D.readIdx (Sum.inl a)).2 = 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi := D.basis_readIdx (Sum.inr i) (Sum.inl a)
      simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte] at hbi
      rw [hbi, mul_zero]
    have h2' : (∑ a' : α, (w (Sum.inl a') * (-D.rootVal x₀ a')) • D.E a')
        (D.readIdx (Sum.inl a)).1 (D.readIdx (Sum.inl a)).2 =
        w (Sum.inl a) * (-D.rootVal x₀ a) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · have hba := D.basis_readIdx (Sum.inl a) (Sum.inl a)
        simp only [Sum.elim_inl, ↓reduceIte] at hba
        rw [hba, mul_one]
      · intro a' _ ha'
        have hba := D.basis_readIdx (Sum.inl a') (Sum.inl a)
        simp only [Sum.elim_inl, Sum.inl.injEq, ha', ↓reduceIte] at hba
        rw [hba, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ a)).elim
    rw [h1, h2', zero_add]
    dsimp only [w, Sum.elim_inl]
    rw [mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 (hx₀ a)), mul_one]
  | inr i =>
    have h1 : (∑ j : Fin n, w (Sum.inr j) • D.H j) (D.readIdx (Sum.inr i)).1
        (D.readIdx (Sum.inr i)).2 = y (Sum.inr i) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have hbi := D.basis_readIdx (Sum.inr i) (Sum.inr i)
        simp only [Sum.elim_inr, ↓reduceIte] at hbi
        rw [hbi, mul_one]
        rfl
      · intro j _ hj
        have hbj := D.basis_readIdx (Sum.inr j) (Sum.inr i)
        simp only [Sum.elim_inr, Sum.inr.injEq, hj, ↓reduceIte] at hbj
        rw [hbj, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    have h2' : (∑ a' : α, (w (Sum.inl a') * (-D.rootVal x₀ a')) • D.E a')
        (D.readIdx (Sum.inr i)).1 (D.readIdx (Sum.inr i)).2 = 0 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hba := D.basis_readIdx (Sum.inl a') (Sum.inr i)
      simp only [Sum.elim_inl, reduceCtorEq, ↓reduceIte] at hba
      rw [hba, mul_zero]
    rw [h1, h2', add_zero]

private theorem evalFormLieMatrix_congr {A B : Matrix m m K} (h : A = B)
    (hA : D.S * A + Aᵀ * D.S = 0) (hB : D.S * B + Bᵀ * D.S = 0) (f : FormLieCoordRing D.S) :
    evalFormLieMatrix A hA f = evalFormLieMatrix B hB f := by
  subst h; rfl

/-- **Master dominant injectivity theorem for classical matrix Lie algebras**: over any infinite
field `K` (`(2 : K) ≠ 0`), any `f : FormLieCoordRing D.S` invariant under the root unipotent
elements `D.rootUnipGL a t` (`a : α`, `t : K`) whose Cartan restriction `D.restrictCartan f`
vanishes is identically `0`. -/
theorem eq_zero_of_unip_invariant_of_restrict_eq_zero [Infinite K]
    {f : FormLieCoordRing D.S}
    (hinv : ∀ (a : α) (t : K),
      formLieConjAlgHom (D.rootUnipGL a t) (D.rootUnipGL_preserves_S a t) f = f)
    (h0 : D.restrictCartan f = 0) :
    f = 0 := by
  obtain ⟨x₀, hx₀⟩ := D.exists_regular
  refine D.lieCoordEquiv.injective ?_
  rw [map_zero]
  change D.toFreeAlgHom f = 0
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt
    (D.jacobiMatrixAt_conjParamPoly_mulVec_surjective hx₀) fun v ↦ ?_
  let l : List α := Finset.univ.toList
  let t : α → K := v ∘ Sum.inl
  let x : Fin n → K := v ∘ Sum.inr
  let Mv : Matrix m m K := prodUnip K D.E l t * D.cartanMat x * prodUnipInv K D.E l t
  have hpeel : ∀ (as : List α),
      ∃ hMas : D.S * (prodUnip K D.E as t * D.cartanMat x * prodUnipInv K D.E as t) +
          (prodUnip K D.E as t * D.cartanMat x * prodUnipInv K D.E as t)ᵀ * D.S = 0,
        evalFormLieMatrix (prodUnip K D.E as t * D.cartanMat x * prodUnipInv K D.E as t) hMas f =
          evalFormLieMatrix (D.cartanMat x) (by simpa using D.cartanMat_mem x) f := by
    intro as
    induction as with
    | nil =>
      have hnil : prodUnip K D.E [] t * D.cartanMat x * prodUnipInv K D.E [] t = D.cartanMat x := by
        simp [prodUnip, prodUnipInv]
      exact ⟨by rw [hnil]; simpa using D.cartanMat_mem x, D.evalFormLieMatrix_congr hnil _ _ f⟩
    | cons a as ih =>
      obtain ⟨hMas, heval_as⟩ := ih
      let g := D.rootUnipGL a (t a)
      have hcons :
          prodUnip K D.E (a :: as) t * D.cartanMat x * prodUnipInv K D.E (a :: as) t =
            (g : Matrix m m K) *
              (prodUnip K D.E as t * D.cartanMat x * prodUnipInv K D.E as t) *
              (↑g⁻¹ : Matrix m m K) := by
        dsimp only [prodUnip, prodUnipInv, g, rootUnipGL, unipGL]
        simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
          List.prod_append, List.map_nil, List.prod_nil, mul_one, mul_assoc]
        rfl
      have hMcons :
          D.S * (prodUnip K D.E (a :: as) t * D.cartanMat x * prodUnipInv K D.E (a :: as) t) +
            (prodUnip K D.E (a :: as) t * D.cartanMat x * prodUnipInv K D.E (a :: as) t)ᵀ * D.S =
              0 := by
        rw [hcons]
        exact conj_mem_formLie (D.rootUnipGL_preserves_S a (t a)) hMas
      refine ⟨hMcons, ?_⟩
      have hstep := evalFormLieMatrix_formLieConjAlgHom g (D.rootUnipGL_preserves_S a (t a))
        (prodUnip K D.E as t * D.cartanMat x * prodUnipInv K D.E as t) hMas f
      rw [hinv a (t a)] at hstep
      exact ((D.evalFormLieMatrix_congr hcons _ _ f).trans hstep.symm).trans heval_as
  obtain ⟨hMv, heval_Mv⟩ := hpeel l
  have hcoord : (fun b ↦ MvPolynomial.eval v (D.conjParamPoly b)) =
      fun b ↦ Mv (D.readIdx b).1 (D.readIdx b).2 := by
    ext b
    change (MvPolynomial.aeval v) (D.conjParamPoly b) = _
    dsimp only [conjParamPoly, Mv]
    have hmat :
        (prodUnip (MvPolynomial (α ⊕ Fin n) K) D.E l (fun a ↦ MvPolynomial.X (Sum.inl a)) *
          D.cartanMat (fun i ↦ MvPolynomial.X (Sum.inr i)) *
          prodUnipInv (MvPolynomial (α ⊕ Fin n) K) D.E l
            (fun a ↦ MvPolynomial.X (Sum.inl a))).map (MvPolynomial.aeval v) =
        prodUnip K D.E l t * D.cartanMat x * prodUnipInv K D.E l t := by
      have h1 :
          (prodUnip (MvPolynomial (α ⊕ Fin n) K) D.E l (fun a ↦ MvPolynomial.X (Sum.inl a))).map
            (MvPolynomial.aeval v) = prodUnip K D.E l t := by
        rw [map_prodUnip]
        congr 1; funext a; simp [t]
      have h2' :
          (D.cartanMat (fun i ↦ (MvPolynomial.X (Sum.inr i) : MvPolynomial (α ⊕ Fin n) K))).map
            (MvPolynomial.aeval v) = D.cartanMat x := by
        ext r c
        simp [cartanMat, x, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h3 :
          (prodUnipInv (MvPolynomial (α ⊕ Fin n) K) D.E l
            (fun a ↦ MvPolynomial.X (Sum.inl a))).map (MvPolynomial.aeval v) =
            prodUnipInv K D.E l t := by
        rw [map_prodUnipInv]
        congr 1; funext a; simp [t]
      rw [matrix_map_mul_hom, matrix_map_mul_hom, h1, h2', h3]
    simpa using congrFun₂ hmat (D.readIdx b).1 (D.readIdx b).2
  rw [hcoord, D.eval_toFreeAlgHom hMv f, heval_Mv, ← D.eval_restrictCartan x f, h0, map_zero]

end ClassicalLieBasisData

end UnipotentDominantEngine

/-! ### Part 2: Classical Weyl invariant rings `W(B_n) = W(C_n)` & `W(D_n)` and generic `charpoly` bridge -/

section ClassicalWeylAndInvariants

/-- Multiplicative sign `±1` in `ℤˣ` attached to `b : Bool` (`false ↦ 1`, `true ↦ -1`). -/
def boolUnitSign (b : Bool) : ℤˣ :=
  if b then -1 else 1

@[simp]
theorem boolUnitSign_false : boolUnitSign false = 1 :=
  rfl

@[simp]
theorem boolUnitSign_true : boolUnitSign true = -1 :=
  rfl

@[simp]
theorem boolUnitSign_bne (a b : Bool) :
    boolUnitSign (a != b) = boolUnitSign a * boolUnitSign b := by
  cases a <;> cases b <;> rfl

/-- Ring-valued sign `(±1 : R)` attached to `b : Bool`. -/
def boolRingSign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

@[simp]
theorem boolRingSign_false (R : Type*) [Ring R] : boolRingSign R false = 1 :=
  rfl

@[simp]
theorem boolRingSign_true (R : Type*) [Ring R] : boolRingSign R true = -1 :=
  rfl

theorem boolRingSign_eq_unitCast (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b = ((boolUnitSign b : ℤ) : R) := by
  cases b <;> simp [boolRingSign, boolUnitSign]

@[simp]
theorem boolRingSign_bne (R : Type*) [Ring R] (a b : Bool) :
    boolRingSign R (a != b) = boolRingSign R a * boolRingSign R b := by
  cases a <;> cases b <;> simp [boolRingSign]

@[simp]
theorem boolRingSign_mul_self (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b * boolRingSign R b = 1 := by
  cases b <;> simp [boolRingSign]

@[simp]
theorem boolRingSign_sq (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b ^ 2 = 1 := by
  rw [sq, boolRingSign_mul_self]

/-- The hyperoctahedral Weyl group `W(B_n) = W(C_n) = (Fin n → Bool) ⋊ Equiv.Perm (Fin n)` of
signed permutations of `Fin n`. -/
@[ext]
structure WeylBC (n : ℕ) where
  /-- Coordinate sign flips (`false` for `+1`, `true` for `-1`). -/
  sign : Fin n → Bool
  /-- Coordinate permutation in `Equiv.Perm (Fin n)`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- Canonical bijection between `WeylBC n` and `(Fin n → Bool) × Equiv.Perm (Fin n)`. -/
def weylBCEquivProd (n : ℕ) : WeylBC n ≃ (Fin n → Bool) × Equiv.Perm (Fin n) where
  toFun w := (w.sign, w.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeWeylBC (n : ℕ) : Fintype (WeylBC n) :=
  Fintype.ofEquiv _ (weylBCEquivProd n).symm

instance instGroupWeylBC (n : ℕ) : Group (WeylBC n) where
  one := ⟨fun _ ↦ false, 1⟩
  mul u v := ⟨fun i ↦ (v.sign i != u.sign (v.perm i)), u.perm * v.perm⟩
  inv u := ⟨fun i ↦ u.sign (u.perm⁻¹ i), u.perm⁻¹⟩
  mul_assoc u v w := WeylBC.ext
    (funext fun i ↦ by
      change ((w.sign i != (v.sign (w.perm i) != u.sign (v.perm (w.perm i)))) : Bool) =
        ((w.sign i != v.sign (w.perm i)) != u.sign ((v.perm * w.perm) i))
      rw [Equiv.Perm.mul_apply, Bool.bne_assoc])
    (mul_assoc u.perm v.perm w.perm)
  one_mul u := WeylBC.ext (funext fun i ↦ by change (u.sign i != false) = u.sign i; simp)
    (one_mul u.perm)
  mul_one u := WeylBC.ext (funext fun i ↦ by change (false != u.sign i) = u.sign i; simp)
    (mul_one u.perm)
  inv_mul_cancel u := WeylBC.ext
    (funext fun i ↦ by change (u.sign i != u.sign (u.perm⁻¹ (u.perm i))) = false; simp)
    (inv_mul_cancel u.perm)

namespace WeylBC

@[simp] theorem one_sign {n : ℕ} (i : Fin n) : (1 : WeylBC n).sign i = false := rfl
@[simp] theorem one_perm {n : ℕ} : (1 : WeylBC n).perm = 1 := rfl
@[simp] theorem mul_sign {n : ℕ} (u v : WeylBC n) (i : Fin n) :
    (u * v).sign i = (v.sign i != u.sign (v.perm i)) := rfl
@[simp] theorem mul_perm {n : ℕ} (u v : WeylBC n) : (u * v).perm = u.perm * v.perm := rfl

/-- Group embedding of pure permutations `Equiv.Perm (Fin n) →* WeylBC n`. -/
def ofPerm {n : ℕ} : Equiv.Perm (Fin n) →* WeylBC n where
  toFun σ := ⟨fun _ ↦ false, σ⟩
  map_one' := rfl
  map_mul' _ _ := WeylBC.ext (funext fun _ ↦ rfl) rfl

/-- Single-coordinate sign reflection in `WeylBC n`. -/
def signFlip {n : ℕ} (j : Fin n) : WeylBC n :=
  ⟨fun i ↦ decide (i = j), 1⟩

end WeylBC

/-- Signed-permutation `K`-algebra action of `w : WeylBC n` on `MvPolynomial (Fin n) K`. -/
noncomputable def weylBCAlgHom {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦
    MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)

@[simp]
theorem weylBCAlgHom_X {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) (i : Fin n) :
    weylBCAlgHom K w (MvPolynomial.X i) =
      MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i) := by
  simp [weylBCAlgHom]

@[simp]
theorem weylBCAlgHom_C {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) (r : K) :
    weylBCAlgHom K w (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

@[simp]
theorem weylBCAlgHom_ofPerm {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    weylBCAlgHom K (WeylBC.ofPerm σ) = MvPolynomial.rename σ := by
  apply MvPolynomial.algHom_ext; intro i; simp [WeylBC.ofPerm]

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(B_n)}` of `WeylBC n`-invariant polynomials. -/
noncomputable def WeylBCInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w : WeylBC n, weylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Substitution homomorphism `Y_i ↦ X_i^2`. -/
noncomputable def sqSubAlgHom (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.X i ^ 2

@[simp]
theorem sqSubAlgHom_X {n : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    sqSubAlgHom n K (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by
  simp [sqSubAlgHom]

/-- Doubling an exponent multi-index `d : Fin n →₀ ℕ` coordinatewise (`i ↦ 2 * d i`). -/
noncomputable def doubleExponents {n : ℕ} (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapRange (2 * ·) (Nat.mul_zero 2)

theorem doubleExponents_injective (n : ℕ) : Function.Injective (doubleExponents (n := n)) := by
  intro d₁ d₂ h; ext i
  have hi := congrArg (fun e : Fin n →₀ ℕ ↦ e i) h
  dsimp [doubleExponents] at hi; omega

@[simp]
theorem doubleExponents_zero (n : ℕ) : doubleExponents (0 : Fin n →₀ ℕ) = 0 := by
  ext i; simp [doubleExponents]

theorem doubleExponents_add {n : ℕ} (d₁ d₂ : Fin n →₀ ℕ) :
    doubleExponents (d₁ + d₂) = doubleExponents d₁ + doubleExponents d₂ := by
  ext i; simp [doubleExponents, Nat.mul_add]

@[simp]
theorem doubleExponents_single {n : ℕ} (i : Fin n) (k : ℕ) :
    doubleExponents (Finsupp.single i k) = Finsupp.single i (2 * k) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [doubleExponents]
  · simp [doubleExponents, Finsupp.single_eq_of_ne hji]

theorem sqSubAlgHom_monomial {n : ℕ} {K : Type*} [CommSemiring K] (d : Fin n →₀ ℕ) (r : K) :
    sqSubAlgHom n K (MvPolynomial.monomial d r) = MvPolynomial.monomial (doubleExponents d) r := by
  induction d using Finsupp.induction₂ with
  | zero => simp [MvPolynomial.monomial_zero']
  | add_single i k d _ _ ih =>
    have hmul : MvPolynomial.monomial (d + Finsupp.single i k) r =
        MvPolynomial.monomial d r * (MvPolynomial.X i) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, map_mul, ih, map_pow, sqSubAlgHom_X, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, doubleExponents_add, doubleExponents_single]

@[simp]
theorem coeff_doubleExponents_sqSubAlgHom {n : ℕ} {K : Type*} [CommSemiring K]
    (g : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
    (sqSubAlgHom n K g).coeff (doubleExponents d) = g.coeff d := by
  induction g using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [sqSubAlgHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [(doubleExponents_injective n).eq_iff]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply,
      hp, hq]

theorem sqSubAlgHom_injective (n : ℕ) (K : Type*) [CommSemiring K] :
    Function.Injective (sqSubAlgHom n K) := by
  intro g₁ g₂ h; ext d
  rw [← coeff_doubleExponents_sqSubAlgHom g₁ d, ← coeff_doubleExponents_sqSubAlgHom g₂ d, h]

theorem rename_sqSubAlgHom {n : ℕ} {K : Type*} [CommSemiring K]
    (σ : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) K) :
    MvPolynomial.rename σ (sqSubAlgHom n K g) = sqSubAlgHom n K (MvPolynomial.rename σ g) := by
  change ((MvPolynomial.rename σ).comp (sqSubAlgHom n K)) g =
    ((sqSubAlgHom n K).comp (MvPolynomial.rename σ)) g
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp

theorem weylBCAlgHom_sqSubAlgHom {n : ℕ} {K : Type*} [CommRing K]
    (w : WeylBC n) (g : MvPolynomial (Fin n) K) :
    weylBCAlgHom K w (sqSubAlgHom n K g) = sqSubAlgHom n K (MvPolynomial.rename w.perm g) := by
  change ((weylBCAlgHom K w).comp (sqSubAlgHom n K)) g =
    ((sqSubAlgHom n K).comp (MvPolynomial.rename w.perm)) g
  congr 1; apply MvPolynomial.algHom_ext; intro i; simp [mul_pow, ← MvPolynomial.C_pow]

theorem weylBCAlgHom_signFlip_monomial {n : ℕ} {K : Type*} [CommRing K]
    (j : Fin n) (m : Fin n →₀ ℕ) (r : K) :
    weylBCAlgHom K (WeylBC.signFlip j) (MvPolynomial.monomial m r) =
      MvPolynomial.monomial m ((-1 : K) ^ (m j) * r) := by
  rw [weylBCAlgHom, MvPolynomial.aeval_monomial]
  have hK : (m.prod fun i k ↦ boolRingSign K (decide (i = j)) ^ k) = (-1 : K) ^ (m j) := by
    rw [Finsupp.prod]
    by_cases hmj : j ∈ m.support
    · rw [Finset.prod_eq_single j]
      · simp [boolRingSign]
      · intro i _ hij; simp [hij, boolRingSign]
      · intro hnot; exact (hnot hmj).elim
    · rw [Finsupp.notMem_support_iff.1 hmj, pow_zero]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hmj (h ▸ hi)
      simp [hij, boolRingSign]
  have hprod :
      (m.prod fun i k ↦
        (MvPolynomial.C (boolRingSign K ((WeylBC.signFlip j).sign i)) *
          MvPolynomial.X ((WeylBC.signFlip j).perm i)) ^ k) =
        MvPolynomial.C ((-1 : K) ^ (m j)) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    simp only [WeylBC.signFlip, Equiv.Perm.coe_one, id_eq, mul_pow, ← MvPolynomial.C_pow]
    rw [Finsupp.prod_mul, ← map_finsuppProd (MvPolynomial.C : K →+* MvPolynomial (Fin n) K), hK]
  rw [MvPolynomial.algebraMap_eq, hprod, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm r,
    MvPolynomial.C_mul_monomial, mul_one]

@[simp]
theorem coeff_weylBCAlgHom_signFlip {n : ℕ} {K : Type*} [CommRing K]
    (j : Fin n) (f : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (weylBCAlgHom K (WeylBC.signFlip j) f).coeff m = (-1 : K) ^ (m j) * f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [weylBCAlgHom_signFlip_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hme
    · subst hme; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply,
      hp, hq, mul_add]

/-- Halving an exponent multi-index `m : Fin n →₀ ℕ` coordinatewise (`i ↦ m i / 2`). -/
noncomputable def halfExponents {n : ℕ} (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (· / 2) (Nat.zero_div 2)

theorem doubleExponents_halfExponents {n : ℕ} {m : Fin n →₀ ℕ} (heven : ∀ i : Fin n, Even (m i)) :
    doubleExponents (halfExponents m) = m := by
  ext i
  obtain ⟨k, hk⟩ := heven i
  change 2 * (m i / 2) = m i
  omega

theorem mem_range_sqSubAlgHom_iff_forall_signFlip {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (f : MvPolynomial (Fin n) K) :
    (∃ g : MvPolynomial (Fin n) K, sqSubAlgHom n K g = f) ↔
      ∀ j : Fin n, weylBCAlgHom K (WeylBC.signFlip j) f = f := by
  refine ⟨?_, fun hflip ↦ ?_⟩
  · rintro ⟨g, rfl⟩ j; rw [weylBCAlgHom_sqSubAlgHom]; simp [WeylBC.signFlip]
  · classical
    have heven : ∀ m ∈ f.support, ∀ j : Fin n, Even (m j) := by
      intro m hm j
      rw [MvPolynomial.mem_support_iff] at hm
      have hcoeff : (weylBCAlgHom K (WeylBC.signFlip j) f).coeff m = f.coeff m :=
        congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff m) (hflip j)
      rw [coeff_weylBCAlgHom_signFlip] at hcoeff
      rcases Nat.even_or_odd (m j) with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow, neg_one_mul] at hcoeff
        have h2c : (2 : K) * f.coeff m = 0 := by
          calc (2 : K) * f.coeff m
            _ = f.coeff m + f.coeff m := two_mul _
            _ = -f.coeff m + f.coeff m := by nth_rw 1 [← hcoeff]
            _ = 0 := neg_add_cancel _
        exact (hm ((mul_eq_zero.1 h2c).resolve_left h2)).elim
    refine ⟨∑ m ∈ f.support, MvPolynomial.monomial (halfExponents m) (f.coeff m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sqSubAlgHom_monomial, doubleExponents_halfExponents (heven m hm)]

theorem mem_weylBCInvariants_iff_exists_symmetric_sq {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {f : MvPolynomial (Fin n) K} :
    f ∈ WeylBCInvariants n K ↔
      ∃ g ∈ MvPolynomial.symmetricSubalgebra (Fin n) K, sqSubAlgHom n K g = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := (mem_range_sqSubAlgHom_iff_forall_signFlip h2 f).2
      fun j ↦ hf (WeylBC.signFlip j)
    refine ⟨g, fun σ ↦ ?_, rfl⟩
    apply sqSubAlgHom_injective n K
    rw [← rename_sqSubAlgHom, ← weylBCAlgHom_ofPerm]
    exact hf (WeylBC.ofPerm σ)
  · rintro ⟨g, hg, rfl⟩ w
    rw [weylBCAlgHom_sqSubAlgHom, hg w.perm]

/-- The `k`-th squared elementary symmetric polynomial `e_k(X_0^2, …, X_{n-1}^2)`. -/
noncomputable def esymmSq (n : ℕ) (K : Type*) [CommSemiring K] (k : ℕ) : MvPolynomial (Fin n) K :=
  sqSubAlgHom n K (MvPolynomial.esymm (Fin n) K k)

theorem esymmSq_eq_sqSubAlgHom (n : ℕ) (K : Type*) [CommSemiring K] (k : ℕ) :
    esymmSq n K k = sqSubAlgHom n K (MvPolynomial.esymm (Fin n) K k) :=
  rfl

theorem esymmSq_mem_weylBCInvariants (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    esymmSq n K k ∈ WeylBCInvariants n K := by
  intro w
  rw [esymmSq_eq_sqSubAlgHom, weylBCAlgHom_sqSubAlgHom,
    (MvPolynomial.esymm_isSymmetric (Fin n) K k) w.perm]

/-- Homomorphism `MvPolynomial (Fin n) K →ₐ[K] WeylBCInvariants n K` sending `X i ↦ esymmSq (i + 1)`. -/
noncomputable def esymmSqAlgHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] WeylBCInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨esymmSq n K (i.1 + 1), esymmSq_mem_weylBCInvariants n K (i.1 + 1)⟩

theorem coe_esymmSqAlgHom_apply {n : ℕ} {K : Type*} [CommRing K] (p : MvPolynomial (Fin n) K) :
    (esymmSqAlgHom n K p : MvPolynomial (Fin n) K) =
      sqSubAlgHom n K ((MvPolynomial.esymmAlgHom (Fin n) K n p).1) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, hp, hq, ← map_add, ← Subalgebra.coe_add, ← map_add]
  | mul_X p i hp =>
    rw [map_mul, Subalgebra.coe_mul, hp, map_mul, Subalgebra.coe_mul, map_mul]
    congr 1
    simp [esymmSqAlgHom, MvPolynomial.esymmAlgHom, esymmSq_eq_sqSubAlgHom]

theorem esymmSqAlgHom_injective (n : ℕ) (K : Type*) [CommRing K] :
    Function.Injective (esymmSqAlgHom n K) := by
  intro p₁ p₂ h
  have hval : (esymmSqAlgHom n K p₁ : MvPolynomial (Fin n) K) =
      (esymmSqAlgHom n K p₂ : MvPolynomial (Fin n) K) := congrArg Subtype.val h
  rw [coe_esymmSqAlgHom_apply, coe_esymmSqAlgHom_apply] at hval
  exact (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).injective
    (Subtype.ext (sqSubAlgHom_injective n K hval))

theorem esymmSqAlgHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (esymmSqAlgHom n K) := by
  intro f
  obtain ⟨g, hg, hgf⟩ := (mem_weylBCInvariants_iff_exists_symmetric_sq h2).1 f.2
  let p := (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).symm ⟨g, hg⟩
  refine ⟨p, Subtype.ext ?_⟩
  rw [coe_esymmSqAlgHom_apply]
  have hp : (MvPolynomial.esymmAlgHom (Fin n) K n p).1 = g :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).apply_symm_apply ⟨g, hg⟩)
  rw [hp, hgf]

/-- **Free polynomial isomorphism for `W(B_n) = W(C_n)`-invariants** (`(2 : K) ≠ 0`). -/
noncomputable def weylBCFreePolyEquiv (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] WeylBCInvariants n K :=
  AlgEquiv.ofBijective (esymmSqAlgHom n K)
    ⟨esymmSqAlgHom_injective n K, esymmSqAlgHom_surjective n h2⟩

/-- Total sign character `WeylBC n →* ℤˣ` sending `w` to `∏ i : Fin n, (-1)^{w.sign i}`. -/
def totalSignHom (n : ℕ) : WeylBC n →* ℤˣ where
  toFun w := ∏ i : Fin n, boolUnitSign (w.sign i)
  map_one' := by simp
  map_mul' u v := by
    simp only [WeylBC.mul_sign, boolUnitSign_bne, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp v.perm (fun i ↦ boolUnitSign (u.sign i)), mul_comm]

/-- Even-signed Weyl subgroup `W(D_n) = ker (totalSignHom n) ≤ W(B_n)`. -/
def WeylD (n : ℕ) : Subgroup (WeylBC n) :=
  (totalSignHom n).ker

theorem mem_weylD {n : ℕ} {w : WeylBC n} : w ∈ WeylD n ↔ totalSignHom n w = 1 :=
  MonoidHom.mem_ker

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(D_n)}` of `WeylD n`-invariant polynomials. -/
noncomputable def WeylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w ∈ WeylD n, weylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w hw := by rw [map_mul, ha w hw, hb w hw]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

/-- Full isometry subgroup `{g : GL m K | gᵀ * S * g = S} ≤ GL m K`. -/
def FormIsometryGroup {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (S : Matrix m m K) : Subgroup (GL m K) where
  carrier := {g | (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    let gm : Matrix m m K := g; let hm : Matrix m m K := h
    change (gm * hm)ᵀ * S * (gm * hm) = S
    calc (gm * hm)ᵀ * S * (gm * hm) = hmᵀ * (gmᵀ * S * gm) * hm := by
          rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = S := by rw [hg, hh]
  inv_mem' {g} hg := by
    let gm : Matrix m m K := g; let gi : Matrix m m K := ↑g⁻¹
    have h1 : giᵀ * gmᵀ = 1 := by
      dsimp only [gi, gm]
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
    have h2 : gm * gi = 1 := by dsimp only [gi, gm]; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc giᵀ * S * gi = giᵀ * (gmᵀ * S * gm) * gi := by nth_rw 1 [← hg]
      _ = (giᵀ * gmᵀ) * S * (gm * gi) := by simp only [mul_assoc]
      _ = S := by rw [h1, h2, one_mul, mul_one]

/-- Special isometry subgroup `{g : GL m K | gᵀ * S * g = S ∧ g.det = 1} ≤ GL m K`. -/
def FormSpecialIsometryGroup {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (S : Matrix m m K) : Subgroup (GL m K) where
  carrier := {g | g ∈ FormIsometryGroup S ∧ (g : Matrix m m K).det = 1}
  one_mem' := ⟨(FormIsometryGroup S).one_mem, by simp⟩
  mul_mem' {g h} hg hh := ⟨(FormIsometryGroup S).mul_mem hg.1 hh.1, by
    let gm : Matrix m m K := g; let hm : Matrix m m K := h
    change (gm * hm).det = 1; rw [Matrix.det_mul, hg.2, hh.2, mul_one]⟩
  inv_mem' {g} hg := ⟨(FormIsometryGroup S).inv_mem hg.1, by
    let gm : Matrix m m K := g; let gi : Matrix m m K := ↑g⁻¹
    have hd : gm.det * gi.det = 1 := by
      dsimp only [gm, gi]
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hg.2, one_mul] at hd; exact hd⟩

/-- Conjugation-invariant `K`-subalgebra `K[𝔤(S)]^G` inside `FormLieCoordRing S`. -/
noncomputable def FormLieInvariants {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (S : Matrix m m K) (G : Subgroup (GL m K))
    (hGS : ∀ g ∈ G, (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S) :
    Subalgebra K (FormLieCoordRing S) where
  carrier := {f | ∀ (g : GL m K) (hg : g ∈ G), formLieConjAlgHom g (hGS g hg) f = f}
  mul_mem' {a b} ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

/-- Characteristic polynomial of `genericIdxMatrix m K` is fixed by `idxConjAlgHom g`. -/
theorem map_idxConjAlgHom_charpoly {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (g : GL m K) :
    (genericIdxMatrix m K).charpoly.map (idxConjAlgHom g).toRingHom =
      (genericIdxMatrix m K).charpoly := by
  rw [← Matrix.charpoly_map]
  change ((genericIdxMatrix m K).map (idxConjAlgHom g)).charpoly = _
  rw [map_idxConjAlgHom_genericIdxMatrix, Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv :
      matAlgMap (MvPolynomial (m × m) K) (↑g⁻¹ : Matrix m m K) *
        matAlgMap (MvPolynomial (m × m) K) (g : Matrix m m K) = 1 := by
    rw [← matAlgMap_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [hinv, one_mul]

/-- The `d`-th characteristic-polynomial coefficient as an element of `FormLieInvariants S G hGS`. -/
noncomputable def formLieCharpolyCoeff {m K : Type*} [Fintype m] [DecidableEq m] [CommRing K]
    (S : Matrix m m K) (G : Subgroup (GL m K))
    (hGS : ∀ g ∈ G, (g : Matrix m m K)ᵀ * S * (g : Matrix m m K) = S) (d : ℕ) :
    FormLieInvariants S G hGS :=
  ⟨Ideal.Quotient.mk (formDefiningIdeal S) ((genericIdxMatrix m K).charpoly.coeff d),
    fun g _ ↦ by
      rw [formLieConjAlgHom_mk]
      congr 1
      simpa [Polynomial.coeff_map] using
        congrArg (fun q : Polynomial (MvPolynomial (m × m) K) ↦ q.coeff d)
          (map_idxConjAlgHom_charpoly g)⟩

namespace ClassicalLieBasisData

variable {m α : Type} [Fintype m] [DecidableEq m] [Fintype α] [DecidableEq α]
  {n : ℕ} {K : Type*} [Field K] (D : ClassicalLieBasisData m α n K)

/-- If all root unipotents `D.rootUnipGL a t` belong to `G`, then `D.restrictCartan` has trivial
kernel on `FormLieInvariants D.S G hGS` over any `[Infinite K]`. -/
theorem eq_zero_of_mem_invariants_of_restrict_eq_zero [Infinite K]
    (G : Subgroup (GL m K))
    (hGS : ∀ g ∈ G, (g : Matrix m m K)ᵀ * D.S * (g : Matrix m m K) = D.S)
    (hunip : ∀ (a : α) (t : K), D.rootUnipGL a t ∈ G)
    {f : FormLieInvariants D.S G hGS} (h0 : D.restrictCartan f.1 = 0) :
    f = 0 :=
  Subtype.ext (D.eq_zero_of_unip_invariant_of_restrict_eq_zero
    (fun a t ↦ f.2 (D.rootUnipGL a t) (hunip a t)) h0)

/-- Equivariance of `D.restrictCartan` under a group element `g` acting on `D.cartanMat` as the
signed permutation `w : WeylBC n`. -/
theorem restrictCartan_formLieConjAlgHom {g : GL m K}
    (hg : (g : Matrix m m K)ᵀ * D.S * (g : Matrix m m K) = D.S) (w : WeylBC n)
    (hconj :
      matAlgMap (MvPolynomial (Fin n) K) (g : Matrix m m K) *
        D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) *
        matAlgMap (MvPolynomial (Fin n) K) (↑g⁻¹ : Matrix m m K) =
        D.cartanMat (fun i ↦
          MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)))
    (f : FormLieCoordRing D.S) :
    D.restrictCartan (formLieConjAlgHom g hg f) = weylBCAlgHom K w (D.restrictCartan f) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  let φ : MvPolynomial (m × m) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun ij : m × m ↦
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ij.1 ij.2
  change (φ.comp (idxConjAlgHom g)) p = ((weylBCAlgHom K w).comp φ) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨r, c⟩
  have hX : (genericIdxMatrix m K).map φ =
      D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
    ext i j; simp [genericIdxMatrix, φ]
  have hmat := congrArg (Matrix.map · φ) (map_idxConjAlgHom_genericIdxMatrix g)
  rw [matrix_map_mul_hom, matrix_map_mul_hom, map_algHom_matAlgMap, map_algHom_matAlgMap,
    hX, hconj] at hmat
  have hentry := congrFun₂ hmat r c
  simp only [Matrix.map_apply, genericIdxMatrix_apply] at hentry
  rw [AlgHom.comp_apply, hentry, AlgHom.comp_apply]
  simp only [φ, MvPolynomial.aeval_X, cartanMat, Matrix.sum_apply, Matrix.smul_apply,
    matAlgMap_apply, smul_eq_mul, map_sum, map_mul, AlgHom.commutes, weylBCAlgHom_X]

theorem restrictCartan_formLieCharpolyCoeff (G : Subgroup (GL m K))
    (hGS : ∀ g ∈ G, (g : Matrix m m K)ᵀ * D.S * (g : Matrix m m K) = D.S) (d : ℕ) :
    D.restrictCartan (formLieCharpolyCoeff D.S G hGS d).1 =
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly.coeff d := by
  let φ : MvPolynomial (m × m) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun ij : m × m ↦
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ij.1 ij.2
  change φ ((genericIdxMatrix m K).charpoly.coeff d) = _
  have hchar : (genericIdxMatrix m K).charpoly.map φ.toRingHom =
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1; ext r c; simp [genericIdxMatrix, φ]
  simpa [Polynomial.coeff_map] using
    congrArg (fun q : Polynomial (MvPolynomial (Fin n) K) ↦ q.coeff d) hchar

/-- Generic surjectivity onto `WeylBCInvariants n K` whenever characteristic-polynomial
coefficients `d k` of `D.cartanMat X` recover `(-1)^k * esymmSq n K k`. -/
theorem exists_invariant_restrictCartan_eq_of_charpoly (G : Subgroup (GL m K))
    (hGS : ∀ g ∈ G, (g : Matrix m m K)ᵀ * D.S * (g : Matrix m m K) = D.S)
    (d : ℕ → ℕ)
    (hd : ∀ {k : ℕ}, k ≤ n →
      (D.cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly.coeff (d k) =
        (-1 : MvPolynomial (Fin n) K) ^ k * esymmSq n K k)
    (y : WeylBCInvariants n K) :
    ∃ f : FormLieInvariants D.S G hGS, D.restrictCartan f.1 = y.1 := by
  let c : Fin n → FormLieInvariants D.S G hGS := fun i ↦
    ((-1 : K) ^ (i.1 + 1)) • formLieCharpolyCoeff D.S G hGS (d (i.1 + 1))
  have hc (i : Fin n) : D.restrictCartan (c i).1 = esymmSq n K (i.1 + 1) := by
    change D.restrictCartan (((-1 : K) ^ (i.1 + 1)) •
      (formLieCharpolyCoeff D.S G hGS (d (i.1 + 1))).1) = _
    rw [map_smul, D.restrictCartan_formLieCharpolyCoeff G hGS, hd (by omega),
      Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul]
  let q : MvPolynomial (Fin n) K := (weylBCFreePolyEquiv n K D.two_ne_zero).symm y
  let ψ : MvPolynomial (Fin n) K →ₐ[K] FormLieInvariants D.S G hGS := MvPolynomial.aeval c
  refine ⟨ψ q, ?_⟩
  have hcomp :
      (D.restrictCartan.comp (Subalgebra.val (FormLieInvariants D.S G hGS))).comp ψ =
        (Subalgebra.val (WeylBCInvariants n K)).comp (esymmSqAlgHom n K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ, hc, esymmSqAlgHom]
  have hq := congrArg (fun φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K ↦ φ q) hcomp
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at hq
  rw [hq]
  exact congrArg Subtype.val ((weylBCFreePolyEquiv n K D.two_ne_zero).apply_symm_apply y)

end ClassicalLieBasisData

/-- Conjugating `Matrix.diagonal d` by `τ.permMatrix R` permutes diagonal entries to `d ∘ τ`. -/
theorem permMatrix_conj_diag_gen {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (τ : Equiv.Perm α) (d : α → R) :
    τ.permMatrix R * Matrix.diagonal d * (τ⁻¹).permMatrix R = Matrix.diagonal (d ∘ τ) := by
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (τ j)]
  · rw [Finset.sum_eq_single (τ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, τ.injective.ne hij]
    · intro k _ hk; simp [hk.symm]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro k _ hk
    have hne : τ.symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq τ).1 h)
    simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

theorem transpose_permMatrix_eq_inv {α R : Type*} [DecidableEq α] [Semiring R]
    (τ : Equiv.Perm α) : (τ.permMatrix R)ᵀ = (τ⁻¹).permMatrix R := by
  ext i j
  simp only [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.coe_inv]
  have heq : (τ j = i) ↔ (τ.symm i = j) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp [heq]

private theorem coeff_comp_X_sq_two_mul {R : Type*} [CommSemiring R]
    (q : Polynomial R) (m : ℕ) :
    (q.comp (Polynomial.X ^ 2)).coeff (2 * m) = q.coeff m := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂]
  | monomial d r =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul,
      ← pow_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmd : m = d
    · subst hmd; simp
    · have h2 : 2 * m ≠ 2 * d := by omega
      simp [hmd, h2]

theorem charpoly_diagonal_sum_elim_neg {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (Matrix.diagonal (Sum.elim x (-x))).charpoly =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i ^ 2))).comp (Polynomial.X ^ 2) := by
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  rw [← Finset.prod_mul_distrib]
  have hfac (i : Fin n) :
      (Polynomial.X - Polynomial.C (x i)) * (Polynomial.X - Polynomial.C (-x i)) =
        (Polynomial.X - Polynomial.C (x i ^ 2)).comp (Polynomial.X ^ 2) := by
    rw [map_neg, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow]; ring
  simp_rw [hfac]
  suffices ∀ s : Finset (Fin n),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i ^ 2)).comp (Polynomial.X ^ 2)) =
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i ^ 2))).comp (Polynomial.X ^ 2) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Polynomial.mul_comp, ih]

theorem charpoly_diagonal_sum_elim_neg_coeff_even {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    (Matrix.diagonal
        (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
          (-(MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))).charpoly.coeff
      (2 * n - 2 * k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * esymmSq n K k := by
  have h2sub : 2 * n - 2 * k = 2 * (n - k) := (Nat.mul_sub_left_distrib 2 n k).symm
  rw [charpoly_diagonal_sum_elim_neg, h2sub, coeff_comp_X_sq_two_mul]
  let P : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  have hmap :
      (∏ i : Fin n,
          (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2))) =
        P.map (sqSubAlgHom n K).toRingHom := by
    dsimp only [P]; rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
  rw [hmap, Polynomial.coeff_map]
  let s : Multiset (MvPolynomial (Fin n) K) := Finset.univ.val.map MvPolynomial.X
  have hcard : s.card = n := by simp [s]
  have hprod : P = (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    simp [P, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  have hPcoeff : P.coeff (n - k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * MvPolynomial.esymm (Fin n) K k := by
    rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hk,
      MvPolynomial.esymm_eq_multiset_esymm]
  change sqSubAlgHom n K (P.coeff (n - k)) = _
  rw [hPcoeff, map_mul, map_pow, map_neg, map_one, ← esymmSq_eq_sqSubAlgHom]

/-- Index type `Fin n ⊕ Fin n` for `2n`-dimensional split symplectic and even orthogonal modules. -/
abbrev SympIdx (n : ℕ) : Type :=
  Fin n ⊕ Fin n

/-- Off-diagonal index pairs `(i, j) ∈ Fin n × Fin n` with `i ≠ j`. -/
abbrev OffDiag (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Strictly upper-triangular index pairs `(i, j) ∈ Fin n × Fin n` with `i < j`. -/
abbrev UpperPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Weakly upper-triangular index pairs `(i, j) ∈ Fin n × Fin n` with `i ≤ j`. -/
abbrev UpperEqPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Shared diagonal Cartan basis matrix `E_{i, i} - E_{n + i, n + i}` on `SympIdx n`. -/
def diagPairCartanVec {n : ℕ} {R : Type*} [Ring R] (i : Fin n) :
    Matrix (SympIdx n) (SympIdx n) R :=
  stdMat (Sum.inl i) (Sum.inl i) - stdMat (Sum.inr i) (Sum.inr i)

theorem sum_smul_diagPairCartanVec {n : ℕ} {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (x : Fin n → R) :
    (∑ i : Fin n, x i • matAlgMap R (diagPairCartanVec i : Matrix (SympIdx n) (SympIdx n) K)) =
      Matrix.diagonal (Sum.elim x (-x)) := by
  ext (r | r) (c | c)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, matAlgMap_apply, diagPairCartanVec,
      Matrix.sub_apply, stdMat_apply, Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte,
      sub_zero, smul_eq_mul, Matrix.diagonal_apply, Sum.elim_inl]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [Ne.symm hir]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [Ne.symm hrc]
      · simp [hri]
  · simp [Matrix.sum_apply, diagPairCartanVec, stdMat_apply]
  · simp [Matrix.sum_apply, diagPairCartanVec, stdMat_apply]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, matAlgMap_apply, diagPairCartanVec,
      Matrix.sub_apply, stdMat_apply, Sum.inr.injEq, reduceCtorEq, false_and, ↓reduceIte,
      zero_sub, smul_eq_mul, Matrix.diagonal_apply, Sum.elim_inr, Pi.neg_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [Ne.symm hir]
      · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    · simp only [hrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hri : r = i
      · subst hri; simp [Ne.symm hrc]
      · simp [hri]

private theorem fromBlocks_eq_of_eq {n₁ n₂ R : Type*}
    {A₁ A₂ : Matrix n₁ n₁ R} {B₁ B₂ : Matrix n₁ n₂ R}
    {C₁ C₂ : Matrix n₂ n₁ R} {D₁ D₂ : Matrix n₂ n₂ R}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  subst hA hB hC hD; rfl

end ClassicalWeylAndInvariants

/-! ### Part 3: All-degree Chevalley injectivity and full `AlgEquiv` for split `sp_{2n}(K)` -/

section SymplecticChevalley

/-- Standard split symplectic form matrix `J = !![0, I_n; -I_n, 0]` on `SympIdx n`. -/
def sympFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

@[simp]
theorem matAlgMap_sympFormMatrix {n : ℕ} {K : Type*} (R : Type*)
    [CommRing K] [CommRing R] [Algebra K R] :
    matAlgMap R (sympFormMatrix n K) = sympFormMatrix n R := by
  ext (i | i) (j | j) <;> simp [sympFormMatrix, Matrix.one_apply, apply_ite (algebraMap K R)]

@[simp]
theorem sympFormMatrix_mul_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (i : Fin n) (c : SympIdx n) :
    (sympFormMatrix n R * Y) (Sum.inl i) c = Y (Sum.inr i) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [sympFormMatrix, Matrix.one_apply]

@[simp]
theorem sympFormMatrix_mul_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (i : Fin n) (c : SympIdx n) :
    (sympFormMatrix n R * Y) (Sum.inr i) c = -Y (Sum.inl i) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [sympFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_sympFormMatrix_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (r : SympIdx n) (j : Fin n) :
    (Y * sympFormMatrix n R) r (Sum.inl j) = -Y r (Sum.inr j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [sympFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_sympFormMatrix_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (r : SympIdx n) (j : Fin n) :
    (Y * sympFormMatrix n R) r (Sum.inr j) = Y r (Sum.inl j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [sympFormMatrix, Matrix.one_apply]

/-- The split symplectic group `Sp_{2n}(K) ≤ GL (SympIdx n) K`. -/
abbrev SpGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (SympIdx n) K) :=
  FormIsometryGroup (sympFormMatrix n K)

/-- Intrinsic affine coordinate ring `K[sp_{2n}]`. -/
abbrev SpLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  FormLieCoordRing (sympFormMatrix n K)

/-- `Sp_{2n}(K)`-conjugation-invariant `K`-subalgebra `K[sp_{2n}]^{Sp_{2n}(K)}`. -/
noncomputable abbrev SpLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SpLieCoordRing n K) :=
  FormLieInvariants (sympFormMatrix n K) (SpGroup n K) fun _ hg ↦ hg

/-- Root index type of `sp_{2n}` of cardinality `n(n - 1) + n(n + 1)/2 + n(n + 1)/2 = 2n^2`. -/
abbrev SpRootIdx (n : ℕ) : Type :=
  OffDiag n ⊕ UpperEqPair n ⊕ UpperEqPair n

/-- Root basis vectors of `sp_{2n}(K)`. -/
def spRootVec {n : ℕ} {K : Type*} [Ring K] :
    SpRootIdx n → Matrix (SympIdx n) (SympIdx n) K
  | Sum.inl p =>
      stdMat (Sum.inl p.1.1) (Sum.inl p.1.2) - stdMat (Sum.inr p.1.2) (Sum.inr p.1.1)
  | Sum.inr (Sum.inl p) =>
      if p.1.1 = p.1.2 then stdMat (Sum.inl p.1.1) (Sum.inr p.1.1)
      else stdMat (Sum.inl p.1.1) (Sum.inr p.1.2) + stdMat (Sum.inl p.1.2) (Sum.inr p.1.1)
  | Sum.inr (Sum.inr p) =>
      if p.1.1 = p.1.2 then stdMat (Sum.inr p.1.1) (Sum.inl p.1.1)
      else stdMat (Sum.inr p.1.1) (Sum.inl p.1.2) + stdMat (Sum.inr p.1.2) (Sum.inl p.1.1)

/-- Entry coordinate positions reading the `SpRootIdx n ⊕ Fin n` basis of `sp_{2n}`. -/
def spReadIdx {n : ℕ} : SpRootIdx n ⊕ Fin n → SympIdx n × SympIdx n
  | Sum.inl (Sum.inl p) => (Sum.inl p.1.1, Sum.inl p.1.2)
  | Sum.inl (Sum.inr (Sum.inl p)) => (Sum.inl p.1.1, Sum.inr p.1.2)
  | Sum.inl (Sum.inr (Sum.inr p)) => (Sum.inr p.1.1, Sum.inl p.1.2)
  | Sum.inr i => (Sum.inl i, Sum.inl i)

/-- Root functional values of `sp_{2n}` on diagonal Cartan coordinates `x : Fin n → K`. -/
def spRootVal {n : ℕ} {K : Type*} [Ring K] (x : Fin n → K) : SpRootIdx n → K
  | Sum.inl p => x p.1.1 - x p.1.2
  | Sum.inr (Sum.inl p) => x p.1.1 + x p.1.2
  | Sum.inr (Sum.inr p) => -(x p.1.1 + x p.1.2)

theorem spRootVec_sq_zero {n : ℕ} {K : Type*} [Ring K] (a : SpRootIdx n) :
    (spRootVec a : Matrix (SympIdx n) (SympIdx n) K) * spRootVec a = 0 := by
  rcases a with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
  · dsimp only [spRootVec]
    have hji : j ≠ i := Ne.symm hij
    simp [sub_mul, mul_sub, stdMat_mul, hij, hji]
  · dsimp only [spRootVec]
    split_ifs <;> simp [add_mul, mul_add, stdMat_mul]
  · dsimp only [spRootVec]
    split_ifs <;> simp [add_mul, mul_add, stdMat_mul]

/-- Complete root-and-Cartan basis package for `sp_{2n}(K)` (`(2 : K) ≠ 0`). -/
noncomputable def spBasisData (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ClassicalLieBasisData (SympIdx n) (SpRootIdx n) n K where
  S := sympFormMatrix n K
  two_ne_zero := h2
  E := spRootVec
  H := diagPairCartanVec
  readIdx := spReadIdx
  rootVal := spRootVal
  basis_mem b := by
    have hJl {i : Fin n} {c : SympIdx n} :
        sympFormMatrix n K * stdMat (Sum.inl i) c = -stdMat (Sum.inr i) c := by
      ext (r | r) k <;> simp [stdMat_apply]
    have hJr {i : Fin n} {c : SympIdx n} :
        sympFormMatrix n K * stdMat (Sum.inr i) c = stdMat (Sum.inl i) c := by
      ext (r | r) k <;> simp [stdMat_apply]
    have hlJ {r : SympIdx n} {j : Fin n} :
        stdMat r (Sum.inl j) * sympFormMatrix n K = stdMat r (Sum.inr j) := by
      ext k (c | c) <;> simp [stdMat_apply]
    have hrJ {r : SympIdx n} {j : Fin n} :
        stdMat r (Sum.inr j) * sympFormMatrix n K = -stdMat r (Sum.inl j) := by
      ext k (c | c) <;> simp [stdMat_apply]
    rcases b with (⟨⟨_, _⟩, _⟩ | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩)) | _
    · simp only [Sum.elim_inl, spRootVec, mul_sub, Matrix.transpose_sub, sub_mul,
        stdMat_transpose, hJl, hJr, hlJ, hrJ]; abel
    · dsimp only [Sum.elim_inl, spRootVec]; split_ifs <;>
        (simp only [mul_add, Matrix.transpose_add, add_mul, stdMat_transpose, hJl, hlJ]; abel)
    · dsimp only [Sum.elim_inl, spRootVec]; split_ifs <;>
        (simp only [mul_add, Matrix.transpose_add, add_mul, stdMat_transpose, hJr, hrJ]; abel)
    · simp only [Sum.elim_inr, diagPairCartanVec, mul_sub, Matrix.transpose_sub, sub_mul,
        stdMat_transpose, hJl, hJr, hlJ, hrJ]; abel
  basis_readIdx b b' := by
    rcases b with (⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)) | i <;>
      rcases b' with (⟨⟨i', j'⟩, hij'⟩ | (⟨⟨i', j'⟩, hij'⟩ | ⟨⟨i', j'⟩, hij'⟩)) | i'
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero, Subtype.ext_iff,
        Prod.ext_iff]
      by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp [spRootVec, spReadIdx, stdMat_apply]
    · simp [spRootVec, spReadIdx, stdMat_apply]
    · dsimp only [Sum.elim_inl, spRootVec, spReadIdx]
      simp only [Matrix.sub_apply, stdMat_apply, Sum.inl.injEq, reduceCtorEq, false_and,
        ↓reduceIte, sub_zero]
      split_ifs with h
      · exact (hij (h.1.symm.trans h.2)).elim
      · rfl
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · dsimp only [Sum.elim_inl, spRootVec, spReadIdx]
      by_cases heq : i = j
      · subst heq
        simp only [↓reduceIte, stdMat_apply, Sum.inl.injEq, Sum.inr.injEq,
          Subtype.ext_iff, Prod.ext_iff]
        by_cases h1 : i' = i ∧ j' = i <;> simp [h1, eq_comm]
      · simp only [heq, ↓reduceIte, Matrix.add_apply, stdMat_apply, Sum.inl.injEq, Sum.inr.injEq,
          Subtype.ext_iff, Prod.ext_iff]
        have hnot_swap : ¬ (i' = j ∧ j' = i) := by
          rintro ⟨rfl, rfl⟩
          exact heq (le_antisymm hij hij')
        simp only [hnot_swap, ↓reduceIte, add_zero]
        by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · dsimp only [Sum.elim_inl, spRootVec, spReadIdx]
      by_cases heq : i = j
      · subst heq
        simp only [↓reduceIte, stdMat_apply, Sum.inr.injEq, Sum.inl.injEq,
          Subtype.ext_iff, Prod.ext_iff]
        by_cases h1 : i' = i ∧ j' = i <;> simp [h1, eq_comm]
      · simp only [heq, ↓reduceIte, Matrix.add_apply, stdMat_apply, Sum.inr.injEq, Sum.inl.injEq,
          Subtype.ext_iff, Prod.ext_iff]
        have hnot_swap : ¬ (i' = j ∧ j' = i) := by
          rintro ⟨rfl, rfl⟩
          exact heq (le_antisymm hij hij')
        simp only [hnot_swap, ↓reduceIte, add_zero]
        by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp only [Sum.elim_inl, spRootVec, spReadIdx, reduceCtorEq, ↓reduceIte]
      split_ifs <;> simp [stdMat_apply]
    · dsimp only [Sum.elim_inr, diagPairCartanVec, spReadIdx]
      simp only [Matrix.sub_apply, stdMat_apply, Sum.inl.injEq, reduceCtorEq, false_and,
        ↓reduceIte, sub_zero]
      split_ifs with h
      · exact (hij' (h.1.trans h.2.symm)).elim
      · rfl
    · simp [diagPairCartanVec, spReadIdx, stdMat_apply]
    · simp [diagPairCartanVec, spReadIdx, stdMat_apply]
    · dsimp only [Sum.elim_inr, diagPairCartanVec, spReadIdx]
      simp only [Matrix.sub_apply, stdMat_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        ↓reduceIte, sub_zero, and_self, eq_comm]
  eq_sum_basis {R} _ _ Y hY := by
    rw [matAlgMap_sympFormMatrix] at hY
    have hC (i j : Fin n) : Y (Sum.inr i) (Sum.inl j) = Y (Sum.inr j) (Sum.inl i) := by
      have h := congrFun₂ hY (Sum.inl i) (Sum.inl j)
      simp only [Matrix.add_apply, sympFormMatrix_mul_inl, mul_sympFormMatrix_inl,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using h)
    have hB (i j : Fin n) : Y (Sum.inl i) (Sum.inr j) = Y (Sum.inl j) (Sum.inr i) := by
      have h := congrFun₂ hY (Sum.inr j) (Sum.inr i)
      simp only [Matrix.add_apply, sympFormMatrix_mul_inr, mul_sympFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact (eq_of_neg_add_eq_zero h).symm
    have hD (i j : Fin n) : Y (Sum.inr i) (Sum.inr j) = -Y (Sum.inl j) (Sum.inl i) := by
      have h := congrFun₂ hY (Sum.inl i) (Sum.inr j)
      simp only [Matrix.add_apply, sympFormMatrix_mul_inl, mul_sympFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    ext (r | r) (c | c)
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hz2 : (∑ x : UpperEqPair n,
          (Y (Sum.inl x.1.1) (Sum.inr x.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inl x)) : Matrix _ _ K))
            (Sum.inl r) (Sum.inl c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      have hz3 : (∑ x : UpperEqPair n,
          (Y (Sum.inr x.1.1) (Sum.inl x.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inr x)) : Matrix _ _ K))
            (Sum.inl r) (Sum.inl c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      dsimp only [spReadIdx, Sum.elim_inl, Sum.elim_inr]
      rw [hz2, hz3, add_zero, add_zero]
      by_cases hrc : r = c
      · subst hrc
        have hz1 : (∑ p : OffDiag n,
            (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
              matAlgMap R (spRootVec (Sum.inl p) : Matrix _ _ K))
              (Sum.inl r) (Sum.inl r)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [Matrix.smul_apply, matAlgMap_apply, spRootVec, Matrix.sub_apply,
            stdMat_apply, Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero,
            smul_eq_mul]
          split_ifs with h
          · exact (p.2 (h.1.symm.trans h.2)).elim
          · simp
        rw [hz1, zero_add, Finset.sum_eq_single r]
        · simp [diagPairCartanVec, stdMat_apply]
        · intro i _ hir; simp [diagPairCartanVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hz4 : (∑ i : Fin n,
            (Y (Sum.inl i) (Sum.inl i) •
              matAlgMap R (diagPairCartanVec i : Matrix _ _ K))
              (Sum.inl r) (Sum.inl c)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [diagPairCartanVec, stdMat_apply, Ne.symm hrc]
          · simp [diagPairCartanVec, stdMat_apply, hri]
        rw [hz4, add_zero, Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · simp [spRootVec, stdMat_apply]
        · intro p _ hp
          have hne : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          simp [spRootVec, stdMat_apply, hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [spReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz1 : (∑ p : OffDiag n,
          (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (spRootVec (Sum.inl p) : Matrix _ _ K))
            (Sum.inl r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [spRootVec, stdMat_apply]
      have hz3 : (∑ p : UpperEqPair n,
          (Y (Sum.inr p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inr p)) : Matrix _ _ K))
            (Sum.inl r) (Sum.inr c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      have hz4 : (∑ i : Fin n,
          (Y (Sum.inl i) (Sum.inl i) •
            matAlgMap R (diagPairCartanVec i : Matrix _ _ K))
            (Sum.inl r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [diagPairCartanVec, stdMat_apply]
      rw [hz1, hz3, hz4, zero_add, add_zero, add_zero]
      by_cases hrc : r ≤ c
      · rw [Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · dsimp only [spRootVec]
          by_cases heq : r = c
          · subst heq; simp [stdMat_apply]
          · simp [heq, stdMat_apply]
        · intro p _ hp
          dsimp only [spRootVec]
          by_cases heq : p.1.1 = p.1.2
          · have hne : ¬ (r = p.1.2 ∧ c = p.1.2) := fun h ↦
              hp (Subtype.ext (Prod.ext (heq.trans h.1.symm) h.2.symm))
            simp [heq, stdMat_apply, hne]
          · have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
              hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
            have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
              heq (le_antisymm p.2 (h.2 ▸ h.1 ▸ hrc))
            simp [heq, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hcr : c < r := lt_of_not_ge hrc
        rw [Finset.sum_eq_single ⟨(c, r), le_of_lt hcr⟩]
        · dsimp only [spRootVec]
          have hne_cr : c ≠ r := ne_of_lt hcr
          have hne_rc : ¬ (r = c) := Ne.symm hne_cr
          simp [hne_cr, hne_rc, stdMat_apply, hB r c]
        · intro p _ hp
          dsimp only [spRootVec]
          by_cases heq : p.1.1 = p.1.2
          · have hne : ¬ (r = p.1.2 ∧ c = p.1.2) := fun h ↦
              (ne_of_gt hcr) (h.1.trans h.2.symm)
            simp [heq, stdMat_apply, hne]
          · have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
              hrc (h.1.symm ▸ h.2.symm ▸ p.2)
            have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
              hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
            simp [heq, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [spReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz1 : (∑ p : OffDiag n,
          (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (spRootVec (Sum.inl p) : Matrix _ _ K))
            (Sum.inr r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [spRootVec, stdMat_apply]
      have hz2 : (∑ p : UpperEqPair n,
          (Y (Sum.inl p.1.1) (Sum.inr p.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inl p)) : Matrix _ _ K))
            (Sum.inr r) (Sum.inl c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      have hz4 : (∑ i : Fin n,
          (Y (Sum.inl i) (Sum.inl i) •
            matAlgMap R (diagPairCartanVec i : Matrix _ _ K))
            (Sum.inr r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [diagPairCartanVec, stdMat_apply]
      rw [hz1, hz2, hz4, zero_add, zero_add, add_zero]
      by_cases hrc : r ≤ c
      · rw [Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · dsimp only [spRootVec]
          by_cases heq : r = c
          · subst heq; simp [stdMat_apply]
          · simp [heq, stdMat_apply]
        · intro p _ hp
          dsimp only [spRootVec]
          by_cases heq : p.1.1 = p.1.2
          · have hne : ¬ (r = p.1.2 ∧ c = p.1.2) := fun h ↦
              hp (Subtype.ext (Prod.ext (heq.trans h.1.symm) h.2.symm))
            simp [heq, stdMat_apply, hne]
          · have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
              hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
            have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
              heq (le_antisymm p.2 (h.2 ▸ h.1 ▸ hrc))
            simp [heq, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hcr : c < r := lt_of_not_ge hrc
        rw [Finset.sum_eq_single ⟨(c, r), le_of_lt hcr⟩]
        · dsimp only [spRootVec]
          have hne_cr : c ≠ r := ne_of_lt hcr
          have hne_rc : ¬ (r = c) := Ne.symm hne_cr
          simp [hne_cr, hne_rc, stdMat_apply, hC r c]
        · intro p _ hp
          dsimp only [spRootVec]
          by_cases heq : p.1.1 = p.1.2
          · have hne : ¬ (r = p.1.2 ∧ c = p.1.2) := fun h ↦
              (ne_of_gt hcr) (h.1.trans h.2.symm)
            simp [heq, stdMat_apply, hne]
          · have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
              hrc (h.1.symm ▸ h.2.symm ▸ p.2)
            have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
              hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
            simp [heq, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [spReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz2 : (∑ p : UpperEqPair n,
          (Y (Sum.inl p.1.1) (Sum.inr p.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inl p)) : Matrix _ _ K))
            (Sum.inr r) (Sum.inr c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      have hz3 : (∑ p : UpperEqPair n,
          (Y (Sum.inr p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (spRootVec (Sum.inr (Sum.inr p)) : Matrix _ _ K))
            (Sum.inr r) (Sum.inr c)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [spRootVec]; split_ifs <;> simp [stdMat_apply]
      rw [hz2, hz3, add_zero, add_zero]
      by_cases hrc : r = c
      · subst hrc
        have hz1 : (∑ p : OffDiag n,
            (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
              matAlgMap R (spRootVec (Sum.inl p) : Matrix _ _ K))
              (Sum.inr r) (Sum.inr r)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [Matrix.smul_apply, matAlgMap_apply, spRootVec, Matrix.sub_apply,
            stdMat_apply, Sum.inr.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_sub,
            smul_eq_mul]
          split_ifs with h
          · exact (p.2 (h.2.symm.trans h.1)).elim
          · simp
        rw [hz1, zero_add, Finset.sum_eq_single r]
        · simp [diagPairCartanVec, stdMat_apply, hD r r]
        · intro i _ hir; simp [diagPairCartanVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hz4 : (∑ i : Fin n,
            (Y (Sum.inl i) (Sum.inl i) •
              matAlgMap R (diagPairCartanVec i : Matrix _ _ K))
              (Sum.inr r) (Sum.inr c)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [diagPairCartanVec, stdMat_apply, Ne.symm hrc]
          · simp [diagPairCartanVec, stdMat_apply, hri]
        rw [hz4, add_zero, Finset.sum_eq_single ⟨(c, r), Ne.symm hrc⟩]
        · simp [spRootVec, stdMat_apply, hD r c]
        · intro p _ hp
          have hne : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [spRootVec, stdMat_apply, hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  root_cube_zero a := by rw [spRootVec_sq_zero, zero_mul]
  root_bracket x a := by
    have hH : (∑ i : Fin n, x i • (diagPairCartanVec i : Matrix (SympIdx n) (SympIdx n) K)) =
        Matrix.diagonal (Sum.elim x (-x)) := by
      simpa using sum_smul_diagPairCartanVec (K := K) (R := K) x
    rw [hH]; rcases a with ⟨⟨i, j⟩, _⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
    · exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [spRootVal])
        (by simp [spRootVal]; ring)
    · dsimp only [spRootVec, spRootVal]; by_cases heq : i = j
      · subst heq; simp only [↓reduceIte, stdMat_comm_diagonal, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply]; congr 1; ring
      · simp only [heq, ↓reduceIte]
        exact stdMat_add_comm_diagonal _ _ _ _ _ _ (by simp; ring) (by simp; ring)
    · dsimp only [spRootVec, spRootVal]; by_cases heq : i = j
      · subst heq; simp only [↓reduceIte, stdMat_comm_diagonal, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply]; congr 1; ring
      · simp only [heq, ↓reduceIte]
        exact stdMat_add_comm_diagonal _ _ _ _ _ _ (by simp; ring) (by simp)
  exists_regular := by
    intro _
    obtain ⟨x₀, hx0, hxne⟩ := exists_regular_tuple K n
    refine ⟨x₀, fun a ↦ ?_⟩
    rcases a with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
    · exact sub_ne_zero.2 (hxne i j hij).1
    · by_cases heq : i = j
      · subst heq
        intro hsum
        exact hx0 i (eq_zero_of_add_self_eq_zero h2 hsum)
      · intro hsum
        exact (hxne i j heq).2 (eq_neg_of_add_eq_zero_left hsum)
    · refine neg_ne_zero.2 ?_
      by_cases heq : i = j
      · subst heq
        intro hsum
        exact hx0 i (eq_zero_of_add_self_eq_zero h2 hsum)
      · intro hsum
        exact (hxne i j heq).2 (eq_neg_of_add_eq_zero_left hsum)

/-- Block-diagonal permutation matrix lifting `σ : Equiv.Perm (Fin n)` into `Sp_{2n}(K)`. -/
def sympPermGL {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) : GL (SympIdx n) K where
  val := (Equiv.Perm.sumCongr σ σ).permMatrix K
  inv := ((Equiv.Perm.sumCongr σ σ)⁻¹).permMatrix K
  val_inv := by simp [← Matrix.permMatrix_mul]
  inv_val := by simp [← Matrix.permMatrix_mul]

theorem sympPermGL_mem_spGroup {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    sympPermGL K σ ∈ SpGroup n K := by
  have hblk : (Equiv.Perm.sumCongr σ σ).permMatrix K =
      Matrix.fromBlocks (σ.permMatrix K) 0 0 (σ.permMatrix K) := by
    ext (i | i) (j | j) <;>
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have horth : (σ⁻¹).permMatrix K * σ.permMatrix K = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  change ((Equiv.Perm.sumCongr σ σ).permMatrix K)ᵀ * sympFormMatrix n K *
    (Equiv.Perm.sumCongr σ σ).permMatrix K = sympFormMatrix n K
  rw [hblk, sympFormMatrix, Matrix.fromBlocks_transpose, transpose_permMatrix_eq_inv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [horth]

/-- Symplectic sign-flip matrix swapping `(inl i, inr i)` via `(0, 1; -1, 0)` where `ε i = true`. -/
def sympSignMatrix {n : ℕ} (R : Type*) [CommRing R] (ε : Fin n → Bool) :
    Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ if ε i then 0 else 1)
    (Matrix.diagonal fun i ↦ if ε i then 1 else 0)
    (Matrix.diagonal fun i ↦ if ε i then -1 else 0)
    (Matrix.diagonal fun i ↦ if ε i then 0 else 1)

theorem sympSignMatrix_transpose_mul_self {n : ℕ} (R : Type*) [CommRing R] (ε : Fin n → Bool) :
    (sympSignMatrix R ε)ᵀ * sympSignMatrix R ε = 1 := by
  rw [sympSignMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_ <;>
    (first
      | (rw [Matrix.diagonal_add, ← Matrix.diagonal_one];
         exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp))
      | (rw [Matrix.diagonal_add, ← Matrix.diagonal_zero];
         exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)))

theorem sympSignMatrix_mul_transpose_self {n : ℕ} (R : Type*) [CommRing R] (ε : Fin n → Bool) :
    sympSignMatrix R ε * (sympSignMatrix R ε)ᵀ = 1 := by
  rw [sympSignMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_ <;>
    (first
      | (rw [Matrix.diagonal_add, ← Matrix.diagonal_one];
         exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp))
      | (rw [Matrix.diagonal_add, ← Matrix.diagonal_zero];
         exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)))

/-- Unit in `GL (SympIdx n) K` attached to `sympSignMatrix K ε`. -/
def sympSignGL {n : ℕ} (K : Type*) [CommRing K] (ε : Fin n → Bool) : GL (SympIdx n) K where
  val := sympSignMatrix K ε
  inv := (sympSignMatrix K ε)ᵀ
  val_inv := sympSignMatrix_mul_transpose_self K ε
  inv_val := sympSignMatrix_transpose_mul_self K ε

theorem sympSignGL_mem_spGroup {n : ℕ} (K : Type*) [CommRing K] (ε : Fin n → Bool) :
    sympSignGL K ε ∈ SpGroup n K := by
  change (sympSignMatrix K ε)ᵀ * sympFormMatrix n K * sympSignMatrix K ε = sympFormMatrix n K
  rw [sympSignMatrix, sympFormMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_transpose, mul_zero, mul_one, mul_neg, add_zero, zero_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [neg_mul, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one, Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)

theorem sympSignMatrix_conj_diag {n : ℕ} {R : Type*} [CommRing R]
    (ε : Fin n → Bool) (x : Fin n → R) :
    sympSignMatrix R ε * Matrix.diagonal (Sum.elim x (-x)) * (sympSignMatrix R ε)ᵀ =
      Matrix.diagonal (Sum.elim (fun i ↦ boolRingSign R (ε i) * x i)
        (-(fun i ↦ boolRingSign R (ε i) * x i))) := by
  have hdiag (y : Fin n → R) :
      Matrix.diagonal (Sum.elim y (-y)) =
        Matrix.fromBlocks (Matrix.diagonal y) 0 0 (Matrix.diagonal (-y)) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
  rw [hdiag x, hdiag (fun i ↦ boolRingSign R (ε i) * x i), sympSignMatrix,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_transpose, mul_zero, add_zero, zero_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp [boolRingSign])
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      simp only [Pi.neg_apply]; cases ε i <;> simp [boolRingSign])

/-- Realization of `w : WeylBC n` inside `Sp_{2n}(K)`. -/
def weylBCToSp {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) : SpGroup n K :=
  ⟨sympSignGL K w.sign * sympPermGL K w.perm,
    (SpGroup n K).mul_mem (sympSignGL_mem_spGroup K w.sign) (sympPermGL_mem_spGroup K w.perm)⟩

theorem weylBCToSp_conj_diag {n : ℕ} {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (w : WeylBC n) (x : Fin n → R) :
    matAlgMap R ((weylBCToSp K w : GL (SympIdx n) K) : Matrix _ _ K) *
      Matrix.diagonal (Sum.elim x (-x)) *
      matAlgMap R (↑(weylBCToSp K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K) =
      Matrix.diagonal (Sum.elim (fun i ↦ algebraMap K R (boolRingSign K (w.sign i)) * x (w.perm i))
        (-(fun i ↦ algebraMap K R (boolRingSign K (w.sign i)) * x (w.perm i)))) := by
  have hmapSign : matAlgMap R (sympSignMatrix K w.sign) = sympSignMatrix R w.sign := by
    ext (i | i) (j | j) <;>
      simp [sympSignMatrix, Matrix.diagonal_apply, apply_ite (algebraMap K R)]
  have hval : matAlgMap R ((weylBCToSp K w : GL (SympIdx n) K) : Matrix _ _ K) =
      sympSignMatrix R w.sign * (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R := by
    change matAlgMap R (sympSignMatrix K w.sign *
      (Equiv.Perm.sumCongr w.perm w.perm).permMatrix K) = _
    rw [matAlgMap_mul, hmapSign]
    congr 1; ext r c
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite (algebraMap K R)]
  have hinv : matAlgMap R (↑(weylBCToSp K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K) =
      ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R * (sympSignMatrix R w.sign)ᵀ := by
    change matAlgMap R (((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix K *
      (sympSignMatrix K w.sign)ᵀ) = _
    rw [matAlgMap_mul, matAlgMap_transpose, hmapSign]
    congr 1; ext r c
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite (algebraMap K R)]
  have hperm :
      (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R * Matrix.diagonal (Sum.elim x (-x)) *
        ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R =
        Matrix.diagonal (Sum.elim (x ∘ w.perm) (-(x ∘ w.perm))) := by
    rw [permMatrix_conj_diag_gen]; congr 1; ext (i | i) <;> rfl
  have hf_sign (i : Fin n) : algebraMap K R (boolRingSign K (w.sign i)) =
      boolRingSign R (w.sign i) := by
    cases w.sign i <;> simp [boolRingSign]
  rw [hval, hinv]
  calc (sympSignMatrix R w.sign * (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R) *
          Matrix.diagonal (Sum.elim x (-x)) *
          (((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R * (sympSignMatrix R w.sign)ᵀ)
    _ = sympSignMatrix R w.sign *
          ((Equiv.Perm.sumCongr w.perm w.perm).permMatrix R * Matrix.diagonal (Sum.elim x (-x)) *
            ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R) *
          (sympSignMatrix R w.sign)ᵀ := by simp only [mul_assoc]
    _ = Matrix.diagonal (Sum.elim
          (fun i ↦ algebraMap K R (boolRingSign K (w.sign i)) * x (w.perm i))
          (-(fun i ↦ algebraMap K R (boolRingSign K (w.sign i)) * x (w.perm i)))) := by
        rw [hperm, sympSignMatrix_conj_diag]; simp_rw [hf_sign, Function.comp_apply]

theorem spBasisData_cartanMat {n : ℕ} {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (x : Fin n → R) :
    (spBasisData n K h2).cartanMat x = Matrix.diagonal (Sum.elim x (-x)) :=
  sum_smul_diagPairCartanVec x

/-- Intrinsic Chevalley restriction `SpLieInvariants n K →ₐ[K] WeylBCInvariants n K` for `sp_{2n}(K)`. -/
noncomputable def spChevalleyRestrict (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    SpLieInvariants n K →ₐ[K] WeylBCInvariants n K :=
  (((spBasisData n K h2).restrictCartan.comp (Subalgebra.val (SpLieInvariants n K))).codRestrict
    (WeylBCInvariants n K)) fun f w ↦ by
    have hconj :
        matAlgMap (MvPolynomial (Fin n) K) ((weylBCToSp K w : GL (SympIdx n) K) : Matrix _ _ K) *
          (spBasisData n K h2).cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) *
          matAlgMap (MvPolynomial (Fin n) K)
            (↑(weylBCToSp K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K) =
          (spBasisData n K h2).cartanMat (fun i ↦
            MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)) := by
      rw [spBasisData_cartanMat, spBasisData_cartanMat]
      have hw := weylBCToSp_conj_diag (K := K) (R := MvPolynomial (Fin n) K) w MvPolynomial.X
      simp_rw [MvPolynomial.algebraMap_eq] at hw
      exact hw
    have heq := (spBasisData n K h2).restrictCartan_formLieConjAlgHom
      (weylBCToSp K w).2 w hconj f.1
    have hfix : formLieConjAlgHom (weylBCToSp K w).1 (weylBCToSp K w).2 f.1 = f.1 :=
      f.2 (weylBCToSp K w).1 (weylBCToSp K w).2
    exact heq.symm.trans (congrArg (spBasisData n K h2).restrictCartan hfix)

/-- **All-degree Chevalley restriction injectivity for split `sp_{2n}(K)`**: over any infinite
field `K` with `(2 : K) ≠ 0`, `spChevalleyRestrict n K h2` is injective in all degrees. -/
theorem spChevalleyRestrict_injective (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    Function.Injective (spChevalleyRestrict n K h2) := by
  refine (injective_iff_map_eq_zero (spChevalleyRestrict n K h2)).2 fun f hf ↦ ?_
  have h0 : (spBasisData n K h2).restrictCartan f.1 = 0 := congrArg Subtype.val hf
  exact (spBasisData n K h2).eq_zero_of_mem_invariants_of_restrict_eq_zero (SpGroup n K)
    (fun _ hg ↦ hg) (fun a t ↦ (spBasisData n K h2).rootUnipGL_preserves_S a t) h0

/-- **All-degree Chevalley restriction surjectivity for split `sp_{2n}(K)`** (`(2 : K) ≠ 0`). -/
theorem spChevalleyRestrict_surjective (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (spChevalleyRestrict n K h2) := by
  intro y
  obtain ⟨f, hf⟩ := (spBasisData n K h2).exists_invariant_restrictCartan_eq_of_charpoly
    (SpGroup n K) (fun _ hg ↦ hg) (fun k ↦ 2 * n - 2 * k)
    (fun hk ↦ by
      rw [spBasisData_cartanMat]
      exact charpoly_diagonal_sum_elim_neg_coeff_even hk) y
  exact ⟨f, Subtype.ext hf⟩

/-- **Full all-degree Chevalley `AlgEquiv` for split `sp_{2n}(K)`** onto `W(C_n)`-invariants
over any infinite field `K` with `(2 : K) ≠ 0`. -/
noncomputable def spChevalleyAlgEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    SpLieInvariants n K ≃ₐ[K] WeylBCInvariants n K :=
  AlgEquiv.ofBijective (spChevalleyRestrict n K h2)
    ⟨spChevalleyRestrict_injective n K h2, spChevalleyRestrict_surjective n K h2⟩

/-- **Free polynomial isomorphism `K[sp_{2n}]^{Sp_{2n}(K)} ≃ₐ[K] K[X_0, …, X_{n-1}]`** over any
infinite field `K` with `(2 : K) ≠ 0`. -/
noncomputable def spChevalleyFreePolyEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    SpLieInvariants n K ≃ₐ[K] MvPolynomial (Fin n) K :=
  (spChevalleyAlgEquiv n K h2).trans (weylBCFreePolyEquiv n K h2).symm

end SymplecticChevalley

/-! ### Part 4: All-degree Chevalley injectivity and full `AlgEquiv`s for split `so_{2n}(K)` -/

section EvenOrthogonalChevalley

/-- Split even orthogonal symmetric form matrix `S_even = !![0, I_n; I_n, 0]` on `SympIdx n`. -/
def evenOrthoFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks 0 1 1 0

@[simp]
theorem matAlgMap_evenOrthoFormMatrix {n : ℕ} {K : Type*} (R : Type*)
    [CommRing K] [CommRing R] [Algebra K R] :
    matAlgMap R (evenOrthoFormMatrix n K) = evenOrthoFormMatrix n R := by
  ext (i | i) (j | j) <;> simp [evenOrthoFormMatrix, Matrix.one_apply, apply_ite (algebraMap K R)]

@[simp]
theorem evenOrthoFormMatrix_mul_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (i : Fin n) (c : SympIdx n) :
    (evenOrthoFormMatrix n R * Y) (Sum.inl i) c = Y (Sum.inr i) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem evenOrthoFormMatrix_mul_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (i : Fin n) (c : SympIdx n) :
    (evenOrthoFormMatrix n R * Y) (Sum.inr i) c = Y (Sum.inl i) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_evenOrthoFormMatrix_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (r : SympIdx n) (j : Fin n) :
    (Y * evenOrthoFormMatrix n R) r (Sum.inl j) = Y r (Sum.inr j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_evenOrthoFormMatrix_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (SympIdx n) (SympIdx n) R) (r : SympIdx n) (j : Fin n) :
    (Y * evenOrthoFormMatrix n R) r (Sum.inr j) = Y r (Sum.inl j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [evenOrthoFormMatrix, Matrix.one_apply]

/-- Full split even orthogonal group `O_{2n}(K) ≤ GL (SympIdx n) K`. -/
abbrev OEvenGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (SympIdx n) K) :=
  FormIsometryGroup (evenOrthoFormMatrix n K)

/-- Split special even orthogonal group `SO_{2n}(K) ≤ GL (SympIdx n) K`. -/
abbrev SOEvenGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (SympIdx n) K) :=
  FormSpecialIsometryGroup (evenOrthoFormMatrix n K)

/-- Intrinsic affine coordinate ring `K[so_{2n}]`. -/
abbrev SOEvenLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  FormLieCoordRing (evenOrthoFormMatrix n K)

/-- `O_{2n}(K)`-invariant `K`-subalgebra `K[so_{2n}]^{O_{2n}(K)}`. -/
noncomputable abbrev OEvenLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOEvenLieCoordRing n K) :=
  FormLieInvariants (evenOrthoFormMatrix n K) (OEvenGroup n K) fun _ hg ↦ hg

/-- `SO_{2n}(K)`-invariant `K`-subalgebra `K[so_{2n}]^{SO_{2n}(K)}`. -/
noncomputable abbrev SOEvenLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOEvenLieCoordRing n K) :=
  FormLieInvariants (evenOrthoFormMatrix n K) (SOEvenGroup n K) fun _ hg ↦ hg.1

/-- Root index type of `so_{2n}` of cardinality `n(n - 1) + n(n - 1)/2 + n(n - 1)/2 = 2n(n - 1)`. -/
abbrev SOEvenRootIdx (n : ℕ) : Type :=
  OffDiag n ⊕ UpperPair n ⊕ UpperPair n

/-- Root basis vectors of `so_{2n}(K)`. -/
def soEvenRootVec {n : ℕ} {K : Type*} [Ring K] :
    SOEvenRootIdx n → Matrix (SympIdx n) (SympIdx n) K
  | Sum.inl p =>
      stdMat (Sum.inl p.1.1) (Sum.inl p.1.2) - stdMat (Sum.inr p.1.2) (Sum.inr p.1.1)
  | Sum.inr (Sum.inl p) =>
      stdMat (Sum.inl p.1.1) (Sum.inr p.1.2) - stdMat (Sum.inl p.1.2) (Sum.inr p.1.1)
  | Sum.inr (Sum.inr p) =>
      stdMat (Sum.inr p.1.1) (Sum.inl p.1.2) - stdMat (Sum.inr p.1.2) (Sum.inl p.1.1)

/-- Entry coordinate positions reading the `SOEvenRootIdx n ⊕ Fin n` basis of `so_{2n}`. -/
def soEvenReadIdx {n : ℕ} : SOEvenRootIdx n ⊕ Fin n → SympIdx n × SympIdx n
  | Sum.inl (Sum.inl p) => (Sum.inl p.1.1, Sum.inl p.1.2)
  | Sum.inl (Sum.inr (Sum.inl p)) => (Sum.inl p.1.1, Sum.inr p.1.2)
  | Sum.inl (Sum.inr (Sum.inr p)) => (Sum.inr p.1.1, Sum.inl p.1.2)
  | Sum.inr i => (Sum.inl i, Sum.inl i)

/-- Root functional values of `so_{2n}` on diagonal Cartan coordinates `x : Fin n → K`. -/
def soEvenRootVal {n : ℕ} {K : Type*} [Ring K] (x : Fin n → K) : SOEvenRootIdx n → K
  | Sum.inl p => x p.1.1 - x p.1.2
  | Sum.inr (Sum.inl p) => x p.1.1 + x p.1.2
  | Sum.inr (Sum.inr p) => -(x p.1.1 + x p.1.2)

theorem soEvenRootVec_sq_zero {n : ℕ} {K : Type*} [Ring K] (a : SOEvenRootIdx n) :
    (soEvenRootVec a : Matrix (SympIdx n) (SympIdx n) K) * soEvenRootVec a = 0 := by
  rcases a with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, _⟩ | ⟨⟨i, j⟩, _⟩)
  · have hji : j ≠ i := Ne.symm hij
    simp [soEvenRootVec, sub_mul, mul_sub, stdMat_mul, hij, hji]
  · simp [soEvenRootVec, sub_mul, mul_sub, stdMat_mul]
  · simp [soEvenRootVec, sub_mul, mul_sub, stdMat_mul]

/-- Complete root-and-Cartan basis package for `so_{2n}(K)` (`(2 : K) ≠ 0`). -/
noncomputable def soEvenBasisData (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ClassicalLieBasisData (SympIdx n) (SOEvenRootIdx n) n K where
  S := evenOrthoFormMatrix n K
  two_ne_zero := h2
  E := soEvenRootVec
  H := diagPairCartanVec
  readIdx := soEvenReadIdx
  rootVal := soEvenRootVal
  basis_mem b := by
    have hSl {i : Fin n} {c : SympIdx n} :
        evenOrthoFormMatrix n K * stdMat (Sum.inl i) c = stdMat (Sum.inr i) c := by
      ext (r | r) k <;> simp [stdMat_apply]
    have hSr {i : Fin n} {c : SympIdx n} :
        evenOrthoFormMatrix n K * stdMat (Sum.inr i) c = stdMat (Sum.inl i) c := by
      ext (r | r) k <;> simp [stdMat_apply]
    have hlS {r : SympIdx n} {j : Fin n} :
        stdMat r (Sum.inl j) * evenOrthoFormMatrix n K = stdMat r (Sum.inr j) := by
      ext k (c | c) <;> simp [stdMat_apply]
    have hrS {r : SympIdx n} {j : Fin n} :
        stdMat r (Sum.inr j) * evenOrthoFormMatrix n K = stdMat r (Sum.inl j) := by
      ext k (c | c) <;> simp [stdMat_apply]
    rcases b with (⟨⟨_, _⟩, _⟩ | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩)) | _ <;>
      (simp only [Sum.elim_inl, Sum.elim_inr, soEvenRootVec, diagPairCartanVec, mul_sub,
        Matrix.transpose_sub, sub_mul, stdMat_transpose, hSl, hSr, hlS, hrS]; abel)
  basis_readIdx b b' := by
    rcases b with (⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)) | i <;>
      rcases b' with (⟨⟨i', j'⟩, hij'⟩ | (⟨⟨i', j'⟩, hij'⟩ | ⟨⟨i', j'⟩, hij'⟩)) | i'
    · simp only [Sum.elim_inl, soEvenRootVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero, Subtype.ext_iff, Prod.ext_iff]
      by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp only [Sum.elim_inl, soEvenRootVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
      split_ifs with h
      · exact (hij (h.1.symm.trans h.2)).elim
      · rfl
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp only [Sum.elim_inl, soEvenRootVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, Sum.inr.injEq, Subtype.ext_iff, Prod.ext_iff]
      have hnot : ¬ (i' = j ∧ j' = i) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hij hij'
      simp only [hnot, ↓reduceIte, sub_zero]
      by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp only [Sum.elim_inl, soEvenRootVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inr.injEq, Sum.inl.injEq, Subtype.ext_iff, Prod.ext_iff]
      have hnot : ¬ (i' = j ∧ j' = i) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hij hij'
      simp only [hnot, ↓reduceIte, sub_zero]
      by_cases h1 : i' = i ∧ j' = j <;> simp [h1, eq_comm]
    · simp [soEvenRootVec, soEvenReadIdx, stdMat_apply]
    · simp only [Sum.elim_inr, diagPairCartanVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero]
      split_ifs with h
      · exact (hij' (h.1.trans h.2.symm)).elim
      · rfl
    · simp [diagPairCartanVec, soEvenReadIdx, stdMat_apply]
    · simp [diagPairCartanVec, soEvenReadIdx, stdMat_apply]
    · simp only [Sum.elim_inr, diagPairCartanVec, soEvenReadIdx, Matrix.sub_apply, stdMat_apply,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, and_self, eq_comm]
  eq_sum_basis {R} _ _ Y hY := by
    rw [matAlgMap_evenOrthoFormMatrix] at hY
    have hC (i j : Fin n) : Y (Sum.inr i) (Sum.inl j) = -Y (Sum.inr j) (Sum.inl i) := by
      have h := congrFun₂ hY (Sum.inl i) (Sum.inl j)
      simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inl, mul_evenOrthoFormMatrix_inl,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    have hC0 (i : Fin n) : Y (Sum.inr i) (Sum.inl i) = 0 := by
      have h := congrFun₂ hY (Sum.inl i) (Sum.inl i)
      simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inl, mul_evenOrthoFormMatrix_inl,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_zero_of_add_self_eq_zero h2 h
    have hB (i j : Fin n) : Y (Sum.inl i) (Sum.inr j) = -Y (Sum.inl j) (Sum.inr i) := by
      have h := congrFun₂ hY (Sum.inr i) (Sum.inr j)
      simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inr, mul_evenOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    have hB0 (i : Fin n) : Y (Sum.inl i) (Sum.inr i) = 0 := by
      have h := congrFun₂ hY (Sum.inr i) (Sum.inr i)
      simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inr, mul_evenOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_zero_of_add_self_eq_zero h2 h
    have hD (i j : Fin n) : Y (Sum.inr i) (Sum.inr j) = -Y (Sum.inl j) (Sum.inl i) := by
      have h := congrFun₂ hY (Sum.inl i) (Sum.inr j)
      simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inl, mul_evenOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    ext (r | r) (c | c)
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [soEvenReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz2 : (∑ p : UpperPair n, (Y (Sum.inl p.1.1) (Sum.inr p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inl p)) : Matrix _ _ K))
          (Sum.inl r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz3 : (∑ p : UpperPair n, (Y (Sum.inr p.1.1) (Sum.inl p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inr p)) : Matrix _ _ K))
          (Sum.inl r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      rw [hz2, hz3, add_zero, add_zero]
      by_cases hrc : r = c
      · subst hrc
        have hz1 : (∑ p : OffDiag n, (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (soEvenRootVec (Sum.inl p) : Matrix _ _ K))
            (Sum.inl r) (Sum.inl r)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [Matrix.smul_apply, matAlgMap_apply, soEvenRootVec, Matrix.sub_apply,
            stdMat_apply, Sum.inl.injEq, reduceCtorEq, false_and, ↓reduceIte, sub_zero, smul_eq_mul]
          split_ifs with h
          · exact (p.2 (h.1.symm.trans h.2)).elim
          · simp
        rw [hz1, zero_add, Finset.sum_eq_single r]
        · simp [diagPairCartanVec, stdMat_apply]
        · intro i _ hir; simp [diagPairCartanVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hz4 : (∑ i : Fin n, (Y (Sum.inl i) (Sum.inl i) •
            matAlgMap R (diagPairCartanVec i : Matrix _ _ K)) (Sum.inl r) (Sum.inl c)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [diagPairCartanVec, stdMat_apply, Ne.symm hrc]
          · simp [diagPairCartanVec, stdMat_apply, hri]
        rw [hz4, add_zero, Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · simp [soEvenRootVec, stdMat_apply]
        · intro p _ hp
          have hne : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          simp [soEvenRootVec, stdMat_apply, hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [soEvenReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz1 : (∑ p : OffDiag n, (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inl p) : Matrix _ _ K)) (Sum.inl r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz3 : (∑ p : UpperPair n, (Y (Sum.inr p.1.1) (Sum.inl p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inr p)) : Matrix _ _ K))
          (Sum.inl r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz4 : (∑ i : Fin n, (Y (Sum.inl i) (Sum.inl i) •
          matAlgMap R (diagPairCartanVec i : Matrix _ _ K)) (Sum.inl r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [diagPairCartanVec, stdMat_apply]
      rw [hz1, hz3, hz4, zero_add, add_zero, add_zero]
      rcases lt_trichotomy r c with hrc | rfl | hcr
      · rw [Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · have hnot : ¬ (r = c ∧ c = r) := fun h ↦ ne_of_lt hrc h.1
          simp [soEvenRootVec, stdMat_apply, ne_of_lt hrc]
        · intro p _ hp
          have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            lt_asymm hrc (h.2 ▸ h.1 ▸ p.2)
          simp [soEvenRootVec, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · rw [hB0 r]; symm
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : ¬ (r = p.1.1 ∧ r = p.1.2) := fun h ↦ (ne_of_lt p.2) (h.1.symm.trans h.2)
        have hne' : ¬ (r = p.1.2 ∧ r = p.1.1) := fun h ↦ (ne_of_lt p.2) (h.2.symm.trans h.1)
        simp [soEvenRootVec, stdMat_apply, hne, hne']
      · rw [Finset.sum_eq_single ⟨(c, r), hcr⟩]
        · simp [soEvenRootVec, stdMat_apply, Ne.symm (ne_of_lt hcr), hB r c]
        · intro p _ hp
          have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            lt_asymm hcr (h.1.symm ▸ h.2.symm ▸ p.2)
          have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [soEvenRootVec, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [soEvenReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz1 : (∑ p : OffDiag n, (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inl p) : Matrix _ _ K)) (Sum.inr r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz2 : (∑ p : UpperPair n, (Y (Sum.inl p.1.1) (Sum.inr p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inl p)) : Matrix _ _ K))
          (Sum.inr r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz4 : (∑ i : Fin n, (Y (Sum.inl i) (Sum.inl i) •
          matAlgMap R (diagPairCartanVec i : Matrix _ _ K)) (Sum.inr r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [diagPairCartanVec, stdMat_apply]
      rw [hz1, hz2, hz4, zero_add, zero_add, add_zero]
      rcases lt_trichotomy r c with hrc | rfl | hcr
      · rw [Finset.sum_eq_single ⟨(r, c), hrc⟩]
        · simp [soEvenRootVec, stdMat_apply, ne_of_lt hrc]
        · intro p _ hp
          have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            lt_asymm hrc (h.2 ▸ h.1 ▸ p.2)
          simp [soEvenRootVec, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · rw [hC0 r]; symm
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : ¬ (r = p.1.1 ∧ r = p.1.2) := fun h ↦ (ne_of_lt p.2) (h.1.symm.trans h.2)
        have hne' : ¬ (r = p.1.2 ∧ r = p.1.1) := fun h ↦ (ne_of_lt p.2) (h.2.symm.trans h.1)
        simp [soEvenRootVec, stdMat_apply, hne, hne']
      · rw [Finset.sum_eq_single ⟨(c, r), hcr⟩]
        · simp [soEvenRootVec, stdMat_apply, Ne.symm (ne_of_lt hcr), hC r c]
        · intro p _ hp
          have hne1 : ¬ (r = p.1.1 ∧ c = p.1.2) := fun h ↦
            lt_asymm hcr (h.1.symm ▸ h.2.symm ▸ p.2)
          have hne2 : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [soEvenRootVec, stdMat_apply, hne1, hne2]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [soEvenReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hz2 : (∑ p : UpperPair n, (Y (Sum.inl p.1.1) (Sum.inr p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inl p)) : Matrix _ _ K))
          (Sum.inr r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      have hz3 : (∑ p : UpperPair n, (Y (Sum.inr p.1.1) (Sum.inl p.1.2) •
          matAlgMap R (soEvenRootVec (Sum.inr (Sum.inr p)) : Matrix _ _ K))
          (Sum.inr r) (Sum.inr c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soEvenRootVec, stdMat_apply]
      rw [hz2, hz3, add_zero, add_zero]
      by_cases hrc : r = c
      · subst hrc
        have hz1 : (∑ p : OffDiag n, (Y (Sum.inl p.1.1) (Sum.inl p.1.2) •
            matAlgMap R (soEvenRootVec (Sum.inl p) : Matrix _ _ K))
            (Sum.inr r) (Sum.inr r)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [Matrix.smul_apply, matAlgMap_apply, soEvenRootVec, Matrix.sub_apply,
            stdMat_apply, Sum.inr.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_sub, smul_eq_mul]
          split_ifs with h
          · exact (p.2 (h.2.symm.trans h.1)).elim
          · simp
        rw [hz1, zero_add, Finset.sum_eq_single r]
        · simp [diagPairCartanVec, stdMat_apply, hD r r]
        · intro i _ hir; simp [diagPairCartanVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hz4 : (∑ i : Fin n, (Y (Sum.inl i) (Sum.inl i) •
            matAlgMap R (diagPairCartanVec i : Matrix _ _ K)) (Sum.inr r) (Sum.inr c)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [diagPairCartanVec, stdMat_apply, Ne.symm hrc]
          · simp [diagPairCartanVec, stdMat_apply, hri]
        rw [hz4, add_zero, Finset.sum_eq_single ⟨(c, r), Ne.symm hrc⟩]
        · simp [soEvenRootVec, stdMat_apply, hD r c]
        · intro p _ hp
          have hne : ¬ (r = p.1.2 ∧ c = p.1.1) := fun h ↦
            hp (Subtype.ext (Prod.ext h.2.symm h.1.symm))
          simp [soEvenRootVec, stdMat_apply, hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  root_cube_zero a := by rw [soEvenRootVec_sq_zero, zero_mul]
  root_bracket x a := by
    have hH : (∑ i : Fin n, x i • (diagPairCartanVec i : Matrix (SympIdx n) (SympIdx n) K)) =
        Matrix.diagonal (Sum.elim x (-x)) := by
      simpa using sum_smul_diagPairCartanVec (K := K) (R := K) x
    rw [hH]; rcases a with ⟨⟨_, _⟩, _⟩ | (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩)
    · exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [soEvenRootVal])
        (by simp [soEvenRootVal]; ring)
    · exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [soEvenRootVal]; ring)
        (by simp [soEvenRootVal]; ring)
    · exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [soEvenRootVal]; ring)
        (by simp [soEvenRootVal])
  exists_regular := by
    intro _
    obtain ⟨x₀, _, hxne⟩ := exists_regular_tuple K n
    refine ⟨x₀, fun a ↦ ?_⟩
    rcases a with ⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · exact sub_ne_zero.2 (hxne i j hij).1
    · exact fun hsum ↦ (hxne i j (ne_of_lt hij)).2 (eq_neg_of_add_eq_zero_left hsum)
    · exact neg_ne_zero.2 fun hsum ↦ (hxne i j (ne_of_lt hij)).2 (eq_neg_of_add_eq_zero_left hsum)

/-- Coordinate swap involution on `SympIdx n` flipping `Sum.inl i ↔ Sum.inr i` where `ε i = true`. -/
def signSwapPerm {n : ℕ} (ε : Fin n → Bool) : Equiv.Perm (SympIdx n) where
  toFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  invFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  left_inv x := by cases x with | inl i => cases h : ε i <;> simp [h] | inr i => cases h : ε i <;> simp [h]
  right_inv x := by cases x with | inl i => cases h : ε i <;> simp [h] | inr i => cases h : ε i <;> simp [h]

theorem sign_signSwapPerm {n : ℕ} (ε : Fin n → Bool) :
    Equiv.Perm.sign (signSwapPerm ε) = ∏ i : Fin n, boolUnitSign (ε i) := by
  classical
  suffices ∀ s : Finset (Fin n),
      Equiv.Perm.sign (signSwapPerm fun i ↦ if i ∈ s then ε i else false) =
        ∏ i ∈ s, boolUnitSign (ε i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (signSwapPerm fun _ : Fin n ↦ false) = 1 := by ext (i | i) <;> rfl
    simp [h1]
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    cases hεa : ε a with
    | false =>
      have heq : (fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
          fun i : Fin n ↦ if i ∈ s then ε i else false := by
        ext i; by_cases hia : i = a
        · subst hia; simp [has, hεa]
        · simp [hia]
      rw [heq, ih, boolUnitSign_false, one_mul]
    | true =>
      have hfac : (signSwapPerm fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
          Equiv.swap (Sum.inl a) (Sum.inr a) *
            signSwapPerm (fun i : Fin n ↦ if i ∈ s then ε i else false) := by
        ext (i | i)
        · by_cases hia : i = a
          · subst hia; simp [signSwapPerm, has, hεa, Equiv.swap_apply_left]
          · have h1 : (Sum.inl i : SympIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
            have h2' : (Sum.inl i : SympIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
            have h4 : (Sum.inr i : SympIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
            have h5 : (Sum.inr i : SympIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
            by_cases hc : i ∈ s ∧ ε i = true
            · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
            · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2']
        · by_cases hia : i = a
          · subst hia; simp [signSwapPerm, has, hεa, Equiv.swap_apply_right]
          · have h1 : (Sum.inr i : SympIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
            have h2' : (Sum.inr i : SympIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
            have h4 : (Sum.inl i : SympIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
            have h5 : (Sum.inl i : SympIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
            by_cases hc : i ∈ s ∧ ε i = true
            · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
            · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2']
      rw [hfac, map_mul, Equiv.Perm.sign_swap Sum.inl_ne_inr, ih, boolUnitSign_true]

/-- Signed-permutation realization of `w : WeylBC n` inside `Equiv.Perm (SympIdx n)`. -/
def orthoEvenWeylPerm {n : ℕ} (w : WeylBC n) : Equiv.Perm (SympIdx n) :=
  Equiv.Perm.sumCongr w.perm w.perm * signSwapPerm w.sign

theorem sign_orthoEvenWeylPerm {n : ℕ} (w : WeylBC n) :
    Equiv.Perm.sign (orthoEvenWeylPerm w) = totalSignHom n w := by
  rw [orthoEvenWeylPerm, map_mul, Equiv.Perm.sign_sumCongr, Int.units_mul_self, one_mul,
    sign_signSwapPerm]
  rfl

theorem evenOrthoFormMatrix_eq_permMatrix (n : ℕ) (R : Type*) [Ring R] :
    evenOrthoFormMatrix n R = (signSwapPerm (fun _ : Fin n ↦ true)).permMatrix R := by
  ext (i | i) (j | j) <;>
    simp [evenOrthoFormMatrix, signSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Matrix.one_apply]

theorem orthoEvenWeylPerm_preserves_evenOrthoFormMatrix {n : ℕ} (R : Type*) [CommRing R]
    (w : WeylBC n) :
    ((orthoEvenWeylPerm w).permMatrix R)ᵀ * evenOrthoFormMatrix n R *
      (orthoEvenWeylPerm w).permMatrix R = evenOrthoFormMatrix n R := by
  have hcomm :
      orthoEvenWeylPerm w * (signSwapPerm (fun _ : Fin n ↦ true) * (orthoEvenWeylPerm w)⁻¹) =
        signSwapPerm (fun _ : Fin n ↦ true) := by
    have hc : orthoEvenWeylPerm w * signSwapPerm (fun _ : Fin n ↦ true) =
        signSwapPerm (fun _ : Fin n ↦ true) * orthoEvenWeylPerm w := by
      ext (i | i) <;> cases h : w.sign i <;> simp [orthoEvenWeylPerm, signSwapPerm, h]
    rw [← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [transpose_permMatrix_eq_inv, evenOrthoFormMatrix_eq_permMatrix, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul, hcomm]

theorem orthoEvenWeylPerm_conj_diag {n : ℕ} {R : Type*} [CommRing R]
    (w : WeylBC n) (x : Fin n → R) :
    (orthoEvenWeylPerm w).permMatrix R * Matrix.diagonal (Sum.elim x (-x)) *
      ((orthoEvenWeylPerm w)⁻¹).permMatrix R =
      Matrix.diagonal (Sum.elim (fun i ↦ boolRingSign R (w.sign i) * x (w.perm i))
        (-(fun i ↦ boolRingSign R (w.sign i) * x (w.perm i)))) := by
  rw [permMatrix_conj_diag_gen]
  congr 1; ext (i | i) <;> cases h : w.sign i <;>
    simp [orthoEvenWeylPerm, signSwapPerm, h, boolRingSign]

/-- Realization of `w : WeylBC n` inside `O_{2n}(K)`. -/
def weylBCToOEven {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) : OEvenGroup n K :=
  ⟨{ val := (orthoEvenWeylPerm w).permMatrix K
     inv := ((orthoEvenWeylPerm w)⁻¹).permMatrix K
     val_inv := by simp [← Matrix.permMatrix_mul]
     inv_val := by simp [← Matrix.permMatrix_mul] },
    orthoEvenWeylPerm_preserves_evenOrthoFormMatrix K w⟩

/-- Realization of `w ∈ WeylD n` inside `SO_{2n}(K)`. -/
def weylDToSOEven {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) (hw : w ∈ WeylD n) :
    SOEvenGroup n K :=
  ⟨(weylBCToOEven K w).1, (weylBCToOEven K w).2, by
    change ((orthoEvenWeylPerm w).permMatrix K).det = 1
    rw [Matrix.det_permutation, sign_orthoEvenWeylPerm, mem_weylD.1 hw, Units.val_one,
      Int.cast_one]⟩

theorem soEvenBasisData_cartanMat {n : ℕ} {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (x : Fin n → R) :
    (soEvenBasisData n K h2).cartanMat x = Matrix.diagonal (Sum.elim x (-x)) :=
  sum_smul_diagPairCartanVec x

private theorem weylBCToOEven_conj_cartan {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (w : WeylBC n) :
    matAlgMap (MvPolynomial (Fin n) K) ((weylBCToOEven K w : GL (SympIdx n) K) : Matrix _ _ K) *
      (soEvenBasisData n K h2).cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) *
      matAlgMap (MvPolynomial (Fin n) K)
        (↑(weylBCToOEven K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K) =
      (soEvenBasisData n K h2).cartanMat (fun i ↦
        MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)) := by
  rw [soEvenBasisData_cartanMat, soEvenBasisData_cartanMat]
  have hmap (τ : Equiv.Perm (SympIdx n)) :
      matAlgMap (MvPolynomial (Fin n) K) (τ.permMatrix K) =
        τ.permMatrix (MvPolynomial (Fin n) K) := by
    ext r c
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  change matAlgMap (MvPolynomial (Fin n) K) ((orthoEvenWeylPerm w).permMatrix K) *
    Matrix.diagonal (Sum.elim MvPolynomial.X (-MvPolynomial.X)) *
    matAlgMap (MvPolynomial (Fin n) K) (((orthoEvenWeylPerm w)⁻¹).permMatrix K) = _
  rw [hmap, hmap, orthoEvenWeylPerm_conj_diag]
  have hs (i : Fin n) : boolRingSign (MvPolynomial (Fin n) K) (w.sign i) =
      MvPolynomial.C (boolRingSign K (w.sign i)) := by
    cases w.sign i <;> simp [boolRingSign]
  simp_rw [hs]

/-- Intrinsic Chevalley restriction `OEvenLieInvariants n K →ₐ[K] WeylBCInvariants n K` for `O_{2n}(K)`. -/
noncomputable def oEvenChevalleyRestrict (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    OEvenLieInvariants n K →ₐ[K] WeylBCInvariants n K :=
  (((soEvenBasisData n K h2).restrictCartan.comp
    (Subalgebra.val (OEvenLieInvariants n K))).codRestrict
    (WeylBCInvariants n K)) fun f w ↦ by
    have heq := (soEvenBasisData n K h2).restrictCartan_formLieConjAlgHom
      (weylBCToOEven K w).2 w (weylBCToOEven_conj_cartan h2 w) f.1
    have hfix : formLieConjAlgHom (weylBCToOEven K w).1 (weylBCToOEven K w).2 f.1 = f.1 :=
      f.2 (weylBCToOEven K w).1 (weylBCToOEven K w).2
    exact heq.symm.trans (congrArg (soEvenBasisData n K h2).restrictCartan hfix)

/-- Intrinsic Chevalley restriction `SOEvenLieInvariants n K →ₐ[K] WeylDInvariants n K` for `SO_{2n}(K)`. -/
noncomputable def soEvenChevalleyRestrict (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    SOEvenLieInvariants n K →ₐ[K] WeylDInvariants n K :=
  (((soEvenBasisData n K h2).restrictCartan.comp
    (Subalgebra.val (SOEvenLieInvariants n K))).codRestrict
    (WeylDInvariants n K)) fun f w hw ↦ by
    have heq := (soEvenBasisData n K h2).restrictCartan_formLieConjAlgHom
      (weylDToSOEven K w hw).2.1 w (weylBCToOEven_conj_cartan h2 w) f.1
    have hfix : formLieConjAlgHom (weylDToSOEven K w hw).1 (weylDToSOEven K w hw).2.1 f.1 = f.1 :=
      f.2 (weylDToSOEven K w hw).1 (weylDToSOEven K w hw).2
    exact heq.symm.trans (congrArg (soEvenBasisData n K h2).restrictCartan hfix)

/-- **All-degree Chevalley restriction injectivity for split `SO_{2n}(K)` on `so_{2n}(K)`**:
over any infinite field `K` with `(2 : K) ≠ 0`, `soEvenChevalleyRestrict n K h2` is injective
in all degrees. -/
theorem soEvenChevalleyRestrict_injective (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    Function.Injective (soEvenChevalleyRestrict n K h2) := by
  refine (injective_iff_map_eq_zero (soEvenChevalleyRestrict n K h2)).2 fun f hf ↦ ?_
  have h0 : (soEvenBasisData n K h2).restrictCartan f.1 = 0 := congrArg Subtype.val hf
  exact (soEvenBasisData n K h2).eq_zero_of_mem_invariants_of_restrict_eq_zero (SOEvenGroup n K)
    (fun _ hg ↦ hg.1)
    (fun a t ↦ ⟨(soEvenBasisData n K h2).rootUnipGL_preserves_S a t,
      (soEvenBasisData n K h2).det_rootUnipGL a t⟩) h0

/-- **All-degree Chevalley restriction injectivity for full `O_{2n}(K)` on `so_{2n}(K)`**:
over any infinite field `K` with `(2 : K) ≠ 0`, `oEvenChevalleyRestrict n K h2` is injective
in all degrees. -/
theorem oEvenChevalleyRestrict_injective (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    Function.Injective (oEvenChevalleyRestrict n K h2) := by
  refine (injective_iff_map_eq_zero (oEvenChevalleyRestrict n K h2)).2 fun f hf ↦ ?_
  have h0 : (soEvenBasisData n K h2).restrictCartan f.1 = 0 := congrArg Subtype.val hf
  exact (soEvenBasisData n K h2).eq_zero_of_mem_invariants_of_restrict_eq_zero (OEvenGroup n K)
    (fun _ hg ↦ hg) (fun a t ↦ (soEvenBasisData n K h2).rootUnipGL_preserves_S a t) h0

/-- **All-degree Chevalley restriction surjectivity for `O_{2n}(K)` on `so_{2n}(K)`**. -/
theorem oEvenChevalleyRestrict_surjective (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (oEvenChevalleyRestrict n K h2) := by
  intro y
  obtain ⟨f, hf⟩ := (soEvenBasisData n K h2).exists_invariant_restrictCartan_eq_of_charpoly
    (OEvenGroup n K) (fun _ hg ↦ hg) (fun k ↦ 2 * n - 2 * k)
    (fun hk ↦ by
      rw [soEvenBasisData_cartanMat]
      exact charpoly_diagonal_sum_elim_neg_coeff_even hk) y
  exact ⟨f, Subtype.ext hf⟩

/-- **Full all-degree Chevalley `AlgEquiv` for `O_{2n}(K)` on `so_{2n}(K)`** onto
`W(B_n)`-invariants over any infinite field `K` with `(2 : K) ≠ 0`. -/
noncomputable def oEvenChevalleyAlgEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    OEvenLieInvariants n K ≃ₐ[K] WeylBCInvariants n K :=
  AlgEquiv.ofBijective (oEvenChevalleyRestrict n K h2)
    ⟨oEvenChevalleyRestrict_injective n K h2, oEvenChevalleyRestrict_surjective n K h2⟩

/-- **Free polynomial isomorphism `K[so_{2n}]^{O_{2n}(K)} ≃ₐ[K] K[X_0, …, X_{n-1}]`**. -/
noncomputable def oEvenChevalleyFreePolyEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    OEvenLieInvariants n K ≃ₐ[K] MvPolynomial (Fin n) K :=
  (oEvenChevalleyAlgEquiv n K h2).trans (weylBCFreePolyEquiv n K h2).symm

/-- **Full all-degree Chevalley `AlgEquiv` for `SO_{2n}(K)` on `so_{2n}(K)`** combining
`soEvenChevalleyRestrict_injective` with all-degree surjectivity onto `WeylDInvariants n K`. -/
noncomputable def soEvenChevalleyAlgEquivOfSurjective (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) (hsurj : Function.Surjective (soEvenChevalleyRestrict n K h2)) :
    SOEvenLieInvariants n K ≃ₐ[K] WeylDInvariants n K :=
  AlgEquiv.ofBijective (soEvenChevalleyRestrict n K h2)
    ⟨soEvenChevalleyRestrict_injective n K h2, hsurj⟩

end EvenOrthogonalChevalley

/-! ### Part 5: All-degree Chevalley injectivity and full `AlgEquiv` for split `so_{2n+1}(K)` -/

section OddOrthogonalChevalley

/-- Index type `(Fin n ⊕ Fin n) ⊕ Unit` for the `(2n + 1)`-dimensional split odd orthogonal module. -/
abbrev OddOrthoIdx (n : ℕ) : Type :=
  SympIdx n ⊕ Unit

/-- Split odd orthogonal symmetric form matrix `S_odd = diag(S_even, 1)` on `OddOrthoIdx n`. -/
def oddOrthoFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R :=
  Matrix.fromBlocks (evenOrthoFormMatrix n R) 0 0 1

@[simp]
theorem matAlgMap_oddOrthoFormMatrix {n : ℕ} {K : Type*} (R : Type*)
    [CommRing K] [CommRing R] [Algebra K R] :
    matAlgMap R (oddOrthoFormMatrix n K) = oddOrthoFormMatrix n R := by
  ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
    simp [oddOrthoFormMatrix, evenOrthoFormMatrix, Matrix.one_apply, apply_ite (algebraMap K R)]

/-- Top-left block embedding `Matrix (SympIdx n) (SympIdx n) R → Matrix (OddOrthoIdx n) (OddOrthoIdx n) R`. -/
def liftOdd {n : ℕ} {R : Type*} [Zero R] (M : Matrix (SympIdx n) (SympIdx n) R) :
    Matrix (OddOrthoIdx n) (OddOrthoIdx n) R :=
  Matrix.fromBlocks M 0 0 0

theorem liftOdd_mul {n : ℕ} {R : Type*} [Semiring R]
    (M N : Matrix (SympIdx n) (SympIdx n) R) :
    liftOdd M * liftOdd N = liftOdd (M * N) := by
  simp [liftOdd, Matrix.fromBlocks_multiply]

theorem liftOdd_transpose {n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (SympIdx n) (SympIdx n) R) :
    (liftOdd M)ᵀ = liftOdd Mᵀ := by
  simp [liftOdd, Matrix.fromBlocks_transpose]

@[simp]
theorem liftOdd_zero {n : ℕ} {R : Type*} [Zero R] :
    liftOdd (0 : Matrix (SympIdx n) (SympIdx n) R) = 0 := by
  ext (_ | _) (_ | _) <;> rfl

theorem liftOdd_sub {n : ℕ} {R : Type*} [Ring R]
    (M N : Matrix (SympIdx n) (SympIdx n) R) :
    liftOdd (M - N) = liftOdd M - liftOdd N := by
  ext (_ | _) (_ | _) <;> simp [liftOdd]

theorem liftOdd_smul {n : ℕ} {R : Type*} [Ring R] (c : R)
    (M : Matrix (SympIdx n) (SympIdx n) R) :
    liftOdd (c • M) = c • liftOdd M := by
  ext (_ | _) (_ | _) <;> simp [liftOdd]

theorem liftOdd_sum {n : ℕ} {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Matrix (SympIdx n) (SympIdx n) R) :
    liftOdd (∑ i ∈ s, f i) = ∑ i ∈ s, liftOdd (f i) := by
  ext (r | ⟨⟩) (c | ⟨⟩) <;> simp [liftOdd, Matrix.sum_apply]

theorem oddOrthoForm_liftOdd {n : ℕ} {R : Type*} [Ring R]
    (M : Matrix (SympIdx n) (SympIdx n) R) :
    oddOrthoFormMatrix n R * liftOdd M + (liftOdd M)ᵀ * oddOrthoFormMatrix n R =
      liftOdd (evenOrthoFormMatrix n R * M + Mᵀ * evenOrthoFormMatrix n R) := by
  simp [oddOrthoFormMatrix, liftOdd, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]

/-- Split special odd orthogonal group `SO_{2n+1}(K) ≤ GL (OddOrthoIdx n) K`. -/
abbrev SOOddGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (OddOrthoIdx n) K) :=
  FormSpecialIsometryGroup (oddOrthoFormMatrix n K)

/-- Intrinsic affine coordinate ring `K[so_{2n+1}]`. -/
abbrev SOOddLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  FormLieCoordRing (oddOrthoFormMatrix n K)

/-- `SO_{2n+1}(K)`-invariant `K`-subalgebra `K[so_{2n+1}]^{SO_{2n+1}(K)}`. -/
noncomputable abbrev SOOddLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOOddLieCoordRing n K) :=
  FormLieInvariants (oddOrthoFormMatrix n K) (SOOddGroup n K) fun _ hg ↦ hg.1

/-- Root index type of `so_{2n+1}`: `2n(n - 1)` long roots from `so_{2n}` plus `2n` short roots. -/
abbrev SOOddRootIdx (n : ℕ) : Type :=
  SOEvenRootIdx n ⊕ (Fin n ⊕ Fin n)

/-- Root basis vectors of `so_{2n+1}(K)`: long roots satisfy `E^2 = 0`; short roots satisfy `E^3 = 0`. -/
def soOddRootVec {n : ℕ} {K : Type*} [Ring K] :
    SOOddRootIdx n → Matrix (OddOrthoIdx n) (OddOrthoIdx n) K
  | Sum.inl a₀ => liftOdd (soEvenRootVec a₀)
  | Sum.inr (Sum.inl i) =>
      stdMat (Sum.inl (Sum.inl i)) (Sum.inr ()) - stdMat (Sum.inr ()) (Sum.inl (Sum.inr i))
  | Sum.inr (Sum.inr i) =>
      stdMat (Sum.inl (Sum.inr i)) (Sum.inr ()) - stdMat (Sum.inr ()) (Sum.inl (Sum.inl i))

/-- Cartan basis vectors of `so_{2n+1}(K)` lifted from `so_{2n}(K)`. -/
def soOddCartanVec {n : ℕ} {K : Type*} [Ring K] (i : Fin n) :
    Matrix (OddOrthoIdx n) (OddOrthoIdx n) K :=
  liftOdd (diagPairCartanVec i)

/-- Entry coordinate positions reading the `SOOddRootIdx n ⊕ Fin n` basis of `so_{2n+1}`. -/
def soOddReadIdx {n : ℕ} : SOOddRootIdx n ⊕ Fin n → OddOrthoIdx n × OddOrthoIdx n
  | Sum.inl (Sum.inl a₀) =>
      (Sum.inl (soEvenReadIdx (Sum.inl a₀)).1, Sum.inl (soEvenReadIdx (Sum.inl a₀)).2)
  | Sum.inl (Sum.inr (Sum.inl i)) => (Sum.inl (Sum.inl i), Sum.inr ())
  | Sum.inl (Sum.inr (Sum.inr i)) => (Sum.inl (Sum.inr i), Sum.inr ())
  | Sum.inr i => (Sum.inl (Sum.inl i), Sum.inl (Sum.inl i))

/-- Root functional values of `so_{2n+1}` on diagonal Cartan coordinates `x : Fin n → K`. -/
def soOddRootVal {n : ℕ} {K : Type*} [Ring K] (x : Fin n → K) : SOOddRootIdx n → K
  | Sum.inl a₀ => soEvenRootVal x a₀
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr i) => -x i

@[simp]
theorem oddOrthoFormMatrix_mul_inl_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (i : Fin n) (c : OddOrthoIdx n) :
    (oddOrthoFormMatrix n R * Y) (Sum.inl (Sum.inl i)) c = Y (Sum.inl (Sum.inr i)) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [oddOrthoFormMatrix, evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem oddOrthoFormMatrix_mul_inl_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (i : Fin n) (c : OddOrthoIdx n) :
    (oddOrthoFormMatrix n R * Y) (Sum.inl (Sum.inr i)) c = Y (Sum.inl (Sum.inl i)) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [oddOrthoFormMatrix, evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem oddOrthoFormMatrix_mul_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (u : Unit) (c : OddOrthoIdx n) :
    (oddOrthoFormMatrix n R * Y) (Sum.inr u) c = Y (Sum.inr u) c := by
  cases u; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [oddOrthoFormMatrix]

@[simp]
theorem mul_oddOrthoFormMatrix_inl_inl {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (r : OddOrthoIdx n) (j : Fin n) :
    (Y * oddOrthoFormMatrix n R) r (Sum.inl (Sum.inl j)) = Y r (Sum.inl (Sum.inr j)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [oddOrthoFormMatrix, evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_oddOrthoFormMatrix_inl_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (r : OddOrthoIdx n) (j : Fin n) :
    (Y * oddOrthoFormMatrix n R) r (Sum.inl (Sum.inr j)) = Y r (Sum.inl (Sum.inl j)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [oddOrthoFormMatrix, evenOrthoFormMatrix, Matrix.one_apply]

@[simp]
theorem mul_oddOrthoFormMatrix_inr {n : ℕ} {R : Type*} [Ring R]
    (Y : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) (r : OddOrthoIdx n) (u : Unit) :
    (Y * oddOrthoFormMatrix n R) r (Sum.inr u) = Y r (Sum.inr u) := by
  cases u; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [oddOrthoFormMatrix]

theorem sum_smul_soOddCartanVec {n : ℕ} {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (x : Fin n → R) :
    (∑ i : Fin n, x i • matAlgMap R (soOddCartanVec i : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)) =
      Matrix.diagonal (Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)) := by
  have hlift (i : Fin n) :
      matAlgMap R (soOddCartanVec i : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) =
        liftOdd (matAlgMap R (diagPairCartanVec i : Matrix (SympIdx n) (SympIdx n) K)) := by
    ext (_ | _) (_ | _) <;> simp [soOddCartanVec, liftOdd]
  simp_rw [hlift, ← liftOdd_smul, ← liftOdd_sum, sum_smul_diagPairCartanVec]
  ext ((r | r) | ⟨⟩) ((c | c) | ⟨⟩) <;> simp [liftOdd, Matrix.diagonal_apply]

/-- Complete root-and-Cartan basis package for `so_{2n+1}(K)` (`(2 : K) ≠ 0`). -/
noncomputable def soOddBasisData (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ClassicalLieBasisData (OddOrthoIdx n) (SOOddRootIdx n) n K where
  S := oddOrthoFormMatrix n K
  two_ne_zero := h2
  E := soOddRootVec
  H := soOddCartanVec
  readIdx := soOddReadIdx
  rootVal := soOddRootVal
  basis_mem b := by
    have hD0 := (soEvenBasisData n K h2).basis_mem
    have hSl1 {i : Fin n} {c : OddOrthoIdx n} :
        oddOrthoFormMatrix n K * stdMat (Sum.inl (Sum.inl i)) c =
          stdMat (Sum.inl (Sum.inr i)) c := by
      ext ((r | r) | ⟨⟩) k <;> simp [stdMat_apply]
    have hSl2 {i : Fin n} {c : OddOrthoIdx n} :
        oddOrthoFormMatrix n K * stdMat (Sum.inl (Sum.inr i)) c =
          stdMat (Sum.inl (Sum.inl i)) c := by
      ext ((r | r) | ⟨⟩) k <;> simp [stdMat_apply]
    have hSr {c : OddOrthoIdx n} :
        oddOrthoFormMatrix n K * stdMat (Sum.inr ()) c = stdMat (Sum.inr ()) c := by
      ext ((r | r) | ⟨⟩) k <;> simp [stdMat_apply]
    have hlS1 {r : OddOrthoIdx n} {j : Fin n} :
        stdMat r (Sum.inl (Sum.inl j)) * oddOrthoFormMatrix n K =
          stdMat r (Sum.inl (Sum.inr j)) := by
      ext k ((c | c) | ⟨⟩) <;> simp [stdMat_apply]
    have hlS2 {r : OddOrthoIdx n} {j : Fin n} :
        stdMat r (Sum.inl (Sum.inr j)) * oddOrthoFormMatrix n K =
          stdMat r (Sum.inl (Sum.inl j)) := by
      ext k ((c | c) | ⟨⟩) <;> simp [stdMat_apply]
    have hrS {r : OddOrthoIdx n} :
        stdMat r (Sum.inr ()) * oddOrthoFormMatrix n K = stdMat r (Sum.inr ()) := by
      ext k ((c | c) | ⟨⟩) <;> simp [stdMat_apply]
    rcases b with (a₀ | (i | i)) | i
    · dsimp only [Sum.elim_inl, soOddRootVec]
      rw [oddOrthoForm_liftOdd]
      have ha₀ := hD0 (Sum.inl a₀)
      dsimp only [soEvenBasisData, Sum.elim_inl] at ha₀
      rw [ha₀, liftOdd_zero]
    · simp only [Sum.elim_inl, soOddRootVec, mul_sub, Matrix.transpose_sub, sub_mul,
        stdMat_transpose, hSl1, hSr, hlS1, hrS]; abel
    · simp only [Sum.elim_inl, soOddRootVec, mul_sub, Matrix.transpose_sub, sub_mul,
        stdMat_transpose, hSl2, hSr, hlS2, hrS]; abel
    · dsimp only [Sum.elim_inr, soOddCartanVec]
      rw [oddOrthoForm_liftOdd]
      have hi := hD0 (Sum.inr i)
      dsimp only [soEvenBasisData, Sum.elim_inr] at hi
      rw [hi, liftOdd_zero]
  basis_readIdx b b' := by
    have hD0 := (soEvenBasisData n K h2).basis_readIdx
    rcases b with (a₀ | (i | i)) | i <;> rcases b' with (a₀' | (i' | i')) | i'
    · have h := hD0 (Sum.inl a₀) (Sum.inl a₀')
      simpa [soEvenBasisData, soOddRootVec, soOddReadIdx, soEvenReadIdx, liftOdd] using h
    · simp [soOddRootVec, soOddReadIdx, liftOdd]
    · simp [soOddRootVec, soOddReadIdx, liftOdd]
    · have h := hD0 (Sum.inl a₀) (Sum.inr i')
      simpa [soEvenBasisData, soOddRootVec, soOddReadIdx, soEvenReadIdx, liftOdd] using h
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply, eq_comm]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply, eq_comm]
    · simp [soOddRootVec, soOddReadIdx, stdMat_apply]
    · have h := hD0 (Sum.inr i) (Sum.inl a₀')
      simpa [soEvenBasisData, soOddCartanVec, soOddReadIdx, soEvenReadIdx, liftOdd] using h
    · simp [soOddCartanVec, soOddReadIdx, liftOdd]
    · simp [soOddCartanVec, soOddReadIdx, liftOdd]
    · have h := hD0 (Sum.inr i) (Sum.inr i')
      simpa [soEvenBasisData, soOddCartanVec, soOddReadIdx, soEvenReadIdx, liftOdd] using h
  eq_sum_basis {R} _ _ Y hY := by
    rw [matAlgMap_oddOrthoFormMatrix] at hY
    let Y₀ : Matrix (SympIdx n) (SympIdx n) R := fun r c ↦ Y (Sum.inl r) (Sum.inl c)
    have hY₀ : matAlgMap R (evenOrthoFormMatrix n K) * Y₀ +
        Y₀ᵀ * matAlgMap R (evenOrthoFormMatrix n K) = 0 := by
      rw [matAlgMap_evenOrthoFormMatrix]
      ext (r | r) (c | c)
      · have h := congrFun₂ hY (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inl c))
        simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inl, mul_evenOrthoFormMatrix_inl,
          Matrix.transpose_apply, Matrix.zero_apply]
        simpa [Y₀] using h
      · have h := congrFun₂ hY (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inr c))
        simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inl, mul_evenOrthoFormMatrix_inr,
          Matrix.transpose_apply, Matrix.zero_apply]
        simpa [Y₀] using h
      · have h := congrFun₂ hY (Sum.inl (Sum.inr r)) (Sum.inl (Sum.inl c))
        simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inr, mul_evenOrthoFormMatrix_inl,
          Matrix.transpose_apply, Matrix.zero_apply]
        simpa [Y₀] using h
      · have h := congrFun₂ hY (Sum.inl (Sum.inr r)) (Sum.inl (Sum.inr c))
        simp only [Matrix.add_apply, evenOrthoFormMatrix_mul_inr, mul_evenOrthoFormMatrix_inr,
          Matrix.transpose_apply, Matrix.zero_apply]
        simpa [Y₀] using h
    have hexp₀ := (soEvenBasisData n K h2).eq_sum_basis Y₀ hY₀
    have hu1 (i : Fin n) : Y (Sum.inr ()) (Sum.inl (Sum.inl i)) =
        -Y (Sum.inl (Sum.inr i)) (Sum.inr ()) := by
      have h := congrFun₂ hY (Sum.inl (Sum.inl i)) (Sum.inr ())
      simp only [Matrix.add_apply, oddOrthoFormMatrix_mul_inl_inl, mul_oddOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_right h
    have hu2 (i : Fin n) : Y (Sum.inr ()) (Sum.inl (Sum.inr i)) =
        -Y (Sum.inl (Sum.inl i)) (Sum.inr ()) := by
      have h := congrFun₂ hY (Sum.inl (Sum.inr i)) (Sum.inr ())
      simp only [Matrix.add_apply, oddOrthoFormMatrix_mul_inl_inr, mul_oddOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_right h
    have hu0 : Y (Sum.inr ()) (Sum.inr ()) = 0 := by
      have h := congrFun₂ hY (Sum.inr ()) (Sum.inr ())
      simp only [Matrix.add_apply, oddOrthoFormMatrix_mul_inr, mul_oddOrthoFormMatrix_inr,
        Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_zero_of_add_self_eq_zero h2 h
    ext (r | u) (c | v)
    · rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type (α₁ := Fin n) (α₂ := Fin n)]
      have hshort1 : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inl i)) (Sum.inr ()) •
            matAlgMap R (soOddRootVec (Sum.inr (Sum.inl i)) : Matrix _ _ K))
            (Sum.inl r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
      have hshort2 : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inr i)) (Sum.inr ()) •
            matAlgMap R (soOddRootVec (Sum.inr (Sum.inr i)) : Matrix _ _ K))
            (Sum.inl r) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
      dsimp only [soOddReadIdx, Sum.elim_inl, Sum.elim_inr]
      rw [hshort1, hshort2, add_zero, add_zero]
      have hrc := congrFun₂ hexp₀ r c
      rw [Matrix.sum_apply, Fintype.sum_sum_type] at hrc
      simpa [soEvenBasisData, Y₀, soOddRootVec, soOddCartanVec, soEvenReadIdx, liftOdd] using hrc
    · cases v
      rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type (α₁ := Fin n) (α₂ := Fin n)]
      dsimp only [soOddReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hlong : (∑ a₀ : SOEvenRootIdx n,
          (Y (Sum.inl (soEvenReadIdx (Sum.inl a₀)).1) (Sum.inl (soEvenReadIdx (Sum.inl a₀)).2) •
            matAlgMap R (soOddRootVec (Sum.inl a₀) : Matrix _ _ K))
            (Sum.inl r) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, liftOdd]
      have hcart : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i)) •
            matAlgMap R (soOddCartanVec i : Matrix _ _ K))
            (Sum.inl r) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddCartanVec, liftOdd]
      rw [hlong, hcart, zero_add, add_zero]
      rcases r with r | r
      · have hz : (∑ i : Fin n,
            (Y (Sum.inl (Sum.inr i)) (Sum.inr ()) •
              matAlgMap R (soOddRootVec (Sum.inr (Sum.inr i)) : Matrix _ _ K))
              (Sum.inl (Sum.inl r)) (Sum.inr ())) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
        rw [hz, add_zero, Finset.sum_eq_single r]
        · simp [soOddRootVec, stdMat_apply]
        · intro i _ hir; simp [soOddRootVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      · have hz : (∑ i : Fin n,
            (Y (Sum.inl (Sum.inl i)) (Sum.inr ()) •
              matAlgMap R (soOddRootVec (Sum.inr (Sum.inl i)) : Matrix _ _ K))
              (Sum.inl (Sum.inr r)) (Sum.inr ())) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
        rw [hz, zero_add, Finset.sum_eq_single r]
        · simp [soOddRootVec, stdMat_apply]
        · intro i _ hir; simp [soOddRootVec, stdMat_apply, Ne.symm hir]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
    · cases u
      rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type (α₁ := Fin n) (α₂ := Fin n)]
      dsimp only [soOddReadIdx, Sum.elim_inl, Sum.elim_inr]
      have hlong : (∑ a₀ : SOEvenRootIdx n,
          (Y (Sum.inl (soEvenReadIdx (Sum.inl a₀)).1) (Sum.inl (soEvenReadIdx (Sum.inl a₀)).2) •
            matAlgMap R (soOddRootVec (Sum.inl a₀) : Matrix _ _ K))
            (Sum.inr ()) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, liftOdd]
      have hcart : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i)) •
            matAlgMap R (soOddCartanVec i : Matrix _ _ K))
            (Sum.inr ()) (Sum.inl c)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddCartanVec, liftOdd]
      rw [hlong, hcart, zero_add, add_zero]
      rcases c with c | c
      · have hz : (∑ i : Fin n,
            (Y (Sum.inl (Sum.inl i)) (Sum.inr ()) •
              matAlgMap R (soOddRootVec (Sum.inr (Sum.inl i)) : Matrix _ _ K))
              (Sum.inr ()) (Sum.inl (Sum.inl c))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
        rw [hz, zero_add, Finset.sum_eq_single c]
        · simp [soOddRootVec, stdMat_apply, hu1 c]
        · intro i _ hic; simp [soOddRootVec, stdMat_apply, Ne.symm hic]
        · intro hnot; exact (hnot (Finset.mem_univ c)).elim
      · have hz : (∑ i : Fin n,
            (Y (Sum.inl (Sum.inr i)) (Sum.inr ()) •
              matAlgMap R (soOddRootVec (Sum.inr (Sum.inr i)) : Matrix _ _ K))
              (Sum.inr ()) (Sum.inl (Sum.inr c))) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
        rw [hz, add_zero, Finset.sum_eq_single c]
        · simp [soOddRootVec, stdMat_apply, hu2 c]
        · intro i _ hic; simp [soOddRootVec, stdMat_apply, Ne.symm hic]
        · intro hnot; exact (hnot (Finset.mem_univ c)).elim
    · cases u; cases v
      rw [hu0, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type (α₁ := Fin n) (α₂ := Fin n)]
      dsimp only [soOddReadIdx, Sum.elim_inl, Sum.elim_inr]
      have h1 : (∑ a₀ : SOEvenRootIdx n,
          (Y (Sum.inl (soEvenReadIdx (Sum.inl a₀)).1) (Sum.inl (soEvenReadIdx (Sum.inl a₀)).2) •
            matAlgMap R (soOddRootVec (Sum.inl a₀) : Matrix _ _ K))
            (Sum.inr ()) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, liftOdd]
      have h2' : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inl i)) (Sum.inr ()) •
            matAlgMap R (soOddRootVec (Sum.inr (Sum.inl i)) : Matrix _ _ K))
            (Sum.inr ()) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
      have h3 : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inr i)) (Sum.inr ()) •
            matAlgMap R (soOddRootVec (Sum.inr (Sum.inr i)) : Matrix _ _ K))
            (Sum.inr ()) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddRootVec, stdMat_apply]
      have h4 : (∑ i : Fin n,
          (Y (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i)) •
            matAlgMap R (soOddCartanVec i : Matrix _ _ K))
            (Sum.inr ()) (Sum.inr ())) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [soOddCartanVec, liftOdd]
      rw [h1, h2', h3, h4]; simp
  root_cube_zero a := by
    rcases a with a₀ | (i | i)
    · dsimp only [soOddRootVec]
      rw [liftOdd_mul, liftOdd_mul, soEvenRootVec_sq_zero, zero_mul, liftOdd_zero]
    · dsimp only [soOddRootVec]
      have hsq :
          ((stdMat (Sum.inl (Sum.inl i)) (Sum.inr ()) -
              stdMat (Sum.inr ()) (Sum.inl (Sum.inr i))) :
            Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) *
            (stdMat (Sum.inl (Sum.inl i)) (Sum.inr ()) -
              stdMat (Sum.inr ()) (Sum.inl (Sum.inr i))) =
            -stdMat (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i)) := by
        simp [sub_mul, mul_sub, stdMat_mul]
      rw [hsq]
      simp [mul_sub, stdMat_mul]
    · dsimp only [soOddRootVec]
      have hsq :
          ((stdMat (Sum.inl (Sum.inr i)) (Sum.inr ()) -
              stdMat (Sum.inr ()) (Sum.inl (Sum.inl i))) :
            Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) *
            (stdMat (Sum.inl (Sum.inr i)) (Sum.inr ()) -
              stdMat (Sum.inr ()) (Sum.inl (Sum.inl i))) =
            -stdMat (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl i)) := by
        simp [sub_mul, mul_sub, stdMat_mul]
      rw [hsq]
      simp [mul_sub, stdMat_mul]
  root_bracket x a := by
    rcases a with a₀ | (i | i)
    · dsimp only [soOddRootVec, soOddRootVal, soOddCartanVec]
      simp_rw [← liftOdd_smul, ← liftOdd_sum, liftOdd_mul, ← liftOdd_sub]
      have ha₀ := (soEvenBasisData n K h2).root_bracket x a₀
      dsimp only [soEvenBasisData] at ha₀; rw [ha₀, liftOdd_smul]
    · have hH : (∑ j : Fin n, x j • (soOddCartanVec j : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)) =
          Matrix.diagonal (Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)) := by
        simpa using sum_smul_soOddCartanVec (K := K) (R := K) x
      rw [hH]; exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [soOddRootVal])
        (by simp [soOddRootVal])
    · have hH : (∑ j : Fin n, x j • (soOddCartanVec j : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)) =
          Matrix.diagonal (Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)) := by
        simpa using sum_smul_soOddCartanVec (K := K) (R := K) x
      rw [hH]; exact stdMat_sub_comm_diagonal _ _ _ _ _ _ (by simp [soOddRootVal])
        (by simp [soOddRootVal])
  exists_regular := by
    intro _
    obtain ⟨x₀, hx0, hxne⟩ := exists_regular_tuple K n
    refine ⟨x₀, fun a ↦ ?_⟩
    rcases a with (⟨⟨i, j⟩, hij⟩ | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)) | (i | i)
    · exact sub_ne_zero.2 (hxne i j hij).1
    · exact fun hsum ↦ (hxne i j (ne_of_lt hij)).2 (eq_neg_of_add_eq_zero_left hsum)
    · exact neg_ne_zero.2 fun hsum ↦ (hxne i j (ne_of_lt hij)).2 (eq_neg_of_add_eq_zero_left hsum)
    · exact hx0 i
    · exact neg_ne_zero.2 (hx0 i)

/-- Determinant-`1` realization of `w : WeylBC n` inside `SO_{2n+1}(K)`. -/
def weylBCToSOOdd {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) : SOOddGroup n K :=
  let s : K := ((totalSignHom n w : ℤ) : K)
  have hs2 : s * s = 1 := by
    dsimp only [s]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let U : Matrix Unit Unit K := Matrix.diagonal fun _ ↦ s
  have hU2 : U * U = 1 := by ext ⟨⟩ ⟨⟩; simp [U, hs2]
  ⟨{ val := Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U
     inv := Matrix.fromBlocks (((orthoEvenWeylPerm w)⁻¹).permMatrix K) 0 0 U
     val_inv := by
       simp [Matrix.fromBlocks_multiply, ← Matrix.permMatrix_mul, hU2, ← Matrix.fromBlocks_one]
     inv_val := by
       simp [Matrix.fromBlocks_multiply, ← Matrix.permMatrix_mul, hU2, ← Matrix.fromBlocks_one] },
    by
      have hUt : Uᵀ = U := by simp [U]
      refine ⟨?_, ?_⟩
      · change (Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U)ᵀ *
          oddOrthoFormMatrix n K *
          Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U = oddOrthoFormMatrix n K
        rw [oddOrthoFormMatrix, Matrix.fromBlocks_transpose, transpose_permMatrix_eq_inv, hUt,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        have horth := orthoEvenWeylPerm_preserves_evenOrthoFormMatrix K w
        rw [transpose_permMatrix_eq_inv] at horth
        simp [horth, hU2]
      · change (Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U).det = 1
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_permutation, sign_orthoEvenWeylPerm]
        have hUdet : U.det = s := by simp [U]
        rw [hUdet]; exact hs2⟩

theorem soOddBasisData_cartanMat {n : ℕ} {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (h2 : (2 : K) ≠ 0) (x : Fin n → R) :
    (soOddBasisData n K h2).cartanMat x =
      Matrix.diagonal (Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)) :=
  sum_smul_soOddCartanVec x

private theorem weylBCToSOOdd_conj_cartan {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (w : WeylBC n) :
    matAlgMap (MvPolynomial (Fin n) K)
        ((weylBCToSOOdd K w : GL (OddOrthoIdx n) K) : Matrix _ _ K) *
      (soOddBasisData n K h2).cartanMat (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) *
      matAlgMap (MvPolynomial (Fin n) K)
        (↑(weylBCToSOOdd K w : GL (OddOrthoIdx n) K)⁻¹ : Matrix _ _ K) =
      (soOddBasisData n K h2).cartanMat (fun i ↦
        MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)) := by
  let P := MvPolynomial (Fin n) K
  let sP : P := ((totalSignHom n w : ℤ) : P)
  let UP : Matrix Unit Unit P := Matrix.diagonal fun _ ↦ sP
  rw [soOddBasisData_cartanMat, soOddBasisData_cartanMat]
  have hblk (y : Fin n → P) :
      Matrix.diagonal (Sum.elim (Sum.elim y (-y)) (fun _ : Unit ↦ (0 : P))) =
        Matrix.fromBlocks (Matrix.diagonal (Sum.elim y (-y))) 0 0 0 := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [Matrix.diagonal_apply]
  have hval : matAlgMap P ((weylBCToSOOdd K w : GL (OddOrthoIdx n) K) : Matrix _ _ K) =
      Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix P) 0 0 UP := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
      simp [weylBCToSOOdd, UP, sP, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        apply_ite (algebraMap K P)]
  have hinv : matAlgMap P (↑(weylBCToSOOdd K w : GL (OddOrthoIdx n) K)⁻¹ : Matrix _ _ K) =
      Matrix.fromBlocks (((orthoEvenWeylPerm w)⁻¹).permMatrix P) 0 0 UP := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
      simp [weylBCToSOOdd, UP, sP, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        apply_ite (algebraMap K P)]
  have hs (i : Fin n) : boolRingSign P (w.sign i) = MvPolynomial.C (boolRingSign K (w.sign i)) := by
    cases w.sign i <;> simp [boolRingSign]
  rw [hval, hinv, hblk MvPolynomial.X,
    hblk (fun i ↦ MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i))]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    orthoEvenWeylPerm_conj_diag, hs]

/-- Intrinsic Chevalley restriction `SOOddLieInvariants n K →ₐ[K] WeylBCInvariants n K` for `so_{2n+1}(K)`. -/
noncomputable def soOddChevalleyRestrict (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    SOOddLieInvariants n K →ₐ[K] WeylBCInvariants n K :=
  (((soOddBasisData n K h2).restrictCartan.comp
    (Subalgebra.val (SOOddLieInvariants n K))).codRestrict
    (WeylBCInvariants n K)) fun f w ↦ by
    have heq := (soOddBasisData n K h2).restrictCartan_formLieConjAlgHom
      (weylBCToSOOdd K w).2.1 w (weylBCToSOOdd_conj_cartan h2 w) f.1
    have hfix : formLieConjAlgHom (weylBCToSOOdd K w).1 (weylBCToSOOdd K w).2.1 f.1 = f.1 :=
      f.2 (weylBCToSOOdd K w).1 (weylBCToSOOdd K w).2
    exact heq.symm.trans (congrArg (soOddBasisData n K h2).restrictCartan hfix)

/-- **All-degree Chevalley restriction injectivity for split `SO_{2n+1}(K)` on `so_{2n+1}(K)`**:
over any infinite field `K` with `(2 : K) ≠ 0`, `soOddChevalleyRestrict n K h2` is injective
in all degrees. -/
theorem soOddChevalleyRestrict_injective (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    Function.Injective (soOddChevalleyRestrict n K h2) := by
  refine (injective_iff_map_eq_zero (soOddChevalleyRestrict n K h2)).2 fun f hf ↦ ?_
  have h0 : (soOddBasisData n K h2).restrictCartan f.1 = 0 := congrArg Subtype.val hf
  exact (soOddBasisData n K h2).eq_zero_of_mem_invariants_of_restrict_eq_zero (SOOddGroup n K)
    (fun _ hg ↦ hg.1)
    (fun a t ↦ ⟨(soOddBasisData n K h2).rootUnipGL_preserves_S a t,
      (soOddBasisData n K h2).det_rootUnipGL a t⟩) h0

/-- **All-degree Chevalley restriction surjectivity for split `SO_{2n+1}(K)` on `so_{2n+1}(K)`**. -/
theorem soOddChevalleyRestrict_surjective (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soOddChevalleyRestrict n K h2) := by
  intro y
  obtain ⟨f, hf⟩ := (soOddBasisData n K h2).exists_invariant_restrictCartan_eq_of_charpoly
    (SOOddGroup n K) (fun _ hg ↦ hg.1) (fun k ↦ 2 * n + 1 - 2 * k)
    (fun {k} hk ↦ by
      rw [soOddBasisData_cartanMat]
      have hodd_char :
          (Matrix.diagonal
            (Sum.elim
              (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
                (-(MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))
              (fun _ : Unit ↦ (0 : MvPolynomial (Fin n) K)))).charpoly =
            (Matrix.diagonal
              (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
                (-(MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))).charpoly *
              Polynomial.X := by
        rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
        simp
      have hshift : 2 * n + 1 - 2 * k = (2 * n - 2 * k) + 1 := by omega
      rw [hodd_char, hshift, Polynomial.coeff_mul_X,
        charpoly_diagonal_sum_elim_neg_coeff_even hk]) y
  exact ⟨f, Subtype.ext hf⟩

/-- **Full all-degree Chevalley `AlgEquiv` for split `so_{2n+1}(K)`** onto `W(B_n)`-invariants
over any infinite field `K` with `(2 : K) ≠ 0`. -/
noncomputable def soOddChevalleyAlgEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    SOOddLieInvariants n K ≃ₐ[K] WeylBCInvariants n K :=
  AlgEquiv.ofBijective (soOddChevalleyRestrict n K h2)
    ⟨soOddChevalleyRestrict_injective n K h2, soOddChevalleyRestrict_surjective n K h2⟩

/-- **Free polynomial isomorphism `K[so_{2n+1}]^{SO_{2n+1}(K)} ≃ₐ[K] K[X_0, …, X_{n-1}]`**. -/
noncomputable def soOddChevalleyFreePolyEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0) :
    SOOddLieInvariants n K ≃ₐ[K] MvPolynomial (Fin n) K :=
  (soOddChevalleyAlgEquiv n K h2).trans (weylBCFreePolyEquiv n K h2).symm

end OddOrthogonalChevalley

end Functoriality.ClassicalChevalley
