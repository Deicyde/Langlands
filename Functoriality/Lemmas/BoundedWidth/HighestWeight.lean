/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.Quadrics
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.SuccPred.Nat
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Semi-invariants of a square matrix and a symmetric matrix

Let `k` be a field, `Y` a generic `r × r` matrix and `Z` a generic symmetric `r × r` matrix. This file constructs
polynomials in the entries of `Y` and `Z` that are eigenvectors for the substitutions

* `(Y, Z) ↦ (gᵀ * Y, Z)` (`pairLeft g`) and
* `(Y, Z) ↦ (Y * h, hᵀ * Z * h)` (`pairRight h`)

with upper triangular matrices `g` and `h`. The eigenvalues are `∏ g i i ^ δ i` and `∏ h i i ^ l i` for sequences `δ`
and `l` of natural numbers.

The result is `exists_pairRing_semiinvariant`. For each weakly decreasing sequence `δ` with entries at most `M` there is
a nonzero semi-invariant for `δ` and a weakly decreasing sequence `l` that stays close to `M`: the entry `l i` lies
between `M - i` and `M`, if the entries are counted from `i = 1`. Here `l` is the largest weakly decreasing sequence
with entries at most `M` that is congruent to `δ` modulo two.

In terms of representations, in characteristic zero: by the Cauchy decomposition, the polynomials in the entries of `Y`
that have the weight `δ` for the first action are a copy of the irreducible representation `S_δ` of `GL r` with highest
weight `δ` for the second action. So the result says that `S_l` occurs in the tensor product of `S_δ` with the ring of
polynomials in the entries of `Z`. This step is done in `Functoriality.Lemmas.BoundedWidth.WeylModules`.

## The construction

The weights of the semi-invariants that do not vanish at `Y = Z = 1` are closed under addition, because one can multiply
the polynomials. Write `ω a` for the sequence with `a + 1` ones followed by zeros. There are three types of generators.

* The minor of the first `a + 1` rows and columns of `Y` has the weights `ω a` and `ω a`.
* The determinant of `Z` has the weights `0` and `(2, …, 2)`.
* The determinant of the block matrix with the rows `(Z, Y'ᵀ)` and `(Y', 0)`, where `Y'` consists of the first `a + 1`
  rows of `Y`, has the weights `2 * ω a` and `(2, …, 2)`.

If `l` is at least `δ` and congruent to `δ` modulo two, and if `l` drops nowhere faster than `δ`, then `(δ, l)` is a sum
of such weights. This holds for the sequence `l` above, whose entries drop by at most one in each step.

These explicit polynomials replace the count of the coefficients in a product of Schur polynomials.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix MvPolynomial TauCeti
open scoped Kronecker TensorProduct

namespace Functoriality

/-! ### Semi-invariants of two matrices -/

section Pair

variable (r : ℕ) (k : Type*) [Field k]

/-- The ring of polynomials in the entries of a square matrix `Y` and of a symmetric matrix `Z`. -/
abbrev PairRing : Type _ := MvPolynomial (Fin r × Fin r) k ⊗[k] MvPolynomial (Sym2 (Fin r)) k

variable {r k}

/-- The substitution `(Y, Z) ↦ (gᵀ * Y, Z)`. -/
noncomputable def pairLeft (g : Matrix (Fin r) (Fin r) k) : PairRing r k →ₐ[k] PairRing r k :=
  Algebra.TensorProduct.map (polynomialAction (g ⊗ₖ (1 : Matrix (Fin r) (Fin r) k))) (.id k _)

/-- The substitution `(Y, Z) ↦ (Y * h, hᵀ * Z * h)`. -/
noncomputable def pairRight (h : Matrix (Fin r) (Fin r) k) : PairRing r k →ₐ[k] PairRing r k :=
  Algebra.TensorProduct.map (polynomialAction ((1 : Matrix (Fin r) (Fin r) k) ⊗ₖ h)) (symmetricAction h)

variable (r k) in
/-- The generic square matrix over the ring `PairRing r k`. -/
private noncomputable def pairY : Matrix (Fin r) (Fin r) (PairRing r k) :=
  (mvPolynomialX (Fin r) (Fin r) k).map (Algebra.TensorProduct.includeLeft (R := k) (S := k))

variable (r k) in
/-- The generic symmetric matrix over the ring `PairRing r k`. -/
private noncomputable def pairZ : Matrix (Fin r) (Fin r) (PairRing r k) :=
  (symmetricX r k).map (Algebra.TensorProduct.includeRight (R := k))

/-- An algebra homomorphism maps constant matrices to constant matrices. -/
private theorem map_algebraMap_map {m n A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (M : Matrix m n k) : (M.map (algebraMap k A)).map φ = M.map (algebraMap k B) :=
  Matrix.ext fun _ _ ↦ φ.commutes _

/-- The substitution `(Y, Z) ↦ (gᵀ * Y, Z)`, on `Y`. -/
private theorem pairY_map_pairLeft (g : Matrix (Fin r) (Fin r) k) :
    (pairY r k).map (pairLeft g) = gᵀ.map (algebraMap k _) * pairY r k := by
  have h : ((mvPolynomialX (Fin r) (Fin r) k).map (polynomialAction (g ⊗ₖ (1 : Matrix (Fin r) (Fin r) k)))).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := MvPolynomial (Sym2 (Fin r)) k)) =
      (pairY r k).map (pairLeft g) := Matrix.ext fun i j ↦ by simp [pairLeft, pairY, -polynomialAction_X]
  rw [← h, mvPolynomialX_map_polynomialAction, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_one _ C.map_zero C.map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact congrArg (· * _) (map_algebraMap_map _ _)

/-- The substitution `(Y, Z) ↦ (gᵀ * Y, Z)`, on `Z`. -/
private theorem pairZ_map_pairLeft (g : Matrix (Fin r) (Fin r) k) : (pairZ r k).map (pairLeft g) = pairZ r k :=
  Matrix.ext fun i j ↦ by simp [pairLeft, pairZ]

/-- The substitution `(Y, Z) ↦ (Y * h, hᵀ * Z * h)`, on `Y`. -/
private theorem pairY_map_pairRight (h : Matrix (Fin r) (Fin r) k) :
    (pairY r k).map (pairRight h) = pairY r k * h.map (algebraMap k _) := by
  have h' : ((mvPolynomialX (Fin r) (Fin r) k).map (polynomialAction ((1 : Matrix (Fin r) (Fin r) k) ⊗ₖ h))).map
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := MvPolynomial (Sym2 (Fin r)) k)) =
      (pairY r k).map (pairRight h) := Matrix.ext fun i j ↦ by simp [pairRight, pairY, -polynomialAction_X]
  rw [← h', mvPolynomialX_map_polynomialAction, Matrix.map_mul, Matrix.map_mul, transpose_one,
    Matrix.map_one _ C.map_zero C.map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  exact congrArg (_ * ·) (map_algebraMap_map _ _)

/-- The substitution `(Y, Z) ↦ (Y * h, hᵀ * Z * h)`, on `Z`. -/
private theorem pairZ_map_pairRight (h : Matrix (Fin r) (Fin r) k) :
    (pairZ r k).map (pairRight h) = hᵀ.map (algebraMap k _) * pairZ r k * h.map (algebraMap k _) := by
  have h' : ((symmetricX r k).map (symmetricAction h)).map
      (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin r × Fin r) k)) =
      (pairZ r k).map (pairRight h) := Matrix.ext fun i j ↦ by simp [pairRight, pairZ]
  rw [← h', symmetricX_map_symmetricAction, Matrix.map_mul, Matrix.map_mul]
  exact congrArg₂ (· * _ * ·) (map_algebraMap_map _ _) (map_algebraMap_map _ _)

variable (r k) in
/-- The evaluation at `Y = 1` and `Z = 1`. -/
private noncomputable def pairEval : PairRing r k →ₐ[k] k :=
  Algebra.TensorProduct.lift (aeval fun p ↦ if p.1 = p.2 then 1 else 0)
    (aeval fun s ↦ s.lift ⟨fun i j ↦ if i = j then 1 else 0, fun i j ↦ by simp [eq_comm]⟩) fun _ _ ↦ .all _ _

/-- The value of `Y` is `1`. -/
private theorem pairY_map_pairEval : (pairY r k).map (pairEval r k) = 1 :=
  Matrix.ext fun i j ↦ by simp [pairY, pairEval, Matrix.one_apply]

/-- The value of `Z` is `1`. -/
private theorem pairZ_map_pairEval : (pairZ r k).map (pairEval r k) = 1 :=
  Matrix.ext fun i j ↦ by simp [pairZ, pairEval, symmetricX, Matrix.one_apply]

variable (r k) in
/-- The pairs `(δ, l)` of weights for which there is a polynomial in the entries of `Y` and `Z` that is multiplied with
`∏ g i i ^ δ i` by `(Y, Z) ↦ (gᵀ * Y, Z)` and with `∏ h i i ^ l i` by `(Y, Z) ↦ (Y * h, hᵀ * Z * h)`, for all upper
triangular matrices `g` and `h`, and whose value at `Y = Z = 1` is not zero. -/
private noncomputable def pairWeights : AddSubmonoid ((Fin r → ℕ) × (Fin r → ℕ)) where
  carrier := {p | ∃ F : PairRing r k, pairEval r k F ≠ 0 ∧
    (∀ g : Matrix (Fin r) (Fin r) k, g.IsUpperTriangular → pairLeft g F = (∏ i, g i i ^ p.1 i) • F) ∧
    ∀ h : Matrix (Fin r) (Fin r) k, h.IsUpperTriangular → pairRight h F = (∏ i, h i i ^ p.2 i) • F}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro p p' ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩
    refine ⟨F * F', by simpa using ⟨h1, h1'⟩, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
    · simp [h2 g hg, h2' g hg, pow_add, Finset.prod_mul_distrib, smul_mul_smul_comm]
    · simp [h3 h hh, h3' h hh, pow_add, Finset.prod_mul_distrib, smul_mul_smul_comm]

/-- The determinant of the first rows and columns of an upper triangular matrix. -/
private theorem det_submatrix_of_isUpperTriangular {g : Matrix (Fin r) (Fin r) k} (hg : g.IsUpperTriangular)
    (a : Fin r) : (g.submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val).det =
      ∏ i, g i i ^ (if i ≤ a then 1 else 0) := by
  have : (g.submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val).IsUpperTriangular := fun _ _ hij ↦ hg hij
  rw [Matrix.det_of_isUpperTriangular this]
  simp only [pow_ite, pow_one, pow_zero, submatrix_apply]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← Finset.prod_subtype_eq_prod_filter]
  simp

variable (r k) in
/-- The first rows of the generic square matrix, up to the row `a`. -/
private noncomputable def pairRows (a : Fin r) : Matrix {i // i ≤ a} (Fin r) (PairRing r k) :=
  (pairY r k).submatrix Subtype.val id

/-- The first rows of a product `gᵀ * M`, if `g` is upper triangular. -/
private theorem submatrix_transpose_mul {n A : Type*} [CommRing A] [Algebra k A] {g : Matrix (Fin r) (Fin r) k}
    (hg : g.IsUpperTriangular) (M : Matrix (Fin r) (Fin r) A) (a : Fin r) (c : n → Fin r) :
    (gᵀ.map (algebraMap k A) * M).submatrix (Subtype.val : {i // i ≤ a} → Fin r) c =
      (g.submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val)ᵀ.map (algebraMap k A) *
        M.submatrix Subtype.val c := by
  refine submatrix_mul_of_injective _ _ _ _ _ Subtype.val_injective fun i j hj ↦ ?_
  by_contra h
  have : g j i = 0 := hg (lt_of_le_of_lt i.2 (by simpa using h))
  exact hj (by simp [this])

/-- The first columns of a product `M * h`, if `h` is upper triangular. -/
private theorem submatrix_mul_isUpperTriangular {n A : Type*} [CommRing A] [Algebra k A]
    {h : Matrix (Fin r) (Fin r) k} (hh : h.IsUpperTriangular) (M : Matrix (Fin r) (Fin r) A) (a : Fin r)
    (c : n → Fin r) :
    (M * h.map (algebraMap k A)).submatrix c (Subtype.val : {i // i ≤ a} → Fin r) =
      M.submatrix c Subtype.val *
        (h.submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val).map (algebraMap k A) := by
  refine submatrix_mul_of_injective_right _ _ _ _ _ Subtype.val_injective fun j i hj ↦ ?_
  by_contra h'
  have : h j i = 0 := hh (lt_of_le_of_lt i.2 (by simpa using h'))
  exact hj (by simp [this])

/-- The determinant of a constant matrix. -/
private theorem det_map_algebraMap {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A] [Algebra k A]
    (h : Matrix n n k) : (h.map (algebraMap k A)).det = algebraMap k A h.det :=
  ((algebraMap k A).map_det h).symm

/-- The leading minors of `Y` have the same weights on both sides. -/
private theorem mem_pairWeights_minor (a : Fin r) :
    (fun i ↦ if i ≤ a then 1 else 0, fun i ↦ if i ≤ a then 1 else 0) ∈ pairWeights r k := by
  refine ⟨((pairY r k).submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val).det, ?_, fun g hg ↦ ?_,
    fun h hh ↦ ?_⟩
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map, pairY_map_pairEval,
      submatrix_one _ Subtype.val_injective, det_one]
    exact one_ne_zero
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map, pairY_map_pairLeft, submatrix_transpose_mul hg,
      det_mul, det_map_algebraMap, det_transpose, det_submatrix_of_isUpperTriangular hg]
    exact (Algebra.smul_def _ _).symm
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map, pairY_map_pairRight,
      submatrix_mul_isUpperTriangular hh, det_mul, det_map_algebraMap, det_submatrix_of_isUpperTriangular hh, mul_comm]
    exact (Algebra.smul_def _ _).symm

/-- The determinant of a bordered symmetric matrix, after a change of bases. -/
private theorem det_fromBlocks_transpose_mul_mul {m n A : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing A] (Z H : Matrix n n A) (Y : Matrix m n A) (G : Matrix m m A) :
    (fromBlocks (Hᵀ * Z * H) (Gᵀ * Y * H)ᵀ (Gᵀ * Y * H) 0).det =
      H.det ^ 2 * G.det ^ 2 * (fromBlocks Z Yᵀ Y 0).det := by
  have h : fromBlocks (Hᵀ * Z * H) (Gᵀ * Y * H)ᵀ (Gᵀ * Y * H) 0 =
      (fromBlocks H 0 0 G)ᵀ * fromBlocks Z Yᵀ Y 0 * fromBlocks H 0 0 G := by
    simp [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_assoc]
  rw [h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁]
  ring

/-- The determinant of `Z` has weight zero on the left and weight two on the right. -/
private theorem mem_pairWeights_det : (0, fun _ ↦ 2) ∈ pairWeights r k := by
  refine ⟨(pairZ r k).det, ?_, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, pairZ_map_pairEval, det_one]
    exact one_ne_zero
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, pairZ_map_pairLeft]
    simp
  · rw [AlgHom.map_det, AlgHom.mapMatrix_apply, pairZ_map_pairRight, det_mul, det_mul, mul_right_comm,
      det_map_algebraMap, det_map_algebraMap, det_transpose, ← map_mul, ← pow_two, det_of_isUpperTriangular hh,
      ← Finset.prod_pow]
    exact (Algebra.smul_def _ _).symm

/-- The determinant of `Z`, bordered with the first rows of `Y`, has on the left twice the weight of the minor of `Y`,
and weight two on the right. -/
private theorem mem_pairWeights_bordered (a : Fin r) :
    (fun i ↦ if i ≤ a then 2 else 0, fun _ ↦ 2) ∈ pairWeights r k := by
  refine ⟨(fromBlocks (pairZ r k) (pairRows r k a)ᵀ (pairRows r k a) 0).det, ?_, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
  · have h1 : (1 : Matrix (Fin r) (Fin r) k).submatrix (Subtype.val : {i // i ≤ a} → Fin r) id *
        ((1 : Matrix (Fin r) (Fin r) k).submatrix (Subtype.val : {i // i ≤ a} → Fin r) id)ᵀ = 1 := by
      rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
        submatrix_one _ Subtype.val_injective]
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, fromBlocks_map, pairZ_map_pairEval, transpose_map, pairRows,
      ← submatrix_map, pairY_map_pairEval, Matrix.map_zero _ (map_zero _), det_fromBlocks_one₁₁, h1, zero_sub, det_neg,
      det_one, mul_one]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  · have := det_fromBlocks_transpose_mul_mul (pairZ r k) 1 (pairRows r k a)
      ((g.submatrix (Subtype.val : {i // i ≤ a} → Fin r) Subtype.val).map (algebraMap k (PairRing r k)))
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, det_one, one_pow, one_mul, det_map_algebraMap,
      det_submatrix_of_isUpperTriangular hg, ← map_pow, ← Finset.prod_pow] at this
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, fromBlocks_map, pairZ_map_pairLeft, transpose_map, pairRows,
      ← submatrix_map, pairY_map_pairLeft, submatrix_transpose_mul hg, Matrix.map_zero _ (map_zero _)]
    refine this.trans ((Algebra.smul_def _ _).symm.trans (congrArg (· • _) (Finset.prod_congr rfl fun i _ ↦ ?_)))
    dsimp only
    split_ifs <;> simp
  · have := det_fromBlocks_transpose_mul_mul (pairZ r k) (h.map (algebraMap k (PairRing r k))) (pairRows r k a) 1
    rw [transpose_one, Matrix.one_mul, det_one, one_pow, mul_one, det_map_algebraMap, det_of_isUpperTriangular hh,
      ← map_pow, ← Finset.prod_pow] at this
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, fromBlocks_map, pairZ_map_pairRight, transpose_map (M := h),
      transpose_map (M := pairRows r k a), pairRows, ← submatrix_map, pairY_map_pairRight,
      Matrix.map_zero _ (map_zero _)]
    exact this.trans (Algebra.smul_def _ _).symm

/-- Let `δ` and `l` be weights that decrease along the rows and are congruent modulo two. If the first and the last
entries of `l` are at least those of `δ`, and if `l` decreases nowhere faster than `δ`, then there is a polynomial in
the entries of `Y` and `Z` with the weights `δ` and `l`. -/
private theorem mem_pairWeights {r : ℕ} {δ l : Fin (r + 1) → ℕ} (hδ : Antitone δ) (hl : Antitone l) (h0 : δ 0 ≤ l 0)
    (hlast : δ (Fin.last r) ≤ l (Fin.last r)) (hmod : ∀ i, δ i % 2 = l i % 2)
    (hdiff : ∀ i : Fin r, l i.castSucc - l i.succ ≤ δ i.castSucc - δ i.succ) : (δ, l) ∈ pairWeights (r + 1) k := by
  -- `δ` is a sum of the weights `ω a`, which are `1` up to the row `a` and `0` below it, and so is `l` up to a constant
  let c := l (Fin.last r) - δ (Fin.last r)
  have hcl (i) : c ≤ l i := (Nat.sub_le _ _).trans (hl (Fin.le_last i))
  have hl' : Antitone fun i ↦ l i - c := fun i j hij ↦ Nat.sub_le_sub_right (hl hij) c
  let d := leadingMinorExponent δ
  let e := leadingMinorExponent fun i ↦ l i - c
  have hd (i) : ∑ a, (if i ≤ a then d a else 0) = δ i := by
    rw [← Finset.sum_filter, ← leadingMinorWeight_def, leadingMinorWeight_leadingMinorExponent hδ]
  have he (i) : ∑ a, (if i ≤ a then e a else 0) = l i - c := by
    rw [← Finset.sum_filter, ← leadingMinorWeight_def, leadingMinorWeight_leadingMinorExponent hl']
  have hde (a) : e a ≤ d a ∧ e a % 2 = d a % 2 := by
    induction a using Fin.lastCases with
    | last =>
      have hmax : IsMax (Fin.last r) := fun i _ ↦ Fin.le_last i
      simp only [d, e, leadingMinorExponent_of_isMax _ hmax, c]
      omega
    | cast a =>
      have hcov : a.castSucc ⋖ a.succ := by simp [Fin.covBy_iff]
      simp only [d, e, leadingMinorExponent_of_covBy hδ hcov, leadingMinorExponent_of_covBy hl' hcov]
      have := hdiff a
      have := hmod a.castSucc
      have := hmod a.succ
      have := hcl a.castSucc
      have := hcl a.succ
      have := hδ (Fin.castSucc_lt_succ (i := a)).le
      have := hl (Fin.castSucc_lt_succ (i := a)).le
      omega
  have key : (δ, l) = ∑ a, (e a • ((fun i ↦ if i ≤ a then 1 else 0), (fun i ↦ if i ≤ a then 1 else 0)) +
      ((d a - e a) / 2) • ((fun i ↦ if i ≤ a then 2 else 0), fun _ ↦ 2)) + ((l 0 - δ 0) / 2) • (0, fun _ ↦ 2) := by
    have h2 (a) : (d a - e a) / 2 * 2 = d a - e a := by have := hde a; omega
    have h3 : (l 0 - δ 0) / 2 * 2 = l 0 - δ 0 := by have := hmod 0; omega
    ext i
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero, add_zero]
      rw [← hd i]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs
      · have := (hde a).1
        rw [h2]
        omega
      · simp
    · have h4 : ∑ a, (d a - e a) + ∑ a, e a = ∑ a, d a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hde a).1
      have h5 := hd 0
      have h6 := he 0
      simp only [Fin.zero_le, ite_true] at h5 h6
      have h7 := he i
      have := hcl 0
      have := hcl i
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        h2, h3, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      omega
  rw [key]
  exact add_mem (sum_mem fun a _ ↦ add_mem (nsmul_mem (mem_pairWeights_minor a) _)
    (nsmul_mem (mem_pairWeights_bordered a) _)) (nsmul_mem mem_pairWeights_det _)

/-- The largest weakly decreasing sequence with entries at most `M` whose entries are congruent to those of `δ` modulo
two. -/
private def parityRows (M : ℕ) (δ : ℕ → ℕ) : ℕ → ℕ
  | 0 => M - (M - δ 0) % 2
  | i + 1 => parityRows M δ i - (parityRows M δ i - δ (i + 1)) % 2

/-- The entries of `parityRows M δ` lie between those of `δ` and `M`, and they are close to `M`. -/
private theorem parityRows_spec {M : ℕ} {δ : ℕ → ℕ} (hδ : Antitone δ) (h0 : δ 0 ≤ M) (i : ℕ) :
    δ i ≤ parityRows M δ i ∧ parityRows M δ i ≤ M ∧ M ≤ parityRows M δ i + (i + 1) ∧
      δ i % 2 = parityRows M δ i % 2 := by
  induction i with
  | zero => simp only [parityRows]; omega
  | succ i ih =>
    have : δ (i + 1) ≤ δ i := hδ i.le_succ
    simp only [parityRows]
    omega

/-- Two successive entries of `parityRows M δ` differ by at most one. -/
private theorem parityRows_succ {M : ℕ} {δ : ℕ → ℕ} (hδ : Antitone δ) (h0 : δ 0 ≤ M) (i : ℕ) :
    parityRows M δ (i + 1) ≤ parityRows M δ i ∧ parityRows M δ i ≤ parityRows M δ (i + 1) + 1 := by
  have := parityRows_spec hδ h0 i
  have : δ (i + 1) ≤ δ i := hδ i.le_succ
  simp only [parityRows]
  omega

variable (k) in
/-- Let `δ` be a weakly decreasing sequence with entries at most `M`. There are a weakly decreasing sequence `l`, with
`M - i ≤ l i ≤ M` if the entries are counted from `i = 1`, and a nonzero polynomial `F` in the entries of a square
matrix `Y` and of a symmetric matrix `Z`, both with `r` rows, such that `F` has the weight `δ` for the substitutions
`(Y, Z) ↦ (gᵀ * Y, Z)` and the weight `l` for the substitutions `(Y, Z) ↦ (Y * h, hᵀ * Z * h)` with upper triangular
matrices `g` and `h`.

For a field of characteristic zero this means that the irreducible representation of `GL (Fin r) k` with highest weight
`l` occurs in the tensor product of the one with highest weight `δ` and the ring of polynomials in the entries of
`Z`. -/
theorem exists_pairRing_semiinvariant (r M : ℕ) {δ : ℕ → ℕ} (hδ : Antitone δ) (h0 : δ 0 ≤ M) :
    ∃ l : ℕ → ℕ, Antitone l ∧ (∀ i, l i ≤ M ∧ M ≤ l i + (i + 1)) ∧ ∃ F : PairRing r k, F ≠ 0 ∧
      (∀ g : Matrix (Fin r) (Fin r) k, g.IsUpperTriangular → pairLeft g F = (∏ i, g i i ^ δ i) • F) ∧
      ∀ h : Matrix (Fin r) (Fin r) k, h.IsUpperTriangular → pairRight h F = (∏ i, h i i ^ l i) • F := by
  have hl := antitone_nat_of_succ_le fun i ↦ (parityRows_succ hδ h0 i).1
  suffices ((fun i : Fin r ↦ δ i), fun i : Fin r ↦ parityRows M δ i) ∈ pairWeights r k by
    obtain ⟨F, h1, h2, h3⟩ := this
    exact ⟨parityRows M δ, hl, fun i ↦ (parityRows_spec hδ h0 i).2.imp_right And.left, F,
      fun hF ↦ h1 (by rw [hF, map_zero]), h2, h3⟩
  cases r with
  | zero => convert zero_mem (pairWeights 0 k)
  | succ r =>
    refine mem_pairWeights (fun i j hij ↦ hδ hij) (fun i j hij ↦ hl hij) (parityRows_spec hδ h0 _).1
      (parityRows_spec hδ h0 _).1 (fun i ↦ (parityRows_spec hδ h0 i).2.2.2) fun i ↦ ?_
    have h1 := parityRows_succ hδ h0 i
    have h2 := parityRows_spec hδ h0 i
    have h3 := parityRows_spec hδ h0 (i + 1)
    have h4 : δ (i + 1) ≤ δ i := hδ (i : ℕ).le_succ
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

end Pair

end Functoriality
