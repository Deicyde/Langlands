/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# The all-degree Chevalley restriction theorem for `gl_n` and `sl_n`

For every natural number `n` and field `K`, this file proves the all-degree Chevalley restriction
isomorphisms (`AlgEquiv`) for the general linear Lie algebra `gl_n(K) = Matrix (Fin n) (Fin n) K`
and the special linear Lie algebra `sl_n(K) = {A : Matrix (Fin n) (Fin n) K | A.trace = 0}`
(part of Theorem 4.8 Piece `4.8b` in type `A`):

* **Polynomial functions and Cartan restriction (`genericMatrix`, `evalMatrix`, `glRestrict`)**:
  polynomial functions on `Matrix (Fin n) (Fin n) K` are modeled by
  `MvPolynomial (Fin n × Fin n) K`, and restriction to the diagonal Cartan subalgebra
  `Fin n → K` is the `K`-algebra homomorphism `glRestrict n K` sending `X (i, i) ↦ X i` and
  `X (i, j) ↦ 0` for `i ≠ j`.
* **Well-definedness into `S_n`-symmetric polynomials (`glRestrict_mem_symmetricSubalgebra`)**:
  conjugation by permutation matrices in `GL (Fin n) K` (and signed permutation matrices of
  determinant `1` in `SL(n, K)`) sends diagonal matrices `Matrix.diagonal d` to
  `Matrix.diagonal (d ∘ σ)`, so every `GL_n`-invariant (or `SL_n`-invariant) polynomial restricts
  into `MvPolynomial.symmetricSubalgebra (Fin n) K` over every commutative ring `K`.
* **All-degree surjectivity via characteristic-polynomial coefficients (`charpolyCoeffPoly`)**:
  the signed coefficients `(-1) ^ k * (genericMatrix n K).charpoly.coeff (n - k)` are
  `GL_n`-conjugation invariant (by `Matrix.charpoly_mul_comm`) and restrict on diagonal matrices to
  the elementary symmetric polynomials `MvPolynomial.esymm (Fin n) K k` (by Vieta's formula). By
  Mathlib's Fundamental Theorem of Symmetric Polynomials (`MvPolynomial.esymmAlgEquiv`),
  `glChevalleyRestrictHom` is surjective in all degrees for every `n : ℕ` and every commutative
  ring `K` (with no characteristic assumption).
* **All-degree injectivity and full `AlgEquiv` (`glChevalleyRestrictEquivOfInfinite`,
  `glChevalleyRestrictEquiv`)**:
  1. Over any infinite field `K` (of arbitrary characteristic, with no algebraic-closure
     hypothesis), dual-number Jacobian surjectivity of the unipotent `SL(n, K)` transvection
     conjugation map at a regular diagonal matrix implies that every `SL(n, K)`-invariant (hence
     every `GL (Fin n) K`-invariant) polynomial vanishing on diagonal matrices is zero. This gives
     `glChevalleyRestrictEquivOfInfinite` and `SLInvariants n K = GLInvariants n K`.
  2. Over any algebraically closed field `K`, we also give the classical spectral proof: every
     matrix whose characteristic polynomial has `n` distinct roots is `GL (Fin n) K`-conjugate to
     a diagonal matrix (`exists_gl_conj_diagonal_of_distinct_roots`), the discriminant polynomial
     `charpolyDiscPoly n K` (resultant of `charpoly` and its derivative) is nonzero, and every
     `GL_n(K)`-invariant polynomial vanishing on diagonal matrices vanishes on `{disc ≠ 0}` and is
     therefore zero in the integral domain `MvPolynomial (Fin n × Fin n) K`.
* **All-degree `sl_n(K)` Chevalley restriction (`slChevalleyRestrictEquiv`)**: whenever
  `IsUnit (n : K)` (equivalently `¬ ringChar K ∣ n`, covering characteristic `0` and every
  positive characteristic `p` not dividing `n`, in particular `p > n`), the trace decomposition
  `A = (A - (Tr A / n) I_n) + (Tr A / n) I_n` induces idempotent polynomial retractions
  `tracelessProjPoly` and `cartanTracelessProjPoly`, yielding the all-degree `K`-algebra
  isomorphism `SLLieInvariants n K ≃ₐ[K] SLCartanWeylInvariants n K` on `sl_n(K)`.
-/

@[expose] public section

open scoped Matrix MatrixGroups

namespace Functoriality

/-! ### Polynomial functions on `gl_n` and restriction to the diagonal Cartan subalgebra -/

private theorem matrix_map_mul_hom {α : Type*} [Fintype α] {R S F : Type*}
    [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (M N : Matrix α α R) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrix_map_sub_hom {α : Type*} [Fintype α] {R S F : Type*}
    [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F) (M N : Matrix α α R) :
    (M - N).map f = M.map f - N.map f := by
  ext i j
  simp

section Basic

variable (n : ℕ) (K : Type*) [CommSemiring K]

/-- The generic `n × n` matrix of coordinate variables `X (i, j)` over `K`. -/
noncomputable def genericMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[simp]
theorem genericMatrix_apply (i j : Fin n) :
    genericMatrix n K i j = MvPolynomial.X (i, j) :=
  rfl

variable {n K} in
/-- Evaluation of a polynomial `p : MvPolynomial (Fin n × Fin n) K` at a matrix
`A : Matrix (Fin n) (Fin n) K`, packaged as a `K`-algebra homomorphism. -/
noncomputable def evalMatrix (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] K :=
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦ A ij.1 ij.2

/-- Underlying value of `evalMatrix A p` as `MvPolynomial.eval`. -/
theorem evalMatrix_eq_eval {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin n) (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
    evalMatrix A p = MvPolynomial.eval (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) p :=
  congrFun (MvPolynomial.aeval_eq_eval (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)) p

@[simp]
theorem evalMatrix_X {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    evalMatrix A (MvPolynomial.X (i, j)) = A i j := by
  simp [evalMatrix]

/-- Mapping `genericMatrix n K` entrywise along `evalMatrix A` recovers `A`. -/
@[simp]
theorem map_evalMatrix_genericMatrix {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin n) (Fin n) K) :
    (genericMatrix n K).map (evalMatrix A) = A := by
  ext i j
  simp [genericMatrix]

/-- The Chevalley restriction `K`-algebra homomorphism on `gl_n(K)`, pulling back polynomial
functions along `d ↦ Matrix.diagonal d` (`X (i, i) ↦ X i`, `X (i, j) ↦ 0` for `i ≠ j`). -/
noncomputable def glRestrict :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦
    if ij.1 = ij.2 then MvPolynomial.X ij.1 else 0

@[simp]
theorem glRestrict_X_diag {n : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    glRestrict n K (MvPolynomial.X (i, i)) = MvPolynomial.X i := by
  simp [glRestrict]

@[simp]
theorem glRestrict_X_offDiag {n : ℕ} {K : Type*} [CommSemiring K] {i j : Fin n} (hij : i ≠ j) :
    glRestrict n K (MvPolynomial.X (i, j)) = 0 := by
  simp [glRestrict, hij]

/-- Mapping `genericMatrix n K` along `glRestrict n K` gives the generic diagonal matrix
`Matrix.diagonal MvPolynomial.X`. -/
@[simp]
theorem map_glRestrict_genericMatrix :
    (genericMatrix n K).map (glRestrict n K) =
      Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [genericMatrix]
  · simp [genericMatrix, hij]

/-- Evaluating `glRestrict n K p` at `d : Fin n → K` agrees with evaluating `p` at
`Matrix.diagonal d`. -/
@[simp]
theorem eval_glRestrict {n : ℕ} {K : Type*} [CommSemiring K]
    (d : Fin n → K) (p : MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial.eval d (glRestrict n K p) = evalMatrix (Matrix.diagonal d) p := by
  change (MvPolynomial.aeval d).comp (glRestrict n K) p = evalMatrix (Matrix.diagonal d) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end Basic

/-! ### `GL_n` and `SL_n` conjugation actions, invariant subalgebras, and Weyl symmetry -/

section ConjugationInvariants

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Pullback of polynomial functions on `gl_n(K)` along conjugation `A ↦ g * A * g⁻¹` by
`g : GL (Fin n) K`. -/
noncomputable def glConjAlgHom (g : GL (Fin n) K) :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin n × Fin n) K :=
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  let Ginv : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (↑g⁻¹ : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦ (G * genericMatrix n K * Ginv) ij.1 ij.2

/-- Pullback of polynomial functions on `gl_n(K)` along conjugation `A ↦ g * A * g⁻¹` by
`g : SL(n, K)`. -/
noncomputable def slConjAlgHom (g : SL(n, K)) :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin n × Fin n) K :=
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  let Ginv : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (↑g⁻¹ : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦ (G * genericMatrix n K * Ginv) ij.1 ij.2

/-- Mapping `genericMatrix n K` along `glConjAlgHom g` conjugates `genericMatrix n K` by `g`. -/
theorem map_glConjAlgHom_genericMatrix (g : GL (Fin n) K) :
    (genericMatrix n K).map (glConjAlgHom g) =
      (g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C * genericMatrix n K *
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) := by
  ext i j
  simp [genericMatrix, glConjAlgHom]

/-- Mapping `genericMatrix n K` along `slConjAlgHom g` conjugates `genericMatrix n K` by `g`. -/
theorem map_slConjAlgHom_genericMatrix (g : SL(n, K)) :
    (genericMatrix n K).map (slConjAlgHom g) =
      (g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C * genericMatrix n K *
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) := by
  ext i j
  simp [genericMatrix, slConjAlgHom]

/-- `slConjAlgHom g` agrees with `glConjAlgHom` applied to the matrix unit of `g`. -/
theorem slConjAlgHom_eq_glConjAlgHom (g : SL(n, K)) :
    slConjAlgHom g =
      glConjAlgHom (Units.mk (g : Matrix (Fin n) (Fin n) K) (↑g⁻¹ : Matrix (Fin n) (Fin n) K)
        (by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one])
        (by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one])) :=
  rfl

/-- Evaluating `glConjAlgHom g p` at `A` equals evaluating `p` at `g * A * g⁻¹`. -/
@[simp]
theorem evalMatrix_glConjAlgHom (g : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    evalMatrix A (glConjAlgHom g p) =
      evalMatrix ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) p := by
  change (evalMatrix A).comp (glConjAlgHom g) p = _
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp [glConjAlgHom, Matrix.mul_apply]

/-- Evaluating `slConjAlgHom g p` at `A` equals evaluating `p` at `g * A * g⁻¹`. -/
@[simp]
theorem evalMatrix_slConjAlgHom (g : SL(n, K)) (A : Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (Fin n × Fin n) K) :
    evalMatrix A (slConjAlgHom g p) =
      evalMatrix ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) p := by
  rw [slConjAlgHom_eq_glConjAlgHom, evalMatrix_glConjAlgHom]
  rfl

variable (n K) in
/-- The `K`-subalgebra of `GL (Fin n) K`-conjugation-invariant polynomials on `gl_n(K)`. -/
noncomputable def GLInvariants : Subalgebra K (MvPolynomial (Fin n × Fin n) K) where
  carrier := {p | ∀ g : GL (Fin n) K, glConjAlgHom g p = p}
  mul_mem' {p q} hp hq g := by rw [map_mul, hp g, hq g]
  one_mem' _ := map_one _
  add_mem' {p q} hp hq g := by rw [map_add, hp g, hq g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Membership in `GLInvariants n K`. -/
theorem mem_glInvariants {p : MvPolynomial (Fin n × Fin n) K} :
    p ∈ GLInvariants n K ↔ ∀ g : GL (Fin n) K, glConjAlgHom g p = p :=
  Iff.rfl

variable (n K) in
/-- The `K`-subalgebra of polynomials on `gl_n(K)` that are pointwise invariant under
`GL (Fin n) K`-conjugation on `K`-points:
`evalMatrix (g * A * g⁻¹) p = evalMatrix A p` for all `g : GL (Fin n) K` and `A`. -/
noncomputable def GLPointwiseInvariants : Subalgebra K (MvPolynomial (Fin n × Fin n) K) where
  carrier := {p | ∀ (g : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
    evalMatrix ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) p =
      evalMatrix A p}
  mul_mem' {p q} hp hq g A := by rw [map_mul, map_mul, hp g A, hq g A]
  one_mem' _ _ := by simp
  add_mem' {p q} hp hq g A := by rw [map_add, map_add, hp g A, hq g A]
  zero_mem' _ _ := by simp
  algebraMap_mem' r _ _ := by simp

/-- Over an infinite integral domain (in particular any infinite field), formal `GL_n`-invariance
coincides with pointwise evaluation invariance `evalMatrix (g * A * g⁻¹) p = evalMatrix A p`. -/
theorem mem_glInvariants_iff_eval [IsDomain K] [Infinite K]
    {p : MvPolynomial (Fin n × Fin n) K} :
    p ∈ GLInvariants n K ↔
      ∀ (g : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        evalMatrix ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) p =
          evalMatrix A p := by
  refine ⟨fun hp g A ↦ by rw [← evalMatrix_glConjAlgHom, hp g], fun hp g ↦ ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x (i, j)
  have hx : (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) = x := funext fun ⟨_, _⟩ ↦ rfl
  rw [← hx, ← evalMatrix_eq_eval, ← evalMatrix_eq_eval, evalMatrix_glConjAlgHom]
  exact hp g A

/-- Over an infinite integral domain, `GLInvariants n K` and `GLPointwiseInvariants n K` are
identical subalgebras. -/
theorem glInvariants_eq_glPointwiseInvariants [IsDomain K] [Infinite K] :
    GLInvariants n K = GLPointwiseInvariants n K := by
  ext p
  exact mem_glInvariants_iff_eval

variable (n K) in
/-- The `K`-subalgebra of `SL(n, K)`-conjugation-invariant polynomials on `gl_n(K)`. -/
noncomputable def SLInvariants : Subalgebra K (MvPolynomial (Fin n × Fin n) K) where
  carrier := {p | ∀ g : SL(n, K), slConjAlgHom g p = p}
  mul_mem' {p q} hp hq g := by rw [map_mul, hp g, hq g]
  one_mem' _ := map_one _
  add_mem' {p q} hp hq g := by rw [map_add, hp g, hq g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Membership in `SLInvariants n K`. -/
theorem mem_slInvariants {p : MvPolynomial (Fin n × Fin n) K} :
    p ∈ SLInvariants n K ↔ ∀ g : SL(n, K), slConjAlgHom g p = p :=
  Iff.rfl

/-- Every `GL_n`-invariant polynomial is `SL_n`-invariant. -/
theorem glInvariants_le_slInvariants : GLInvariants n K ≤ SLInvariants n K :=
  fun p hp g ↦ (AlgHom.congr_fun (slConjAlgHom_eq_glConjAlgHom g) p).trans (hp _)

/-- Over an infinite integral domain, `p ∈ SLInvariants n K` iff `p` is pointwise invariant under
`SL(n, K)`-conjugation on `Matrix (Fin n) (Fin n) K`. -/
theorem mem_slInvariants_iff_eval [IsDomain K] [Infinite K]
    {p : MvPolynomial (Fin n × Fin n) K} :
    p ∈ SLInvariants n K ↔
      ∀ (g : SL(n, K)) (A : Matrix (Fin n) (Fin n) K),
        evalMatrix ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) p =
          evalMatrix A p := by
  refine ⟨fun hp g A ↦ by rw [← evalMatrix_slConjAlgHom, hp g], fun hp g ↦ ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x (i, j)
  have hx : (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) = x := funext fun ⟨_, _⟩ ↦ rfl
  rw [← hx, ← evalMatrix_eq_eval, ← evalMatrix_eq_eval, evalMatrix_slConjAlgHom]
  exact hp g A

/-- The permutation matrix unit in `GL (Fin n) K` attached to `σ : Equiv.Perm (Fin n)`. -/
def permGL (σ : Equiv.Perm (Fin n)) : GL (Fin n) K where
  val := σ.permMatrix K
  inv := (σ⁻¹).permMatrix K
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Conjugating `Matrix.diagonal d` by `σ.permMatrix R` permutes the diagonal entries to `d ∘ σ`. -/
theorem permMatrix_conj_diagonal {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (d : Fin n → R) :
    σ.permMatrix R * Matrix.diagonal d * (σ⁻¹).permMatrix R = Matrix.diagonal (d ∘ σ) := by
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hσ : σ i ≠ σ j := σ.injective.ne hij
        simp [hij, hσ]
    · intro k _ hk
      have hne : σ i ≠ k := hk.symm
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · intro k _ hk
    have hne : σ.symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq σ).1 h)
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- A signed permutation matrix in `SL(n, K)` realizing the Weyl action `d ↦ d ∘ σ` on diagonal
matrices by conjugation with determinant `1`. -/
def signedPermSL (σ : Equiv.Perm (Fin n)) : SL(n, K) :=
  match n with
  | 0 => 1
  | m + 1 =>
    ⟨σ.permMatrix K *
        Matrix.diagonal (fun k : Fin (m + 1) ↦ if k = 0 then (Equiv.Perm.sign σ : K) else 1),
      by
        rw [Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal]
        have hprod : (∏ k : Fin (m + 1),
            (if k = 0 then (Equiv.Perm.sign σ : K) else 1)) = (Equiv.Perm.sign σ : K) := by
          rw [Finset.prod_eq_single 0]
          · simp
          · intro k _ hk
            simp [hk]
          · intro hmem
            exact (hmem (Finset.mem_univ 0)).elim
        rw [hprod, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one]⟩

/-- Inverse of `signedPermSL σ` as a matrix over `K`. -/
theorem coe_signedPermSL_inv (σ : Equiv.Perm (Fin n)) :
    (↑(signedPermSL (K := K) σ)⁻¹ : Matrix (Fin n) (Fin n) K) =
      match n with
      | 0 => 1
      | m + 1 =>
        Matrix.diagonal (fun k : Fin (m + 1) ↦ if k = 0 then (Equiv.Perm.sign σ : K) else 1) *
          (σ⁻¹).permMatrix K := by
  cases n with
  | zero =>
    change (↑(1 : SL(0, K))⁻¹ : Matrix (Fin 0) (Fin 0) K) = 1
    simp
  | succ m =>
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.diagonal (fun k ↦ if k = 0 then (Equiv.Perm.sign σ : K) else 1)
    have hD2 : D * D = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs
        · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        · exact mul_one 1
      · simp [D, hij]
    have hdet : (D * (σ⁻¹).permMatrix K).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, map_inv]
      have hprod : (∏ k : Fin (m + 1),
          (if k = 0 then (Equiv.Perm.sign σ : K) else 1)) = (Equiv.Perm.sign σ : K) := by
        rw [Finset.prod_eq_single 0]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      rw [hprod, ← Int.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Int.cast_one]
    let ginv : SL(m + 1, K) := ⟨D * (σ⁻¹).permMatrix K, hdet⟩
    have hmul : signedPermSL (K := K) σ * ginv = 1 := by
      apply Subtype.ext
      change (σ.permMatrix K * D) * (D * (σ⁻¹).permMatrix K) = 1
      rw [mul_assoc (σ.permMatrix K), ← mul_assoc D D, hD2, one_mul,
        ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    have hinv_eq : (signedPermSL (K := K) σ)⁻¹ = ginv :=
      inv_eq_of_mul_eq_one_right hmul
    exact congrArg Subtype.val hinv_eq

/-- Restricting `slConjAlgHom (signedPermSL σ) p` to diagonal matrices renames variables by `σ`. -/
theorem glRestrict_slConjAlgHom_signedPermSL (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n × Fin n) K) :
    glRestrict n K (slConjAlgHom (signedPermSL (K := K) σ) p) =
      MvPolynomial.rename σ (glRestrict n K p) := by
  change (glRestrict n K).comp (slConjAlgHom (signedPermSL (K := K) σ)) p =
    (MvPolynomial.rename σ).comp (glRestrict n K) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let dX : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K :=
      fun k ↦ MvPolynomial.X (σ k)
    have hmapC (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
        (M.map (MvPolynomial.C : K →+* MvPolynomial (Fin (m + 1) × Fin (m + 1)) K)).map
          (glRestrict (m + 1) K) =
          M.map (MvPolynomial.C : K →+* MvPolynomial (Fin (m + 1)) K) := by
      ext r c
      simp
    have hpermC (τ : Equiv.Perm (Fin (m + 1))) :
        (τ.permMatrix K).map (MvPolynomial.C : K →+* MvPolynomial (Fin (m + 1)) K) =
          τ.permMatrix (MvPolynomial (Fin (m + 1)) K) := by
      ext r c
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite MvPolynomial.C]
    let D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.diagonal fun k ↦ if k = 0 then (Equiv.Perm.sign σ : K) else 1
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) K) :=
      Matrix.diagonal fun k ↦ if k = 0 then MvPolynomial.C (Equiv.Perm.sign σ : K) else 1
    have hDC : D₀.map (MvPolynomial.C : K →+* MvPolynomial (Fin (m + 1)) K) = D := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp [D₀, D, apply_ite MvPolynomial.C]
      · simp [D₀, D, hrc]
    have hD_conj :
        D * Matrix.diagonal (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K) * D =
          Matrix.diagonal MvPolynomial.X := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        split_ifs
        · rw [mul_comm _ (MvPolynomial.X r), mul_assoc, ← map_mul, ← Int.cast_mul,
            ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, map_one, mul_one]
        · simp
      · simp [D, hrc]
    have hlhs :
        glRestrict (m + 1) K (slConjAlgHom (signedPermSL (K := K) σ) (MvPolynomial.X (i, j))) =
          Matrix.diagonal dX i j := by
      have hmat := congrArg (Matrix.map · (glRestrict (m + 1) K))
        (map_slConjAlgHom_genericMatrix (signedPermSL (K := K) σ))
      have hentry := congrFun₂ hmat i j
      simp only [Matrix.map_apply, genericMatrix_apply] at hentry
      rw [hentry]
      have hcoe_pos :
          (signedPermSL (K := K) σ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
            σ.permMatrix K * D₀ := rfl
      have hcoe_inv :
          (↑(signedPermSL (K := K) σ)⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
            D₀ * (σ⁻¹).permMatrix K := coe_signedPermSL_inv σ
      have hmul :
          (((signedPermSL (K := K) σ : Matrix _ _ K).map MvPolynomial.C *
              genericMatrix (m + 1) K *
              ((↑(signedPermSL (K := K) σ)⁻¹ : Matrix _ _ K).map MvPolynomial.C)).map
            (glRestrict (m + 1) K)) =
            Matrix.diagonal dX := by
        rw [matrix_map_mul_hom, matrix_map_mul_hom, hmapC, hmapC,
          map_glRestrict_genericMatrix, hcoe_pos, hcoe_inv,
          matrix_map_mul_hom, matrix_map_mul_hom, hpermC, hpermC, hDC]
        calc (σ.permMatrix _ * D) * Matrix.diagonal MvPolynomial.X * (D * (σ⁻¹).permMatrix _)
          _ = σ.permMatrix _ * (D * Matrix.diagonal MvPolynomial.X * D) * (σ⁻¹).permMatrix _ := by
              simp only [mul_assoc]
          _ = σ.permMatrix _ * Matrix.diagonal MvPolynomial.X * (σ⁻¹).permMatrix _ := by
              rw [hD_conj]
          _ = Matrix.diagonal dX := permMatrix_conj_diagonal σ MvPolynomial.X
      simpa using congrFun₂ hmul i j
    simp only [AlgHom.comp_apply, hlhs]
    by_cases hij : i = j
    · subst hij
      simp [dX]
    · simp [dX, hij]

/-- **Well-definedness for `SL_n`-invariants.** Over every commutative ring `K`, restricting an
`SL(n, K)`-conjugation-invariant polynomial on `gl_n(K)` to the diagonal Cartan subalgebra yields
an `S_n`-symmetric polynomial in `MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
theorem glRestrict_mem_symmetricSubalgebra_of_mem_slInvariants
    {p : MvPolynomial (Fin n × Fin n) K} (hp : p ∈ SLInvariants n K) :
    glRestrict n K p ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
  intro σ
  rw [← glRestrict_slConjAlgHom_signedPermSL σ p, hp (signedPermSL σ)]

/-- **Well-definedness of `gl_n` Chevalley restriction.** Over every commutative ring `K`,
restricting a `GL (Fin n) K`-conjugation-invariant polynomial on `gl_n(K)` to the diagonal Cartan
subalgebra yields an `S_n`-symmetric polynomial in `MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
theorem glRestrict_mem_symmetricSubalgebra
    {p : MvPolynomial (Fin n × Fin n) K} (hp : p ∈ GLInvariants n K) :
    glRestrict n K p ∈ MvPolynomial.symmetricSubalgebra (Fin n) K :=
  glRestrict_mem_symmetricSubalgebra_of_mem_slInvariants (glInvariants_le_slInvariants hp)

variable (n K) in
/-- The induced Chevalley restriction `K`-algebra homomorphism
`GLInvariants n K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
noncomputable def glChevalleyRestrictHom :
    GLInvariants n K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  ((glRestrict n K).comp (GLInvariants n K).val).codRestrict
    (MvPolynomial.symmetricSubalgebra (Fin n) K)
    fun p ↦ glRestrict_mem_symmetricSubalgebra p.2

@[simp]
theorem coe_glChevalleyRestrictHom_apply (p : GLInvariants n K) :
    (glChevalleyRestrictHom n K p : MvPolynomial (Fin n) K) = glRestrict n K p.1 :=
  rfl

variable (n K) in
/-- The induced restriction `K`-algebra homomorphism on `SL(n, K)`-invariants of `gl_n(K)`,
`SLInvariants n K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
noncomputable def slToCartanRestrictHom :
    SLInvariants n K →ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  ((glRestrict n K).comp (SLInvariants n K).val).codRestrict
    (MvPolynomial.symmetricSubalgebra (Fin n) K)
    fun p ↦ glRestrict_mem_symmetricSubalgebra_of_mem_slInvariants p.2

end ConjugationInvariants

/-! ### All-degree surjectivity via characteristic-polynomial coefficients -/

section Surjectivity

variable (n : ℕ) (K : Type*) [CommRing K]

/-- Mapping `(genericMatrix n K).charpoly` entrywise by `glConjAlgHom g` leaves it fixed. -/
theorem map_glConjAlgHom_charpoly {n : ℕ} {K : Type*} [CommRing K] (g : GL (Fin n) K) :
    (genericMatrix n K).charpoly.map (glConjAlgHom g).toRingHom =
      (genericMatrix n K).charpoly := by
  rw [← Matrix.charpoly_map]
  change ((genericMatrix n K).map (glConjAlgHom g)).charpoly = _
  rw [map_glConjAlgHom_genericMatrix, Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv : ((↑g⁻¹ : Matrix (Fin n) (Fin n) K).map
      (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K)) *
      ((g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) = 1 := by
    rw [← matrix_map_mul_hom, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp
    · simp [hrc]
  rw [hinv, one_mul]

/-- The `k`-th signed characteristic-polynomial coefficient `(-1)^k * coeff (n - k) (charpoly A)`
as an explicit polynomial function in `MvPolynomial (Fin n × Fin n) K`. For `k = 1` this is the
matrix trace, and for `k = n` this is the matrix determinant. -/
noncomputable def charpolyCoeffPoly (k : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  (-1 : MvPolynomial (Fin n × Fin n) K) ^ k * (genericMatrix n K).charpoly.coeff (n - k)

/-- Evaluating `charpolyCoeffPoly n K k` at `A : Matrix (Fin n) (Fin n) K` gives
`(-1)^k * A.charpoly.coeff (n - k)`. -/
@[simp]
theorem evalMatrix_charpolyCoeffPoly {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    evalMatrix A (charpolyCoeffPoly n K k) = (-1 : K) ^ k * A.charpoly.coeff (n - k) := by
  have hchar : (genericMatrix n K).charpoly.map (evalMatrix A).toRingHom = A.charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (map_evalMatrix_genericMatrix A)
  rw [charpolyCoeffPoly, map_mul, map_pow, map_neg, map_one]
  congr 1
  simpa [Polynomial.coeff_map] using congrArg (fun q : Polynomial K ↦ q.coeff (n - k)) hchar

/-- Every `charpolyCoeffPoly n K k` is `GL (Fin n) K`-conjugation invariant over every commutative
ring `K`. -/
theorem charpolyCoeffPoly_mem_glInvariants (k : ℕ) :
    charpolyCoeffPoly n K k ∈ GLInvariants n K := by
  intro g
  have hchar := map_glConjAlgHom_charpoly g
  rw [charpolyCoeffPoly, map_mul, map_pow, map_neg, map_one]
  congr 1
  simpa [Polynomial.coeff_map] using
    congrArg (fun q : Polynomial (MvPolynomial (Fin n × Fin n) K) ↦ q.coeff (n - k)) hchar

/-- For every `k ≤ n`, `charpolyCoeffPoly n K k` restricts on the diagonal Cartan subalgebra to the
`k`-th elementary symmetric polynomial `MvPolynomial.esymm (Fin n) K k`. -/
@[simp]
theorem glRestrict_charpolyCoeffPoly {n : ℕ} {K : Type*} [CommRing K] {k : ℕ} (hk : k ≤ n) :
    glRestrict n K (charpolyCoeffPoly n K k) = MvPolynomial.esymm (Fin n) K k := by
  have hchar : (genericMatrix n K).charpoly.map (glRestrict n K).toRingHom =
      (Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (map_glRestrict_genericMatrix n K)
  have hcoeff : glRestrict n K ((genericMatrix n K).charpoly.coeff (n - k)) =
      (Matrix.diagonal (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly.coeff
        (n - k) := by
    simpa [Polynomial.coeff_map] using
      congrArg (fun q : Polynomial (MvPolynomial (Fin n) K) ↦ q.coeff (n - k)) hchar
  rw [charpolyCoeffPoly, map_mul, map_pow, map_neg, map_one, hcoeff, Matrix.charpoly_diagonal]
  let s : Multiset (MvPolynomial (Fin n) K) := Finset.univ.val.map MvPolynomial.X
  have hcard : s.card = n := by simp [s]
  have hprod :
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) K))) =
        (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hk,
    MvPolynomial.esymm_eq_multiset_esymm, ← mul_assoc, ← mul_pow]
  simp [s]

/-- The `K`-algebra homomorphism `MvPolynomial (Fin n) K →ₐ[K] GLInvariants n K` sending `X i` to
the `(i + 1)`-st characteristic-polynomial invariant `charpolyCoeffPoly n K (i + 1)`. -/
noncomputable def glCharpolyLiftHom : MvPolynomial (Fin n) K →ₐ[K] GLInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨charpolyCoeffPoly n K (i.1 + 1), charpolyCoeffPoly_mem_glInvariants n K (i.1 + 1)⟩

/-- Composing `glCharpolyLiftHom n K` with `glChevalleyRestrictHom n K` equals Mathlib's
elementary-symmetric-polynomial map `MvPolynomial.esymmAlgHom (Fin n) K n`. -/
theorem glChevalleyRestrictHom_comp_glCharpolyLiftHom :
    (glChevalleyRestrictHom n K).comp (glCharpolyLiftHom n K) =
      MvPolynomial.esymmAlgHom (Fin n) K n := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp [glCharpolyLiftHom, MvPolynomial.esymmAlgHom,
    glRestrict_charpolyCoeffPoly (Nat.succ_le_of_lt i.2)]

/-- Explicit `K`-algebra section `MvPolynomial.symmetricSubalgebra (Fin n) K →ₐ[K] GLInvariants n K`
inverting `glChevalleyRestrictHom n K` on the right over every commutative ring `K`. -/
noncomputable def glChevalleySection :
    MvPolynomial.symmetricSubalgebra (Fin n) K →ₐ[K] GLInvariants n K :=
  (glCharpolyLiftHom n K).comp
    (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).symm.toAlgHom

@[simp]
theorem glChevalleyRestrictHom_comp_glChevalleySection :
    (glChevalleyRestrictHom n K).comp (glChevalleySection n K) = AlgHom.id K _ := by
  rw [glChevalleySection, ← AlgHom.comp_assoc, glChevalleyRestrictHom_comp_glCharpolyLiftHom]
  apply AlgHom.ext
  intro q
  exact (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).apply_symm_apply q

/-- **All-degree surjectivity of `gl_n` Chevalley restriction.** Over every commutative ring `K`
(and hence over every field `K` of arbitrary characteristic) and for every `n : ℕ`,
`glChevalleyRestrictHom n K` is surjective onto `MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
theorem glChevalleyRestrictHom_surjective :
    Function.Surjective (glChevalleyRestrictHom n K) := fun q ↦
  ⟨glChevalleySection n K q,
    AlgHom.congr_fun (glChevalleyRestrictHom_comp_glChevalleySection n K) q⟩

end Surjectivity

/-! ### All-degree injectivity over any infinite field via unipotent `SL_n` transvections -/

section InfiniteFieldInjectivity

/-- Every infinite type admits an injective tuple `Fin n → α` for every `n : ℕ`. -/
theorem exists_injective_fin {α : Type*} [Infinite α] (n : ℕ) :
    ∃ d : Fin n → α, Function.Injective d := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    classical
    obtain ⟨d₀, hd₀⟩ := ih
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (Finset.univ.image d₀)
    refine ⟨Fin.snoc d₀ a, fun i j hij ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        have hmem : a ∈ Finset.univ.image d₀ :=
          hij ▸ Finset.mem_image_of_mem d₀ (Finset.mem_univ j)
        exact (ha hmem).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        have hmem : a ∈ Finset.univ.image d₀ :=
          hij.symm ▸ Finset.mem_image_of_mem d₀ (Finset.mem_univ i)
        exact (ha hmem).elim
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hd₀ hij)

private noncomputable def offDiagList (n : ℕ) : List {ij : Fin n × Fin n // ij.1 ≠ ij.2} :=
  (Finset.univ : Finset {ij : Fin n × Fin n // ij.1 ≠ ij.2}).toList

private noncomputable def slTransvecProd {A : Type*} [CommRing A] {n : ℕ}
    (x : Fin n × Fin n → A) : SL(n, A) :=
  ((offDiagList n).map fun ij ↦ Matrix.SpecialLinearGroup.transvection ij.2 (x ij.1)).prod

private noncomputable def slConjDiagMap {A : Type*} [CommRing A] {n : ℕ}
    (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A :=
  (slTransvecProd x : Matrix (Fin n) (Fin n) A) *
    Matrix.diagonal (fun k ↦ x (k, k)) *
    (↑(slTransvecProd x)⁻¹ : Matrix (Fin n) (Fin n) A)

private noncomputable def slConjDiagPoly (n : ℕ) (K : Type*) [CommRing K] :
    Fin n × Fin n → MvPolynomial (Fin n × Fin n) K :=
  fun ij ↦ slConjDiagMap (MvPolynomial.X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K)
    ij.1 ij.2

private theorem aeval_slConjDiagPoly {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n × Fin n → A) (ij : Fin n × Fin n) :
    MvPolynomial.aeval x (slConjDiagPoly n K ij) = slConjDiagMap x ij.1 ij.2 := by
  let φ : MvPolynomial (Fin n × Fin n) K →+* A := (MvPolynomial.aeval x).toRingHom
  change φ (slConjDiagMap MvPolynomial.X ij.1 ij.2) = slConjDiagMap x ij.1 ij.2
  have htrans :
      Matrix.SpecialLinearGroup.map φ (slTransvecProd MvPolynomial.X) = slTransvecProd x := by
    dsimp only [slTransvecProd]
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun uv _ ↦ ?_)
    apply Subtype.ext
    change φ.mapMatrix ((1 : Matrix _ _ _) + Matrix.single uv.1.1 uv.1.2 (MvPolynomial.X uv.1)) =
      (1 : Matrix _ _ _) + Matrix.single uv.1.1 uv.1.2 (x uv.1)
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single, Matrix.of_apply, map_add, φ]
    split_ifs <;> simp
  have hinv : Matrix.SpecialLinearGroup.map φ (slTransvecProd MvPolynomial.X)⁻¹ =
      (slTransvecProd x)⁻¹ := by
    rw [map_inv, htrans]
  have hmat : (slConjDiagMap MvPolynomial.X).map φ = slConjDiagMap x := by
    dsimp only [slConjDiagMap]
    rw [matrix_map_mul_hom, matrix_map_mul_hom]
    congr 1
    · congr 1
      · exact congrArg Subtype.val htrans
      · ext r c
        simp only [Matrix.map_apply, Matrix.diagonal_apply, φ]
        split_ifs <;> simp
    · exact congrArg Subtype.val hinv
  exact congrFun₂ hmat ij.1 ij.2

/-- Over the dual numbers `TrivSqZeroExt K K`, a product of `1 + inr • M_r` equals
`1 + inr • ∑ M_r` because `inr * inr = 0`. -/
private theorem list_prod_one_add_inr_matrix {K : Type*} [CommRing K] {n : ℕ}
    (L : List (Matrix (Fin n) (Fin n) K)) :
    (L.map fun M ↦ (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
        M.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)).prod =
      (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
        L.sum.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) := by
  induction L with
  | nil =>
    refine Matrix.ext fun r c ↦ ?_
    simp
  | cons M L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons]
    refine Matrix.ext fun r c ↦ ?_
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.map_apply]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have hzero : ∑ k : Fin n,
        (TrivSqZeroExt.inr (M r k) : TrivSqZeroExt K K) * TrivSqZeroExt.inr (L.sum k c) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _
    rw [hzero, add_zero]
    simp
    abel

/-- **All-degree injectivity for `SL(n, K)`-invariants on `gl_n(K)` over any infinite field `K`.**
No algebraic-closure or characteristic assumption is needed: any `SL(n, K)`-conjugation-invariant
polynomial on `Matrix (Fin n) (Fin n) K` that vanishes on diagonal matrices is identically zero. -/
theorem eq_zero_of_mem_slInvariants_of_glRestrict_eq_zero {K : Type*} [Field K] [Infinite K]
    {n : ℕ} {p : MvPolynomial (Fin n × Fin n) K} (hp : p ∈ SLInvariants n K)
    (h0 : glRestrict n K p = 0) : p = 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_injective_fin (α := K) n
  let v : Fin n × Fin n → K := fun ij ↦ if ij.1 = ij.2 then d ij.1 else 0
  have hJac : (TauCeti.jacobiMatrixAt (slConjDiagPoly n K) v).mulVec.Surjective := by
    intro y
    let w : Fin n × Fin n → K := fun ij ↦
      if ij.1 = ij.2 then y ij else y ij * (d ij.2 - d ij.1)⁻¹
    refine ⟨w, funext fun ⟨r, c⟩ ↦ ?_⟩
    rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, aeval_slConjDiagPoly]
    let f : Fin n × Fin n → TrivSqZeroExt K K :=
      fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)
    let U : Matrix (Fin n) (Fin n) K :=
      ((offDiagList n).map fun ij ↦ Matrix.single ij.1.1 ij.1.2 (w ij.1)).sum
    have hU_entry (a b : Fin n) : U a b = if a = b then 0 else w (a, b) := by
      dsimp only [U, offDiagList]
      rw [Finset.sum_map_toList, Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun uv _ ↦ ?_
        have hne : ¬(uv.1.1 = a ∧ uv.1.2 = a) := fun h ↦ uv.2 (h.1.trans h.2.symm)
        simp [Matrix.single, hne]
      · simp only [hab, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
        · simp [Matrix.single]
        · rintro uv _ huv
          have hne : ¬(uv.1.1 = a ∧ uv.1.2 = b) := fun h ↦
            huv (Subtype.ext (Prod.ext h.1 h.2))
          simp [Matrix.single, hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
    have htrans_val :
        (slTransvecProd f : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) =
          (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
            U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) := by
      have hcoe : (slTransvecProd f : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) =
          (((offDiagList n).map fun ij ↦
            (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
              (Matrix.single ij.1.1 ij.1.2 (w ij.1)).map
                (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)).prod) := by
        rw [slTransvecProd, ← Matrix.SpecialLinearGroup.coeMonoidHom_apply, map_list_prod,
          List.map_map]
        refine congrArg List.prod (List.map_congr_left fun uv _ ↦ ?_)
        refine Matrix.ext fun a b ↦ ?_
        simp only [Function.comp_apply, Matrix.SpecialLinearGroup.coeMonoidHom_apply,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.single, Matrix.of_apply, f, v, uv.2, ↓reduceIte]
        split_ifs <;> simp
      have hlist :
          ((offDiagList n).map fun ij ↦
            (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
              (Matrix.single ij.1.1 ij.1.2 (w ij.1)).map
                (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) =
            (((offDiagList n).map fun ij ↦ Matrix.single ij.1.1 ij.1.2 (w ij.1)).map fun M ↦
              (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
                M.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) := by
        rw [List.map_map]
        rfl
      rw [hcoe, hlist, list_prod_one_add_inr_matrix]
    have htrans_inv :
        (↑(slTransvecProd f)⁻¹ : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) =
          (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) -
            U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) := by
      have hmul1 :
          ((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
              U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) *
            ((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) -
              U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) = 1 := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.map_apply]
        have hsq : ∑ k : Fin n,
            (TrivSqZeroExt.inr (U a k) : TrivSqZeroExt K K) * TrivSqZeroExt.inr (U k b) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _
        simp only [add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsq]
        simp
      have hleft :
          (↑(slTransvecProd f)⁻¹ : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) *
            (slTransvecProd f : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      calc (↑(slTransvecProd f)⁻¹ : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K))
        _ = (↑(slTransvecProd f)⁻¹ : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) *
              (((1 : Matrix _ _ _) + U.map TrivSqZeroExt.inr) *
                ((1 : Matrix _ _ _) - U.map TrivSqZeroExt.inr)) := by
            rw [hmul1]
            exact (Matrix.mul_one _).symm
        _ = ((↑(slTransvecProd f)⁻¹ : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) *
              (slTransvecProd f : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K))) *
              ((1 : Matrix _ _ _) - U.map TrivSqZeroExt.inr) := by
            rw [htrans_val, mul_assoc]
        _ = (1 : Matrix _ _ _) - U.map TrivSqZeroExt.inr := by
            rw [hleft]
            exact Matrix.one_mul _
    have hdual_triple (a1 b1 a2 b2 a3 b3 : K) :
        (((TrivSqZeroExt.inl a1 + TrivSqZeroExt.inr b1 : TrivSqZeroExt K K) *
            (TrivSqZeroExt.inl a2 + TrivSqZeroExt.inr b2)) *
          (TrivSqZeroExt.inl a3 - TrivSqZeroExt.inr b3)).snd =
          a1 * b2 * a3 + b1 * a2 * a3 - a1 * a2 * b3 := by
      simp
      ring
    have hone_inl (a b : Fin n) :
        ((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) a b) =
          TrivSqZeroExt.inl (if a = b then (1 : K) else 0) := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    dsimp only [slConjDiagMap]
    rw [htrans_val, htrans_inv, Matrix.mul_apply, TrivSqZeroExt.snd_sum]
    have hsum_eq :
        (∑ k : Fin n,
          ((((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
                U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) *
              Matrix.diagonal (fun k ↦ f (k, k))) r k *
            (((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) -
                U.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) k c)).snd) =
          ∑ k : Fin n,
            ((if r = k then (1 : K) else 0) * w (k, k) * (if k = c then 1 else 0) +
              U r k * d k * (if k = c then 1 else 0) -
              (if r = k then 1 else 0) * d k * U k c) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.sub_apply, hone_inl r k, hone_inl k c,
        Matrix.map_apply, Matrix.map_apply]
      have hfk : f (k, k) = TrivSqZeroExt.inl (d k) + TrivSqZeroExt.inr (w (k, k)) := by
        simp [f, v]
      rw [hfk]
      exact hdual_triple _ _ _ _ _ _
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 :
        (∑ k : Fin n, (if r = k then (1 : K) else 0) * w (k, k) * (if k = c then 1 else 0)) =
          if r = c then w (r, r) else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr.symm]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    have hs2 :
        (∑ k : Fin n, U r k * d k * (if k = c then (1 : K) else 0)) = U r c * d c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc]
      · intro hmem; exact (hmem (Finset.mem_univ c)).elim
    have hs3 :
        (∑ k : Fin n, (if r = k then (1 : K) else 0) * d k * U k c) = d r * U r c := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr.symm]
      · intro hmem; exact (hmem (Finset.mem_univ r)).elim
    rw [hs1, hs2, hs3]
    by_cases hrc : r = c
    · subst hrc
      simp [hU_entry, w]
    · have hdiff : d c - d r ≠ 0 := sub_ne_zero.2 (hd.ne (Ne.symm hrc))
      simp only [hrc, ↓reduceIte, zero_add, hU_entry, w]
      calc y (r, c) * (d c - d r)⁻¹ * d c - d r * (y (r, c) * (d c - d r)⁻¹)
        _ = y (r, c) * ((d c - d r)⁻¹ * (d c - d r)) := by ring
        _ = y (r, c) := by rw [inv_mul_cancel₀ hdiff, mul_one]
  refine TauCeti.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt hJac fun x ↦ ?_
  have heval : (fun ij ↦ MvPolynomial.eval x (slConjDiagPoly n K ij)) =
      fun ij ↦ slConjDiagMap x ij.1 ij.2 := by
    ext ij
    rw [← MvPolynomial.aeval_eq_eval, aeval_slConjDiagPoly]
  rw [heval, ← evalMatrix_eq_eval, slConjDiagMap, ← evalMatrix_slConjAlgHom, hp (slTransvecProd x),
    ← eval_glRestrict, h0, map_zero]

/-- **All-degree injectivity of `gl_n` Chevalley restriction over any infinite field `K`.** -/
theorem eq_zero_of_mem_glInvariants_of_glRestrict_eq_zero {K : Type*} [Field K] [Infinite K]
    {n : ℕ} {p : MvPolynomial (Fin n × Fin n) K} (hp : p ∈ GLInvariants n K)
    (h0 : glRestrict n K p = 0) : p = 0 :=
  eq_zero_of_mem_slInvariants_of_glRestrict_eq_zero (glInvariants_le_slInvariants hp) h0

/-- Over any infinite field `K`, `glChevalleyRestrictHom n K` is injective in all degrees. -/
theorem glChevalleyRestrictHom_injective {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    Function.Injective (glChevalleyRestrictHom n K) := fun p q h ↦
  Subtype.ext <| sub_eq_zero.1 <|
    eq_zero_of_mem_glInvariants_of_glRestrict_eq_zero ((GLInvariants n K).sub_mem p.2 q.2) <| by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h

/-- **All-degree Chevalley restriction `K`-algebra isomorphism for `gl_n(K)` over any infinite
field `K`** (with zero characteristic restriction). -/
noncomputable def glChevalleyRestrictEquivOfInfinite (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    GLInvariants n K ≃ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  AlgEquiv.ofBijective (glChevalleyRestrictHom n K)
    ⟨glChevalleyRestrictHom_injective n, glChevalleyRestrictHom_surjective n K⟩

/-- **Pointwise-evaluation `GL_n(K)`-invariant Chevalley restriction `AlgEquiv`** over any infinite
field `K`. -/
noncomputable def glPointwiseChevalleyRestrictEquivOfInfinite (n : ℕ) (K : Type*)
    [Field K] [Infinite K] :
    GLPointwiseInvariants n K ≃ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  (Subalgebra.equivOfEq _ _ (glInvariants_eq_glPointwiseInvariants (n := n) (K := K)).symm).trans
    (glChevalleyRestrictEquivOfInfinite n K)

/-- Over any infinite field `K`, `SL(n, K)`-conjugation invariants and `GL (Fin n) K`-conjugation
invariants on `gl_n(K)` coincide in all degrees. -/
theorem slInvariants_eq_glInvariants (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    SLInvariants n K = GLInvariants n K := by
  refine le_antisymm (fun p hp ↦ ?_) glInvariants_le_slInvariants
  let q : MvPolynomial.symmetricSubalgebra (Fin n) K :=
    ⟨glRestrict n K p, glRestrict_mem_symmetricSubalgebra_of_mem_slInvariants hp⟩
  obtain ⟨p', hp'⟩ := glChevalleyRestrictHom_surjective n K q
  have hzero : p - p'.1 = 0 :=
    eq_zero_of_mem_slInvariants_of_glRestrict_eq_zero
      ((SLInvariants n K).sub_mem hp (glInvariants_le_slInvariants p'.2))
      (by
        rw [map_sub, sub_eq_zero]
        exact (congrArg Subtype.val hp').symm)
  rw [sub_eq_zero.1 hzero]
  exact p'.2

/-- **Chevalley–Shephard–Todd polynomiality for `gl_n(K)`.** Over any infinite field `K`, the
`GL_n(K)`-invariant algebra `GLInvariants n K` is freely generated as a polynomial `K`-algebra by
the `n` characteristic-polynomial coefficients
`charpolyCoeffPoly n K 1, …, charpolyCoeffPoly n K n`. -/
noncomputable def glInvariantsFreePolyEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    MvPolynomial (Fin n) K ≃ₐ[K] GLInvariants n K :=
  (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).trans
    (glChevalleyRestrictEquivOfInfinite n K).symm

end InfiniteFieldInjectivity

/-! ### Distinct-eigenvalue diagonalizability and discriminant Zariski density over `IsAlgClosed` -/

section AlgClosedSpectral

/-- Every root `μ` of `A.charpoly` over a field `K` admits a nonzero eigenvector of `A.mulVecLin`. -/
theorem exists_eigenvector_of_isRoot_charpoly {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {μ : K} (hμ : A.charpoly.IsRoot μ) :
    ∃ v : Fin n → K, Module.End.HasEigenvector A.mulVecLin μ v := by
  have hdet : (Matrix.scalar (Fin n) μ - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hμ
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, Module.End.mem_eigenspace_iff.2 ?_, hv0⟩
  have hsc : Matrix.scalar (Fin n) μ *ᵥ v = μ • v := by simp
  rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at hmul
  exact hmul.symm

/-- **Diagonalizability of matrices with `n` distinct eigenvalues.** Over any field `K`, if
`d : Fin n → K` is injective and every `d i` is a root of `A.charpoly`, then `A` is
`GL (Fin n) K`-conjugate to `Matrix.diagonal d`. -/
theorem exists_gl_conj_diagonal_of_distinct_roots {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : Fin n → K} (hd : Function.Injective d)
    (hroot : ∀ i, A.charpoly.IsRoot (d i)) :
    ∃ g : GL (Fin n) K,
      (g : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = A := by
  choose v hv using fun i ↦ exists_eigenvector_of_isRoot_charpoly A (hroot i)
  let e : Fin n ≃ Set.range d := Equiv.ofInjective d hd
  have hli_range : LinearIndependent K (fun x : Set.range d ↦ v (e.symm x)) :=
    Module.End.eigenvectors_linearIndependent A.mulVecLin (Set.range d)
      (fun x ↦ v (e.symm x)) (fun x ↦ by
        have hx : d (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
        simpa [hx] using hv (e.symm x))
  have hli : LinearIndependent K v := by
    simpa [Function.comp_def] using hli_range.comp e e.injective
  let P : Matrix (Fin n) (Fin n) K := (Matrix.of v)ᵀ
  have hPt : IsUnit (Matrix.of v) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of v)).1 hli
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 <| by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det (Matrix.of v)).1 hPt
  let g : GL (Fin n) K := hP.unit
  have hAP : A * P = P * Matrix.diagonal d := by
    ext r c
    have hvc : A *ᵥ v c = d c • v c := Module.End.mem_eigenspace_iff.1 (hv c).1
    have hr := congrFun hvc r
    rw [Matrix.mul_diagonal]
    simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hr
  refine ⟨g, ?_⟩
  change P * Matrix.diagonal d * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = A
  rw [← hAP, mul_assoc]
  change A * ((g : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) = A
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- The characteristic-polynomial discriminant polynomial on `gl_n(K)`: `1` when `n = 0`, and
`Res(charpoly, derivative charpoly)` of degree `(n, n - 1)` when `n ≥ 1`. -/
noncomputable def charpolyDiscPoly (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n × Fin n) K :=
  if n = 0 then 1
  else Polynomial.resultant (genericMatrix n K).charpoly
    (Polynomial.derivative (genericMatrix n K).charpoly) n (n - 1)

/-- Evaluating `charpolyDiscPoly n K` at `A : Matrix (Fin n) (Fin n) K` gives `1` for `n = 0` and
`Polynomial.resultant A.charpoly (Polynomial.derivative A.charpoly) n (n - 1)` for `n ≥ 1`. -/
theorem evalMatrix_charpolyDiscPoly {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    evalMatrix A (charpolyDiscPoly n K) =
      if n = 0 then 1
      else Polynomial.resultant A.charpoly (Polynomial.derivative A.charpoly) n (n - 1) := by
  unfold charpolyDiscPoly
  split_ifs with hn
  · simp
  · have hchar : (genericMatrix n K).charpoly.map (evalMatrix A).toRingHom = A.charpoly := by
      rw [← Matrix.charpoly_map]
      exact congrArg Matrix.charpoly (map_evalMatrix_genericMatrix A)
    have hderiv :
        (Polynomial.derivative (genericMatrix n K).charpoly).map (evalMatrix A).toRingHom =
          Polynomial.derivative A.charpoly := by
      rw [← Polynomial.derivative_map, hchar]
    change (evalMatrix A).toRingHom _ = _
    rw [← Polynomial.resultant_map_map, hchar, hderiv]

/-- `charpolyDiscPoly n K` is `GL (Fin n) K`-conjugation invariant. -/
theorem charpolyDiscPoly_mem_glInvariants (n : ℕ) (K : Type*) [CommRing K] :
    charpolyDiscPoly n K ∈ GLInvariants n K := by
  intro g
  unfold charpolyDiscPoly
  split_ifs with hn
  · simp
  · have hchar := map_glConjAlgHom_charpoly g
    have hderiv :
        (Polynomial.derivative (genericMatrix n K).charpoly).map (glConjAlgHom g).toRingHom =
          Polynomial.derivative (genericMatrix n K).charpoly := by
      rw [← Polynomial.derivative_map, hchar]
    change (glConjAlgHom g).toRingHom _ = _
    rw [← Polynomial.resultant_map_map, hchar, hderiv]

/-- Over a field `K`, for `n ≥ 1`, `evalMatrix A (charpolyDiscPoly n K) ≠ 0` if and only if
`A.charpoly` is separable. -/
theorem evalMatrix_charpolyDiscPoly_ne_zero_iff_separable {K : Type*} [Field K] {n : ℕ}
    (hn : n ≠ 0) (A : Matrix (Fin n) (Fin n) K) :
    evalMatrix A (charpolyDiscPoly n K) ≠ 0 ↔ A.charpoly.Separable := by
  rw [evalMatrix_charpolyDiscPoly]
  simp only [hn, ↓reduceIte]
  set f : Polynomial K := A.charpoly
  have hmon : f.Monic := Matrix.charpoly_monic A
  have hdeg : f.natDegree = n := by
    simp [f, Matrix.charpoly_natDegree_eq_dim]
  by_cases hd0 : Polynomial.derivative f = 0
  · rw [hd0, Polynomial.resultant_zero_right, zero_pow hn, zero_mul]
    refine ⟨fun h ↦ (h rfl).elim, fun hsep ↦ ?_⟩
    have hu : IsUnit f := isCoprime_zero_right.1 (hd0 ▸ hsep)
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hd_lt : (Polynomial.derivative f).natDegree < f.natDegree :=
      Polynomial.natDegree_derivative_lt (hdeg.symm ▸ hn)
    have hd_le : (Polynomial.derivative f).natDegree ≤ n - 1 := by omega
    have hres :
        Polynomial.resultant f (Polynomial.derivative f) n (n - 1) =
          Polynomial.resultant f (Polynomial.derivative f) := by
      have h1 : n - 1 = (Polynomial.derivative f).natDegree +
          ((n - 1) - (Polynomial.derivative f).natDegree) :=
        (Nat.add_sub_of_le hd_le).symm
      calc Polynomial.resultant f (Polynomial.derivative f) n (n - 1)
        _ = Polynomial.resultant f (Polynomial.derivative f) f.natDegree
              ((Polynomial.derivative f).natDegree +
                ((n - 1) - (Polynomial.derivative f).natDegree)) := by
            rw [hdeg, ← h1]
        _ = f.coeff f.natDegree ^ ((n - 1) - (Polynomial.derivative f).natDegree) *
              Polynomial.resultant f (Polynomial.derivative f) :=
            Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl
        _ = Polynomial.resultant f (Polynomial.derivative f) := by
            rw [← Polynomial.leadingCoeff, hmon.leadingCoeff, one_pow, one_mul]
    rw [hres, ne_eq, Polynomial.resultant_eq_zero_iff, not_and, not_not]
    exact ⟨fun h ↦ h (Or.inl hmon.ne_zero), fun hsep _ ↦ hsep⟩

/-- Over any field `K`, the product of distinct linear factors `X - C (d i)` is separable. -/
theorem separable_prod_X_sub_C_of_injective {K : Type*} [Field K] {n : ℕ}
    {d : Fin n → K} (hd : Function.Injective d) :
    Polynomial.Separable (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) := by
  classical
  suffices ∀ s : Finset (Fin n),
      Polynomial.Separable (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    refine (Polynomial.separable_X_sub_C (x := d a)).mul ih ?_
    rw [← Polynomial.isUnit_resultant_iff_isCoprime (Polynomial.monic_X_sub_C (d a)),
      Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl,
      Polynomial.eval_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro b hbs
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun h ↦ has (hd h ▸ hbs)

/-- Over any infinite field `K` (of arbitrary characteristic), `charpolyDiscPoly n K` is a nonzero
polynomial on `gl_n(K)` for every `n : ℕ`. -/
theorem charpolyDiscPoly_ne_zero (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    charpolyDiscPoly n K ≠ 0 := by
  by_cases hn : n = 0
  · simp [charpolyDiscPoly, hn]
  · obtain ⟨d, hd⟩ := exists_injective_fin (α := K) n
    intro h0
    have hev : evalMatrix (Matrix.diagonal d) (charpolyDiscPoly n K) = 0 := by
      rw [h0, map_zero]
    have hsep : (Matrix.diagonal d).charpoly.Separable := by
      rw [Matrix.charpoly_diagonal]
      exact separable_prod_X_sub_C_of_injective hd
    exact (evalMatrix_charpolyDiscPoly_ne_zero_iff_separable hn (Matrix.diagonal d)).2 hsep hev

/-- Over an algebraically closed field `K`, every matrix `A` in the principal open set
`{A | evalMatrix A (charpolyDiscPoly n K) ≠ 0}` has `n` distinct eigenvalues and is
`GL (Fin n) K`-conjugate to a diagonal matrix. -/
theorem exists_gl_conj_diagonal_of_evalMatrix_charpolyDiscPoly_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hdisc : evalMatrix A (charpolyDiscPoly n K) ≠ 0) :
    ∃ (g : GL (Fin n) K) (d : Fin n → K), Function.Injective d ∧
      (g : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = A := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    ext i
    exact Fin.elim0 i
  · have hsep : A.charpoly.Separable :=
      (evalMatrix_charpolyDiscPoly_ne_zero_iff_separable hn A).1 hdisc
    have hsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
    have hnodup : A.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
    have hcard_roots : A.charpoly.roots.card = n := by
      rw [← hsplits.natDegree_eq_card_roots]
      simp [Matrix.charpoly_natDegree_eq_dim]
    have hcard_finset : A.charpoly.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    let e : Fin n ≃ A.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by simp [hcard_finset])).symm
    let d : Fin n → K := fun i ↦ (e i).1
    have hd : Function.Injective d := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hroot (i : Fin n) : A.charpoly.IsRoot (d i) := by
      have hmem : d i ∈ A.charpoly.roots := Multiset.mem_toFinset.1 (e i).2
      exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).1 hmem
    obtain ⟨g, hg⟩ := exists_gl_conj_diagonal_of_distinct_roots A hd hroot
    exact ⟨g, d, hd, hg⟩

/-- **Spectral Zariski-density proof of Chevalley injectivity over `IsAlgClosed`.** Every
`GL (Fin n) K`-invariant polynomial vanishing on all diagonal matrices vanishes on the nonempty
principal open set `{disc ≠ 0}`, so `p * charpolyDiscPoly n K = 0` in the integral domain
`MvPolynomial (Fin n × Fin n) K`, forcing `p = 0`. -/
theorem eq_zero_of_mem_glInvariants_of_glRestrict_eq_zero_algClosed
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {p : MvPolynomial (Fin n × Fin n) K}
    (hp : p ∈ GLInvariants n K) (h0 : glRestrict n K p = 0) : p = 0 := by
  have hprod : p * charpolyDiscPoly n K = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero]
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x (i, j)
    have hx : (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) = x := funext fun ⟨_, _⟩ ↦ rfl
    rw [← hx, ← evalMatrix_eq_eval, map_mul]
    by_cases hdisc : evalMatrix A (charpolyDiscPoly n K) = 0
    · rw [hdisc, mul_zero]
    · obtain ⟨g, d, -, hA⟩ :=
        exists_gl_conj_diagonal_of_evalMatrix_charpolyDiscPoly_ne_zero hdisc
      have hpA : evalMatrix A p = 0 := by
        rw [← hA, ← evalMatrix_glConjAlgHom, hp g, ← eval_glRestrict, h0, map_zero]
      rw [hpA, zero_mul]
  exact (mul_eq_zero.1 hprod).resolve_right (charpolyDiscPoly_ne_zero n K)

/-- **All-degree Chevalley restriction `K`-algebra isomorphism for `gl_n(K)` over any
algebraically closed field `K`** (valid for every `n : ℕ` and every characteristic). -/
noncomputable def glChevalleyRestrictEquiv (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    GLInvariants n K ≃ₐ[K] MvPolynomial.symmetricSubalgebra (Fin n) K :=
  AlgEquiv.ofBijective (glChevalleyRestrictHom n K)
    ⟨fun p q h ↦ Subtype.ext <| sub_eq_zero.1 <|
      eq_zero_of_mem_glInvariants_of_glRestrict_eq_zero_algClosed
        ((GLInvariants n K).sub_mem p.2 q.2)
        (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h),
     glChevalleyRestrictHom_surjective n K⟩

end AlgClosedSpectral

/-! ### All-degree Chevalley restriction isomorphism for `sl_n(K)` when `¬ (ringChar K ∣ n)` -/

section SpecialLinearLieAlgebra

/-- The trace linear form `∑ i, X (i, i)` on `gl_n(K)`. -/
noncomputable def tracePoly (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin n × Fin n) K :=
  ∑ i : Fin n, MvPolynomial.X (i, i)

/-- The Cartan trace linear form `∑ i, X i` defining the traceless Cartan hyperplane `t₀ ⊂ K^n`. -/
noncomputable def cartanTracePoly (n : ℕ) (K : Type*) [CommSemiring K] : MvPolynomial (Fin n) K :=
  ∑ i : Fin n, MvPolynomial.X i

@[simp]
theorem evalMatrix_tracePoly {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin n) (Fin n) K) :
    evalMatrix A (tracePoly n K) = A.trace := by
  simp [tracePoly, Matrix.trace]

@[simp]
theorem glRestrict_tracePoly (n : ℕ) (K : Type*) [CommSemiring K] :
    glRestrict n K (tracePoly n K) = cartanTracePoly n K := by
  simp [tracePoly, cartanTracePoly]

/-- `slConjAlgHom g` fixes `tracePoly n K` for every `g : SL(n, K)`. -/
@[simp]
theorem slConjAlgHom_tracePoly {n : ℕ} {K : Type*} [CommRing K] (g : SL(n, K)) :
    slConjAlgHom g (tracePoly n K) = tracePoly n K := by
  have htr : ((genericMatrix n K).map (slConjAlgHom g)).trace =
      slConjAlgHom g (tracePoly n K) := by
    simp [tracePoly, Matrix.trace]
  rw [← htr, map_slConjAlgHom_genericMatrix, Matrix.trace_mul_comm, ← mul_assoc]
  have hinv : ((↑g⁻¹ : Matrix (Fin n) (Fin n) K).map
      (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K)) *
      ((g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C) = 1 := by
    rw [← matrix_map_mul_hom, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp
    · simp [hrc]
  rw [hinv, one_mul]
  simp [tracePoly, Matrix.trace]

/-- `MvPolynomial.rename σ` fixes `cartanTracePoly n K` for every `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem rename_cartanTracePoly {n : ℕ} {K : Type*} [CommSemiring K]
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (cartanTracePoly n K) = cartanTracePoly n K := by
  simp only [cartanTracePoly, map_sum, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ MvPolynomial.X

/-- The affine coordinate ring `K[sl_n]` of the traceless matrix Lie algebra `sl_n(K)`. -/
abbrev SLLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Fin n × Fin n) K ⧸ Ideal.span {tracePoly n K}

/-- The affine coordinate ring `K[t₀]` of the traceless Cartan hyperplane `∑ x_i = 0`. -/
abbrev SLCartanCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Fin n) K ⧸ Ideal.span {cartanTracePoly n K}

/-- Pointwise evaluation of a polynomial function `f : SLLieCoordRing n K` at a traceless matrix
`A ∈ sl_n(K)` (`A.trace = 0`). -/
noncomputable def evalSLMatrix {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (hA : A.trace = 0) : SLLieCoordRing n K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Ideal.span {tracePoly n K}) (evalMatrix A) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (evalMatrix A).toRingHom)).2
      (by rintro _ rfl; change evalMatrix A (tracePoly n K) = 0; rw [evalMatrix_tracePoly, hA]) ha

@[simp]
theorem evalSLMatrix_mk {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (hA : A.trace = 0) (p : MvPolynomial (Fin n × Fin n) K) :
    evalSLMatrix A hA (Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p) = evalMatrix A p :=
  rfl

/-- Pointwise evaluation of a polynomial function `f : SLCartanCoordRing n K` at a traceless
Cartan vector `d : Fin n → K` (`∑ i, d i = 0`). -/
noncomputable def evalSLCartan {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n → K) (hd : ∑ i : Fin n, d i = 0) : SLCartanCoordRing n K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Ideal.span {cartanTracePoly n K}) (MvPolynomial.aeval d) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval d).toRingHom)).2
      (by
        rintro _ rfl
        change MvPolynomial.aeval d (cartanTracePoly n K) = 0
        simpa [cartanTracePoly] using hd) ha

@[simp]
theorem evalSLCartan_mk {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n → K) (hd : ∑ i : Fin n, d i = 0) (q : MvPolynomial (Fin n) K) :
    evalSLCartan d hd (Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) q) =
      MvPolynomial.aeval d q :=
  rfl

/-- The `SL(n, K)`-conjugation action on the coordinate ring `SLLieCoordRing n K` of `sl_n(K)`. -/
noncomputable def slLieConjAlgHom {n : ℕ} {K : Type*} [CommRing K] (g : SL(n, K)) :
    SLLieCoordRing n K →ₐ[K] SLLieCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (Ideal.span {tracePoly n K})).comp (slConjAlgHom g)
  Ideal.Quotient.liftₐ (Ideal.span {tracePoly n K}) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ rfl
        change Ideal.Quotient.mk (Ideal.span {tracePoly n K}) (slConjAlgHom g (tracePoly n K)) = 0
        rw [slConjAlgHom_tracePoly, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)) ha

@[simp]
theorem slLieConjAlgHom_mk {n : ℕ} {K : Type*} [CommRing K] (g : SL(n, K))
    (p : MvPolynomial (Fin n × Fin n) K) :
    slLieConjAlgHom g (Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p) =
      Ideal.Quotient.mk (Ideal.span {tracePoly n K}) (slConjAlgHom g p) :=
  rfl

/-- The `S_n`-permutation action on the coordinate ring `SLCartanCoordRing n K` of the traceless
Cartan hyperplane. -/
noncomputable def slCartanRename {n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n)) :
    SLCartanCoordRing n K →ₐ[K] SLCartanCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (Ideal.span {cartanTracePoly n K})).comp (MvPolynomial.rename σ)
  Ideal.Quotient.liftₐ (Ideal.span {cartanTracePoly n K}) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ rfl
        change Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K})
          (MvPolynomial.rename σ (cartanTracePoly n K)) = 0
        rw [rename_cartanTracePoly, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)) ha

@[simp]
theorem slCartanRename_mk {n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n))
    (q : MvPolynomial (Fin n) K) :
    slCartanRename σ (Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) q) =
      Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) (MvPolynomial.rename σ q) :=
  rfl

/-- The `K`-subalgebra of `SL(n, K)`-conjugation-invariant polynomial functions on `sl_n(K)`. -/
noncomputable def SLLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SLLieCoordRing n K) where
  carrier := {f | ∀ g : SL(n, K), slLieConjAlgHom g f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- The `K`-subalgebra of `S_n`-invariant polynomial functions on the traceless Cartan hyperplane
`∑ x_i = 0`. -/
noncomputable def SLCartanWeylInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SLCartanCoordRing n K) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), slCartanRename σ f = f}
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Restriction of polynomial functions from `sl_n(K)` to the traceless diagonal Cartan
hyperplane. -/
noncomputable def slRestrict (n : ℕ) (K : Type*) [CommRing K] :
    SLLieCoordRing n K →ₐ[K] SLCartanCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (Ideal.span {cartanTracePoly n K})).comp (glRestrict n K)
  Ideal.Quotient.liftₐ (Ideal.span {tracePoly n K}) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ rfl
        change Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K})
          (glRestrict n K (tracePoly n K)) = 0
        rw [glRestrict_tracePoly, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)) ha

@[simp]
theorem slRestrict_mk {n : ℕ} {K : Type*} [CommRing K] (p : MvPolynomial (Fin n × Fin n) K) :
    slRestrict n K (Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p) =
      Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) (glRestrict n K p) :=
  rfl

/-- **Well-definedness of `sl_n` Chevalley restriction.** Over every commutative ring `K`,
every `SL(n, K)`-invariant polynomial function on `sl_n(K)` restricts to an `S_n`-invariant
polynomial function on the traceless Cartan hyperplane. -/
theorem slRestrict_mem_slCartanWeylInvariants {n : ℕ} {K : Type*} [CommRing K]
    {f : SLLieCoordRing n K} (hf : f ∈ SLLieInvariants n K) :
    slRestrict n K f ∈ SLCartanWeylInvariants n K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  intro σ
  have hcongr := congrArg (slRestrict n K) (hf (signedPermSL σ))
  simpa [glRestrict_slConjAlgHom_signedPermSL] using hcongr

/-- The induced `sl_n` Chevalley restriction `K`-algebra homomorphism
`SLLieInvariants n K →ₐ[K] SLCartanWeylInvariants n K`. -/
noncomputable def slChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SLLieInvariants n K →ₐ[K] SLCartanWeylInvariants n K :=
  ((slRestrict n K).comp (SLLieInvariants n K).val).codRestrict
    (SLCartanWeylInvariants n K)
    fun f ↦ slRestrict_mem_slCartanWeylInvariants f.2

@[simp]
theorem coe_slChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (f : SLLieInvariants n K) :
    (slChevalleyRestrictHom n K f : SLCartanCoordRing n K) = slRestrict n K f.1 :=
  rfl

/-- Polynomial pullback along the trace projection `A ↦ A - (Tr A / n) I_n` when `(n : K)` is
invertible. -/
noncomputable def tracelessProjPoly (n : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.aeval fun ij : Fin n × Fin n ↦
    MvPolynomial.X ij -
      if ij.1 = ij.2 then MvPolynomial.C (n : K)⁻¹ * tracePoly n K else 0

/-- Polynomial pullback along the Cartan hyperplane projection `x_i ↦ x_i - (∑ x_j) / n` when
`(n : K)` is invertible. -/
noncomputable def cartanTracelessProjPoly (n : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦
    MvPolynomial.X i - MvPolynomial.C (n : K)⁻¹ * cartanTracePoly n K

theorem tracelessProjPoly_tracePoly {n : ℕ} {K : Type*} [Field K] (hn : IsUnit (n : K)) :
    tracelessProjPoly n K (tracePoly n K) = 0 := by
  have hn0 : (n : K) ≠ 0 := hn.ne_zero
  simp only [tracePoly, map_sum, tracelessProjPoly, MvPolynomial.aeval_X, ↓reduceIte,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : MvPolynomial (Fin n × Fin n) K) = MvPolynomial.C (n : K) by simp,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn0, map_one, one_mul, sub_self]

theorem cartanTracelessProjPoly_cartanTracePoly {n : ℕ} {K : Type*} [Field K]
    (hn : IsUnit (n : K)) :
    cartanTracelessProjPoly n K (cartanTracePoly n K) = 0 := by
  have hn0 : (n : K) ≠ 0 := hn.ne_zero
  simp only [cartanTracePoly, map_sum, cartanTracelessProjPoly, MvPolynomial.aeval_X,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : MvPolynomial (Fin n) K) = MvPolynomial.C (n : K) by simp,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn0, map_one, one_mul, sub_self]

theorem mk_tracelessProjPoly {n : ℕ} {K : Type*} [Field K]
    (p : MvPolynomial (Fin n × Fin n) K) :
    Ideal.Quotient.mk (Ideal.span {tracePoly n K}) (tracelessProjPoly n K p) =
      Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p := by
  let π := Ideal.Quotient.mkₐ K (Ideal.span {tracePoly n K})
  change π.comp (tracelessProjPoly n K) p = π p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  have htr : π (tracePoly n K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Set.mem_singleton _))
  by_cases hij : i = j
  · subst hij
    simp [tracelessProjPoly, htr]
  · simp [tracelessProjPoly, hij]

theorem mk_cartanTracelessProjPoly {n : ℕ} {K : Type*} [Field K]
    (q : MvPolynomial (Fin n) K) :
    Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) (cartanTracelessProjPoly n K q) =
      Ideal.Quotient.mk (Ideal.span {cartanTracePoly n K}) q := by
  let π := Ideal.Quotient.mkₐ K (Ideal.span {cartanTracePoly n K})
  change π.comp (cartanTracelessProjPoly n K) q = π q
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  have htr : π (cartanTracePoly n K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Set.mem_singleton _))
  simp [cartanTracelessProjPoly, htr]

/-- When `IsUnit (n : K)`, the kernel of `tracelessProjPoly n K` is `Ideal.span {tracePoly n K}`. -/
theorem ker_tracelessProjPoly {n : ℕ} {K : Type*} [Field K] (hn : IsUnit (n : K)) :
    RingHom.ker (tracelessProjPoly n K).toRingHom = Ideal.span {tracePoly n K} := by
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.2 ?_)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← mk_tracelessProjPoly]
    change Ideal.Quotient.mk _ (tracelessProjPoly n K p) = 0
    rw [show tracelessProjPoly n K p = 0 from hp, map_zero]
  · rintro _ rfl
    exact tracelessProjPoly_tracePoly hn

/-- When `IsUnit (n : K)`, the kernel of `cartanTracelessProjPoly n K` is
`Ideal.span {cartanTracePoly n K}`. -/
theorem ker_cartanTracelessProjPoly {n : ℕ} {K : Type*} [Field K] (hn : IsUnit (n : K)) :
    RingHom.ker (cartanTracelessProjPoly n K).toRingHom = Ideal.span {cartanTracePoly n K} := by
  refine le_antisymm (fun q hq ↦ ?_) (Ideal.span_le.2 ?_)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← mk_cartanTracelessProjPoly]
    change Ideal.Quotient.mk _ (cartanTracelessProjPoly n K q) = 0
    rw [show cartanTracelessProjPoly n K q = 0 from hq, map_zero]
  · rintro _ rfl
    exact cartanTracelessProjPoly_cartanTracePoly hn

/-- `glRestrict n K` intertwines `tracelessProjPoly n K` and `cartanTracelessProjPoly n K`. -/
theorem glRestrict_comp_tracelessProjPoly (n : ℕ) (K : Type*) [Field K] :
    (glRestrict n K).comp (tracelessProjPoly n K) =
      (cartanTracelessProjPoly n K).comp (glRestrict n K) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    simp [tracelessProjPoly, cartanTracelessProjPoly]
  · simp [tracelessProjPoly, hij]

/-- `slConjAlgHom g` commutes with `tracelessProjPoly n K` for every `g : SL(n, K)`. -/
theorem slConjAlgHom_comp_tracelessProjPoly {n : ℕ} {K : Type*} [Field K] (g : SL(n, K)) :
    (slConjAlgHom g).comp (tracelessProjPoly n K) =
      (tracelessProjPoly n K).comp (slConjAlgHom g) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (g : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  let Ginv : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    (↑g⁻¹ : Matrix (Fin n) (Fin n) K).map MvPolynomial.C
  let s : MvPolynomial (Fin n × Fin n) K := MvPolynomial.C (n : K)⁻¹ * tracePoly n K
  let S : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) := Matrix.diagonal fun _ ↦ s
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matrix_map_mul_hom, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp
    · simp [hrc]
  have hmap_proj :
      (genericMatrix n K).map (tracelessProjPoly n K) = genericMatrix n K - S := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [genericMatrix, tracelessProjPoly, S, s]
    · simp [genericMatrix, tracelessProjPoly, S, hrc]
  have hG_proj : G.map (tracelessProjPoly n K) = G := by
    ext r c; simp [G]
  have hGinv_proj : Ginv.map (tracelessProjPoly n K) = Ginv := by
    ext r c; simp [Ginv]
  have hS_conj : S.map (slConjAlgHom g) = S := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [S, s]
    · simp [S, hrc]
  have hGS : G * S * Ginv = S := by
    have h1 : G * S = S * G := by
      ext r c
      simp [S, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rw [h1, mul_assoc, hGGinv, Matrix.mul_one]
  have hlhs : ((genericMatrix n K).map (tracelessProjPoly n K)).map (slConjAlgHom g) =
      G * genericMatrix n K * Ginv - S := by
    rw [hmap_proj, matrix_map_sub_hom, map_slConjAlgHom_genericMatrix, hS_conj]
  have hrhs : ((genericMatrix n K).map (slConjAlgHom g)).map (tracelessProjPoly n K) =
      G * genericMatrix n K * Ginv - S := by
    have hdef : (genericMatrix n K).map (slConjAlgHom g) = G * genericMatrix n K * Ginv :=
      map_slConjAlgHom_genericMatrix g
    rw [hdef, matrix_map_mul_hom, matrix_map_mul_hom, hG_proj, hGinv_proj, hmap_proj,
      mul_sub, sub_mul, hGS]
  have hmat := hlhs.trans hrhs.symm
  simpa [genericMatrix] using congrFun₂ hmat i j

/-- `MvPolynomial.rename σ` commutes with `cartanTracelessProjPoly n K` for every `σ ∈ S_n`. -/
theorem rename_comp_cartanTracelessProjPoly {n : ℕ} {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin n)) :
    (MvPolynomial.rename σ).comp (cartanTracelessProjPoly n K) =
      (cartanTracelessProjPoly n K).comp (MvPolynomial.rename σ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [cartanTracelessProjPoly]

/-- Over an infinite field `K` with `IsUnit (n : K)`, two elements of `SLLieCoordRing n K` are
equal whenever they agree at every traceless matrix `A ∈ sl_n(K)`. -/
theorem slLieCoordRing_ext {n : ℕ} {K : Type*} [Field K] [Infinite K] (hn : IsUnit (n : K))
    {f₁ f₂ : SLLieCoordRing n K}
    (h : ∀ (A : Matrix (Fin n) (Fin n) K) (hA : A.trace = 0),
      evalSLMatrix A hA f₁ = evalSLMatrix A hA f₂) : f₁ = f₂ := by
  obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective f₁
  obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective f₂
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← ker_tracelessProjPoly hn]
  change tracelessProjPoly n K (p₁ - p₂) = 0
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x (i, j)
  let B₀ : Matrix (Fin n) (Fin n) K := B - Matrix.diagonal fun _ ↦ (n : K)⁻¹ * B.trace
  have hB₀ : B₀.trace = 0 := by
    simp only [B₀, Matrix.trace_sub, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne_zero, one_mul, sub_self]
  have hx : (fun ij : Fin n × Fin n ↦ B ij.1 ij.2) = x := funext fun ⟨_, _⟩ ↦ rfl
  rw [← hx, ← evalMatrix_eq_eval]
  have hev : (evalMatrix B).comp (tracelessProjPoly n K) = evalMatrix B₀ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r, c⟩
    by_cases hrc : r = c
    · subst hrc
      simp [tracelessProjPoly, B₀]
    · simp [tracelessProjPoly, B₀, hrc]
  change (evalMatrix B).comp (tracelessProjPoly n K) (p₁ - p₂) = 0
  rw [hev, map_sub, sub_eq_zero]
  exact h B₀ hB₀

/-- **All-degree surjectivity of `sl_n` Chevalley restriction** over every field `K` (finite or
infinite) in which `(n : K)` is invertible. -/
theorem slChevalleyRestrictHom_surjective {n : ℕ} {K : Type*} [Field K] (hn : IsUnit (n : K)) :
    Function.Surjective (slChevalleyRestrictHom n K) := by
  intro qbar
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective qbar.1
  let q₀ : MvPolynomial (Fin n) K := cartanTracelessProjPoly n K q
  have hq₀_symm : q₀ ∈ MvPolynomial.symmetricSubalgebra (Fin n) K := by
    intro σ
    have hdiff : MvPolynomial.rename σ q - q ∈ Ideal.span {cartanTracePoly n K} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hinv := qbar.2 σ
      rw [← hq, slCartanRename_mk] at hinv
      exact hinv
    rw [← ker_cartanTracelessProjPoly hn] at hdiff
    have h0 : cartanTracelessProjPoly n K (MvPolynomial.rename σ q - q) = 0 := hdiff
    rw [map_sub, sub_eq_zero] at h0
    calc MvPolynomial.rename σ q₀
      _ = ((MvPolynomial.rename σ).comp (cartanTracelessProjPoly n K)) q := rfl
      _ = ((cartanTracelessProjPoly n K).comp (MvPolynomial.rename σ)) q := by
          rw [rename_comp_cartanTracelessProjPoly]
      _ = q₀ := h0
  obtain ⟨p, hp⟩ := glChevalleyRestrictHom_surjective n K ⟨q₀, hq₀_symm⟩
  have hp_sl : Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p.1 ∈ SLLieInvariants n K := by
    intro g
    rw [slLieConjAlgHom_mk, glInvariants_le_slInvariants p.2 g]
  refine ⟨⟨Ideal.Quotient.mk (Ideal.span {tracePoly n K}) p.1, hp_sl⟩, Subtype.ext ?_⟩
  rw [coe_slChevalleyRestrictHom_apply, slRestrict_mk]
  have hp_val : glRestrict n K p.1 = q₀ := congrArg Subtype.val hp
  rw [hp_val, mk_cartanTracelessProjPoly, hq]

/-- **All-degree injectivity of `sl_n` Chevalley restriction** over every infinite field `K` in
which `(n : K)` is invertible. -/
theorem slChevalleyRestrictHom_injective {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (hn : IsUnit (n : K)) :
    Function.Injective (slChevalleyRestrictHom n K) := by
  intro f₁ f₂ h
  suffices ∀ f : SLLieInvariants n K, slChevalleyRestrictHom n K f = 0 → f = 0 by
    exact sub_eq_zero.1 (this (f₁ - f₂) (by rw [map_sub, h, sub_self]))
  intro f hf0
  obtain ⟨p, hp_mk⟩ := Ideal.Quotient.mk_surjective f.1
  let p₀ : MvPolynomial (Fin n × Fin n) K := tracelessProjPoly n K p
  have hp₀_sl : p₀ ∈ SLInvariants n K := by
    intro g
    have hdiff : slConjAlgHom g p - p ∈ Ideal.span {tracePoly n K} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hinv := f.2 g
      rw [← hp_mk, slLieConjAlgHom_mk] at hinv
      exact hinv
    rw [← ker_tracelessProjPoly hn] at hdiff
    have h0 : tracelessProjPoly n K (slConjAlgHom g p - p) = 0 := hdiff
    rw [map_sub, sub_eq_zero] at h0
    calc slConjAlgHom g p₀
      _ = ((slConjAlgHom g).comp (tracelessProjPoly n K)) p := rfl
      _ = ((tracelessProjPoly n K).comp (slConjAlgHom g)) p := by
          rw [slConjAlgHom_comp_tracelessProjPoly]
      _ = p₀ := h0
  have hp₀_res : glRestrict n K p₀ = 0 := by
    have hmem : glRestrict n K p ∈ Ideal.span {cartanTracePoly n K} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hval : slRestrict n K f.1 = 0 := congrArg Subtype.val hf0
      rw [← hp_mk, slRestrict_mk] at hval
      exact hval
    rw [← ker_cartanTracelessProjPoly hn] at hmem
    calc glRestrict n K p₀
      _ = ((glRestrict n K).comp (tracelessProjPoly n K)) p := rfl
      _ = ((cartanTracelessProjPoly n K).comp (glRestrict n K)) p := by
          rw [glRestrict_comp_tracelessProjPoly]
      _ = 0 := hmem
  have hp₀_zero : p₀ = 0 := eq_zero_of_mem_slInvariants_of_glRestrict_eq_zero hp₀_sl hp₀_res
  apply Subtype.ext
  change f.1 = 0
  rw [← hp_mk, ← mk_tracelessProjPoly, show tracelessProjPoly n K p = p₀ from rfl,
    hp₀_zero, map_zero]

/-- **All-degree Chevalley restriction `K`-algebra isomorphism for `sl_n(K)` when `IsUnit (n : K)`**
over any infinite field `K`. -/
noncomputable def slChevalleyRestrictEquivOfIsUnit (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (hn : IsUnit (n : K)) :
    SLLieInvariants n K ≃ₐ[K] SLCartanWeylInvariants n K :=
  AlgEquiv.ofBijective (slChevalleyRestrictHom n K)
    ⟨slChevalleyRestrictHom_injective hn, slChevalleyRestrictHom_surjective hn⟩

/-- **All-degree Chevalley restriction `K`-algebra isomorphism for `sl_n(K)` when
`¬ (ringChar K ∣ n)`** (covering characteristic `0` and every positive characteristic `p` not
dividing `n`, in particular `p > n`) over any infinite field `K`. -/
noncomputable def slChevalleyRestrictEquiv (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (hp : ¬ ringChar K ∣ n) :
    SLLieInvariants n K ≃ₐ[K] SLCartanWeylInvariants n K :=
  slChevalleyRestrictEquivOfIsUnit n K (isUnit_iff_ne_zero.2 ((ringChar.spec K n).not.2 hp))

/-- **All-degree Chevalley restriction `K`-algebra isomorphism for `sl_n(K)` over any algebraically
closed field `K`** with `¬ (ringChar K ∣ n)`. -/
noncomputable def slChevalleyRestrictEquivAlgClosed (n : ℕ) (K : Type*)
    [Field K] [IsAlgClosed K] (hp : ¬ ringChar K ∣ n) :
    SLLieInvariants n K ≃ₐ[K] SLCartanWeylInvariants n K :=
  slChevalleyRestrictEquiv n K hp

end SpecialLinearLieAlgebra

end Functoriality
