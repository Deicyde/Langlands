/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.FischerForm
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
import Mathlib.Order.Sym2
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Action

/-!
# The Gram quadrics of the split symmetric form

Let `k` be a field of characteristic zero, and let `R` be the ring of polynomials in the entries of a matrix `X` with
`2 * r` rows and `r` columns. For the space `V = k ^ (2 * r)` with the split symmetric form, and for `U = k ^ r`, this
is the symmetric algebra of `V ⊗ U`. The scalar products of the columns of `X` are quadrics in `R`, the entries of the
Gram matrix of the columns. This file proves that `R` is a free module over the polynomial ring in these quadrics, in a
way that is compatible with the actions of the orthogonal group of `V` and of the general linear group of `U`.

* `gramMatrix r k` is the Gram matrix of the columns of `X`, and `gramQuadric r k` is the family of its entries, indexed
  by the unordered pairs of columns. The matrix of the split form has ones on the antidiagonal. It is TauCeti's
  `AntidiagonalSpecialOrthogonal.formMatrix`.
* `harmonicPolynomials r k` is the space of the harmonic polynomials. It is the orthogonal complement of the ideal of
  the quadrics for the pairing `fischerForm`, which sends `f` and `g` to the constant term of `f(∂) g`.
* `harmonicEquiv`: each polynomial is in a unique way a sum `∑ₐ q ^ a * h a` over the monomials `q ^ a` in the quadrics,
  with harmonic polynomials `h a`. The polynomial `h a` is `harmonicCoeff a f`, a linear function of `f`.
* If `g` preserves the split form, then the substitution `X ↦ gᵀ * X * h` transforms the Gram matrix `Q` into
  `hᵀ * Q * h` (`gramMatrix_map_polynomialAction`). So the isometries fix the quadrics, and the projections
  `harmonicProj` and `harmonicCoeff a` commute with them (`harmonicProj_polynomialAction`,
  `harmonicCoeff_polynomialAction`). For an invertible matrix `g` the condition says that it belongs to the subgroup
  `ConstantForm.pointsSubgroup` for the matrix of the split form.

## The proof

The general part is in `Functoriality.Lemmas.BoundedWidth.FischerForm`. It remains to find weights of the variables for
which the leading terms of the quadrics are products of two variables, such that different quadrics use different
variables. For `i ≤ j` the scalar product of the columns `i` and `j` is the sum of the products `X (l, i) * X (l', j)`
over the pairs of opposite rows `l` and `l'`, and the weights are chosen such that the product with `l = j - i` leads.

The harmonic polynomials are stable under the actions of the groups for a formal reason: the adjoint of a linear
substitution is the transposed one, and with an isometry of the split form the transposed matrix is an isometry too.
Therefore no complete reducibility is needed.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix MvPolynomial TauCeti TauCeti.MvPolynomial
open TauCeti.AntidiagonalSpecialOrthogonal
open scoped Kronecker

namespace Functoriality

/-! ### The Gram quadrics -/

section Gram

variable (r : ℕ) (k : Type*) [Field k]

/-- The generic Gram matrix: the Gram matrix of the columns of a generic matrix with `2 * r` rows and `r` columns, for
the split symmetric form. -/
noncomputable def gramMatrix : Matrix (Fin r) (Fin r) (MvPolynomial (Fin (2 * r) × Fin r) k) :=
  (mvPolynomialX (Fin (2 * r)) (Fin r) k)ᵀ * formMatrix _ (2 * r) * mvPolynomialX (Fin (2 * r)) (Fin r) k

variable {r k}

/-- The entries of the generic Gram matrix. -/
theorem gramMatrix_apply (i j : Fin r) : gramMatrix r k i j = ∑ l, X (l, i) * X (l.rev, j) := by
  rw [gramMatrix, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

/-- The generic Gram matrix is symmetric. -/
theorem gramMatrix_comm (i j : Fin r) : gramMatrix r k i j = gramMatrix r k j i := by
  rw [gramMatrix_apply, gramMatrix_apply, ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]

variable (r k) in
/-- The quadrics that are the entries of the generic Gram matrix. By symmetry they are indexed by unordered pairs. -/
noncomputable def gramQuadric (s : Sym2 (Fin r)) : MvPolynomial (Fin (2 * r) × Fin r) k :=
  s.lift ⟨fun i j ↦ gramMatrix r k i j, gramMatrix_comm⟩

/-- The quadric of the pair of columns `i` and `j` is the entry `(i, j)` of the Gram matrix. -/
@[simp]
theorem gramQuadric_mk (i j : Fin r) : gramQuadric r k s(i, j) = gramMatrix r k i j := rfl

/-- The Gram quadrics have rational coefficients. -/
private theorem gramQuadric_mem_range_map [CharZero k] (s : Sym2 (Fin r)) :
    gramQuadric r k s ∈ Set.range (map (algebraMap ℚ k)) :=
  ⟨gramQuadric r ℚ s, by induction s with | _ i j => simp [gramMatrix_apply]⟩

/-- The Gram quadrics are homogeneous of degree two. -/
theorem isHomogeneous_gramQuadric (s : Sym2 (Fin r)) : (gramQuadric r k s).IsHomogeneous 2 := by
  induction s with | _ i j =>
  rw [gramQuadric_mk, gramMatrix_apply]
  exact IsHomogeneous.sum _ _ _ fun l _ ↦ (isHomogeneous_X k (l, i)).mul (isHomogeneous_X k (l.rev, j))

/-- Weights of the variables for which each Gram quadric has a leading monomial. -/
private def gramWeight (r : ℕ) (p : Fin (2 * r) × Fin r) : ℕ :=
  if (p.1 : ℕ) < r then 3 * r ^ 2 - (2 * p.2 * p.1 + p.1 ^ 2) else 2 * p.2 * p.1.rev

/-- For `i ≤ j`, among the products `X (l, i) * X (l.rev, j)` the one with `l = j - i` has the largest weight. -/
private theorem gramWeight_add_lt {i j : Fin r} (hij : i ≤ j) (l : Fin (2 * r)) (hl : (l : ℕ) ≠ j - i)
    (hl' : (l.rev : ℕ) ≠ j - i ∨ i ≠ j) :
    gramWeight r (l, i) + gramWeight r (l.rev, j) < 3 * r ^ 2 + (j - i : ℕ) ^ 2 := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨l, hl2⟩ := l
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j from hij)
  simp only [gramWeight, Fin.val_rev, add_tsub_cancel_left, ne_eq, Fin.mk.injEq] at hl hl' ⊢
  by_cases hlr : l < r
  · have h1 : ¬ 2 * r - (l + 1) < r := by omega
    have h2 : 2 * r - (2 * r - (l + 1) + 1) = l := by omega
    simp only [hlr, h1, ite_true, ite_false, h2]
    have h3 : 2 * i * l + l ^ 2 ≤ 3 * r ^ 2 := by nlinarith
    zify [h3]
    have : (l : ℤ) - d ≠ 0 := by omega
    nlinarith [sq_pos_of_ne_zero this]
  · obtain ⟨m, hm⟩ : ∃ m, 2 * r - (l + 1) = m := ⟨_, rfl⟩
    have h1 : m < r := by omega
    simp only [hlr, hm, h1, ite_true, ite_false] at hl' ⊢
    have h3 : 2 * (i + d) * m + m ^ 2 ≤ 3 * r ^ 2 := by nlinarith
    zify [h3]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : 0 < m := by omega
      nlinarith
    · nlinarith [mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg m), sq_nonneg (m : ℤ)]

/-- The first variable in the leading monomial of a Gram quadric. -/
private def leadFst (s : Sym2 (Fin r)) : Fin (2 * r) × Fin r := (⟨s.sup - s.inf, by omega⟩, s.inf)

/-- The second variable in the leading monomial of a Gram quadric. -/
private def leadSnd (s : Sym2 (Fin r)) : Fin (2 * r) × Fin r := (Fin.rev ⟨s.sup - s.inf, by omega⟩, s.sup)

/-- The leading monomials of the Gram quadrics are products of pairwise different variables. -/
private theorem injective_leadFst_leadSnd : Function.Injective (Sum.elim (leadFst (r := r)) leadSnd) := by
  have h (s : Sym2 (Fin r)) : (s.inf : ℕ) ≤ s.sup := s.inf_le_sup
  refine Sum.elim_injective.2 ⟨fun s t hst ↦ ?_, fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩ <;>
    have hs := h s <;> have ht := h t <;>
    simp only [leadFst, leadSnd, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev] at hst
  · exact Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨Fin.ext hst.2, Fin.ext (by omega)⟩
  · exact Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨Fin.ext (by omega), Fin.ext hst.2⟩
  · omega

/-- The leading term of a Gram quadric. -/
private theorem exists_leading_term_gramQuadric [CharZero k] (s : Sym2 (Fin r)) : ∃ c ≠ 0,
    gramQuadric r k s - monomial (Finsupp.single (leadFst s) 1 + Finsupp.single (leadSnd s) 1) c ∈
      weightFiltrationLT k (gramWeight r)
        (Finsupp.weight (gramWeight r) (Finsupp.single (leadFst s) 1 + Finsupp.single (leadSnd s) 1)) := by
  classical
  obtain ⟨i, j, hij, rfl⟩ : ∃ i j : Fin r, i ≤ j ∧ s = s(i, j) :=
    ⟨s.inf, s.sup, s.inf_le_sup, (Sym2.sortEquiv.left_inv s).symm⟩
  have hinf : s(i, j).inf = i := by simpa using hij
  have hsup : s(i, j).sup = j := by simpa using hij
  let m (l : Fin (2 * r)) : Fin (2 * r) × Fin r →₀ ℕ := Finsupp.single (l, i) 1 + Finsupp.single (l.rev, j) 1
  let l₀ : Fin (2 * r) := ⟨j - i, by omega⟩
  have hm₀ : Finsupp.single (leadFst s(i, j)) 1 + Finsupp.single (leadSnd s(i, j)) 1 = m l₀ := by
    simp only [leadFst, leadSnd, hinf, hsup, m, l₀]
  have hweight (l : Fin (2 * r)) :
      Finsupp.weight (gramWeight r) (m l) = gramWeight r (l, i) + gramWeight r (l.rev, j) := by
    simp [m, Finsupp.weight_single]
  have hweight₀ : Finsupp.weight (gramWeight r) (m l₀) = 3 * r ^ 2 + (j - i : ℕ) ^ 2 := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j from hij)
    have h1 : d < r := by omega
    have h2 : ¬ 2 * r - (d + 1) < r := by omega
    have h3 : 2 * r - (2 * r - (d + 1) + 1) = d := by omega
    have h4 : 2 * i * d + d ^ 2 ≤ 3 * r ^ 2 := by nlinarith
    rw [hweight]
    simp only [gramWeight, l₀, Fin.val_rev, add_tsub_cancel_left, h1, h2, h3, ite_true, ite_false]
    zify [h4]
    ring
  -- every monomial of the quadric is the leading monomial or has a smaller weight
  have hlt (l : Fin (2 * r)) (hl : m l ≠ m l₀) :
      Finsupp.weight (gramWeight r) (m l) < Finsupp.weight (gramWeight r) (m l₀) := by
    rw [hweight₀, hweight]
    refine gramWeight_add_lt hij l (fun h ↦ hl (congrArg m (Fin.ext h))) ?_
    by_contra! h
    obtain ⟨h, rfl⟩ := h
    have : l = l₀.rev := by rw [← Fin.rev_rev l]; exact congrArg Fin.rev (Fin.ext h)
    refine hl ?_
    simp only [m, this, Fin.rev_rev]
    exact add_comm _ _
  refine ⟨(Finset.univ.filter fun l ↦ m l = m l₀).card, ?_, ?_⟩
  · exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ l₀, rfl⟩))
  · have hq : gramQuadric r k s(i, j) = ∑ l, monomial (m l) 1 := by
      rw [gramQuadric_mk, gramMatrix_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [m, X, monomial_mul_monomial]
    rw [hm₀, hq, ← nsmul_one, ← Finset.sum_const, map_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine sum_mem fun l _ ↦ ?_
    split_ifs with hl
    · simp [hl]
    · rw [sub_zero]
      exact monomial_mem_weightFiltrationLT_iff.2 (.inl (hlt l hl))

variable (r k)

/-- The homomorphism from the ring of polynomials in the entries of a symmetric matrix which sends each entry to the
corresponding Gram quadric. -/
noncomputable def quadricHom : MvPolynomial (Sym2 (Fin r)) k →ₐ[k] MvPolynomial (Fin (2 * r) × Fin r) k :=
  aeval (gramQuadric r k)

/-- The ideal that is generated by the Gram quadrics, as a linear space. -/
noncomputable def quadricIdeal : Submodule k (MvPolynomial (Fin (2 * r) × Fin r) k) :=
  (Ideal.span (Set.range (gramQuadric r k))).restrictScalars k

/-- The harmonic polynomials: the orthogonal complement of the ideal of the Gram quadrics for the Fischer form. If `k`
has characteristic zero, these are the polynomials that are killed by the differential operators `q(∂)` for the Gram
quadrics `q`. -/
noncomputable def harmonicPolynomials : Submodule k (MvPolynomial (Fin (2 * r) × Fin r) k) :=
  (fischerForm _ k).orthogonal (quadricIdeal r k)

variable [CharZero k]

/-- The harmonic polynomials are a complement of the ideal of the Gram quadrics. -/
theorem isCompl_harmonicPolynomials : IsCompl (harmonicPolynomials r k) (quadricIdeal r k) :=
  isCompl_orthogonal_fischerForm gramQuadric_mem_range_map fun s ↦ ⟨2, isHomogeneous_gramQuadric s⟩

/-- The ring of polynomials in the entries of a `2 * r` by `r` matrix is a free module over the polynomial ring in the
Gram quadrics: each polynomial is in a unique way a sum `∑ₐ q ^ a * h a` with harmonic polynomials `h a`. -/
noncomputable def harmonicEquiv :
    ((Sym2 (Fin r) →₀ ℕ) →₀ harmonicPolynomials r k) ≃ₗ[k] MvPolynomial (Fin (2 * r) × Fin r) k :=
  .ofBijective (Finsupp.lsum k fun a ↦
      LinearMap.mulLeft k (quadricHom r k (monomial a 1)) ∘ₗ (harmonicPolynomials r k).subtype)
    (by
      simp only [quadricHom, aeval_monomial, map_one, one_mul]
      exact bijective_lsum_mulLeft_prod_pow gramQuadric_mem_range_map
        (fun s ↦ ⟨2, two_pos, isHomogeneous_gramQuadric s⟩) injective_leadFst_leadSnd
        exists_leading_term_gramQuadric)

variable {r k}

/-- The polynomial `∑ₐ q ^ a * h a` for a finitely supported family of harmonic polynomials `h a`. -/
theorem harmonicEquiv_apply (h : (Sym2 (Fin r) →₀ ℕ) →₀ harmonicPolynomials r k) :
    harmonicEquiv r k h = h.sum fun a f ↦ quadricHom r k (monomial a 1) * (f : MvPolynomial _ k) := by
  simp only [harmonicEquiv, LinearEquiv.ofBijective_apply, Finsupp.lsum_apply]
  rfl

variable (r k) in
/-- The projection of a polynomial to the harmonic polynomials along the ideal of the Gram quadrics. -/
noncomputable def harmonicProj : MvPolynomial (Fin (2 * r) × Fin r) k →ₗ[k] MvPolynomial (Fin (2 * r) × Fin r) k :=
  (harmonicPolynomials r k).projection (quadricIdeal r k) (isCompl_harmonicPolynomials r k)

/-- The harmonic projection of a polynomial is harmonic. -/
theorem harmonicProj_mem (f : MvPolynomial (Fin (2 * r) × Fin r) k) : harmonicProj r k f ∈ harmonicPolynomials r k :=
  Submodule.projection_apply_mem _ f

/-- The harmonic projection fixes the harmonic polynomials. -/
theorem harmonicProj_eq_self {f : MvPolynomial (Fin (2 * r) × Fin r) k} (hf : f ∈ harmonicPolynomials r k) :
    harmonicProj r k f = f :=
  Submodule.projection_apply_of_mem_left _ hf

/-- The harmonic coefficient at the exponent `a`: the polynomial `h a` in the expansion `f = ∑ₐ q ^ a * h a` of a
polynomial `f` in terms of products of the Gram quadrics, with harmonic polynomials `h a`. -/
noncomputable def harmonicCoeff (a : Sym2 (Fin r) →₀ ℕ) :
    MvPolynomial (Fin (2 * r) × Fin r) k →ₗ[k] MvPolynomial (Fin (2 * r) × Fin r) k where
  toFun f := (harmonicEquiv r k).symm f a
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The harmonic coefficients are the components of the inverse of `harmonicEquiv`. -/
theorem harmonicCoeff_apply (a : Sym2 (Fin r) →₀ ℕ) (f : MvPolynomial (Fin (2 * r) × Fin r) k) :
    harmonicCoeff a f = (harmonicEquiv r k).symm f a := rfl

/-- The harmonic coefficients of a polynomial are harmonic. -/
theorem harmonicCoeff_mem (a : Sym2 (Fin r) →₀ ℕ) (f : MvPolynomial (Fin (2 * r) × Fin r) k) :
    harmonicCoeff a f ∈ harmonicPolynomials r k :=
  Submodule.coe_mem _

/-- The harmonic coefficients of a sum `∑ₐ q ^ a * h a` with harmonic `h a` are the `h a`. -/
theorem harmonicCoeff_sum (t : Finset (Sym2 (Fin r) →₀ ℕ))
    {h : (Sym2 (Fin r) →₀ ℕ) → MvPolynomial (Fin (2 * r) × Fin r) k} (hh : ∀ a ∈ t, h a ∈ harmonicPolynomials r k)
    {a : Sym2 (Fin r) →₀ ℕ} (ha : a ∈ t) :
    harmonicCoeff a (∑ b ∈ t, quadricHom r k (monomial b 1) * h b) = h a := by
  classical
  let c : (Sym2 (Fin r) →₀ ℕ) →₀ harmonicPolynomials r k :=
    ∑ b ∈ t.attach, Finsupp.single b.1 ⟨h b, hh b b.2⟩
  have hc : harmonicEquiv r k c = ∑ b ∈ t, quadricHom r k (monomial b 1) * h b := by
    rw [map_sum, ← Finset.sum_attach t]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [harmonicEquiv_apply]
  rw [← hc, harmonicCoeff_apply, LinearEquiv.symm_apply_apply, sum_apply,
    Finset.sum_eq_single_of_mem ⟨a, ha⟩ (Finset.mem_attach _ _)]
  · simp
  · intro b _ hb
    exact Finsupp.single_eq_of_ne fun h ↦ hb (Subtype.ext h.symm)

/-- Each polynomial is the sum of its harmonic coefficients, multiplied with the products of the Gram quadrics. -/
theorem exists_forall_sum_harmonicCoeff (f : MvPolynomial (Fin (2 * r) × Fin r) k) :
    ∃ s : Finset (Sym2 (Fin r) →₀ ℕ), ∀ t, s ⊆ t →
      ∑ a ∈ t, quadricHom r k (monomial a 1) * harmonicCoeff a f = f := by
  refine ⟨((harmonicEquiv r k).symm f).support, fun t ht ↦ ?_⟩
  conv_rhs => rw [← (harmonicEquiv r k).apply_symm_apply f, harmonicEquiv_apply]
  rw [Finsupp.sum_of_support_subset _ ht _ (by simp)]
  rfl

end Gram

/-! ### The action of the general linear groups -/

section Action

variable {r : ℕ} {k : Type*} [Field k]

/-- If a matrix preserves the split symmetric form, then so does the transposed matrix. -/
private theorem transpose_mul_formMatrix_mul {n : ℕ} {g : Matrix (Fin n) (Fin n) k}
    (hg : g * formMatrix k n * gᵀ = formMatrix k n) : gᵀ * formMatrix k n * gᵀᵀ = formMatrix k n := by
  rwa [transpose_transpose, transpose_mul_formMatrix_mul_eq_iff, ← mul_formMatrix_mul_transpose_eq_iff]

/-- The substitution `X ↦ gᵀ * X * h` for the generic matrix. -/
theorem mvPolynomialX_map_polynomialAction {m n : Type*} [Fintype m] [Fintype n] (g : Matrix m m k)
    (h : Matrix n n k) :
    (mvPolynomialX m n k).map (polynomialAction (g ⊗ₖ h)) = gᵀ.map C * mvPolynomialX m n k * h.map C := by
  ext i j
  rw [polynomialAction_kronecker, Matrix.map_apply, mvPolynomialX_apply, aeval_X]

/-- The substitution `X ↦ gᵀ * X * h`, with an isometry `g` of the split form, transforms the Gram matrix `Q` of the
columns of `X` into `hᵀ * Q * h`. -/
theorem gramMatrix_map_polynomialAction {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r)) (h : Matrix (Fin r) (Fin r) k) :
    (gramMatrix r k).map (polynomialAction (g ⊗ₖ h)) = hᵀ.map C * gramMatrix r k * h.map C := by
  have hJ : (formMatrix (MvPolynomial (Fin (2 * r) × Fin r) k) (2 * r)).map (polynomialAction (g ⊗ₖ h)) =
      formMatrix _ (2 * r) := map_formMatrix _ _ _ (map_zero _) (map_one _)
  have hg' : g.map (C (σ := Fin (2 * r) × Fin r)) * formMatrix _ (2 * r) * gᵀ.map C = formMatrix _ (2 * r) := by
    rw [← map_formMatrix k (2 * r) C C.map_zero C.map_one, ← Matrix.map_mul, ← Matrix.map_mul, hg]
  rw [gramMatrix, Matrix.map_mul, Matrix.map_mul, transpose_map, mvPolynomialX_map_polynomialAction, hJ]
  conv_rhs => rw [← hg']
  simp only [transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]

variable (r k) in
/-- The generic symmetric matrix. -/
noncomputable def symmetricX : Matrix (Fin r) (Fin r) (MvPolynomial (Sym2 (Fin r)) k) := Matrix.of fun i j ↦ X s(i, j)

/-- The generic symmetric matrix is symmetric. -/
theorem symmetricX_transpose : (symmetricX r k)ᵀ = symmetricX r k :=
  Matrix.ext fun i j ↦ by simp [symmetricX, Sym2.eq_swap]

/-- The matrix `hᵀ * Z * h` for the generic symmetric matrix `Z`. -/
private noncomputable def symmetricSubst (h : Matrix (Fin r) (Fin r) k) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Sym2 (Fin r)) k) :=
  hᵀ.map C * symmetricX r k * h.map C

/-- The matrix `hᵀ * Z * h` is symmetric. -/
private theorem symmetricSubst_comm (h : Matrix (Fin r) (Fin r) k) (i j : Fin r) :
    symmetricSubst h i j = symmetricSubst h j i := by
  have : (symmetricSubst h)ᵀ = symmetricSubst h := by
    simp only [symmetricSubst, transpose_mul, symmetricX_transpose, ← transpose_map, transpose_transpose,
      Matrix.mul_assoc]
  exact congrArg (fun M ↦ M j i) this

/-- The substitution `Z ↦ hᵀ * Z * h` in the ring of polynomials in the entries of a symmetric matrix `Z`. -/
noncomputable def symmetricAction (h : Matrix (Fin r) (Fin r) k) :
    MvPolynomial (Sym2 (Fin r)) k →ₐ[k] MvPolynomial (Sym2 (Fin r)) k :=
  aeval fun s ↦ s.lift ⟨(hᵀ.map C * symmetricX r k * h.map C : Matrix (Fin r) (Fin r) _), by
    exact symmetricSubst_comm h⟩

/-- The substitution `Z ↦ hᵀ * Z * h`, on the generic symmetric matrix. -/
theorem symmetricX_map_symmetricAction (h : Matrix (Fin r) (Fin r) k) :
    (symmetricX r k).map (symmetricAction h) = hᵀ.map C * symmetricX r k * h.map C :=
  Matrix.ext fun i j ↦ by rw [Matrix.map_apply, symmetricX, of_apply, symmetricAction, aeval_X]; rfl

/-- The homomorphism `quadricHom` sends the generic symmetric matrix to the Gram matrix. -/
theorem symmetricX_map_quadricHom : (symmetricX r k).map (quadricHom r k) = gramMatrix r k :=
  Matrix.ext fun i j ↦ by simp [quadricHom, symmetricX]

/-- An algebra homomorphism is compatible with the multiplication by constant matrices. -/
private theorem map_mul_mul_map_C {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (h h' : Matrix (Fin r) (Fin r) k) (M : Matrix (Fin r) (Fin r) A) :
    (h.map (algebraMap k A) * M * h'.map (algebraMap k A)).map φ =
      h.map (algebraMap k B) * M.map φ * h'.map (algebraMap k B) := by
  have (h : Matrix (Fin r) (Fin r) k) : (h.map (algebraMap k A)).map φ = h.map (algebraMap k B) :=
    Matrix.ext fun i j ↦ φ.commutes _
  rw [Matrix.map_mul, Matrix.map_mul, this, this]

/-- An algebra homomorphism of the ring of polynomials in the entries of a symmetric matrix `Z` is determined by the
image of `Z`. -/
private theorem symmetricX_algHom_ext {A : Type*} [CommRing A] [Algebra k A]
    {φ ψ : MvPolynomial (Sym2 (Fin r)) k →ₐ[k] A} (h : (symmetricX r k).map φ = (symmetricX r k).map ψ) : φ = ψ :=
  algHom_ext fun s ↦ by
    induction s with | _ i j => exact congrArg (fun M ↦ M i j) h

/-- The identity matrix acts trivially. -/
@[simp]
theorem symmetricAction_one : symmetricAction (1 : Matrix (Fin r) (Fin r) k) = AlgHom.id _ _ := by
  refine symmetricX_algHom_ext ?_
  rw [symmetricX_map_symmetricAction, transpose_one, Matrix.map_one _ C.map_zero C.map_one, Matrix.one_mul,
    Matrix.mul_one]
  exact Matrix.ext fun _ _ ↦ rfl

/-- The substitutions `Z ↦ hᵀ * Z * h` are a left action of the monoid of matrices. -/
theorem symmetricAction_mul (h h' : Matrix (Fin r) (Fin r) k) :
    symmetricAction (h * h') = (symmetricAction h).comp (symmetricAction h') := by
  refine symmetricX_algHom_ext ?_
  have h1 := map_mul_mul_map_C (symmetricAction h) h'ᵀ h' (symmetricX r k)
  have h2 : (symmetricX r k).map ((symmetricAction h).comp (symmetricAction h')) =
    ((symmetricX r k).map (symmetricAction h')).map (symmetricAction h) := Matrix.ext fun _ _ ↦ rfl
  rw [symmetricX_map_symmetricAction] at h1
  rw [h2, symmetricX_map_symmetricAction, symmetricX_map_symmetricAction, transpose_mul, Matrix.map_mul,
    Matrix.map_mul]
  refine Eq.trans ?_ h1.symm
  simp only [Matrix.mul_assoc]
  rfl

/-- The substitution `X ↦ gᵀ * X * h`, with an isometry `g` of the split form, acts on the polynomials in the Gram
quadrics by the substitution `Z ↦ hᵀ * Z * h`. -/
theorem polynomialAction_quadricHom {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r))
    (h : Matrix (Fin r) (Fin r) k) (c : MvPolynomial (Sym2 (Fin r)) k) :
    polynomialAction (g ⊗ₖ h) (quadricHom r k c) = quadricHom r k (symmetricAction h c) := by
  suffices (polynomialAction (g ⊗ₖ h)).comp (quadricHom r k) = (quadricHom r k).comp (symmetricAction h) from
    AlgHom.congr_fun this c
  refine algHom_ext fun s ↦ ?_
  induction s with | _ i j =>
  have h1 := congrArg (fun M ↦ M i j) (gramMatrix_map_polynomialAction hg h)
  have h2 := congrArg (fun M ↦ M i j) (map_mul_mul_map_C (quadricHom r k) hᵀ h (symmetricX r k))
  have h3 := congrArg (fun M ↦ quadricHom r k (M i j)) (symmetricX_map_symmetricAction h)
  rw [symmetricX_map_quadricHom] at h2
  have h4 : quadricHom r k (X s(i, j)) = gramMatrix r k i j := by simp [quadricHom]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h4]
  exact h1.trans (h2.symm.trans h3.symm)

/-- The action of the isometries of the split form and of `GL (Fin r) k` preserves the ideal of the Gram quadrics. -/
private theorem polynomialAction_mem_quadricIdeal {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r))
    (h : Matrix (Fin r) (Fin r) k) {f : MvPolynomial (Fin (2 * r) × Fin r) k} (hf : f ∈ quadricIdeal r k) :
    polynomialAction (g ⊗ₖ h) f ∈ quadricIdeal r k := by
  suffices Ideal.span (Set.range (gramQuadric r k)) ≤
    (Ideal.span (Set.range (gramQuadric r k))).comap (polynomialAction (g ⊗ₖ h)) from this hf
  rw [Ideal.span_le]
  rintro _ ⟨s, rfl⟩
  induction s with | _ i j =>
  have h1 : polynomialAction (g ⊗ₖ h) (gramMatrix r k i j) = _ :=
    congrArg (fun M ↦ M i j) (gramMatrix_map_polynomialAction hg h)
  simp only [Matrix.mul_apply] at h1
  change polynomialAction (g ⊗ₖ h) (gramMatrix r k i j) ∈ Ideal.span (Set.range (gramQuadric r k))
  rw [h1]
  exact sum_mem fun a _ ↦ Ideal.mul_mem_right _ _ (sum_mem fun b _ ↦ Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨s(b, a), rfl⟩))

/-- The action of the isometries of the split form and of `GL (Fin r) k` preserves the harmonic polynomials. -/
theorem polynomialAction_mem_harmonic {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r))
    (h : Matrix (Fin r) (Fin r) k) {f : MvPolynomial (Fin (2 * r) × Fin r) k} (hf : f ∈ harmonicPolynomials r k) :
    polynomialAction (g ⊗ₖ h) f ∈ harmonicPolynomials r k := by
  intro p hp
  change fischerForm _ k p _ = 0
  rw [polynomialAction_eq_linearSubst_transpose, fischerForm_linearSubst, ← polynomialAction_eq_linearSubst_transpose,
    ← kroneckerMap_transpose]
  exact hf _ (polynomialAction_mem_quadricIdeal (transpose_mul_formMatrix_mul hg) hᵀ hp)

variable [CharZero k]

/-- The harmonic projection commutes with the action of the isometries of the split form and of `GL (Fin r) k`. -/
theorem harmonicProj_polynomialAction {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r))
    (h : Matrix (Fin r) (Fin r) k) (f : MvPolynomial (Fin (2 * r) × Fin r) k) :
    harmonicProj r k (polynomialAction (g ⊗ₖ h) f) = polynomialAction (g ⊗ₖ h) (harmonicProj r k f) := by
  have h1 : f - harmonicProj r k f ∈ quadricIdeal r k := Submodule.sub_projection_mem _ f
  have h2 := (Submodule.projection_apply_eq_zero_iff (isCompl_harmonicPolynomials r k)).2
    (polynomialAction_mem_quadricIdeal hg h h1)
  rw [map_sub, map_sub, sub_eq_zero] at h2
  exact h2.trans (harmonicProj_eq_self (polynomialAction_mem_harmonic hg h (harmonicProj_mem f)))

/-- The harmonic coefficients commute with the action of the isometries of the split form. -/
theorem harmonicCoeff_polynomialAction {g : Matrix (Fin (2 * r)) (Fin (2 * r)) k}
    (hg : g * formMatrix k (2 * r) * gᵀ = formMatrix k (2 * r))
    (a : Sym2 (Fin r) →₀ ℕ) (f : MvPolynomial (Fin (2 * r) × Fin r) k) :
    harmonicCoeff a (polynomialAction (g ⊗ₖ (1 : Matrix (Fin r) (Fin r) k)) f) =
      polynomialAction (g ⊗ₖ (1 : Matrix (Fin r) (Fin r) k)) (harmonicCoeff a f) := by
  classical
  obtain ⟨s, hs⟩ := exists_forall_sum_harmonicCoeff f
  conv_lhs => rw [← hs _ (Finset.subset_insert a s), map_sum]
  simp only [map_mul, polynomialAction_quadricHom hg, symmetricAction_one, AlgHom.id_apply]
  exact harmonicCoeff_sum _ (fun b _ ↦ polynomialAction_mem_harmonic hg 1 (harmonicCoeff_mem b f))
    (Finset.mem_insert_self a s)

end Action

end Functoriality
