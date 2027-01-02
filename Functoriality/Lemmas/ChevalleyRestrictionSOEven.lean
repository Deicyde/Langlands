/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Universal integer Pfaffian and full-degree Chevalley restriction for split `so_{2n}(K)`

For every natural number `n`, this file constructs the characteristic-free Pfaffian over an
arbitrary commutative ring `R`, proves its universal congruence law `pfaffian (Pᵀ * M * P) =
P.det * pfaffian M`, and establishes all-degree surjectivity of the Chevalley restriction
homomorphism for both the full split even orthogonal group `O_{2n}(K)` (onto `W(B_n)`-invariants)
and the split special even orthogonal group `SO_{2n}(K)` (`Type D_n`, onto `W(D_n)`-invariants)
over every field `K` with `(2 : K) ≠ 0` (supporting Theorem 4.8 Piece `4.8b`):

* **Part 1 — Universal integer Pfaffian and characteristic-free congruence law (`pfaffian`,
  `pfaffianPoly`, `pfaffian_conj`, `pfaffian_blockDiag`, `evenIdxPfaffian`)**:
  defines the divided-power exterior-algebra top-degree coefficient `pfaffian M : R` and universal
  polynomial `pfaffianPoly n R` without division by `n!` or `2`, proves functoriality under ring
  homomorphisms `φ (pfaffian M) = pfaffian (M.map φ)`, proves the fundamental identity
  `(n ! : R) * pfaffian M = pfaffianTopCoeff (ω_M ^ n)`, lifts `(n ! : ℤ[P, M])`-scaled congruence invariance
  over the torsion-free universal integer polynomial ring `ℤ[P, M]` to deduce
  `pfaffian (Pᵀ * M * P) = P.det * pfaffian M` for every `2n × 2n` matrix `P` and strictly
  alternating matrix `M` (`Mᵀ = -M`, `∀ i, M i i = 0`) over any commutative ring `R`, and evaluates
  `pfaffian` explicitly on `2 × 2`-interleaved skew-diagonal matrices (`pfaffian_blockDiag`).
* **Part 2 — Classical Weyl invariant rings for `O_{2n}` and `SO_{2n}` (`EvenWeylBC`,
  `EvenWeylBCInvariants`, `EvenWeylD`, `EvenWeylDInvariants`, `evenWeylBCFreePolyEquiv`,
  `evenWeylDFreePolyEquiv`)**:
  develops the hyperoctahedral Weyl group `W(B_n)` and its index-`2` even-signed subgroup `W(D_n)`
  together with their polynomial invariant algebras and Chevalley–Shephard–Todd free polynomial
  isomorphisms when `(2 : K) ≠ 0`, including the unique parity decomposition
  `f = f_+ + (∏ i, X_i) * f_-`.
* **Part 3 — Split even orthogonal Lie algebra `so_{2n}(K)` and groups `O_{2n}(K)`, `SO_{2n}(K)`
  (`S_even`, `IsEvenOrthoLie`, `soEvenLieSubalgebra`, `OEvenGroup`, `SOEvenGroup`,
  `soEvenDiagCartan`, `SOEvenLieCoordRing`, `OEvenLieInvariants`, `SOEvenLieInvariants`)**:
  defines `so_{2n}(K)` with respect to the split symmetric form `S_even = !![0, I_n; I_n, 0]` on
  `Fin n ⊕ Fin n`, realizes `W(B_n) ≤ O_{2n}(K)` and `W(D_n) ≤ SO_{2n}(K)` via coordinate-swap
  signed permutation matrices whose determinant equals the sign-flip parity character, and
  constructs both ambient and intrinsic Chevalley restriction homomorphisms.
* **Part 4 — All-degree surjectivity of Chevalley restriction for `O_{2n}(K)` and `SO_{2n}(K)`
  (`soEvenCharpolyCoeffEven`, `soEvenPfaffianPoly`, `soEvenLiePfaffian`,
  `oEvenChevalleyRestrictHom_surjective`, `soEvenChevalleyRestrictHom_surjective`)**:
  lifts the squared elementary symmetric generators `e_k(X_0^2, …, X_{n-1}^2)` via even
  characteristic-polynomial coefficients and lifts the extra `Type D_n` generator `∏ i, X_i` via the
  `SO_{2n}(K)`-invariant Pfaffian of `S_even * X` (both intrinsically on `K[so_{2n}]` and on the
  ambient matrix polynomial algebra via the alternating projection `S_even * X - Xᵀ * S_even`),
  proving full all-degree surjectivity for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`.
-/

@[expose] public section

open scoped Matrix

namespace Functoriality

/-! ### Part 1: Universal integer Pfaffian and characteristic-free congruence law -/

section UniversalPfaffian

/-- Formal `k`-th elementary symmetric sum of a list in any semiring `A`, providing a division-free
`k`-th divided power `(∑ x_i)^{[k]}` for pairwise-commuting square-zero elements. -/
def pfaffianListElemSymm {A : Type*} [Semiring A] : ℕ → List A → A
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, x :: xs => x * pfaffianListElemSymm k xs + pfaffianListElemSymm (k + 1) xs

@[simp]
private theorem listElemSymm_zero {A : Type*} [Semiring A] (L : List A) :
    pfaffianListElemSymm 0 L = 1 := by
  cases L <;> rfl

@[simp]
private theorem listElemSymm_succ_nil {A : Type*} [Semiring A] (k : ℕ) :
    pfaffianListElemSymm (k + 1) ([] : List A) = 0 :=
  rfl

@[simp]
private theorem listElemSymm_succ_cons {A : Type*} [Semiring A] (k : ℕ) (x : A) (xs : List A) :
    pfaffianListElemSymm (k + 1) (x :: xs) = x * pfaffianListElemSymm k xs + pfaffianListElemSymm (k + 1) xs :=
  rfl

private theorem map_listElemSymm {A B F : Type*} [Semiring A] [Semiring B]
    [FunLike F A B] [RingHomClass F A B] (φ : F) :
    ∀ (k : ℕ) (L : List A), φ (pfaffianListElemSymm k L) = pfaffianListElemSymm k (L.map φ)
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | k + 1, x :: xs => by
    simp only [listElemSymm_succ_cons, List.map_cons, map_add, map_mul,
      map_listElemSymm φ k xs, map_listElemSymm φ (k + 1) xs]

private theorem listElemSymm_gt_length {A : Type*} [Semiring A] :
    ∀ (k : ℕ) (L : List A), L.length < k → pfaffianListElemSymm k L = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | k + 1, _ :: xs, h => by
    have hxs : xs.length < k := Nat.lt_of_succ_lt_succ h
    simp [listElemSymm_gt_length k xs hxs,
      listElemSymm_gt_length (k + 1) xs (Nat.lt_succ_of_lt hxs)]

private theorem listElemSymm_length {A : Type*} [Semiring A] :
    ∀ (L : List A), pfaffianListElemSymm L.length L = L.prod
  | [] => rfl
  | _ :: xs => by
    simp [listElemSymm_length xs,
      listElemSymm_gt_length (xs.length + 1) xs (Nat.lt_succ_self _)]

private theorem listElemSymm_zero_cons {A : Type*} [Semiring A] (k : ℕ) (xs : List A) :
    pfaffianListElemSymm k (0 :: xs) = pfaffianListElemSymm k xs := by
  cases k <;> simp

private theorem listElemSymm_map_filter {α A : Type*} [Semiring A]
    (p : α → Bool) (f : α → A) :
    ∀ (L : List α) (_ : ∀ a ∈ L, p a = false → f a = 0) (k : ℕ),
      pfaffianListElemSymm k (L.map f) = pfaffianListElemSymm k ((L.filter p).map f)
  | [], _, _ => rfl
  | a :: as, hzero, k => by
    have has : ∀ b ∈ as, p b = false → f b = 0 :=
      fun b hb ↦ hzero b (List.mem_cons_of_mem _ hb)
    cases hpa : p a with
    | false =>
      have hfa : f a = 0 := hzero a (List.mem_cons_self ..) hpa
      have hfilt : (a :: as).filter p = as.filter p :=
        List.filter_cons_of_neg (by rw [hpa]; decide)
      rw [List.map_cons, hfa, listElemSymm_zero_cons, hfilt]
      exact listElemSymm_map_filter p f as has k
    | true =>
      have hfilt : (a :: as).filter p = a :: as.filter p := List.filter_cons_of_pos hpa
      rw [List.map_cons, hfilt, List.map_cons]
      cases k with
      | zero => simp
      | succ k =>
        simp only [listElemSymm_succ_cons,
          listElemSymm_map_filter p f as has k,
          listElemSymm_map_filter p f as has (k + 1)]

private theorem pairwise_of_forall_mem {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α), (∀ x ∈ L, ∀ y ∈ L, R x y) → L.Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, h =>
    List.Pairwise.cons
      (fun y hy ↦ h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy))
      (pairwise_of_forall_mem xs fun u hu v hv ↦
        h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))

private theorem mul_nsmul_assoc_right {A : Type*} [Semiring A] (a : A) :
    ∀ (n : ℕ) (b : A), a * (n • b) = n • (a * b)
  | 0, _ => by simp
  | n + 1, b => by rw [succ_nsmul, mul_add, mul_nsmul_assoc_right a n b, succ_nsmul]

private theorem add_pow_of_commute_of_sq_zero {A : Type*} [Semiring A] {x y : A}
    (hxy : Commute x y) (hx : x * x = 0) :
    ∀ k : ℕ, (x + y) ^ (k + 1) = (k + 1) • (x * y ^ k) + y ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ' (x + y) (k + 1), add_pow_of_commute_of_sq_zero hxy hx k,
      mul_add, add_mul, add_mul, mul_nsmul_assoc_right, mul_nsmul_assoc_right,
      ← mul_assoc x x (y ^ k), hx, zero_mul, smul_zero, zero_add, ← mul_assoc y x (y ^ k),
      hxy.symm.eq, mul_assoc x y (y ^ k), ← pow_succ' y k, ← pow_succ' y (k + 1),
      ← add_assoc, ← succ_nsmul]

private theorem list_sum_pow_eq_factorial_nsmul_listElemSymm {A : Type*} [Semiring A] :
    ∀ (L : List A), L.Pairwise Commute → (∀ x ∈ L, x * x = 0) →
      ∀ k : ℕ, L.sum ^ k = k.factorial • pfaffianListElemSymm k L
  | [], _, _, 0 => by simp
  | [], _, _, _ + 1 => by simp
  | _ :: _, _, _, 0 => by simp
  | x :: xs, hcomm, hsq, k + 1 => by
    obtain ⟨hx_xs, hcomm_xs⟩ := List.pairwise_cons.1 hcomm
    have hx_sq : x * x = 0 := hsq x (List.mem_cons_self ..)
    have hsq_xs : ∀ y ∈ xs, y * y = 0 := fun y hy ↦ hsq y (List.mem_cons_of_mem _ hy)
    have ih := list_sum_pow_eq_factorial_nsmul_listElemSymm xs hcomm_xs hsq_xs
    have hcomm_sum : Commute x xs.sum := Commute.list_sum_right _ _ hx_xs
    rw [List.sum_cons, add_pow_of_commute_of_sq_zero hcomm_sum hx_sq k, ih k, ih (k + 1),
      mul_nsmul_assoc_right, smul_smul, ← Nat.factorial_succ, ← nsmul_add, listElemSymm_succ_cons]

private theorem exterior_ι_anticomm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) := by
  have h0 : ExteriorAlgebra.ι R (u + v) * ExteriorAlgebra.ι R (u + v) = 0 :=
    ExteriorAlgebra.ι_sq_zero (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private theorem exterior_ι_commute_two_form {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (u v w : M) :
    Commute (ExteriorAlgebra.ι R u) (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) := by
  change ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) =
    (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) * ExteriorAlgebra.ι R u
  calc ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w)
    _ = (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R w :=
        (mul_assoc _ _ _).symm
    _ = -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) * ExteriorAlgebra.ι R w := by
        rw [exterior_ι_anticomm u v]
    _ = -(ExteriorAlgebra.ι R v * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w)) := by
        rw [neg_mul, mul_assoc]
    _ = -(ExteriorAlgebra.ι R v * -(ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R u)) := by
        rw [exterior_ι_anticomm u w]
    _ = (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) * ExteriorAlgebra.ι R u := by
        rw [mul_neg, neg_neg, mul_assoc]

private theorem exterior_two_form_commute {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a : R) (u₁ v₁ : M) (b : R) (u₂ v₂ : M) :
    Commute (a • (ExteriorAlgebra.ι R u₁ * ExteriorAlgebra.ι R v₁))
      (b • (ExteriorAlgebra.ι R u₂ * ExteriorAlgebra.ι R v₂)) :=
  ((exterior_ι_commute_two_form u₁ u₂ v₂).mul_left
    (exterior_ι_commute_two_form v₁ u₂ v₂)).smul_left a |>.smul_right b

private theorem exterior_two_form_sq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a : R) (u v : M) :
    (a • (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)) *
      (a • (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)) = 0 := by
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hmid :
      (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) *
        (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) = 0 := by
    calc (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) *
            (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)
      _ = ExteriorAlgebra.ι R u *
            ((ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) * ExteriorAlgebra.ι R v) := by
          simp only [mul_assoc]
      _ = ExteriorAlgebra.ι R u *
            (-(ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R v) := by
          rw [exterior_ι_anticomm v u]
      _ = -((ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R u) *
            (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R v)) := by
          simp only [neg_mul, mul_neg, mul_assoc]
      _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
  simp [hmid]

noncomputable def pfaffianTopAltFamily (m : ℕ) (R : Type*) [CommRing R] :
    (k : ℕ) → ((Fin m → R) [⋀^Fin k]→ₗ[R] R)
  | k =>
    if h : k = m then
      Matrix.detRowAlternating.domDomCongr (finCongr h.symm)
    else
      0

/-- Linear functional extracting the top exterior-power (`⋀^m (R^m) → R`) coefficient with respect
to the standard basis `e_0 ∧ … ∧ e_{m-1}`, defined over an arbitrary commutative ring `R` via
`ExteriorAlgebra.liftAlternating` and `Matrix.detRowAlternating`. -/
noncomputable def pfaffianTopCoeff (m : ℕ) (R : Type*) [CommRing R] :
    ExteriorAlgebra R (Fin m → R) →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (pfaffianTopAltFamily m R)

private theorem liftAlternating_list_prod {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : (k : ℕ) → (M [⋀^Fin k]→ₗ[R] N)) :
    ∀ (vs : List M),
      ExteriorAlgebra.liftAlternating f (vs.map (ExteriorAlgebra.ι R)).prod =
        f vs.length vs.get
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.length_nil,
      ExteriorAlgebra.liftAlternating_one]
    congr 1
    ext i
    exact Fin.elim0 i
  | v :: vs => by
    simp only [List.map_cons, List.prod_cons, List.length_cons,
      ExteriorAlgebra.liftAlternating_ι_mul]
    rw [liftAlternating_list_prod (fun k ↦ (f (k + 1)).curryLeft v) vs]
    change f (vs.length + 1) (Fin.cons v vs.get) = f (vs.length + 1) (v :: vs).get
    congr 1
    ext i
    cases i using Fin.cases <;> rfl

private theorem topCoeff_list_prod_length (m : ℕ) (R : Type*) [CommRing R]
    (vs : List (Fin m → R)) (hlen : vs.length = m) :
    pfaffianTopCoeff m R (vs.map (ExteriorAlgebra.ι R)).prod =
      Matrix.det (Matrix.of fun i : Fin m ↦ vs.get (finCongr hlen.symm i)) := by
  rw [pfaffianTopCoeff, liftAlternating_list_prod, pfaffianTopAltFamily]
  simp only [hlen, ↓reduceDIte, AlternatingMap.domDomCongr_apply, Matrix.detRowAlternating]
  rfl

private theorem topCoeff_list_prod_ne (m : ℕ) (R : Type*) [CommRing R]
    (vs : List (Fin m → R)) (hlen : vs.length ≠ m) :
    pfaffianTopCoeff m R (vs.map (ExteriorAlgebra.ι R)).prod = 0 := by
  rw [pfaffianTopCoeff, liftAlternating_list_prod, pfaffianTopAltFamily]
  simp [hlen]

private theorem exteriorAlgebra_mem_span_list_prod {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (x : ExteriorAlgebra R M) :
    x ∈ Submodule.span R {y : ExteriorAlgebra R M |
      ∃ vs : List M, (vs.map (ExteriorAlgebra.ι R)).prod = y} := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    have h1 : (([] : List M).map (ExteriorAlgebra.ι R)).prod = 1 := rfl
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], h1⟩)
  | ι v =>
    exact Submodule.subset_span ⟨[v], by simp⟩
  | mul x y hx hy =>
    induction hx using Submodule.span_induction with
    | mem _ hux =>
      obtain ⟨ux, rfl⟩ := hux
      induction hy using Submodule.span_induction with
      | mem _ huy =>
        obtain ⟨uy, rfl⟩ := huy
        exact Submodule.subset_span ⟨ux ++ uy, by simp [List.prod_append]⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ r ha
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | add x y hx hy =>
    exact Submodule.add_mem _ hx hy

private theorem topCoeff_map_transpose_mulVecLin (m : ℕ) {R : Type*} [CommRing R]
    (P : Matrix (Fin m) (Fin m) R) (x : ExteriorAlgebra R (Fin m → R)) :
    pfaffianTopCoeff m R (ExteriorAlgebra.map Pᵀ.mulVecLin x) = P.det * pfaffianTopCoeff m R x := by
  induction (exteriorAlgebra_mem_span_list_prod x) using Submodule.span_induction with
  | mem _ hvs =>
    obtain ⟨vs, rfl⟩ := hvs
    have hmap :
        ExteriorAlgebra.map Pᵀ.mulVecLin (vs.map (ExteriorAlgebra.ι R)).prod =
          ((vs.map Pᵀ.mulVecLin).map (ExteriorAlgebra.ι R)).prod := by
      rw [map_list_prod]
      congr 1
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    by_cases hlen : vs.length = m
    · have hlen' : (vs.map Pᵀ.mulVecLin).length = m := by simp [hlen]
      rw [topCoeff_list_prod_length m R (vs.map Pᵀ.mulVecLin) hlen',
        topCoeff_list_prod_length m R vs hlen]
      let V : Matrix (Fin m) (Fin m) R :=
        Matrix.of fun i : Fin m ↦ vs.get (finCongr hlen.symm i)
      have hmat :
          (Matrix.of fun i : Fin m ↦
            (vs.map Pᵀ.mulVecLin).get (finCongr hlen'.symm i)) = V * P := by
        ext i j
        simp only [Matrix.of_apply, List.get_eq_getElem, List.getElem_map, finCongr_apply,
          Fin.val_cast, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.mul_apply, V]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm]
      rw [hmat, Matrix.det_mul, mul_comm]
    · have hlen' : (vs.map Pᵀ.mulVecLin).length ≠ m := by simp [hlen]
      rw [topCoeff_list_prod_ne m R (vs.map Pᵀ.mulVecLin) hlen',
        topCoeff_list_prod_ne m R vs hlen, mul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | smul r a _ ha =>
    rw [AlgHom.map_smul_of_tower, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, mul_left_comm]

private noncomputable def extChangeRingAux {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    { ψ : ExteriorAlgebra R (Fin m → R) →+* ExteriorAlgebra S (Fin m → S) //
      (∀ v : Fin m → R, ψ (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι S (φ ∘ v)) ∧
      (∀ r : R, ψ (algebraMap R (ExteriorAlgebra R (Fin m → R)) r) =
        algebraMap S (ExteriorAlgebra S (Fin m → S)) (φ r)) } :=
  letI : Algebra R (ExteriorAlgebra S (Fin m → S)) :=
    RingHom.toAlgebra' ((algebraMap S (ExteriorAlgebra S (Fin m → S))).comp φ)
      fun r y ↦ by simp [Algebra.commutes]
  let fLin : (Fin m → R) →ₗ[R] ExteriorAlgebra S (Fin m → S) :=
    { toFun := fun v ↦ ExteriorAlgebra.ι S (φ ∘ v)
      map_add' := fun u v ↦ by
        have hcomp : φ ∘ (u + v) = (φ ∘ u) + (φ ∘ v) := by ext i; simp
        rw [hcomp, map_add]
      map_smul' := fun r v ↦ by
        have hcomp : φ ∘ (r • v) = φ r • (φ ∘ v) := by ext i; simp
        rw [hcomp, LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        rfl }
  have hsq : ∀ v : Fin m → R, fLin v * fLin v = 0 :=
    fun v ↦ ExteriorAlgebra.ι_sq_zero (φ ∘ v)
  let ψAlg := ExteriorAlgebra.lift R ⟨fLin, hsq⟩
  ⟨ψAlg.toRingHom, fun v ↦ by simp [ψAlg, fLin], fun r ↦ ψAlg.commutes r⟩

private noncomputable def extChangeRing {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    ExteriorAlgebra R (Fin m → R) →+* ExteriorAlgebra S (Fin m → S) :=
  (extChangeRingAux φ).1

@[simp]
private theorem extChangeRing_ι {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : Fin m → R) :
    extChangeRing φ (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι S (φ ∘ v) :=
  (extChangeRingAux φ).2.1 v

@[simp]
private theorem extChangeRing_algebraMap {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) :
    extChangeRing (m := m) φ (algebraMap R (ExteriorAlgebra R (Fin m → R)) r) =
      algebraMap S (ExteriorAlgebra S (Fin m → S)) (φ r) :=
  (extChangeRingAux φ).2.2 r

private theorem extChangeRing_smul {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) (x : ExteriorAlgebra R (Fin m → R)) :
    extChangeRing φ (r • x) = φ r • extChangeRing φ x := by
  rw [Algebra.smul_def, map_mul, extChangeRing_algebraMap, ← Algebra.smul_def]

private theorem map_topCoeff_extChangeRing (m : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : ExteriorAlgebra R (Fin m → R)) :
    φ (pfaffianTopCoeff m R x) = pfaffianTopCoeff m S (extChangeRing φ x) := by
  induction (exteriorAlgebra_mem_span_list_prod x) using Submodule.span_induction with
  | mem _ hvs =>
    obtain ⟨vs, rfl⟩ := hvs
    have hprod :
        extChangeRing φ (vs.map (ExteriorAlgebra.ι R)).prod =
          ((vs.map fun v ↦ φ ∘ v).map (ExteriorAlgebra.ι S)).prod := by
      rw [map_list_prod]
      congr 1
      simp [List.map_map, Function.comp_def]
    rw [hprod]
    by_cases hlen : vs.length = m
    · have hlen' : (vs.map fun v ↦ φ ∘ v).length = m := by simp [hlen]
      rw [topCoeff_list_prod_length m R vs hlen,
        topCoeff_list_prod_length m S (vs.map fun v ↦ φ ∘ v) hlen', RingHom.map_det,
        RingHom.mapMatrix_apply]
      congr 1
      ext i j
      simp
    · have hlen' : (vs.map fun v ↦ φ ∘ v).length ≠ m := by simp [hlen]
      rw [topCoeff_list_prod_ne m R vs hlen,
        topCoeff_list_prod_ne m S (vs.map fun v ↦ φ ∘ v) hlen', map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r a _ ha =>
    rw [map_smul, smul_eq_mul, map_mul, extChangeRing_smul, map_smul, smul_eq_mul, ha]

def pfaffianStdBasisVec {m : ℕ} (R : Type*) [CommRing R] (i : Fin m) : Fin m → R :=
  Pi.single i 1

def pfaffianUpperPairsList (m : ℕ) : List (Fin m × Fin m) :=
  ((List.finRange m).product (List.finRange m)).filter fun p ↦ decide (p.1 < p.2)

private theorem nodup_upperPairsList (m : ℕ) : (pfaffianUpperPairsList m).Nodup :=
  ((List.nodup_finRange m).product (List.nodup_finRange m)).filter _

private theorem mem_upperPairsList {m : ℕ} {p : Fin m × Fin m} :
    p ∈ pfaffianUpperPairsList m ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp [pfaffianUpperPairsList, List.mem_finRange]

noncomputable def pfaffianPairTwoForm {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (p : Fin m × Fin m) :
    ExteriorAlgebra R (Fin m → R) :=
  M p.1 p.2 •
    (ExteriorAlgebra.ι R (pfaffianStdBasisVec R p.1) * ExteriorAlgebra.ι R (pfaffianStdBasisVec R p.2))

noncomputable def pfaffianMatrixTwoForm {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) : ExteriorAlgebra R (Fin m → R) :=
  ((pfaffianUpperPairsList m).map (pfaffianPairTwoForm M)).sum

private theorem matrixTwoForm_eq_finset_sum {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) :
    pfaffianMatrixTwoForm M =
      ∑ p : Fin m × Fin m with p.1 < p.2, pfaffianPairTwoForm M p := by
  let S : Finset (Fin m × Fin m) := (pfaffianUpperPairsList m).toFinset
  have hS : S = Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) := by
    ext p
    simp [S, mem_upperPairsList]
  rw [pfaffianMatrixTwoForm, ← hS, ← List.sum_toFinset _ (nodup_upperPairsList m)]

private theorem mulVecLin_transpose_stdBasisVec {m : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    Pᵀ.mulVecLin (pfaffianStdBasisVec R i) = ∑ r : Fin m, P i r • pfaffianStdBasisVec R r := by
  ext j
  simp [pfaffianStdBasisVec, Pi.single_apply, Finset.sum_apply]

private theorem map_matrixTwoForm_conj {m : ℕ} {R : Type*} [CommRing R]
    (P M : Matrix (Fin m) (Fin m) R) (hskew : Mᵀ = -M) (hdiag : ∀ i, M i i = 0) :
    ExteriorAlgebra.map Pᵀ.mulVecLin (pfaffianMatrixTwoForm M) = pfaffianMatrixTwoForm (Pᵀ * M * P) := by
  let e : Fin m → ExteriorAlgebra R (Fin m → R) := fun r ↦ ExteriorAlgebra.ι R (pfaffianStdBasisVec R r)
  let coeffFn : Fin m × Fin m → R := fun rs ↦
    ∑ p : Fin m × Fin m with p.1 < p.2, (P p.1 rs.1 * M p.1 p.2 * P p.2 rs.2)
  rw [matrixTwoForm_eq_finset_sum, matrixTwoForm_eq_finset_sum, map_sum]
  have hterm (p : Fin m × Fin m) :
      ExteriorAlgebra.map Pᵀ.mulVecLin (pfaffianPairTwoForm M p) =
        ∑ r : Fin m, ∑ s : Fin m, (P p.1 r * M p.1 p.2 * P p.2 s) • (e r * e s) := by
    dsimp only [pfaffianPairTwoForm]
    rw [AlgHom.map_smul_of_tower, map_mul, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, mulVecLin_transpose_stdBasisVec,
      mulVecLin_transpose_stdBasisVec, map_sum, map_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, e]
    congr 1
    ring
  simp_rw [hterm]
  have hswap1 :
      (∑ p : Fin m × Fin m with p.1 < p.2,
        ∑ r : Fin m, ∑ s : Fin m, (P p.1 r * M p.1 p.2 * P p.2 s) • (e r * e s)) =
      ∑ r : Fin m, ∑ s : Fin m, coeffFn (r, s) • (e r * e s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_smul]
  rw [hswap1, ← Fintype.sum_prod_type (fun rs : Fin m × Fin m ↦ coeffFn rs • (e rs.1 * e rs.2))]
  have hdiag_rs (r : Fin m) : coeffFn (r, r) • (e r * e r) = 0 := by
    dsimp [e]
    rw [ExteriorAlgebra.ι_sq_zero, smul_zero]
  have huniv :
      (∑ rs : Fin m × Fin m, coeffFn rs • (e rs.1 * e rs.2)) =
        (∑ rs : Fin m × Fin m with rs.1 < rs.2, coeffFn rs • (e rs.1 * e rs.2)) +
        (∑ rs : Fin m × Fin m with rs.2 < rs.1, coeffFn rs • (e rs.1 * e rs.2)) := by
    rw [← Finset.sum_union]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun rs _ hnot ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      have hrs : rs.1 = rs.2 := le_antisymm (le_of_not_gt hnot.2) (le_of_not_gt hnot.1)
      rcases rs with ⟨r, s⟩
      dsimp at hrs
      subst hrs
      exact hdiag_rs r
    · rw [Finset.disjoint_left]
      intro rs h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
  rw [huniv]
  have hsecond :
      (∑ rs : Fin m × Fin m with rs.2 < rs.1, coeffFn rs • (e rs.1 * e rs.2)) =
        ∑ rs : Fin m × Fin m with rs.1 < rs.2, (-coeffFn (rs.2, rs.1)) • (e rs.1 * e rs.2) := by
    refine Finset.sum_bij (fun rs _ ↦ (rs.2, rs.1)) ?_ ?_ ?_ ?_
    · intro rs hrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
      exact hrs
    · rintro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ h
      dsimp at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · rintro ⟨r, s⟩ hrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
      exact ⟨(s, r), by simp [hrs], rfl⟩
    · rintro ⟨r, s⟩ _
      dsimp [e]
      rw [exterior_ι_anticomm (pfaffianStdBasisVec R r) (pfaffianStdBasisVec R s), smul_neg, neg_smul]
  rw [hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun rs _ ↦ ?_
  dsimp only [pfaffianPairTwoForm, e]
  rw [← add_smul]
  congr 1
  rcases rs with ⟨r, s⟩
  dsimp only [coeffFn]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hMskew (a b : Fin m) : M b a = -M a b := by
    have := congrFun₂ hskew a b
    simpa [Matrix.transpose_apply] using this
  have hrhs :
      (Pᵀ * M * P) r s =
        ∑ ab : Fin m × Fin m, P ab.1 r * M ab.1 ab.2 * P ab.2 s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type (fun ab : Fin m × Fin m ↦ P ab.1 r * M ab.1 ab.2 * P ab.2 s)]
  rw [hrhs]
  have hsplit_ab :
      (∑ ab : Fin m × Fin m, P ab.1 r * M ab.1 ab.2 * P ab.2 s) =
        (∑ ab : Fin m × Fin m with ab.1 < ab.2, P ab.1 r * M ab.1 ab.2 * P ab.2 s) +
        (∑ ab : Fin m × Fin m with ab.2 < ab.1, P ab.1 r * M ab.1 ab.2 * P ab.2 s) := by
    rw [← Finset.sum_union]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ab _ hnot ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      have hab : ab.1 = ab.2 := le_antisymm (le_of_not_gt hnot.2) (le_of_not_gt hnot.1)
      rcases ab with ⟨a, b⟩
      dsimp at hab
      subst hab
      simp [hdiag a]
    · rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
  rw [hsplit_ab]
  have hswap_ab :
      (∑ ab : Fin m × Fin m with ab.2 < ab.1, P ab.1 r * M ab.1 ab.2 * P ab.2 s) =
        ∑ ab : Fin m × Fin m with ab.1 < ab.2, -(P ab.1 s * M ab.1 ab.2 * P ab.2 r) := by
    refine Finset.sum_bij (fun ab _ ↦ (ab.2, ab.1)) ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      exact hab
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      dsimp at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      exact ⟨(b, a), by simp [hab], rfl⟩
    · rintro ⟨a, b⟩ _
      dsimp
      rw [hMskew b a]
      ring
  rw [hswap_ab, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  ring

/-- **Characteristic-free Pfaffian** of a `2n × 2n` matrix `M` over an arbitrary commutative ring
`R`, defined as the standard top-degree (`⋀^{2n} (R^{2n}) ≃ R`) coefficient of the `n`-th
divided-power exterior product `(∑_{i < j} M_{i, j} e_i ∧ e_j)^{[n]}` without dividing by `n!` or
`2`. -/
noncomputable def pfaffian {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  pfaffianTopCoeff (2 * n) R (pfaffianListElemSymm n ((pfaffianUpperPairsList (2 * n)).map (pfaffianPairTwoForm M)))

/-- Functoriality of `pfaffian` under an arbitrary commutative ring homomorphism `φ : R →+* S`. -/
theorem map_pfaffian {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    φ (pfaffian M) = pfaffian (M.map φ) := by
  rw [pfaffian, map_topCoeff_extChangeRing, map_listElemSymm, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ ↦ ?_
  dsimp only [Function.comp_apply, pfaffianPairTwoForm]
  rw [extChangeRing_smul, map_mul, extChangeRing_ι, extChangeRing_ι]
  have hsb (i : Fin (2 * n)) : φ ∘ pfaffianStdBasisVec R i = pfaffianStdBasisVec S i := by
    ext j
    simp [pfaffianStdBasisVec, Pi.single_apply, apply_ite φ]
  rw [hsb, hsb, Matrix.map_apply]

/-- **Universal Pfaffian polynomial** in `MvPolynomial (Fin (2 * n) × Fin (2 * n)) R` over any
commutative ring `R`. -/
noncomputable def pfaffianPoly (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin (2 * n) × Fin (2 * n)) R :=
  pfaffian (Matrix.of fun i j : Fin (2 * n) ↦ MvPolynomial.X (i, j))

/-- Evaluating `pfaffianPoly n R` at the entries of any `2n × 2n` matrix `M` recovers
`pfaffian M`. -/
@[simp]
theorem aeval_pfaffianPoly {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    MvPolynomial.aeval (fun ij : Fin (2 * n) × Fin (2 * n) ↦ M ij.1 ij.2) (pfaffianPoly n R) =
      pfaffian M := by
  change (MvPolynomial.aeval (fun ij : Fin (2 * n) × Fin (2 * n) ↦ M ij.1 ij.2)).toRingHom
    (pfaffianPoly n R) = pfaffian M
  rw [pfaffianPoly, map_pfaffian]
  congr 1
  ext i j
  simp

/-- Fundamental exterior-power identity `(n ! : R) * pfaffian M = pfaffianTopCoeff (ω_M ^ n)` holding over
every commutative ring `R`. -/
theorem factorial_mul_pfaffian {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (n.factorial : R) * pfaffian M = pfaffianTopCoeff (2 * n) R (pfaffianMatrixTwoForm M ^ n) := by
  have hcomm : ((pfaffianUpperPairsList (2 * n)).map (pfaffianPairTwoForm M)).Pairwise Commute := by
    refine pairwise_of_forall_mem _ fun x hx y hy ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact exterior_two_form_commute _ _ _ _ _ _
  have hsq : ∀ x ∈ (pfaffianUpperPairsList (2 * n)).map (pfaffianPairTwoForm M), x * x = 0 := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    exact exterior_two_form_sq_zero _ _ _
  rw [pfaffianMatrixTwoForm, list_sum_pow_eq_factorial_nsmul_listElemSymm _ hcomm hsq n,
    map_nsmul, nsmul_eq_mul, pfaffian]

/-- **Universal characteristic-free Pfaffian congruence law**: for every `2n × 2n` matrix `P` and
every strictly alternating matrix `M` (`Mᵀ = -M` and `∀ i, M i i = 0`) over ANY commutative ring
`R`, `pfaffian (Pᵀ * M * P) = P.det * pfaffian M`. -/
theorem pfaffian_conj {n : ℕ} {R : Type*} [CommRing R]
    (P M : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (hskew : Mᵀ = -M) (hdiag : ∀ i, M i i = 0) :
    pfaffian (Pᵀ * M * P) = P.det * pfaffian M := by
  let Var := (Fin (2 * n) × Fin (2 * n)) ⊕ (Fin (2 * n) × Fin (2 * n))
  let A := MvPolynomial Var ℤ
  let Puniv : Matrix (Fin (2 * n)) (Fin (2 * n)) A :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let Muniv : Matrix (Fin (2 * n)) (Fin (2 * n)) A :=
    Matrix.of fun i j ↦
      if i < j then MvPolynomial.X (Sum.inr (i, j))
      else if j < i then -MvPolynomial.X (Sum.inr (j, i))
      else 0
  have hMuniv_skew : Munivᵀ = -Muniv := by
    apply Matrix.ext
    intro i j
    simp only [Muniv, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases hij : i < j
    · have hnot : ¬ j < i := lt_asymm hij
      simp [hij, hnot]
    · by_cases hji : j < i
      · simp [hij, hji]
      · simp [hij, hji]
  have hMuniv_diag (i : Fin (2 * n)) : Muniv i i = 0 := by
    simp [Muniv]
  have hfac_eq :
      (n.factorial : A) * pfaffian (Punivᵀ * Muniv * Puniv) =
        (n.factorial : A) * (Puniv.det * pfaffian Muniv) := by
    rw [factorial_mul_pfaffian, ← map_matrixTwoForm_conj Puniv Muniv hMuniv_skew hMuniv_diag,
      ← map_pow, topCoeff_map_transpose_mulVecLin, ← mul_left_comm, factorial_mul_pfaffian]
  have hfac_ne : (n.factorial : A) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.constantCoeff : A →+* ℤ) h0
    simp only [map_natCast, map_zero, Nat.cast_eq_zero] at hc
    exact Nat.factorial_ne_zero n hc
  have huniv_eq : pfaffian (Punivᵀ * Muniv * Puniv) = Puniv.det * pfaffian Muniv :=
    mul_left_cancel₀ hfac_ne hfac_eq
  let ψ : A →ₐ[ℤ] R :=
    MvPolynomial.aeval (Sum.elim (fun ij ↦ P ij.1 ij.2) (fun ij ↦ M ij.1 ij.2))
  let φ : A →+* R := ψ.toRingHom
  have hX (v : Var) : φ (MvPolynomial.X v) =
      Sum.elim (fun ij ↦ P ij.1 ij.2) (fun ij ↦ M ij.1 ij.2) v :=
    MvPolynomial.aeval_X _ v
  have hPmap : Puniv.map φ = P := by
    apply Matrix.ext
    intro i j
    simp [Puniv, hX]
  have hMmap : Muniv.map φ = M := by
    apply Matrix.ext
    intro i j
    simp only [Muniv, Matrix.map_apply, Matrix.of_apply]
    by_cases hij : i < j
    · simp [hij, hX]
    · by_cases hji : j < i
      · have hMji : M i j = -M j i := by
          have := congrFun₂ hskew j i
          simpa [Matrix.transpose_apply] using this
        simp [hij, hji, hX, hMji]
      · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst heq
        simp [hdiag i]
  have hconj_map : (Punivᵀ * Muniv * Puniv).map φ = Pᵀ * M * P := by
    have hmul (X Y : Matrix (Fin (2 * n)) (Fin (2 * n)) A) :
        (X * Y).map φ = X.map φ * Y.map φ := by
      apply Matrix.ext; intro i j; simp [Matrix.mul_apply]
    have htr (X : Matrix (Fin (2 * n)) (Fin (2 * n)) A) :
        Xᵀ.map φ = (X.map φ)ᵀ := by
      apply Matrix.ext; intro i j; rfl
    rw [hmul, hmul, htr, hPmap, hMmap]
  have hspec := congrArg φ huniv_eq
  rw [map_pfaffian, hconj_map, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hPmap,
    map_pfaffian, hMmap] at hspec
  exact hspec

/-- Whenever `2` is invertible in `R`, skew-symmetry `Mᵀ = -M` automatically forces `M i i = 0`, so
`pfaffian (Pᵀ * M * P) = P.det * pfaffian M` requires only `Mᵀ = -M`. -/
theorem pfaffian_conj_of_isUnit_two {n : ℕ} {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (P M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hskew : Mᵀ = -M) :
    pfaffian (Pᵀ * M * P) = P.det * pfaffian M := by
  refine pfaffian_conj P M hskew fun i ↦ ?_
  have hii : M i i = -M i i := by
    have := congrFun₂ hskew i i
    simpa [Matrix.transpose_apply] using this
  have h2m : (2 : R) * M i i = 0 := by
    calc (2 : R) * M i i
      _ = M i i + M i i := two_mul _
      _ = M i i + (-M i i) := by nth_rw 2 [hii]
      _ = 0 := add_neg_cancel _
  obtain ⟨u, hu⟩ := h2
  have hu0 : (u : R) * M i i = 0 := by rwa [hu]
  calc M i i
    _ = ((↑u⁻¹ : R) * (u : R)) * M i i := by simp
    _ = (↑u⁻¹ : R) * ((u : R) * M i i) := mul_assoc _ _ _
    _ = 0 := by rw [hu0, mul_zero]

/-- Interleaved `2 × 2` skew-symmetric block-diagonal `2n × 2n` matrix with `k`-th diagonal `2 × 2`
block `!![0, x k; -x k, 0]` at indices `(2k, 2k + 1)`. -/
def skewBlockDiag {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then x ⟨i.1 / 2, by omega⟩
    else if j.1 % 2 = 0 ∧ i.1 = j.1 + 1 then -x ⟨j.1 / 2, by omega⟩
    else 0

private def adjPair (n : ℕ) (k : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)

private def isAdjEvenPair {n : ℕ} (p : Fin (2 * n) × Fin (2 * n)) : Bool :=
  decide (p.1.1 % 2 = 0 ∧ p.2.1 = p.1.1 + 1)

private theorem list_eq_of_nodup_lt {α : Type*} (R : α → α → Prop)
    (hirrefl : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ (L₁ L₂ : List α), L₁.Pairwise R → L₂.Pairwise R →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, hmem => absurd ((hmem a).1 (List.mem_cons_self ..)) (by simp)
  | [], b :: _, _, _, hmem => absurd ((hmem b).2 (List.mem_cons_self ..)) (by simp)
  | a :: as, b :: bs, h1, h2, hmem => by
    obtain ⟨ha_as, has_pw⟩ := List.pairwise_cons.1 h1
    obtain ⟨hb_bs, hbs_pw⟩ := List.pairwise_cons.1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((hmem a).1 (List.mem_cons_self ..)) with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.1 ((hmem b).2 (List.mem_cons_self ..)) with hba | hb_as
        · exact hba.symm
        · exact (hirrefl a (htrans a b a (ha_as b hb_as) (hb_bs a ha_bs))).elim
    subst hab
    congr 1
    refine list_eq_of_nodup_lt R hirrefl htrans as bs has_pw hbs_pw
      fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases List.mem_cons.1 ((hmem x).1 (List.mem_cons_of_mem _ hx)) with rfl | hxb
      · exact (hirrefl x (ha_as x hx)).elim
      · exact hxb
    · rcases List.mem_cons.1 ((hmem x).2 (List.mem_cons_of_mem _ hx)) with rfl | hxa
      · exact (hirrefl x (hb_bs x hx)).elim
      · exact hxa

private def pairLexLt {m : ℕ} (p q : Fin m × Fin m) : Prop :=
  p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.2.1 < q.2.1)

private theorem pairwise_finRange_lt (m : ℕ) :
    (List.finRange m).Pairwise (fun i j : Fin m ↦ i.1 < j.1) := by
  rw [List.pairwise_iff_getElem]
  intro a b _ _ hab
  simp [hab]

private theorem pairwise_product_lex {m : ℕ} :
    ∀ {L : List (Fin m)}, L.Pairwise (fun i j : Fin m ↦ i.1 < j.1) →
      (L.product (List.finRange m)).Pairwise pairLexLt
  | [], _ => List.Pairwise.nil
  | i :: is, hp => by
    obtain ⟨hi_is, his⟩ := List.pairwise_cons.1 hp
    change ((List.finRange m).map (fun j ↦ (i, j)) ++
      is.product (List.finRange m)).Pairwise pairLexLt
    rw [List.pairwise_append]
    refine ⟨?_, pairwise_product_lex his, ?_⟩
    · rw [List.pairwise_map]
      exact (pairwise_finRange_lt m).imp fun h ↦ Or.inr ⟨rfl, h⟩
    · intro p hp₁ q hq₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp₁
      exact Or.inl (hi_is q.1 (List.mem_product.1 hq₂).1)

private theorem filter_upperPairsList_isAdjEvenPair (n : ℕ) :
    (pfaffianUpperPairsList (2 * n)).filter isAdjEvenPair = (List.finRange n).map (adjPair n) := by
  apply list_eq_of_nodup_lt pairLexLt
  · rintro ⟨_, _⟩ (h | ⟨_, h⟩) <;> omega
  · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ (h1 | ⟨h1a, h1b⟩) (h2 | ⟨h2a, h2b⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · exact ((pairwise_product_lex (pairwise_finRange_lt (2 * n))).filter _).filter _
  · rw [List.pairwise_map]
    exact (pairwise_finRange_lt n).imp fun h ↦ Or.inl (by dsimp [adjPair]; omega)
  · rintro ⟨i, j⟩
    simp only [List.mem_filter, pfaffianUpperPairsList, isAdjEvenPair, decide_eq_true_eq,
      List.mem_map, List.mem_finRange, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, _⟩, hmod, hj⟩
      refine ⟨⟨i.1 / 2, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
        (dsimp [adjPair]; omega)
    · rintro ⟨k, h⟩
      obtain ⟨hi, hj⟩ := Prod.mk.inj h
      have hi' : i.1 = 2 * k.1 := congrArg Fin.val hi.symm
      have hj' : j.1 = 2 * k.1 + 1 := congrArg Fin.val hj.symm
      refine ⟨⟨List.mem_product.2 ⟨by simp, by simp⟩, ?_⟩, by omega, by omega⟩
      change i.1 < j.1
      omega

/-- **Pfaffian of a `2 × 2` skew-block-diagonal matrix**: over every commutative ring `R`,
`pfaffian (skewBlockDiag x) = ∏ k : Fin n, x k`. -/
@[simp]
theorem pfaffian_blockDiag {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    pfaffian (skewBlockDiag x) = ∏ k : Fin n, x k := by
  rw [pfaffian]
  have hfilt :
      pfaffianListElemSymm n ((pfaffianUpperPairsList (2 * n)).map (pfaffianPairTwoForm (skewBlockDiag x))) =
        pfaffianListElemSymm n
          (((pfaffianUpperPairsList (2 * n)).filter isAdjEvenPair).map
            (pfaffianPairTwoForm (skewBlockDiag x))) := by
    refine listElemSymm_map_filter isAdjEvenPair (pfaffianPairTwoForm (skewBlockDiag x)) _ ?_ n
    rintro ⟨i, j⟩ hp hfalse
    have hij : i.1 < j.1 := by
      simp only [pfaffianUpperPairsList, List.mem_filter, decide_eq_true_eq] at hp
      exact hp.2
    have hnot : ¬ (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) := by
      simpa [isAdjEvenPair] using hfalse
    have hentry : skewBlockDiag x i j = 0 := by
      dsimp [skewBlockDiag]
      have hnot2 : ¬ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) := by omega
      simp [hnot, hnot2]
    simp [pfaffianPairTwoForm, hentry]
  rw [hfilt, filter_upperPairsList_isAdjEvenPair, List.map_map]
  have hlen :
      ((List.finRange n).map (pfaffianPairTwoForm (skewBlockDiag x) ∘ adjPair n)).length = n := by
    simp
  have helem :
      pfaffianListElemSymm n
        ((List.finRange n).map (pfaffianPairTwoForm (skewBlockDiag x) ∘ adjPair n)) =
        ((List.finRange n).map (pfaffianPairTwoForm (skewBlockDiag x) ∘ adjPair n)).prod := by
    simpa [hlen] using
      listElemSymm_length
        ((List.finRange n).map (pfaffianPairTwoForm (skewBlockDiag x) ∘ adjPair n))
  rw [helem]
  have hprod :
      ∀ (ks : List (Fin n)),
        (ks.map (pfaffianPairTwoForm (skewBlockDiag x) ∘ adjPair n)).prod =
          (ks.map x).prod •
            ((ks.flatMap fun k ↦
              [pfaffianStdBasisVec R ⟨2 * k.1, by omega⟩,
               pfaffianStdBasisVec R ⟨2 * k.1 + 1, by omega⟩]).map (ExteriorAlgebra.ι R)).prod := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hk_entry : skewBlockDiag x (adjPair n k).1 (adjPair n k).2 = x k := by
        dsimp [skewBlockDiag, adjPair]
        have hmod : (2 * k.1) % 2 = 0 := by omega
        simp [hmod]
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, Function.comp_apply]
      rw [ih]
      dsimp only [pfaffianPairTwoForm]
      rw [hk_entry, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      congr 1
      dsimp only [adjPair]
      simp [mul_assoc]
  rw [hprod (List.finRange n), map_smul, smul_eq_mul]
  have hxprod : ((List.finRange n).map x).prod = ∏ k : Fin n, x k := by
    rw [Finset.prod_eq_multiset_prod]
    rfl
  let basisList : List (Fin (2 * n) → R) :=
    (List.finRange n).flatMap fun k ↦
      [pfaffianStdBasisVec R ⟨2 * k.1, by omega⟩, pfaffianStdBasisVec R ⟨2 * k.1 + 1, by omega⟩]
  have hbl_eq : basisList = (List.finRange (2 * n)).map (pfaffianStdBasisVec R) := by
    have hidx :
        ((List.finRange n).flatMap fun k : Fin n ↦
          ([⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩] : List (Fin (2 * n)))) =
          List.finRange (2 * n) := by
      apply list_eq_of_nodup_lt (fun i j : Fin (2 * n) ↦ i.1 < j.1)
      · intro _ h; omega
      · intro _ _ _ _ _; omega
      · have hfn : ∀ (ks : List (Fin n)), ks.Pairwise (fun a b : Fin n ↦ a.1 < b.1) →
            (ks.flatMap fun k : Fin n ↦
              ([⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩] : List (Fin (2 * n)))).Pairwise
              (fun i j : Fin (2 * n) ↦ i.1 < j.1) := by
          intro ks hks
          induction ks with
          | nil => exact List.Pairwise.nil
          | cons k ks ih =>
            obtain ⟨hk, hks'⟩ := List.pairwise_cons.1 hks
            simp only [List.flatMap_cons]
            rw [List.pairwise_append]
            refine ⟨by simp, ih hks', ?_⟩
            intro u hu v hv
            obtain ⟨k', hk', hv'⟩ := List.mem_flatMap.1 hv
            have _ : k.1 < k'.1 := hk k' hk'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv'
            rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl <;> dsimp <;> omega
        exact hfn (List.finRange n) (pairwise_finRange_lt n)
      · exact pairwise_finRange_lt (2 * n)
      · intro r
        simp only [List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil,
          or_false, true_and, iff_true]
        refine ⟨⟨r.1 / 2, by omega⟩, ?_⟩
        by_cases hmod : r.1 % 2 = 0
        · exact Or.inl (Fin.ext (by dsimp; omega))
        · exact Or.inr (Fin.ext (by dsimp; omega))
    dsimp [basisList]
    rw [← hidx, List.map_flatMap]
    rfl
  change ((List.finRange n).map x).prod *
      pfaffianTopCoeff (2 * n) R (basisList.map (ExteriorAlgebra.ι R)).prod = _
  rw [hxprod, hbl_eq]
  have hlen_bl : ((List.finRange (2 * n)).map (pfaffianStdBasisVec R)).length = 2 * n := by simp
  rw [topCoeff_list_prod_length (2 * n) R _ hlen_bl]
  have hid :
      (Matrix.of fun i : Fin (2 * n) ↦
        ((List.finRange (2 * n)).map (pfaffianStdBasisVec R)).get (finCongr hlen_bl.symm i)) = 1 := by
    ext i j
    simp [pfaffianStdBasisVec, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hid, Matrix.det_one, mul_one]

/-- Index type `Fin n ⊕ Fin n` for the standard `2n`-dimensional split even orthogonal
representation `so_{2n}(K)`. -/
abbrev EvenOrthoIdx (n : ℕ) : Type :=
  Fin n ⊕ Fin n

/-- Canonical interleaving bijection `(Fin n ⊕ Fin n) ≃ Fin (2 * n)` sending `Sum.inl k ↦ 2 * k`
and `Sum.inr k ↦ 2 * k + 1`, pairing each isotropic basis vector with its dual partner. -/
def evenOrthoFinEquiv (n : ℕ) : EvenOrthoIdx n ≃ Fin (2 * n) where
  toFun
    | Sum.inl k => ⟨2 * k.1, by omega⟩
    | Sum.inr k => ⟨2 * k.1 + 1, by omega⟩
  invFun r :=
    if r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩ else Sum.inr ⟨r.1 / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl k =>
      have hmod : (2 * k.1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | inr k =>
      have hmod : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv r := by
    by_cases hmod : r.1 % 2 = 0
    · simp only [hmod, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · simp only [hmod, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)

/-- Characteristic-free Pfaffian on `(Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)` matrices induced by the
interleaving equivalence `evenOrthoFinEquiv n`. -/
noncomputable def evenIdxPfaffian {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R) : R :=
  pfaffian (M.reindex (evenOrthoFinEquiv n) (evenOrthoFinEquiv n))

/-- Functoriality of `evenIdxPfaffian` under ring homomorphisms `φ : R →+* S`. -/
theorem map_evenIdxPfaffian {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R) :
    φ (evenIdxPfaffian M) = evenIdxPfaffian (M.map φ) := by
  rw [evenIdxPfaffian, map_pfaffian, evenIdxPfaffian]
  congr 1

/-- **Characteristic-free congruence law for `evenIdxPfaffian`**: for every `(Fin n ⊕ Fin n)`
matrix `P` and strictly alternating matrix `M` (`Mᵀ = -M` and `∀ i, M i i = 0`) over ANY
commutative ring `R`, `evenIdxPfaffian (Pᵀ * M * P) = P.det * evenIdxPfaffian M`. -/
theorem evenIdxPfaffian_conj {n : ℕ} {R : Type*} [CommRing R]
    (P M : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R)
    (hskew : Mᵀ = -M) (hdiag : ∀ i, M i i = 0) :
    evenIdxPfaffian (Pᵀ * M * P) = P.det * evenIdxPfaffian M := by
  let e := evenOrthoFinEquiv n
  have hre_conj :
      (Pᵀ * M * P).reindex e e = (P.reindex e e)ᵀ * M.reindex e e * P.reindex e e := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [← e.symm.sum_comp]
  have hre_skew : (M.reindex e e)ᵀ = -M.reindex e e := by
    apply Matrix.ext
    intro i j
    have hij := congrFun₂ hskew (e.symm i) (e.symm j)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply] using hij
  have hre_diag (i : Fin (2 * n)) : (M.reindex e e) i i = 0 := by
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hdiag (e.symm i)
  rw [evenIdxPfaffian, hre_conj, pfaffian_conj _ _ hre_skew hre_diag,
    Matrix.det_reindex_self, evenIdxPfaffian]

end UniversalPfaffian

/-! ### Part 2: Classical Weyl invariant rings `W(B_n)` and `W(D_n)` for `O_{2n}` and `SO_{2n}` -/

section EvenOrthoWeylInvariants

def soEvenUnitSign (b : Bool) : ℤˣ :=
  if b then -1 else 1

@[simp]
theorem soEvenUnitSign_false : soEvenUnitSign false = 1 :=
  rfl

@[simp]
theorem soEvenUnitSign_true : soEvenUnitSign true = -1 :=
  rfl

@[simp]
theorem soEvenUnitSign_bne (a b : Bool) :
    soEvenUnitSign (a != b) = soEvenUnitSign a * soEvenUnitSign b := by
  cases a <;> cases b <;> rfl

def soEvenRingSign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

@[simp]
theorem soEvenRingSign_false (R : Type*) [Ring R] : soEvenRingSign R false = 1 :=
  rfl

@[simp]
theorem soEvenRingSign_true (R : Type*) [Ring R] : soEvenRingSign R true = -1 :=
  rfl

theorem soEvenRingSign_eq_unitCast (R : Type*) [Ring R] (b : Bool) :
    soEvenRingSign R b = ((soEvenUnitSign b : ℤ) : R) := by
  cases b <;> simp [soEvenRingSign, soEvenUnitSign]

@[simp]
theorem soEvenRingSign_bne (R : Type*) [Ring R] (a b : Bool) :
    soEvenRingSign R (a != b) = soEvenRingSign R a * soEvenRingSign R b := by
  cases a <;> cases b <;> simp [soEvenRingSign]

@[simp]
theorem soEvenRingSign_sq (R : Type*) [Ring R] (b : Bool) :
    soEvenRingSign R b ^ 2 = 1 := by
  cases b <;> simp [soEvenRingSign, sq]

/-- Hyperoctahedral Weyl group `W(B_n) = (Fin n → Bool) ⋊ Equiv.Perm (Fin n)` acting as the full
orthogonal Weyl group of `O_{2n}(K)` on the diagonal Cartan coordinates `X_0, …, X_{n-1}`. -/
@[ext]
structure EvenWeylBC (n : ℕ) where
  /-- Coordinate sign flips (`false` for `+1`, `true` for `-1`). -/
  sign : Fin n → Bool
  /-- Coordinate permutation in `Equiv.Perm (Fin n)`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- Canonical bijection between `EvenWeylBC n` and `(Fin n → Bool) × Equiv.Perm (Fin n)`. -/
def evenWeylBCEquivProd (n : ℕ) : EvenWeylBC n ≃ (Fin n → Bool) × Equiv.Perm (Fin n) where
  toFun w := (w.sign, w.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeEvenWeylBC (n : ℕ) : Fintype (EvenWeylBC n) :=
  Fintype.ofEquiv _ (evenWeylBCEquivProd n).symm

instance instGroupEvenWeylBC (n : ℕ) : Group (EvenWeylBC n) where
  one := ⟨fun _ ↦ false, 1⟩
  mul u v := ⟨fun i ↦ (v.sign i != u.sign (v.perm i)), u.perm * v.perm⟩
  inv u := ⟨fun i ↦ u.sign (u.perm⁻¹ i), u.perm⁻¹⟩
  mul_assoc u v w := EvenWeylBC.ext
    (funext fun i ↦ by
      change ((w.sign i != (v.sign (w.perm i) != u.sign (v.perm (w.perm i)))) : Bool) =
        ((w.sign i != v.sign (w.perm i)) != u.sign ((v.perm * w.perm) i))
      rw [Equiv.Perm.mul_apply, Bool.bne_assoc])
    (mul_assoc u.perm v.perm w.perm)
  one_mul u := EvenWeylBC.ext
    (funext fun i ↦ by change (u.sign i != false) = u.sign i; simp)
    (one_mul u.perm)
  mul_one u := EvenWeylBC.ext
    (funext fun i ↦ by change (false != u.sign i) = u.sign i; simp)
    (mul_one u.perm)
  inv_mul_cancel u := EvenWeylBC.ext
    (funext fun i ↦ by change (u.sign i != u.sign (u.perm⁻¹ (u.perm i))) = false; simp)
    (inv_mul_cancel u.perm)

namespace EvenWeylBC

@[simp]
theorem one_sign {n : ℕ} (i : Fin n) : (1 : EvenWeylBC n).sign i = false :=
  rfl

@[simp]
theorem one_perm {n : ℕ} : (1 : EvenWeylBC n).perm = 1 :=
  rfl

@[simp]
theorem mul_sign {n : ℕ} (u v : EvenWeylBC n) (i : Fin n) :
    (u * v).sign i = (v.sign i != u.sign (v.perm i)) :=
  rfl

@[simp]
theorem mul_perm {n : ℕ} (u v : EvenWeylBC n) : (u * v).perm = u.perm * v.perm :=
  rfl

/-- Group embedding of pure permutations `Equiv.Perm (Fin n) →* EvenWeylBC n`. -/
def ofPerm {n : ℕ} : Equiv.Perm (Fin n) →* EvenWeylBC n where
  toFun σ := ⟨fun _ ↦ false, σ⟩
  map_one' := rfl
  map_mul' _ _ := EvenWeylBC.ext (funext fun _ ↦ rfl) rfl

/-- Single coordinate sign-reflection negating coordinate `j` and fixing all other coordinates. -/
def signFlip {n : ℕ} (j : Fin n) : EvenWeylBC n :=
  ⟨fun i ↦ decide (i = j), 1⟩

@[simp]
theorem signFlip_mul_self {n : ℕ} (j : Fin n) :
    signFlip j * signFlip j = (1 : EvenWeylBC n) :=
  EvenWeylBC.ext
    (funext fun i ↦ by change (decide (i = j) != decide (i = j)) = false; simp)
    (one_mul 1)

end EvenWeylBC

/-- Signed-permutation `K`-algebra endomorphism of `MvPolynomial (Fin n) K` attached to
`w : EvenWeylBC n`. -/
noncomputable def evenWeylBCAlgHom {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦
    MvPolynomial.C (soEvenRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)

@[simp]
theorem evenWeylBCAlgHom_X {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) (i : Fin n) :
    evenWeylBCAlgHom K w (MvPolynomial.X i) =
      MvPolynomial.C (soEvenRingSign K (w.sign i)) * MvPolynomial.X (w.perm i) := by
  simp [evenWeylBCAlgHom]

@[simp]
theorem evenWeylBCAlgHom_C {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) (r : K) :
    evenWeylBCAlgHom K w (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

@[simp]
theorem evenWeylBCAlgHom_one {n : ℕ} (K : Type*) [CommRing K] :
    evenWeylBCAlgHom K (1 : EvenWeylBC n) = AlgHom.id K (MvPolynomial (Fin n) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem evenWeylBCAlgHom_mul {n : ℕ} (K : Type*) [CommRing K] (u v : EvenWeylBC n) :
    evenWeylBCAlgHom K (u * v) = (evenWeylBCAlgHom K u).comp (evenWeylBCAlgHom K v) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, evenWeylBCAlgHom_X, map_mul, evenWeylBCAlgHom_C,
    EvenWeylBC.mul_sign, EvenWeylBC.mul_perm, Equiv.Perm.mul_apply, soEvenRingSign_bne]
  ring

@[simp]
theorem evenWeylBCAlgHom_ofPerm {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    evenWeylBCAlgHom K (EvenWeylBC.ofPerm σ) = MvPolynomial.rename σ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [EvenWeylBC.ofPerm]

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(B_n)}` of `EvenWeylBC n`-invariant polynomials. -/
noncomputable def EvenWeylBCInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w : EvenWeylBC n, evenWeylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

noncomputable def soEvenSqSubAlgHom (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.X i ^ 2

private noncomputable def soEvenDoubleExp {n : ℕ} (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapRange (2 * ·) (Nat.mul_zero 2)

private theorem soEvenDoubleExp_injective (n : ℕ) :
    Function.Injective (soEvenDoubleExp (n := n)) := by
  intro d₁ d₂ h
  ext i
  have hi := congrArg (fun e : Fin n →₀ ℕ ↦ e i) h
  dsimp [soEvenDoubleExp] at hi
  omega

private theorem soEvenSqSubAlgHom_monomial {n : ℕ} {K : Type*} [CommSemiring K]
    (d : Fin n →₀ ℕ) (r : K) :
    soEvenSqSubAlgHom n K (MvPolynomial.monomial d r) =
      MvPolynomial.monomial (soEvenDoubleExp d) r := by
  induction d using Finsupp.induction₂ with
  | zero =>
    have h0 : soEvenDoubleExp (0 : Fin n →₀ ℕ) = 0 := by ext i; rfl
    simp [h0, MvPolynomial.monomial_zero']
  | add_single i k d _ _ ih =>
    have hmul : MvPolynomial.monomial (d + Finsupp.single i k) r =
        MvPolynomial.monomial d r * (MvPolynomial.X i) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    have hadd : soEvenDoubleExp (d + Finsupp.single i k) =
        soEvenDoubleExp d + Finsupp.single i (2 * k) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [soEvenDoubleExp, Nat.mul_add]
      · simp [soEvenDoubleExp, Finsupp.single_eq_of_ne hji]
    have hX : soEvenSqSubAlgHom n K (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by
      simp [soEvenSqSubAlgHom]
    rw [hmul, map_mul, ih, map_pow, hX, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, hadd]

private theorem soEvenSqSubAlgHom_injective (n : ℕ) (K : Type*) [CommSemiring K] :
    Function.Injective (soEvenSqSubAlgHom n K) := by
  have hcoeff (g : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
      (soEvenSqSubAlgHom n K g).coeff (soEvenDoubleExp d) = g.coeff d := by
    induction g using MvPolynomial.induction_on' with
    | monomial e r =>
      rw [soEvenSqSubAlgHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [(soEvenDoubleExp_injective n).eq_iff]
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
        add_apply, hp, hq]
  intro g₁ g₂ h
  ext d
  rw [← hcoeff g₁ d, ← hcoeff g₂ d, h]

private theorem rename_soEvenSqSubAlgHom {n : ℕ} {K : Type*} [CommSemiring K]
    (σ : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) K) :
    MvPolynomial.rename σ (soEvenSqSubAlgHom n K g) =
      soEvenSqSubAlgHom n K (MvPolynomial.rename σ g) := by
  change ((MvPolynomial.rename σ).comp (soEvenSqSubAlgHom n K)) g =
    ((soEvenSqSubAlgHom n K).comp (MvPolynomial.rename σ)) g
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [soEvenSqSubAlgHom]

private theorem evenWeylBCAlgHom_soEvenSqSubAlgHom {n : ℕ} {K : Type*} [CommRing K]
    (w : EvenWeylBC n) (g : MvPolynomial (Fin n) K) :
    evenWeylBCAlgHom K w (soEvenSqSubAlgHom n K g) =
      soEvenSqSubAlgHom n K (MvPolynomial.rename w.perm g) := by
  change ((evenWeylBCAlgHom K w).comp (soEvenSqSubAlgHom n K)) g =
    ((soEvenSqSubAlgHom n K).comp (MvPolynomial.rename w.perm)) g
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  have hX : soEvenSqSubAlgHom n K (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by
    simp [soEvenSqSubAlgHom]
  have hX' : soEvenSqSubAlgHom n K (MvPolynomial.X (w.perm i)) = MvPolynomial.X (w.perm i) ^ 2 := by
    simp [soEvenSqSubAlgHom]
  simp only [AlgHom.comp_apply, hX, MvPolynomial.rename_X, hX', map_pow, evenWeylBCAlgHom_X,
    mul_pow, ← MvPolynomial.C_pow, soEvenRingSign_sq, map_one, one_mul]

private theorem coeff_evenWeylBCAlgHom_signFlip {n : ℕ} {K : Type*} [CommRing K]
    (j : Fin n) (f : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (evenWeylBCAlgHom K (EvenWeylBC.signFlip j) f).coeff m = (-1 : K) ^ (m j) * f.coeff m := by
  have hmon (e : Fin n →₀ ℕ) (r : K) :
      evenWeylBCAlgHom K (EvenWeylBC.signFlip j) (MvPolynomial.monomial e r) =
        MvPolynomial.monomial e ((-1 : K) ^ (e j) * r) := by
    rw [evenWeylBCAlgHom, MvPolynomial.aeval_monomial]
    have hK : (e.prod fun i k ↦ soEvenRingSign K (decide (i = j)) ^ k) = (-1 : K) ^ (e j) := by
      rw [Finsupp.prod]
      by_cases hej : j ∈ e.support
      · rw [Finset.prod_eq_single j]
        · simp [soEvenRingSign]
        · intro i _ hij; simp [hij, soEvenRingSign]
        · intro hnot; exact (hnot hej).elim
      · have h0 : e j = 0 := Finsupp.notMem_support_iff.1 hej
        rw [h0, pow_zero]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hej (h ▸ hi)
        simp [hij, soEvenRingSign]
    have hprod :
        (e.prod fun i k ↦
          (MvPolynomial.C (soEvenRingSign K ((EvenWeylBC.signFlip j).sign i)) *
            MvPolynomial.X ((EvenWeylBC.signFlip j).perm i)) ^ k) =
          MvPolynomial.C ((-1 : K) ^ (e j)) * MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      simp only [EvenWeylBC.signFlip, Equiv.Perm.coe_one, id_eq, mul_pow, ← MvPolynomial.C_pow]
      rw [Finsupp.prod_mul,
        ← map_finsuppProd (MvPolynomial.C : K →+* MvPolynomial (Fin n) K), hK]
    rw [MvPolynomial.algebraMap_eq, hprod, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm r,
      MvPolynomial.C_mul_monomial, mul_one]
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hme
    · subst hme; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq, mul_add]

private theorem mem_evenWeylBCInvariants_iff_exists_symmetric_sq {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {f : MvPolynomial (Fin n) K} :
    f ∈ EvenWeylBCInvariants n K ↔
      ∃ g ∈ MvPolynomial.symmetricSubalgebra (Fin n) K, soEvenSqSubAlgHom n K g = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · classical
    have heven : ∀ m ∈ f.support, ∀ j : Fin n, Even (m j) := by
      intro m hm j
      rw [MvPolynomial.mem_support_iff] at hm
      have hcoeff : (evenWeylBCAlgHom K (EvenWeylBC.signFlip j) f).coeff m = f.coeff m :=
        congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff m) (hf (EvenWeylBC.signFlip j))
      rw [coeff_evenWeylBCAlgHom_signFlip] at hcoeff
      rcases Nat.even_or_odd (m j) with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow, neg_one_mul] at hcoeff
        have h2c : (2 : K) * f.coeff m = 0 := by
          calc (2 : K) * f.coeff m
            _ = f.coeff m + f.coeff m := two_mul _
            _ = -f.coeff m + f.coeff m := by nth_rw 1 [← hcoeff]
            _ = 0 := neg_add_cancel _
        exact (hm ((mul_eq_zero.1 h2c).resolve_left h2)).elim
    let halfExp : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun m ↦ m.mapRange (· / 2) (Nat.zero_div 2)
    let g : MvPolynomial (Fin n) K :=
      ∑ m ∈ f.support, MvPolynomial.monomial (halfExp m) (f.coeff m)
    have hgf : soEvenSqSubAlgHom n K g = f := by
      dsimp only [g]
      rw [map_sum]
      conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [soEvenSqSubAlgHom_monomial]
      have hhalf : soEvenDoubleExp (halfExp m) = m := by
        ext i
        obtain ⟨k, hk⟩ := heven m hm i
        change 2 * (m i / 2) = m i
        omega
      rw [hhalf]
    refine ⟨g, fun σ ↦ ?_, hgf⟩
    apply soEvenSqSubAlgHom_injective n K
    rw [← rename_soEvenSqSubAlgHom, ← evenWeylBCAlgHom_ofPerm, hgf]
    exact hf (EvenWeylBC.ofPerm σ)
  · rintro ⟨g, hg, rfl⟩ w
    rw [evenWeylBCAlgHom_soEvenSqSubAlgHom, hg w.perm]

/-- The `k`-th squared elementary symmetric polynomial `e_k(X_0^2, …, X_{n-1}^2)` generating
`EvenWeylBCInvariants n K`. -/
noncomputable def soEvenEsymmSq (n : ℕ) (K : Type*) [CommSemiring K] (k : ℕ) :
    MvPolynomial (Fin n) K :=
  soEvenSqSubAlgHom n K (MvPolynomial.esymm (Fin n) K k)

theorem soEvenEsymmSq_mem_evenWeylBCInvariants (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    soEvenEsymmSq n K k ∈ EvenWeylBCInvariants n K := by
  intro w
  rw [soEvenEsymmSq, evenWeylBCAlgHom_soEvenSqSubAlgHom,
    (MvPolynomial.esymm_isSymmetric (Fin n) K k) w.perm]

/-- Free polynomial generator homomorphism `MvPolynomial (Fin n) K →ₐ[K] EvenWeylBCInvariants n K`
sending `X i ↦ soEvenEsymmSq n K (i + 1)`. -/
noncomputable def soEvenEsymmSqAlgHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] EvenWeylBCInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨soEvenEsymmSq n K (i.1 + 1), soEvenEsymmSq_mem_evenWeylBCInvariants n K (i.1 + 1)⟩

private theorem coe_soEvenEsymmSqAlgHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin n) K) :
    (soEvenEsymmSqAlgHom n K p : MvPolynomial (Fin n) K) =
      soEvenSqSubAlgHom n K ((MvPolynomial.esymmAlgHom (Fin n) K n p).1) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, hp, hq, ← map_add, ← Subalgebra.coe_add, ← map_add]
  | mul_X p i hp =>
    rw [map_mul, Subalgebra.coe_mul, hp, map_mul, Subalgebra.coe_mul, map_mul]
    congr 1
    simp [soEvenEsymmSqAlgHom, MvPolynomial.esymmAlgHom, soEvenEsymmSq]

theorem soEvenEsymmSqAlgHom_injective (n : ℕ) (K : Type*) [CommRing K] :
    Function.Injective (soEvenEsymmSqAlgHom n K) := by
  intro p₁ p₂ h
  have hval : (soEvenEsymmSqAlgHom n K p₁ : MvPolynomial (Fin n) K) =
      (soEvenEsymmSqAlgHom n K p₂ : MvPolynomial (Fin n) K) := congrArg Subtype.val h
  rw [coe_soEvenEsymmSqAlgHom_apply, coe_soEvenEsymmSqAlgHom_apply] at hval
  have hesymm := Subtype.ext (soEvenSqSubAlgHom_injective n K hval)
  exact (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).injective hesymm

theorem soEvenEsymmSqAlgHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soEvenEsymmSqAlgHom n K) := by
  intro f
  obtain ⟨g, hg, hgf⟩ := (mem_evenWeylBCInvariants_iff_exists_symmetric_sq h2).1 f.2
  let p := (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).symm ⟨g, hg⟩
  refine ⟨p, Subtype.ext ?_⟩
  rw [coe_soEvenEsymmSqAlgHom_apply]
  have hp : (MvPolynomial.esymmAlgHom (Fin n) K n p).1 = g :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).apply_symm_apply ⟨g, hg⟩)
  rw [hp, hgf]

/-- **Chevalley–Shephard–Todd polynomial isomorphism for `W(B_n)`**: over any field `K` with
`(2 : K) ≠ 0`, `MvPolynomial (Fin n) K ≃ₐ[K] EvenWeylBCInvariants n K`. -/
noncomputable def evenWeylBCFreePolyEquiv (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] EvenWeylBCInvariants n K :=
  AlgEquiv.ofBijective (soEvenEsymmSqAlgHom n K)
    ⟨soEvenEsymmSqAlgHom_injective n K, soEvenEsymmSqAlgHom_surjective n h2⟩

/-- Total sign-flip parity character `EvenWeylBC n →* ℤˣ` sending `w` to `∏ i, (-1)^{w.sign i}`. -/
def evenTotalSignHom (n : ℕ) : EvenWeylBC n →* ℤˣ where
  toFun w := ∏ i : Fin n, soEvenUnitSign (w.sign i)
  map_one' := by simp
  map_mul' u v := by
    simp only [EvenWeylBC.mul_sign, soEvenUnitSign_bne, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp v.perm (fun i ↦ soEvenUnitSign (u.sign i)), mul_comm]

@[simp]
theorem evenTotalSignHom_signFlip {n : ℕ} (j : Fin n) :
    evenTotalSignHom n (EvenWeylBC.signFlip j) = -1 := by
  dsimp [evenTotalSignHom, EvenWeylBC.signFlip]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

private theorem prod_soEvenRingSign_eq_evenTotalSignHom {n : ℕ} (R : Type*) [CommRing R]
    (w : EvenWeylBC n) :
    (∏ i : Fin n, soEvenRingSign R (w.sign i)) = ((evenTotalSignHom n w : ℤ) : R) := by
  simp only [soEvenRingSign_eq_unitCast]
  rw [← Int.cast_prod]
  congr 1
  simp [evenTotalSignHom]

/-- Index-`2` even-signed Weyl subgroup `W(D_n) = ker (evenTotalSignHom n) ≤ W(B_n)` of the split
special even orthogonal group `SO_{2n}(K)`. -/
def EvenWeylD (n : ℕ) : Subgroup (EvenWeylBC n) :=
  (evenTotalSignHom n).ker

theorem mem_evenWeylD {n : ℕ} {w : EvenWeylBC n} :
    w ∈ EvenWeylD n ↔ evenTotalSignHom n w = 1 :=
  MonoidHom.mem_ker

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(D_n)}` of `EvenWeylD n`-invariant polynomials. -/
noncomputable def EvenWeylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w ∈ EvenWeylD n, evenWeylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w hw := by rw [map_mul, ha w hw, hb w hw]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

theorem evenWeylBCInvariants_le_evenWeylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    EvenWeylBCInvariants n K ≤ EvenWeylDInvariants n K :=
  fun _ hf w _ ↦ hf w

/-- Cartan Pfaffian product `∏ i : Fin n, X i` generating `EvenWeylDInvariants n K` over
`EvenWeylBCInvariants n K`. -/
noncomputable def soEvenPfaffDiag (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin n) K :=
  ∏ i : Fin n, MvPolynomial.X i

private theorem esymm_self_eq_soEvenPfaffDiag (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial.esymm (Fin n) K n = soEvenPfaffDiag n K := by
  rw [MvPolynomial.esymm_eq_sum_monomial]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simpa [Finset.mem_powersetCard] using (Finset.card_eq_iff_eq_univ (s := s))
  rw [hpow, Finset.sum_singleton, soEvenPfaffDiag]
  have hmon : ∀ t : Finset (Fin n),
      (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin n) K)) =
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : K) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rw [hmon Finset.univ]

theorem soEvenPfaffDiag_sq_eq_soEvenEsymmSq (n : ℕ) (K : Type*) [CommSemiring K] :
    soEvenPfaffDiag n K ^ 2 = soEvenEsymmSq n K n := by
  rw [soEvenEsymmSq, esymm_self_eq_soEvenPfaffDiag, soEvenPfaffDiag, map_prod]
  simp [soEvenSqSubAlgHom, Finset.prod_pow]

theorem evenWeylBCAlgHom_soEvenPfaffDiag {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) :
    evenWeylBCAlgHom K w (soEvenPfaffDiag n K) =
      MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) * soEvenPfaffDiag n K := by
  rw [soEvenPfaffDiag, map_prod]
  simp only [evenWeylBCAlgHom_X, Finset.prod_mul_distrib, ← map_prod,
    prod_soEvenRingSign_eq_evenTotalSignHom]
  rw [Equiv.prod_comp w.perm MvPolynomial.X]

theorem soEvenPfaffDiag_mem_evenWeylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    soEvenPfaffDiag n K ∈ EvenWeylDInvariants n K := by
  intro w hw
  rw [evenWeylBCAlgHom_soEvenPfaffDiag, mem_evenWeylD.1 hw]
  simp

private noncomputable def soEvenAllOnesExp (n : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i 1

private theorem soEvenPfaffDiag_eq_monomial (n : ℕ) (K : Type*) [CommSemiring K] :
    soEvenPfaffDiag n K = MvPolynomial.monomial (soEvenAllOnesExp n) 1 := by
  rw [← esymm_self_eq_soEvenPfaffDiag, MvPolynomial.esymm_eq_sum_monomial]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simpa [Finset.mem_powersetCard] using (Finset.card_eq_iff_eq_univ (s := s))
  rw [hpow, Finset.sum_singleton]
  rfl

private theorem mul_soEvenPfaffDiag_injective (n : ℕ) (K : Type*) [CommSemiring K] :
    Function.Injective (fun g : MvPolynomial (Fin n) K ↦ soEvenPfaffDiag n K * g) := by
  have hcoeff (g : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
      (soEvenPfaffDiag n K * g).coeff (d + soEvenAllOnesExp n) = g.coeff d := by
    rw [soEvenPfaffDiag_eq_monomial]
    induction g using MvPolynomial.induction_on' with
    | monomial e r =>
      rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm (soEvenAllOnesExp n) e,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [add_left_inj]
    | add p q hp hq =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
        add_apply, hp, hq]
  intro g₁ g₂ h
  dsimp only at h
  ext d
  rw [← hcoeff g₁ d, ← hcoeff g₂ d, h]

private theorem exists_mul_soEvenPfaffDiag_of_forall_signFlip_neg {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {g : MvPolynomial (Fin n) K}
    (hskew : ∀ j : Fin n, evenWeylBCAlgHom K (EvenWeylBC.signFlip j) g = -g) :
    ∃ q : MvPolynomial (Fin n) K, soEvenPfaffDiag n K * q = g := by
  classical
  have hpos : ∀ m ∈ g.support, soEvenAllOnesExp n ≤ m := by
    intro m hm j
    have hone : soEvenAllOnesExp n j = 1 := by simp [soEvenAllOnesExp, Finsupp.single_apply]
    rw [hone]
    by_contra hlt
    have hmj : m j = 0 := by omega
    rw [MvPolynomial.mem_support_iff] at hm
    have hc : (evenWeylBCAlgHom K (EvenWeylBC.signFlip j) g).coeff m = (-g).coeff m :=
      congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff m) (hskew j)
    rw [coeff_evenWeylBCAlgHom_signFlip, hmj, pow_zero, one_mul, AddMonoidAlgebra.coeff_neg,
      neg_apply] at hc
    have h2c : (2 : K) * g.coeff m = 0 := by
      calc (2 : K) * g.coeff m
        _ = g.coeff m + g.coeff m := two_mul _
        _ = g.coeff m + (-g.coeff m) := by nth_rw 2 [hc]
        _ = 0 := add_neg_cancel _
    exact hm ((mul_eq_zero.1 h2c).resolve_left h2)
  refine ⟨∑ m ∈ g.support,
    MvPolynomial.monomial (m - soEvenAllOnesExp n) (g.coeff m), ?_⟩
  rw [soEvenPfaffDiag_eq_monomial, Finset.mul_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hpos m hm)]

/-- **Unique `W(B_n)` parity decomposition of `W(D_n)`-invariants (`n ≥ 1`).**
Over any field `K` with `(2 : K) ≠ 0` and for `0 < n`, every `f ∈ EvenWeylDInvariants n K`
decomposes uniquely as `f = f_+ + soEvenPfaffDiag n K * f_-` with
`f_+, f_- ∈ EvenWeylBCInvariants n K`. -/
theorem existsUnique_evenWeylD_decomp {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (f : MvPolynomial (Fin n) K) (hf : f ∈ EvenWeylDInvariants n K) :
    ∃! pq : EvenWeylBCInvariants n K × EvenWeylBCInvariants n K,
      f = pq.1.1 + soEvenPfaffDiag n K * pq.2.1 := by
  let s₀ : EvenWeylBC n := EvenWeylBC.signFlip ⟨0, hn⟩
  have hs₀_sign : evenTotalSignHom n s₀ = -1 := evenTotalSignHom_signFlip ⟨0, hn⟩
  have hs₀_invol (p : MvPolynomial (Fin n) K) :
      evenWeylBCAlgHom K s₀ (evenWeylBCAlgHom K s₀ p) = p := by
    rw [← AlgHom.comp_apply, ← evenWeylBCAlgHom_mul, EvenWeylBC.signFlip_mul_self,
      evenWeylBCAlgHom_one, AlgHom.id_apply]
  have hw_act (w : EvenWeylBC n) :
      (evenTotalSignHom n w = 1 → evenWeylBCAlgHom K w f = f ∧
        evenWeylBCAlgHom K w (evenWeylBCAlgHom K s₀ f) = evenWeylBCAlgHom K s₀ f) ∧
      (evenTotalSignHom n w = -1 → evenWeylBCAlgHom K w f = evenWeylBCAlgHom K s₀ f ∧
        evenWeylBCAlgHom K w (evenWeylBCAlgHom K s₀ f) = f) := by
    refine ⟨fun hw1 ↦ ⟨hf w hw1, ?_⟩, fun hwm1 ↦ ⟨?_, ?_⟩⟩
    · have hconj : s₀ * w * s₀ ∈ EvenWeylD n := by
        rw [mem_evenWeylD, map_mul, map_mul, hs₀_sign, hw1]
        decide
      have hfix := hf (s₀ * w * s₀) hconj
      rw [evenWeylBCAlgHom_mul, evenWeylBCAlgHom_mul, AlgHom.comp_apply,
        AlgHom.comp_apply] at hfix
      have := congrArg (evenWeylBCAlgHom K s₀) hfix
      rwa [hs₀_invol] at this
    · have hsw : s₀ * w ∈ EvenWeylD n := by
        rw [mem_evenWeylD, map_mul, hs₀_sign, hwm1]
        decide
      have hfix := hf (s₀ * w) hsw
      rw [evenWeylBCAlgHom_mul, AlgHom.comp_apply] at hfix
      have := congrArg (evenWeylBCAlgHom K s₀) hfix
      rwa [hs₀_invol] at this
    · have hws : w * s₀ ∈ EvenWeylD n := by
        rw [mem_evenWeylD, map_mul, hwm1, hs₀_sign]
        decide
      have hfix := hf (w * s₀) hws
      rwa [evenWeylBCAlgHom_mul, AlgHom.comp_apply] at hfix
  let fPlus : MvPolynomial (Fin n) K := MvPolynomial.C (2 : K)⁻¹ * (f + evenWeylBCAlgHom K s₀ f)
  let gMinus : MvPolynomial (Fin n) K := MvPolynomial.C (2 : K)⁻¹ * (f - evenWeylBCAlgHom K s₀ f)
  have hfPlus_mem : fPlus ∈ EvenWeylBCInvariants n K := by
    intro w
    dsimp only [fPlus]
    rw [map_mul, evenWeylBCAlgHom_C, map_add]
    rcases Int.units_eq_one_or (evenTotalSignHom n w) with hw1 | hwm1
    · obtain ⟨h1, h2'⟩ := (hw_act w).1 hw1
      rw [h1, h2']
    · obtain ⟨h1, h2'⟩ := (hw_act w).2 hwm1
      rw [h1, h2', add_comm]
  have hgMinus_trans (w : EvenWeylBC n) :
      evenWeylBCAlgHom K w gMinus = MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) * gMinus := by
    dsimp only [gMinus]
    rw [map_mul, evenWeylBCAlgHom_C, map_sub]
    rcases Int.units_eq_one_or (evenTotalSignHom n w) with hw1 | hwm1
    · obtain ⟨h1, h2'⟩ := (hw_act w).1 hw1
      rw [hw1, h1, h2']
      simp
    · obtain ⟨h1, h2'⟩ := (hw_act w).2 hwm1
      rw [hwm1, h1, h2']
      simp
      ring
  obtain ⟨fMinus, hfMinus_mul⟩ := exists_mul_soEvenPfaffDiag_of_forall_signFlip_neg h2
    (g := gMinus) fun j ↦ by
      rw [hgMinus_trans (EvenWeylBC.signFlip j), evenTotalSignHom_signFlip]
      simp
  have hfMinus_mem : fMinus ∈ EvenWeylBCInvariants n K := by
    intro w
    apply mul_soEvenPfaffDiag_injective n K
    dsimp only
    have hsign_sq :
        (MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) : MvPolynomial (Fin n) K) *
          MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) = 1 := by
      rw [← MvPolynomial.C_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, map_one]
    have hprod :
        MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) *
            (soEvenPfaffDiag n K * evenWeylBCAlgHom K w fMinus) =
          MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) * (soEvenPfaffDiag n K * fMinus) := by
      calc MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) *
              (soEvenPfaffDiag n K * evenWeylBCAlgHom K w fMinus)
        _ = evenWeylBCAlgHom K w (soEvenPfaffDiag n K) * evenWeylBCAlgHom K w fMinus := by
            rw [evenWeylBCAlgHom_soEvenPfaffDiag, mul_assoc]
        _ = evenWeylBCAlgHom K w (soEvenPfaffDiag n K * fMinus) := (map_mul _ _ _).symm
        _ = evenWeylBCAlgHom K w gMinus := by rw [hfMinus_mul]
        _ = MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) * (soEvenPfaffDiag n K * fMinus) := by
            rw [hgMinus_trans, hfMinus_mul]
    calc soEvenPfaffDiag n K * evenWeylBCAlgHom K w fMinus
      _ = (MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) *
            MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K)) *
            (soEvenPfaffDiag n K * evenWeylBCAlgHom K w fMinus) := by rw [hsign_sq, one_mul]
      _ = MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) *
            (MvPolynomial.C ((evenTotalSignHom n w : ℤ) : K) *
              (soEvenPfaffDiag n K * fMinus)) := by rw [mul_assoc, hprod]
      _ = soEvenPfaffDiag n K * fMinus := by rw [← mul_assoc, hsign_sq, one_mul]
  have hsum : f = fPlus + soEvenPfaffDiag n K * fMinus := by
    rw [hfMinus_mul]
    dsimp only [fPlus, gMinus]
    calc f
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * f := by rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ * ((1 + 1) * f) := by
          rw [MvPolynomial.C_mul, map_ofNat, mul_assoc]
          norm_num
      _ = MvPolynomial.C (2 : K)⁻¹ * (f + evenWeylBCAlgHom K s₀ f) +
            MvPolynomial.C (2 : K)⁻¹ * (f - evenWeylBCAlgHom K s₀ f) := by ring
  refine ⟨(⟨fPlus, hfPlus_mem⟩, ⟨fMinus, hfMinus_mem⟩), hsum, ?_⟩
  rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ h1
  have hs₀_p₁ : evenWeylBCAlgHom K s₀ p₁ = p₁ := hp₁ s₀
  have hs₀_q₁ : evenWeylBCAlgHom K s₀ q₁ = q₁ := hq₁ s₀
  have hs₀_pf : evenWeylBCAlgHom K s₀ (soEvenPfaffDiag n K) = -soEvenPfaffDiag n K := by
    rw [evenWeylBCAlgHom_soEvenPfaffDiag, hs₀_sign]
    simp
  have hs₀_f : evenWeylBCAlgHom K s₀ f = p₁ - soEvenPfaffDiag n K * q₁ := by
    rw [h1, map_add, map_mul, hs₀_p₁, hs₀_pf, hs₀_q₁]
    ring
  have hp_eq : p₁ = fPlus := by
    dsimp only [fPlus]
    rw [hs₀_f, h1]
    calc p₁
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * p₁ := by rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ *
            ((p₁ + soEvenPfaffDiag n K * q₁) + (p₁ - soEvenPfaffDiag n K * q₁)) := by
          rw [MvPolynomial.C_mul, map_ofNat]
          ring
  have hq_eq : q₁ = fMinus := by
    apply mul_soEvenPfaffDiag_injective n K
    dsimp only
    rw [hfMinus_mul]
    dsimp only [gMinus]
    rw [hs₀_f, h1]
    calc soEvenPfaffDiag n K * q₁
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * (soEvenPfaffDiag n K * q₁) := by
          rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ *
            ((p₁ + soEvenPfaffDiag n K * q₁) - (p₁ - soEvenPfaffDiag n K * q₁)) := by
          rw [MvPolynomial.C_mul, map_ofNat]
          ring
  exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)

/-- Generator map for `W(D_n)`: sends `i : Fin n` to `soEvenEsymmSq n K (i + 1)` for `i + 1 < n`
and to `soEvenPfaffDiag n K` for `i + 1 = n`. -/
noncomputable def evenWeylDGenerator (n : ℕ) (K : Type*) [CommRing K] (i : Fin n) :
    EvenWeylDInvariants n K :=
  if i.1 + 1 < n then
    ⟨soEvenEsymmSq n K (i.1 + 1),
      evenWeylBCInvariants_le_evenWeylDInvariants n K
        (soEvenEsymmSq_mem_evenWeylBCInvariants n K (i.1 + 1))⟩
  else
    ⟨soEvenPfaffDiag n K, soEvenPfaffDiag_mem_evenWeylDInvariants n K⟩

/-- Canonical `K`-algebra homomorphism `MvPolynomial (Fin n) K →ₐ[K] EvenWeylDInvariants n K`
sending the first `n - 1` variables to `soEvenEsymmSq n K 1, …, soEvenEsymmSq n K (n - 1)` and the
top variable to `soEvenPfaffDiag n K`. -/
noncomputable def evenWeylDGeneratorAlgHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] EvenWeylDInvariants n K :=
  MvPolynomial.aeval (evenWeylDGenerator n K)

noncomputable def soEvenSqLastVarAlgHom (m : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval fun i : Fin (m + 1) ↦
    if i = Fin.last m then MvPolynomial.X i ^ 2 else MvPolynomial.X i

theorem evenWeylDGeneratorAlgHom_comp_sqLastVar (m : ℕ) (K : Type*) [CommRing K]
    (p : MvPolynomial (Fin (m + 1)) K) :
    (evenWeylDGeneratorAlgHom (m + 1) K (soEvenSqLastVarAlgHom m K p) :
      MvPolynomial (Fin (m + 1)) K) =
      (soEvenEsymmSqAlgHom (m + 1) K p : MvPolynomial (Fin (m + 1)) K) := by
  change (((EvenWeylDInvariants (m + 1) K).val.comp (evenWeylDGeneratorAlgHom (m + 1) K)).comp
    (soEvenSqLastVarAlgHom m K)) p =
    ((EvenWeylBCInvariants (m + 1) K).val.comp (soEvenEsymmSqAlgHom (m + 1) K)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = Fin.last m
  · subst hi
    simp [soEvenSqLastVarAlgHom, evenWeylDGeneratorAlgHom, evenWeylDGenerator, soEvenEsymmSqAlgHom,
      soEvenPfaffDiag_sq_eq_soEvenEsymmSq]
  · have hlt : i.1 + 1 < m + 1 := by
      have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
      omega
    simp [soEvenSqLastVarAlgHom, evenWeylDGeneratorAlgHom, evenWeylDGenerator, soEvenEsymmSqAlgHom,
      hi, hlt]

theorem exists_soEvenSqLastVar_even_odd_decomp (m : ℕ) (K : Type*) [CommSemiring K]
    (P : MvPolynomial (Fin (m + 1)) K) :
    ∃ pEven pOdd : MvPolynomial (Fin (m + 1)) K,
      P = soEvenSqLastVarAlgHom m K pEven +
        MvPolynomial.X (Fin.last m) * soEvenSqLastVarAlgHom m K pOdd := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    let q : ℕ := d (Fin.last m) / 2
    let dHalf : Fin (m + 1) →₀ ℕ :=
      d - Finsupp.single (Fin.last m) (d (Fin.last m)) + Finsupp.single (Fin.last m) q
    have hmon_sq :
        soEvenSqLastVarAlgHom m K (MvPolynomial.monomial dHalf r) =
          MvPolynomial.monomial
            (d - Finsupp.single (Fin.last m) (d (Fin.last m)) +
              Finsupp.single (Fin.last m) (2 * q)) r := by
      dsimp only [dHalf]
      set d₀ := d - Finsupp.single (Fin.last m) (d (Fin.last m))
      have hd₀_last : d₀ (Fin.last m) = 0 := by simp [d₀]
      have hsplit : MvPolynomial.monomial (d₀ + Finsupp.single (Fin.last m) q) r =
          MvPolynomial.monomial d₀ r * MvPolynomial.X (Fin.last m) ^ q := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hfix : soEvenSqLastVarAlgHom m K (MvPolynomial.monomial d₀ r) =
          MvPolynomial.monomial d₀ r := by
        rw [soEvenSqLastVarAlgHom, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
          MvPolynomial.algebraMap_eq]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ Fin.last m := by
          rintro rfl
          exact (Finsupp.mem_support_iff.1 hi) hd₀_last
        simp [hne]
      have hX : soEvenSqLastVarAlgHom m K (MvPolynomial.X (Fin.last m)) =
          MvPolynomial.X (Fin.last m) ^ 2 := by
        simp [soEvenSqLastVarAlgHom]
      rw [hsplit, map_mul, hfix, map_pow, hX, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rcases Nat.even_or_odd (d (Fin.last m)) with hev | hodd
    · refine ⟨MvPolynomial.monomial dHalf r, 0, ?_⟩
      rw [map_zero, mul_zero, add_zero, hmon_sq]
      congr 2
      ext i
      by_cases hi : i = Fin.last m
      · subst hi
        obtain ⟨k, hk⟩ := hev
        simp [q]
        omega
      · simp [hi]
    · refine ⟨0, MvPolynomial.monomial dHalf r, ?_⟩
      rw [map_zero, zero_add, hmon_sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      ext i
      by_cases hi : i = Fin.last m
      · subst hi
        obtain ⟨k, hk⟩ := hodd
        simp [q]
        omega
      · simp [hi]
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨e₁, o₁, h₁⟩ := ih₁
    obtain ⟨e₂, o₂, h₂⟩ := ih₂
    exact ⟨e₁ + e₂, o₁ + o₂, by rw [h₁, h₂, map_add, map_add]; ring⟩

/-- **Chevalley–Shephard–Todd free polynomial isomorphism for `W(D_n)`.**
Over any field `K` with `(2 : K) ≠ 0` and for every `n : ℕ`, `evenWeylDGeneratorAlgHom n K` is a
`K`-algebra isomorphism `MvPolynomial (Fin n) K ≃ₐ[K] EvenWeylDInvariants n K`. -/
noncomputable def evenWeylDFreePolyEquiv (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] EvenWeylDInvariants n K :=
  AlgEquiv.ofBijective (evenWeylDGeneratorAlgHom n K) <| by
    cases n with
    | zero =>
      refine ⟨fun p₁ p₂ h ↦ ?_, fun f ↦ ?_⟩
      · obtain ⟨c₁, rfl⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective p₁
        obtain ⟨c₂, rfl⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective p₂
        have hc : (algebraMap K (EvenWeylDInvariants 0 K)) c₁ =
            (algebraMap K (EvenWeylDInvariants 0 K)) c₂ := by
          simpa [AlgEquiv.symm_apply_eq] using h
        have hc_eq : c₁ = c₂ := (FaithfulSMul.algebraMap_injective K (MvPolynomial (Fin 0) K))
          (congrArg Subtype.val hc)
        rw [hc_eq]
      · obtain ⟨c, hc⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective f.1
        refine ⟨MvPolynomial.C c, Subtype.ext ?_⟩
        simpa [← MvPolynomial.algebraMap_eq] using hc
    | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hlast_img :
          (evenWeylDGeneratorAlgHom (m + 1) K (MvPolynomial.X (Fin.last m)) :
            MvPolynomial (Fin (m + 1)) K) = soEvenPfaffDiag (m + 1) K := by
        simp [evenWeylDGeneratorAlgHom, evenWeylDGenerator]
      refine ⟨(injective_iff_map_eq_zero (evenWeylDGeneratorAlgHom (m + 1) K)).2 fun P hP ↦ ?_,
        fun f ↦ ?_⟩
      · obtain ⟨pEven, pOdd, hP_eq⟩ := exists_soEvenSqLastVar_even_odd_decomp m K P
        have hval : (evenWeylDGeneratorAlgHom (m + 1) K P : MvPolynomial (Fin (m + 1)) K) = 0 :=
          congrArg Subtype.val hP
        rw [hP_eq, map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hlast_img,
          evenWeylDGeneratorAlgHom_comp_sqLastVar,
          evenWeylDGeneratorAlgHom_comp_sqLastVar] at hval
        have huniq :=
          (existsUnique_evenWeylD_decomp hn h2 0 (EvenWeylDInvariants (m + 1) K).zero_mem).unique
            (y₁ := (soEvenEsymmSqAlgHom (m + 1) K pEven, soEvenEsymmSqAlgHom (m + 1) K pOdd))
            (y₂ := (0, 0)) hval.symm (by simp)
        have hpEven0 : pEven = 0 := soEvenEsymmSqAlgHom_injective (m + 1) K (Prod.mk.inj huniq).1
        have hpOdd0 : pOdd = 0 := soEvenEsymmSqAlgHom_injective (m + 1) K (Prod.mk.inj huniq).2
        rw [hP_eq, hpEven0, hpOdd0, map_zero, mul_zero, add_zero]
      · obtain ⟨⟨fPlus, fMinus⟩, hdecomp, -⟩ := existsUnique_evenWeylD_decomp hn h2 f.1 f.2
        obtain ⟨pEven, hpEven⟩ := soEvenEsymmSqAlgHom_surjective (m + 1) h2 fPlus
        obtain ⟨pOdd, hpOdd⟩ := soEvenEsymmSqAlgHom_surjective (m + 1) h2 fMinus
        refine ⟨soEvenSqLastVarAlgHom m K pEven +
            MvPolynomial.X (Fin.last m) * soEvenSqLastVarAlgHom m K pOdd, Subtype.ext ?_⟩
        rw [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hlast_img,
          evenWeylDGeneratorAlgHom_comp_sqLastVar, evenWeylDGeneratorAlgHom_comp_sqLastVar,
          hpEven, hpOdd, ← hdecomp]

end EvenOrthoWeylInvariants

/-! ### Part 3: Split even orthogonal Lie algebra `so_{2n}(K)` and groups `O_{2n}(K)`, `SO_{2n}(K)` -/

section SplitEvenOrthogonalStructure

private theorem matrix_map_mul_hom {α : Type*} [Fintype α] {R S F : Type*}
    [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M * N).map f = M.map f * N.map f := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply]

private theorem matrix_map_add_hom {α : Type*} {R S F : Type*}
    [AddMonoid R] [AddMonoid S] [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M + N).map f = M.map f + N.map f := by
  apply Matrix.ext
  intro i j
  simp

private theorem matrix_map_sub_hom {α : Type*} {R S F : Type*}
    [AddGroup R] [AddGroup S] [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M - N).map f = M.map f - N.map f := by
  apply Matrix.ext
  intro i j
  simp

private theorem matrix_map_tr {α : Type*} {R S : Type*}
    (f : R → S) (M : Matrix α α R) :
    Mᵀ.map f = (M.map f)ᵀ := by
  apply Matrix.ext
  intro _ _
  rfl

/-- Split symmetric bilinear form matrix `S_even = !![0, I_n; I_n, 0]` on `Fin n ⊕ Fin n`. -/
def S_even (n : ℕ) (R : Type*) [Ring R] : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R :=
  Matrix.fromBlocks 0 1 1 0

theorem S_even_transpose (n : ℕ) (R : Type*) [Ring R] :
    (S_even n R)ᵀ = S_even n R := by
  simp [S_even, Matrix.fromBlocks_transpose]

theorem S_even_mul_self (n : ℕ) (R : Type*) [Ring R] :
    S_even n R * S_even n R = 1 := by
  simp [S_even, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem map_S_even {n : ℕ} {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) :
    (S_even n R).map f = S_even n S := by
  apply Matrix.ext
  rintro (i | i) (j | j)
  · simp [S_even]
  · simp [S_even, Matrix.one_apply, apply_ite f]
  · simp [S_even, Matrix.one_apply, apply_ite f]
  · simp [S_even]

/-- Membership predicate for the split even orthogonal Lie algebra `so_{2n}(R)`:
`S_even * X + Xᵀ * S_even = 0`. -/
def IsEvenOrthoLie (n : ℕ) (R : Type*) [Ring R]
    (X : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R) : Prop :=
  S_even n R * X + Xᵀ * S_even n R = 0

/-- Equivalently, `X ∈ so_{2n}(R)` if and only if `S_even * X` is skew-symmetric:
`(S_even * X)ᵀ = -(S_even * X)`. -/
theorem isEvenOrthoLie_iff_skew {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R) :
    IsEvenOrthoLie n R X ↔ (S_even n R * X)ᵀ = -(S_even n R * X) := by
  rw [IsEvenOrthoLie, Matrix.transpose_mul, S_even_transpose]
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h, add_neg_cancel]⟩

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The split even orthogonal Lie algebra `so_{2n}(K)` (`Type D_n`) as a `LieSubalgebra` of
`Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K`. -/
def soEvenLieSubalgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieSubalgebra K (Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K) where
  carrier := {X | IsEvenOrthoLie n K X}
  add_mem' {X Y} hX hY := by
    change S_even n K * (X + Y) + (X + Y)ᵀ * S_even n K = 0
    rw [mul_add, Matrix.transpose_add, add_mul, add_add_add_comm, hX, hY, add_zero]
  zero_mem' := by simp [IsEvenOrthoLie]
  smul_mem' r {X} hX := by
    change S_even n K * (r • X) + (r • X)ᵀ * S_even n K = 0
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change S_even n K * (X * Y - Y * X) + (X * Y - Y * X)ᵀ * S_even n K = 0
    have hSX : S_even n K * X = -Xᵀ * S_even n K := by
      simpa using eq_neg_of_add_eq_zero_left hX
    have hSY : S_even n K * Y = -Yᵀ * S_even n K := by
      simpa using eq_neg_of_add_eq_zero_left hY
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, mul_sub, sub_mul,
      ← mul_assoc (S_even n K) X Y, hSX, mul_assoc (-Xᵀ) (S_even n K) Y, hSY,
      ← mul_assoc (S_even n K) Y X, hSY, mul_assoc (-Yᵀ) (S_even n K) X, hSX]
    simp [mul_assoc]

/-- Diagonal Cartan matrix `diag(x_0, …, x_{n-1}, -x_0, …, -x_{n-1})` in `so_{2n}(R)`. -/
def soEvenDiagCartan {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) R :=
  Matrix.diagonal (Sum.elim x (-x))

theorem soEvenDiagCartan_isEvenOrthoLie {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    IsEvenOrthoLie n R (soEvenDiagCartan x) := by
  have hdiag : soEvenDiagCartan x =
      Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> simp [soEvenDiagCartan, Matrix.diagonal_apply]
  rw [IsEvenOrthoLie, hdiag, S_even, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_neg, Matrix.diagonal_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp

/-- Reindexing `S_even n R * soEvenDiagCartan x` along `evenOrthoFinEquiv n` produces the
`2 × 2`-interleaved skew-diagonal matrix `skewBlockDiag (-x)`. -/
theorem reindex_S_even_mul_soEvenDiagCartan {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (S_even n R * soEvenDiagCartan x).reindex (evenOrthoFinEquiv n) (evenOrthoFinEquiv n) =
      skewBlockDiag (-x) := by
  have hprod : S_even n R * soEvenDiagCartan x =
      Matrix.fromBlocks 0 (-Matrix.diagonal x) (Matrix.diagonal x) 0 := by
    have hdiag : soEvenDiagCartan x =
        Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x) := by
      apply Matrix.ext
      rintro (i | i) (j | j) <;> simp [soEvenDiagCartan, Matrix.diagonal_apply]
    rw [hdiag, S_even, Matrix.fromBlocks_multiply]
    simp
  apply Matrix.ext
  intro i j
  rw [hprod, Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp only [evenOrthoFinEquiv, Equiv.coe_fn_symm_mk, skewBlockDiag, Matrix.of_apply, Pi.neg_apply]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · have hne1 : j.1 ≠ i.1 + 1 := by omega
    have hne2 : i.1 ≠ j.1 + 1 := by omega
    simp [hi, hj, hne1, hne2]
  · simp only [hi, hj, ↓reduceIte, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
      Matrix.diagonal_apply, Fin.ext_iff, true_and, false_and]
    by_cases hji1 : j.1 = i.1 + 1
    · have hdiv : i.1 / 2 = j.1 / 2 := by omega
      simp [hji1, hdiv]
    · have hdiv : i.1 / 2 ≠ j.1 / 2 := by omega
      simp [hji1, hdiv]
  · simp only [hi, hj, ↓reduceIte, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply,
      Fin.ext_iff, true_and, false_and]
    by_cases hij1 : i.1 = j.1 + 1
    · have hdiv : (j.1 + 1) / 2 = j.1 / 2 := by omega
      simp [hij1, hdiv]
    · have hdiv : i.1 / 2 ≠ j.1 / 2 := by omega
      simp [hij1, hdiv]
  · simp [hi, hj]

/-- **Pfaffian of `S_even * soEvenDiagCartan x`**: evaluates over any commutative ring `R` to
`(-1)^n * ∏ i : Fin n, x i`. -/
@[simp]
theorem evenIdxPfaffian_S_even_mul_soEvenDiagCartan {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) :
    evenIdxPfaffian (S_even n R * soEvenDiagCartan x) = (-1 : R) ^ n * ∏ i : Fin n, x i := by
  rw [evenIdxPfaffian, reindex_S_even_mul_soEvenDiagCartan, pfaffian_blockDiag]
  have hneg : (∏ i : Fin n, (-x i)) = (-1 : R) ^ n * ∏ i : Fin n, x i := by
    calc (∏ i : Fin n, (-x i))
      _ = ∏ i : Fin n, ((-1 : R) * x i) := by simp
      _ = (∏ _ : Fin n, (-1 : R)) * ∏ i : Fin n, x i := Finset.prod_mul_distrib
      _ = (-1 : R) ^ n * ∏ i : Fin n, x i := by simp
  exact hneg

/-- **Pfaffian of `soEvenDiagCartan x * S_even`**: evaluates over any commutative ring `R` to
`∏ i : Fin n, x i`. -/
@[simp]
theorem evenIdxPfaffian_soEvenDiagCartan_mul_S_even {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin n → R) :
    evenIdxPfaffian (soEvenDiagCartan x * S_even n R) = ∏ i : Fin n, x i := by
  have heq : soEvenDiagCartan x * S_even n R = S_even n R * soEvenDiagCartan (-x) := by
    have hdiag (y : Fin n → R) : soEvenDiagCartan y =
        Matrix.fromBlocks (Matrix.diagonal y) 0 0 (-Matrix.diagonal y) := by
      apply Matrix.ext
      rintro (i | i) (j | j) <;> simp [soEvenDiagCartan, Matrix.diagonal_apply]
    rw [hdiag x, hdiag (-x), S_even, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.diagonal_neg]
  rw [heq, evenIdxPfaffian_S_even_mul_soEvenDiagCartan]
  simp only [Pi.neg_apply]
  have hneg : (∏ i : Fin n, (-x i)) = (-1 : R) ^ n * ∏ i : Fin n, x i := by
    calc (∏ i : Fin n, (-x i))
      _ = ∏ i : Fin n, ((-1 : R) * x i) := by simp
      _ = (-1 : R) ^ n * ∏ i : Fin n, x i := by rw [Finset.prod_mul_distrib]; simp
  rw [hneg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The full split even orthogonal group `O_{2n}(K) ≤ GL (Fin n ⊕ Fin n) K` preserving `S_even`. -/
def OEvenGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (EvenOrthoIdx n) K) where
  carrier := {g |
    (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)ᵀ * S_even n K *
      (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K) = S_even n K}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    calc ((g * h : GL (EvenOrthoIdx n) K) : Matrix _ _ K)ᵀ * S_even n K *
            ((g * h : GL (EvenOrthoIdx n) K) : Matrix _ _ K)
      _ = (h : Matrix _ _ K)ᵀ *
            ((g : Matrix _ _ K)ᵀ * S_even n K * (g : Matrix _ _ K)) *
            (h : Matrix _ _ K) := by
          rw [Units.val_mul, Matrix.transpose_mul]
          simp only [mul_assoc]
      _ = S_even n K := by rw [hg, hh]
  inv_mem' {g} hg := by
    let gmat : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K := g
    let ginv : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K :=
      ((g⁻¹ : GL (EvenOrthoIdx n) K) : Matrix _ _ K)
    have h1 : ginvᵀ * gmatᵀ = 1 := by
      dsimp only [ginv, gmat]
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    have h2 : gmat * ginv = 1 := by
      dsimp only [ginv, gmat]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change ginvᵀ * S_even n K * ginv = S_even n K
    calc ginvᵀ * S_even n K * ginv
      _ = ginvᵀ * (gmatᵀ * S_even n K * gmat) * ginv := by nth_rw 1 [← hg]
      _ = (ginvᵀ * gmatᵀ) * S_even n K * (gmat * ginv) := by simp only [mul_assoc]
      _ = S_even n K := by rw [h1, h2, one_mul, mul_one]

/-- The split special even orthogonal group `SO_{2n}(K) ≤ GL (Fin n ⊕ Fin n) K` (`Type D_n`)
preserving `S_even` with determinant `1`. -/
def SOEvenGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (EvenOrthoIdx n) K) where
  carrier := {g | g ∈ OEvenGroup n K ∧ (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det = 1}
  one_mem' := ⟨(OEvenGroup n K).one_mem, by simp⟩
  mul_mem' {g h} hg hh :=
    ⟨(OEvenGroup n K).mul_mem hg.1 hh.1, by
      change ((g * h : GL (EvenOrthoIdx n) K) :
        Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det = 1
      rw [Units.val_mul, Matrix.det_mul, hg.2, hh.2, mul_one]⟩
  inv_mem' {g} hg := by
    refine ⟨(OEvenGroup n K).inv_mem hg.1, ?_⟩
    let gmat : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K := g
    let ginv : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K :=
      ((g⁻¹ : GL (EvenOrthoIdx n) K) : Matrix _ _ K)
    have hdet : gmat.det * ginv.det = 1 := by
      dsimp only [gmat, ginv]
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hg.2, one_mul] at hdet
    exact hdet

theorem soEvenGroup_le_oEvenGroup (n : ℕ) (K : Type*) [CommRing K] :
    SOEvenGroup n K ≤ OEvenGroup n K :=
  fun _ hg ↦ hg.1

def evenSignSwapPerm {n : ℕ} (ε : Fin n → Bool) : Equiv.Perm (EvenOrthoIdx n) where
  toFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  invFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  left_inv x := by
    cases x with
    | inl i => cases h : ε i <;> simp [h]
    | inr i => cases h : ε i <;> simp [h]
  right_inv x := by
    cases x with
    | inl i => cases h : ε i <;> simp [h]
    | inr i => cases h : ε i <;> simp [h]

theorem sign_evenSignSwapPerm {n : ℕ} (ε : Fin n → Bool) :
    Equiv.Perm.sign (evenSignSwapPerm ε) = ∏ i : Fin n, soEvenUnitSign (ε i) := by
  classical
  have hcut : ∀ s : Finset (Fin n),
      Equiv.Perm.sign (evenSignSwapPerm fun i ↦ if i ∈ s then ε i else false) =
        ∏ i ∈ s, soEvenUnitSign (ε i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (evenSignSwapPerm fun _ : Fin n ↦ false) = 1 := by ext (i | i) <;> rfl
      simp [h1]
    | insert a s has ih =>
      rw [Finset.prod_insert has]
      cases hεa : ε a with
      | false =>
        have heq : (fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
            fun i : Fin n ↦ if i ∈ s then ε i else false := by
          ext i
          by_cases hia : i = a
          · subst hia; simp [has, hεa]
          · simp [hia]
        rw [heq, ih, soEvenUnitSign_false, one_mul]
      | true =>
        have hfac : (evenSignSwapPerm fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
            Equiv.swap (Sum.inl a) (Sum.inr a) *
              evenSignSwapPerm (fun i : Fin n ↦ if i ∈ s then ε i else false) := by
          ext (i | i)
          · by_cases hia : i = a
            · subst hia
              simp [evenSignSwapPerm, has, hεa, Equiv.swap_apply_left]
            · have h1 : (Sum.inl i : EvenOrthoIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
              have h2 : (Sum.inl i : EvenOrthoIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
              have h4 : (Sum.inr i : EvenOrthoIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
              have h5 : (Sum.inr i : EvenOrthoIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
              by_cases hc : i ∈ s ∧ ε i = true
              · simp [evenSignSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
              · simp [evenSignSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2]
          · by_cases hia : i = a
            · subst hia
              simp [evenSignSwapPerm, has, hεa, Equiv.swap_apply_right]
            · have h1 : (Sum.inr i : EvenOrthoIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
              have h2 : (Sum.inr i : EvenOrthoIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
              have h4 : (Sum.inl i : EvenOrthoIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
              have h5 : (Sum.inl i : EvenOrthoIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
              by_cases hc : i ∈ s ∧ ε i = true
              · simp [evenSignSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
              · simp [evenSignSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hfac, map_mul, Equiv.Perm.sign_swap Sum.inl_ne_inr, ih, soEvenUnitSign_true]
  simpa using hcut Finset.univ

def soEvenWeylPerm {n : ℕ} (w : EvenWeylBC n) : Equiv.Perm (EvenOrthoIdx n) :=
  Equiv.Perm.sumCongr w.perm w.perm * evenSignSwapPerm w.sign

theorem sign_soEvenWeylPerm {n : ℕ} (w : EvenWeylBC n) :
    Equiv.Perm.sign (soEvenWeylPerm w) = evenTotalSignHom n w := by
  rw [soEvenWeylPerm, map_mul, Equiv.Perm.sign_sumCongr, Int.units_mul_self, one_mul,
    sign_evenSignSwapPerm]
  rfl

theorem soEven_transpose_permMatrix_inv {α R : Type*} [DecidableEq α] [Semiring R]
    (τ : Equiv.Perm α) : (τ.permMatrix R)ᵀ = (τ⁻¹).permMatrix R := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.coe_inv]
  have heq : (τ j = i) ↔ (τ.symm i = j) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp [heq]

theorem soEven_permMatrix_conj_diagonal {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (τ : Equiv.Perm α) (d : α → R) :
    τ.permMatrix R * Matrix.diagonal d * (τ⁻¹).permMatrix R = Matrix.diagonal (d ∘ τ) := by
  apply Matrix.ext
  intro i j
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

theorem S_even_eq_permMatrix (n : ℕ) (R : Type*) [Ring R] :
    S_even n R = (evenSignSwapPerm (fun _ : Fin n ↦ true)).permMatrix R := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;>
    simp [S_even, evenSignSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Matrix.one_apply]

theorem soEvenWeylPerm_preserves_S_even {n : ℕ} (R : Type*) [CommRing R]
    (w : EvenWeylBC n) :
    ((soEvenWeylPerm w).permMatrix R)ᵀ * S_even n R *
      (soEvenWeylPerm w).permMatrix R = S_even n R := by
  have hcomm :
      soEvenWeylPerm w * (evenSignSwapPerm (fun _ : Fin n ↦ true) * (soEvenWeylPerm w)⁻¹) =
        evenSignSwapPerm (fun _ : Fin n ↦ true) := by
    have hc : soEvenWeylPerm w * evenSignSwapPerm (fun _ : Fin n ↦ true) =
        evenSignSwapPerm (fun _ : Fin n ↦ true) * soEvenWeylPerm w := by
      ext (i | i) <;> cases h : w.sign i <;> simp [soEvenWeylPerm, evenSignSwapPerm, h]
    rw [← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [soEven_transpose_permMatrix_inv, S_even_eq_permMatrix, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul, hcomm]

/-- Realization of every hyperoctahedral Weyl element `w : EvenWeylBC n` inside `O_{2n}(K)`. -/
def evenWeylBCToOEven {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) : OEvenGroup n K :=
  let gGL : GL (EvenOrthoIdx n) K :=
    { val := (soEvenWeylPerm w).permMatrix K
      inv := ((soEvenWeylPerm w)⁻¹).permMatrix K
      val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one] }
  ⟨gGL, soEvenWeylPerm_preserves_S_even K w⟩

/-- Determinant of `evenWeylBCToOEven K w` equals the sign-flip parity `evenTotalSignHom n w`:
`det = 1` if and only if `w` performs an even number of coordinate swaps. -/
theorem det_evenWeylBCToOEven {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylBC n) :
    ((evenWeylBCToOEven K w : GL (EvenOrthoIdx n) K) :
      Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det =
      ((evenTotalSignHom n w : ℤ) : K) := by
  change ((soEvenWeylPerm w).permMatrix K).det = _
  rw [Matrix.det_permutation, sign_soEvenWeylPerm]

/-- Over any ring where `(2 : K) ≠ 0`, `evenWeylBCToOEven K w` lies in `SO_{2n}(K)` if and only if
`w` belongs to the index-`2` even-signed Weyl subgroup `EvenWeylD n`. -/
@[simp]
theorem mem_soEvenGroup {n : ℕ} {K : Type*} [CommRing K] {g : GL (EvenOrthoIdx n) K} :
    g ∈ SOEvenGroup n K ↔
      g ∈ OEvenGroup n K ∧ (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det = 1 :=
  Iff.rfl

theorem evenWeylBCToOEven_mem_soEvenGroup_iff {n : ℕ} {K : Type*} [CommRing K]
    (h2 : (2 : K) ≠ 0) (w : EvenWeylBC n) :
    (evenWeylBCToOEven K w).1 ∈ SOEvenGroup n K ↔ w ∈ EvenWeylD n := by
  rw [mem_soEvenGroup, and_iff_right (evenWeylBCToOEven K w).2,
    det_evenWeylBCToOEven, mem_evenWeylD]
  refine ⟨fun hdet ↦ ?_, fun hw ↦ by rw [hw]; simp⟩
  rcases Int.units_eq_one_or (evenTotalSignHom n w) with hw1 | hwm1
  · exact hw1
  · rw [hwm1] at hdet
    exfalso
    apply h2
    calc (2 : K)
      _ = 1 + 1 := one_add_one_eq_two.symm
      _ = ((-1 : ℤ) : K) + 1 := by nth_rw 1 [← hdet]; simp
      _ = 0 := by simp

/-- Realization of every even-signed Weyl element `w : EvenWeylD n` inside `SO_{2n}(K)`. -/
def evenWeylDToSOEven {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylD n) : SOEvenGroup n K :=
  ⟨(evenWeylBCToOEven K w.1).1,
    ⟨(evenWeylBCToOEven K w.1).2, by
      rw [det_evenWeylBCToOEven, mem_evenWeylD.1 w.2]
      simp⟩⟩

@[simp]
theorem coe_evenWeylDToSOEven {n : ℕ} (K : Type*) [CommRing K] (w : EvenWeylD n) :
    (evenWeylDToSOEven K w).1 = (evenWeylBCToOEven K w.1).1 :=
  rfl

theorem evenWeylBCToOEven_conj_soEvenDiagCartan {n : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) (w : EvenWeylBC n) (x : Fin n → R) :
    ((evenWeylBCToOEven K w : GL (EvenOrthoIdx n) K) : Matrix _ _ K).map f * soEvenDiagCartan x *
      ((↑(evenWeylBCToOEven K w : GL (EvenOrthoIdx n) K)⁻¹ : Matrix _ _ K).map f) =
      soEvenDiagCartan (fun i ↦ f (soEvenRingSign K (w.sign i)) * x (w.perm i)) := by
  have hval : ((evenWeylBCToOEven K w : GL (EvenOrthoIdx n) K) : Matrix _ _ K).map f =
      (soEvenWeylPerm w).permMatrix R := by
    apply Matrix.ext
    intro r c
    change f (((soEvenWeylPerm w).permMatrix K) r c) = _
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  have hinv : (↑(evenWeylBCToOEven K w : GL (EvenOrthoIdx n) K)⁻¹ : Matrix _ _ K).map f =
      ((soEvenWeylPerm w)⁻¹).permMatrix R := by
    apply Matrix.ext
    intro r c
    change f ((((soEvenWeylPerm w)⁻¹).permMatrix K) r c) = _
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  rw [hval, hinv, soEvenDiagCartan, soEven_permMatrix_conj_diagonal, soEvenDiagCartan]
  congr 1
  ext (i | i) <;> cases h : w.sign i <;>
    simp [soEvenWeylPerm, evenSignSwapPerm, h, soEvenRingSign]

/-- Generic `(Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)` matrix of coordinate variables `X (i, j)`. -/
noncomputable def soEvenGenericMatrix (n : ℕ) (K : Type*) [CommSemiring K] :
    Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[simp]
theorem soEvenGenericMatrix_apply {n : ℕ} {K : Type*} [CommSemiring K] (i j : EvenOrthoIdx n) :
    soEvenGenericMatrix n K i j = MvPolynomial.X (i, j) :=
  rfl

/-- Evaluation of `p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K` at a matrix `A`. -/
noncomputable def soEvenEvalMatrix {n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K) :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K →ₐ[K] K :=
  MvPolynomial.aeval fun ij : EvenOrthoIdx n × EvenOrthoIdx n ↦ A ij.1 ij.2

/-- Pullback of polynomial functions on `Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K` along
`GL (EvenOrthoIdx n) K`-conjugation `A ↦ g * A * g⁻¹`. -/
noncomputable def soEvenConjAlgHom {n : ℕ} {K : Type*} [CommRing K]
    (g : GL (EvenOrthoIdx n) K) :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K →ₐ[K]
      MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K :=
  let G : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map MvPolynomial.C
  let Ginv : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    (((g⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)).map
      MvPolynomial.C
  MvPolynomial.aeval fun ij : EvenOrthoIdx n × EvenOrthoIdx n ↦
    (G * soEvenGenericMatrix n K * Ginv) ij.1 ij.2

theorem map_soEvenConjAlgHom_genericMatrix {n : ℕ} {K : Type*} [CommRing K]
    (g : GL (EvenOrthoIdx n) K) :
    (soEvenGenericMatrix n K).map (soEvenConjAlgHom g) =
      (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map MvPolynomial.C *
        soEvenGenericMatrix n K *
        ((↑g⁻¹ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map MvPolynomial.C) := by
  apply Matrix.ext
  intro i j
  simp [soEvenGenericMatrix, soEvenConjAlgHom]

theorem map_soEvenConjAlgHom_charpoly {n : ℕ} {K : Type*} [CommRing K]
    (g : GL (EvenOrthoIdx n) K) :
    (soEvenGenericMatrix n K).charpoly.map (soEvenConjAlgHom g).toRingHom =
      (soEvenGenericMatrix n K).charpoly := by
  rw [← Matrix.charpoly_map]
  change ((soEvenGenericMatrix n K).map (soEvenConjAlgHom g)).charpoly = _
  rw [map_soEvenConjAlgHom_genericMatrix, Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv :
      ((↑g⁻¹ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map
          (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)) *
        ((g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map MvPolynomial.C) = 1 := by
    rw [← matrix_map_mul_hom, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    apply Matrix.ext
    intro r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [hinv, one_mul]

/-- Ambient `H`-conjugation-invariant subalgebra of
`MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K` for any subgroup `H ≤ GL (EvenOrthoIdx n) K`. -/
noncomputable def SOEvenAmbientGroupInvariants (n : ℕ) (K : Type*) [CommRing K]
    (H : Subgroup (GL (EvenOrthoIdx n) K)) :
    Subalgebra K (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) where
  carrier := {p | ∀ g ∈ H, soEvenConjAlgHom g p = p}
  mul_mem' {a b} ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

/-- Ambient `O_{2n}(K)`-invariant polynomial subalgebra on `2n × 2n` matrices. -/
noncomputable abbrev OEvenAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
  SOEvenAmbientGroupInvariants n K (OEvenGroup n K)

/-- Ambient `SO_{2n}(K)`-invariant polynomial subalgebra on `2n × 2n` matrices. -/
noncomputable abbrev SOEvenAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
  SOEvenAmbientGroupInvariants n K (SOEvenGroup n K)

theorem oEvenAmbientInvariants_le_soEvenAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] :
    OEvenAmbientInvariants n K ≤ SOEvenAmbientInvariants n K :=
  fun _ hp g hg ↦ hp g (soEvenGroup_le_oEvenGroup n K hg)

/-- Ambient Cartan restriction `MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K →ₐ[K]
MvPolynomial (Fin n) K` evaluating at `soEvenDiagCartan X`. -/
noncomputable def soEvenAmbientRestrict (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun ij : EvenOrthoIdx n × EvenOrthoIdx n ↦
    soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) ij.1 ij.2

@[simp]
theorem map_soEvenAmbientRestrict_genericMatrix (n : ℕ) (K : Type*) [CommRing K] :
    (soEvenGenericMatrix n K).map (soEvenAmbientRestrict n K) =
      soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
  apply Matrix.ext
  intro i j
  simp [soEvenGenericMatrix, soEvenAmbientRestrict]

/-- Restricting `soEvenConjAlgHom (evenWeylBCToOEven K w) p` to `soEvenDiagCartan` applies
`evenWeylBCAlgHom K w`. -/
theorem soEvenAmbientRestrict_conj_evenWeylBC {n : ℕ} {K : Type*} [CommRing K]
    (w : EvenWeylBC n) (p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :
    soEvenAmbientRestrict n K (soEvenConjAlgHom (evenWeylBCToOEven K w).1 p) =
      evenWeylBCAlgHom K w (soEvenAmbientRestrict n K p) := by
  change ((soEvenAmbientRestrict n K).comp (soEvenConjAlgHom (evenWeylBCToOEven K w).1)) p =
    ((evenWeylBCAlgHom K w).comp (soEvenAmbientRestrict n K)) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  have hmapC (M : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K) :
      (M.map (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)).map
        (soEvenAmbientRestrict n K) =
        M.map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) := by
    apply Matrix.ext; intro r c; simp [soEvenAmbientRestrict]
  have hmat := congrArg (Matrix.map · (soEvenAmbientRestrict n K))
    (map_soEvenConjAlgHom_genericMatrix (evenWeylBCToOEven K w).1)
  rw [matrix_map_mul_hom, matrix_map_mul_hom, hmapC, hmapC,
    map_soEvenAmbientRestrict_genericMatrix,
    evenWeylBCToOEven_conj_soEvenDiagCartan
      (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) w MvPolynomial.X] at hmat
  have hentry := congrFun₂ hmat i j
  simp only [Matrix.map_apply, soEvenGenericMatrix_apply] at hentry
  rw [AlgHom.comp_apply, hentry, AlgHom.comp_apply, soEvenAmbientRestrict, MvPolynomial.aeval_X]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [soEvenDiagCartan, Matrix.diagonal_apply, apply_ite (evenWeylBCAlgHom K w)]

/-- Ambient `O_{2n}(K)`-invariants restrict into `W(B_n)`-invariants. -/
theorem soEvenAmbientRestrict_mem_evenWeylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K}
    (hp : p ∈ OEvenAmbientInvariants n K) :
    soEvenAmbientRestrict n K p ∈ EvenWeylBCInvariants n K := by
  intro w
  rw [← soEvenAmbientRestrict_conj_evenWeylBC w p,
    hp (evenWeylBCToOEven K w).1 (evenWeylBCToOEven K w).2]

/-- Ambient `SO_{2n}(K)`-invariants restrict into `W(D_n)`-invariants. -/
theorem soEvenAmbientRestrict_mem_evenWeylDInvariants {n : ℕ} {K : Type*} [CommRing K]
    {p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K}
    (hp : p ∈ SOEvenAmbientInvariants n K) :
    soEvenAmbientRestrict n K p ∈ EvenWeylDInvariants n K := by
  intro w hw
  rw [← soEvenAmbientRestrict_conj_evenWeylBC w p,
    ← coe_evenWeylDToSOEven K ⟨w, hw⟩,
    hp (evenWeylDToSOEven K ⟨w, hw⟩).1 (evenWeylDToSOEven K ⟨w, hw⟩).2]

/-- Defining linear relation polynomials `(S_even * X + Xᵀ * S_even)_{i, j}` cutting out
`so_{2n}(K)`. -/
noncomputable def soEvenRelPoly (n : ℕ) (K : Type*) [CommRing K]
    (ij : EvenOrthoIdx n × EvenOrthoIdx n) :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K :=
  (((S_even n K).map
      (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)) *
      soEvenGenericMatrix n K +
    (soEvenGenericMatrix n K)ᵀ *
      ((S_even n K).map
        (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)))
    ij.1 ij.2

/-- Defining ideal of `so_{2n}(K)` inside `MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K`. -/
noncomputable def soEvenDefiningIdeal (n : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
  Ideal.span (Set.range (soEvenRelPoly n K))

/-- Intrinsic affine coordinate ring `K[so_{2n}]` of the split even orthogonal Lie algebra
(`Type D_n`). -/
abbrev SOEvenLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K ⧸ soEvenDefiningIdeal n K

/-- Pointwise evaluation of a polynomial function `f : SOEvenLieCoordRing n K` at any matrix
`X ∈ so_{2n}(K)`. -/
noncomputable def evalSOEvenMatrix {n : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K) (hX : IsEvenOrthoLie n K X) :
    SOEvenLieCoordRing n K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (soEvenDefiningIdeal n K) (soEvenEvalMatrix X) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (soEvenEvalMatrix X).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hXmap : (soEvenGenericMatrix n K).map (soEvenEvalMatrix X) = X := by
          apply Matrix.ext; intro r c; simp [soEvenGenericMatrix, soEvenEvalMatrix]
        have hmat :
            (((S_even n K).map MvPolynomial.C) * soEvenGenericMatrix n K +
              (soEvenGenericMatrix n K)ᵀ * ((S_even n K).map MvPolynomial.C)).map
            (soEvenEvalMatrix X) =
            S_even n K * X + Xᵀ * S_even n K := by
          rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom,
            matrix_map_tr, hXmap]
          congr 2 <;> (apply Matrix.ext; intro r c; simp [soEvenEvalMatrix])
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change soEvenEvalMatrix X (soEvenRelPoly n K (i, j)) = 0
        rw [soEvenRelPoly, hij, hX, Matrix.zero_apply]) ha

/-- Conjugation by any `g ∈ OEvenGroup n K` preserves `soEvenDefiningIdeal n K`. -/
theorem soEvenConjAlgHom_mem_definingIdeal {n : ℕ} {K : Type*} [CommRing K]
    {g : GL (EvenOrthoIdx n) K} (hg : g ∈ OEvenGroup n K)
    (ij : EvenOrthoIdx n × EvenOrthoIdx n) :
    soEvenConjAlgHom g (soEvenRelPoly n K ij) ∈ soEvenDefiningIdeal n K := by
  let SC : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    (S_even n K).map MvPolynomial.C
  let G : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    (g : Matrix _ _ K).map MvPolynomial.C
  let Ginv : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    (↑g⁻¹ : Matrix _ _ K).map MvPolynomial.C
  let Rmat : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n)
      (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :=
    SC * soEvenGenericMatrix n K + (soEvenGenericMatrix n K)ᵀ * SC
  have hGtSG : Gᵀ * SC * G = SC := by
    dsimp only [G, SC]
    rw [← matrix_map_tr, ← matrix_map_mul_hom, ← matrix_map_mul_hom, hg]
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matrix_map_mul_hom, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    apply Matrix.ext
    intro r c
    simp [Matrix.one_apply, apply_ite MvPolynomial.C]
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
  have hmapSC : SC.map (soEvenConjAlgHom g) = SC := by
    apply Matrix.ext; intro r c; simp [SC, soEvenConjAlgHom]
  have hmat : Rmat.map (soEvenConjAlgHom g) = Ginvᵀ * Rmat * Ginv := by
    dsimp only [Rmat]
    rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom,
      matrix_map_tr, hmapSC, map_soEvenConjAlgHom_genericMatrix]
    have ht : (G * soEvenGenericMatrix n K * Ginv)ᵀ =
        Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * Gᵀ := by
      simp [Matrix.transpose_mul, mul_assoc]
    rw [ht]
    calc SC * (G * soEvenGenericMatrix n K * Ginv) +
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * Gᵀ * SC
      _ = (SC * G) * soEvenGenericMatrix n K * Ginv +
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * (Gᵀ * SC) := by simp only [mul_assoc]
      _ = Ginvᵀ * SC * soEvenGenericMatrix n K * Ginv +
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * (SC * Ginv) := by rw [hSG, hGtS]
      _ = Ginvᵀ * (SC * soEvenGenericMatrix n K +
            (soEvenGenericMatrix n K)ᵀ * SC) * Ginv := by
          simp only [mul_add, add_mul, mul_assoc]
  have hij := congrFun₂ hmat ij.1 ij.2
  simp only [Matrix.map_apply] at hij
  change soEvenConjAlgHom g (Rmat ij.1 ij.2) ∈ soEvenDefiningIdeal n K
  rw [hij]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦ ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨(b, a), rfl⟩))

/-- `O_{2n}(K)`-conjugation action on the intrinsic coordinate ring `SOEvenLieCoordRing n K`. -/
noncomputable def oEvenLieConjAlgHom {n : ℕ} {K : Type*} [CommRing K] (g : OEvenGroup n K) :
    SOEvenLieCoordRing n K →ₐ[K] SOEvenLieCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (soEvenDefiningIdeal n K)).comp (soEvenConjAlgHom g.1)
  Ideal.Quotient.liftₐ (soEvenDefiningIdeal n K) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ ⟨ij, rfl⟩
        change Ideal.Quotient.mk (soEvenDefiningIdeal n K)
          (soEvenConjAlgHom g.1 (soEvenRelPoly n K ij)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2
          (soEvenConjAlgHom_mem_definingIdeal g.2 ij)) ha

@[simp]
theorem oEvenLieConjAlgHom_mk {n : ℕ} {K : Type*} [CommRing K] (g : OEvenGroup n K)
    (p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :
    oEvenLieConjAlgHom g (Ideal.Quotient.mk (soEvenDefiningIdeal n K) p) =
      Ideal.Quotient.mk (soEvenDefiningIdeal n K) (soEvenConjAlgHom g.1 p) :=
  rfl

/-- `SO_{2n}(K)`-conjugation action on `SOEvenLieCoordRing n K`. -/
noncomputable def soEvenLieConjAlgHom {n : ℕ} {K : Type*} [CommRing K] (g : SOEvenGroup n K) :
    SOEvenLieCoordRing n K →ₐ[K] SOEvenLieCoordRing n K :=
  oEvenLieConjAlgHom ⟨g.1, soEvenGroup_le_oEvenGroup n K g.2⟩

@[simp]
theorem soEvenLieConjAlgHom_mk {n : ℕ} {K : Type*} [CommRing K] (g : SOEvenGroup n K)
    (p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :
    soEvenLieConjAlgHom g (Ideal.Quotient.mk (soEvenDefiningIdeal n K) p) =
      Ideal.Quotient.mk (soEvenDefiningIdeal n K) (soEvenConjAlgHom g.1 p) :=
  rfl

/-- Intrinsic `O_{2n}(K)`-invariant subalgebra `K[so_{2n}]^{O_{2n}(K)}`. -/
noncomputable def OEvenLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOEvenLieCoordRing n K) where
  carrier := {f | ∀ g : OEvenGroup n K, oEvenLieConjAlgHom g f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Intrinsic `SO_{2n}(K)`-invariant subalgebra `K[so_{2n}]^{SO_{2n}(K)}` (`Type D_n`). -/
noncomputable def SOEvenLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOEvenLieCoordRing n K) where
  carrier := {f | ∀ g : SOEvenGroup n K, soEvenLieConjAlgHom g f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

theorem oEvenLieInvariants_le_soEvenLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    OEvenLieInvariants n K ≤ SOEvenLieInvariants n K :=
  fun _ hf g ↦ hf ⟨g.1, soEvenGroup_le_oEvenGroup n K g.2⟩

/-- Intrinsic Cartan restriction `SOEvenLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K` on
`so_{2n}(K)`. -/
noncomputable def soEvenRestrict (n : ℕ) (K : Type*) [CommRing K] :
    SOEvenLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ (soEvenDefiningIdeal n K) (soEvenAmbientRestrict n K) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (soEvenAmbientRestrict n K).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hS :
            ((S_even n K).map MvPolynomial.C).map (soEvenAmbientRestrict n K) =
              S_even n (MvPolynomial (Fin n) K) := by
          rw [← map_S_even (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)]
          apply Matrix.ext; intro r c; simp [soEvenAmbientRestrict]
        have hmat :
            (((S_even n K).map MvPolynomial.C) * soEvenGenericMatrix n K +
              (soEvenGenericMatrix n K)ᵀ * ((S_even n K).map MvPolynomial.C)).map
            (soEvenAmbientRestrict n K) =
            S_even n (MvPolynomial (Fin n) K) *
              soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) +
            (soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))ᵀ *
              S_even n (MvPolynomial (Fin n) K) := by
          rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom,
            matrix_map_tr, map_soEvenAmbientRestrict_genericMatrix, hS]
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change soEvenAmbientRestrict n K (soEvenRelPoly n K (i, j)) = 0
        rw [soEvenRelPoly, hij, soEvenDiagCartan_isEvenOrthoLie, Matrix.zero_apply]) ha

@[simp]
theorem soEvenRestrict_mk {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) :
    soEvenRestrict n K (Ideal.Quotient.mk (soEvenDefiningIdeal n K) p) =
      soEvenAmbientRestrict n K p :=
  rfl

/-- Intrinsic `O_{2n}(K)`-invariants on `so_{2n}(K)` restrict into `W(B_n)`-invariants. -/
theorem soEvenRestrict_mem_evenWeylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {f : SOEvenLieCoordRing n K} (hf : f ∈ OEvenLieInvariants n K) :
    soEvenRestrict n K f ∈ EvenWeylBCInvariants n K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  intro w
  have hcongr := congrArg (soEvenRestrict n K) (hf (evenWeylBCToOEven K w))
  simpa [soEvenAmbientRestrict_conj_evenWeylBC] using hcongr

/-- Intrinsic `SO_{2n}(K)`-invariants on `so_{2n}(K)` restrict into `W(D_n)`-invariants. -/
theorem soEvenRestrict_mem_evenWeylDInvariants {n : ℕ} {K : Type*} [CommRing K]
    {f : SOEvenLieCoordRing n K} (hf : f ∈ SOEvenLieInvariants n K) :
    soEvenRestrict n K f ∈ EvenWeylDInvariants n K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  intro w hw
  have hcongr := congrArg (soEvenRestrict n K) (hf (evenWeylDToSOEven K ⟨w, hw⟩))
  simpa [soEvenAmbientRestrict_conj_evenWeylBC] using hcongr

/-- Induced ambient `O_{2n}(K)` Chevalley restriction homomorphism into `W(B_n)`-invariants. -/
noncomputable def oEvenAmbientChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    OEvenAmbientInvariants n K →ₐ[K] EvenWeylBCInvariants n K :=
  ((soEvenAmbientRestrict n K).comp (OEvenAmbientInvariants n K).val).codRestrict
    (EvenWeylBCInvariants n K) fun p ↦ soEvenAmbientRestrict_mem_evenWeylBCInvariants p.2

/-- Induced intrinsic `O_{2n}(K)` Chevalley restriction homomorphism into `W(B_n)`-invariants. -/
noncomputable def oEvenChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    OEvenLieInvariants n K →ₐ[K] EvenWeylBCInvariants n K :=
  ((soEvenRestrict n K).comp (OEvenLieInvariants n K).val).codRestrict
    (EvenWeylBCInvariants n K) fun f ↦ soEvenRestrict_mem_evenWeylBCInvariants f.2

/-- Induced ambient `SO_{2n}(K)` Chevalley restriction homomorphism into `W(D_n)`-invariants. -/
noncomputable def soEvenAmbientChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SOEvenAmbientInvariants n K →ₐ[K] EvenWeylDInvariants n K :=
  ((soEvenAmbientRestrict n K).comp (SOEvenAmbientInvariants n K).val).codRestrict
    (EvenWeylDInvariants n K) fun p ↦ soEvenAmbientRestrict_mem_evenWeylDInvariants p.2

/-- Induced intrinsic `SO_{2n}(K)` Chevalley restriction homomorphism into `W(D_n)`-invariants
(`Type D_n`). -/
noncomputable def soEvenChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SOEvenLieInvariants n K →ₐ[K] EvenWeylDInvariants n K :=
  ((soEvenRestrict n K).comp (SOEvenLieInvariants n K).val).codRestrict
    (EvenWeylDInvariants n K) fun f ↦ soEvenRestrict_mem_evenWeylDInvariants f.2

end SplitEvenOrthogonalStructure

/-! ### Part 4: Full all-degree surjectivity of Chevalley restriction for `O_{2n}(K)` and `SO_{2n}(K)` -/

section EvenOrthogonalChevalleySurjectivity

private theorem coeff_comp_X_sq_even {R : Type*} [CommSemiring R]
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

private theorem charpoly_soEvenDiagCartan_coeff_even {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    (soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly.coeff
      (2 * n - 2 * k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * soEvenEsymmSq n K k := by
  have hchar :
      (soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly =
        (∏ i : Fin n,
          (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2))).comp
          (Polynomial.X ^ 2) := by
    rw [soEvenDiagCartan, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    rw [← Finset.prod_mul_distrib]
    have hfac (i : Fin n) :
        (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) K)) *
          (Polynomial.X - Polynomial.C (-(MvPolynomial.X i : MvPolynomial (Fin n) K))) =
          (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2)).comp
            (Polynomial.X ^ 2) := by
      rw [map_neg, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow]
      ring
    simp_rw [hfac]
    suffices ∀ s : Finset (Fin n),
        (∏ i ∈ s,
          (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2)).comp
            (Polynomial.X ^ 2)) =
          (∏ i ∈ s,
            (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2))).comp
            (Polynomial.X ^ 2) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, Polynomial.mul_comp, ih]
  have h2sub : 2 * n - 2 * k = 2 * (n - k) := (Nat.mul_sub_left_distrib 2 n k).symm
  rw [hchar, h2sub, coeff_comp_X_sq_even]
  let P : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  have hmap :
      (∏ i : Fin n,
        (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2))) =
        P.map (soEvenSqSubAlgHom n K).toRingHom := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [soEvenSqSubAlgHom]
  rw [hmap, Polynomial.coeff_map]
  let s : Multiset (MvPolynomial (Fin n) K) := Finset.univ.val.map MvPolynomial.X
  have hcard : s.card = n := by simp [s]
  have hprod : P = (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    simp [P, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  have hPcoeff : P.coeff (n - k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * MvPolynomial.esymm (Fin n) K k := by
    rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hk,
      MvPolynomial.esymm_eq_multiset_esymm]
  change soEvenSqSubAlgHom n K (P.coeff (n - k)) = _
  rw [hPcoeff, map_mul, map_pow, map_neg, map_one, soEvenEsymmSq]

/-- The `k`-th even characteristic-polynomial coefficient `(charpoly X).coeff (2 * n - 2 * k)`
on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K`. -/
noncomputable def soEvenCharpolyCoeffEven (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K :=
  (soEvenGenericMatrix n K).charpoly.coeff (2 * n - 2 * k)

/-- `soEvenCharpolyCoeffEven n K k` is invariant under the full split even orthogonal group
`O_{2n}(K)` (and hence also under `SO_{2n}(K)`). -/
theorem soEvenCharpolyCoeffEven_mem_oEvenAmbientInvariants (n : ℕ) (K : Type*) [CommRing K]
    (k : ℕ) :
    soEvenCharpolyCoeffEven n K k ∈ OEvenAmbientInvariants n K := by
  intro g _
  simpa [soEvenCharpolyCoeffEven, Polynomial.coeff_map] using
    congrArg (fun q : Polynomial (MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) ↦
      q.coeff (2 * n - 2 * k)) (map_soEvenConjAlgHom_charpoly g)

theorem soEvenCharpolyCoeffEven_mem_soEvenAmbientInvariants (n : ℕ) (K : Type*) [CommRing K]
    (k : ℕ) :
    soEvenCharpolyCoeffEven n K k ∈ SOEvenAmbientInvariants n K :=
  oEvenAmbientInvariants_le_soEvenAmbientInvariants n K
    (soEvenCharpolyCoeffEven_mem_oEvenAmbientInvariants n K k)

/-- For every `k ≤ n`, `soEvenCharpolyCoeffEven n K k` restricts on `soEvenDiagCartan` to
`(-1)^k * soEvenEsymmSq n K k`. -/
@[simp]
theorem soEvenAmbientRestrict_soEvenCharpolyCoeffEven {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    soEvenAmbientRestrict n K (soEvenCharpolyCoeffEven n K k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * soEvenEsymmSq n K k := by
  have hchar :
      (soEvenGenericMatrix n K).charpoly.map (soEvenAmbientRestrict n K).toRingHom =
        (soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (map_soEvenAmbientRestrict_genericMatrix n K)
  have hcoeff := congrArg
    (fun q : Polynomial (MvPolynomial (Fin n) K) ↦ q.coeff (2 * n - 2 * k)) hchar
  simp only [Polynomial.coeff_map] at hcoeff
  exact hcoeff.trans (charpoly_soEvenDiagCartan_coeff_even hk)

/-- Lift of the `n` free `W(B_n)` generators into `OEvenAmbientInvariants n K` via signed even
characteristic-polynomial coefficients. -/
noncomputable def oEvenCharpolyLiftHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] OEvenAmbientInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨(-1 : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) ^ (i.1 + 1) *
        soEvenCharpolyCoeffEven n K (i.1 + 1),
      (OEvenAmbientInvariants n K).mul_mem
        ((OEvenAmbientInvariants n K).pow_mem
          ((OEvenAmbientInvariants n K).neg_mem (OEvenAmbientInvariants n K).one_mem) _)
        (soEvenCharpolyCoeffEven_mem_oEvenAmbientInvariants n K (i.1 + 1))⟩

@[simp]
theorem coe_oEvenAmbientChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : OEvenAmbientInvariants n K) :
    (oEvenAmbientChevalleyRestrictHom n K p : MvPolynomial (Fin n) K) =
      soEvenAmbientRestrict n K p.1 :=
  rfl

theorem oEvenAmbientChevalleyRestrictHom_comp_liftHom (n : ℕ) (K : Type*) [CommRing K] :
    (oEvenAmbientChevalleyRestrictHom n K).comp (oEvenCharpolyLiftHom n K) =
      soEvenEsymmSqAlgHom n K := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, coe_oEvenAmbientChevalleyRestrictHom_apply, oEvenCharpolyLiftHom,
    soEvenEsymmSqAlgHom, MvPolynomial.aeval_X]
  rw [map_mul, map_pow, map_neg, map_one,
    soEvenAmbientRestrict_soEvenCharpolyCoeffEven (Nat.succ_le_of_lt i.2), ← mul_assoc, ← mul_pow]
  simp

/-- Explicit `K`-algebra section `EvenWeylBCInvariants n K →ₐ[K] OEvenAmbientInvariants n K` when
`(2 : K) ≠ 0`. -/
noncomputable def oEvenAmbientChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    EvenWeylBCInvariants n K →ₐ[K] OEvenAmbientInvariants n K :=
  (oEvenCharpolyLiftHom n K).comp (evenWeylBCFreePolyEquiv n K h2).symm.toAlgHom

@[simp]
theorem oEvenAmbientChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (oEvenAmbientChevalleyRestrictHom n K).comp (oEvenAmbientChevalleySection n h2) =
      AlgHom.id K _ := by
  rw [oEvenAmbientChevalleySection, ← AlgHom.comp_assoc,
    oEvenAmbientChevalleyRestrictHom_comp_liftHom]
  apply AlgHom.ext
  intro q
  exact (evenWeylBCFreePolyEquiv n K h2).apply_symm_apply q

/-- **All-degree surjectivity of ambient `O_{2n}(K)` Chevalley restriction onto
`W(B_n)`-invariants** for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`. -/
theorem oEvenAmbientChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    Function.Surjective (oEvenAmbientChevalleyRestrictHom n K) := fun q ↦
  ⟨oEvenAmbientChevalleySection n h2 q,
    AlgHom.congr_fun (oEvenAmbientChevalleyRestrictHom_comp_section n h2) q⟩

/-- Quotient projection `OEvenAmbientInvariants n K →ₐ[K] OEvenLieInvariants n K`. -/
noncomputable def oEvenAmbientToLieInvariantsHom (n : ℕ) (K : Type*) [CommRing K] :
    OEvenAmbientInvariants n K →ₐ[K] OEvenLieInvariants n K :=
  ((Ideal.Quotient.mkₐ K (soEvenDefiningIdeal n K)).comp
    (OEvenAmbientInvariants n K).val).codRestrict
    (OEvenLieInvariants n K) fun p g ↦ by
      change oEvenLieConjAlgHom g (Ideal.Quotient.mk (soEvenDefiningIdeal n K) p.1) = _
      rw [oEvenLieConjAlgHom_mk, p.2 g.1 g.2]
      rfl

/-- Explicit `K`-algebra section `EvenWeylBCInvariants n K →ₐ[K] OEvenLieInvariants n K` on the
intrinsic coordinate ring `K[so_{2n}]` when `(2 : K) ≠ 0`. -/
noncomputable def oEvenChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    EvenWeylBCInvariants n K →ₐ[K] OEvenLieInvariants n K :=
  (oEvenAmbientToLieInvariantsHom n K).comp (oEvenAmbientChevalleySection n h2)

@[simp]
theorem oEvenChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (oEvenChevalleyRestrictHom n K).comp (oEvenChevalleySection n h2) = AlgHom.id K _ := by
  have hcompat :
      (oEvenChevalleyRestrictHom n K).comp (oEvenAmbientToLieInvariantsHom n K) =
        oEvenAmbientChevalleyRestrictHom n K := by
    ext p
    rfl
  rw [oEvenChevalleySection, ← AlgHom.comp_assoc, hcompat,
    oEvenAmbientChevalleyRestrictHom_comp_section n h2]

/-- **All-degree surjectivity of intrinsic `O_{2n}(K)` Chevalley restriction onto
`W(B_n)`-invariants** for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`. -/
theorem oEvenChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (oEvenChevalleyRestrictHom n K) := fun q ↦
  ⟨oEvenChevalleySection n h2 q,
    AlgHom.congr_fun (oEvenChevalleyRestrictHom_comp_section n h2) q⟩

/-- **Even-orthogonal Pfaffian polynomial `pfaffian (S_even * X)`** in
`MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K`. -/
noncomputable def soEvenPfaffianPoly (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K :=
  evenIdxPfaffian
    (((S_even n K).map
        (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)) *
      soEvenGenericMatrix n K)

/-- Restricting `soEvenPfaffianPoly n K` to `soEvenDiagCartan X` yields
`(-1)^n * soEvenPfaffDiag n K = (-1)^n * ∏ i : Fin n, X i`. -/
@[simp]
theorem soEvenAmbientRestrict_soEvenPfaffianPoly (n : ℕ) (K : Type*) [CommRing K] :
    soEvenAmbientRestrict n K (soEvenPfaffianPoly n K) =
      (-1 : MvPolynomial (Fin n) K) ^ n * soEvenPfaffDiag n K := by
  change (soEvenAmbientRestrict n K).toRingHom (soEvenPfaffianPoly n K) = _
  rw [soEvenPfaffianPoly, map_evenIdxPfaffian, matrix_map_mul_hom]
  have hS :
      (((S_even n K).map
          (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)).map
        (soEvenAmbientRestrict n K).toRingHom) =
        S_even n (MvPolynomial (Fin n) K) := by
    rw [← map_S_even (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)]
    apply Matrix.ext; intro r c; simp [soEvenAmbientRestrict]
  have hX :
      (soEvenGenericMatrix n K).map (soEvenAmbientRestrict n K).toRingHom =
        soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) :=
    map_soEvenAmbientRestrict_genericMatrix n K
  rw [hS, hX, evenIdxPfaffian_S_even_mul_soEvenDiagCartan, soEvenPfaffDiag]

/-- Intrinsic Pfaffian coordinate function on `so_{2n}(K)`, defined as the quotient class of
`soEvenPfaffianPoly n K` in `SOEvenLieCoordRing n K`. -/
noncomputable def soEvenLiePfaffian (n : ℕ) (K : Type*) [CommRing K] :
    SOEvenLieCoordRing n K :=
  Ideal.Quotient.mk (soEvenDefiningIdeal n K) (soEvenPfaffianPoly n K)

/-- Restricting `soEvenLiePfaffian n K` to `soEvenDiagCartan` yields
`(-1)^n * soEvenPfaffDiag n K`. -/
@[simp]
theorem soEvenRestrict_soEvenLiePfaffian (n : ℕ) (K : Type*) [CommRing K] :
    soEvenRestrict n K (soEvenLiePfaffian n K) =
      (-1 : MvPolynomial (Fin n) K) ^ n * soEvenPfaffDiag n K := by
  rw [soEvenLiePfaffian, soEvenRestrict_mk, soEvenAmbientRestrict_soEvenPfaffianPoly]

/-- **Intrinsic `O_{2n}(K)` semi-invariance of `soEvenLiePfaffian`**: over any ring `K` in which `2`
is invertible (in particular every field with `(2 : K) ≠ 0`), conjugation by `g ∈ O_{2n}(K)` scales
`soEvenLiePfaffian n K` by `det(g⁻¹)` directly via the universal Pfaffian congruence identity
`evenIdxPfaffian_conj` over `SOEvenLieCoordRing n K`. -/
theorem oEvenLieConjAlgHom_soEvenLiePfaffian {n : ℕ} {K : Type*} [CommRing K]
    (h2 : IsUnit (2 : K)) (g : OEvenGroup n K) :
    oEvenLieConjAlgHom g (soEvenLiePfaffian n K) =
      algebraMap K (SOEvenLieCoordRing n K)
        (((g.1⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det) *
        soEvenLiePfaffian n K := by
  let Q := SOEvenLieCoordRing n K
  let π : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K →+* Q :=
    Ideal.Quotient.mk (soEvenDefiningIdeal n K)
  let SQ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) Q :=
    S_even n Q
  let XQ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) Q :=
    (soEvenGenericMatrix n K).map π
  let ginvMat : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K :=
    ((g.1⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)
  let GQ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) Q :=
    (g.1 : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map (algebraMap K Q)
  let GinvQ : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) Q :=
    ginvMat.map (algebraMap K Q)
  have hSQ_eq :
      ((S_even n K).map
        (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)).map π = SQ := by
    dsimp only [SQ]
    rw [← map_S_even (algebraMap K Q)]
    apply Matrix.ext; intro r c; rfl
  have hpf_eq : soEvenLiePfaffian n K = evenIdxPfaffian (SQ * XQ) := by
    change π (soEvenPfaffianPoly n K) = _
    rw [soEvenPfaffianPoly, map_evenIdxPfaffian, matrix_map_mul_hom, hSQ_eq]
  have hrel : SQ * XQ + XQᵀ * SQ = 0 := by
    apply Matrix.ext
    intro i j
    have hij : π (soEvenRelPoly n K (i, j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(i, j), rfl⟩)
    have hmat :
        (((S_even n K).map MvPolynomial.C) * soEvenGenericMatrix n K +
          (soEvenGenericMatrix n K)ᵀ * ((S_even n K).map MvPolynomial.C)).map π =
          SQ * XQ + XQᵀ * SQ := by
      rw [matrix_map_add_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_tr, hSQ_eq]
    have hm := congrFun₂ hmat i j
    simp only [Matrix.map_apply] at hm
    rw [← hm]
    exact hij
  have hMQ_skew : (SQ * XQ)ᵀ = -(SQ * XQ) :=
    (isEvenOrthoLie_iff_skew XQ).1 hrel
  have hMQ_diag (i : EvenOrthoIdx n) : (SQ * XQ) i i = 0 := by
    have hii : (SQ * XQ) i i = -(SQ * XQ) i i := by
      have := congrFun₂ hMQ_skew i i
      simpa [Matrix.transpose_apply] using this
    have h2m : (2 : Q) * (SQ * XQ) i i = 0 := by
      calc (2 : Q) * (SQ * XQ) i i
        _ = (SQ * XQ) i i + (SQ * XQ) i i := two_mul _
        _ = (SQ * XQ) i i + -(SQ * XQ) i i := by nth_rw 2 [hii]
        _ = 0 := add_neg_cancel _
    obtain ⟨u, hu⟩ := h2.map (algebraMap K Q)
    have hu2 : (u : Q) = 2 := by simpa [map_ofNat] using hu
    have hu0 : (u : Q) * (SQ * XQ) i i = 0 := by rwa [hu2]
    calc (SQ * XQ) i i
      _ = ((↑u⁻¹ : Q) * (u : Q)) * (SQ * XQ) i i := by simp
      _ = (↑u⁻¹ : Q) * ((u : Q) * (SQ * XQ) i i) := mul_assoc _ _ _
      _ = 0 := by rw [hu0, mul_zero]
  have hGtSG : GQᵀ * SQ * GQ = SQ := by
    dsimp only [GQ, SQ]
    rw [← map_S_even (algebraMap K Q), ← matrix_map_tr, ← matrix_map_mul_hom,
      ← matrix_map_mul_hom, g.2]
  have hGGinv : GQ * GinvQ = 1 := by
    dsimp only [GQ, GinvQ]
    rw [← matrix_map_mul_hom, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    apply Matrix.ext; intro r c; simp [Matrix.one_apply, apply_ite (algebraMap K Q)]
  have hSG : SQ * GQ = GinvQᵀ * SQ := by
    calc SQ * GQ
      _ = (GQ * GinvQ)ᵀ * (SQ * GQ) := by rw [hGGinv, Matrix.transpose_one, one_mul]
      _ = GinvQᵀ * (GQᵀ * SQ * GQ) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = GinvQᵀ * SQ := by rw [hGtSG]
  have hconj_XQ : XQ.map (oEvenLieConjAlgHom g).toRingHom = GQ * XQ * GinvQ := by
    dsimp only [XQ]
    have hcomp :
        ((soEvenGenericMatrix n K).map π).map (oEvenLieConjAlgHom g).toRingHom =
          ((soEvenGenericMatrix n K).map (soEvenConjAlgHom g.1)).map π := by
      apply Matrix.ext; intro r c; rfl
    rw [hcomp, map_soEvenConjAlgHom_genericMatrix, matrix_map_mul_hom, matrix_map_mul_hom]
    rfl
  have hconj_SQ : SQ.map (oEvenLieConjAlgHom g).toRingHom = SQ := by
    dsimp only [SQ]
    rw [← map_S_even (algebraMap K Q)]
    apply Matrix.ext
    intro r c
    exact (oEvenLieConjAlgHom g).commutes _
  have hmap_MQ :
      (SQ * XQ).map (oEvenLieConjAlgHom g).toRingHom = GinvQᵀ * (SQ * XQ) * GinvQ := by
    rw [matrix_map_mul_hom, hconj_SQ, hconj_XQ]
    calc SQ * (GQ * XQ * GinvQ)
      _ = (SQ * GQ) * XQ * GinvQ := by simp only [mul_assoc]
      _ = GinvQᵀ * (SQ * XQ) * GinvQ := by rw [hSG]; simp only [mul_assoc]
  have hdet : GinvQ.det = algebraMap K Q ginvMat.det := by
    dsimp only [GinvQ]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  change (oEvenLieConjAlgHom g).toRingHom (soEvenLiePfaffian n K) = _
  rw [hpf_eq, map_evenIdxPfaffian, hmap_MQ, evenIdxPfaffian_conj _ _ hMQ_skew hMQ_diag, hdet]

/-- **`SO_{2n}(K)`-invariance of `soEvenLiePfaffian`** on the intrinsic Lie algebra coordinate ring
`K[so_{2n}]` whenever `2` is invertible in `K`. -/
theorem soEvenLiePfaffian_mem_soEvenLieInvariants {n : ℕ} {K : Type*} [CommRing K]
    (h2 : IsUnit (2 : K)) :
    soEvenLiePfaffian n K ∈ SOEvenLieInvariants n K := by
  intro g
  change oEvenLieConjAlgHom ⟨g.1, soEvenGroup_le_oEvenGroup n K g.2⟩ (soEvenLiePfaffian n K) = _
  rw [oEvenLieConjAlgHom_soEvenLiePfaffian h2]
  have hdet_inv :
      (((g.1⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)).det = 1 := by
    have hmul :
        (g.1 : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det *
          (((g.1⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [g.2.2, one_mul] at hmul
    exact hmul
  rw [hdet_inv, map_one, one_mul]

/-- Characteristic-free alternating matrix `S_even * X - Xᵀ * S_even` on the ambient matrix
polynomial ring, whose diagonal vanishes identically and whose Pfaffian is `SO_{2n}(K)`-invariant
over EVERY commutative ring `K` without quotienting by `soEvenDefiningIdeal n K`. -/
noncomputable def soEvenAmbientSkewPfaffianPoly (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K :=
  let SC := (S_even n K).map
    (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)
  let X := soEvenGenericMatrix n K
  evenIdxPfaffian (SC * X - Xᵀ * SC)

/-- **`SO_{2n}(K)`-invariance of `soEvenAmbientSkewPfaffianPoly` on the ambient matrix polynomial
ring** over EVERY commutative ring `K`. -/
theorem soEvenAmbientSkewPfaffianPoly_mem_soEvenAmbientInvariants (n : ℕ) (K : Type*)
    [CommRing K] :
    soEvenAmbientSkewPfaffianPoly n K ∈ SOEvenAmbientInvariants n K := by
  intro g hg
  let A := MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K
  let SC : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) A := (S_even n K).map MvPolynomial.C
  let X : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) A := soEvenGenericMatrix n K
  let M : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) A := SC * X - Xᵀ * SC
  let ginvMat : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K :=
    ((g⁻¹ : GL (EvenOrthoIdx n) K) : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K)
  let G : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) A :=
    (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).map MvPolynomial.C
  let Ginv : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) A := ginvMat.map MvPolynomial.C
  have hSCt : SCᵀ = SC := by
    dsimp only [SC]
    rw [← matrix_map_tr, S_even_transpose]
  have hM_skew : Mᵀ = -M := by
    dsimp only [M]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSCt, neg_sub]
  have hM_diag (i : EvenOrthoIdx n) : M i i = 0 := by
    dsimp only [M]
    have htr_ii : (Xᵀ * SC) i i = (SC * X) i i := by
      have : (SC * X)ᵀ = Xᵀ * SC := by rw [Matrix.transpose_mul, hSCt]
      rw [← this, Matrix.transpose_apply]
    simp [htr_ii]
  have hGtSG : Gᵀ * SC * G = SC := by
    dsimp only [G, SC]
    rw [← matrix_map_tr, ← matrix_map_mul_hom, ← matrix_map_mul_hom, hg.1]
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matrix_map_mul_hom, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    apply Matrix.ext; intro r c; simp [Matrix.one_apply, apply_ite MvPolynomial.C]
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
  have hmapSC : SC.map (soEvenConjAlgHom g).toRingHom = SC := by
    apply Matrix.ext; intro r c; simp [SC, soEvenConjAlgHom]
  have hmapM : M.map (soEvenConjAlgHom g).toRingHom = Ginvᵀ * M * Ginv := by
    dsimp only [M, X]
    rw [matrix_map_sub_hom, matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_tr, hmapSC]
    change SC * (soEvenGenericMatrix n K).map (soEvenConjAlgHom g) -
      ((soEvenGenericMatrix n K).map (soEvenConjAlgHom g))ᵀ * SC = _
    rw [map_soEvenConjAlgHom_genericMatrix]
    have ht : (G * soEvenGenericMatrix n K * Ginv)ᵀ =
        Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * Gᵀ := by
      simp [Matrix.transpose_mul, mul_assoc]
    rw [ht]
    calc SC * (G * soEvenGenericMatrix n K * Ginv) -
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * Gᵀ * SC
      _ = (SC * G) * soEvenGenericMatrix n K * Ginv -
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * (Gᵀ * SC) := by simp only [mul_assoc]
      _ = Ginvᵀ * SC * soEvenGenericMatrix n K * Ginv -
            Ginvᵀ * (soEvenGenericMatrix n K)ᵀ * (SC * Ginv) := by rw [hSG, hGtS]
      _ = Ginvᵀ * (SC * soEvenGenericMatrix n K -
            (soEvenGenericMatrix n K)ᵀ * SC) * Ginv := by
          simp only [mul_sub, sub_mul, mul_assoc]
  have hdet_inv : Ginv.det = 1 := by
    have hginv_K : ginvMat.det = 1 := by
      have hmul :
          (g : Matrix (EvenOrthoIdx n) (EvenOrthoIdx n) K).det * ginvMat.det = 1 := by
        dsimp only [ginvMat]
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      rw [hg.2, one_mul] at hmul
      exact hmul
    dsimp only [Ginv]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hginv_K, map_one]
  change (soEvenConjAlgHom g).toRingHom (evenIdxPfaffian M) = evenIdxPfaffian M
  rw [map_evenIdxPfaffian, hmapM, evenIdxPfaffian_conj _ _ hM_skew hM_diag, hdet_inv, one_mul]

/-- Restricting `soEvenAmbientSkewPfaffianPoly n K` to `soEvenDiagCartan X` yields
`(-2)^n * soEvenPfaffDiag n K`. -/
@[simp]
theorem soEvenAmbientRestrict_soEvenAmbientSkewPfaffianPoly (n : ℕ) (K : Type*) [CommRing K] :
    soEvenAmbientRestrict n K (soEvenAmbientSkewPfaffianPoly n K) =
      (-2 : MvPolynomial (Fin n) K) ^ n * soEvenPfaffDiag n K := by
  change (soEvenAmbientRestrict n K).toRingHom (soEvenAmbientSkewPfaffianPoly n K) = _
  rw [soEvenAmbientSkewPfaffianPoly, map_evenIdxPfaffian, matrix_map_sub_hom,
    matrix_map_mul_hom, matrix_map_mul_hom, matrix_map_tr]
  have hS :
      (((S_even n K).map
          (MvPolynomial.C : K →+* MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K)).map
        (soEvenAmbientRestrict n K).toRingHom) =
        S_even n (MvPolynomial (Fin n) K) := by
    rw [← map_S_even (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)]
    apply Matrix.ext; intro r c; simp [soEvenAmbientRestrict]
  have hX :
      (soEvenGenericMatrix n K).map (soEvenAmbientRestrict n K).toRingHom =
        soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) :=
    map_soEvenAmbientRestrict_genericMatrix n K
  rw [hS, hX]
  let D := soEvenDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
  let SF := S_even n (MvPolynomial (Fin n) K)
  have hskewD : SF * D - Dᵀ * SF =
      SF * soEvenDiagCartan (fun i : Fin n ↦ (2 : MvPolynomial (Fin n) K) * MvPolynomial.X i) := by
    have hrel : Dᵀ * SF = -(SF * D) :=
      eq_neg_of_add_eq_zero_right (soEvenDiagCartan_isEvenOrthoLie _)
    have hD2 : D + D =
        soEvenDiagCartan (fun i : Fin n ↦ (2 : MvPolynomial (Fin n) K) * MvPolynomial.X i) := by
      apply Matrix.ext
      rintro (i | i) (j | j)
      · by_cases hij : i = j <;> simp [D, soEvenDiagCartan, hij, two_mul]
      · simp [D, soEvenDiagCartan]
      · simp [D, soEvenDiagCartan]
      · by_cases hij : i = j
        · subst hij
          simp [D, soEvenDiagCartan]
          ring
        · simp [D, soEvenDiagCartan, hij]
    rw [hrel, sub_neg_eq_add, ← mul_add, hD2]
  change evenIdxPfaffian (SF * D - Dᵀ * SF) = _
  rw [hskewD, evenIdxPfaffian_S_even_mul_soEvenDiagCartan, Finset.prod_mul_distrib]
  have hpow2 : (∏ _ : Fin n, (2 : MvPolynomial (Fin n) K)) = (2 : MvPolynomial (Fin n) K) ^ n := by
    simp
  rw [hpow2, ← mul_assoc, ← mul_pow, soEvenPfaffDiag]
  ring

/-- Lift of the `n` free `W(D_n)` polynomial generators into `SOEvenAmbientInvariants n K` over any
field `K` with `(2 : K) ≠ 0`, lifting the first `n - 1` generators via even characteristic
coefficients and the `n`-th generator `∏ i, X_i` via the `SO_{2n}(K)`-invariant Pfaffian. -/
noncomputable def soEvenAmbientGeneratorLift (n : ℕ) {K : Type*} [Field K] (i : Fin n) :
    SOEvenAmbientInvariants n K :=
  if i.1 + 1 < n then
    ⟨(-1 : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) ^ (i.1 + 1) *
        soEvenCharpolyCoeffEven n K (i.1 + 1),
      (SOEvenAmbientInvariants n K).mul_mem
        ((SOEvenAmbientInvariants n K).pow_mem
          ((SOEvenAmbientInvariants n K).neg_mem (SOEvenAmbientInvariants n K).one_mem) _)
        (soEvenCharpolyCoeffEven_mem_soEvenAmbientInvariants n K (i.1 + 1))⟩
  else
    ⟨MvPolynomial.C (((-2 : K)⁻¹) ^ n) * soEvenAmbientSkewPfaffianPoly n K,
      (SOEvenAmbientInvariants n K).mul_mem
        (by rw [← MvPolynomial.algebraMap_eq]; exact (SOEvenAmbientInvariants n K).algebraMap_mem _)
        (soEvenAmbientSkewPfaffianPoly_mem_soEvenAmbientInvariants n K)⟩

/-- Lift homomorphism `MvPolynomial (Fin n) K →ₐ[K] SOEvenAmbientInvariants n K` for `Type D_n`. -/
noncomputable def soEvenAmbientLiftHom (n : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin n) K →ₐ[K] SOEvenAmbientInvariants n K :=
  MvPolynomial.aeval (soEvenAmbientGeneratorLift n)

@[simp]
theorem coe_soEvenAmbientChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : SOEvenAmbientInvariants n K) :
    (soEvenAmbientChevalleyRestrictHom n K p : MvPolynomial (Fin n) K) =
      soEvenAmbientRestrict n K p.1 :=
  rfl

theorem soEvenAmbientChevalleyRestrictHom_comp_liftHom (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (soEvenAmbientChevalleyRestrictHom n K).comp (soEvenAmbientLiftHom n K) =
      evenWeylDGeneratorAlgHom n K := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, coe_soEvenAmbientChevalleyRestrictHom_apply, soEvenAmbientLiftHom,
    evenWeylDGeneratorAlgHom, MvPolynomial.aeval_X, soEvenAmbientGeneratorLift, evenWeylDGenerator]
  by_cases hlt : i.1 + 1 < n
  · simp only [hlt, ↓reduceIte]
    rw [map_mul, map_pow, map_neg, map_one,
      soEvenAmbientRestrict_soEvenCharpolyCoeffEven (Nat.succ_le_of_lt i.2), ← mul_assoc,
      ← mul_pow]
    simp
  · simp only [hlt, ↓reduceIte]
    have hC : soEvenAmbientRestrict n K (MvPolynomial.C (((-2 : K)⁻¹) ^ n)) =
        MvPolynomial.C (((-2 : K)⁻¹) ^ n) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have hneg2 : (-2 : K) ≠ 0 := neg_ne_zero.2 h2
    have hcancel :
        MvPolynomial.C (((-2 : K)⁻¹) ^ n) * (-2 : MvPolynomial (Fin n) K) ^ n = 1 := by
      have hc2 : (-2 : MvPolynomial (Fin n) K) = MvPolynomial.C (-2 : K) := by
        rw [map_neg, map_ofNat]
      rw [hc2, ← map_pow, ← MvPolynomial.C_mul, ← mul_pow, inv_mul_cancel₀ hneg2, one_pow, map_one]
    rw [map_mul, hC, soEvenAmbientRestrict_soEvenAmbientSkewPfaffianPoly, ← mul_assoc, hcancel,
      one_mul]

/-- Explicit `K`-algebra section `EvenWeylDInvariants n K →ₐ[K] SOEvenAmbientInvariants n K` over
any field `K` with `(2 : K) ≠ 0`. -/
noncomputable def soEvenAmbientChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    EvenWeylDInvariants n K →ₐ[K] SOEvenAmbientInvariants n K :=
  (soEvenAmbientLiftHom n K).comp (evenWeylDFreePolyEquiv n K h2).symm.toAlgHom

@[simp]
theorem soEvenAmbientChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (soEvenAmbientChevalleyRestrictHom n K).comp (soEvenAmbientChevalleySection n h2) =
      AlgHom.id K _ := by
  rw [soEvenAmbientChevalleySection, ← AlgHom.comp_assoc,
    soEvenAmbientChevalleyRestrictHom_comp_liftHom n h2]
  apply AlgHom.ext
  intro q
  exact (evenWeylDFreePolyEquiv n K h2).apply_symm_apply q

/-- **Full all-degree surjectivity of ambient `SO_{2n}(K)` Chevalley restriction (`Type D_n`) onto
`W(D_n)`-invariants** for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`. -/
theorem soEvenAmbientChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soEvenAmbientChevalleyRestrictHom n K) := fun q ↦
  ⟨soEvenAmbientChevalleySection n h2 q,
    AlgHom.congr_fun (soEvenAmbientChevalleyRestrictHom_comp_section n h2) q⟩

/-- Direct intrinsic lift of the `n` free `W(D_n)` generators into `SOEvenLieInvariants n K` using
the signed intrinsic Pfaffian `(-1)^n * soEvenLiePfaffian n K` on `K[so_{2n}]`. -/
noncomputable def soEvenLieGeneratorLift (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (i : Fin n) : SOEvenLieInvariants n K :=
  if i.1 + 1 < n then
    ⟨Ideal.Quotient.mk (soEvenDefiningIdeal n K)
        ((-1 : MvPolynomial (EvenOrthoIdx n × EvenOrthoIdx n) K) ^ (i.1 + 1) *
          soEvenCharpolyCoeffEven n K (i.1 + 1)),
      fun g ↦ by
        rw [soEvenLieConjAlgHom_mk]
        congr 1
        exact ((SOEvenAmbientInvariants n K).mul_mem
          ((SOEvenAmbientInvariants n K).pow_mem
            ((SOEvenAmbientInvariants n K).neg_mem (SOEvenAmbientInvariants n K).one_mem) _)
          (soEvenCharpolyCoeffEven_mem_soEvenAmbientInvariants n K (i.1 + 1))) g.1 g.2⟩
  else
    ⟨(-1 : SOEvenLieCoordRing n K) ^ n * soEvenLiePfaffian n K,
      (SOEvenLieInvariants n K).mul_mem
        ((SOEvenLieInvariants n K).pow_mem
          ((SOEvenLieInvariants n K).neg_mem (SOEvenLieInvariants n K).one_mem) _)
        (soEvenLiePfaffian_mem_soEvenLieInvariants (IsUnit.mk0 (2 : K) h2))⟩

/-- Intrinsic lift homomorphism `MvPolynomial (Fin n) K →ₐ[K] SOEvenLieInvariants n K` built
directly from even characteristic-polynomial coefficients and `soEvenLiePfaffian n K`. -/
noncomputable def soEvenLieLiftHom (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K →ₐ[K] SOEvenLieInvariants n K :=
  MvPolynomial.aeval (soEvenLieGeneratorLift n h2)

@[simp]
theorem coe_soEvenChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (f : SOEvenLieInvariants n K) :
    (soEvenChevalleyRestrictHom n K f : MvPolynomial (Fin n) K) =
      soEvenRestrict n K f.1 :=
  rfl

theorem soEvenChevalleyRestrictHom_comp_liftHom (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (soEvenChevalleyRestrictHom n K).comp (soEvenLieLiftHom n h2) =
      evenWeylDGeneratorAlgHom n K := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, coe_soEvenChevalleyRestrictHom_apply, soEvenLieLiftHom,
    evenWeylDGeneratorAlgHom, MvPolynomial.aeval_X, soEvenLieGeneratorLift, evenWeylDGenerator]
  by_cases hlt : i.1 + 1 < n
  · simp only [hlt, ↓reduceIte, soEvenRestrict_mk]
    rw [map_mul, map_pow, map_neg, map_one,
      soEvenAmbientRestrict_soEvenCharpolyCoeffEven (Nat.succ_le_of_lt i.2), ← mul_assoc,
      ← mul_pow]
    simp
  · simp only [hlt, ↓reduceIte]
    rw [map_mul, map_pow, map_neg, map_one, soEvenRestrict_soEvenLiePfaffian, ← mul_assoc,
      ← mul_pow]
    simp

/-- Explicit `K`-algebra section `EvenWeylDInvariants n K →ₐ[K] SOEvenLieInvariants n K` on the
intrinsic Lie algebra coordinate ring `K[so_{2n}]` when `(2 : K) ≠ 0`. -/
noncomputable def soEvenChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    EvenWeylDInvariants n K →ₐ[K] SOEvenLieInvariants n K :=
  (soEvenLieLiftHom n h2).comp (evenWeylDFreePolyEquiv n K h2).symm.toAlgHom

@[simp]
theorem soEvenChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (soEvenChevalleyRestrictHom n K).comp (soEvenChevalleySection n h2) = AlgHom.id K _ := by
  rw [soEvenChevalleySection, ← AlgHom.comp_assoc,
    soEvenChevalleyRestrictHom_comp_liftHom n h2]
  apply AlgHom.ext
  intro q
  exact (evenWeylDFreePolyEquiv n K h2).apply_symm_apply q

/-- **Full all-degree surjectivity of `SO_{2n}(K)` Chevalley restriction (`Type D_n`) onto
`W(D_n)`-invariants** on the intrinsic Lie algebra coordinate ring `K[so_{2n}]` for every `n : ℕ`
and every field `K` with `(2 : K) ≠ 0`. -/
theorem soEvenChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soEvenChevalleyRestrictHom n K) := fun q ↦
  ⟨soEvenChevalleySection n h2 q,
    AlgHom.congr_fun (soEvenChevalleyRestrictHom_comp_section n h2) q⟩

end EvenOrthogonalChevalleySurjectivity

end Functoriality
