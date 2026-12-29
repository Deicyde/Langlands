/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DualNumberChains
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Distances between lattices over dual numbers in characteristic two

Let `k` be a field of characteristic two, let `K` be the field of Laurent series over `k`, and let `O'` and `K'` be the
rings of dual numbers over the power series ring and over `K`. For elements `t`, `b` and `c` of `K`, let `Z` be the
matrix with the rows `(t, b)` and `(c, t)`. We compute the distance between the lattices `(O')²` and `(1 + ε Z) (O')²`
in the graph `dualNumberStepGraph k`, that is, the minimal length of a chain of lattices between them such that
successive lattices satisfy `s Λ ⊆ Λ' ⊆ s⁻¹ Λ`.

## Main statements

* `edist_mk_oneAddEps`: the distance is the number `dualNumberStepLength t b c`, which is given by a formula in terms of
  the pole orders of `t`, of `b` and `c`, and of `t² + b c`.
* `edist_mk_oneAddEps_zero_zero`: if `Z` is the scalar matrix `t` and `t` has pole order `n ≥ 2`, then the distance is
  `3 n`.

## Proof

The upper bound is `edist_mk_oneAddEps_le`. For the lower bound, suppose that there is a chain of length `N`. Then
`1 + ε Z` is a product of `N` matrices whose entries have pole order at most one and a matrix in `SL₂(O')`. We replace
each dual number `y + ε z` in these matrices by the polynomial `y + z X` over `K`. The product `A` of the new matrices
reduces to `1 + ε Z` modulo `X²`, all coefficients of its entries have pole order at most `N`, and its determinant is a
product of polynomials `1 + δ X²` such that `δ` has pole order at most two. In particular, the coefficient of `X³` in
`det A` is zero and the coefficient of `X²` has pole order at most two.

Let `Y` and `U` be the matrices of the coefficients of `X²` and of `X³` in `A`. All entries of `Z` have pole order at
most `N`. The coefficient of `X²` in `det A` is `tr Y + t² + b c`, so the pole order of `t² + b c` is at most the
maximum of `N` and two. The coefficient of `X³` is `tr U + t (Y₁₁ + Y₀₀) + b Y₁₀ + c Y₀₁`; here we use that `k` has
characteristic two. It follows that `t³` is a sum of terms with pole orders at most `N + h`, `n + 2` and `n + 2 h`,
where `n` is the pole order of `t` and `h < n` is the largest pole order of `b` and `c`. For `n ≥ 2` this implies that
`3 n ≤ N + h`.

These results are used for Theorem 39.14.
-/

@[expose] public section

open Matrix TauCeti
open scoped DualNumber LaurentSeries MatrixGroups PowerSeries

namespace Functoriality

variable {k : Type*} [Field k]

/-- Two is zero in the field of Laurent series over a field of characteristic two. -/
private theorem two_eq_zero_laurentSeries [CharP k 2] : (2 : k⸨X⸩) = 0 := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := k)) 2, CharTwo.two_eq_zero, map_zero]

/-- In characteristic two, `oneAddEps t b c` is the matrix `1 + ε Z` for the matrix `Z` with the rows `(t, b)` and
`(c, t)`. -/
theorem coe_oneAddEps_of_charP_two [CharP k 2] (t b c : k⸨X⸩) :
    (oneAddEps t b c : Matrix (Fin 2) (Fin 2) k⸨X⸩[ε]) = !![1 + .inr t, .inr b; .inr c, 1 + .inr t] := by
  have h : -t = t := by linear_combination -t * two_eq_zero_laurentSeries (k := k)
  rw [coe_oneAddEps, sub_eq_add_neg, ← TrivSqZeroExt.inr_neg, h]

/-! ### Polynomial lifts of dual numbers -/

/-- The reduction of polynomials modulo the square of the variable. -/
private noncomputable def reduction (R : Type*) [CommRing R] : Polynomial R →+* R[ε] :=
  (Polynomial.aeval (R := R) (ε : R[ε])).toRingHom

/-- The first component of the reduction is the constant coefficient, and the second one is the linear coefficient. -/
private theorem reduction_apply {R : Type*} [CommRing R] (p : Polynomial R) :
    reduction R p = .inl (p.coeff 0) + .inr (p.coeff 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp
  | monomial n a =>
    match n with
    | 0 => ext <;> simp [reduction, TrivSqZeroExt.algebraMap_eq_inl]
    | 1 => ext <;> simp [reduction, Polynomial.coeff_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    | n + 2 =>
      have : (ε : R[ε]) ^ (n + 2) = 0 := by rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      ext <;> simp [reduction, Polynomial.coeff_monomial, Polynomial.aeval_monomial, this]

/-- The linear polynomial that lifts a dual number. -/
private noncomputable def linearLift {R : Type*} [CommRing R] (z : R[ε]) : Polynomial R :=
  .C z.fst + .C z.snd * .X

/-- A linear lift lifts the dual number. -/
private theorem reduction_linearLift {R : Type*} [CommRing R] (z : R[ε]) : reduction R (linearLift z) = z := by
  rw [reduction_apply]
  ext <;> simp [linearLift]

/-- The constant coefficient of a product with a linear lift. -/
private theorem coeff_zero_mul_linearLift {R : Type*} [CommRing R] (p : Polynomial R) (z : R[ε]) :
    (p * linearLift z).coeff 0 = p.coeff 0 * z.fst := by
  simp [linearLift]

/-- The other coefficients of a product with a linear lift. -/
private theorem coeff_succ_mul_linearLift {R : Type*} [CommRing R] (p : Polynomial R) (z : R[ε]) (m : ℕ) :
    (p * linearLift z).coeff (m + 1) = p.coeff (m + 1) * z.fst + p.coeff m * z.snd := by
  rw [linearLift, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
    Polynomial.coeff_mul_C]

/-- The determinant of the linear lift of a matrix of determinant one. -/
private theorem det_map_linearLift {R : Type*} [CommRing R] (h : SL(2, R[ε])) :
    ((h : Matrix (Fin 2) (Fin 2) R[ε]).map linearLift).det =
      1 + .C ((h 0 0).snd * (h 1 1).snd - (h 0 1).snd * (h 1 0).snd) * .X ^ 2 := by
  have h₁ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by rw [← det_fin_two, h.det_coe]
  have h₂ := congrArg (Polynomial.C ∘ TrivSqZeroExt.fst) h₁
  have h₃ := congrArg (Polynomial.C ∘ TrivSqZeroExt.snd) h₁
  simp at h₂ h₃
  rw [det_fin_two]
  simp only [Matrix.map_apply, linearLift, map_sub, map_mul]
  linear_combination h₂ + Polynomial.X * h₃

/-- A matrix over the dual numbers has a lift to a matrix `A` of polynomials whose coefficients have pole order at most
`N`, such that the quadratic coefficient of the determinant of `A` has pole order at most two and its cubic coefficient
is zero. -/
private def HasLift (N : ℕ) (g : SL(2, k⸨X⸩[ε])) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) (Polynomial k⸨X⸩), (∀ i j m, (A i j).coeff m ∈ LaurentSeries.lattice k k (-N)) ∧
    A.map (reduction k⸨X⸩) = g ∧ A.det.coeff 2 ∈ LaurentSeries.lattice k k (-2) ∧ A.det.coeff 3 = 0

/-- Lifts can be multiplied by linear lifts of matrices whose entries have pole order at most one. -/
private theorem HasLift.mul {N r : ℕ} (hr : r ≤ 1) {g h : SL(2, k⸨X⸩[ε])} (hg : HasLift N g)
    (hh : ∀ i j, dualNumberPoleOrder (h i j) ≤ r) : HasLift (N + r) (g * h) := by
  obtain ⟨A, hA, hAg, h₂, h₃⟩ := hg
  simp only [dualNumberPoleOrder_le_iff] at hh
  refine ⟨A * (h : Matrix (Fin 2) (Fin 2) k⸨X⸩[ε]).map linearLift, fun i j m ↦ ?_, ?_, ?_⟩
  · -- the coefficients of the product
    rw [Matrix.mul_apply, Polynomial.finsetSum_coeff, Nat.cast_add, neg_add]
    refine sum_mem fun l _ ↦ ?_
    rw [Matrix.map_apply]
    cases m with
    | zero =>
      rw [coeff_zero_mul_linearLift]
      exact LaurentSeries.mul_mem_lattice (hA _ _ _) (hh _ _).1
    | succ m =>
      rw [coeff_succ_mul_linearLift]
      exact add_mem (LaurentSeries.mul_mem_lattice (hA _ _ _) (hh _ _).1)
        (LaurentSeries.mul_mem_lattice (hA _ _ _) (hh _ _).2)
  · rw [Matrix.map_mul, hAg, SpecialLinearGroup.coe_mul]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    exact reduction_linearLift _
  · -- the determinant of the product
    have h₁ : reduction _ A.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hAg, g.det_coe]
    rw [reduction_apply] at h₁
    have hA₀ : A.det.coeff 0 = 1 := by simpa using congrArg TrivSqZeroExt.fst h₁
    have hA₁ : A.det.coeff 1 = 0 := by simpa using congrArg TrivSqZeroExt.snd h₁
    have hδ : (h 0 0).snd * (h 1 1).snd - (h 0 1).snd * (h 1 0).snd ∈ LaurentSeries.lattice k k (-2) :=
      LaurentSeries.lattice_antitone (by omega) (sub_mem (LaurentSeries.mul_mem_lattice (hh _ _).2 (hh _ _).2)
        (LaurentSeries.mul_mem_lattice (hh _ _).2 (hh _ _).2))
    have hc (m : ℕ) (d : k⸨X⸩) : (A.det * Polynomial.C d * Polynomial.X ^ 2).coeff (m + 2) = A.det.coeff m * d := by
      rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C]
    rw [det_mul, det_map_linearLift, mul_add, mul_one, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_add,
      hc 0, hc 1, hA₀, hA₁, h₃, one_mul, zero_mul, add_zero]
    exact ⟨add_mem h₂ hδ, rfl⟩

/-- The identity matrix is its own lift. -/
private theorem hasLift_one : HasLift 0 (1 : SL(2, k⸨X⸩[ε])) := by
  refine ⟨1, fun i j m ↦ ?_, by simp, by simp [Polynomial.coeff_one], by simp [Polynomial.coeff_one]⟩
  have h : (1 : k⸨X⸩) ∈ LaurentSeries.lattice k k (-(0 : ℕ)) :=
    HahnSeries.single_zero_one (Γ := ℤ) (R := k) ▸ LaurentSeries.single_mem_lattice (by omega) 1
  rw [Matrix.one_apply]
  split_ifs
  · rw [Polynomial.coeff_one]
    split_ifs
    exacts [h, zero_mem _]
  · exact zero_mem _

/-- The start of a walk of length `N` to the base point has a lift with coefficients of pole order at most `N`. -/
private theorem hasLift_of_walk {x y : SL(2, k⸨X⸩[ε]) ⧸ dualNumberIntegralSubgroup k}
    (p : (dualNumberStepGraph k).Walk x y) (hy : QuotientGroup.mk 1 = y) (g : SL(2, k⸨X⸩[ε]))
    (hg : QuotientGroup.mk g = x) : HasLift p.length g := by
  induction p generalizing g with
  | nil =>
    rw [← hg, QuotientGroup.eq, inv_one, one_mul, mem_dualNumberIntegralSubgroup_iff] at hy
    simpa using hasLift_one.mul zero_le_one hy
  | @cons u v w h p ih =>
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective v
    subst hg
    simpa using (ih hy g' rfl).mul le_rfl (dualNumberStepGraph_adj_mk_iff.1 h.symm).2

/-- **Lower bound.** In characteristic two, a lift of the matrix `1 + ε Z` with coefficients of pole order at most `N`
can only exist if `N` is at least the number `dualNumberStepLength`. -/
private theorem dualNumberStepLength_le_of_hasLift [CharP k 2] {t b c : k⸨X⸩} {N : ℕ}
    (h : HasLift N (oneAddEps t b c)) : dualNumberStepLength t b c ≤ N := by
  obtain ⟨A, hA, hAg, h₂, h₃⟩ := h
  -- the coefficients of the entries of the lift
  have h (i j) : (A i j).coeff 0 = (oneAddEps t b c i j).fst ∧ (A i j).coeff 1 = (oneAddEps t b c i j).snd := by
    have := (reduction_apply (A i j)).symm.trans (congrFun₂ hAg i j)
    exact ⟨by simpa using congrArg TrivSqZeroExt.fst this, by simpa using congrArg TrivSqZeroExt.snd this⟩
  have ht : t ∈ LaurentSeries.lattice k k (-N) := by simpa [(h 0 0).2, coe_oneAddEps] using hA 0 0 1
  have hb : b ∈ LaurentSeries.lattice k k (-N) := by simpa [(h 0 1).2, coe_oneAddEps] using hA 0 1 1
  have hc : c ∈ LaurentSeries.lattice k k (-N) := by simpa [(h 1 0).2, coe_oneAddEps] using hA 1 0 1
  -- the coefficients of the determinant
  have hdet₂ : A.det.coeff 2 = (A 0 0).coeff 2 + (A 1 1).coeff 2 - (t ^ 2 + b * c) := by
    rw [det_fin_two, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, h, coe_oneAddEps]
    ring
  have hdet₃ : A.det.coeff 3 = (A 0 0).coeff 3 + (A 1 1).coeff 3 + t * ((A 1 1).coeff 2 - (A 0 0).coeff 2) -
      (b * (A 1 0).coeff 2 + (A 0 1).coeff 2 * c) := by
    rw [det_fin_two, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, h, coe_oneAddEps]
    ring
  obtain ⟨m, hm⟩ : ∃ m, max (poleOrder b) (poleOrder c) = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, max (poleOrder t) m = n := ⟨_, rfl⟩
  have hnN : n ≤ N :=
    hn ▸ hm ▸ max_le (poleOrder_le_iff.2 ht) (max_le (poleOrder_le_iff.2 hb) (poleOrder_le_iff.2 hc))
  simp only [dualNumberStepLength, hm, hn]
  split_ifs with h₄ h₅
  · exact hnN
  · -- the element `t² + b c` is a difference of two quadratic coefficients
    refine max_le hnN (poleOrder_le_iff.2 ?_)
    have : t ^ 2 + b * c = (A 0 0).coeff 2 + (A 1 1).coeff 2 - A.det.coeff 2 := by rw [hdet₂]; ring
    rw [this]
    exact sub_mem (add_mem (hA _ _ _) (hA _ _ _)) (LaurentSeries.lattice_antitone (by omega) h₂)
  · -- otherwise the element `t³` would have a pole of order less than `3 n`
    by_contra hlt
    have ht' : t ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
    have hb' : b ∈ LaurentSeries.lattice k k (-m) := poleOrder_le_iff.1 (by omega)
    have hc' : c ∈ LaurentSeries.lattice k k (-m) := poleOrder_le_iff.1 (by omega)
    have h₀ : t.coeff (-n) ≠ 0 := by
      have hpos : poleOrder t = n := by omega
      have h₀' : (-n : ℤ) = t.order := by rw [poleOrder] at hpos; omega
      rw [h₀']
      refine HahnSeries.coeff_order_eq_zero.not.2 ?_
      rintro rfl
      simp only [HahnSeries.order_zero] at h₀'
      omega
    have h₆ : t * t * t = b * (A 1 0).coeff 2 + (A 0 1).coeff 2 * c - ((A 0 0).coeff 3 + (A 1 1).coeff 3) -
        t * A.det.coeff 2 - t * (b * c) := by
      linear_combination t * hdet₂ - (h₃.symm.trans hdet₃) +
        t * (A 0 0).coeff 2 * two_eq_zero_laurentSeries (k := k)
    have h₇ : t * t * t ∈ LaurentSeries.lattice k k (-n + -n + -n + 1) := by
      rw [h₆]
      refine sub_mem (sub_mem (sub_mem (add_mem ?_ ?_) (add_mem ?_ ?_)) ?_) ?_
      · exact LaurentSeries.lattice_antitone (by omega) (LaurentSeries.mul_mem_lattice hb' (hA 1 0 2))
      · exact LaurentSeries.lattice_antitone (by omega) (LaurentSeries.mul_mem_lattice (hA 0 1 2) hc')
      · exact LaurentSeries.lattice_antitone (by omega) (hA 0 0 3)
      · exact LaurentSeries.lattice_antitone (by omega) (hA 1 1 3)
      · exact LaurentSeries.lattice_antitone (by omega) (LaurentSeries.mul_mem_lattice ht' h₂)
      · exact LaurentSeries.lattice_antitone (by omega)
          (LaurentSeries.mul_mem_lattice ht' (LaurentSeries.mul_mem_lattice hb' hc'))
    rw [LaurentSeries.mul_mem_lattice_add_one_iff (LaurentSeries.mul_mem_lattice ht' ht') ht',
      LaurentSeries.coeff_mul_of_mem_lattice ht' ht'] at h₇
    exact mul_ne_zero (mul_ne_zero h₀ h₀) h₀ h₇

/-- **Distances between lattices over dual numbers in characteristic two.** Let `k` be a field of characteristic two and
let `t`, `b` and `c` be Laurent series over `k`. Then the distance between the lattices `(O')²` and `(1 + ε Z) (O')²`,
where `Z` is the matrix with the rows `(t, b)` and `(c, t)` (see `coe_oneAddEps_of_charP_two`), is the number
`dualNumberStepLength t b c`: let `n` be the largest pole order of `t`, `b` and `c`, let `h` be the largest pole order
of `b` and `c`, and let `d` be the pole order of `t² + b c`. Then the distance is `n` for `n ≤ 1`, it is `max n d` for
`n ≥ 2` and `h = n`, and it is `3 n - h` for `n ≥ 2` and `h < n`. Used for Theorem 39.14. -/
theorem edist_mk_oneAddEps [CharP k 2] (t b c : k⸨X⸩) :
    (dualNumberStepGraph k).edist (QuotientGroup.mk 1) (QuotientGroup.mk (oneAddEps t b c)) =
      dualNumberStepLength t b c := by
  refine le_antisymm (edist_mk_oneAddEps_le t b c) ?_
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 ((edist_mk_oneAddEps_le t b c).trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hN.symm
  rw [← hN, Nat.cast_le, ← hp, ← p.length_reverse]
  exact dualNumberStepLength_le_of_hasLift (hasLift_of_walk p.reverse rfl _ rfl)

/-- In characteristic two, the scalar matrix `1 + ε t` with an element `t` of pole order `n ≥ 2` moves the lattice
`(O')²` by the distance `3 n`. Used for Theorem 39.14. -/
theorem edist_mk_oneAddEps_zero_zero [CharP k 2] {t : k⸨X⸩} (ht : 2 ≤ poleOrder t) :
    (dualNumberStepGraph k).edist (QuotientGroup.mk 1) (QuotientGroup.mk (oneAddEps t 0 0)) =
      (3 * poleOrder t : ℕ) := by
  have h : poleOrder (0 : k⸨X⸩) = 0 := by simp [poleOrder]
  rw [edist_mk_oneAddEps, dualNumberStepLength]
  simp only [h, max_self, Nat.max_zero, Nat.sub_zero]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Functoriality
