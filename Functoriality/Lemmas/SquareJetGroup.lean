/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DualNumberMatrices
public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# A group of matrices over the dual numbers that is defined by squares

Let `O` be a commutative ring of characteristic two, and let `O²` be the set of its squares. This file treats the
two-by-two matrices of determinant one over the dual numbers `O[ε]`, with `ε² = 0`. Every such matrix has a unique
decomposition `(1 + ε N) g` with `g` in `SL₂(O)` and a matrix `N` of trace zero, so the two diagonal entries of `N` are
equal. For elements `m` and `i` of `O` and an exponent `k₀` we consider the matrices for which

* `g₂₁ = 0` and `g₁₁ ^ k₀ = 1` modulo `m`,
* the diagonal entries of `N` belong to `m O`,
* `N₁₂` belongs to `O² + i m² O²`, and `N₂₁` belongs to `m² (O² + i O²)`.

They form a group, because these matrices `N` are stable under conjugation by the matrices `g`. The reason is that in
characteristic two the off-diagonal entries of `g N g⁻¹` are combinations of the off-diagonal entries of `N` whose
coefficients are squares.

Now let `O` be the ring of power series in `X` over a perfect field, and let the derivative of `i` have the order `2 e`.
Take `m = X ^ r`. Since `i = j ^ 2 + X ^ (2 e + 1) u ^ 2` with a unit `u`, the conditions on `N` say that certain
coefficients vanish, namely `r` coefficients of `N₁₁`, `e + r` coefficients of `N₁₂` and `e + 2 r` coefficients of
`N₂₁`. All of them have a degree less than `2 e + 2 r`. So the group is determined modulo `X ^ (2 e + 2 r)`.

## Main results

* `SquareJet.squareJetGroup`: the group, with the description of its elements in `SquareJet.mem_squareJetGroup_iff`.
* `SquareJet.ker_reduction_le_squareJetGroup`: the group is determined modulo `s ^ (2 e + 2 r)`, for a ring in which
  every element has the form `x ^ 2 + s y ^ 2`.
* `SquareJet.mem_squareJetGroup_X_pow_iff`: the conditions on the coefficients for power series.
* `SquareJet.ker_reduction_le_squareJetGroup_iff`: for power series, `2 e + 2 r` is the smallest exponent such that the
  group is determined modulo this power of `X`.

Used for Theorem 39.8.
-/

@[expose] public section

open Matrix DualNumber

namespace Functoriality

open DualNumberMatrix

namespace SquareJet

section CongruenceConditions

variable {O : Type*} [CommRing O]

/-- The matrices `g` in `SL₂(O)` such that `m` divides the lower left entry `g₂₁` and the number `g₁₁ ^ k₀ - 1`. The
entry `g₁₁` is a unit modulo `m`, so the exponent `-k₀` would give the same condition. -/
def borelJets (m : O) (k₀ : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) O) where
  carrier := {g | m ∣ g 1 0 ∧ m ∣ g 0 0 ^ k₀ - 1}
  mul_mem' {g g'} hg hg' := by
    have h10 : (g * g') 1 0 = g 1 0 * g' 0 0 + g 1 1 * g' 1 0 := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    have h00 : (g * g') 0 0 - g 0 0 * g' 0 0 = g 0 1 * g' 1 0 := by
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    refine ⟨h10 ▸ dvd_add (hg.1.mul_right _) (hg'.1.mul_left _), ?_⟩
    have h := (hg'.1.mul_left (g 0 1)).trans (h00 ▸ sub_dvd_pow_sub_pow ((g * g') 0 0) (g 0 0 * g' 0 0) k₀)
    convert dvd_add h (dvd_add (hg'.2.mul_left (g 0 0 ^ k₀)) hg.2) using 1
    ring
  one_mem' := by simp
  inv_mem' {g} hg := by
    have h10 : g⁻¹ 1 0 = -g 1 0 := by simp [SpecialLinearGroup.SL2_inv_expl]
    have h00 : g⁻¹ 0 0 = g 1 1 := by simp [SpecialLinearGroup.SL2_inv_expl]
    have hdet : g 0 0 * g 1 1 - 1 = g 0 1 * g 1 0 := by
      have := g.2
      rw [Matrix.det_fin_two] at this
      linear_combination this
    refine ⟨h10 ▸ hg.1.neg_right, h00 ▸ ?_⟩
    have h := (hg.1.mul_left (g 0 1)).trans (hdet ▸ sub_dvd_pow_sub_pow (g 0 0 * g 1 1) 1 k₀)
    convert dvd_sub h (hg.2.mul_left (g 1 1 ^ k₀)) using 1
    ring

/-- The elements of `borelJets m k₀`. -/
theorem mem_borelJets_iff {m : O} {k₀ : ℕ} {g : SpecialLinearGroup (Fin 2) O} :
    g ∈ borelJets m k₀ ↔ m ∣ g 1 0 ∧ m ∣ g 0 0 ^ k₀ - 1 := .rfl

end CongruenceConditions

section CharTwo

variable {O : Type*} [CommRing O] [CharP O 2]

/-- In characteristic two, the values `x ^ 2 + i y ^ 2` of the quadratic form with the coefficients `1` and `i` form an
additive subgroup. -/
def squareSpan (i : O) : AddSubgroup O where
  carrier := {z | ∃ x y, z = x ^ 2 + i * y ^ 2}
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨z, w, rfl⟩
    exact ⟨x + z, y + w, by rw [CharTwo.add_sq, CharTwo.add_sq]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨x, y, CharTwo.neg_eq _⟩

/-- The elements of `squareSpan i` are the values `x ^ 2 + i y ^ 2`. -/
theorem mem_squareSpan_iff {i z : O} : z ∈ squareSpan i ↔ ∃ x y, z = x ^ 2 + i * y ^ 2 := .rfl

/-- The products of a square with a value `x ^ 2 + i y ^ 2` are again such values. -/
theorem sq_mul_mem_squareSpan {i z : O} (hz : z ∈ squareSpan i) (a : O) : a ^ 2 * z ∈ squareSpan i := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨a * x, a * y, by ring⟩

/-- The values `x ^ 2 + i m ^ 2 y ^ 2` are values of `x ^ 2 + i y ^ 2`. -/
theorem squareSpan_mul_sq_le (i m : O) : squareSpan (i * m ^ 2) ≤ squareSpan i := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨x, m * y, by ring⟩

/-- The products of `m ^ 2` with the values `x ^ 2 + i y ^ 2` are values of `x ^ 2 + i m ^ 2 y ^ 2`. -/
theorem sq_mul_mem_squareSpan_mul_sq {i z : O} (hz : z ∈ squareSpan i) (m : O) :
    m ^ 2 * z ∈ squareSpan (i * m ^ 2) := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨m * x, y, by ring⟩

/-- The matrices `N` with the rows `(t, p)` and `(q, t)` such that `m` divides `t`, the entry `p` has the form
`x ^ 2 + i m ^ 2 y ^ 2`, and the entry `q` has the form `m ^ 2 (x ^ 2 + i y ^ 2)`. In characteristic two they form an
additive group. -/
def jetMatrices (m i : O) : AddSubgroup (Matrix (Fin 2) (Fin 2) O) where
  carrier := {N | m ∣ N 0 0 ∧ N 1 1 = N 0 0 ∧ N 0 1 ∈ squareSpan (i * m ^ 2) ∧ ∃ z ∈ squareSpan i, N 1 0 = m ^ 2 * z}
  add_mem' := by
    rintro N N' ⟨h1, h2, h3, z, hz, h4⟩ ⟨h1', h2', h3', z', hz', h4'⟩
    exact ⟨dvd_add h1 h1', congrArg₂ (· + ·) h2 h2', add_mem h3 h3', z + z', add_mem hz hz', by
      rw [Matrix.add_apply, h4, h4', mul_add]⟩
  zero_mem' := ⟨dvd_zero _, rfl, zero_mem _, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro N ⟨h1, h2, h3, z, hz, h4⟩
    exact ⟨h1.neg_right, congrArg Neg.neg h2, neg_mem h3, -z, neg_mem hz, by rw [Matrix.neg_apply, h4, mul_neg]⟩

/-- In characteristic two, the diagonal entries of the matrix `N` in `(1 + ε N) g` are equal. -/
theorem epsPart_one_one (M : SpecialLinearGroup (Fin 2) O[ε]) : epsPart M 1 1 = epsPart M 0 0 := by
  have h := trace_epsPart M
  rw [Matrix.trace_fin_two, add_comm] at h
  rw [← CharTwo.neg_eq (epsPart M 0 0), eq_neg_iff_add_eq_zero, h]

/-- The additive group `jetMatrices m i` is stable under conjugation by the matrices `g` in `borelJets m k₀`. -/
theorem conj_mem_jetMatrices {m i : O} {k₀ : ℕ} {g : SpecialLinearGroup (Fin 2) O} (hg : g ∈ borelJets m k₀)
    {N : Matrix (Fin 2) (Fin 2) O} (hN : N ∈ jetMatrices m i) : g.1 * N * g⁻¹.1 ∈ jetMatrices m i := by
  obtain ⟨⟨c, hc⟩, -⟩ := hg
  obtain ⟨h1, h2, h3, z, hz, h4⟩ := hN
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have h00 : (g.1 * N * g⁻¹.1) 0 0 = N 0 0 + g 0 1 * g 1 1 * N 1 0 - g 0 0 * g 1 0 * N 0 1 := by
    simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, h2]
    linear_combination N 0 0 * hdet
  have h01 : (g.1 * N * g⁻¹.1) 0 1 = g 0 0 ^ 2 * N 0 1 - g 0 1 ^ 2 * N 1 0 := by
    simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, h2]
    ring
  have h10 : (g.1 * N * g⁻¹.1) 1 0 = m ^ 2 * (g 1 1 ^ 2 * z - c ^ 2 * N 0 1) := by
    simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, h2, h4, hc]
    ring
  have h11 : (g.1 * N * g⁻¹.1) 1 1 = (g.1 * N * g⁻¹.1) 0 0 := by
    rw [h00]
    simp [Matrix.mul_apply, SpecialLinearGroup.SL2_inv_expl, h2]
    linear_combination N 0 0 * hdet + (g 0 0 * g 1 0 * N 0 1 - g 0 1 * g 1 1 * N 1 0) * CharTwo.two_eq_zero (R := O)
  refine ⟨?_, h11, ?_, _, sub_mem (sq_mul_mem_squareSpan hz _) (sq_mul_mem_squareSpan (squareSpan_mul_sq_le i m h3) c),
    h10⟩
  · rw [h00, h4, hc]
    exact dvd_sub (dvd_add h1 ⟨g 0 1 * g 1 1 * (m * z), by ring⟩) ⟨g 0 0 * c * N 0 1, by ring⟩
  · rw [h01, h4]
    exact sub_mem (sq_mul_mem_squareSpan h3 _)
      (sq_mul_mem_squareSpan (sq_mul_mem_squareSpan_mul_sq hz m) _)

/-- The group of the matrices `(1 + ε N) g` over the dual numbers `O[ε]`, where `g` in `SL₂(O)` satisfies the
congruences `g₂₁ = 0` and `g₁₁ ^ k₀ = 1` modulo `m`, and `N` is a matrix with the rows `(t, p)` and `(q, t)` such that
`t ∈ m O`, `p ∈ O² + i m² O²` and `q ∈ m² (O² + i O²)`. Here `O` is a ring of characteristic two, and `O²` is the set of
its squares. For `k₀ = 0` there is no condition on `g₁₁`. -/
def squareJetGroup (m i : O) (k₀ : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) O[ε]) :=
  jetSubgroup (borelJets m k₀) (jetMatrices m i) fun _ hg _ hN ↦ conj_mem_jetMatrices hg hN

/-- The elements of the group `squareJetGroup m i k₀`, in terms of the entries of `N` and `g`. The matrix `(1 + ε N) g`
is `TauCeti.firstOrderMatrix g N`. -/
theorem mem_squareJetGroup_iff {m i : O} {k₀ : ℕ} {M : SpecialLinearGroup (Fin 2) O[ε]} : M ∈ squareJetGroup m i k₀ ↔
    ∃ (t p q : O) (g : SpecialLinearGroup (Fin 2) O),
      (M : GL (Fin 2) O[ε]) = TauCeti.firstOrderMatrix (g : GL (Fin 2) O) !![t, p; q, t] ∧ m ∣ g 1 0 ∧
        m ∣ g 0 0 ^ k₀ - 1 ∧ m ∣ t ∧ p ∈ squareSpan (i * m ^ 2) ∧ ∃ z ∈ squareSpan i, q = m ^ 2 * z := by
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ ↦ ⟨epsPart M 0 0, epsPart M 0 1, epsPart M 1 0, constPart M, ?_, h1, h2, h3,
    h5, h6⟩, ?_⟩
  · refine coe_eq_firstOrderMatrix_iff.mpr ⟨?_, rfl⟩
    rw [Matrix.eta_fin_two (epsPart M), h4]
    simp
  · rintro ⟨t, p, q, g, hM, h1, h2, h3, h4, h5⟩
    obtain ⟨hN, rfl⟩ := coe_eq_firstOrderMatrix_iff.mp hM
    exact ⟨⟨h1, h2⟩, by rw [hN]; exact ⟨h3, rfl, h4, h5⟩⟩

/-- If `i = j ^ 2 + c u ^ 2` with a unit `u`, the quadratic forms `x ^ 2 + i y ^ 2` and `x ^ 2 + c y ^ 2` have the same
values. -/
theorem squareSpan_eq_of_eq_sq_add {i j c u : O} (hu : IsUnit u) (h : i = j ^ 2 + c * u ^ 2) :
    squareSpan i = squareSpan c := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  ext z
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x + j * y, u * y, by rw [CharTwo.add_sq, h]; ring⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨x + j * (v * y), v * y, ?_⟩
    rw [CharTwo.add_sq, h]
    linear_combination (-c * y ^ 2 * (u * v + 1)) * hv - (j * (v * y)) ^ 2 * CharTwo.two_eq_zero (R := O)

/-- If every element has the form `x ^ 2 + s y ^ 2`, then the multiples of `s ^ (2 n)` have the form
`x ^ 2 + s ^ (2 n + 1) y ^ 2`. -/
theorem pow_mul_mem_squareSpan {s : O} (hs : squareSpan s = ⊤) (n : ℕ) (f : O) :
    s ^ (2 * n) * f ∈ squareSpan (s ^ (2 * n + 1)) := by
  obtain ⟨x, y, rfl⟩ : f ∈ squareSpan s := hs ▸ AddSubgroup.mem_top f
  exact ⟨s ^ n * x, y, by ring⟩

/-- Let `s` be an element such that every element of `O` has the form `x ^ 2 + s y ^ 2`, and let
`i = j ^ 2 + s ^ (2 e + 1) u ^ 2` with a unit `u`. Then the group `squareJetGroup (s ^ r) i k₀` contains all matrices of
determinant one that are congruent to the identity matrix modulo `s ^ (2 e + 2 r)`. So it is the preimage of its image
modulo this power, by `Subgroup.comap_map_eq_self`. The ring `O` may be a ring of power series in `s` over a perfect
ring, or more generally a ring that is étale over a line with the coordinate `s` over a perfect ring. -/
theorem ker_reduction_le_squareJetGroup {s i j u : O} (hs : squareSpan s = ⊤) (hu : IsUnit u) {e : ℕ}
    (hi : i = j ^ 2 + s ^ (2 * e + 1) * u ^ 2) (r k₀ : ℕ) :
    (reduction (Ideal.span {s ^ (2 * e + 2 * r)})).ker ≤ squareJetGroup (s ^ r) i k₀ := by
  intro M hM
  obtain ⟨hg, hN⟩ := mem_ker_reduction_iff.mp hM
  simp only [Ideal.mem_span_singleton] at hg hN
  have h1 : s ^ r ∣ s ^ (2 * e + 2 * r) := pow_dvd_pow s (by omega)
  refine ⟨⟨by simpa using h1.trans (hg 1 0), ?_⟩, h1.trans (hN 0 0), epsPart_one_one M, ?_, ?_⟩
  · have := h1.trans (hg 0 0)
    rw [Matrix.one_apply_eq] at this
    simpa using this.trans (sub_dvd_pow_sub_pow (constPart M 0 0) 1 k₀)
  · obtain ⟨f, hf⟩ := hN 0 1
    have h2 : i * (s ^ r) ^ 2 = (j * s ^ r) ^ 2 + s ^ (2 * (e + r) + 1) * u ^ 2 := by rw [hi]; ring
    rw [squareSpan_eq_of_eq_sq_add hu h2, hf, ← mul_add]
    exact pow_mul_mem_squareSpan hs _ f
  · obtain ⟨f, hf⟩ := hN 1 0
    exact ⟨s ^ (2 * e) * f, squareSpan_eq_of_eq_sq_add hu hi ▸ pow_mul_mem_squareSpan hs e f, by rw [hf]; ring⟩

end CharTwo

section PowerSeries

open PowerSeries

variable {k : Type*} [CommRing k] [CharP k 2]

/-- The coefficients of even degree of a square in characteristic two. -/
theorem coeff_two_mul_sq (f : k⟦X⟧) (n : ℕ) : coeff (2 * n) (f ^ 2) = coeff n f ^ 2 := by
  rw [← map_frobenius_expand 2 two_ne_zero, coeff_map, coeff_expand_mul, frobenius_def]

/-- The coefficients of odd degree of a square in characteristic two are zero. -/
theorem coeff_two_mul_add_one_sq (f : k⟦X⟧) (n : ℕ) : coeff (2 * n + 1) (f ^ 2) = 0 := by
  rw [← map_frobenius_expand 2 two_ne_zero, coeff_map, coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]

/-- The coefficients of even degree of `x ^ 2 + X y ^ 2` in characteristic two are the squares of the coefficients of
`x`. -/
theorem coeff_two_mul_sq_add (x y : k⟦X⟧) (n : ℕ) : coeff (2 * n) (x ^ 2 + X * y ^ 2) = coeff n x ^ 2 := by
  rw [map_add, coeff_two_mul_sq]
  obtain _ | n := n
  · simp
  · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, coeff_succ_X_mul, coeff_two_mul_add_one_sq, add_zero]

/-- The coefficients of odd degree of `x ^ 2 + X y ^ 2` in characteristic two are the squares of the coefficients of
`y`. -/
theorem coeff_two_mul_add_one_sq_add (x y : k⟦X⟧) (n : ℕ) :
    coeff (2 * n + 1) (x ^ 2 + X * y ^ 2) = coeff n y ^ 2 := by
  rw [map_add, coeff_two_mul_add_one_sq, coeff_succ_X_mul, coeff_two_mul_sq, zero_add]

section Perfect

variable [PerfectRing k 2]

/-- Over a perfect ring of characteristic two, every power series has the form `x ^ 2 + X y ^ 2`. -/
theorem squareSpan_X : squareSpan (X : k⟦X⟧) = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ⟨mk fun n ↦ (frobeniusEquiv k 2).symm (coeff (2 * n) f),
    mk fun n ↦ (frobeniusEquiv k 2).symm (coeff (2 * n + 1) f), ?_⟩
  ext n
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [coeff_two_mul_sq_add, coeff_mk, frobeniusEquiv_symm_pow_p]
  · rw [coeff_two_mul_add_one_sq_add, coeff_mk, frobeniusEquiv_symm_pow_p]

/-- Over a perfect ring of characteristic two, a power series has the form `x ^ 2 + X ^ (2 n + 1) y ^ 2` if and only if
its `n` coefficients of the odd degrees below `2 n` are zero. -/
theorem mem_squareSpan_X_pow_iff {f : k⟦X⟧} {n : ℕ} :
    f ∈ squareSpan (X ^ (2 * n + 1)) ↔ ∀ l < n, coeff (2 * l + 1) f = 0 := by
  constructor
  · rintro ⟨x, y, rfl⟩ l hl
    rw [show x ^ 2 + X ^ (2 * n + 1) * y ^ 2 = x ^ 2 + X * (X ^ n * y) ^ 2 by ring, coeff_two_mul_add_one_sq_add,
      coeff_X_pow_mul', ite_eq_right (by omega), zero_pow two_ne_zero]
  · intro h
    obtain ⟨x, y, rfl⟩ : f ∈ squareSpan X := squareSpan_X (k := k) ▸ AddSubgroup.mem_top f
    obtain ⟨z, rfl⟩ : X ^ n ∣ y := X_pow_dvd_iff.mpr fun l hl ↦ by
      have := h l hl
      rw [coeff_two_mul_add_one_sq_add] at this
      exact (frobeniusEquiv k 2).injective (by simpa [frobenius_def] using this)
    exact ⟨x, z, by ring⟩

/-- Over a perfect ring of characteristic two, a power series is the product of `X ^ (2 r)` and a series of the form
`x ^ 2 + X ^ (2 e + 1) y ^ 2` if and only if its coefficients of the even degrees below `2 r` and of the odd degrees
below `2 e + 2 r` are zero. -/
theorem exists_mem_squareSpan_X_pow_iff {f : k⟦X⟧} {e r : ℕ} :
    (∃ z ∈ squareSpan (X ^ (2 * e + 1)), f = (X ^ r) ^ 2 * z) ↔
      (∀ l < r, coeff (2 * l) f = 0) ∧ ∀ l < e + r, coeff (2 * l + 1) f = 0 := by
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    have h : (X ^ r) ^ 2 * (x ^ 2 + X ^ (2 * e + 1) * y ^ 2) = (X ^ r * x) ^ 2 + X * (X ^ (e + r) * y) ^ 2 := by ring
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rw [h, coeff_two_mul_sq_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_pow two_ne_zero]
    · rw [h, coeff_two_mul_add_one_sq_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_pow two_ne_zero]
  · rintro ⟨h0, h1⟩
    obtain ⟨x, y, rfl⟩ := mem_squareSpan_X_pow_iff.mpr h1
    obtain ⟨z, rfl⟩ : X ^ r ∣ x := X_pow_dvd_iff.mpr fun l hl ↦ by
      have := h0 l hl
      rw [show x ^ 2 + X ^ (2 * (e + r) + 1) * y ^ 2 = x ^ 2 + X * (X ^ (e + r) * y) ^ 2 by ring,
        coeff_two_mul_sq_add] at this
      exact (frobeniusEquiv k 2).injective (by simpa [frobenius_def] using this)
    exact ⟨z ^ 2 + X ^ (2 * e + 1) * y ^ 2, ⟨z, y, rfl⟩, by ring⟩

end Perfect

section Field

variable {k : Type*} [Field k] [CharP k 2] [PerfectRing k 2] {i : k⟦X⟧}

omit [PerfectRing k 2] in
/-- The derivative of `x ^ 2 + X y ^ 2` in characteristic two. -/
private theorem derivative_sq_add (x y : k⟦X⟧) : d⁄dX (x ^ 2 + X * y ^ 2) = y ^ 2 := by
  simp [derivative_pow_char 2]

/-- The order of the derivative of a power series over a perfect field of characteristic two is even or infinite. -/
theorem even_order_derivative (i : k⟦X⟧) : Even (d⁄dX i).order := by
  obtain ⟨x, y, rfl⟩ : i ∈ squareSpan X := squareSpan_X (k := k) ▸ AddSubgroup.mem_top i
  rw [derivative_sq_add, order_pow, two_nsmul]
  exact ⟨_, rfl⟩

omit [PerfectRing k 2] in
/-- If the derivative of the power series `i` over a field of characteristic two is not zero, then `x` and `y` are
determined by the value `x ^ 2 + i y ^ 2`. -/
theorem sq_add_mul_sq_injective (hi : d⁄dX i ≠ 0) :
    Function.Injective fun v : k⟦X⟧ × k⟦X⟧ ↦ v.1 ^ 2 + i * v.2 ^ 2 := by
  rintro ⟨x, y⟩ ⟨z, w⟩ (h : x ^ 2 + i * y ^ 2 = z ^ 2 + i * w ^ 2)
  have h1 : y ^ 2 * d⁄dX i = w ^ 2 * d⁄dX i := by
    simpa [derivative_pow_char 2] using congrArg (d⁄dX ·) h
  obtain rfl : y = w := CharTwo.sq_injective (mul_right_cancel₀ hi h1)
  exact Prod.ext (CharTwo.sq_injective (add_right_cancel h)) rfl

/-- Let the derivative of the power series `i` over a perfect field of characteristic two have the order `2 e`. Then
`i = j ^ 2 + X ^ (2 e + 1) u ^ 2` with a unit `u`. -/
theorem exists_eq_sq_add_X_pow_mul_sq {e : ℕ} (hi : (d⁄dX i).order = (2 * e : ℕ)) :
    ∃ j u : k⟦X⟧, IsUnit u ∧ i = j ^ 2 + X ^ (2 * e + 1) * u ^ 2 := by
  obtain ⟨x, y, rfl⟩ : i ∈ squareSpan X := squareSpan_X (k := k) ▸ AddSubgroup.mem_top i
  rw [derivative_sq_add, order_pow] at hi
  have hy : y.order = e := by
    rw [two_nsmul] at hi
    cases h : y.order with
    | top => rw [h, top_add] at hi; exact (ENat.natCast_ne_top _ hi.symm).elim
    | coe n => rw [h, ← Nat.cast_add, Nat.cast_inj] at hi; rw [show n = e by omega]
  obtain ⟨h1, h2⟩ := order_eq_nat.mp hy
  obtain ⟨u, rfl⟩ := X_pow_dvd_iff.mpr h2
  refine ⟨x, u, isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_), by ring⟩
  simpa [coeff_X_pow_mul'] using h1

/-- Let the derivative of the power series `i` have the order `2 e`. The matrix `(1 + ε N) g` belongs to the group
`squareJetGroup (X ^ r) i k₀` if and only if `g` satisfies the two congruences modulo `X ^ r`, the diagonal entry of
`N` is divisible by `X ^ r`, the upper right entry has no coefficients in the odd degrees below `2 e + 2 r`, and the
lower left entry has no coefficients in the even degrees below `2 r` and in the odd degrees below `2 e + 2 r`. -/
theorem mem_squareJetGroup_X_pow_iff {e : ℕ} (hi : (d⁄dX i).order = (2 * e : ℕ)) {r k₀ : ℕ}
    {M : SpecialLinearGroup (Fin 2) k⟦X⟧[ε]} : M ∈ squareJetGroup (X ^ r) i k₀ ↔
      constPart M ∈ borelJets (X ^ r) k₀ ∧ X ^ r ∣ epsPart M 0 0 ∧
        (∀ l < e + r, coeff (2 * l + 1) (epsPart M 0 1) = 0) ∧ (∀ l < r, coeff (2 * l) (epsPart M 1 0) = 0) ∧
        ∀ l < e + r, coeff (2 * l + 1) (epsPart M 1 0) = 0 := by
  obtain ⟨j, u, hu, h⟩ := exists_eq_sq_add_X_pow_mul_sq hi
  have h1 : i * (X ^ r) ^ 2 = (j * X ^ r) ^ 2 + X ^ (2 * (e + r) + 1) * u ^ 2 := by rw [h]; ring
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [squareSpan_eq_of_eq_sq_add hu h1, squareSpan_eq_of_eq_sq_add hu h, mem_squareSpan_X_pow_iff,
    exists_mem_squareSpan_X_pow_iff]
  exact and_iff_right (epsPart_one_one M)

/-- Let the derivative of the power series `i` have the order `2 e`. The group `squareJetGroup (X ^ r) i k₀` contains
the matrices of determinant one that are congruent to the identity matrix modulo `X ^ n` if and only if `n` is at least
`2 e + 2 r`. So the group is determined modulo `X ^ (2 e + 2 r)`, and no smaller power is sufficient. -/
theorem ker_reduction_le_squareJetGroup_iff {e : ℕ} (hi : (d⁄dX i).order = (2 * e : ℕ)) (r k₀ n : ℕ) :
    (reduction (Ideal.span {X ^ n})).ker ≤ squareJetGroup (X ^ r) i k₀ ↔ 2 * e + 2 * r ≤ n := by
  refine ⟨fun h ↦ not_lt.mp fun hn ↦ ?_, fun hn ↦ ?_⟩
  · let N : Matrix (Fin 2) (Fin 2) k⟦X⟧ := !![0, X ^ (2 * (e + r - 1) + 1); 0, 0]
    have hN : N.trace = 0 := by simp [N]
    have h1 : ofParts N hN 1 ∈ (reduction (Ideal.span {(X : k⟦X⟧) ^ n})).ker := by
      refine mem_ker_reduction_iff.mpr ⟨fun a b ↦ by simp, fun a b ↦ ?_⟩
      have : (X : k⟦X⟧) ^ (2 * (e + r - 1) + 1) ∈ Ideal.span {X ^ n} :=
        Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by omega))
      fin_cases a <;> fin_cases b <;> simp [N, this]
    have h2 := ((mem_squareJetGroup_X_pow_iff hi).mp (h h1)).2.2.1 (e + r - 1) (by omega)
    simp [N, coeff_X_pow] at h2
  · obtain ⟨j, u, hu, h⟩ := exists_eq_sq_add_X_pow_mul_sq hi
    refine le_trans (fun M hM ↦ ?_) (ker_reduction_le_squareJetGroup squareSpan_X hu h r k₀)
    have h1 : Ideal.span {X ^ n} ≤ Ideal.span {(X : k⟦X⟧) ^ (2 * e + 2 * r)} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hn)
    obtain ⟨hg, hN⟩ := mem_ker_reduction_iff.mp hM
    exact mem_ker_reduction_iff.mpr ⟨fun a b ↦ h1 (hg a b), fun a b ↦ h1 (hN a b)⟩

end Field

end PowerSeries

end SquareJet

end Functoriality
