/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DualNumberLattices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Chains of lattices over dual numbers

Let `k` be a field, let `K` be the field of Laurent series over `k` in the variable `s`, and let `O'` and `K'` be the
rings of dual numbers over the power series ring and over `K`. For elements `t`, `b` and `c` of `K`, let `Z` be the
matrix of trace zero with the rows `(t, b)` and `(c, -t)`. We construct a short chain of lattices from `(O')²` to
`(1 + ε Z) (O')²`, where each step is an edge of the graph `dualNumberStepGraph k`. The length of the chain only depends
on the pole orders of some elements of `K`.

## Main definitions

* `oneAddEps t b c`: the matrix `1 + ε Z` in `SL₂(K')`.
* `dualNumberStepLength t b c`: with the largest pole order `n` of `t`, `b` and `c`, the largest pole order `h` of `b`
  and `c`, and the pole order `d` of `t² + b c`, this is `n` for `n ≤ 1`, it is `max n d` for `n ≥ 2` and `h = n`, and
  it is `3 n - h` for `n ≥ 2` and `h < n`.

## Main statements

* `edist_mk_oneAddEps_le`: the distance between `(O')²` and `(1 + ε Z) (O')²` is at most `dualNumberStepLength t b c`.

If `k` has characteristic two, then this is an equality, see `Functoriality.Lemmas.DualNumberDistance`.

## Proof

The distance between `(O')²` and `g (O')²` is a length function on the group `SL₂(K')`: it is subadditive and invariant
under inversion, and it vanishes on `SL₂(O')`. The diagonal matrix with the entries `s ^ q` and `s ^ (-q)` has length at
most `q`. If `x` has pole order at most `p`, then `1 + ε x E₁₂` has length at most `p`, by induction: the conjugation
with the diagonal matrix for `q = 1` replaces `x` by `s² x`. The same is true for `1 + ε x E₂₁`.

* If `b` has the largest pole order `n` of the three entries, then `Z` is conjugate over the power series ring to the
  matrix with the rows `(0, b)` and `((t² + b c) / b, 0)`. So the length is at most `n + (d - n)` for `d ≥ n`, and at
  most `n` for `d ≤ n`.
* If `t` has pole order `n` and `b` has pole order `h < n` and `c` has at most this pole order, let `r` be the remainder
  of `h` modulo two, let `p = n - r` and `2 q = 2 n - h - r`. Then `Z = A₁ (x₁ E₁₂) A₁⁻¹ + A₂ (x₂ E₂₁) A₂⁻¹`, where `x₁`
  and `x₂` have pole order at most `r`, where `A₁` and `A₂` have length at most `q`, and where `A₁⁻¹ A₂` is the diagonal
  matrix with the entries `s ^ p` and `s ^ (-p)`. So the length is at most `q + r + p + r + q = 3 n - h`.

These results are used for Theorem 39.14.
-/

@[expose] public section

open Matrix TauCeti
open scoped DualNumber LaurentSeries MatrixGroups PowerSeries

namespace Functoriality

/-! ### Infinitesimal matrices -/

section Infinitesimal

variable {R : Type*} [CommRing R]

/-- The matrix `1 + ε Z` with entries in the dual numbers over `R`, where `Z` is the matrix of trace zero with the rows
`(t, b)` and `(c, -t)`. Its determinant is one. -/
def oneAddEps (t b c : R) : SL(2, R[ε]) :=
  ⟨!![1 + .inr t, .inr b; .inr c, 1 - .inr t], by
    rw [det_fin_two_of]
    ext <;> simp⟩

/-- The entries of the matrix `1 + ε Z`. -/
theorem coe_oneAddEps (t b c : R) :
    (oneAddEps t b c : Matrix (Fin 2) (Fin 2) R[ε]) = !![1 + .inr t, .inr b; .inr c, 1 - .inr t] :=
  rfl

/-- The matrices `1 + ε Z` are multiplied by adding the matrices `Z`. -/
theorem oneAddEps_mul_oneAddEps (t b c t' b' c' : R) :
    oneAddEps t b c * oneAddEps t' b' c' = oneAddEps (t + t') (b + b') (c + c') := by
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, coe_oneAddEps, coe_oneAddEps, coe_oneAddEps, mul_fin_two]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The matrices over `R` as matrices over the dual numbers. -/
private def constMap : SL(2, R) →* SL(2, R[ε]) :=
  SpecialLinearGroup.map (TrivSqZeroExt.inlHom R R)

/-- The entries of a matrix over `R` as a matrix over the dual numbers. -/
private theorem coe_constMap (A : SL(2, R)) : (constMap A : Matrix (Fin 2) (Fin 2) R[ε]) =
    !![.inl (A 0 0), .inl (A 0 1); .inl (A 1 0), .inl (A 1 1)] := by
  ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The conjugation of `1 + ε Z` by a matrix over `R`. -/
private theorem constMap_mul_oneAddEps (A : SL(2, R)) (t b c : R) :
    constMap A * oneAddEps t b c = oneAddEps
      (t * (A 0 0 * A 1 1 + A 0 1 * A 1 0) + A 0 1 * A 1 1 * c - A 0 0 * A 1 0 * b)
      (A 0 0 ^ 2 * b - 2 * A 0 0 * A 0 1 * t - A 0 1 ^ 2 * c)
      (A 1 1 ^ 2 * c + 2 * A 1 0 * A 1 1 * t - A 1 0 ^ 2 * b) * constMap A := by
  have h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← det_fin_two, A.det_coe]
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_oneAddEps, coe_oneAddEps, coe_constMap, mul_fin_two,
    mul_fin_two]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> grind

end Infinitesimal

/-- A decomposition of the matrix `1 + ε Z` over a field: `Z` is the sum of a multiple of the conjugate of `E₁₂` by `A₁`
and a multiple of the conjugate of `E₂₁` by `A₂`, and `A₁⁻¹ A₂` is the diagonal matrix `D`. -/
private theorem oneAddEps_eq_mul {F : Type*} [Field F] {b c x y u : F} (hb : b ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    {A₁ A₂ D : SL(2, F)} (hA₁ : (A₁ : Matrix (Fin 2) (Fin 2) F) = !![y * x⁻¹, 0; -(u * y⁻¹), x * y⁻¹])
    (hA₂ : (A₂ : Matrix (Fin 2) (Fin 2) F) = !![y, 0; -(u * x * y⁻¹), y⁻¹])
    (hD : (D : Matrix (Fin 2) (Fin 2) F) = !![x, 0; 0, x⁻¹]) {t : F} (ht : t * (b⁻¹ * x⁻¹ * (y * y)) = u) :
    oneAddEps t b c = constMap A₁ * oneAddEps 0 (b * (x * x) * (y⁻¹ * y⁻¹)) 0 * constMap D *
      oneAddEps 0 0 ((t ^ 2 + b * c) * (b⁻¹ * (y * y))) * (constMap A₂)⁻¹ := by
  have h₁ : constMap A₁ * oneAddEps 0 (b * (x * x) * (y⁻¹ * y⁻¹)) 0 =
      oneAddEps t b (-(t ^ 2 * b⁻¹)) * constMap A₁ := by
    rw [constMap_mul_oneAddEps, hA₁]
    subst ht
    congr 2 <;> simp <;> field_simp
  have h₂ : constMap A₂ * oneAddEps 0 0 ((t ^ 2 + b * c) * (b⁻¹ * (y * y))) =
      oneAddEps 0 0 ((t ^ 2 + b * c) * b⁻¹) * constMap A₂ := by
    rw [constMap_mul_oneAddEps, hA₂]
    congr 2 <;> simp
    field_simp
  have h₃ : constMap A₁ * constMap D = constMap A₂ := by
    rw [← map_mul]
    refine congrArg _ (Subtype.ext ?_)
    rw [SpecialLinearGroup.coe_mul, hA₁, hA₂, hD, mul_fin_two]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  rw [eq_mul_inv_iff_mul_eq, h₁, mul_assoc (oneAddEps _ _ _) (constMap A₁), h₃, mul_assoc, h₂, ← mul_assoc,
    oneAddEps_mul_oneAddEps, add_zero, add_zero]
  congr 2
  field_simp
  ring

/-! ### Lengths of matrices -/

section Length

variable {k : Type*} [Field k]

/-- The distance between the point of a matrix and the base point. -/
private noncomputable def len (g : SL(2, k⸨X⸩[ε])) : ℕ∞ :=
  (dualNumberStepGraph k).edist (QuotientGroup.mk 1) (QuotientGroup.mk g)

/-- The distance between two points is a length. -/
private theorem edist_mk_mk (g h : SL(2, k⸨X⸩[ε])) :
    (dualNumberStepGraph k).edist (QuotientGroup.mk g) (QuotientGroup.mk h) = len (g⁻¹ * h) := by
  have := edist_smul_dualNumberStepGraph g (QuotientGroup.mk 1) (QuotientGroup.mk (g⁻¹ * h))
  rwa [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
    mul_inv_cancel_left] at this

/-- The length is subadditive. -/
private theorem len_mul_le (g h : SL(2, k⸨X⸩[ε])) : len (g * h) ≤ len g + len h := by
  have : len h = (dualNumberStepGraph k).edist (QuotientGroup.mk g) (QuotientGroup.mk (g * h)) := by
    rw [edist_mk_mk, inv_mul_cancel_left]
  rw [this]
  exact SimpleGraph.edist_triangle

/-- A matrix and its inverse have the same length. -/
private theorem len_inv (g : SL(2, k⸨X⸩[ε])) : len g⁻¹ = len g := by
  rw [len, len, SimpleGraph.edist_comm, edist_mk_mk, edist_mk_mk]
  simp

/-- Matrices over the dual numbers of power series have length zero. -/
private theorem len_eq_zero {g : SL(2, k⸨X⸩[ε])} (hg : ∀ i j, dualNumberPoleOrder (g i j) ≤ 0) : len g = 0 := by
  rw [len, SimpleGraph.edist_eq_zero_iff, QuotientGroup.eq, inv_one, one_mul]
  exact mem_dualNumberIntegralSubgroup_iff.2 hg

/-- Matrices whose entries have pole order at most one have length at most one. -/
private theorem len_le_one {g : SL(2, k⸨X⸩[ε])} (hg : ∀ i j, dualNumberPoleOrder (g i j) ≤ 1) : len g ≤ 1 := by
  rw [len, SimpleGraph.edist_le_one_iff_adj_or_eq, dualNumberStepGraph_adj_mk_iff, inv_one, one_mul]
  tauto

/-- The multiplication with a matrix of length zero from the right does not change the length. -/
private theorem len_mul_of_right {g h : SL(2, k⸨X⸩[ε])} (hh : len h = 0) : len (g * h) = len g := by
  refine le_antisymm ((len_mul_le g h).trans (by rw [hh, add_zero])) ?_
  simpa [len_inv, hh] using len_mul_le (g * h) h⁻¹

/-- The multiplication with a matrix of length zero from the left does not change the length. -/
private theorem len_mul_of_left {g h : SL(2, k⸨X⸩[ε])} (hg : len g = 0) : len (g * h) = len h := by
  refine le_antisymm ((len_mul_le g h).trans (by rw [hg, zero_add])) ?_
  simpa [len_inv, hg] using len_mul_le g⁻¹ (g * h)

/-- One has pole order zero. -/
private theorem one_mem_lattice (m : ℕ) : (1 : k⸨X⸩) ∈ LaurentSeries.lattice k k (-m) :=
  HahnSeries.single_zero_one (Γ := ℤ) (R := k) ▸ LaurentSeries.single_mem_lattice (by omega) 1

/-- The pole orders of the entries of a matrix over Laurent series. -/
private theorem dualNumberPoleOrder_constMap_le {A : SL(2, k⸨X⸩)} {m : ℕ}
    (hA : ∀ i j, A i j ∈ LaurentSeries.lattice k k (-m)) (i j : Fin 2) : dualNumberPoleOrder (constMap A i j) ≤ m :=
  dualNumberPoleOrder_le_iff.2 ⟨hA i j, zero_mem _⟩

/-- The pole orders of the entries of the matrix `1 + ε Z`. -/
private theorem dualNumberPoleOrder_oneAddEps_le {t b c : k⸨X⸩} {m : ℕ} (ht : t ∈ LaurentSeries.lattice k k (-m))
    (hb : b ∈ LaurentSeries.lattice k k (-m)) (hc : c ∈ LaurentSeries.lattice k k (-m)) (i j : Fin 2) :
    dualNumberPoleOrder (oneAddEps t b c i j) ≤ m := by
  rw [dualNumberPoleOrder_le_iff]
  fin_cases i <;> fin_cases j <;> simp [coe_oneAddEps, one_mem_lattice, ht, hb, hc]

/-- Matrices over the power series ring have length zero. -/
private theorem len_constMap {A : SL(2, k⸨X⸩)} (hA : ∀ i j, A i j ∈ LaurentSeries.lattice k k 0) :
    len (constMap A) = 0 :=
  len_eq_zero (dualNumberPoleOrder_constMap_le (by simpa using hA))

/-- The diagonal matrix with the entries `s ^ q` and `s ^ (-q)`. -/
private noncomputable def torus (q : ℤ) : SL(2, k⸨X⸩) :=
  ⟨!![HahnSeries.single q 1, 0; 0, HahnSeries.single (-q) 1], by simp [det_fin_two_of]⟩

/-- The diagonal matrices are multiplied by adding the exponents. -/
private theorem torus_add (p q : ℤ) : (torus (p + q) : SL(2, k⸨X⸩)) = torus p * torus q := by
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, torus, torus, torus, mul_fin_two]
  simp [add_comm]

/-- The length of a diagonal matrix. -/
private theorem len_torus_le (q : ℕ) : len (constMap (torus (k := k) q)) ≤ q := by
  induction q with
  | zero =>
    refine (len_constMap fun i j ↦ ?_).le
    fin_cases i <;> fin_cases j <;> simp [torus, -HahnSeries.single_zero_one]
  | succ q ih =>
    rw [Nat.cast_succ, torus_add, map_mul, Nat.cast_succ]
    refine (len_mul_le _ _).trans (add_le_add ih (len_le_one (dualNumberPoleOrder_constMap_le fun i j ↦ ?_)))
    fin_cases i <;> fin_cases j <;> simp [torus]

/-- The length of `1 + ε Z` for a matrix `Z` with only one entry, in the upper right corner. -/
private theorem len_oneAddEps_upper_le (p : ℕ) (x : k⸨X⸩) (hx : x ∈ LaurentSeries.lattice k k (-p)) :
    len (oneAddEps 0 x 0) ≤ p := by
  induction p using Nat.twoStepInduction generalizing x with
  | zero => exact (len_eq_zero (dualNumberPoleOrder_oneAddEps_le (zero_mem _) hx (zero_mem _))).le
  | one => exact len_le_one (dualNumberPoleOrder_oneAddEps_le (zero_mem _) hx (zero_mem _))
  | more p ih _ =>
    -- conjugate by a diagonal matrix
    have h : oneAddEps 0 x 0 = (constMap (torus 1))⁻¹ * oneAddEps 0 (HahnSeries.single 2 1 * x) 0 *
        constMap (torus 1) := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq, constMap_mul_oneAddEps]
      congr 2 <;> simp [torus, HahnSeries.single_pow]
    rw [h]
    have h₁ : len (constMap (torus (k := k) 1)) ≤ 1 := by simpa using len_torus_le (k := k) 1
    have h₂ : HahnSeries.single 2 1 * x ∈ LaurentSeries.lattice k k (-p) := by
      have := LaurentSeries.mul_mem_lattice (LaurentSeries.single_mem_lattice (R := k) (le_refl 2) (1 : k)) hx
      convert this using 2
      push_cast
      ring
    refine (len_mul_le _ _).trans ((add_le_add ((len_mul_le _ _).trans
      (add_le_add ((len_inv _).trans_le h₁) (ih _ h₂))) h₁).trans_eq ?_)
    push_cast
    ring

/-- The Weyl element. -/
private noncomputable def weyl : SL(2, k⸨X⸩) :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩

/-- The conjugation by the Weyl element does not change the length. -/
private theorem len_oneAddEps_swap (t b c : k⸨X⸩) : len (oneAddEps (-t) (-c) (-b)) = len (oneAddEps t b c) := by
  have h₀ : len (constMap (weyl (k := k))) = 0 := len_constMap fun i j ↦ by
    have : (1 : k⸨X⸩) ∈ LaurentSeries.lattice k k 0 := by simpa using one_mem_lattice (k := k) 0
    fin_cases i <;> fin_cases j <;> simp [weyl, this]
  have h := constMap_mul_oneAddEps (weyl (k := k)) t b c
  rw [← len_mul_of_left (h := oneAddEps t b c) h₀, h, len_mul_of_right h₀]
  congr 2 <;> simp [weyl]

/-- The length of `1 + ε Z` for a matrix `Z` with only one entry, in the lower left corner. -/
private theorem len_oneAddEps_lower_le (p : ℕ) (x : k⸨X⸩) (hx : x ∈ LaurentSeries.lattice k k (-p)) :
    len (oneAddEps 0 0 x) ≤ p := by
  have h := len_oneAddEps_swap 0 (-x) 0
  rw [neg_zero, neg_neg] at h
  exact h ▸ len_oneAddEps_upper_le p (-x) (neg_mem hx)

/-- A Laurent series is nonzero and has the given order. -/
private def HasOrder (f : k⸨X⸩) (a : ℤ) : Prop := f ≠ 0 ∧ f.order = a

/-- The order of a product. -/
private theorem HasOrder.mul {f g : k⸨X⸩} {a b : ℤ} (hf : HasOrder f a) (hg : HasOrder g b) :
    HasOrder (f * g) (a + b) :=
  ⟨mul_ne_zero hf.1 hg.1, by rw [HahnSeries.order_mul_of_ne_zero (by simp [hf.1, hg.1]), hf.2, hg.2]⟩

/-- The order of a power of `s`. -/
private theorem hasOrder_single (a : ℤ) : HasOrder (HahnSeries.single a (1 : k)) a :=
  ⟨by simp, HahnSeries.order_single one_ne_zero⟩

/-- The order of an inverse. -/
private theorem HasOrder.inv {f : k⸨X⸩} {a : ℤ} (hf : HasOrder f a) : HasOrder f⁻¹ (-a) := by
  refine ⟨inv_ne_zero hf.1, ?_⟩
  have h := (HasOrder.mul hf ⟨inv_ne_zero hf.1, rfl⟩).2
  rw [mul_inv_cancel₀ hf.1, HahnSeries.order_one] at h
  omega

/-- The order of a negative. -/
private theorem HasOrder.neg {f : k⸨X⸩} {a : ℤ} (hf : HasOrder f a) : HasOrder (-f) a :=
  ⟨neg_ne_zero.2 hf.1, by rw [HahnSeries.order_neg, hf.2]⟩

/-- The order determines the pole order. -/
private theorem HasOrder.mem_lattice {f : k⸨X⸩} {a b : ℤ} (hf : HasOrder f a) (h : b ≤ a) :
    f ∈ LaurentSeries.lattice k k b := by
  rw [LaurentSeries.mem_lattice_iff_le_orderTop, ← HahnSeries.order_eq_orderTop_of_ne_zero hf.1, hf.2]
  exact WithTop.coe_le_coe.2 h

/-- The length of `1 + ε Z` if the entry `b` of `Z` has the largest pole order `n`: the matrix `Z` is conjugate to the
matrix with the rows `(0, b)` and `((t² + b c) / b, 0)`. -/
private theorem len_le_of_hasOrder {t b c : k⸨X⸩} {n d : ℕ} (hb : HasOrder b (-n))
    (ht : t ∈ LaurentSeries.lattice k k (-n)) (hd : t ^ 2 + b * c ∈ LaurentSeries.lattice k k (-d)) :
    len (oneAddEps t b c) ≤ max n d := by
  let A : SL(2, k⸨X⸩) := ⟨!![1, 0; t * b⁻¹, 1], by simp [det_fin_two_of]⟩
  have hA : len (constMap A) = 0 := len_constMap fun i j ↦ by
    have h₀ : (1 : k⸨X⸩) ∈ LaurentSeries.lattice k k 0 := by simpa using one_mem_lattice (k := k) 0
    have h₁ : t * b⁻¹ ∈ LaurentSeries.lattice k k 0 := by
      simpa using LaurentSeries.mul_mem_lattice ht (hb.inv.mem_lattice le_rfl)
    fin_cases i <;> fin_cases j <;> simp [A, h₀, h₁]
  have h : constMap A * oneAddEps t b c =
      oneAddEps 0 b 0 * oneAddEps 0 0 ((t ^ 2 + b * c) * b⁻¹) * constMap A := by
    have hb₀ := hb.1
    rw [constMap_mul_oneAddEps, oneAddEps_mul_oneAddEps]
    congr 2 <;> simp [A] <;> field_simp <;> ring
  rw [← len_mul_of_left hA, h, len_mul_of_right hA]
  refine (len_mul_le _ _).trans ((add_le_add (len_oneAddEps_upper_le n b (hb.mem_lattice le_rfl))
    (len_oneAddEps_lower_le (d - n) _ ?_)).trans_eq ?_)
  · exact LaurentSeries.lattice_antitone (by omega) (LaurentSeries.mul_mem_lattice hd (hb.inv.mem_lattice le_rfl))
  · rw [← Nat.cast_add]
    congr 1
    omega

/-- The length of `1 + ε Z` if the entry `t` of `Z` has pole order `n` and the pole orders of `b` and `c` are smaller.
The matrix `Z` is a sum `A₁ (x₁ E₁₂) A₁⁻¹ + A₂ (x₂ E₂₁) A₂⁻¹` with small `x₁` and `x₂`, where `A₁` and `A₂` have length
at most `q` and `A₁⁻¹ A₂` is diagonal. -/
private theorem len_le_of_hasOrder_of_lt {t b c : k⸨X⸩} {n h : ℕ} (ht : HasOrder t (-n)) (hb : HasOrder b (-h))
    (hc : c ∈ LaurentSeries.lattice k k (-h)) (hn : 2 ≤ n) (hh : h < n) :
    len (oneAddEps t b c) ≤ (3 * n - h : ℕ) := by
  obtain ⟨r, p, q, hr, hp, hq⟩ : ∃ r p q : ℕ, r ≤ 1 ∧ p + r = n ∧ 2 * q + h + r = 2 * n :=
    ⟨h % 2, n - h % 2, (2 * n - h - h % 2) / 2, by omega, by omega, by omega⟩
  -- the elements `x = s ^ p` and `y = s ^ q`, and a unit `u`
  obtain ⟨x, hx⟩ : ∃ x : k⸨X⸩, x = HahnSeries.single (p : ℤ) 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : k⸨X⸩, y = HahnSeries.single (q : ℤ) 1 := ⟨_, rfl⟩
  have hx' : HasOrder x p := hx ▸ hasOrder_single _
  have hy' : HasOrder y q := hy ▸ hasOrder_single _
  obtain ⟨u, hu⟩ : ∃ u : k⸨X⸩, u = t * (b⁻¹ * x⁻¹ * (y * y)) := ⟨_, rfl⟩
  have hu' : HasOrder u 0 := by
    have := ht.mul ((hb.inv.mul hx'.inv).mul (hy'.mul hy'))
    rw [← hu] at this
    convert this using 1
    omega
  have hx₀ := hx'.1
  have hy₀ := hy'.1
  have hu₀ := hu'.1
  have hb₀ := hb.1
  have h₀ : (1 : k⸨X⸩) ∈ LaurentSeries.lattice k k 0 := by simpa using one_mem_lattice (k := k) 0
  -- the matrices `A₁ = K₁ diag(1 / y, y) K₂` and `A₂ = diag(y, 1 / y) K₃`
  let K₁ : SL(2, k⸨X⸩) := ⟨!![y * y * x⁻¹, u⁻¹; -u, 0], by simp [det_fin_two_of, hu₀]⟩
  let K₂ : SL(2, k⸨X⸩) := ⟨!![1, -(x * u⁻¹); 0, 1], by simp [det_fin_two_of]⟩
  let K₃ : SL(2, k⸨X⸩) := ⟨!![1, 0; -(u * x), 1], by simp [det_fin_two_of]⟩
  -- the entries of these matrices are power series, except for the diagonal matrices
  have hK₁ : len (constMap K₁) = 0 := len_constMap fun i j ↦ by
    have h₁ := ((hy'.mul hy').mul hx'.inv).mem_lattice (b := 0) (by omega)
    have h₂ := hu'.inv.mem_lattice (b := 0) (by omega)
    have h₃ := hu'.neg.mem_lattice le_rfl
    fin_cases i <;> fin_cases j
    exacts [h₁, h₂, h₃, zero_mem _]
  have hK₂ : len (constMap K₂) = 0 := len_constMap fun i j ↦ by
    have h₁ := (hx'.mul hu'.inv).neg.mem_lattice (b := 0) (by omega)
    fin_cases i <;> fin_cases j
    exacts [h₀, h₁, zero_mem _, h₀]
  have hK₃ : len (constMap K₃) = 0 := len_constMap fun i j ↦ by
    have h₁ := (hu'.mul hx').neg.mem_lattice (b := 0) (by omega)
    fin_cases i <;> fin_cases j
    exacts [h₀, zero_mem _, h₁, h₀]
  have hTx : ((torus p : SL(2, k⸨X⸩)) : Matrix (Fin 2) (Fin 2) k⸨X⸩) = !![x, 0; 0, x⁻¹] := by
    rw [hx, HahnSeries.inv_single, inv_one, torus]
  have hTy : ((torus q : SL(2, k⸨X⸩)) : Matrix (Fin 2) (Fin 2) k⸨X⸩) = !![y, 0; 0, y⁻¹] := by
    rw [hy, HahnSeries.inv_single, inv_one, torus]
  have hTy' : (((torus q)⁻¹ : SL(2, k⸨X⸩)) : Matrix (Fin 2) (Fin 2) k⸨X⸩) = !![y⁻¹, 0; 0, y] := by
    rw [SpecialLinearGroup.coe_inv, hTy, adjugate_fin_two_of, neg_zero]
  have hA₁ : ((K₁ * (torus q)⁻¹ * K₂ : SL(2, k⸨X⸩)) : Matrix (Fin 2) (Fin 2) k⸨X⸩) =
      !![y * x⁻¹, 0; -(u * y⁻¹), x * y⁻¹] := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hTy', mul_fin_two, mul_fin_two]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
    all_goals field_simp
    simp
  have hA₂ : ((torus q * K₃ : SL(2, k⸨X⸩)) : Matrix (Fin 2) (Fin 2) k⸨X⸩) = !![y, 0; -(u * x * y⁻¹), y⁻¹] := by
    rw [SpecialLinearGroup.coe_mul, hTy, mul_fin_two]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  -- the lengths of the five factors
  have h₁ : len (constMap (K₁ * (torus q)⁻¹ * K₂)) ≤ q := by
    rw [map_mul, map_mul, map_inv, len_mul_of_right hK₂, len_mul_of_left hK₁, len_inv]
    exact len_torus_le q
  have h₂ : len (constMap (torus q * K₃))⁻¹ ≤ q := by
    rw [len_inv, map_mul, len_mul_of_right hK₃]
    exact len_torus_le q
  have h₃ : len (oneAddEps 0 (b * (x * x) * (y⁻¹ * y⁻¹)) 0) ≤ r :=
    len_oneAddEps_upper_le r _ (((hb.mul (hx'.mul hx')).mul (hy'.inv.mul hy'.inv)).mem_lattice (by omega))
  have h₄ : len (oneAddEps 0 0 ((t ^ 2 + b * c) * (b⁻¹ * (y * y)))) ≤ r := by
    refine len_oneAddEps_lower_le r _ ?_
    have h₅ : t ^ 2 + b * c ∈ LaurentSeries.lattice k k (-n + -n) :=
      pow_two t ▸ add_mem ((ht.mul ht).mem_lattice le_rfl)
        (LaurentSeries.lattice_antitone (by omega) (LaurentSeries.mul_mem_lattice (hb.mem_lattice le_rfl) hc))
    exact LaurentSeries.lattice_antitone (by omega)
      (LaurentSeries.mul_mem_lattice h₅ ((hb.inv.mul (hy'.mul hy')).mem_lattice le_rfl))
  rw [oneAddEps_eq_mul hb₀ hx₀ hy₀ hA₁ hA₂ hTx hu.symm]
  refine (len_mul_le _ _).trans ((add_le_add ((len_mul_le _ _).trans (add_le_add ((len_mul_le _ _).trans
    (add_le_add ((len_mul_le _ _).trans (add_le_add h₁ h₃)) (len_torus_le p))) h₄)) h₂).trans_eq ?_)
  norm_cast
  omega

/-- The number that occurs in the formula for the distance between the lattices `(O')²` and `(1 + ε Z) (O')²` over the
dual numbers, where `Z` is the matrix of trace zero with the rows `(t, b)` and `(c, -t)`. If `h` is the larger one of
the pole orders of `b` and `c`, if `n` is the maximum of `h` and the pole order of `t`, and if `d` is the pole order of
`t² + b c`, then this number is `n` for `n ≤ 1`, it is the maximum of `n` and `d` for `h = n ≥ 2`, and it is `3 n - h`
for `n ≥ 2` and `h < n`. Used for Theorem 39.14. -/
noncomputable def dualNumberStepLength (t b c : k⸨X⸩) : ℕ :=
  let h := max (poleOrder b) (poleOrder c)
  let n := max (poleOrder t) h
  if n ≤ 1 then n else if h = n then max n (poleOrder (t ^ 2 + b * c)) else 3 * n - h

/-- A Laurent series with positive pole order is nonzero and its order is the negative of the pole order. -/
private theorem hasOrder_of_poleOrder_pos {f : k⸨X⸩} (hf : 0 < poleOrder f) : HasOrder f (-poleOrder f) := by
  rw [poleOrder] at hf ⊢
  refine ⟨?_, by omega⟩
  rintro rfl
  simp at hf

/-- The upper bound for the length, if `b` has at least the pole order of `c`. -/
private theorem len_oneAddEps_le_of_le {t b c : k⸨X⸩} (hbc : poleOrder c ≤ poleOrder b) :
    len (oneAddEps t b c) ≤ dualNumberStepLength t b c := by
  simp only [dualNumberStepLength, max_eq_left hbc]
  obtain ⟨h, hh⟩ : ∃ h, poleOrder b = h := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, max (poleOrder t) h = n := ⟨_, rfl⟩
  have ht : t ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
  have hb : b ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
  have hc : c ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
  rw [hh, hn]
  split_ifs with h₁ h₂
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact (len_eq_zero (dualNumberPoleOrder_oneAddEps_le ht hb hc)).le
    · exact len_le_one (dualNumberPoleOrder_oneAddEps_le ht hb hc)
  · have hb' := hasOrder_of_poleOrder_pos (f := b) (by omega)
    rw [hh, h₂] at hb'
    exact len_le_of_hasOrder hb' ht (poleOrder_le_iff.1 le_rfl)
  · have ht' := hasOrder_of_poleOrder_pos (f := t) (by omega)
    rw [show poleOrder t = n by omega] at ht'
    have hc' : c ∈ LaurentSeries.lattice k k (-h) := poleOrder_le_iff.1 (by omega)
    rcases Nat.eq_zero_or_pos h with rfl | h₃
    · -- the entry `b` may be replaced by one
      have hb₀ : b - 1 ∈ LaurentSeries.lattice k k (-(0 : ℕ)) :=
        sub_mem (poleOrder_le_iff.1 hh.le) (one_mem_lattice 0)
      have h₄ : oneAddEps t b c = oneAddEps t 1 c * oneAddEps 0 (b - 1) 0 := by
        rw [oneAddEps_mul_oneAddEps]
        simp
      rw [h₄, len_mul_of_right (len_eq_zero (dualNumberPoleOrder_oneAddEps_le (zero_mem _) hb₀ (zero_mem _)))]
      exact len_le_of_hasOrder_of_lt ht' (by simpa using hasOrder_single (k := k) 0) hc' (by omega) (by omega)
    · have hb' := hasOrder_of_poleOrder_pos (f := b) (by omega)
      rw [hh] at hb'
      exact len_le_of_hasOrder_of_lt ht' hb' hc' (by omega) (by omega)

/-- **Upper bound for distances between lattices over dual numbers.** The distance between the lattices `(O')²` and
`(1 + ε Z) (O')²` is at most the number `dualNumberStepLength t b c`. This holds over fields of any characteristic. Used
for Theorem 39.14. -/
theorem edist_mk_oneAddEps_le (t b c : k⸨X⸩) :
    (dualNumberStepGraph k).edist (QuotientGroup.mk 1) (QuotientGroup.mk (oneAddEps t b c)) ≤
      dualNumberStepLength t b c := by
  rcases le_total (poleOrder c) (poleOrder b) with h | h
  · exact len_oneAddEps_le_of_le h
  · -- exchange `b` and `c` by the conjugation with the Weyl element
    have hneg (f : k⸨X⸩) : poleOrder (-f) = poleOrder f := by rw [poleOrder, poleOrder, HahnSeries.order_neg]
    have h₁ : dualNumberStepLength (-t) (-c) (-b) = dualNumberStepLength t b c := by
      rw [dualNumberStepLength, dualNumberStepLength]
      simp only [hneg, neg_mul_neg, neg_sq, mul_comm c b, max_comm (poleOrder c)]
    rw [← h₁]
    exact (len_oneAddEps_swap t b c).symm.trans_le (len_oneAddEps_le_of_le (by rwa [hneg, hneg]))

end Length

end Functoriality
