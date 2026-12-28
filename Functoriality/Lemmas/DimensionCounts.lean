/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Counting dimensions in representation theory

The proof compares the growth of dimensions of invariants with explicit rates. The statements here are the elementary
parts of these comparisons: traces on invariants, one number attached to a representation, Jordan blocks of tensor
powers and two estimates.
-/

@[expose] public section

open Filter Finset

namespace Functoriality

/-! ### Traces on invariants -/

/-- Let `V` be a representation of a finite group whose character vanishes away from the identity, `H` a subgroup and
`z` an element that normalizes `H`. The trace of `z` on the invariants of `H` is `dim V / |H|` if `z ∈ H`, and zero
otherwise. Used for Theorem 14.10. -/
theorem trace_restrict_invariants {K Z V : Type*} [Field K] [CharZero K] [Group Z] [Finite Z] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K Z V) (hρ : ∀ g ≠ 1, LinearMap.trace K V (ρ g) = 0)
    (H : Subgroup Z) (z : Z) (hz : z ∈ Subgroup.normalizer (H : Set Z))
    (hmap : ∀ v ∈ Representation.invariants (ρ.comp H.subtype), ρ z v ∈ Representation.invariants (ρ.comp H.subtype))
    [Decidable (z ∈ H)] :
    LinearMap.trace K _ ((ρ z).restrict hmap) = if z ∈ H then (Module.finrank K V : K) / Nat.card H else 0 := by
  sorry

/-- For a semisimple representation `V` let `e(V) = dim End(V)^Γ - 1`. Then `e(V ⊕ 1) - e(V) - 1 = 2 dim V^Γ`, so this
number vanishes exactly when `V` has no invariants. Used for Theorem 19.9. -/
theorem finrank_intertwiningMap_prod_trivial {K Γ V : Type*} [Field K] [CharZero K] [Group Γ] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K Γ V) [ρ.IsSemisimpleRepresentation] :
    Module.finrank K ((ρ.prod (Representation.trivial K Γ K)).IntertwiningMap (ρ.prod (Representation.trivial K Γ K))) =
      Module.finrank K (ρ.IntertwiningMap ρ) + 2 * Module.finrank K ρ.invariants + 1 := by
  sorry

/-! ### Tensor powers of a Jordan block -/

/-- The `n`-th tensor power of the unipotent Jordan block of size two, as a matrix. -/
def jordanPower (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  .of fun a b ↦ ∏ i, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) (a i) (b i)

/-- The `n`-th tensor power of the unipotent Jordan block of size two has `n.choose (n / 2)` Jordan blocks. Used for
Theorem 43.12. -/
theorem rank_jordanPower_sub_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (jordanPower K n - 1).rank + n.choose (n / 2) = 2 ^ n := by
  sorry

/-- The largest Jordan block of the `n`-th tensor power of the unipotent Jordan block of size two has size `n + 1`, and
it occurs once. Used for Theorem 43.12. -/
theorem rank_jordanPower_sub_one_pow (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((jordanPower K n - 1) ^ n).rank = 1 ∧ (jordanPower K n - 1) ^ (n + 1) = 0 := by
  sorry

/-! ### Two estimates -/

/-- If a sequence `b` of nonnegative numbers satisfies `r (a + c)ⁿ ≤ ∑ j ≤ n, C(n, j) aⁿ⁻ʲ bⱼ` for infinitely many `n`,
then its exponential growth rate is at least `c`. Used for Theorem 25.10 with `a = 5` and `c = 243`. -/
theorem frequently_pow_lt_of_binomial {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 < r) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (h : ∃ᶠ n in atTop, r * (a + c) ^ n ≤ ∑ j ∈ range (n + 1), n.choose j * a ^ (n - j) * b j) {B : ℝ} (hB : B < c) :
    ∃ᶠ j in atTop, B ^ j < b j := by
  have _ := hc -- not needed
  rcases lt_or_ge B 0 with hB₀ | hB₀
  · -- the odd powers of `B` are negative
    exact frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, (Odd.pow_neg ⟨N, rfl⟩ hB₀).trans_le (hb _)⟩
  by_contra hcon
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hcon)
  -- so `b j ≤ M * D ^ j` for all `j`, with `D` between `B` and `c`
  obtain ⟨D, hBD, hDc⟩ := exists_between hB
  have hD : 0 < D := hB₀.trans_lt hBD
  let M := 1 + ∑ j ∈ range N, b j / D ^ j
  have hsum : ∀ j ∈ range N, 0 ≤ b j / D ^ j := fun j _ ↦ div_nonneg (hb j) (by positivity)
  have hbM (j : ℕ) : b j ≤ M * D ^ j := by
    rcases lt_or_ge j N with hj | hj
    · rw [← div_le_iff₀ (by positivity)]
      exact (single_le_sum hsum (mem_range.2 hj)).trans (le_add_of_nonneg_left zero_le_one)
    · calc b j ≤ B ^ j := not_lt.1 (hN j hj)
        _ ≤ D ^ j := pow_le_pow_left₀ hB₀ hBD.le j
        _ ≤ M * D ^ j := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sum_nonneg hsum))
  have hle (n : ℕ) : ∑ j ∈ range (n + 1), n.choose j * a ^ (n - j) * b j ≤ M * (a + D) ^ n := by
    rw [add_comm a, add_pow, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    calc n.choose j * a ^ (n - j) * b j ≤ n.choose j * a ^ (n - j) * (M * D ^ j) := by gcongr; exact hbM j
      _ = M * (D ^ j * a ^ (n - j) * n.choose j) := by ring
  -- but the powers of `(a + c) / (a + D)` are unbounded
  have hlt : 1 < (a + c) / (a + D) := (one_lt_div (by positivity)).2 (by linarith)
  obtain ⟨n, hn, hn'⟩ :=
    (h.and_eventually ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop (M / r))).exists
  rw [div_pow, div_lt_div_iff₀ hr (by positivity)] at hn'
  linarith [hle n, mul_comm r ((a + c) ^ n)]

/-- The numbers `(27 m)! / (27ᵐ m!)` grow faster than any geometric sequence. Used for Theorem 22.3. -/
theorem exists_pow_lt_factorial_div (C : ℝ) :
    ∃ m : ℕ, C ^ (27 * m) < ((27 * m).factorial : ℝ) / (27 ^ m * m.factorial) := by
  -- `(27 m)! / m!` is a product of `26 m` factors that are larger than `m`
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| ^ 27 * 27)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (not_lt.2 (by push_cast; positivity))
  have h₁ : (m.factorial : ℝ) * (m + 1 : ℝ) ^ (26 * m) ≤ (27 * m).factorial := by
    rw [show 27 * m = m + 26 * m by ring]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := m) (n := 26 * m)
  have h₂ : |C| ^ (27 * m) * 27 ^ m < (m + 1 : ℝ) ^ (26 * m) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    refine pow_lt_pow_left₀ (hm.trans_le ?_) (by positivity) hm0
    exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by simp) (by norm_num))
  refine ⟨m, (lt_div_iff₀ (by positivity)).2 ?_⟩
  calc C ^ (27 * m) * (27 ^ m * m.factorial)
      ≤ |C| ^ (27 * m) * (27 ^ m * m.factorial) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_pow C _).le) (by positivity)
    _ = m.factorial * (|C| ^ (27 * m) * 27 ^ m) := by ring
    _ < m.factorial * (m + 1 : ℝ) ^ (26 * m) := by gcongr
    _ ≤ (27 * m).factorial := h₁

end Functoriality
