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
import Mathlib.LinearAlgebra.PID
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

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
  have _ := hz -- not needed
  have := Fintype.ofFinite H
  have := invertibleOfNonzero (NeZero.ne (Fintype.card H : K))
  let σ : Representation K H V := ρ.comp H.subtype
  -- on the invariants, `ρ z` agrees with `ρ z * e`, where `e` is the averaging projection onto them
  have he (v : V) : (ρ z * σ.averageMap) v ∈ σ.invariants := hmap _ (σ.averageMap_invariant v)
  have h : (ρ z).restrict hmap = (ρ z * σ.averageMap).restrict fun v _ ↦ he v :=
    LinearMap.ext fun v ↦ Subtype.ext (congrArg (ρ z) (σ.averageMap_id v v.2).symm)
  -- so the trace is the average of the character over `z H`
  rw [h, LinearMap.trace_restrict_eq_of_forall_mem _ _ he, ← mul_one (ρ z * _), ρ.trace_mul_averageMap_mul H z 1]
  simp only [mul_one]
  -- to which only `a ∈ H` with `z * a = 1` contributes
  split_ifs with hzH
  · rw [sum_eq_single ⟨z⁻¹, inv_mem hzH⟩
      (fun a _ ha ↦ hρ _ fun hza ↦ ha (Subtype.ext (eq_inv_of_mul_eq_one_right hza))) (by simp)]
    simp [div_eq_inv_mul]
  · rw [sum_eq_zero fun a _ ↦ hρ _ fun hza ↦ hzH ((mul_mem_cancel_right a.2).1 (hza ▸ one_mem H)), mul_zero]

/-- An intertwining map out of `V ⊕ 1` is an intertwining map out of `V` together with an invariant vector. -/
private theorem finrank_intertwiningMap_prod_trivial_left {K Γ V W : Type*} [Field K] [Group Γ] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K Γ V) (σ : Representation K Γ W) :
    Module.finrank K ((ρ.prod (Representation.trivial K Γ K)).IntertwiningMap σ) =
      Module.finrank K (ρ.IntertwiningMap σ) + Module.finrank K σ.invariants := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun f := (f.comp (.inl K ρ _), ⟨f (0, 1), fun g ↦ by simpa using (f.isIntertwining _ _ g (0, 1)).symm⟩)
      invFun f := ⟨f.1.toLinearMap.coprod (LinearMap.toSpanSingleton K W f.2), fun g ↦ by
        ext <;> simp [f.1.isIntertwining, f.2.2 g]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := by ext <;> simp [Prod.mk_zero_zero]
      right_inv f := by ext <;> simp }

/-- A semisimple representation has as many invariant functionals as invariant vectors. -/
private theorem finrank_intertwiningMap_trivial {K Γ V : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
    (ρ : Representation K Γ V) [ρ.IsSemisimpleRepresentation] :
    Module.finrank K (ρ.IntertwiningMap (Representation.trivial K Γ K)) = Module.finrank K ρ.invariants := by
  -- the restriction of invariant functionals to the invariants is bijective
  let r := ρ.invariants.dualRestrict ∘ₗ Representation.IntertwiningMap.toLinearMapl ρ (.trivial K Γ K)
  suffices hr : Function.Bijective r by
    rw [(LinearEquiv.ofBijective r hr).finrank_eq, Subspace.dual_finrank_eq]
  refine ⟨(injective_iff_map_eq_zero r).2 fun φ hφ ↦ ?_, fun χ ↦ ?_⟩
  · -- if `r φ = 0`, then `φ` also vanishes on an invariant complement `L` of its kernel, as `L` consists of invariants
    obtain ⟨L, hL⟩ := exists_isCompl φ.ker
    have hLinv (v : V) (hv : v ∈ L) : v ∈ ρ.invariants := fun g ↦ sub_eq_zero.1 <|
      hL.disjoint.le_bot ⟨by simp [φ.isIntertwining], L.toSubmodule.sub_mem (L.apply_mem_toSubmodule g hv) hv⟩
    have hker : ⊤ ≤ φ.ker :=
      hL.codisjoint.top_le.trans (sup_le le_rfl fun v hv ↦ LinearMap.congr_fun hφ (⟨v, hLinv v hv⟩ : ρ.invariants))
    exact DFunLike.ext _ _ fun v ↦ hker trivial
  · -- a functional on the invariants extends by means of an equivariant projection onto them
    obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection (ρ := ρ)
      ⟨ρ.invariants, fun g v hv ↦ by rwa [hv g]⟩
    exact ⟨⟨χ ∘ₗ P, fun g ↦ LinearMap.ext fun v ↦ congrArg χ (Subtype.ext ((hPρ g v).trans ((P v).2 g)))⟩,
      LinearMap.ext fun v ↦ congrArg χ (hP v)⟩

/-- For a semisimple representation `V` let `e(V) = dim End(V)^Γ - 1`. Then `e(V ⊕ 1) - e(V) - 1 = 2 dim V^Γ`, so this
number vanishes exactly when `V` has no invariants. Used for Theorem 19.9. -/
theorem finrank_intertwiningMap_prod_trivial {K Γ V : Type*} [Field K] [CharZero K] [Group Γ] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K Γ V) [ρ.IsSemisimpleRepresentation] :
    Module.finrank K ((ρ.prod (Representation.trivial K Γ K)).IntertwiningMap (ρ.prod (Representation.trivial K Γ K))) =
      Module.finrank K (ρ.IntertwiningMap ρ) + 2 * Module.finrank K ρ.invariants + 1 := by
  -- split off the trivial representation, first in the target and then in the source
  rw [← Representation.IntertwiningMap.prodEquiv.finrank_eq, Module.finrank_prod,
    finrank_intertwiningMap_prod_trivial_left, finrank_intertwiningMap_prod_trivial_left,
    finrank_intertwiningMap_trivial, Representation.invariants_eq_top (Representation.trivial K Γ K), finrank_top,
    Module.finrank_self]
  ring

/-! ### Tensor powers of a Jordan block -/

/-- The `n`-th tensor power of the unipotent Jordan block of size two, as a matrix. -/
def jordanPower (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) K :=
  .of fun a b ↦ ∏ i, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) (a i) (b i)

/-- The rank of a power of the block matrix `[[A, u], [0, A]]`, where `u` is invertible and commutes with `A`. -/
private theorem rank_fromBlocks_pow {K m : Type*} [Field K] [CharZero K] [Fintype m] [DecidableEq m]
    {A u : Matrix m m K} (hA : Commute A u) (hu : IsUnit u) (j : ℕ) :
    (Matrix.fromBlocks A u 0 A ^ (j + 1)).rank = (A ^ j).rank + (A ^ (j + 2)).rank := by
  -- the power has the block `v * A ^ j` in the upper right corner, with the invertible matrix `v = (j + 1) u`
  let v := (j + 1 : K) • u
  have hv : IsUnit v.det :=
    (Matrix.isUnit_iff_isUnit_det v).1 (hu.smul (Units.mk0 (j + 1 : K) (Nat.cast_add_one_ne_zero j)))
  have hpow : Matrix.fromBlocks A u 0 A ^ (j + 1) = Matrix.fromBlocks (A ^ (j + 1)) (v * A ^ j) 0 (A ^ (j + 1)) := by
    rw [Matrix.fromBlocks_zero₂₁_pow, sum_eq_card_nsmul (b := u * A ^ j) fun i hi ↦ by
      rw [(hA.pow_left i).eq, mul_assoc, Nat.add_sub_cancel, pow_mul_pow_sub _ (mem_range_succ_iff.1 hi)]]
    simp [v, ← Nat.cast_smul_eq_nsmul K]
  -- exchange the two columns of blocks and take the Schur complement of `v * A ^ j`
  have hU : v * A ^ j * (A * v⁻¹) = A ^ (j + 1) := by
    rw [← mul_assoc, mul_assoc v, ← pow_succ, ← ((hA.pow_left _).smul_right _).eq,
      Matrix.mul_nonsing_inv_cancel_right _ _ hv]
  have hL : A * v⁻¹ * (v * A ^ j) = A ^ (j + 1) := by
    rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hv, pow_succ']
  have h := Matrix.rank_fromBlocks_eq_add_rank_sub_of_mul_eq _ (D := 0) hU hL
  rw [zero_sub, Matrix.rank_neg, ← mul_assoc, ← pow_succ, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hv,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hv)] at h
  rw [hpow, ← Matrix.rank_submatrix _ (.refl _) (.sumComm _ _)]
  simpa using h

/-- `jordanPower K n` has Jordan blocks of size at most `n + 1`, and `n.choose ⌈(n + j) / 2⌉` of size more than `j`. -/
private theorem rank_jordanPower_sub_one_pow_aux (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (jordanPower K n - 1) ^ (n + 1) = 0 ∧ ∀ j q, (n + j + 1) / 2 = q →
      ((jordanPower K n - 1) ^ j).rank = ((jordanPower K n - 1) ^ (j + 1)).rank + n.choose q := by
  induction n with
  | zero =>
    have h : jordanPower K 0 = 1 := by ext; simp [jordanPower, Matrix.one_apply, eq_iff_true_of_subsingleton]
    refine ⟨by simp [h], fun j q hq ↦ ?_⟩
    rcases j with _ | j
    · simp [h, ← hq]
    · simp [h, Nat.choose_eq_zero_of_lt (show 0 < q by omega)]
  | succ n ih =>
    obtain ⟨h₀, h⟩ := ih
    have hR (j : ℕ) : ((jordanPower K (n + 1) - 1) ^ (j + 1)).rank =
        ((jordanPower K n - 1) ^ j).rank + ((jordanPower K n - 1) ^ (j + 2)).rank := by
      -- split off the first tensor factor to get a block matrix
      let e : (Fin (n + 1) → Fin 2) ≃ (Fin n → Fin 2) ⊕ (Fin n → Fin 2) :=
        (Fin.consEquiv fun _ ↦ Fin 2).symm.trans ((finTwoEquiv.prodCongr (.refl _)).trans (.boolProdEquivSum _))
      have he : Matrix.reindexRingEquiv K e (jordanPower K (n + 1) - 1) =
          Matrix.fromBlocks (jordanPower K n - 1) (jordanPower K n) 0 (jordanPower K n - 1) := by
        ext (a | a) (b | b) <;> simp [jordanPower, Fin.prod_univ_succ, finTwoEquiv, Matrix.one_apply, e]
      have hu : IsUnit (jordanPower K n) := by simpa using IsNilpotent.isUnit_add_one ⟨n + 1, h₀⟩
      rw [← rank_fromBlocks_pow ((Commute.refl _).sub_left (.one_left _)) hu, ← he, ← map_pow]
      exact (Matrix.rank_reindex e e _).symm
    refine ⟨Matrix.rank_eq_zero_iff.1 (by simp [hR, h₀, pow_add _ (n + 1) 2]), fun j q hq ↦ ?_⟩
    -- the numbers of blocks satisfy Pascal's rule
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases j with _ | j
    · have h₁ : ((jordanPower K (n + 1) - 1) ^ 0).rank = 2 * ((jordanPower K n - 1) ^ 0).rank := by simp [pow_succ']
      linarith [hR 0, h 0 (n - p) (by omega), h 1 (p + 1) (by omega), Nat.choose_symm (show p ≤ n by omega)]
    · linarith [hR j, hR (j + 1), h j p (by omega), h (j + 2) (p + 1) (by omega)]

/-- The `n`-th tensor power of the unipotent Jordan block of size two has `n.choose (n / 2)` Jordan blocks. Used for
Theorem 43.12. -/
theorem rank_jordanPower_sub_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (jordanPower K n - 1).rank + n.choose (n / 2) = 2 ^ n := by
  have h := (rank_jordanPower_sub_one_pow_aux K n).2 0 (n - n / 2) (by omega)
  rw [Nat.choose_symm (Nat.div_le_self n 2)] at h
  simpa using h.symm

/-- The largest Jordan block of the `n`-th tensor power of the unipotent Jordan block of size two has size `n + 1`, and
it occurs once. Used for Theorem 43.12. -/
theorem rank_jordanPower_sub_one_pow (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((jordanPower K n - 1) ^ n).rank = 1 ∧ (jordanPower K n - 1) ^ (n + 1) = 0 := by
  obtain ⟨h₀, h⟩ := rank_jordanPower_sub_one_pow_aux K n
  exact ⟨by simp [h n n (by omega), h₀], h₀⟩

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
