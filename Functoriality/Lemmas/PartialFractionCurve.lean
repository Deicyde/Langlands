/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.LinearAlgebra.Projectivization.Veronese
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Partial fractions and rational normal curves

Let `b j`, for `j` in a finite set with `d + 2` elements, be distinct elements of a field `K`, and let `E j` be vectors
whose only linear relation is `∑ j, E j = 0`. Such vectors are for example the images of the standard basis vectors
in the quotient of `K ^ (d + 2)` by the constant vectors. We consider the rational curve

  `t ↦ ∑ j, (t + b j)⁻¹ • E j`

in the projective space of the span of the vectors `E j`. After multiplication with `∏ j, (t + b j)`, it is given by
polynomials of degree at most `d`, and these are linearly independent. So the curve is a rational normal curve of degree
`d`: it is the composition of the Veronese map `[s : t] ↦ [s ^ d : s ^ (d - 1) t : ⋯ : t ^ d]` and an isomorphism of
projective spaces (`exists_map_veronese_eq`, and `exists_map_veronese_eq_mkQ` for the example of the standard basis
vectors modulo the constant vectors). This also gives the points of the curve at the poles, namely `[E j]` at
`t = -b j`, and the point `[∑ j, b j • E j]` at infinity. We use the explicit linear map `partialFractionMap`, whose
matrix consists of the coefficients of the polynomials `∏ l ≠ j, (X + b l)`.

These results are used for Theorem 44.2.
-/

@[expose] public section

open Finset Module Polynomial
open scoped LinearAlgebra.Projectivization

namespace Functoriality

variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]

/-- The linear map from the coefficient vectors `x` to `V` that sends the `i`-th standard basis vector to
`∑ j, c i j • E j`, where `c i j` is the coefficient of `X ^ i` in the polynomial `∏ l ≠ j, (X + b l)`. -/
noncomputable def partialFractionMap (b : ι → K) (E : ι → V) (d : ℕ) : (Fin (d + 1) → K) →ₗ[K] V :=
  Fintype.linearCombination K fun i : Fin (d + 1) ↦ ∑ j, (Lagrange.nodal (univ.erase j) (-b)).coeff i • E j

variable {b : ι → K} {E : ι → V} {d : ℕ}

/-- The map `partialFractionMap` sends the vector `(1, t, …, t ^ d)` to `∑ j, (∏ l ≠ j, (t + b l)) • E j`. -/
theorem partialFractionMap_pow (hd : Fintype.card ι = d + 2) (hE : ∑ j, E j = 0) (t : K) :
    partialFractionMap b E d (fun i ↦ t ^ (i : ℕ)) = ∑ j, (∏ l ∈ univ.erase j, (t + b l)) • E j := by
  have hcard (j : ι) : #(univ.erase j) = d + 1 := by simp [hd]
  -- write the polynomials as sums of monomials; the terms of degree `d + 1` cancel
  have h (j : ι) : ∏ l ∈ univ.erase j, (t + b l) =
      ∑ i : Fin (d + 1), (Lagrange.nodal (univ.erase j) (-b)).coeff i * t ^ (i : ℕ) + t ^ (d + 1) := by
    have hn : (Lagrange.nodal (univ.erase j) (-b)).natDegree = d + 1 := by rw [Lagrange.natDegree_nodal, hcard]
    have hm : (Lagrange.nodal (univ.erase j) (-b)).coeff (d + 1) = 1 :=
      hn ▸ (Lagrange.nodal_monic (s := univ.erase j) (v := -b)).coeff_natDegree
    have he := eval_eq_sum_range' (p := Lagrange.nodal (univ.erase j) (-b)) (n := d + 2) (by omega) t
    rw [sum_range_succ, hm, one_mul, Lagrange.eval_nodal, sum_range] at he
    simpa using he
  simp only [h, add_smul, sum_add_distrib, ← smul_sum, hE, smul_zero, add_zero, partialFractionMap,
    Fintype.linearCombination_apply, sum_smul]
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  simp only [mul_comm]

/-- Away from the poles, `partialFractionMap` sends the vector `(1, t, …, t ^ d)` to the multiple of the point
`∑ j, (t + b j)⁻¹ • E j` of the curve by `∏ j, (t + b j)`. Used for Theorem 44.2. -/
theorem partialFractionMap_pow_of_forall_ne_zero (hd : Fintype.card ι = d + 2) (hE : ∑ j, E j = 0) {t : K}
    (ht : ∀ j, t + b j ≠ 0) :
    partialFractionMap b E d (fun i ↦ t ^ (i : ℕ)) = (∏ j, (t + b j)) • ∑ j, (t + b j)⁻¹ • E j := by
  rw [partialFractionMap_pow hd hE, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← mul_prod_erase univ _ (mem_univ j), mul_right_comm, mul_inv_cancel₀ (ht j), one_mul]

/-- At the pole `t = -b j`, `partialFractionMap` sends the vector `(1, t, …, t ^ d)` to a multiple of `E j`. Used for
Theorem 44.2. -/
theorem partialFractionMap_pow_neg (hd : Fintype.card ι = d + 2) (hE : ∑ j, E j = 0) (j : ι) :
    partialFractionMap b E d (fun i ↦ (-b j) ^ (i : ℕ)) = (∏ l ∈ univ.erase j, (b l - b j)) • E j := by
  rw [partialFractionMap_pow hd hE, sum_eq_single_of_mem j (mem_univ j) fun l _ hl ↦ ?_]
  · simp only [neg_add_eq_sub]
  · rw [prod_eq_zero (mem_erase.2 ⟨hl.symm, mem_univ j⟩) (neg_add_cancel _), zero_smul]

/-- The map `partialFractionMap` sends the last standard basis vector, which is the point at infinity of the curve of
all `(1, t, …, t ^ d)`, to `-∑ j, b j • E j`. Used for Theorem 44.2. -/
theorem partialFractionMap_single_last (hd : Fintype.card ι = d + 2) (hE : ∑ j, E j = 0) :
    partialFractionMap b E d (Pi.single (Fin.last d) 1) = -∑ j, b j • E j := by
  have hcard (j : ι) : #(univ.erase j) = d + 1 := by simp [hd]
  -- the second coefficient of the polynomial is a sum over all roots except one
  have h (j : ι) : (Lagrange.nodal (univ.erase j) (-b)).coeff d = ∑ l, b l - b j := by
    have := prod_X_sub_C_coeff_card_pred (univ.erase j) (-b) (by simp [hcard])
    rw [hcard, Nat.add_sub_cancel] at this
    rw [Lagrange.nodal_eq, this, ← add_sum_erase univ b (mem_univ j)]
    simp
  simp [partialFractionMap, Fintype.linearCombination_apply_single, h, sub_smul, ← smul_sum, hE]

/-- The image of `partialFractionMap` is the span of the vectors `E j`. Used for Theorem 44.2. -/
theorem range_partialFractionMap (hb : Function.Injective b) (hd : Fintype.card ι = d + 2) (hE : ∑ j, E j = 0) :
    (partialFractionMap b E d).range = Submodule.span K (Set.range E) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [partialFractionMap, Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  · rintro _ ⟨j, rfl⟩
    -- the image of `(1, t, …, t ^ d)` at the pole `t = -b j` is a nonzero multiple of `E j`
    have h : ∏ l ∈ univ.erase j, (b l - b j) ≠ 0 :=
      prod_ne_zero_iff.2 fun l hl ↦ sub_ne_zero.2 fun h ↦ (mem_erase.1 hl).1 (hb h)
    exact (Submodule.smul_mem_iff _ h).1 ⟨_, partialFractionMap_pow_neg hd hE j⟩

/-- If `∑ j, E j = 0` is the only linear relation between the vectors `E j`, then `partialFractionMap` is injective.
Used for Theorem 44.2. -/
theorem partialFractionMap_injective (hb : Function.Injective b) (hd : Fintype.card ι = d + 2)
    (hE : ∀ c : ι → K, ∑ j, c j • E j = 0 ↔ ∀ i j, c i = c j) :
    Function.Injective (partialFractionMap b E d) := by
  have hE₁ : ∑ j, E j = 0 := by simpa using (hE 1).2 fun _ _ ↦ rfl
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- the span of the vectors `E j` has dimension `d + 1`
  have hker : (Fintype.linearCombination K E).ker = K ∙ (1 : ι → K) := by
    ext c
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, hE, Submodule.mem_span_singleton]
    exact ⟨fun h ↦ ⟨c (Classical.arbitrary ι), funext fun i ↦ by simpa using h _ i⟩, by rintro ⟨a, rfl⟩ i j; rfl⟩
  have h₁ := (Fintype.linearCombination K E).finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton one_ne_zero, finrank_fintype_fun_eq_card, hd, Fintype.range_linearCombination,
    ← range_partialFractionMap hb hd hE₁] at h₁
  -- so `partialFractionMap` is a surjection between spaces of the same dimension
  have h₂ := (partialFractionMap b E d).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h₂
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))

/-- The indices of the monomials `s ^ (d - i) * t ^ i` among all monomials of degree `d` in two variables. -/
private noncomputable def monomialIndex (d : ℕ) (i : Fin (d + 1)) : Fin (TauCeti.veroneseDim 2 d) :=
  (TauCeti.veroneseExponentEquiv 2 d).symm ⟨![d - i, i], by simp; omega⟩

/-- The map `monomialIndex` is bijective. -/
private theorem monomialIndex_bijective (d : ℕ) : Function.Bijective (monomialIndex d) := by
  refine (Equiv.bijective _).comp ⟨fun i j h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · simpa [Fin.ext_iff] using congrFun (congrArg Subtype.val h) 1
  · rw [Fin.sum_univ_two] at hα
    exact ⟨⟨α 1, by omega⟩, Subtype.ext (funext fun i ↦ by fin_cases i <;> simp; omega)⟩

/-- The coordinates of the Veronese map in degree `d` and two variables. -/
private theorem veroneseMonomials_monomialIndex (d : ℕ) (v : Fin 2 → K) (i : Fin (d + 1)) :
    TauCeti.veroneseMonomials d v (monomialIndex d i) = v 0 ^ (d - i : ℕ) * v 1 ^ (i : ℕ) := by
  simp [monomialIndex, TauCeti.veroneseMonomials_apply, Fin.prod_univ_two]

/-- **Partial fractions give rational normal curves.** Let `b j` be `d + 2` distinct elements of a field and let `E j`
be vectors whose only linear relation is `∑ j, E j = 0`. Then there is an isomorphism `Φ` from the target of the
Veronese map of degree `d` in two variables to the projective space of the span of the vectors `E j`, such that the
image of `[1 : t]` is the point `[∑ j, (t + b j)⁻¹ • E j]` if `t` is not a pole, the point `[E j]` at the pole
`t = -b j`, and the image of `[0 : 1]` is the point `[∑ j, b j • E j]`. Used for Theorem 44.2. -/
theorem exists_map_veronese_eq (hb : Function.Injective b) (hd : Fintype.card ι = d + 2)
    (hE : ∀ c : ι → K, ∑ j, c j • E j = 0 ↔ ∀ i j, c i = c j) :
    ∃ (Φ : (Fin (TauCeti.veroneseDim 2 d) → K) →ₗ[K] V) (hΦ : Function.Injective Φ),
      Φ.range = Submodule.span K (Set.range E) ∧
      (∀ t, (∀ j, t + b j ≠ 0) → ∃ h h', Projectivization.map Φ hΦ (.veronese K d (.mk K ![1, t] h)) =
        .mk K (∑ j, (t + b j)⁻¹ • E j) h') ∧
      (∀ j, ∃ h h', Projectivization.map Φ hΦ (.veronese K d (.mk K ![1, -b j] h)) = .mk K (E j) h') ∧
      ∃ h h', Projectivization.map Φ hΦ (.veronese K d (.mk K ![0, 1] h)) = .mk K (∑ j, b j • E j) h' := by
  have hE₁ : ∑ j, E j = 0 := by simpa using (hE 1).2 fun _ _ ↦ rfl
  let Φ := partialFractionMap b E d ∘ₗ LinearMap.funLeft K K (monomialIndex d)
  have hΦ : Function.Injective Φ := (partialFractionMap_injective hb hd hE).comp
    (LinearMap.funLeft_injective_of_surjective K K _ (monomialIndex_bijective d).surjective)
  -- the image of `[v]` under the Veronese map and `Φ` can be read off from `partialFractionMap`
  have key {v : Fin 2 → K} (hv : v ≠ 0) {a : K} {w : V}
      (h : partialFractionMap b E d (fun i ↦ v 0 ^ (d - i : ℕ) * v 1 ^ (i : ℕ)) = a • w) :
      ∃ h h', Projectivization.map Φ hΦ (.veronese K d (.mk K v h)) = .mk K w h' := by
    have h₁ : Φ (TauCeti.veroneseMonomials d v) = a • w := by
      change partialFractionMap b E d (fun i ↦ TauCeti.veroneseMonomials d v (monomialIndex d i)) = a • w
      simpa only [veroneseMonomials_monomialIndex] using h
    have hw : w ≠ 0 := by
      rintro rfl
      rw [smul_zero, map_eq_zero_iff Φ hΦ] at h₁
      exact TauCeti.veroneseMonomials_ne_zero d hv h₁
    refine ⟨hv, hw, ?_⟩
    rw [Projectivization.veronese_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨a, h₁.symm⟩
  refine ⟨Φ, hΦ, ?_, fun t ht ↦ key (a := ∏ j, (t + b j)) (by simp) ?_,
    fun j ↦ key (a := ∏ l ∈ univ.erase j, (b l - b j)) (by simp) ?_, key (a := -1) (by simp) ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (LinearMap.funLeft_surjective_of_injective K K _ (monomialIndex_bijective d).injective)),
      range_partialFractionMap hb hd hE₁]
  · simpa using partialFractionMap_pow_of_forall_ne_zero hd hE₁ ht
  · simpa using partialFractionMap_pow_neg hd hE₁ j
  · -- the monomials at `(0, 1)` are zero, except the last one
    rw [neg_one_smul, ← partialFractionMap_single_last hd hE₁]
    refine congrArg _ (funext fun i ↦ ?_)
    rcases eq_or_ne i (Fin.last d) with rfl | hi
    · simp
    · have : d - (i : ℕ) ≠ 0 := by have := Fin.val_lt_last hi; omega
      simp [this, hi]

/-- **Partial fractions modulo constants.** Let `b j` be `d + 2` distinct elements of a field `K`. The curve
`t ↦ [(1 / (t + b j))_j]` in the projective space of `K ^ (d + 2)` modulo the constant vectors is a rational normal
curve of degree `d`: there is an isomorphism `Φ` of projective spaces such that this curve is the image of the Veronese
map `[1 : t] ↦ [1 : t : ⋯ : t ^ d]`. At the pole `t = -b j`, the image is the class of the `j`-th standard basis vector,
and the image of `[0 : 1]` is the class of the vector `b`. Used for Theorem 44.2. -/
theorem exists_map_veronese_eq_mkQ (hb : Function.Injective b) (hd : Fintype.card ι = d + 2) :
    ∃ Φ : (Fin (TauCeti.veroneseDim 2 d) → K) ≃ₗ[K] (ι → K) ⧸ K ∙ (1 : ι → K),
      (∀ t, (∀ j, t + b j ≠ 0) → ∃ h h', Projectivization.map Φ.toLinearMap Φ.injective
        (.veronese K d (.mk K ![1, t] h)) = .mk K ((K ∙ (1 : ι → K)).mkQ fun j ↦ (t + b j)⁻¹) h') ∧
      (∀ j, ∃ h h', Projectivization.map Φ.toLinearMap Φ.injective
        (.veronese K d (.mk K ![1, -b j] h)) = .mk K ((K ∙ (1 : ι → K)).mkQ (Pi.single j 1)) h') ∧
      ∃ h h', Projectivization.map Φ.toLinearMap Φ.injective
        (.veronese K d (.mk K ![0, 1] h)) = .mk K ((K ∙ (1 : ι → K)).mkQ b) h' := by
  have hsum (c : ι → K) : ∑ j, c j • (K ∙ (1 : ι → K)).mkQ (Pi.single j 1) = (K ∙ (1 : ι → K)).mkQ c := by
    simp only [← map_smul, ← map_sum]
    exact congrArg _ (funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply])
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Φ, hΦ, hr, h⟩ := exists_map_veronese_eq (E := fun j ↦ (K ∙ (1 : ι → K)).mkQ (Pi.single j 1)) hb hd fun c ↦ by
    rw [hsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨by rintro ⟨a, rfl⟩ i j; rfl, fun h ↦ ⟨c (Classical.arbitrary ι), funext fun i ↦ by simpa using h _ i⟩⟩
  simp only [hsum] at h
  refine ⟨.ofBijective Φ ⟨hΦ, LinearMap.range_eq_top.1 (hr.trans (eq_top_iff.2 fun x _ ↦ ?_))⟩, h⟩
  obtain ⟨c, rfl⟩ := (K ∙ (1 : ι → K)).mkQ_surjective x
  exact hsum c ▸ Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

end Functoriality
