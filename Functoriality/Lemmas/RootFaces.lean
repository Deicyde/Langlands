/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Functoriality.Lemmas.ExceptionalCoordinates
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic

/-!
# Two faces of the root polytope of type `E₈`

Let `θ` be the highest root of `E₈` and `α₇` the simple root that is not orthogonal to it. This file studies two lists
of roots `δ₁, …, δₙ` with vectors `ξ₁, …, ξₙ`:

* the pair `δ = (θ - α₇, α₇)` with `ξ = (θ, 0)`, and
* a triple `δ` of pairwise orthogonal roots with sum `θ + α₇`, with `ξ = (θ, α₇, 0)`.

For both lists and every `i`, the vectors `vⱼ = ξⱼ - δᵢ` are roots with inner products `2` for equal indices and `1` for
different indices, and the differences `ξⱼ - ξₖ` are roots. The pairings of these roots with the coroots of `v₁, …, vₙ`
are those of the roots of `GLₙ` with its standard cocharacters. This is what one needs to know about roots for a
homomorphism from `GLₙ` to `E₈` that carries the standard cocharacters to these coroots. The homomorphism itself is not
constructed here.

* `E8.isRoot_pair`, `E8.isRoot_triple`: all these vectors are roots.
* `E8.form_pair`, `E8.form_triple`: their inner products.
* `E8.form_sub_le_of_isRoot`: if the inner product of two roots `δ`, `δ'` is not positive, then on all roots the linear
  function `δ' - δ` is at most `2 - (δ, δ')`.
* `E8.pair_face_iff`, `E8.triple_face_iff`: for given `i`, the roots at which `δₖ - δᵢ` attains this maximum for all
  `k ≠ i` are exactly `v₁, …, vₙ`. So these roots are the vertices of a face of the root polytope.
* `E8.pair_eq_sub_or_form_eq_zero`, `E8.triple_eq_sub_or_form_eq_zero`: a root on which the sum of the functions
  `δₖ - δᵢ` vanishes is a difference `ξⱼ - ξₖ`, or it is orthogonal to `v₁, …, vₙ`.
* `E8.pair_mem_span_iff`, `E8.triple_mem_span_iff`: the only roots in the linear span of the `ξⱼ` are the differences
  `ξⱼ - ξₖ`.

The main tool is that the inner product of two roots is between `-2` and `2`, with equality only for opposite and for
equal roots, because the form is positive definite.

This is used for Theorem 45.8.
-/

@[expose] public section

open Matrix

namespace Functoriality

namespace E8

variable {u v w δ δ' : Fin 8 → ℤ}

/-! ### Inner products of roots -/

/-- The form is symmetric. -/
private theorem form_comm (v w : Fin 8 → ℤ) : form v w = form w v :=
  posDef_cartan.isHermitian.isSymm.dotProduct_mulVec_comm

/-- The form is additive in the first argument. -/
private theorem form_add_left (u v w : Fin 8 → ℤ) : form (u + v) w = form u w + form v w :=
  add_dotProduct ..

/-- The form is compatible with differences in the first argument. -/
private theorem form_sub_left (u v w : Fin 8 → ℤ) : form (u - v) w = form u w - form v w :=
  sub_dotProduct ..

/-- The form is homogeneous in the first argument. -/
private theorem form_smul_left (c : ℤ) (v w : Fin 8 → ℤ) : form (c • v) w = c * form v w :=
  smul_dotProduct ..

/-- The form is quadratic. -/
private theorem form_smul_self (c : ℤ) (v : Fin 8 → ℤ) : form (c • v) (c • v) = c * c * form v v := by
  rw [form_smul_left, form_comm, form_smul_left, mul_assoc]

/-- The norm of a sum of two roots. -/
private theorem form_add_self (hv : IsRoot v) (hw : IsRoot w) : form (v + w) (v + w) = 4 + 2 * form v w := by
  rw [IsRoot] at hv hw
  rw [form_add_left, form_comm v, form_comm w, form_add_left, form_add_left, hv, hw, form_comm w v]
  ring

/-- Two roots with inner product `2` are equal. -/
private theorem eq_of_form_eq_two (hv : IsRoot v) (hw : IsRoot w) (h : form v w = 2) : v = w :=
  (posDef_cartan.dotProduct_mulVec_eq_two_iff (mem_normTwoShell_cartan.2 hv) (mem_normTwoShell_cartan.2 hw)).1 h

/-- Two roots with inner product `-2` are opposite. -/
private theorem eq_neg_of_form_eq_neg_two (hv : IsRoot v) (hw : IsRoot w) (h : form v w = -2) : v = -w :=
  (posDef_cartan.dotProduct_mulVec_eq_neg_two_iff (mem_normTwoShell_cartan.2 hv) (mem_normTwoShell_cartan.2 hw)).1 h

/-- The inner product of two roots is at most `2`. -/
private theorem form_le_two (hv : IsRoot v) (hw : IsRoot w) : form v w ≤ 2 := by
  rcases eq_or_ne v w with rfl | h
  · exact hv.le
  · rw [← mem_normTwoShell_cartan] at hv hw
    exact (posDef_cartan.dotProduct_mulVec_le_one hv hw h).trans one_le_two

/-- The inner product of two roots is at least `-2`. -/
private theorem neg_two_le_form (hv : IsRoot v) (hw : IsRoot w) : -2 ≤ form v w := by
  rw [← mem_normTwoShell_cartan] at hv hw
  rcases eq_or_ne v (-w) with h | h
  · exact ((posDef_cartan.dotProduct_mulVec_eq_neg_two_iff hv hw).2 h).ge
  · exact le_trans (by norm_num) (posDef_cartan.neg_one_le_dotProduct_mulVec hv hw h)

/-- Let `δ` and `δ'` be roots with inner product at most `0`. Then the inner product of `δ' - δ` with every root is at
most `2 - (δ, δ')`. This bound is attained at `δ'` and at `-δ`. -/
theorem form_sub_le_of_isRoot (hδ : IsRoot δ) (hδ' : IsRoot δ') (h : form δ δ' ≤ 0) (hv : IsRoot v) :
    form (δ' - δ) v ≤ 2 - form δ δ' := by
  rw [form_sub_left]
  have h1 := form_le_two hδ' hv
  have h2 := neg_two_le_form hδ hv
  -- if one of the two inner products is extremal, then `v` is `δ'` or `-δ`
  rcases eq_or_ne (form δ' v) 2 with h3 | h3
  · rw [h3, ← eq_of_form_eq_two hδ' hv h3]
  rcases eq_or_ne (form δ v) (-2) with h4 | h4
  · have : form δ' v = -form δ δ' := by
      rw [eq_neg_of_form_eq_neg_two hδ hv h4, ← neg_one_smul ℤ v, form_smul_left, form_comm v]
      ring
    omega
  · omega

/-! ### The two lists -/

/-- The first list of roots: `θ - α₇` and `α₇`. -/
def pairDelta : Fin 2 → Fin 8 → ℤ := ![highestRoot - Pi.single 7 1, Pi.single 7 1]

/-- The vectors `θ` and `0` that belong to the first list. -/
def pairXi : Fin 2 → Fin 8 → ℤ := ![highestRoot, 0]

/-- The second list of roots, which are pairwise orthogonal with sum `θ + α₇`. -/
def tripleDelta : Fin 3 → Fin 8 → ℤ :=
  ![highestRoot - ![4, 2, 3, 2, 3, 2, 2, 1], highestRoot - ![4, 2, 3, 1, 3, 3, 2, 1],
    highestRoot - ![4, 2, 2, 1, 4, 3, 2, 1]]

/-- The vectors `θ`, `α₇` and `0` that belong to the second list. -/
def tripleXi : Fin 3 → Fin 8 → ℤ := ![highestRoot, Pi.single 7 1, 0]

/-- For the pair, all vectors `δᵢ`, all `ξⱼ - δᵢ`, and all `ξⱼ - ξₖ` with `j ≠ k` are roots. -/
theorem isRoot_pair : (∀ i, IsRoot (pairDelta i)) ∧ (∀ i j, IsRoot (pairXi j - pairDelta i)) ∧
    ∀ j k, j ≠ k → IsRoot (pairXi j - pairXi k) := by
  decide

/-- For the triple, all vectors `δᵢ`, all `ξⱼ - δᵢ`, and all `ξⱼ - ξₖ` with `j ≠ k` are roots. -/
theorem isRoot_triple : (∀ i, IsRoot (tripleDelta i)) ∧ (∀ i j, IsRoot (tripleXi j - tripleDelta i)) ∧
    ∀ j k, j ≠ k → IsRoot (tripleXi j - tripleXi k) := by
  decide

/-- The two roots of the pair have inner product `-1` and sum `θ`. -/
theorem pairDelta_add : form (pairDelta 0) (pairDelta 1) = -1 ∧ pairDelta 0 + pairDelta 1 = highestRoot := by
  decide

/-- The three roots of the triple are pairwise orthogonal, and their sum is `θ + α₇`. -/
theorem tripleDelta_add : (∀ i k, i ≠ k → form (tripleDelta i) (tripleDelta k) = 0) ∧
    tripleDelta 0 + tripleDelta 1 + tripleDelta 2 = highestRoot + Pi.single 7 1 := by
  decide

/-- Let `vⱼ = ξⱼ - δᵢ` for the pair and a fixed `i`. The inner products of the `vⱼ` are `2` for equal and `1` for
different indices. The inner product of `ξⱼ - ξₖ` with `vₗ` is the pairing of the root `eⱼ - eₖ` of `GL₂` with its
standard cocharacter `eₗ`. -/
theorem form_pair (i : Fin 2) :
    (∀ j k, form (pairXi j - pairDelta i) (pairXi k - pairDelta i) = if j = k then 2 else 1) ∧
    ∀ j k l, form (pairXi j - pairXi k) (pairXi l - pairDelta i) =
      (if j = l then 1 else 0) - (if k = l then 1 else 0) := by
  revert i
  decide

/-- Let `vⱼ = ξⱼ - δᵢ` for the triple and a fixed `i`. The inner products of the `vⱼ` are `2` for equal and `1` for
different indices. The inner product of `ξⱼ - ξₖ` with `vₗ` is the pairing of the root `eⱼ - eₖ` of `GL₃` with its
standard cocharacter `eₗ`. -/
theorem form_triple (i : Fin 3) :
    (∀ j k, form (tripleXi j - tripleDelta i) (tripleXi k - tripleDelta i) = if j = k then 2 else 1) ∧
    ∀ j k l, form (tripleXi j - tripleXi k) (tripleXi l - tripleDelta i) =
      (if j = l then 1 else 0) - (if k = l then 1 else 0) := by
  revert i
  decide

/-! ### The faces -/

/-- **The face of the pair.** The bound of `form_sub_le_of_isRoot` for the function `δₖ - δᵢ`, where `k` is the index
different from `i`, is attained exactly at the two roots `ξⱼ - δᵢ`. -/
theorem pair_face_iff (i : Fin 2) (hv : IsRoot v) :
    (∀ k, k ≠ i → form (pairDelta k - pairDelta i) v = 2 - form (pairDelta i) (pairDelta k)) ↔
      ∃ j, v = pairXi j - pairDelta i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- two inner products with difference three: one of them is extremal
    have key {a b : Fin 8 → ℤ} (ha : IsRoot a) (hb : IsRoot b) (hab : form (b - a) v = 3) : v = b ∨ v = -a := by
      rw [form_sub_left] at hab
      have h1 := form_le_two hb hv
      have h2 := neg_two_le_form ha hv
      rcases eq_or_ne (form b v) 2 with h3 | h3
      · exact .inl (eq_of_form_eq_two hb hv h3).symm
      · exact .inr (eq_neg_of_form_eq_neg_two hv ha (by rw [form_comm]; omega))
    have h0 := isRoot_pair.1 0
    have h1 := isRoot_pair.1 1
    fin_cases i
    · rcases key h0 h1 ((h 1 (by decide)).trans (by decide)) with rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · rcases key h1 h0 ((h 0 (by decide)).trans (by decide)) with rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  · rintro ⟨j, rfl⟩
    revert i j
    decide

/-- Let `a`, `b`, `c` be orthogonal roots with sum `θ + α₇`. A root whose inner products with `b` and `c` are both
larger by two than the one with `a` is one of `θ - a`, `α₇ - a` and `-a`. -/
private theorem eq_of_form_sub_eq_two {a b c : Fin 8 → ℤ} (ha : IsRoot a) (hb : IsRoot b) (hc : IsRoot c)
    (hab : form a b = 0) (hac : form a c = 0) (hbc : b ≠ c) (hsum : a + b + c = highestRoot + Pi.single 7 1)
    (hv : IsRoot v) (h1 : form (b - a) v = 2) (h2 : form (c - a) v = 2) :
    v = highestRoot - a ∨ v = Pi.single 7 1 - a ∨ v = -a := by
  rw [form_sub_left] at h1 h2
  have b1 := form_le_two hb hv
  have a1 := neg_two_le_form ha hv
  obtain h | h | h : form a v = -2 ∨ form a v = -1 ∨ form a v = 0 := by omega
  · exact .inr (.inr (eq_neg_of_form_eq_neg_two hv ha (by rw [form_comm, h])))
  · -- the root `v + a` has inner product three with `θ + α₇`, so it is one of these two roots
    have hw : IsRoot (v + a) := by rw [IsRoot, form_add_self hv ha, form_comm, h]; rfl
    have hsum' := congrArg (form · (v + a)) hsum
    have ha' : form a a = 2 := ha
    have e (x : Fin 8 → ℤ) : form x (v + a) = form x v + form a x := by
      rw [form_comm, form_add_left, form_comm v]
    simp only [form_add_left, e a, e b, e c, ha', hab, hac] at hsum'
    have t1 := form_le_two (show IsRoot highestRoot by decide) hw
    have t2 := form_le_two (show IsRoot (Pi.single 7 1) by decide) hw
    rcases eq_or_ne (form highestRoot (v + a)) 2 with h3 | h3
    · exact .inl (eq_sub_of_add_eq (eq_of_form_eq_two (by decide) hw h3).symm)
    · exact .inr (.inl (eq_sub_of_add_eq (eq_of_form_eq_two (by decide) hw (by omega)).symm))
  · -- otherwise `v` is equal to both `b` and `c`
    have hb' := eq_of_form_eq_two hb hv (by omega)
    have hc' := eq_of_form_eq_two hc hv (by omega)
    exact absurd (hb'.trans hc'.symm) hbc

/-- **The face of the triple.** For given `i`, the bounds of `form_sub_le_of_isRoot` for the two functions `δₖ - δᵢ`
with `k ≠ i` are attained simultaneously exactly at the three roots `ξⱼ - δᵢ`. -/
theorem triple_face_iff (i : Fin 3) (hv : IsRoot v) :
    (∀ k, k ≠ i → form (tripleDelta k - tripleDelta i) v = 2 - form (tripleDelta i) (tripleDelta k)) ↔
      ∃ j, v = tripleXi j - tripleDelta i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, l, hk, hl, hkl, hsum⟩ : ∃ k l, k ≠ i ∧ l ≠ i ∧ tripleDelta k ≠ tripleDelta l ∧
        tripleDelta i + tripleDelta k + tripleDelta l = highestRoot + Pi.single 7 1 := by
      clear h
      revert i
      decide
    have horth := tripleDelta_add.1
    have h1 := h k hk
    have h2 := h l hl
    rw [horth i k hk.symm] at h1
    rw [horth i l hl.symm] at h2
    rcases eq_of_form_sub_eq_two (isRoot_triple.1 i) (isRoot_triple.1 k) (isRoot_triple.1 l) (horth i k hk.symm)
      (horth i l hl.symm) hkl hsum hv h1 h2 with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, (zero_sub _).symm⟩
  · rintro ⟨j, rfl⟩
    revert i j
    decide

/-! ### The roots on which the functional of the face vanishes -/

/-- The argument for `pair_eq_sub_or_form_eq_zero` and `triple_eq_sub_or_form_eq_zero`: the reflection in such a root
`α` permutes the vertices `ξⱼ - δᵢ` of the face. -/
private theorem eq_sub_or_form_eq_zero_of_face {n : ℕ} {δ ξ : Fin n → Fin 8 → ℤ} {i : Fin n}
    (hδ : ∀ k, IsRoot (δ k)) (hδ' : ∀ k, k ≠ i → form (δ i) (δ k) ≤ 0) (hv : ∀ j, IsRoot (ξ j - δ i))
    (hξ : ∀ j k, j ≠ k → IsRoot (ξ j - ξ k))
    (hface : ∀ v, IsRoot v →
      ((∀ k, k ≠ i → form (δ k - δ i) v = 2 - form (δ i) (δ k)) ↔ ∃ j, v = ξ j - δ i))
    {α : Fin 8 → ℤ} (hα : IsRoot α) (h : ∑ k, form (δ k - δ i) α = 0) :
    (∃ j k, j ≠ k ∧ α = ξ j - ξ k) ∨ ∀ j, form α (ξ j - δ i) = 0 := by
  rw [or_iff_not_imp_right]
  intro hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have hα' : form α α = 2 := hα
  have hvj : form (ξ j - δ i) (ξ j - δ i) = 2 := hv j
  -- the image `w` of the vertex `ξⱼ - δᵢ` under the reflection
  obtain ⟨w, hw⟩ : ∃ w, w = (ξ j - δ i) - form α (ξ j - δ i) • α := ⟨_, rfl⟩
  have hfw (x : Fin 8 → ℤ) : form x w = form x (ξ j - δ i) - form α (ξ j - δ i) * form x α := by
    rw [hw, form_comm, form_sub_left, form_smul_left, form_comm _ x, form_comm _ x]
  have hwr : IsRoot w := by
    rw [IsRoot, hfw, form_comm w, form_comm w, hfw, hfw, hvj, hα', form_comm _ α]
    ring
  -- `w` is again a vertex, because it has the same value for the sum of the functions `δₖ - δᵢ`
  have hle (k) (hk : k ≠ i) : form (δ k - δ i) w ≤ 2 - form (δ i) (δ k) :=
    form_sub_le_of_isRoot (hδ i) (hδ k) (hδ' k hk) hwr
  have hsum : ∑ k, form (δ k - δ i) w = ∑ k, form (δ k - δ i) (ξ j - δ i) := by
    simp only [hfw, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]
  have hvert := (hface _ (hv j)).2 ⟨j, rfl⟩
  have hle' (k) (_ : k ∈ Finset.univ) : form (δ k - δ i) w ≤ form (δ k - δ i) (ξ j - δ i) := by
    rcases eq_or_ne k i with rfl | hk
    · simp [form]
    · exact (hle k hk).trans_eq (hvert k hk).symm
  obtain ⟨l, hl⟩ := (hface w hwr).1 fun k hk ↦
    ((Finset.sum_eq_sum_iff_of_le hle').1 hsum k (Finset.mem_univ k)).trans (hvert k hk)
  -- so a multiple of `α` is a difference of two vertices
  have hsub : form α (ξ j - δ i) • α = ξ j - ξ l := by
    rw [hw] at hl
    rw [← sub_sub_sub_cancel_right (ξ j) (ξ l) (δ i), ← hl, sub_sub_cancel]
  have hjl : j ≠ l := by
    rintro rfl
    rw [sub_self, smul_eq_zero] at hsub
    rcases hsub with h0 | rfl
    · exact hj h0
    · simp [form] at hα'
  have hsq : form α (ξ j - δ i) * form α (ξ j - δ i) = 1 := by
    have : form (ξ j - ξ l) (ξ j - ξ l) = 2 := hξ j l hjl
    rw [← hsub, form_smul_self, hα'] at this
    linarith
  rcases mul_self_eq_one_iff.1 hsq with h1 | h1
  · exact ⟨j, l, hjl, by rw [← hsub, h1, one_smul]⟩
  · exact ⟨l, j, hjl.symm, by rw [← neg_sub, ← hsub, h1, neg_one_smul, neg_neg]⟩

/-- For the pair and given `i`, let `v` be a root on which the sum of the functions `δₖ - δᵢ` vanishes. Then `v` is a
difference `ξⱼ - ξₖ`, or it is orthogonal to both roots `ξⱼ - δᵢ`. -/
theorem pair_eq_sub_or_form_eq_zero (i : Fin 2) (hv : IsRoot v)
    (h : ∑ k, form (pairDelta k - pairDelta i) v = 0) :
    (∃ j k, j ≠ k ∧ v = pairXi j - pairXi k) ∨ ∀ j, form v (pairXi j - pairDelta i) = 0 :=
  eq_sub_or_form_eq_zero_of_face isRoot_pair.1 (by clear h; revert i; decide) (isRoot_pair.2.1 i) isRoot_pair.2.2
    (fun _ ↦ pair_face_iff i) hv h

/-- For the triple and given `i`, let `v` be a root on which the sum of the functions `δₖ - δᵢ` vanishes. Then `v` is a
difference `ξⱼ - ξₖ`, or it is orthogonal to the three roots `ξⱼ - δᵢ`. -/
theorem triple_eq_sub_or_form_eq_zero (i : Fin 3) (hv : IsRoot v)
    (h : ∑ k, form (tripleDelta k - tripleDelta i) v = 0) :
    (∃ j k, j ≠ k ∧ v = tripleXi j - tripleXi k) ∨ ∀ j, form v (tripleXi j - tripleDelta i) = 0 :=
  eq_sub_or_form_eq_zero_of_face isRoot_triple.1 (by clear h; revert i; decide) (isRoot_triple.2.1 i) isRoot_triple.2.2
    (fun _ ↦ triple_face_iff i) hv h

/-! ### The roots in the span of the vectors `ξⱼ` -/

section Span

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The differences of the vectors `ξⱼ` are in their span. -/
private theorem cast_sub_mem_span {n : ℕ} (ξ : Fin n → Fin 8 → ℤ) (j k : Fin n) :
    (fun i ↦ ((ξ j - ξ k) i : K)) ∈ Submodule.span K (Set.range fun j i ↦ (ξ j i : K)) := by
  have h (j) : (fun i ↦ (ξ j i : K)) ∈ Submodule.span K (Set.range fun j i ↦ (ξ j i : K)) :=
    Submodule.subset_span ⟨j, rfl⟩
  convert Submodule.sub_mem _ (h j) (h k) using 1
  ext i
  simp

/-- If a root is a linear combination of `θ` and `α₇` over a field of characteristic zero, then the coefficients are
integers `m` and `p` with `m² + mp + p² = 1`. -/
private theorem exists_eq_sub_of_eq_add (hv : IsRoot v) {x y : K}
    (h : ∀ i, (v i : K) = x * highestRoot i + y * (Pi.single 7 1 : Fin 8 → ℤ) i) :
    ∃ m p : ℤ, x = m ∧ y = p ∧ v = m • highestRoot + p • Pi.single 7 1 ∧ m * m + m * p + p * p = 1 := by
  -- the coefficients are integers, because two coordinates of `θ` differ by one
  have h1 := h 1
  have h2 := h 2
  have h7 := h 7
  simp [highestRoot] at h1 h2 h7
  have hx : x = ((v 2 - v 1 : ℤ) : K) := by push_cast; rw [h1, h2]; ring
  have hy : y = ((v 7 - 2 * (v 2 - v 1) : ℤ) : K) := by push_cast; rw [h1, h2, h7]; ring
  refine ⟨_, _, hx, hy, ?_, ?_⟩
  all_goals
    generalize v 2 - v 1 = m at hx hy ⊢
    generalize v 7 - 2 * m = p at hy ⊢
    subst hx hy
    have hv' : v = m • highestRoot + p • Pi.single 7 1 := by
      ext i
      have := h i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact_mod_cast this
  · exact hv'
  · rw [IsRoot, hv', form_add_left, form_smul_left, form_smul_left, form_comm _ (_ + _), form_comm _ (_ + _),
      form_add_left, form_add_left, form_smul_left, form_smul_left, form_smul_left, form_smul_left,
      show form highestRoot highestRoot = 2 by decide, show form highestRoot (Pi.single 7 1) = 1 by decide,
      show form (Pi.single 7 1) highestRoot = 1 by decide,
      show form (Pi.single 7 1) (Pi.single 7 1) = 2 by decide] at hv
    linarith

/-- The only roots in the linear span of the vectors `ξ₁ = θ` and `ξ₂ = 0` of the pair, over a field of characteristic
zero, are the differences `ξⱼ - ξₖ`, that is, `θ` and `-θ`. -/
theorem pair_mem_span_iff (hv : IsRoot v) :
    (fun i ↦ (v i : K)) ∈ Submodule.span K (Set.range fun j i ↦ (pairXi j i : K)) ↔
      ∃ j k, j ≠ k ∧ v = pairXi j - pairXi k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
    obtain ⟨m, p, -, hp, rfl, hmp⟩ := exists_eq_sub_of_eq_add (x := c 0) (y := 0) hv fun i ↦ by
      rw [← congrFun hc i]
      simp [Fin.sum_univ_two, pairXi]
    obtain rfl : p = 0 := by exact_mod_cast hp.symm
    rcases mul_self_eq_one_iff.1 (by linarith : m * m = 1) with rfl | rfl
    · exact ⟨0, 1, by decide⟩
    · exact ⟨1, 0, by decide⟩
  · rintro ⟨j, k, -, rfl⟩
    exact cast_sub_mem_span pairXi j k

/-- The only roots in the linear span of the vectors `ξ₁ = θ`, `ξ₂ = α₇` and `ξ₃ = 0` of the triple, over a field of
characteristic zero, are the six differences `ξⱼ - ξₖ`. -/
theorem triple_mem_span_iff (hv : IsRoot v) :
    (fun i ↦ (v i : K)) ∈ Submodule.span K (Set.range fun j i ↦ (tripleXi j i : K)) ↔
      ∃ j k, j ≠ k ∧ v = tripleXi j - tripleXi k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
    obtain ⟨m, p, -, -, rfl, hmp⟩ := exists_eq_sub_of_eq_add (x := c 0) (y := c 1) hv fun i ↦ by
      rw [← congrFun hc i]
      simp [Fin.sum_univ_three, tripleXi]
    -- the integral solutions of `m² + mp + p² = 1`
    have hm : -1 ≤ m ∧ m ≤ 1 := ⟨by nlinarith [sq_nonneg (m + 2 * p)], by nlinarith [sq_nonneg (m + 2 * p)]⟩
    have hp : -1 ≤ p ∧ p ≤ 1 := ⟨by nlinarith [sq_nonneg (p + 2 * m)], by nlinarith [sq_nonneg (p + 2 * m)]⟩
    obtain ⟨hm1, hm2⟩ := hm
    obtain ⟨hp1, hp2⟩ := hp
    interval_cases m <;> interval_cases p <;> first | omega | decide
  · rintro ⟨j, k, -, rfl⟩
    exact cast_sub_mem_span tripleXi j k

end Span

end E8

end Functoriality
