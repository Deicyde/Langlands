/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Subsets

/-!
# Upper triangular representatives of the cosets in a minuscule double coset of `GL_n`

Let `R` be a discrete valuation ring with a uniformizer `ϖ` and a finite residue field with `q` elements, and let `K` be
a field that contains `R`. The double coset of the matrix `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, for the group
`GL_n(R)` is a finite union of cosets `g GL_n(R)`. TauCeti has their number, the Gaussian binomial coefficient
`[n, j]_q`. This file gives upper triangular representatives `g`. In `Functoriality.Examples.GeneralLinearHecke` they
are used to compute Hecke operators on principal series.

* `minusculeRepresentative π I x` is the upper triangular matrix that belongs to a set `I` of rows: the diagonal entry
  is `π` in the rows of `I` and `1` in the other rows. The entries at the places `(a, b)` with `a < b`, `a ∈ I` and
  `b ∉ I` are given by `x`, and all other entries are `0`.
* `isCosetSystem_minusculeRepresentative`: these matrices form a system of representatives, if `I` runs through the sets
  with `j` elements and the entries of `x` run through representatives of the residue field.
* `sum_pow_card_inversionPlace`: the Gaussian binomial coefficient `[n, j]_q` is the sum of the powers
  `q ^ #{(a, b) | a < b, a ∈ I, b ∉ I}` over the sets `I` with `j` elements.

*Proof.* The matrices lie in the double coset, and two different ones lie in different cosets: the coset determines the
diagonal, so it determines `I`, and then it determines the other entries modulo `ϖ`. So it is enough to compare the
numbers. The number of the matrices is the sum in the last statement, which is another form of TauCeti's formula
`TauCeti.gaussianBinomial_eq_sum_powersetCard`.
-/

@[expose] public section

open IsLocalRing Matrix TauCeti HeckeRing.GLn

namespace Functoriality

section Inversions

variable {n : ℕ}

/-- The places `(a, b)` above the diagonal of a matrix with `a ∈ I` and `b ∉ I`. -/
abbrev InversionPlace (I : Finset (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I}

/-- The number of pairs `a < b` in a finite set. -/
private theorem sum_card_filter_lt (I : Finset (Fin n)) : ∑ a ∈ I, (I.filter (a < ·)).card = I.card.choose 2 := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert m I hm ih =>
    have hmI : m ∉ I := fun h ↦ lt_irrefl _ (hm m h)
    have h₁ : (insert m I).filter (m < ·) = I := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl m), Finset.filter_true_of_mem hm]
    have h₂ : ∀ a ∈ I, (insert m I).filter (a < ·) = I.filter (a < ·) := fun a ha ↦ by
      rw [Finset.filter_insert, ite_eq_right (hm a ha).asymm]
    rw [Finset.sum_insert hmI, h₁, Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card (h₂ a ha), ih,
      Finset.card_insert_of_notMem hmI, Nat.choose_succ_succ' I.card 1, Nat.choose_one_right]

/-- The number of places `(a, b)` above the diagonal with `a ∈ I` and `b ∉ I`, in terms of the sum of the elements of
`I`. -/
theorem card_inversionPlace_add_choose (I : Finset (Fin n)) :
    Fintype.card (InversionPlace I) + I.card.choose 2 = ∑ a ∈ I, (n - 1 - a) := by
  have h : Fintype.card (InversionPlace I) = ∑ a ∈ I, ((Finset.Ioi a).filter (· ∉ I)).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
      ← Finset.sum_subset (Finset.subset_univ I) fun a _ ha ↦ by simp [ha]]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp [ha]
  have h' (a : Fin n) : (Finset.Ioi a).filter (¬ · ∉ I) = I.filter (a < ·) := by
    ext b
    simp [and_comm]
  rw [h, ← sum_card_filter_lt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Fin.card_Ioi, ← Finset.card_filter_add_card_filter_not (s := Finset.Ioi a) (· ∉ I), h']

/-- **The Gaussian binomial coefficient counts the subsets by inversions**: `[n, j]_q` is the sum of the powers
`q ^ #{(a, b) | a < b, a ∈ I, b ∉ I}` over the subsets `I` of `{1, …, n}` with `j` elements. -/
theorem sum_pow_card_inversionPlace {S : Type*} [Semiring S] (q : S) (n j : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, q ^ Fintype.card (InversionPlace I) =
      gaussianBinomial q n j := by
  -- the numbers `0, …, n - 1` in the opposite order
  let e : Fin n ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding
  have he : Finset.range n = Finset.univ.map e := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [gaussianBinomial_eq_sum_powersetCard, he, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun I hI ↦ congrArg (q ^ ·) (Nat.eq_sub_of_add_eq ?_)
  rw [← (Finset.mem_powersetCard.mp hI).2, card_inversionPlace_add_choose]
  refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) (Finset.sum_map I e fun a ↦ a).symm
  simp [e, Nat.sub_sub, add_comm]

/-- The index set of the representatives: a set `I` of `j` rows and a function on the places `(a, b)` with `a < b`,
`a ∈ I` and `b ∉ I`. -/
abbrev MinusculeIndex (n j : ℕ) (k : Type*) : Type _ :=
  Σ I : ↥((Finset.univ : Finset (Fin n)).powersetCard j), (InversionPlace I.1 → k)

/-- A sum over the index set of a function that depends only on the set of rows. -/
theorem sum_minusculeIndex {k M : Type*} [Fintype k] [AddCommMonoid M] {j : ℕ} (f : Finset (Fin n) → M) :
    ∑ c : MinusculeIndex n j k, f c.1.1 =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, Fintype.card k ^ Fintype.card (InversionPlace I) • f I := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard j)]
  exact Fintype.sum_congr _ _ fun I ↦ by simp

/-- The number of elements of the index set is a Gaussian binomial coefficient. -/
private theorem card_minusculeIndex (n j : ℕ) (k : Type*) [Fintype k] :
    Fintype.card (MinusculeIndex n j k) = gaussianBinomial (Fintype.card k) n j := by
  have h := sum_minusculeIndex (n := n) (k := k) (j := j) (M := ℕ) fun _ ↦ 1
  simp only [smul_eq_mul, mul_one] at h
  rw [← sum_pow_card_inversionPlace, ← h, Fintype.card_eq_sum_ones]

end Inversions

section Representatives

variable {A : Type*} [CommRing A] {n : ℕ} {I : Finset (Fin n)}

/-- The matrix with the entries `x` at the places `(a, b)` with `a < b`, `a ∈ I` and `b ∉ I`, and with the entry `0` at
all other places. -/
def inversionMatrix (I : Finset (Fin n)) (x : InversionPlace I → A) : Matrix (Fin n) (Fin n) A :=
  of fun a b ↦ if h : a < b ∧ a ∈ I ∧ b ∉ I then x ⟨(a, b), h⟩ else 0

/-- The product of the matrices `1 + inversionMatrix I x` and `1 + inversionMatrix I y` is the matrix for `x + y`. -/
private theorem one_add_inversionMatrix_mul (x y : InversionPlace I → A) :
    (1 + inversionMatrix I x) * (1 + inversionMatrix I y) = 1 + inversionMatrix I (x + y) := by
  have h₀ : inversionMatrix I x * inversionMatrix I y = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c ∈ I <;> simp [inversionMatrix, hc]
  have h₁ : inversionMatrix I (x + y) = inversionMatrix I x + inversionMatrix I y := by
    ext a b
    by_cases h : a < b ∧ a ∈ I ∧ b ∉ I <;> simp [inversionMatrix, h]
  rw [add_mul, mul_add, mul_add, h₀, h₁, one_mul, mul_one, one_mul, add_zero, add_assoc, add_comm (inversionMatrix I y)]

/-- The matrix `inversionMatrix I 0` is `0`. -/
private theorem inversionMatrix_zero : inversionMatrix I (0 : InversionPlace I → A) = 0 := by
  ext a b
  simp [inversionMatrix]

/-- The unipotent upper triangular matrix with the entries `x` at the places `(a, b)` with `a < b`, `a ∈ I` and
`b ∉ I`. -/
def inversionUnipotent (I : Finset (Fin n)) (x : InversionPlace I → A) : GL (Fin n) A where
  val := 1 + inversionMatrix I x
  inv := 1 + inversionMatrix I (-x)
  val_inv := by rw [one_add_inversionMatrix_mul, add_neg_cancel, inversionMatrix_zero, add_zero]
  inv_val := by rw [one_add_inversionMatrix_mul, neg_add_cancel, inversionMatrix_zero, add_zero]

/-- The quotient of two matrices `inversionUnipotent I x` and `inversionUnipotent I y` belongs to the difference
`y - x`. -/
private theorem inversionUnipotent_inv_mul (x y : InversionPlace I → A) :
    (inversionUnipotent I x)⁻¹ * inversionUnipotent I y = inversionUnipotent I (y - x) :=
  Units.ext ((one_add_inversionMatrix_mul (-x) y).trans (by rw [neg_add_eq_sub]; rfl))

/-- The matrix `inversionUnipotent I x` is natural in the ring. -/
private theorem map_inversionUnipotent {B : Type*} [CommRing B] (f : A →+* B) (x : InversionPlace I → A) :
    GeneralLinearGroup.map f (inversionUnipotent I x) = inversionUnipotent I (f ∘ x) := by
  ext a b
  rw [GeneralLinearGroup.map_apply]
  by_cases h : a < b ∧ a ∈ I ∧ b ∉ I <;> simp [inversionUnipotent, inversionMatrix, h, Matrix.one_apply, apply_ite f]

/-- The matrix `inversionUnipotent I x` is upper triangular. -/
theorem inversionUnipotent_mem_upperTriangularGroup (x : InversionPlace I → A) :
    inversionUnipotent I x ∈ upperTriangularGroup (Fin n) A :=
  UpperTriangularGroup.mem_iff.mpr fun a b (h : b < a) ↦ by
    simp [inversionUnipotent, inversionMatrix, h.ne', h.not_gt]

/-- The upper triangular matrix with the diagonal entries `π` in the rows of `I` and `1` in the other rows, and with the
entries `x` at the places `(a, b)` with `a < b`, `a ∈ I` and `b ∉ I`. -/
def minusculeRepresentative (π : Aˣ) (I : Finset (Fin n)) (x : InversionPlace I → A) :
    upperTriangularGroup (Fin n) A :=
  ⟨inversionUnipotent I x, by exact inversionUnipotent_mem_upperTriangularGroup x⟩ *
    UpperTriangularGroup.diagonalHom fun i ↦ if i ∈ I then π else 1

/-- The matrix `minusculeRepresentative π I x` is the product of a unipotent and a diagonal matrix. -/
theorem coe_minusculeRepresentative (π : Aˣ) (x : InversionPlace I → A) :
    (minusculeRepresentative π I x : GL (Fin n) A) =
      inversionUnipotent I x * GeneralLinearGroup.diagonal fun i ↦ if i ∈ I then π else 1 := by
  rw [minusculeRepresentative, Subgroup.coe_mul, UpperTriangularGroup.coe_diagonalHom]

/-- The diagonal of `minusculeRepresentative π I x` has the entry `π` in the rows of `I` and `1` in the other rows. -/
@[simp]
theorem diag_minusculeRepresentative (π : Aˣ) (x : InversionPlace I → A) :
    UpperTriangularGroup.diag (minusculeRepresentative π I x) = fun i ↦ if i ∈ I then π else 1 := by
  have h : UpperTriangularGroup.diag ⟨_, inversionUnipotent_mem_upperTriangularGroup x⟩ = 1 := by
    refine funext fun i ↦ Units.ext ((UpperTriangularGroup.diag_apply_val _ i).trans ?_)
    simp [inversionUnipotent, inversionMatrix]
  rw [minusculeRepresentative, map_mul, h, one_mul, UpperTriangularGroup.diag_diagonalHom]

end Representatives

section Cosets

open DoubleCoset
open scoped Pointwise

/-- A finite family of elements of a double coset `H g K` that lie in distinct cosets of `K` and that is as large as the
number of cosets in the double coset is a system of representatives. -/
private theorem isCosetSystem_of_relIndex_eq {G ι : Type*} [Group G] {H K : Subgroup G} {g : G} {reps : ι → G}
    (hmem : ∀ i, reps i ∈ doubleCoset g H K) (hinj : Function.Injective fun i ↦ (reps i : G ⧸ K))
    (hcard : (ConjAct.toConjAct g • K).relIndex H = Nat.card ι) (h₀ : Nat.card ι ≠ 0) :
    H.IsCosetSystem K g reps := by
  have h := (Subgroup.isCosetSystem_out_mul H K g).natCard_eq.symm.trans
    ((Subgroup.isCosetSystem_out_mul H K g).natCard_eq_relIndex.trans hcard)
  have : Finite ι := Nat.finite_of_card_ne_zero h₀
  have hfin : (QuotientGroup.mk '' doubleCoset g H K : Set (G ⧸ K)).Finite :=
    Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (h.trans_ne h₀))
  refine Subgroup.isCosetSystem_iff_injective_and_range_eq.mpr ⟨hinj, Set.eq_of_subset_of_ncard_le ?_ ?_ hfin⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, hmem i, rfl⟩
  · rw [← Nat.card_coe_set_eq, h, Set.ncard_range_of_injective hinj]

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- The representatives lie in the double coset of the diagonal matrix `diag(π, …, π, 1, …, 1)`. -/
private theorem minusculeRepresentative_mem_doubleCoset {I : Finset (Fin n)} {j : ℕ} (hI : I.card = j)
    (x : InversionPlace I → R) :
    (minusculeRepresentative π I (algebraMap R K ∘ x) : GL (Fin n) K) ∈
      doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  -- a permutation that sends `I` to the first `j` indices
  have hj : Fintype.card {i // i ∈ I} = Fintype.card {i : Fin n // (i : ℕ) < j} := by
    rw [Fintype.card_coe, hI, Fintype.card_subtype, Fin.card_filter_val_lt,
      min_eq_right (hI.symm.trans_le (Finset.card_le_univ I) |>.trans_eq (Fintype.card_fin n))]
  let s : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq hj).extendSubtype
  have hs (i : Fin n) : (s i : ℕ) < j ↔ i ∈ I :=
    ⟨fun h ↦ by_contra fun hi ↦ (Fintype.equivOfCardEq hj).extendSubtype_not_mem i hi h,
      (Fintype.equivOfCardEq hj).extendSubtype_mem i⟩
  -- the permutation matrix is integral
  have hP : permutationGL s⁻¹ ∈ integralGL R K (Fin n) := ⟨permutationGL s⁻¹, map_permutationGL _ _⟩
  refine mem_doubleCoset.mpr ⟨_, mul_mem ⟨inversionUnipotent I x, rfl⟩ hP, _, inv_mem hP, ?_⟩
  rw [coe_minusculeRepresentative, minusculeDiag_def, mul_assoc, mul_assoc, ← mul_assoc (permutationGL s⁻¹),
    permutationGL_mul_diagGL_mul_inv, inv_inv, map_inversionUnipotent]
  simp only [hs]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- If two representatives lie in the same coset, then the first set of rows is contained in the second one. -/
private theorem subset_of_inv_mul_mem (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {I I' : Finset (Fin n)}
    {x : InversionPlace I → K} {x' : InversionPlace I' → K}
    (h : (minusculeRepresentative π I x : GL (Fin n) K)⁻¹ * minusculeRepresentative π I' x' ∈
      integralGL R K (Fin n)) : I ⊆ I' := by
  intro i hi
  by_contra hi'
  obtain ⟨g, hg⟩ := h
  -- the diagonal entry of the quotient is `π⁻¹`, and this is not integral
  have h₁ : algebraMap R K (g.val i i) = (π : K)⁻¹ := by
    have h₂ := congrFun (map_mul UpperTriangularGroup.diag (minusculeRepresentative π I x)⁻¹
      (minusculeRepresentative π I' x')) i
    rw [map_inv, diag_minusculeRepresentative, diag_minusculeRepresentative] at h₂
    have h₃ := (UpperTriangularGroup.diag_apply_val _ i).symm.trans (congrArg Units.val h₂)
    refine ((GeneralLinearGroup.map_apply (algebraMap R K) i i g).symm.trans
      (congrArg (fun u : GL (Fin n) K ↦ u.val i i) hg)).trans (h₃.trans ?_)
    simp [hi, hi']
  refine hϖ.not_isUnit (IsUnit.of_mul_eq_one (g.val i i)
    (TauCeti.IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ ?_))
  rw [map_mul, h₁, hπ, map_one, mul_inv_cancel₀ π.ne_zero]

/-- If two representatives with the same set of rows lie in the same coset, then their entries are congruent. -/
private theorem residue_eq_of_inv_mul_mem (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {I : Finset (Fin n)}
    {x x' : InversionPlace I → R}
    (h : (minusculeRepresentative π I (algebraMap R K ∘ x) : GL (Fin n) K)⁻¹ *
      minusculeRepresentative π I (algebraMap R K ∘ x') ∈ integralGL R K (Fin n)) (p : InversionPlace I) :
    residue R (x p) = residue R (x' p) := by
  obtain ⟨g, hg⟩ := h
  -- the entry of the quotient at the place `p` is `π⁻¹ (x' p - x p)`
  have h₁ : algebraMap R K (g.val p.1.1 p.1.2) = (π : K)⁻¹ * (algebraMap R K (x' p) - algebraMap R K (x p)) := by
    refine ((GeneralLinearGroup.map_apply (algebraMap R K) _ _ g).symm.trans
      (congrArg (fun u : GL (Fin n) K ↦ u.val p.1.1 p.1.2) hg)).trans ?_
    rw [coe_minusculeRepresentative, coe_minusculeRepresentative, _root_.mul_inv_rev, mul_assoc,
      ← mul_assoc (inversionUnipotent I _)⁻¹, inversionUnipotent_inv_mul, ← map_inv, Units.val_mul, Units.val_mul,
      GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply, diagonal_mul, mul_diagonal]
    simp [inversionUnipotent, inversionMatrix, p.2, p.2.1.ne]
  have h₂ : ϖ * g.val p.1.1 p.1.2 = x' p - x p :=
    TauCeti.IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ (by
      rw [map_mul, h₁, hπ, mul_inv_cancel_left₀ π.ne_zero, map_sub])
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← h₂, map_mul, (residue_eq_zero_iff ϖ).mpr hϖ.not_isUnit, zero_mul]

/-- **Representatives of the cosets in a minuscule double coset.** Let `R` be a discrete valuation ring with a finite
residue field and with a uniformizer `ϖ`, and let `K` be a field that contains `R`. The double coset of
`diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, is the disjoint union of the cosets of `GL_n(R)` with the following
upper triangular representatives: the diagonal has the entries `ϖ` in a set `I` of `j` rows and `1` in the other rows,
and the entry at a place `(a, b)` with `a < b`, `a ∈ I` and `b ∉ I` runs through representatives of the residue field;
all other entries are `0`. -/
theorem isCosetSystem_minusculeRepresentative [Finite (ResidueField R)] (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {s : ResidueField R → R} (hs : ∀ x, residue R (s x) = x) {j : ℕ} (hj : j ≤ n) :
    (integralGL R K (Fin n)).IsCosetSystem (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun c : MinusculeIndex n j (ResidueField R) ↦
        (minusculeRepresentative π c.1.1 (algebraMap R K ∘ s ∘ c.2) : GL (Fin n) K) := by
  have := Fintype.ofFinite (ResidueField R)
  have : Nonempty (MinusculeIndex n j (ResidueField R)) :=
    have ⟨I, hI⟩ := Finset.powersetCard_nonempty.mpr (hj.trans_eq (Finset.card_fin n).symm)
    ⟨⟨⟨I, hI⟩, 0⟩⟩
  have hI (I : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) : I.1.card = j := (Finset.mem_powersetCard.mp I.2).2
  refine isCosetSystem_of_relIndex_eq (fun c ↦ minusculeRepresentative_mem_doubleCoset (hI c.1) _) ?_ ?_
    Nat.card_pos.ne'
  · rintro ⟨I, f⟩ ⟨I', f'⟩ h
    have h := QuotientGroup.eq.mp h
    obtain rfl : I = I' := Subtype.ext
      (Finset.eq_of_subset_of_card_le (subset_of_inv_mul_mem hϖ hπ h) ((hI I').trans (hI I).symm).le)
    refine congrArg (Sigma.mk I) (funext fun p ↦ ?_)
    rw [← hs (f p), ← hs (f' p)]
    exact residue_eq_of_inv_mul_mem hϖ hπ h p
  · rw [Nat.card_eq_fintype_card, card_minusculeIndex, ← Nat.card_eq_fintype_card, ← degree_minusculeCoset hϖ hπ hj,
      minusculeCoset_def, HeckeCoset.degree_mk]

end Cosets

end Functoriality
