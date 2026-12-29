/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.CapelliIdeal
public import Functoriality.Lemmas.BoundedWidth.FunctorValues
public import Functoriality.Lemmas.BoundedWidth.SpectralSequence
public import Functoriality.Lemmas.TableauxLowerBounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Large irreducible representations of symmetric groups in spectral sequences

This file proves Theorem 24.14. Let `V` be a representation of a group `Z` over an algebraically closed field `k` of
characteristic zero, of dimension `2 * r` and with an invariant nondegenerate symmetric form. Let `T` be an additive
functor from representations of `Z` to graded vector spaces that is not zero on the trivial representation. The
symmetric group `S_n` acts on `T (V^{⊗ n})`. The theorem says that for infinitely many `n` this representation contains
an irreducible representation of dimension about `r ^ n` that survives in every spectral sequence of a certain form. In
these spectral sequences the column of filtration index zero is `T (V^{⊗ n})`, and the other columns are induced from
the representations `T (V^{⊗ m}) ⊠ W` of subgroups `S_m × S_a`, with a shift of the total degree by at least two.

## Main results

* `exists_isExtremalPartition` is the first part. For `M > r` consider the partitions `ν` with at most `r` rows and
  first row at most `M`, and the least degree `b` in which some `T (S_ν V)` is not zero. Then `T (S_μ V)` is not zero in
  degree `b` for a partition `μ` with `M - i ≤ μ_i ≤ M` for `i = 1, …, r`. Such partitions are called extremal
  (`IsExtremalPartition`). The Specht module of an extremal partition of `n` has dimension at least
  `r ^ n / (n + 1) ^ C`, with a constant `C = widthExponent r` that depends only on `r`
  (`IsNearRectangle.pow_le_mul_finrank_spechtModule`).
* `exists_infinite_forall_isSubquotientOf_limit` contains the second and the third part. For infinitely many `n` a
  Specht module of this dimension occurs in the limit of every spectral sequence as above. If `c < r` and `n` is large,
  then no power of the ideal `capelliIdeal (MonoidAlgebra k Γ) ((c ^ n) ^ 2 + 1)` annihilates the limit.
* The statements for a given extremal partition `μ` are more flexible. The Specht module of `μ` occurs in the limit of
  every spectral sequence as above (`IsExtremalPartition.isSubquotientOf_limit`). It also occurs in the cohomology of an
  object with a finite filtration whose graded pieces have the form above, if only the long exact sequences are given.
  The filtration can be decreasing or increasing (`IsExtremalPartition.isSubquotientOf_of_decreasingFiltration`,
  `IsExtremalPartition.isSubquotientOf_of_increasingFiltration`).
* `exists_isExtremalPartition_pow_lt_finrank`: for `c < r` there are extremal partitions `μ` of arbitrarily large
  numbers `n` for which the dimension of the Specht module is greater than `c ^ n`. Then no power of the ideal
  `capelliIdeal (MonoidAlgebra k Γ) ((c ^ n) ^ 2 + 1)` annihilates a representation in which this Specht module occurs
  (`exists_mem_capelliIdeal_pow_of_isSubquotientOf_spechtRep`).

## The setting

* `Z` is an arbitrary group, and the functor `T` is defined on an arbitrary class `P` of representations of `Z` that
  contains the tensor powers of `V` and is stable under direct summands. The representations in `P` need not be
  completely reducible. The reason is that `exists_sum_comp_eq_id_schurRep` gives maps between the representations
  `S_μ V` that commute with all isometries of `V`. If `P` is the class of the finite-dimensional algebraic
  representations of an algebraic group, one obtains the theorem for this group, reductive or not; see
  `Functoriality.Lemmas.BoundedWidth.AlgebraicRepresentations`.
* The functor `T` is given by its parts `T j` for the degrees `j : ℤ`. The theorem needs that for every `n` the degrees
  in which `T (V^{⊗ n})` is not zero are bounded below. This holds if `T (V^{⊗ n})` has finite total dimension; see
  `Functoriality.Lemmas.BoundedWidth.FunctorValues`. The trivial representation appears as `V^{⊗ 0}`.
* The spectral sequences are described by `InducedSpectralSequence (tensorValue hP T) π H`, where `π : Γ → S_n` is
  surjective and `H` is the limit. The spectral sequence of a complex with a finite filtration is an example; see
  `Functoriality.Lemmas.BoundedWidth.FilteredComplexes`.
* The infinite set of the numbers `n` depends only on `V` and `T`, but not on `Γ`, `π`, `H` or the spectral sequence.

The lower bound for the dimensions of the Specht modules is proved in `Functoriality.Lemmas.TableauxLowerBounds`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open CategoryTheory Filter Function Module TauCeti YoungDiagram

universe u v v' v'' w w' w''

namespace Functoriality

/-! ### Dimensions -/

section Dimension

/-- The exponent of the polynomial factor in the lower bound for the dimensions of the Specht modules of nearly
rectangular partitions with `r` rows, see `IsNearRectangle.pow_le_mul_finrank_spechtModule`. It depends only on `r`. -/
noncomputable def widthExponent (r : ℕ) : ℕ :=
  (exists_pow_le_mul_finrank_spechtModule_of_near_rectangle.{0} r).choose

/-- A nearly rectangular partition of width `M > r` has exactly `r` rows. -/
theorem IsNearRectangle.card_parts_eq {r M n : ℕ} {μ : n.Partition} (h : IsNearRectangle r M μ) (hM : r < M) :
    μ.parts.card = r := by
  refine le_antisymm h.1 ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  have := (h.2 (r - 1) (by omega)).2
  have : 0 < (ofPartition μ).rowLen (r - 1) := by omega
  rw [rowLen_ofPartition_pos_iff] at this
  omega

/-- The first row of a nearly rectangular partition of width `M` has at most `M` elements. -/
theorem IsNearRectangle.rowLen_zero_le {r M n : ℕ} {μ : n.Partition} (h : IsNearRectangle r M μ) :
    (ofPartition μ).rowLen 0 ≤ M := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := mt rowLen_ofPartition_pos_iff.1 (not_lt.2 h.1)
    omega
  · exact (h.2 0 hr).1

/-- The size of a nearly rectangular partition of width `M` with `r > 0` rows is at least `M - 1`. -/
theorem IsNearRectangle.le_add_one {r M n : ℕ} {μ : n.Partition} (h : IsNearRectangle r M μ) (hr : 0 < r) :
    M ≤ n + 1 := by
  have h1 := (h.2 0 hr).2
  have h2 := (ofPartition μ).rowLen_le_card 0
  rw [card_ofPartition] at h2
  omega

/-- **Specht modules of nearly rectangular partitions are large.** The dimension of the Specht module of a nearly
rectangular partition of `n` with `r` rows and width `M > r` is at least `r ^ n / (n + 1) ^ widthExponent r`. For
example, this holds for the rectangle with `r` rows of length `M`.

Used for Theorems 24.14, 25.4 and 28.10. -/
theorem IsNearRectangle.pow_le_mul_finrank_spechtModule {r M n : ℕ} {μ : n.Partition} (h : IsNearRectangle r M μ)
    (hM : r < M) (R : Type*) [CommRing R] [Nontrivial R] :
    r ^ n ≤ (n + 1) ^ widthExponent r * finrank R (spechtModule (R := R) μ) := by
  rw [finrank_spechtModule, ← finrank_spechtModule (R := ℚ)]
  exact (exists_pow_le_mul_finrank_spechtModule_of_near_rectangle.{0} r).choose_spec n M μ (h.card_parts_eq hM) h.2 ℚ

/-- If `c < r`, then a number `L` with `r ^ n ≤ (n + 1) ^ C * L` is greater than `c ^ n` for all large `n`. -/
private theorem exists_forall_pow_lt_of_pow_le_mul {c r : ℕ} (h : c < r) (C : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ L : ℕ, r ^ n ≤ (n + 1) ^ C * L → c ^ n < L := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le c).trans_lt h
  -- `n ^ C * (c / r) ^ n` tends to zero
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one C (r := (c / r : ℝ)) (by positivity)
    ((div_lt_one hr).2 (by exact_mod_cast h))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show (0 : ℝ) < (2 ^ C)⁻¹ by positivity))
  refine ⟨max n₀ 1, fun n hn L hL ↦ ?_⟩
  by_contra! hLc
  have h1 := hn₀ n (le_of_max_le_left hn)
  have h2 : (n + 1 : ℝ) ^ C ≤ 2 ^ C * n ^ C := by
    rw [← mul_pow]
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    gcongr
    linarith
  have h3 : (r : ℝ) ^ n ≤ (n + 1) ^ C * c ^ n := by exact_mod_cast hL.trans (Nat.mul_le_mul_left _ hLc)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
  nlinarith [show (0 : ℝ) ≤ c ^ n by positivity]

/-- **Specht modules of nearly rectangular partitions, exponential comparison.** If `c < r`, then for all large `n` the
Specht module of every nearly rectangular partition of `n` with `r` rows and width `M > r` has dimension greater than
`c ^ n`. The bound for `n` depends only on `c` and `r`. -/
theorem exists_forall_pow_lt_finrank_spechtModule {c r : ℕ} (h : c < r) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : ℕ) (μ : n.Partition), r < M → IsNearRectangle r M μ →
      ∀ (R : Type*) [CommRing R] [Nontrivial R], c ^ n < finrank R (spechtModule (R := R) μ) := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_pow_lt_of_pow_le_mul h (widthExponent r)
  exact ⟨n₀, fun n hn M μ hM hμ R _ _ ↦ hn₀ n hn _ (hμ.pow_le_mul_finrank_spechtModule hM R)⟩

/-- **No power of the Capelli ideal annihilates a representation with a large constituent.** Let `π : Γ → S_n` be a
surjective homomorphism, and suppose that the Specht module of `μ`, inflated along `π`, is a subquotient of a
representation `ξ` of `Γ`. If the dimension of the Specht module is greater than `N`, then no power of the ideal of
`k[Γ]` that the values of the Capelli polynomial in `N ^ 2 + 1` alternating variables generate annihilates `ξ`.

Used for Theorems 24.14, 25.2, 27.14 and 29.1. -/
theorem exists_mem_capelliIdeal_pow_of_isSubquotientOf_spechtRep {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {n N : ℕ} {μ : n.Partition} (hN : N < finrank k (spechtModule (R := k) μ)) {Γ : Type*} [Group Γ]
    {π : Γ →* Equiv.Perm (Fin n)} (hπ : Surjective π) {X : Type*} [AddCommGroup X] [Module k X]
    {ξ : Representation k Γ X} (h : IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) ξ) (m : ℕ) :
    ∃ a ∈ capelliIdeal (MonoidAlgebra k Γ) (N ^ 2 + 1) ^ m, ξ.asAlgebraHom a ≠ 0 := by
  have := isIrreducible_spechtRep_comp (k := k) hπ μ
  exact exists_mem_capelliIdeal_pow_asAlgebraHom_ne_zero h
    (Nat.succ_le_of_lt (Nat.pow_lt_pow_left hN two_ne_zero)) m

end Dimension

/-! ### Extremal partitions -/

section Extremal

variable {k : Type u} [Field k] [CharZero k] {Z : Type*} [Group Z] {V : Type w} [AddCommGroup V] [Module k V]
  {ρ : Representation k Z V} {P : ObjectProperty (Rep.{max u w} k Z)} (hP : ∀ n, P (Rep.of (ρ.tensorPower n)))
  (T : ℤ → P.FullSubcategory ⥤ ModuleCat.{w'} k)

/-- The representation of `S_n` on the part of degree `j` of `T (V^{⊗ n})`: the permutations of the factors act on
`V^{⊗ n}`, and one applies the functor to this action. -/
noncomputable abbrev tensorValue (n : ℕ) (j : ℤ) : Rep.{w'} k (Equiv.Perm (Fin n)) :=
  Rep.of (valueRep (T j) (tensorPowerPerm hP n))

variable [P.IsStableUnderRetracts]

/-- Let `M` and `r` be natural numbers. A partition `μ` of `n` is *extremal* in degree `b`, for the rectangle with `r`
rows and width `M`, if `b` is the least degree in which `T (S_ν V)` is not zero for some partition `ν` in this
rectangle, `T (S_μ V)` is not zero in degree `b`, and the row lengths `μ₁, …, μ_r` satisfy `M - i ≤ μ_i ≤ M`. -/
structure IsExtremalPartition (r M : ℕ) {n : ℕ} (μ : n.Partition) (b : ℤ) : Prop where
  /-- The degree is the least one for the rectangle. -/
  isLeast : IsLeast (rectangleDegrees hP T r M) b
  /-- The degree occurs for the partition. -/
  nontrivial : Nontrivial ((T b).obj (schurObj hP μ))
  /-- The partition is nearly rectangular. -/
  isNearRectangle : IsNearRectangle r M μ

variable {hP T} {r M n : ℕ} {μ : n.Partition} {b : ℤ}

variable [∀ j, (T j).Additive]

/-- **Extremal partitions occur in the limit.** Let `μ` be an extremal partition of `n` in degree `b`, for a rectangle
with `r` rows. Then the Specht module of `μ`, inflated along a surjective homomorphism `π : Γ → S_n`, is a subquotient
of the limit in degree `b` of every spectral sequence whose column of filtration index zero is `T (V^{⊗ n})` and whose
other columns are induced from `T (V^{⊗ m}) ⊠ W` with shifts by at least two.

Used for Theorems 24.14 and 27.14. -/
theorem IsExtremalPartition.isSubquotientOf_limit (h : IsExtremalPartition hP T r M μ b) {Γ : Type*} [Group Γ]
    {π : Γ →* Equiv.Perm (Fin n)} (hπ : Surjective π) {H : ℤ → FilteredObject (Rep.{w''} k Γ) ℤᵒᵖ}
    (𝓔 : InducedSpectralSequence (tensorValue hP T) π H) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (H b).X.ρ := by
  refine 𝓔.isSubquotientOf_limit hπ ((nontrivial_schurObj_iff hP (T b) μ).1 h.nontrivial) fun m ν j h1 h2 h3 ↦ ?_
  exact h.isLeast.2 ⟨m, ν, h1.trans h.isNearRectangle.1, h2.trans h.isNearRectangle.rowLen_zero_le,
    (nontrivial_schurObj_iff hP (T j) ν).2 h3⟩

/-- **Extremal partitions occur in the limit, for decreasing filtrations.** This is the variant of
`IsExtremalPartition.isSubquotientOf_limit` for a finite decreasing filtration that is given by long exact sequences
`⋯ → F (p + 1) j → F p j → G p j → F (p + 1) (j + 1) → ⋯`. Here `G 0` contains `T (V^{⊗ n})`, and the entries of `G p`
for `p > 0` are induced from `T (V^{⊗ m}) ⊠ W` with shifts by at least two. Only the entries of degree `b + 1`
matter. -/
theorem IsExtremalPartition.isSubquotientOf_of_decreasingFiltration (h : IsExtremalPartition hP T r M μ b) {Γ : Type*}
    [Group Γ] {π : Γ →* Equiv.Perm (Fin n)} (hπ : Surjective π) {F G : ℕ → ℤ → Type*} [∀ p j, AddCommGroup (F p j)]
    [∀ p j, Module k (F p j)] [∀ p j, AddCommGroup (G p j)] [∀ p j, Module k (G p j)]
    {φ : ∀ p j, Representation k Γ (F p j)} {γ : ∀ p j, Representation k Γ (G p j)}
    {i : ∀ p j, (φ (p + 1) j).IntertwiningMap (φ p j)} {q : ∀ p j, (φ p j).IntertwiningMap (γ p j)}
    {δ : ∀ p j, (γ p j).IntertwiningMap (φ (p + 1) (j + 1))} (hF : ∀ p j x, q p j x = 0 → ∃ y, i p j y = x)
    (hG : ∀ p j x, δ p j x = 0 → ∃ y, q p j y = x) {N : ℕ} (hN : Subsingleton (F (N + 1) (b + 1)))
    (hzero : IsSubquotientOf (W := tensorValue hP T n b) ((tensorValue hP T n b).ρ.comp π) (γ 0 b))
    (hinduced : ∀ p > 0, IsInducedEntry (tensorValue hP T) π (b + 1) (γ p (b + 1))) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (φ 0 b) :=
  isSubquotientOf_of_decreasingFiltration_of_isInducedEntry hF hG hN hzero hinduced hπ
    ((nontrivial_schurObj_iff hP (T b) μ).1 h.nontrivial) fun m ν j h1 h2 h3 ↦
      h.isLeast.2 ⟨m, ν, h1.trans h.isNearRectangle.1, h2.trans h.isNearRectangle.rowLen_zero_le,
        (nontrivial_schurObj_iff hP (T j) ν).2 h3⟩

/-- **Extremal partitions occur in the limit, for increasing filtrations.** This is the variant of
`IsExtremalPartition.isSubquotientOf_limit` for a finite increasing filtration with the steps `0, …, N` that is given by
long exact sequences. Only two degrees matter: `F p` stands for the cohomology of the step `p` in degree `b`, and `G p`
for the cohomology of the quotient of the step `p + 1` by the step `p` in degree `b - 1`. The long exact sequences
contain the exact sequences `G p → F p → F (p + 1)`. Here the step `0` contains `T (V^{⊗ n})`, and the `G p` are induced
from `T (V^{⊗ m}) ⊠ W` with shifts by at least two.

Used for Theorems 25.2, 27.14 and 29.1. -/
theorem IsExtremalPartition.isSubquotientOf_of_increasingFiltration (h : IsExtremalPartition hP T r M μ b) {Γ : Type*}
    [Group Γ] {π : Γ →* Equiv.Perm (Fin n)} (hπ : Surjective π) {F G : ℕ → Type*} [∀ p, AddCommGroup (F p)]
    [∀ p, Module k (F p)] [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {φ : ∀ p, Representation k Γ (F p)}
    {γ : ∀ p, Representation k Γ (G p)} {δ : ∀ p, (γ p).IntertwiningMap (φ p)}
    {i : ∀ p, (φ p).IntertwiningMap (φ (p + 1))} {N : ℕ} (hF : ∀ p < N, ∀ x, i p x = 0 → ∃ y, δ p y = x)
    (hzero : IsSubquotientOf (W := tensorValue hP T n b) ((tensorValue hP T n b).ρ.comp π) (φ 0))
    (hinduced : ∀ p < N, IsInducedEntry (tensorValue hP T) π (b - 1) (γ p)) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (φ N) :=
  isSubquotientOf_of_increasingFiltration_of_isInducedEntry hF hzero hinduced hπ
    ((nontrivial_schurObj_iff hP (T b) μ).1 h.nontrivial) fun m ν j h1 h2 h3 ↦
      h.isLeast.2 ⟨m, ν, h1.trans h.isNearRectangle.1, h2.trans h.isNearRectangle.rowLen_zero_le,
        (nontrivial_schurObj_iff hP (T j) ν).2 h3⟩

end Extremal

/-! ### The theorem -/

section Theorem

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z : Type*} [Group Z] {V : Type w} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {ρ : Representation k Z V} {P : ObjectProperty (Rep.{max u w} k Z)}
  [P.IsStableUnderRetracts] (hP : ∀ n, P (Rep.of (ρ.tensorPower n))) (T : ℤ → P.FullSubcategory ⥤ ModuleCat.{w'} k)
  [∀ j, (T j).Additive] {β : LinearMap.BilinForm k V} {r : ℕ}

/-- **Theorem 24.14, first part.** Let `V` be a representation of dimension `2 * r` of a group, with an invariant
nondegenerate symmetric form, over an algebraically closed field of characteristic zero. Let `T` be an additive functor
to graded vector spaces that is not zero on the trivial representation `V^{⊗ 0}`, and suppose that the degrees in which
`T (V^{⊗ n})` is not zero are bounded below for every `n`. Let `M > r`, and let `b` be the least degree in which
`T (S_ν V)` is not zero for some partition `ν` with at most `r` rows and first row at most `M`. Then there is a
partition `μ` of some `n` such that `T (S_μ V)` is not zero in degree `b` and `M - i ≤ μ_i ≤ M` for `i = 1, …, r`. The
dimension of the Specht module of `μ` is at least `r ^ n / (n + 1) ^ C`, where `C = widthExponent r` depends only on
`r`.

The assumptions are weaker than in the paper, which takes `r ≥ 2` and a `k`-linear functor from the algebraic
representations of a reductive group to finite-dimensional graded vector spaces. The section on the setting at the
beginning of this file explains how to get this case.

Used for Theorem 27.14. -/
theorem exists_isExtremalPartition (hβ : Representation.IsInvariantForm ρ β) (hs : β.IsSymm) (hn : β.Nondegenerate)
    (hV : finrank k V = 2 * r) (h0 : ∃ j, Nontrivial ((T j).obj (tensorPowerObj hP 0)))
    (hb : ∀ n, BddBelow {j | Nontrivial ((T j).obj (tensorPowerObj hP n))}) {M : ℕ} (hM : r < M) :
    ∃ (n : ℕ) (μ : n.Partition) (b : ℤ), IsExtremalPartition hP T r M μ b ∧
      r ^ n ≤ (n + 1) ^ widthExponent r * finrank k (spechtModule (R := k) μ) := by
  obtain ⟨b, h1, n, μ, h2, h3⟩ := exists_isLeast_rectangleDegrees hP hβ hs hn hV h0 hb M
  exact ⟨n, μ, b, ⟨h1, h3, h2⟩, h2.pow_le_mul_finrank_spechtModule hM k⟩

/-- **Extremal partitions with large Specht modules.** Let `V` and `T` be as in `exists_isExtremalPartition`, and let
`c < r`. There are arbitrarily large numbers `n` with an extremal partition `μ` of `n` for which the dimension of the
Specht module is greater than `c ^ n`. This is the form of Theorem 24.14 for arguments by contradiction: the Specht
module of `μ` occurs in the limit of a spectral sequence or of a finite filtration as in
`IsExtremalPartition.isSubquotientOf_limit`, `IsExtremalPartition.isSubquotientOf_of_decreasingFiltration` and
`IsExtremalPartition.isSubquotientOf_of_increasingFiltration`, so by
`exists_mem_capelliIdeal_pow_of_isSubquotientOf_spechtRep` the limit is not annihilated by a power of the ideal that
belongs to `N = c ^ n`.

Used for Theorems 24.14, 25.2 and 29.1. -/
theorem exists_isExtremalPartition_pow_lt_finrank (hβ : Representation.IsInvariantForm ρ β) (hs : β.IsSymm)
    (hn : β.Nondegenerate) (hV : finrank k V = 2 * r) (h0 : ∃ j, Nontrivial ((T j).obj (tensorPowerObj hP 0)))
    (hb : ∀ n, BddBelow {j | Nontrivial ((T j).obj (tensorPowerObj hP n))}) {c : ℕ} (hc : c < r) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ M > r, ∃ (μ : n.Partition) (b : ℤ), IsExtremalPartition hP T r M μ b ∧
      c ^ n < finrank k (spechtModule (R := k) μ) := by
  obtain ⟨n₁, hn₁⟩ := exists_forall_pow_lt_finrank_spechtModule hc
  obtain ⟨n, μ, b, h, -⟩ := exists_isExtremalPartition hP T hβ hs hn hV h0 hb (M := r + n₀ + n₁ + 1) (by lia)
  have := h.isNearRectangle.le_add_one (Nat.zero_lt_of_lt hc)
  exact ⟨n, by lia, _, by lia, μ, b, h, hn₁ n (by lia) _ μ (by lia) h.isNearRectangle k⟩

/-- **Theorem 24.14, second and third part.** Let `V` and `T` be as in `exists_isExtremalPartition`, and let `r > 0`.
There is an infinite set `S` of natural numbers with the following properties. Let `n ∈ S`, let `π : Γ → S_n` be a
surjective homomorphism, and let `H` be the limit of a spectral sequence of representations of `Γ` as in
`InducedSpectralSequence`: the entries of filtration index zero contain `T (V^{⊗ n})`, and the other entries are
subquotients of finite direct sums of representations that are induced from `T (V^{⊗ m}) ⊠ W` on subgroups `S_m × S_a`,
with total degree raised by at least two.
* There are a partition `μ` of `n` and a degree `b`, which do not depend on `Γ`, `π` and `H`, such that the Specht
  module of `μ`, inflated along `π`, is a subquotient of `H b`. The dimension of this irreducible representation is at
  least `r ^ n / (n + 1) ^ C`, where `C = widthExponent r` depends only on `r`.
* Let `c < r`. If `n` is large, then no power of the two-sided ideal of the group algebra `k[Γ]` that the values of the
  Capelli polynomial `∑ σ, sgn σ • y₀ x_{σ 1} y₁ ⋯ x_{σ d} y_d` generate annihilates `H`. Here `d = c ^ (2 * n) + 1`,
  which is written as `(c ^ n) ^ 2 + 1`. By `capelliIdeal_monoidAlgebra` the values at elements of `Γ` generate the same
  ideal.

The assumptions on `V` and `T` are weaker than in the paper, as in `exists_isExtremalPartition`. The paper fixes one
group `Γ` for every `n`, and its representations `W` have finite dimension.

If the filtration of `H` is given by long exact sequences and not by a spectral sequence, then one can use
`exists_isExtremalPartition_pow_lt_finrank` instead. -/
theorem exists_infinite_forall_isSubquotientOf_limit (hβ : Representation.IsInvariantForm ρ β) (hs : β.IsSymm)
    (hn : β.Nondegenerate) (hV : finrank k V = 2 * r) (hr : 0 < r)
    (h0 : ∃ j, Nontrivial ((T j).obj (tensorPowerObj hP 0)))
    (hb : ∀ n, BddBelow {j | Nontrivial ((T j).obj (tensorPowerObj hP n))}) :
    ∃ S : Set ℕ, S.Infinite ∧
      (∀ n ∈ S, ∃ (μ : n.Partition) (b : ℤ),
        r ^ n ≤ (n + 1) ^ widthExponent r * finrank k (spechtModule (R := k) μ) ∧
        ∀ (Γ : Type v) [Group Γ] (π : Γ →* Equiv.Perm (Fin n)), Surjective π →
          ∀ (H : ℤ → FilteredObject (Rep.{w''} k Γ) ℤᵒᵖ),
            InducedSpectralSequence.{w'', u, w', v', v, v''} (tensorValue hP T) π H →
              IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (H b).X.ρ) ∧
      ∀ c < r, ∃ n₀, ∀ n ∈ S, n₀ ≤ n →
        ∀ (Γ : Type v) [Group Γ] (π : Γ →* Equiv.Perm (Fin n)), Surjective π →
          ∀ (H : ℤ → FilteredObject (Rep.{w''} k Γ) ℤᵒᵖ),
            InducedSpectralSequence.{w'', u, w', v', v, v''} (tensorValue hP T) π H →
              ∃ b, ∀ m, ∃ a ∈ capelliIdeal (MonoidAlgebra k Γ) ((c ^ n) ^ 2 + 1) ^ m,
                (H b).X.ρ.asAlgebraHom a ≠ 0 := by
  refine ⟨{n | ∃ M > r, ∃ (μ : n.Partition) (b : ℤ), IsExtremalPartition hP T r M μ b}, ?_, ?_, fun c hc ↦ ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    obtain ⟨n, hN, M, hM, μ, b, h, -⟩ :=
      exists_isExtremalPartition_pow_lt_finrank hP T hβ hs hn hV h0 hb hr (N + 1)
    exact ⟨n, ⟨M, hM, μ, b, h⟩, hN⟩
  · intro n ⟨M, hM, μ, b, h⟩
    exact ⟨μ, b, h.isNearRectangle.pow_le_mul_finrank_spechtModule hM k,
      fun Γ _ π hπ H 𝓔 ↦ h.isSubquotientOf_limit hπ 𝓔⟩
  · obtain ⟨n₀, hn₀⟩ := exists_forall_pow_lt_finrank_spechtModule hc
    exact ⟨n₀, fun n ⟨M, hM, μ, b, h⟩ hn Γ _ π hπ H 𝓔 ↦
      ⟨b, exists_mem_capelliIdeal_pow_of_isSubquotientOf_spechtRep (hn₀ n hn M μ hM h.isNearRectangle k) hπ
        (h.isSubquotientOf_limit hπ 𝓔)⟩⟩

end Theorem

end Functoriality
