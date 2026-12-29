/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.LocalRing.Herbrand.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.RingTheory.DiscreteValuationRing.Different
import TauCeti.RingTheory.DiscreteValuationRing.Inertia
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded
import TauCeti.RingTheory.LocalRing.RamificationGroup.ResidueDegree
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# The different and the last upper break

Let `A ⊆ B` be discrete valuation rings, where `A` is the ring of invariants of a finite group `G` that acts faithfully
on `B`, and suppose that the extension of residue fields is separable. Let `e` be the ramification index, `d` the
exponent of the different, `G_j` the ramification groups in the lower numbering and `G^v` those in the upper numbering
(`TauCeti.IsLocalRing.ramificationGroup` and `TauCeti.IsLocalRing.upperRamificationGroup`), and let `p` be the residue
characteristic. The main results are

* `ramificationIdx_mul_one_add_le`: if `G^v ≠ 1`, then `e (1 + (1 - 1/p) v) ≤ d + 1`;
* `one_add_mul_le_of_upperRamificationGroup_ne_bot`: if moreover `d < e c` for a natural number `c`, then
  `1 + (1 - 1/p) v ≤ c`;
* `one_sub_add_mul_le_of_upperRamificationGroup_ne_bot`: if only `d ≤ e c`, then `1 - 1/e + (1 - 1/p) v ≤ c`;
* `ramificationGroup_one_eq_bot_of_lt`: if `d < e`, then the wild inertia group `G_1` is trivial.

The first three results are also stated for a finite Galois extension `L` of the field `k((t))` of Laurent series over
an algebraically closed field `k` of characteristic `p`, with the lower numbering. Let `h` be an index with `G_h ≠ 1`
and put `u = (|G_1| + ⋯ + |G_h|) / e`. Then

* `finrank_mul_one_add_le`: `e (1 + (1 - 1/p) u) ≤ d + 1`;
* `one_add_mul_sum_div_finrank_le`: if `d < e c`, then `1 + (1 - 1/p) u ≤ c`;
* `one_sub_add_mul_sum_div_finrank_le`: if only `d ≤ e c`, then `1 - 1/e + (1 - 1/p) u ≤ c`.

The number `u` for the last `h` with `G_h ≠ 1` is the last break in the upper numbering, because `G^u = G_h`
(`upperRamificationGroup_sum_div`).

These are used for Theorem 12.3. There `G` is the monodromy group of a finite quotient of a local system on a branch of
a singular curve over `k`, and `c` is the exponent of the conductor of the singularity on this branch. By Theorem 11.14
one has `d ≤ e c`, and `d < e c` if there are several branches. So wild ramification makes the singularity worse, and at
a node, where `c = 1` and there are two branches, the ramification is tame.

*Proof.* Hilbert's formula, which is in TauCeti, gives `d + 1 = e + ∑_{j ≥ 1} (|G_j| - 1)`. For `j ≥ 1` the group `G_j`
is a `p`-group, so `|G_j| - 1 ≥ (1 - 1/p) |G_j|` as long as `G_j ≠ 1`. The sum of `|G_j| / e` over `1 ≤ j ≤ h` is the
value of the Herbrand function at `h`, which is the upper index of `G_h`.
-/

@[expose] public section

open Finset IsLocalRing Module TauCeti.IsLocalRing

namespace Functoriality

/-- The division by `e` of the inequality `e (1 + y) ≤ d + 1`, if `d ≤ e c`. -/
private theorem one_sub_one_div_add_le {e d c y : ℝ} (he : 0 < e) (h : e * (1 + y) ≤ d + 1) (hc : d ≤ e * c) :
    1 - 1 / e + y ≤ c := by
  refine le_of_mul_le_mul_left ?_ he
  have h' : e * (1 - 1 / e + y) = e * (1 + y) - 1 := by field_simp; ring
  linarith

/-! ### Discrete valuation rings -/

section DVR

variable {A B G : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Algebra.IsSeparable (ResidueField A) (ResidueField B)] [Group G] [Finite G] [MulSemiringAction G B]
  [SMulCommClass G A B] [Algebra.IsInvariant A B G] [FaithfulSMul G B]

variable (A) in
/-- The upper index of the ramification group `G_h` is `(|G_1| + ⋯ + |G_h|) / e`, where `e` is the ramification
index. -/
theorem upperRamificationGroup_sum_div (h : ℕ) :
    upperRamificationGroup G B
      ((∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup G B j) : ℝ)) / (maximalIdeal B).ramificationIdx A) =
      ramificationGroup G B h := by
  rw [← natCard_ramificationGroup_zero (A := A) (B := B) (G := G), ← herbrandFun_natCast]
  exact upperRamificationGroup_herbrandFun_intCast G B h

variable [FaithfulSMul A B] {d : ℕ}

variable (G) in
/-- **The exponent of the different.** If the different of `B` over `A` is the `d`-th power of the maximal ideal and the
ramification group `G_{h+1}` is trivial, then `e + (|G_1| - 1) + ⋯ + (|G_h| - 1) = d + 1`, where `e` is the ramification
index. -/
theorem ramificationIdx_add_sum_eq (hd : differentIdeal A B = maximalIdeal B ^ d) {h : ℕ}
    (hh : ramificationGroup G B (h + 1 : ℕ) = ⊥) :
    (maximalIdeal B).ramificationIdx A + ∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup G B j) - 1) = d + 1 := by
  -- Hilbert's formula for the different
  have hd' : ∑ᶠ i : ℕ, (Nat.card (ramificationGroup G B (i : ℤ)) - 1) = d :=
    (Ideal.pow_right_strictAnti (maximalIdeal B) (IsDiscreteValuationRing.not_a_field B)
      (maximalIdeal.isMaximal B).ne_top).injective
        ((TauCeti.differentIdeal_eq_pow_maximalIdeal_of_separable_residue A B G).symm.trans hd)
  -- Only the terms with `i ≤ h` contribute.
  have hsupp : (Function.support fun i : ℕ ↦ Nat.card (ramificationGroup G B (i : ℤ)) - 1) ⊆ ↑(range (h + 1)) := by
    intro i hi
    by_contra hi'
    refine hi ?_
    have hle : ramificationGroup G B (i : ℤ) ≤ ramificationGroup G B (h + 1 : ℕ) :=
      ramificationGroup_antitone G B (by simpa using hi')
    rw [hh, le_bot_iff] at hle
    simp [hle]
  rw [← hd', finsum_eq_sum_of_support_subset _ hsupp, sum_range_eq_add_Ico _ h.succ_pos, Nat.succ_eq_add_one,
    Ico_add_one_right_eq_Icc, ← natCard_ramificationGroup_zero (A := A) (B := B) (G := G), Nat.cast_zero]
  have := Nat.card_pos (α := ramificationGroup G B 0)
  omega

variable (G) in
/-- If the different of `B` over `A` is the `d`-th power of the maximal ideal, then
`e + (|G_1| - 1) + ⋯ + (|G_h| - 1) ≤ d + 1` for every `h`, where `e` is the ramification index. -/
theorem ramificationIdx_add_sum_le (hd : differentIdeal A B = maximalIdeal B ^ d) (h : ℕ) :
    (maximalIdeal B).ramificationIdx A + ∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup G B j) - 1) ≤ d + 1 := by
  obtain ⟨N, hN⟩ := exists_forall_ramificationGroup_eq_bot G B
  rw [← ramificationIdx_add_sum_eq G hd (h := max h N.toNat) (hN _ (by omega))]
  gcongr
  exact le_max_left _ _

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p]

/-- **The different and the upper breaks.** Let the different of `B` over `A` be the `d`-th power of the maximal ideal,
let `e` be the ramification index and `p` the residue characteristic. If the ramification group `G^v` in the upper
numbering is not trivial, then `e (1 + (1 - 1/p) v) ≤ d + 1`. -/
theorem ramificationIdx_mul_one_add_le (hd : differentIdeal A B = maximalIdeal B ^ d) {v : ℝ}
    (hv : upperRamificationGroup G B v ≠ ⊥) :
    (maximalIdeal B).ramificationIdx A * (1 + (1 - 1 / (p : ℝ)) * v) ≤ d + 1 := by
  have hp : 1 ≤ (p : ℝ) := mod_cast (Fact.out : p.Prime).one_le
  have hp' : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.2 (div_le_one_of_le₀ hp (by positivity))
  have : CharP (ResidueField B) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField A) (ResidueField B)).injective p
  have he := natCard_ramificationGroup_zero (A := A) (B := B) (G := G)
  rcases le_or_gt v 0 with hv0 | hv0
  · -- For `v ≤ 0` the claim follows from `e ≤ d + 1`.
    have h := ramificationIdx_add_sum_le G hd 0
    rw [Icc_eq_empty (by simp), sum_empty, add_zero] at h
    calc ((maximalIdeal B).ramificationIdx A : ℝ) * (1 + (1 - 1 / (p : ℝ)) * v)
        ≤ (maximalIdeal B).ramificationIdx A * 1 := by
          gcongr
          exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp' hv0)
      _ ≤ d + 1 := by rw [mul_one]; exact_mod_cast h
  · -- Otherwise `G^v = G_m` with a natural number `m` such that `v ≤ φ(m)`.
    set m := ⌈inverseHerbrandFun G B v⌉₊ with hm
    have hvm : v ≤ herbrandFun G B m := inverseHerbrandFun_le_iff.1 (Nat.le_ceil _)
    have hG : ramificationGroup G B m ≠ ⊥ := by
      rwa [upperRamificationGroup_def, ramificationGroupReal_def,
        ← Int.natCast_ceil_eq_ceil ((inverseHerbrandFun_nonneg_iff G B).2 hv0.le)] at hv
    -- The groups `G_j` with `1 ≤ j ≤ m` are nontrivial `p`-groups, so they have at least `p` elements.
    have hcard (j : ℕ) (hj : j ∈ Icc 1 m) :
        (1 - 1 / (p : ℝ)) * Nat.card (ramificationGroup G B j) ≤ (Nat.card (ramificationGroup G B j) - 1 : ℕ) := by
      rw [mem_Icc] at hj
      have hj' : Nat.card (ramificationGroup G B j) ≠ 1 := fun h1 ↦
        hG (le_bot_iff.1 (Subgroup.card_eq_one.1 h1 ▸ ramificationGroup_antitone G B (by exact_mod_cast hj.2)))
      have hpj : p ≤ Nat.card (ramificationGroup G B j) := Nat.le_of_dvd Nat.card_pos <|
        ((isPGroup_ramificationGroup G B p (by exact_mod_cast hj.1)).card_eq_or_dvd).resolve_left hj'
      rw [Nat.cast_sub Nat.card_pos, sub_mul, one_mul, Nat.cast_one, one_div]
      gcongr
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact_mod_cast hpj
    have he0 : 0 < ((maximalIdeal B).ramificationIdx A : ℝ) := by
      rw [← he]
      exact_mod_cast Nat.card_pos
    calc ((maximalIdeal B).ramificationIdx A : ℝ) * (1 + (1 - 1 / (p : ℝ)) * v)
        ≤ (maximalIdeal B).ramificationIdx A * (1 + (1 - 1 / (p : ℝ)) * herbrandFun G B m) := by gcongr
      _ = (maximalIdeal B).ramificationIdx A +
            ∑ j ∈ Icc 1 m, (1 - 1 / (p : ℝ)) * Nat.card (ramificationGroup G B j) := by
          rw [herbrandFun_natCast, he, ← mul_sum]
          field_simp
      _ ≤ (maximalIdeal B).ramificationIdx A +
            ∑ j ∈ Icc 1 m, ((Nat.card (ramificationGroup G B j) - 1 : ℕ) : ℝ) := by
          gcongr with j hj
          exact hcard j hj
      _ ≤ d + 1 := by exact_mod_cast ramificationIdx_add_sum_le G hd m

/-- Let the different of `B` over `A` be the `d`-th power of the maximal ideal, let `e` be the ramification index and
`p` the residue characteristic, and let `c` be a natural number with `d < e c`. If the ramification group `G^v` in the
upper numbering is not trivial, then `1 + (1 - 1/p) v ≤ c`. -/
theorem one_add_mul_le_of_upperRamificationGroup_ne_bot (hd : differentIdeal A B = maximalIdeal B ^ d) {c : ℕ}
    (hc : d < (maximalIdeal B).ramificationIdx A * c) {v : ℝ} (hv : upperRamificationGroup G B v ≠ ⊥) :
    1 + (1 - 1 / (p : ℝ)) * v ≤ c := by
  have he : 0 < (maximalIdeal B).ramificationIdx A := pos_of_mul_pos_left (Nat.zero_lt_of_lt hc) c.zero_le
  refine le_of_mul_le_mul_left ((ramificationIdx_mul_one_add_le hd hv).trans ?_) (Nat.cast_pos.2 he)
  exact_mod_cast hc

/-- Let the different of `B` over `A` be the `d`-th power of the maximal ideal, let `e` be the ramification index and
`p` the residue characteristic, and let `c` be a natural number with `d ≤ e c`. If the ramification group `G^v` in the
upper numbering is not trivial, then `1 - 1/e + (1 - 1/p) v ≤ c`. -/
theorem one_sub_add_mul_le_of_upperRamificationGroup_ne_bot (hd : differentIdeal A B = maximalIdeal B ^ d) {c : ℕ}
    (hc : d ≤ (maximalIdeal B).ramificationIdx A * c) {v : ℝ} (hv : upperRamificationGroup G B v ≠ ⊥) :
    1 - 1 / ((maximalIdeal B).ramificationIdx A : ℝ) + (1 - 1 / (p : ℝ)) * v ≤ c := by
  have he : 0 < ((maximalIdeal B).ramificationIdx A : ℝ) := by
    rw [← natCard_ramificationGroup_zero (A := A) (B := B) (G := G)]
    exact_mod_cast Nat.card_pos
  exact one_sub_one_div_add_le he (ramificationIdx_mul_one_add_le hd hv) (by exact_mod_cast hc)

omit [Fact p.Prime] [CharP (ResidueField A) p] in
/-- If the different of `B` over `A` is the `d`-th power of the maximal ideal and `d` is smaller than the ramification
index, then the extension is tamely ramified: the wild inertia group `G_1` is trivial. -/
theorem ramificationGroup_one_eq_bot_of_lt (hd : differentIdeal A B = maximalIdeal B ^ d)
    (hde : d < (maximalIdeal B).ramificationIdx A) : ramificationGroup G B 1 = ⊥ := by
  have h := ramificationIdx_add_sum_le G hd 1
  rw [Icc_self, sum_singleton, Nat.cast_one] at h
  have := Nat.card_pos (α := ramificationGroup G B 1)
  exact Subgroup.card_eq_one.1 (by omega)

end DVR

/-! ### Laurent series over an algebraically closed field -/

section LaurentSeries

open scoped LaurentSeries PowerSeries

variable {k L : Type*} [Field k] [Field L] [Algebra k⸨X⸩ L] [Algebra k⟦X⟧ L] [IsScalarTower k⟦X⟧ k⸨X⸩ L]

/-- The integral closure of the ring of power series in an extension field of the field of Laurent series is a
torsion-free module over the ring of power series. -/
instance isTorsionFree_powerSeries_integralClosure : Module.IsTorsionFree k⟦X⟧ (integralClosure k⟦X⟧ L) :=
  have : FaithfulSMul k⟦X⟧ L := .trans k⟦X⟧ k⸨X⸩ L
  inferInstance

/-- The integral closure of the ring of power series in a finite extension of the field of Laurent series is a discrete
valuation ring. -/
instance isDiscreteValuationRing_powerSeries_integralClosure [FiniteDimensional k⸨X⸩ L] :
    IsDiscreteValuationRing (integralClosure k⟦X⟧ L) :=
  TauCeti.integralClosure.isDiscreteValuationRing k⟦X⟧ k⸨X⸩ L

/-- The residue field of the ring of power series over an algebraically closed field is algebraically closed. -/
private theorem isAlgClosed_residueField_powerSeries [IsAlgClosed k] : IsAlgClosed (ResidueField k⟦X⟧) :=
  .of_ringEquiv k (ResidueField k⟦X⟧) PowerSeries.residueFieldOfPowerSeries.symm

/-- The residue extension of the integral closure of the ring of power series is algebraic. -/
private theorem isAlgebraic_residueField_integralClosure [FiniteDimensional k⸨X⸩ L] :
    Algebra.IsAlgebraic (ResidueField k⟦X⟧) (ResidueField (integralClosure k⟦X⟧ L)) := by
  have : Algebra.IsIntegral k⟦X⟧ (ResidueField (integralClosure k⟦X⟧ L)) := .trans (integralClosure k⟦X⟧ L)
  have : Algebra.IsIntegral (ResidueField k⟦X⟧) (ResidueField (integralClosure k⟦X⟧ L)) := .tower_top k⟦X⟧
  infer_instance

variable [IsAlgClosed k] [FiniteDimensional k⸨X⸩ L] [IsGalois k⸨X⸩ L]

/-- A finite Galois extension `L` of the field `k((t))` of Laurent series over an algebraically closed field is totally
ramified: its ramification index is its degree. -/
theorem ramificationIdx_integralClosure_eq_finrank :
    (maximalIdeal (integralClosure k⟦X⟧ L)).ramificationIdx k⟦X⟧ = finrank k⸨X⸩ L := by
  have := isAlgClosed_residueField_powerSeries (k := k)
  have := isAlgebraic_residueField_integralClosure (k := k) (L := L)
  have : Algebra.IsInvariant k⟦X⟧ (integralClosure k⟦X⟧ L) Gal(L/k⸨X⸩) :=
    TauCeti.Algebra.isInvariant_integralClosure k⟦X⟧ k⸨X⸩ L _
  rw [← natCard_ramificationGroup_zero (A := k⟦X⟧) (B := integralClosure k⟦X⟧ L) (G := Gal(L/k⸨X⸩)),
    ← IsGalois.card_aut_eq_finrank,
    natCard_eq_natCard_ramificationGroup_zero_mul_finSepDegree k⟦X⟧ Gal(L/k⸨X⸩) (B := integralClosure k⟦X⟧ L),
    IsPurelyInseparable.finSepDegree_eq_one, mul_one]

variable {p : ℕ} [Fact p.Prime] [CharP k p] {d : ℕ}

/-- **The different and the last upper break over the field of Laurent series.** Let `L` be a finite Galois extension of
degree `e` of the field `k((t))` of Laurent series over an algebraically closed field `k` of characteristic `p`. Let `d`
be the exponent of the different, let `Γ_j` be the ramification groups in the lower numbering, let `h` be an index with
`Γ_h ≠ 1`, and put `u = (|Γ_1| + ⋯ + |Γ_h|) / e`. Then `e (1 + (1 - 1/p) u) ≤ d + 1`. -/
theorem finrank_mul_one_add_le
    (hd : differentIdeal k⟦X⟧ (integralClosure k⟦X⟧ L) = maximalIdeal (integralClosure k⟦X⟧ L) ^ d) {h : ℕ}
    (hh : ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) h ≠ ⊥) :
    finrank k⸨X⸩ L * (1 + (1 - 1 / (p : ℝ)) *
      ((∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) j) : ℝ)) /
        finrank k⸨X⸩ L)) ≤ d + 1 := by
  have := isAlgClosed_residueField_powerSeries (k := k)
  have := isAlgebraic_residueField_integralClosure (k := k) (L := L)
  have : Algebra.IsInvariant k⟦X⟧ (integralClosure k⟦X⟧ L) Gal(L/k⸨X⸩) :=
    TauCeti.Algebra.isInvariant_integralClosure k⟦X⟧ k⸨X⸩ L _
  have : CharP (ResidueField k⟦X⟧) p :=
    charP_of_injective_ringHom (f := (PowerSeries.residueFieldOfPowerSeries (k := k)).symm.toRingHom)
      (RingEquiv.injective _) p
  rw [← ramificationIdx_integralClosure_eq_finrank]
  exact ramificationIdx_mul_one_add_le hd (by rwa [upperRamificationGroup_sum_div])

/-- **The conductor bound for a wildly ramified branch.** Let `L` be a finite Galois extension of degree `e` of the
field `k((t))` of Laurent series over an algebraically closed field `k` of characteristic `p`. Let `d` be the exponent
of the different, let `Γ_j` be the ramification groups in the lower numbering, let `h` be an index with `Γ_h ≠ 1`, and
put `u = (|Γ_1| + ⋯ + |Γ_h|) / e`. If `c` is a natural number with `d + 1 ≤ e c`, then `1 + (1 - 1/p) u ≤ c`. -/
theorem one_add_mul_sum_div_finrank_le
    (hd : differentIdeal k⟦X⟧ (integralClosure k⟦X⟧ L) = maximalIdeal (integralClosure k⟦X⟧ L) ^ d) {c : ℕ}
    (hc : d + 1 ≤ finrank k⸨X⸩ L * c) {h : ℕ}
    (hh : ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) h ≠ ⊥) :
    1 + (1 - 1 / (p : ℝ)) *
      ((∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) j) : ℝ)) /
        finrank k⸨X⸩ L) ≤ c :=
  le_of_mul_le_mul_left ((finrank_mul_one_add_le hd hh).trans (by exact_mod_cast hc)) (Nat.cast_pos.2 finrank_pos)

/-- The bound for `c` in `one_add_mul_sum_div_finrank_le` under the weaker assumption `d ≤ e c`: in the same situation
one has `1 - 1/e + (1 - 1/p) u ≤ c`. -/
theorem one_sub_add_mul_sum_div_finrank_le
    (hd : differentIdeal k⟦X⟧ (integralClosure k⟦X⟧ L) = maximalIdeal (integralClosure k⟦X⟧ L) ^ d) {c : ℕ}
    (hc : d ≤ finrank k⸨X⸩ L * c) {h : ℕ}
    (hh : ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) h ≠ ⊥) :
    1 - 1 / (finrank k⸨X⸩ L : ℝ) + (1 - 1 / (p : ℝ)) *
      ((∑ j ∈ Icc 1 h, (Nat.card (ramificationGroup Gal(L/k⸨X⸩) (integralClosure k⟦X⟧ L) j) : ℝ)) /
        finrank k⸨X⸩ L) ≤ c :=
  one_sub_one_div_add_le (Nat.cast_pos.2 finrank_pos) (finrank_mul_one_add_le hd hh) (by exact_mod_cast hc)

end LaurentSeries

end Functoriality
