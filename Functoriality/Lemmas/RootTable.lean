/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.CoordinateRootSystem
public import Mathlib.Data.Set.Card
import Mathlib.Data.List.GetD

/-!
# Lists of the roots of a root system in coordinates

A finite statement on the roots of a root system can be left to `decide` if Lean has a list of the roots. For a root
system in simple root coordinates (`Functoriality.CoordinateRootSystem`) this file defines

* `Functoriality.RootTable D`: a test for roots, and for each height `h` the list `level h` of the positive roots of
  this height;
* `RootTable.positiveRoots` and `RootTable.roots`: the list of the positive roots and the list of all roots. By
  `RootTable.forall_root` and `RootTable.sum_root` a statement on all roots is a statement on this list, and a sum over
  the type of roots is a sum over it, and `RootTable.card_root` and `RootTable.ncard_isRoot_and` count the roots, or the
  roots with a given property;
* `RootTable.decidablePredIsRoot` and `RootTable.fintypeRoot`, from which each exceptional type gets the instances that
  allow one to write a root as `⟨![…], by decide⟩`, and to quantify or sum over the type of roots;
* `RootTable.ofDigits`: a table from lists of numbers. The root `v` is written as the number with the digits
  `v 0, v 1, …`; so `11` is the sum of the last two simple roots.

The completeness of a list needs no search in a box: a list that contains the simple roots, and with a positive root `v`
each root `v + αᵢ`, contains all positive roots (`CoordinateRootSystem.mem_level_iff_of_closed`).
-/

@[expose] public section

namespace Functoriality

/-- The vector whose coordinates are the last `n` decimal digits of `m`. -/
def digitVector (n m : ℕ) : Fin n → ℤ :=
  fun i ↦ (m / 10 ^ (n - 1 - i) % 10 : ℕ)

/-- The number whose decimal digits are the coordinates of a vector with coordinates between `0` and `9`. -/
def digitCode {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ i, v i * 10 ^ (n - 1 - i : ℕ)

/-- A **table of the roots** of a root system in simple root coordinates: the positive roots, listed by their heights,
and a test for roots. Lean can compute with all entries. -/
structure RootTable {n : ℕ} (D : CoordinateRootSystem n) where
  /-- A test for roots. -/
  isRoot : (Fin n → ℤ) → Bool
  /-- The test is right. -/
  isRoot_iff : ∀ v, isRoot v = true ↔ D.IsRoot v
  /-- The list of the positive roots of a given height. -/
  level : ℕ → List (Fin n → ℤ)
  /-- The lists have no repetitions. -/
  nodup_level : ∀ h, (level h).Nodup
  /-- The list `level h` contains exactly the positive roots of height `h`. By `RootTable.mem_level_iff_sum` the condition
  `0 ≤ v` follows from the other ones. -/
  mem_level_iff : ∀ {h : ℕ} {v}, v ∈ level h ↔ D.IsRoot v ∧ 0 ≤ v ∧ ∑ i, v i = h
  /-- An upper bound for the heights. In the tables of this project it is the height of the highest root. -/
  topHeight : ℕ
  /-- There are no roots with a height greater than the bound. -/
  level_eq_nil : ∀ h, topHeight < h → level h = []

/-- **Completeness of a list of roots.** A list of positive roots by their heights is complete if it contains the simple
roots, and with a root each root that is the sum of it and a simple root. -/
theorem CoordinateRootSystem.mem_level_iff_of_closed {n : ℕ} (D : CoordinateRootSystem n)
    {level : ℕ → List (Fin n → ℤ)} (h₁ : ∀ h, ∀ v ∈ level h, D.IsRoot v ∧ 0 ≤ v ∧ ∑ i, v i = h)
    (h₂ : ∀ i, Pi.single i 1 ∈ level 1)
    (h₃ : ∀ h, ∀ v ∈ level h, ∀ i, D.IsRoot (Pi.single i 1 + v) → Pi.single i 1 + v ∈ level (h + 1))
    {h : ℕ} {v : Fin n → ℤ} : v ∈ level h ↔ D.IsRoot v ∧ 0 ≤ v ∧ ∑ i, v i = h := by
  refine ⟨h₁ h v, fun ⟨hv, hv0, hh⟩ ↦ ?_⟩
  suffices ∃ h, v ∈ level h by
    obtain ⟨h', hv'⟩ := this
    obtain rfl : h' = h := by exact_mod_cast (h₁ h' v hv').2.2.symm.trans hh
    exact hv'
  refine ((D.isPos_base_iff ⟨v, hv⟩).mpr hv0).induction_on_add (p := fun v ↦ ∃ h, v.1 ∈ level h) ?_ ?_
  · intro u hu
    obtain ⟨i, rfl⟩ := D.mem_support_base_iff.mp hu
    exact ⟨1, h₂ i⟩
  · rintro u w v huv ⟨h, hu⟩ hw
    obtain ⟨i, rfl⟩ := D.mem_support_base_iff.mp hw
    have huv := (D.root_eq_add_iff.mp huv).trans (add_comm _ _)
    exact ⟨h + 1, huv ▸ h₃ h u.1 hu i (huv ▸ v.2)⟩

namespace RootTable

variable {n : ℕ} {D : CoordinateRootSystem n}

section Lists

variable (T : RootTable D)

/-! ### The lists of the roots -/

/-- The list `level h` consists of the roots with the height `h`. -/
theorem mem_level_iff_sum {h : ℕ} {v : Fin n → ℤ} : v ∈ T.level h ↔ D.IsRoot v ∧ ∑ i, v i = h := by
  rw [T.mem_level_iff]
  refine and_congr_right fun hv ↦ and_iff_right_of_imp fun hh ↦ ?_
  rw [← D.isPos_base_iff ⟨v, hv⟩, RootPairing.Base.isPos_iff', D.height_base, hh]
  exact Int.natCast_nonneg h

/-- The list of the positive roots, by increasing height. -/
def positiveRoots : List (Fin n → ℤ) :=
  (List.range (T.topHeight + 1)).flatMap T.level

/-- The list `positiveRoots` contains all positive roots. -/
theorem mem_positiveRoots_iff {v : Fin n → ℤ} : v ∈ T.positiveRoots ↔ D.IsRoot v ∧ 0 ≤ v := by
  simp only [positiveRoots, List.mem_flatMap, List.mem_range, T.mem_level_iff]
  refine ⟨fun ⟨_, _, h, h0, _⟩ ↦ ⟨h, h0⟩, fun ⟨h, h0⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ h0 i)
  refine ⟨m, Nat.lt_succ_of_le (not_lt.mp fun hlt ↦ ?_), h, h0, hm⟩
  exact List.not_mem_nil (T.level_eq_nil m hlt ▸ T.mem_level_iff.mpr ⟨h, h0, hm⟩)

/-- The list `positiveRoots` has no repetitions. -/
theorem nodup_positiveRoots : T.positiveRoots.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun h _ ↦ T.nodup_level h, List.nodup_range.imp fun {h h'} hne v hv hv' ↦ hne ?_⟩
  exact_mod_cast (T.mem_level_iff.mp hv).2.2.symm.trans (T.mem_level_iff.mp hv').2.2

/-- The list of all roots: the positive roots and then their opposites. -/
def roots : List (Fin n → ℤ) :=
  T.positiveRoots ++ T.positiveRoots.map Neg.neg

/-- The list `roots` contains all roots. -/
theorem mem_roots_iff {v : Fin n → ℤ} : v ∈ T.roots ↔ D.IsRoot v := by
  have hneg (v : Fin n → ℤ) : v ∈ T.positiveRoots.map Neg.neg ↔ -v ∈ T.positiveRoots :=
    ⟨fun h ↦ by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h; rwa [neg_neg],
      fun h ↦ List.mem_map.mpr ⟨_, h, neg_neg v⟩⟩
  rw [roots, List.mem_append, hneg, mem_positiveRoots_iff, mem_positiveRoots_iff, neg_nonneg]
  refine ⟨?_, fun h ↦ (D.nonneg_or_nonpos ⟨v, h⟩).imp (⟨h, ·⟩) (⟨D.isRoot_neg h, ·⟩)⟩
  rintro (h | h)
  · exact h.1
  · exact neg_neg v ▸ D.isRoot_neg h.1

/-- The list `roots` has no repetitions. -/
theorem nodup_roots : T.roots.Nodup := by
  refine T.nodup_positiveRoots.append (T.nodup_positiveRoots.map neg_injective) fun v hv hv' ↦ ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
  have h := T.mem_positiveRoots_iff.mp hv
  exact D.ne_zero_of_isRoot h.1 (le_antisymm (neg_nonpos.mpr (T.mem_positiveRoots_iff.mp hw).2) h.2)

/-- The heights of the roots are bounded by `topHeight`. -/
theorem height_le (v : D.Root) : D.base.height v ≤ T.topHeight := by
  rw [D.height_base]
  obtain hv | hv := D.nonneg_or_nonpos v
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hv i)
    rw [hm]
    have h : ¬ T.topHeight < m := fun hlt ↦
      List.not_mem_nil (T.level_eq_nil m hlt ▸ T.mem_level_iff.mpr ⟨v.2, hv, hm⟩)
    exact_mod_cast not_lt.mp h
  · exact (Finset.sum_nonpos fun i _ ↦ hv i).trans (by positivity)

/-! ### Counting and summing -/

/-- A statement on all roots is a statement on the list of the roots. -/
theorem forall_root {p : (Fin n → ℤ) → Prop} : (∀ v : D.Root, p v.1) ↔ ∀ v ∈ T.roots, p v := by
  simp only [Subtype.forall, T.mem_roots_iff]

/-- It is decidable whether a vector is a root, by the test of the table. -/
@[reducible]
def decidablePredIsRoot : DecidablePred D.IsRoot :=
  fun v ↦ decidable_of_iff _ (T.isRoot_iff v)

/-- The type of the roots is finite, with the list `T.roots`. -/
@[reducible]
def fintypeRoot : Fintype D.Root :=
  Fintype.subtype ⟨(T.roots : Multiset (Fin n → ℤ)), T.nodup_roots⟩ fun _ ↦ T.mem_roots_iff

/-- A sum over the type of the roots is a sum over the list of the roots. -/
theorem sum_root {M : Type*} [AddCommMonoid M] [Fintype D.Root] (f : (Fin n → ℤ) → M) :
    ∑ v : D.Root, f v.1 = (T.roots.map f).sum :=
  (Finset.sum_subtype ⟨(T.roots : Multiset (Fin n → ℤ)), T.nodup_roots⟩ (fun _ ↦ T.mem_roots_iff) f).symm

/-- **Counting roots with a property**: the number of the roots with the property `p` is found from the list. -/
theorem ncard_isRoot_and (p : (Fin n → ℤ) → Prop) [DecidablePred p] :
    {v | D.IsRoot v ∧ p v}.ncard = T.roots.countP p := by
  have h : {v | D.IsRoot v ∧ p v} = ((T.roots.filter p).toFinset : Set (Fin n → ℤ)) := by
    ext v
    simp [T.mem_roots_iff]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup (T.nodup_roots.filter _), List.countP_eq_length_filter]

/-- **The number of the roots** is twice the number of the positive roots in the table. -/
theorem card_root : Nat.card D.Root = 2 * T.positiveRoots.length := by
  have h : Nat.card {v // v ∈ T.roots.toFinset} = 2 * T.positiveRoots.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup T.nodup_roots, roots]
    simp [two_mul]
  rw [← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by rw [List.mem_toFinset, T.mem_roots_iff])

end Lists

/-! ### Construction from lists of digits -/

/-- **A table of roots from lists of digits.** The entry `h` of `table` is the list of the positive roots of height `h`,
where a root is written as the number whose decimal digits are its coordinates. All conditions except the first one are
finite checks. -/
def ofDigits (isRoot : (Fin n → ℤ) → Bool) (isRoot_iff : ∀ v, isRoot v = true ↔ D.IsRoot v) (table : List (List ℕ))
    (h_nodup : ∀ h < table.length, (table.getD h []).Nodup)
    (h_level : ∀ h < table.length, ∀ m ∈ table.getD h [], isRoot (digitVector n m) = true ∧
      ∑ i, digitVector n m i = h ∧ digitCode (digitVector n m) = m)
    (h_simple : ∀ i, Pi.single i 1 ∈ (table.getD 1 []).map (digitVector n))
    (h_closed : ∀ h < table.length, ∀ m ∈ table.getD h [], ∀ i, isRoot (Pi.single i 1 + digitVector n m) = true →
      Pi.single i 1 + digitVector n m ∈ (table.getD (h + 1) []).map (digitVector n)) : RootTable D :=
  have hlt {h m : ℕ} (hm : m ∈ table.getD h []) : h < table.length := by
    by_contra hlt
    rw [List.getD_eq_default _ _ (not_lt.mp hlt)] at hm
    exact List.not_mem_nil hm
  { isRoot := isRoot
    isRoot_iff := isRoot_iff
    level h := (table.getD h []).map (digitVector n)
    nodup_level h := by
      by_cases hh : h < table.length
      · refine (h_nodup h hh).map_on fun m hm m' hm' hmm ↦ ?_
        have h1 := (h_level h hh m hm).2.2
        rw [hmm, (h_level h hh m' hm').2.2] at h1
        exact_mod_cast h1.symm
      · rw [List.getD_eq_default _ _ (not_lt.mp hh)]
        exact List.nodup_nil
    mem_level_iff := by
      refine D.mem_level_iff_of_closed (level := fun h ↦ (table.getD h []).map (digitVector n)) ?_ h_simple ?_
      · intro h v hv
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
        obtain ⟨h1, h2, -⟩ := h_level h (hlt hm) m hm
        exact ⟨(isRoot_iff _).mp h1, fun i ↦ Int.natCast_nonneg _, h2⟩
      · intro h v hv i hi
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
        exact h_closed h (hlt hm) m hm i ((isRoot_iff _).mpr hi)
    topHeight := table.length - 1
    level_eq_nil h hh := by
      rw [List.getD_eq_default _ _ (by omega), List.map_nil] }

end RootTable

end Functoriality
