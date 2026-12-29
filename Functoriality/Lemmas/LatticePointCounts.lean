/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.OrderOfElement

/-!
# Points of a lattice in a box

Let `Λ` be a subgroup of finite index in `ℤ ^ σ`, and let the finite set `σ` be the disjoint union of `I` and `J`. We
count the points `d` of `Λ` in the box `[0, N] ^ σ` whose coordinates in `I` form an element of a given finite set `F`.
Their number is

  `e / m * (N + 1) ^ #J + O(N ^ (#J - 1))`,

where `e` is the number of elements of `F` that extend to an element of `Λ`, and `m` is the index of `Λ ∩ ℤ ^ J` in
`ℤ ^ J`. In the statements `ℤ ^ J` is the group `AddSubgroup.pi I fun _ ↦ ⊥` of all functions on `σ` that vanish on `I`,
and `m` is the relative index `Λ.relIndex (.pi I fun _ ↦ ⊥)`. For `J = ∅` the error term is `O(1)`.

* `abs_ncard_coset_sub_le` is the case `I = ∅` for a coset of `Λ`, with an explicit bound for the error.
* `abs_ncard_lattice_box_sub_le` is the general case, also with an explicit bound, and `isBigO_ncard_lattice_box` is the
  asymptotic formula above.
* `isBigO_ncard_lattice_box_of_forall_lt` is the same formula for a set `S` that is known only at the points whose
  coordinates in `J` are all large. This is the form that is needed for Theorem 27.6.

*Proof.* A step along a coordinate maps the points of the box in one class modulo `Λ` to the points in another class,
except for those on one face of the box. So the numbers of points in these two classes differ by at most
`(N + 1) ^ (#σ - 1)`. The steps generate the quotient `ℤ ^ σ / Λ`, so one gets from any class to any other in less than
`[ℤ ^ σ : Λ]` steps, and all classes have nearly the same number of points in the box. This proves the first theorem.
For the second one, fix the coordinates in `I`: if some point of `Λ` has these coordinates, then the coordinates in `J`
run through a coset of `Λ ∩ ℤ ^ J`. In the last one, the points with a small coordinate in `J` contribute only
`O(N ^ (#J - 1))`.
-/

@[expose] public section

open Asymptotics Filter Finset

namespace Functoriality

/-! ### Cosets of a lattice -/

variable {κ : Type*} [Fintype κ]

/-- The points of the box `[0, N] ^ κ` in the class `g` modulo `Λ`. -/
private noncomputable def boxFiber (Λ : AddSubgroup (κ → ℤ)) (N : ℕ) (g : (κ → ℤ) ⧸ Λ) : Finset (κ → ℕ) :=
  open scoped Classical in
  {y ∈ Fintype.piFinset fun _ : κ ↦ range (N + 1) | QuotientAddGroup.mk (fun i ↦ (y i : ℤ)) = g}

/-- The elements of `boxFiber Λ N g`. -/
private theorem mem_boxFiber {Λ : AddSubgroup (κ → ℤ)} {N : ℕ} {g : (κ → ℤ) ⧸ Λ} {y : κ → ℕ} :
    y ∈ boxFiber Λ N g ↔ (∀ i, y i ≤ N) ∧ QuotientAddGroup.mk (fun i ↦ (y i : ℤ)) = g := by
  simp [boxFiber]

/-- A step along a coordinate changes the number of points in a class by at most `(N + 1) ^ (#κ - 1)`. -/
private theorem abs_card_boxFiber_sub_le [DecidableEq κ] (Λ : AddSubgroup (κ → ℤ)) (N : ℕ) (g : (κ → ℤ) ⧸ Λ) (i : κ) :
    |(#(boxFiber Λ N g) : ℝ) - #(boxFiber Λ N (g + QuotientAddGroup.mk (Pi.single i 1)))| ≤
      (N + 1) ^ (Fintype.card κ - 1) := by
  classical
  set g' := g + QuotientAddGroup.mk (Pi.single i 1)
  let e : κ → ℕ := Pi.single i 1
  have hcast (y : κ → ℕ) : (fun j ↦ ((y + e) j : ℤ)) = (fun j ↦ (y j : ℤ)) + Pi.single i 1 := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [e, *]
  -- `y ↦ y + e` maps the points of `g` off the last face bijectively to the points of `g'` off the first face
  have key : #{y ∈ boxFiber Λ N g | ¬ y i = N} = #{y ∈ boxFiber Λ N g' | ¬ y i = 0} := by
    have hsub {y : κ → ℕ} (hy : ¬ y i = 0) : y - e + e = y := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [e, *]
      omega
    refine card_nbij' (· + e) (· - e) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y _ ↦ funext fun j ↦ Nat.add_sub_cancel ..)
      fun y hy ↦ hsub (mem_filter.1 hy).2
    · obtain ⟨hy, hyi⟩ := mem_filter.1 hy
      obtain ⟨h1, h2⟩ := mem_boxFiber.1 hy
      refine mem_filter.2 ⟨mem_boxFiber.2 ⟨fun j ↦ ?_, ?_⟩, by simp [e]⟩
      · rcases eq_or_ne j i with rfl | hj
        · simpa [e] using lt_of_le_of_ne (h1 j) hyi
        · simpa [e, hj] using h1 j
      · rw [hcast, QuotientAddGroup.mk_add, h2]
    · obtain ⟨hy, hyi⟩ := mem_filter.1 hy
      obtain ⟨h1, h2⟩ := mem_boxFiber.1 hy
      refine mem_filter.2 ⟨mem_boxFiber.2 ⟨fun j ↦ (Nat.sub_le _ _).trans (h1 j), ?_⟩, ?_⟩
      · rw [← add_left_inj (QuotientAddGroup.mk (Pi.single i 1)), ← QuotientAddGroup.mk_add, ← hcast, hsub hyi, h2]
      · have := h1 i
        simp [e]
        omega
  -- each face has `(N + 1) ^ (#κ - 1)` points
  have hface (g : (κ → ℤ) ⧸ Λ) {a : ℕ} (ha : a ≤ N) :
      #{y ∈ boxFiber Λ N g | y i = a} ≤ (N + 1) ^ (Fintype.card κ - 1) := by
    refine (card_le_card ?_).trans_eq ((Fintype.card_filter_piFinset_const_eq_of_mem (range (N + 1)) i
      (mem_range_succ_iff.2 ha)).trans (by rw [card_range]))
    exact filter_subset_filter _ fun y hy ↦
      Fintype.mem_piFinset.2 fun j ↦ mem_range_succ_iff.2 ((mem_boxFiber.1 hy).1 j)
  have h1 := card_filter_add_card_filter_not (s := boxFiber Λ N g) (· i = N)
  have h2 := card_filter_add_card_filter_not (s := boxFiber Λ N g') (· i = 0)
  have h3 := hface g le_rfl
  have h4 := hface g' N.zero_le
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

/-- The numbers of points in two classes differ by at most `(m - 1) * (N + 1) ^ (#κ - 1)`, where `m` is the index of
`Λ`, because at most `m - 1` steps along the coordinates lead from one class to the other. -/
private theorem abs_card_boxFiber_sub_card_boxFiber_le (Λ : AddSubgroup (κ → ℤ)) [Λ.FiniteIndex] (N : ℕ)
    (g g' : (κ → ℤ) ⧸ Λ) :
    |(#(boxFiber Λ N g) : ℝ) - #(boxFiber Λ N g')| ≤ (Λ.index - 1) * (N + 1) ^ (Fintype.card κ - 1) := by
  classical
  -- join `g` and `g + e i` by an edge
  let e (i : κ) : (κ → ℤ) ⧸ Λ := QuotientAddGroup.mk (Pi.single i 1)
  let G : SimpleGraph ((κ → ℤ) ⧸ Λ) := .fromRel fun g g' ↦ ∃ i, g' = g + e i
  have hwalk {g g' : (κ → ℤ) ⧸ Λ} (w : G.Walk g g') :
      |(#(boxFiber Λ N g) : ℝ) - #(boxFiber Λ N g')| ≤ w.length * (N + 1) ^ (Fintype.card κ - 1) := by
    induction w with
    | nil => simp
    | @cons g₁ g₂ g₃ h w ih =>
      have h1 : |(#(boxFiber Λ N g₁) : ℝ) - #(boxFiber Λ N g₂)| ≤ (N + 1) ^ (Fintype.card κ - 1) := by
        obtain ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := (SimpleGraph.fromRel_adj ..).1 h
        · exact abs_card_boxFiber_sub_le Λ N g₁ i
        · rw [abs_sub_comm]
          exact abs_card_boxFiber_sub_le Λ N g₂ i
      calc _ ≤ _ := abs_sub_le _ (#(boxFiber Λ N g₂) : ℝ) _
        _ ≤ _ := add_le_add h1 ih
        _ = _ := by rw [SimpleGraph.Walk.length_cons]; push_cast; ring
  -- the graph is connected, because the unit vectors generate `ℤ ^ κ`
  have hreach (g : (κ → ℤ) ⧸ Λ) (v : κ → ℤ) : G.Reachable g (g + QuotientAddGroup.mk v) := by
    let S : AddSubgroup (κ → ℤ) :=
      { carrier := {v | ∀ g, G.Reachable g (g + QuotientAddGroup.mk v)}
        zero_mem' := fun g ↦ by simp
        add_mem' := fun {v w} hv hw g ↦ by
          simpa only [QuotientAddGroup.mk_add, add_assoc] using (hv g).trans (hw _)
        neg_mem' := fun {v} hv g ↦ by
          have h := (hv (g + QuotientAddGroup.mk (-v))).symm
          rwa [add_assoc, ← QuotientAddGroup.mk_add, neg_add_cancel, QuotientAddGroup.mk_zero, add_zero] at h }
    have hS (i : κ) : Pi.single i 1 ∈ S := fun g ↦ by
      by_cases h : g = g + e i
      · exact h ▸ .rfl
      · exact ((SimpleGraph.fromRel_adj ..).2 ⟨h, .inl ⟨i, rfl⟩⟩).reachable
    suffices hv : v ∈ S from hv g
    rw [pi_eq_sum_univ' v]
    exact sum_mem fun i _ ↦ S.zsmul_mem (hS i) _
  obtain ⟨v, rfl⟩ : ∃ v, g' = g + QuotientAddGroup.mk v := by
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (g' - g)
    exact ⟨v, by rw [hv, add_sub_cancel]⟩
  obtain ⟨w, hw⟩ := (hreach g v).exists_isPath
  refine (hwalk w).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [le_sub_iff_add_le]
  exact_mod_cast hw.length_lt_natCard

/-- Let `Λ` be a subgroup of index `m` in `ℤ ^ κ`. The number of points of the coset `x + Λ` in the box `[0, N] ^ κ`
differs from `(N + 1) ^ #κ / m` by at most `(m - 1) * (N + 1) ^ (#κ - 1)`. -/
theorem abs_ncard_coset_sub_le (Λ : AddSubgroup (κ → ℤ)) [Λ.FiniteIndex] (x : κ → ℤ) (N : ℕ) :
    |({y : κ → ℕ | (∀ i, y i ≤ N) ∧ (fun i ↦ (y i : ℤ)) - x ∈ Λ}.ncard : ℝ) - (N + 1) ^ Fintype.card κ / Λ.index| ≤
      (Λ.index - 1) * (N + 1) ^ (Fintype.card κ - 1) := by
  classical
  have := Fintype.ofFinite ((κ → ℤ) ⧸ Λ)
  have hset : {y : κ → ℕ | (∀ i, y i ≤ N) ∧ (fun i ↦ (y i : ℤ)) - x ∈ Λ} = boxFiber Λ N (QuotientAddGroup.mk x) := by
    ext y
    simp [mem_boxFiber, QuotientAddGroup.eq_iff_sub_mem]
  rw [hset, Set.ncard_coe_finset]
  -- the classes together have `(N + 1) ^ #κ` points in the box
  have hsum : ∑ g, (#(boxFiber Λ N g) : ℝ) = (N + 1) ^ Fintype.card κ := by
    have h := card_eq_sum_card_fiberwise (s := Fintype.piFinset fun _ : κ ↦ range (N + 1)) (t := univ)
      (f := fun y ↦ (QuotientAddGroup.mk fun i ↦ (y i : ℤ) : (κ → ℤ) ⧸ Λ)) fun _ _ ↦ mem_coe.2 (mem_univ _)
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ] at h
    have h' : ∑ g, #(boxFiber Λ N g) = (N + 1) ^ Fintype.card κ := by
      rw [h]
      exact sum_congr rfl fun g _ ↦ congrArg card (by ext; simp [mem_boxFiber])
    exact_mod_cast h'
  have hm : (Λ.index : ℝ) = Fintype.card ((κ → ℤ) ⧸ Λ) := by rw [AddSubgroup.index, Nat.card_eq_fintype_card]
  have hm₀ : (0 : ℝ) < Λ.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero)
  -- compare each class with the average
  have h : (#(boxFiber Λ N (QuotientAddGroup.mk x)) : ℝ) - (N + 1) ^ Fintype.card κ / Λ.index =
      (∑ g, ((#(boxFiber Λ N (QuotientAddGroup.mk x)) : ℝ) - #(boxFiber Λ N g))) / Λ.index := by
    rw [sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, ← hm, sub_div, mul_div_cancel_left₀ _ hm₀.ne']
  rw [h, abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun g _ ↦
    abs_card_boxFiber_sub_card_boxFiber_le Λ N _ g).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, ← hm, mul_comm]

/-! ### Prescribed coordinates -/

variable {σ : Type*} [Fintype σ]

/-- Of two complementary finite sets, the second one consists of the elements that are not in the first one. -/
private theorem mem_iff_notMem {I J : Finset σ} (hIJ : IsCompl I J) (i : σ) : i ∈ J ↔ i ∉ I := by
  classical
  rw [← hIJ.compl_eq, mem_compl]

/-- The index of `Λ ∩ ℤ ^ J` in `ℤ ^ J` in terms of the extension of functions on `J` by zero. -/
private theorem index_comap_extendByZero {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ)) :
    (Λ.comap (Function.ExtendByZero.hom ℤ ((↑) : J → σ))).index = Λ.relIndex (.pi I fun _ ↦ ⊥) := by
  rw [AddSubgroup.index_comap]
  congr 1
  ext d
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_pi, mem_coe, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ (mem_iff_notMem hIJ j).1 j.2 (hj ▸ hi)
  · refine fun h ↦ ⟨J.restrict d, ?_⟩
    ext i
    by_cases hi : i ∈ J
    · exact Subtype.val_injective.extend_apply (J.restrict d) 0 ⟨i, hi⟩
    · exact (Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ j.2)).trans
        (h i (not_not.1 (mt (mem_iff_notMem hIJ i).2 hi))).symm

/-- The number of points of `Λ` in the box whose coordinates in `I` are `c`, if `c` extends to an element of `Λ`. -/
private theorem abs_ncard_fiber_sub_le {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ)) [Λ.FiniteIndex]
    {c : I → ℕ} (hc : ∃ x ∈ Λ, ∀ i : I, x i = c i) {N : ℕ} (hN : ∀ i, c i ≤ N) :
    |({d : σ → ℕ | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d = c}.ncard : ℝ) -
        (N + 1) ^ #J / Λ.relIndex (.pi I fun _ ↦ ⊥)| ≤
      (Λ.relIndex (.pi I fun _ ↦ ⊥) - 1) * (N + 1) ^ (#J - 1) := by
  classical
  obtain ⟨x, hx, hxc⟩ := hc
  let E := Function.ExtendByZero.hom ℤ ((↑) : J → σ)
  have h := abs_ncard_coset_sub_le (Λ.comap E) (J.restrict x) N
  rw [index_comap_extendByZero hIJ, Fintype.card_coe] at h
  -- restriction to `J` maps these points bijectively to the points of a coset of `Λ ∩ ℤ ^ J` in the box
  have hmem {d : σ → ℕ} (hd : I.restrict d = c) :
      (fun j : J ↦ (d j : ℤ)) - J.restrict x ∈ Λ.comap E ↔ (fun i ↦ (d i : ℤ)) ∈ Λ := by
    have : E ((fun j : J ↦ (d j : ℤ)) - J.restrict x) = (fun i ↦ (d i : ℤ)) - x := by
      ext i
      by_cases hi : i ∈ J
      · exact Subtype.val_injective.extend_apply ((fun j : J ↦ (d j : ℤ)) - J.restrict x) 0 ⟨i, hi⟩
      · have hi' : i ∈ I := not_not.1 (mt (mem_iff_notMem hIJ i).2 hi)
        refine (Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ j.2)).trans ?_
        have h1 := congrFun hd ⟨i, hi'⟩
        have h2 := hxc ⟨i, hi'⟩
        simp only [restrict_def] at h1
        simp [h1, h2]
    rw [AddSubgroup.mem_comap, this, sub_eq_add_neg, add_mem_cancel_right (neg_mem hx)]
  have himage : {y : J → ℕ | (∀ j, y j ≤ N) ∧ (fun j ↦ (y j : ℤ)) - J.restrict x ∈ Λ.comap E} =
      J.restrict '' {d : σ → ℕ | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d = c} := by
    ext y
    constructor
    · rintro ⟨hy, hyΛ⟩
      let d (i : σ) : ℕ := if hi : i ∈ I then c ⟨i, hi⟩ else y ⟨i, (mem_iff_notMem hIJ i).2 hi⟩
      have hdI : I.restrict d = c := funext fun i ↦ dite_eq_left i.2
      have hdJ : J.restrict d = y := funext fun j ↦ dite_eq_right ((mem_iff_notMem hIJ j).1 j.2)
      refine ⟨d, ⟨fun i ↦ ?_, (hmem hdI).1 (by rwa [← hdJ] at hyΛ), hdI⟩, hdJ⟩
      by_cases hi : i ∈ I
      · simpa [d, hi] using hN ⟨i, hi⟩
      · simpa [d, hi] using hy ⟨i, _⟩
    · rintro ⟨d, ⟨hdN, hdΛ, hdI⟩, rfl⟩
      exact ⟨fun j ↦ hdN j, (hmem hdI).2 hdΛ⟩
  rwa [himage, Set.InjOn.ncard_image] at h
  rintro d ⟨-, -, hd⟩ d' ⟨-, -, hd'⟩ hdd'
  ext i
  by_cases hi : i ∈ I
  · exact congrFun (hd.trans hd'.symm) ⟨i, hi⟩
  · exact congrFun hdd' ⟨i, (mem_iff_notMem hIJ i).2 hi⟩

/-- Let `Λ` be a subgroup of finite index in `ℤ ^ σ` and `σ` the disjoint union of `I` and `J`. Let `F` be a set of
vectors in `[0, N] ^ I`, and let `e` be the number of those that extend to an element of `Λ`. Let `m` be the index of
`Λ ∩ ℤ ^ J` in `ℤ ^ J`. The number of points of `Λ` in the box `[0, N] ^ σ` whose coordinates in `I` form an element of
`F` differs from `e / m * (N + 1) ^ #J` by at most `e * (m - 1) * (N + 1) ^ (#J - 1)`. -/
theorem abs_ncard_lattice_box_sub_le {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ)) [Λ.FiniteIndex]
    {F : Set (I → ℕ)} {N : ℕ} (hF : ∀ c ∈ F, ∀ i, c i ≤ N) :
    |({d : σ → ℕ | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F}.ncard : ℝ) -
        {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}.ncard / Λ.relIndex (.pi I fun _ ↦ ⊥) * (N + 1) ^ #J| ≤
      {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}.ncard * (Λ.relIndex (.pi I fun _ ↦ ⊥) - 1) * (N + 1) ^ (#J - 1) := by
  classical
  have hbox (τ : Type _) [Fintype τ] : {d : τ → ℕ | ∀ i, d i ≤ N}.Finite :=
    (Fintype.piFinset fun _ : τ ↦ range (N + 1)).finite_toSet.subset fun d hd ↦ by simpa using hd
  set F' : Set (I → ℕ) := {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}
  have hF' : F'.Finite := (hbox I).subset fun c hc ↦ hF c hc.1
  set A : Set (σ → ℕ) := {d | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F}
  have hA : A.Finite := (hbox σ).subset fun d hd ↦ hd.1
  -- sort the points by their coordinates in `I`
  have hsum : (A.ncard : ℝ) = ∑ c ∈ hF'.toFinset,
      ({d : σ → ℕ | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d = c}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card A hA, card_eq_sum_card_fiberwise (f := I.restrict) (t := hF'.toFinset), Nat.cast_sum]
    · refine sum_congr rfl fun c hc ↦ ?_
      rw [← Set.ncard_coe_finset]
      congr 2
      ext d
      have hc' : c ∈ F := (hF'.mem_toFinset.1 hc).1
      simp only [coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, A]
      constructor
      · rintro ⟨⟨h1, h2, -⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨⟨h1, h2, hc'⟩, rfl⟩
    · intro d hd
      obtain ⟨-, h1, h2⟩ := hA.mem_toFinset.1 hd
      exact hF'.mem_toFinset.2 ⟨h2, _, h1, fun i ↦ rfl⟩
  rw [hsum, Set.ncard_eq_toFinset_card F' hF', div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul, ← sum_const,
    ← sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_card_nsmul _ _ _ fun c hc ↦
    have hc := hF'.mem_toFinset.1 hc
    abs_ncard_fiber_sub_le hIJ Λ hc.2 (hF c hc.1)

/-- If `c` extends to an element of `Λ`, then it also extends to one whose coordinates in `J` are natural numbers
greater than `H`. -/
private theorem exists_restrict_eq {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ)) [Λ.FiniteIndex]
    {c : I → ℕ} (hc : ∃ x ∈ Λ, ∀ i : I, x i = c i) (H : ℕ) :
    ∃ d : σ → ℕ, (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d = c ∧ ∀ j ∈ J, H < d j := by
  classical
  obtain ⟨x, hx, hxc⟩ := hc
  -- add a large multiple of the index of `Λ` to the coordinates in `J`
  let t : ℕ := ∑ j, (x j).natAbs + H + 1
  let y : σ → ℤ := x + Λ.index • fun i ↦ if i ∈ J then (t : ℤ) else 0
  have hyI (i : I) : y i = c i := by simp [y, (mem_iff_notMem hIJ.symm (i : σ)).1 i.2, hxc]
  have hyJ (j : σ) (hj : j ∈ J) : H < y j := by
    have h1 := single_le_sum (f := fun j ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    have h2 : t ≤ Λ.index * t :=
      Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero)
    have h3 : y j = x j + (Λ.index * t : ℕ) := by simp [y, hj]
    omega
  have hy : (fun i ↦ ((y i).toNat : ℤ)) = y := funext fun i ↦ Int.toNat_of_nonneg <| by
    by_cases hi : i ∈ J
    · exact (Int.natCast_nonneg H).trans (hyJ i hi).le
    · rw [hyI ⟨i, not_not.1 (mt (mem_iff_notMem hIJ i).2 hi)⟩]
      exact Int.natCast_nonneg _
  refine ⟨fun i ↦ (y i).toNat, ?_, funext fun i ↦ by simp [hyI], fun j hj ↦ Int.lt_toNat.2 (hyJ j hj)⟩
  rw [hy]
  exact add_mem hx (Λ.nsmul_index_mem _)

/-- Let `Λ` be a subgroup of finite index in `ℤ ^ σ` and `σ` the disjoint union of `I` and `J`. Let `S` be a set of
vectors in `ℕ ^ σ` whose coordinates in `I` are at most `H`, and let `F` be a set of vectors in `ℕ ^ I`. Suppose that a
vector whose coordinates in `J` are all greater than `H` is in `S` if and only if it is in `Λ` and its coordinates in
`I` form an element of `F`. Let `e` be the number of elements of `F` that extend to an element of `Λ`; their coordinates
are at most `H`, so there are only finitely many. Let `m` be the index of `Λ ∩ ℤ ^ J` in `ℤ ^ J`. Then the number of
elements of `S` in the box `[0, N] ^ σ` is `e / m * (N + 1) ^ #J + O(N ^ (#J - 1))`. Used for Theorem 27.6. -/
theorem isBigO_ncard_lattice_box_of_forall_lt {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ))
    [Λ.FiniteIndex] {F : Set (I → ℕ)} {S : Set (σ → ℕ)} {H : ℕ} (hS : ∀ d ∈ S, ∀ i ∈ I, d i ≤ H)
    (hSF : ∀ d, (∀ j ∈ J, H < d j) → (d ∈ S ↔ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F)) :
    (fun N : ℕ ↦ ({d ∈ S | ∀ i, d i ≤ N}.ncard : ℝ) -
        {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}.ncard / Λ.relIndex (.pi I fun _ ↦ ⊥) * (N + 1) ^ #J)
      =O[atTop] fun N ↦ (N : ℝ) ^ (#J - 1) := by
  classical
  set F' : Set (I → ℕ) := {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}
  -- the elements of `F'` are at most `H`, because they extend to elements of `S`
  have hF' : ∀ c ∈ F', ∀ i, c i ≤ H := by
    rintro c ⟨hc, hx⟩ i
    obtain ⟨d, hdΛ, rfl, hdJ⟩ := exists_restrict_eq hIJ Λ hx H
    exact hS d ((hSF d hdJ).2 ⟨hdΛ, hc⟩) i i.2
  -- the points with a small coordinate in `J`
  let T (N : ℕ) : Set (σ → ℕ) := {d | (∀ i, d i ≤ N) ∧ (∀ i ∈ I, d i ≤ H) ∧ ∃ j ∈ J, d j ≤ H}
  have hbox (N : ℕ) : {d : σ → ℕ | ∀ i, d i ≤ N}.Finite :=
    (Fintype.piFinset fun _ : σ ↦ range (N + 1)).finite_toSet.subset fun d hd ↦ by simpa using hd
  have hT (N : ℕ) : (T N).ncard ≤ #J * ((N + 1) ^ (#J - 1) * (H + 1) ^ Fintype.card σ) := by
    let U : Finset (σ → ℕ) := J.biUnion fun j ↦
      Fintype.piFinset fun i ↦ if i ∈ J.erase j then range (N + 1) else range (H + 1)
    have hTU : T N ⊆ U := by
      rintro d ⟨h1, h2, j, hj, h3⟩
      refine mem_coe.2 (mem_biUnion.2 ⟨j, hj, Fintype.mem_piFinset.2 fun i ↦ ?_⟩)
      split_ifs with hi
      · exact mem_range_succ_iff.2 (h1 i)
      · refine mem_range_succ_iff.2 ?_
        rcases eq_or_ne i j with rfl | hij
        · exact h3
        · exact h2 i (not_not.1 (mt (mem_iff_notMem hIJ i).2 fun h ↦ hi (mem_erase.2 ⟨hij, h⟩)))
    refine (Set.ncard_le_ncard hTU U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_biUnion_le_card_mul _ _ _ fun j hj ↦ ?_
    rw [Fintype.card_piFinset]
    simp only [apply_ite card, card_range, prod_ite, prod_const, filter_mem_eq_inter, univ_inter, card_erase_of_mem hj]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right H.succ_pos (card_le_univ _))
  set m := Λ.relIndex (.pi I fun _ ↦ ⊥)
  refine .of_bound ((#J * (H + 1) ^ Fintype.card σ + F'.ncard * (m - 1)) * 2 ^ (#J - 1)) ?_
  filter_upwards [eventually_ge_atTop (max H 1)] with N hN
  -- outside `T N` the set `S` consists of the points of `Λ` with coordinates in `F'`
  have h := abs_ncard_lattice_box_sub_le hIJ Λ fun c hc i ↦ (hF' c hc i).trans (le_of_max_le_left hN)
  rw [show {c ∈ F' | ∃ x ∈ Λ, ∀ i : I, x i = c i} = F' from Set.ext fun c ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2⟩⟩] at h
  set P : Set (σ → ℕ) := {d | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F'}
  have hSP : {d ∈ S | ∀ i, d i ≤ N} ⊆ P ∪ T N := fun d ⟨hd, hdN⟩ ↦ by
    by_cases hj : ∀ j ∈ J, H < d j
    · obtain ⟨h1, h2⟩ := (hSF d hj).1 hd
      exact .inl ⟨hdN, h1, h2, _, h1, fun i ↦ rfl⟩
    · push Not at hj
      exact .inr ⟨hdN, hS d hd, hj⟩
  have hPS : P ⊆ {d ∈ S | ∀ i, d i ≤ N} ∪ T N := fun d ⟨hdN, h1, h2⟩ ↦ by
    by_cases hj : ∀ j ∈ J, H < d j
    · exact .inl ⟨(hSF d hj).2 ⟨h1, h2.1⟩, hdN⟩
    · push Not at hj
      exact .inr ⟨hdN, fun i hi ↦ hF' _ h2 ⟨i, hi⟩, hj⟩
  have hTf : (T N).Finite := (hbox N).subset fun d hd ↦ hd.1
  have hPf : P.Finite := (hbox N).subset fun d hd ↦ hd.1
  have hSf : {d ∈ S | ∀ i, d i ≤ N}.Finite := (hbox N).subset fun d hd ↦ hd.2
  have h1 := (Set.ncard_le_ncard hSP (hPf.union hTf)).trans (Set.ncard_union_le _ _)
  have h2 := (Set.ncard_le_ncard hPS (hSf.union hTf)).trans (Set.ncard_union_le _ _)
  have h3 : |({d ∈ S | ∀ i, d i ≤ N}.ncard : ℝ) - P.ncard| ≤ (T N).ncard := by
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨mod_cast h1, mod_cast h2⟩
  have h4 : ((T N).ncard : ℝ) ≤ #J * ((N + 1) ^ (#J - 1) * (H + 1) ^ Fintype.card σ) := by exact_mod_cast hT N
  have hm : (1 : ℝ) ≤ m := by
    have h0 : m ≠ 0 := (index_comap_extendByZero hIJ Λ).symm.trans_ne AddSubgroup.FiniteIndex.index_ne_zero
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h5 : ((N : ℝ) + 1) ^ (#J - 1) ≤ 2 ^ (#J - 1) * N ^ (#J - 1) := by
    rw [← mul_pow]
    have : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
    gcongr
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ _ := abs_sub_le _ (P.ncard : ℝ) _
    _ ≤ #J * ((N + 1) ^ (#J - 1) * (H + 1) ^ Fintype.card σ) + F'.ncard * (m - 1) * (N + 1) ^ (#J - 1) :=
      add_le_add (h3.trans h4) h
    _ = (#J * (H + 1) ^ Fintype.card σ + F'.ncard * (m - 1)) * (N + 1) ^ (#J - 1) := by ring
    _ ≤ (#J * (H + 1) ^ Fintype.card σ + F'.ncard * (m - 1)) * (2 ^ (#J - 1) * N ^ (#J - 1)) := by
      have := sub_nonneg.2 hm
      gcongr
    _ = _ := by ring

/-- Let `Λ` be a subgroup of finite index in `ℤ ^ σ` and `σ` the disjoint union of `I` and `J`. Let `F` be a finite set
of vectors in `ℕ ^ I`, and let `e` be the number of those that extend to an element of `Λ`. Let `m` be the index of
`Λ ∩ ℤ ^ J` in `ℤ ^ J`. The number of points of `Λ` in the box `[0, N] ^ σ` whose coordinates in `I` form an element of
`F` is `e / m * (N + 1) ^ #J + O(N ^ (#J - 1))`. -/
theorem isBigO_ncard_lattice_box {I J : Finset σ} (hIJ : IsCompl I J) (Λ : AddSubgroup (σ → ℤ)) [Λ.FiniteIndex]
    {F : Set (I → ℕ)} (hF : F.Finite) :
    (fun N : ℕ ↦ ({d : σ → ℕ | (∀ i, d i ≤ N) ∧ (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F}.ncard : ℝ) -
        {c ∈ F | ∃ x ∈ Λ, ∀ i : I, x i = c i}.ncard / Λ.relIndex (.pi I fun _ ↦ ⊥) * (N + 1) ^ #J)
      =O[atTop] fun N ↦ (N : ℝ) ^ (#J - 1) := by
  obtain ⟨H, hH⟩ : ∃ H, ∀ c ∈ F, ∀ i, c i ≤ H :=
    ⟨hF.toFinset.sup fun c ↦ univ.sup c, fun c hc i ↦
      (le_sup (mem_univ i)).trans (le_sup (f := fun c : I → ℕ ↦ univ.sup c) (hF.mem_toFinset.2 hc))⟩
  have h := isBigO_ncard_lattice_box_of_forall_lt hIJ Λ
    (S := {d | (fun i ↦ (d i : ℤ)) ∈ Λ ∧ I.restrict d ∈ F}) (fun d hd i hi ↦ hH _ hd.2 ⟨i, hi⟩) fun d _ ↦ Iff.rfl
  simpa only [Set.mem_ofPred_eq, and_comm, and_assoc, and_left_comm] using h

end Functoriality
