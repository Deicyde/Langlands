/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree

/-!
# Walks with steps of length zero or two in a regular tree

In a `(q + 1)`-regular tree consider the walks in which every step stays at a vertex or goes to a vertex at distance
two. The number of such walks with `l` steps between two vertices at distance `2 d` is the value at `q` of a polynomial
`evenWalkPoly l d` that does not depend on the tree (`card_evenWalks`). The vertices of the tree of `SL₂` over a
discretely valued field are the homothety classes of lattices in a plane, so this also counts the chains of such classes
in which any two successive terms are equal or have distance two (`card_evenWalks_latticeClass`).

The value of the polynomial at `q = 1` is the coefficient of `X ^ d` in `(X + 1 + X⁻¹) ^ l` (`eval_one_evenWalkPoly`).
The last section contains the properties of these coefficients that the paper needs: they are at most `3 ^ l`, they
vanish for `d > l`, the coefficient for `l = 2` and `d = 0` is `3`, and they are the only solution of a triangular
system with binomial coefficients on the other side (`eq_coeff_trinomial_pow_of_sum_choose_mul`). All this is used for
Theorem 25.1.

*Proof of the count.* By induction on `l`: the first step of a walk from `x` to `y` goes to a vertex `z` with
`dist x z ∈ {0, 2}`. A sum over these `z` is, up to a multiple of the term for `x`, a double sum over the neighbours of
the neighbours of `x`. One neighbour of a vertex `x ≠ y` is closer to `y`, and the other `q` neighbours are farther
away. This gives the recursion that defines `evenWalkPoly`.
-/

@[expose] public section

open Finset LaurentPolynomial Polynomial

namespace Functoriality

/-- The polynomials that count the walks with steps of length zero or two in a regular tree, see `card_evenWalks`. They
are defined by recursion on the number `l` of steps. A vertex at distance `2 (d + 1)` from the end of the walk has `1`
vertex at distance zero or two that is closer to the end, `q ^ 2` that are farther away, and `q` with the same distance,
where the vertex itself is counted. For the end of the walk these numbers are `0`, `q ^ 2 + q` and `1`. -/
noncomputable def evenWalkPoly : ℕ → ℕ → ℕ[X]
  | 0, d => if d = 0 then 1 else 0
  | l + 1, 0 => evenWalkPoly l 0 + (X ^ 2 + X) * evenWalkPoly l 1
  | l + 1, d + 1 => evenWalkPoly l d + X * evenWalkPoly l (d + 1) + X ^ 2 * evenWalkPoly l (d + 2)

/-! ### Walks in a regular tree -/

section Tree

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-- The sum of a function of the distance to `y` over the neighbours of `x`. -/
private theorem sum_neighborFinset [G.LocallyFinite] (hG : G.IsTree) (hq : ∀ v, G.degree v = q + 1) (h : ℕ → ℕ)
    (x y : V) : ∑ w ∈ G.neighborFinset x, h (G.dist y w) =
      if G.dist y x = 0 then (q + 1) * h 1 else h (G.dist y x - 1) + q * h (G.dist y x + 1) := by
  classical
  split_ifs with h0
  · obtain rfl : y = x := by simpa [hG.connected.dist_eq_zero_iff] using h0
    rw [sum_congr rfl fun w hw ↦ by
      rw [SimpleGraph.dist_eq_one_iff_adj.2 ((G.mem_neighborFinset _ _).1 hw)]]
    simp [hq]
  · -- exactly one neighbour `w₀` of `x` is closer to `y`
    obtain ⟨w₀, ⟨hw₀, hlt⟩, huniq⟩ := hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected y x)
      (fun hxy ↦ h0 (by simp [hxy]))
    have hmem : w₀ ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).2 hw₀
    have h₁ : G.dist y w₀ = G.dist y x - 1 := by
      have := hG.dist_eq_dist_add_one_of_adj y hw₀
      omega
    rw [← add_sum_erase _ _ hmem, h₁, sum_congr rfl fun w hw ↦ ?_, sum_const, card_erase_of_mem hmem,
      SimpleGraph.card_neighborFinset_eq_degree, hq, smul_eq_mul, Nat.add_sub_cancel]
    obtain ⟨hne, hw⟩ := mem_erase.1 hw
    have hadj := (G.mem_neighborFinset _ _).1 hw
    have := hG.dist_eq_dist_add_one_of_adj y hadj
    have : ¬ G.dist y w < G.dist y x := fun h ↦ hne (huniq w ⟨hadj, h⟩)
    rw [show G.dist y w = G.dist y x + 1 by omega]

/-- In a tree, two different neighbours of a vertex have distance two. -/
private theorem dist_eq_two (hG : G.IsTree) {x w z : V} (hw : G.Adj x w) (hz : G.Adj w z) (hne : z ≠ x) :
    G.dist z x = 2 := by
  have h₁ : G.dist z w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hz.symm
  have h₂ : G.dist z x ≠ 0 := by simpa [hG.connected.dist_eq_zero_iff] using hne
  have := hG.dist_eq_dist_add_one_of_adj z hw
  omega

/-- The vertex `x` and the neighbours of its neighbours. -/
private noncomputable def evenBall [G.LocallyFinite] [DecidableEq V] (x : V) : Finset V :=
  insert x ((G.neighborFinset x).biUnion fun w ↦ (G.neighborFinset w).erase x)

/-- In a tree, `evenBall x` consists of the vertices at distance zero or two from `x`. -/
private theorem mem_evenBall [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree) {x z : V} :
    z ∈ evenBall (G := G) x ↔ x = z ∨ G.dist x z = 2 := by
  simp only [evenBall, mem_insert, mem_biUnion, mem_erase, SimpleGraph.mem_neighborFinset]
  refine or_congr eq_comm ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, hw, hne, hz⟩
    rw [G.dist_comm, dist_eq_two hG hw hz hne]
  · obtain ⟨w, hw, hz⟩ := SimpleGraph.exists_adj_of_dist_eq_two h
    refine ⟨w, hw, ?_, hz.symm⟩
    rintro rfl
    simp at h

/-- A sum over the vertices at distance zero or two from `x` as a double sum over the neighbours of the neighbours. -/
private theorem sum_evenBall [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree) (hq : ∀ v, G.degree v = q + 1)
    (h : ℕ → ℕ) (x y : V) : ∑ z ∈ evenBall (G := G) x, h (G.dist y z) + q * h (G.dist y x) =
      ∑ w ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset w, h (G.dist y z) := by
  -- a vertex at distance two from `x` has only one neighbour in common with `x`
  have hd : (G.neighborFinset x : Set V).PairwiseDisjoint fun w ↦ (G.neighborFinset w).erase x := by
    intro w hw w' hw' hne
    refine disjoint_left.2 fun z hz hz' ↦ hne ?_
    simp only [mem_coe, mem_erase, SimpleGraph.mem_neighborFinset] at hw hw' hz hz'
    have h2 := dist_eq_two hG hw hz.2 hz.1
    refine (hG.isAcyclic.existsUnique_adj_dist_lt (hG.connected z x) hz.1.symm).unique ⟨hw, ?_⟩ ⟨hw', ?_⟩
    · rw [h2, SimpleGraph.dist_eq_one_iff_adj.2 hz.2.symm]; norm_num
    · rw [h2, SimpleGraph.dist_eq_one_iff_adj.2 hz'.2.symm]; norm_num
  rw [evenBall, sum_insert (by simp), sum_biUnion hd]
  have hx : ∀ w ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset w, h (G.dist y z) =
      h (G.dist y x) + ∑ z ∈ (G.neighborFinset w).erase x, h (G.dist y z) := fun w hw ↦
    (add_sum_erase _ (fun z ↦ h (G.dist y z))
      ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hw).symm)).symm
  rw [sum_congr rfl hx, sum_add_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, hq, smul_eq_mul]
  ring

/-- A chain of `l + 1` steps is a first step followed by a chain of `l` steps. -/
private def chainEquiv (S : V → V → Prop) (l : ℕ) (x y : V) :
    {v : Fin (l + 2) → V // v 0 = x ∧ v (Fin.last (l + 1)) = y ∧ ∀ i : Fin (l + 1), S (v i.castSucc) (v i.succ)} ≃
      Σ z : {z // S x z}, {v : Fin (l + 1) → V // v 0 = z ∧ v (Fin.last l) = y ∧
        ∀ i : Fin l, S (v i.castSucc) (v i.succ)} where
  toFun v := ⟨⟨v.1 1, by simpa [v.2.1] using v.2.2.2 0⟩, Fin.tail v.1, rfl, v.2.2.1, fun i ↦ v.2.2.2 i.succ⟩
  invFun v := ⟨Fin.cons x v.2.1, rfl, v.2.2.2.1, fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa [v.2.2.1] using v.1.2
    | succ i => exact v.2.2.2.2 i⟩
  left_inv v := Subtype.ext (by simp [← v.2.1])
  right_inv v := by
    obtain ⟨⟨z, hz⟩, v, h0, h⟩ := v
    change v 0 = z at h0
    subst h0
    rfl

/-- **Walks with steps of length zero or two in a regular tree.** Let `x` and `y` be vertices at distance `2 d` in a
tree in which every vertex has `q + 1` neighbours. The number of sequences `v 0 = x, v 1, …, v l = y` of vertices in
which any two successive terms are equal or have distance two is the value of the polynomial `evenWalkPoly l d` at
`q`. -/
theorem card_evenWalks (hG : G.IsTree) (hq : ∀ v, Nat.card (G.neighborSet v) = q + 1) (l d : ℕ) {x y : V}
    (hxy : G.dist x y = 2 * d) :
    Nat.card {v : Fin (l + 1) → V // v 0 = x ∧ v (Fin.last l) = y ∧
      ∀ i : Fin l, v i.castSucc = v i.succ ∨ G.dist (v i.castSucc) (v i.succ) = 2} =
      (evenWalkPoly l d).eval q := by
  classical
  have : G.LocallyFinite := fun v ↦ by
    have := Nat.finite_of_card_ne_zero (α := G.neighborSet v) (by simp [hq])
    exact Fintype.ofFinite _
  have hq' (v) : G.degree v = q + 1 := by
    rw [← hq v, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  -- the walks from `x` to `y` with `l` steps
  let W (l : ℕ) (x : V) := {v : Fin (l + 1) → V // v 0 = x ∧ v (Fin.last l) = y ∧
    ∀ i : Fin l, v i.castSucc = v i.succ ∨ G.dist (v i.castSucc) (v i.succ) = 2}
  suffices H : ∀ x, 2 ∣ G.dist y x →
      Finite (W l x) ∧ Nat.card (W l x) = (evenWalkPoly l (G.dist y x / 2)).eval q by
    rw [G.dist_comm] at hxy
    simpa [hxy] using (H x (by simp [hxy])).2
  clear hxy d x
  induction l with
  | zero =>
    intro x hx
    have h : x = y ↔ G.dist y x / 2 = 0 := by
      rw [eq_comm, ← hG.connected.dist_eq_zero_iff]
      omega
    have e : W 0 x ≃ {_u : Unit // G.dist y x / 2 = 0} :=
      { toFun v := ⟨(), h.1 (v.2.1.symm.trans v.2.2.1)⟩
        invFun u := ⟨fun _ ↦ x, rfl, h.2 u.2, fun i ↦ i.elim0⟩
        left_inv v := Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0, v.2.1])
        right_inv u := rfl }
    refine ⟨.of_equiv _ e.symm, (Nat.card_congr e).trans ?_⟩
    by_cases hd : G.dist y x / 2 = 0 <;> simp [evenWalkPoly, hd]
  | succ l ih =>
    intro x hx
    -- the first step goes to a vertex of `evenBall x`, again at even distance from `y`
    have hS (z : V) : z ∈ evenBall (G := G) x ↔ x = z ∨ G.dist x z = 2 := mem_evenBall hG
    have : Fintype {z // x = z ∨ G.dist x z = 2} := Fintype.subtype (evenBall (G := G) x) hS
    have heven (z : V) (hz : x = z ∨ G.dist x z = 2) : 2 ∣ G.dist y z := by
      rcases hz with rfl | hz
      · exact hx
      · obtain ⟨w, hxw, hzw⟩ := SimpleGraph.exists_adj_of_dist_eq_two hz
        have := hG.dist_eq_dist_add_one_of_adj y hxw
        have := hG.dist_eq_dist_add_one_of_adj y hzw
        omega
    have := fun z : {z // x = z ∨ G.dist x z = 2} ↦ (ih z.1 (heven z.1 z.2)).1
    let e : W (l + 1) x ≃ Σ z : {z // x = z ∨ G.dist x z = 2}, W l z :=
      chainEquiv (fun a b ↦ a = b ∨ G.dist a b = 2) l x y
    refine ⟨.of_equiv _ e.symm, ?_⟩
    let h (m : ℕ) : ℕ := (evenWalkPoly l (m / 2)).eval q
    have h₁ : Nat.card (W (l + 1) x) = ∑ z ∈ evenBall (G := G) x, h (G.dist y z) := by
      rw [Nat.card_congr e, Nat.card_sigma, sum_subtype _ hS]
      exact sum_congr rfl fun z _ ↦ (ih z.1 (heven z.1 z.2)).2
    -- the double sum over the neighbours of the neighbours, by the distances to `y`
    have h₂ := sum_evenBall hG hq' h x y
    rw [sum_congr rfl fun w _ ↦ sum_neighborFinset hG hq' h w y,
      sum_neighborFinset hG hq' (fun m ↦ if m = 0 then (q + 1) * h 1 else h (m - 1) + q * h (m + 1)) x y] at h₂
    obtain ⟨d, hd⟩ := hx
    rw [h₁, hd, Nat.mul_div_cancel_left _ two_pos]
    rw [hd] at h₂
    rcases d with _ | d
    · simp only [mul_zero, ite_true, one_ne_zero, ite_false, Nat.sub_self, Nat.reduceAdd] at h₂
      simp only [h, Nat.zero_div, Nat.reduceDiv, evenWalkPoly, eval_add, eval_mul, eval_pow, eval_X] at h₂ ⊢
      linarith
    · have e₁ : 2 * (d + 1) - 1 - 1 = 2 * d := by omega
      have e₂ : 2 * (d + 1) - 1 + 1 = 2 * (d + 1) := by omega
      have e₃ : 2 * (d + 1) + 1 + 1 = 2 * (d + 2) := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, e₁, e₂, e₃]
        at h₂
      simp only [h, Nat.mul_div_cancel_left _ two_pos] at h₂ ⊢
      simp only [evenWalkPoly, eval_add, eval_mul, eval_pow, eval_X]
      linarith

end Tree

/-- **Chains of lattices.** Let `O` be a discrete valuation ring with fraction field `K` and finite residue field, and
let `V` be a plane over `K`. Let `x` and `y` be homothety classes of lattices at distance `2 d` in the tree of `V`. The
number of sequences `v 0 = x, v 1, …, v l = y` of classes in which any two successive terms are equal or have distance
two is the value of the polynomial `evenWalkPoly l d` at the number of elements of the residue field. Used for
Theorem 25.1. -/
theorem card_evenWalks_latticeClass {O K V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup V] [Module O V]
    [Module K V] [IsScalarTower O K V] (hV : Module.finrank K V = 2) (l d : ℕ) {x y : TauCeti.LatticeClass O K V}
    (hxy : (TauCeti.LatticeClass.graph O K V).dist x y = 2 * d) :
    Nat.card {v : Fin (l + 1) → TauCeti.LatticeClass O K V // v 0 = x ∧ v (Fin.last l) = y ∧ ∀ i : Fin l,
      v i.castSucc = v i.succ ∨ (TauCeti.LatticeClass.graph O K V).dist (v i.castSucc) (v i.succ) = 2} =
      (evenWalkPoly l d).eval (Nat.card (IsLocalRing.ResidueField O)) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  exact card_evenWalks (TauCeti.LatticeClass.graph_isTree hV.le) (TauCeti.LatticeClass.natCard_neighborSet hV) l d hxy

/-! ### The coefficients of the powers of `X + 1 + X⁻¹` -/

/-- The recursion for the coefficients of the powers of `X + 1 + X⁻¹`. -/
private theorem coeff_trinomial_pow_succ (l : ℕ) (m : ℤ) :
    ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ (l + 1)).coeff m = ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff (m - 1) +
      ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff m + ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff (m + 1) := by
  rw [pow_succ, mul_add, mul_add, mul_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
    add_apply, coeff_mul_T, coeff_mul_T, sub_neg_eq_add]

/-- The powers of `X + 1 + X⁻¹` are symmetric. -/
private theorem coeff_trinomial_pow_neg (l : ℕ) (m : ℤ) :
    ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff (-m) = ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff m := by
  rw [← invert_apply, map_pow]
  simp [add_comm, add_left_comm]

/-- **The value at `q = 1`.** The value of the polynomial `evenWalkPoly l d` at `1` is the coefficient of `X ^ d` in
`(X + 1 + X⁻¹) ^ l`. Used for Theorem 25.1. -/
theorem eval_one_evenWalkPoly (l d : ℕ) :
    (evenWalkPoly l d).eval 1 = ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff d := by
  induction l generalizing d with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply]
    by_cases hd : d = 0 <;> simp [evenWalkPoly, hd]
  | succ l ih =>
    rw [coeff_trinomial_pow_succ]
    rcases d with _ | d
    · have := coeff_trinomial_pow_neg l 1
      simp only [evenWalkPoly, eval_add, eval_mul, eval_pow, eval_X, ih, Nat.cast_zero, zero_sub, this, zero_add,
        Nat.cast_one]
      ring
    · simp only [evenWalkPoly, eval_add, eval_mul, eval_pow, eval_X, ih, one_pow, one_mul]
      push_cast
      rw [add_sub_cancel_right, add_assoc (d : ℤ) 1 1, one_add_one_eq_two]

/-- The coefficients of `(X + 1 + X⁻¹) ^ l` are at most `3 ^ l`. For `l = 2 m` this is the bound `9 ^ m` that is used
for Theorem 25.1. -/
theorem coeff_trinomial_pow_le (l : ℕ) (m : ℤ) : ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff m ≤ 3 ^ l := by
  induction l generalizing m with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply]
    split_ifs <;> simp
  | succ l ih =>
    rw [coeff_trinomial_pow_succ, pow_succ]
    linarith [ih (m - 1), ih m, ih (m + 1)]

/-- The coefficient of `X ^ m` in `(X + 1 + X⁻¹) ^ l` is zero for `m > l`. -/
theorem coeff_trinomial_pow_eq_zero_of_lt {l : ℕ} {m : ℤ} (h : l < m) :
    ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff m = 0 := by
  induction l generalizing m with
  | zero => rw [pow_zero, ← T_zero, T_apply, ite_eq_right (by push_cast at h; omega)]
  | succ l ih =>
    push_cast at h
    rw [coeff_trinomial_pow_succ, ih (by omega), ih (by omega), ih (by omega)]

/-- The constant term of `(X + 1 + X⁻¹) ^ 2` is `3`. Used for Theorem 25.1. -/
theorem coeff_trinomial_sq_zero : ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ 2).coeff 0 = 3 := by
  rw [coeff_trinomial_pow_succ, coeff_trinomial_pow_succ, coeff_trinomial_pow_succ, coeff_trinomial_pow_succ]
  simp only [pow_zero, ← T_zero, T_apply]
  norm_num

/-- The binomial expansion of `(1 + (X + 1 + X⁻¹)) ^ l = (X + 1) ^ (2 l) X ^ (- l)`: the sum over `j` of `l.choose j`
times the coefficient of `X ^ d` in `(X + 1 + X⁻¹) ^ (l - j)` is `(2 l).choose (l + d)`. -/
theorem sum_choose_mul_coeff_trinomial_pow (l d : ℕ) :
    ∑ j ∈ range (l + 1), l.choose j * ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ (l - j)).coeff d = (2 * l).choose (l + d) := by
  have h₁ : (1 + (T 1 + 1 + T (-1)) : ℕ[T;T⁻¹]) ^ l = toLaurent ((X + 1) ^ (2 * l) : ℕ[X]) * T (-l) := by
    have : (1 + (T 1 + 1 + T (-1)) : ℕ[T;T⁻¹]) = (T 1 + 1) ^ 2 * T (-1) := by
      have h : (T 1 * T (-1) : ℕ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
      calc (1 + (T 1 + 1 + T (-1)) : ℕ[T;T⁻¹]) = T 1 * 1 + 2 * 1 + T (-1) := by ring
        _ = T 1 * (T 1 * T (-1)) + 2 * (T 1 * T (-1)) + T (-1) := by rw [h]
        _ = _ := by ring
    rw [this, mul_pow, ← pow_mul, T_pow]
    simp
  have h₂ := congrArg (fun f ↦ f.coeff (d : ℤ)) h₁
  simp only [coeff_mul_T, sub_neg_eq_add] at h₂
  rw [show ((d : ℤ) + l) = ((l + d : ℕ) : ℤ) by push_cast; ring, coeff_toLaurent_natCast, coeff_X_add_one_pow] at h₂
  rw [← Nat.cast_id ((2 * l).choose (l + d)), ← h₂, add_pow]
  simp only [one_pow, one_mul, AddMonoidAlgebra.coeff_sum, sum_apply, ← nsmul_eq_mul',
    AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]

/-- **The triangular system.** The coefficients of `X ^ d` in the powers of `X + 1 + X⁻¹` are determined by the binomial
expansion `sum_choose_mul_coeff_trinomial_pow`: if numbers `c l` satisfy
`∑ j, l.choose j * c (l - j) = (2 l).choose (l + d)` for all `l`, then `c l` is the coefficient of `X ^ d` in
`(X + 1 + X⁻¹) ^ l`. Used for Theorem 25.1. -/
theorem eq_coeff_trinomial_pow_of_sum_choose_mul (d : ℕ) (c : ℕ → ℕ)
    (hc : ∀ l, ∑ j ∈ range (l + 1), l.choose j * c (l - j) = (2 * l).choose (l + d)) (l : ℕ) :
    c l = ((T 1 + 1 + T (-1) : ℕ[T;T⁻¹]) ^ l).coeff d := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    have h := (hc l).trans (sum_choose_mul_coeff_trinomial_pow l d).symm
    rw [sum_range_succ', sum_range_succ', sum_congr rfl fun j hj ↦ by
      rw [ih (l - (j + 1)) (by have := mem_range.1 hj; omega)]] at h
    simpa using h

end Functoriality
