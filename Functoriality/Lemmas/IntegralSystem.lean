/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Solving integral linear systems over a field by `decide`

Many finite checks of the paper ask for the dimension of the space of solutions of a homogeneous linear system with
integral coefficients over a field `K` of characteristic `p`, for example in a Chevalley Lie algebra. This file gives an
algorithm that Lean can run in a proof, together with the proof that its answer is right for every such field.

* `Functoriality.IntegralSystem n` is the type of the systems with `n` variables, as data: lists of integers for the
  equations. `IntegralSystem.ofLists V W f` has a variable for each entry `v` of the list `V`, an equation for each
  entry `w` of the list `W`, and the coefficients `f w v`; `IntegralSystem.ofMatrix` is the system of the rows of a
  matrix; and `S ++ S'` consists of the equations of both systems.
* `IntegralSystem.solutions K` is the space of the solutions in `Kⁿ`.
* `IntegralSystem.nullityMod p` is the number of free variables that Gaussian elimination modulo `p` finds. It is a
  natural number that `decide` computes, and `IntegralSystem.finrank_solutions` says that it is the dimension of the
  space of solutions over **every** field of characteristic `p`. The case `p = 0` is allowed.
* `IntegralSystem.nullityAway N` treats all fields in which `N` is invertible at the same time, whatever their
  characteristic. It runs the elimination over `ℤ` and divides only by divisors of powers of `N`. The answer may be
  `none`; if it is `some d`, then `d` is the dimension over all these fields (`IntegralSystem.finrank_solutions_away`).
* `IntegralSystem.finrank_span_inf` and `IntegralSystem.finrank_span_inf_ker` transport the result to subspaces of a
  vector space that are given by equations for the coefficients of linearly independent vectors.

Both algorithms are instances of `IntegralSystem.nullity?`. The elimination is free of fractions: with a pivot row `r`,
it replaces a row `r'` by `r 0 • r' - r' 0 • r`, without the first entry. Rows with `r' 0 = 0` are only shortened, which
saves most of the work, because the systems of the applications are sparse.

In a proof, `decide +kernel` is much faster than `decide` for these computations. It uses no additional axioms. To find
the number for a new system, let Lean evaluate `S.nullityMod p` in a scratch file; this is faster than a proof.

Mathlib's tactic `eval_rank` finds the rank of a matrix that is written out, with pivots that are not zero as rational
numbers. It does not apply here, because the matrices come from a table, and because a pivot may be zero in
characteristic `p`.
-/

@[expose] public section

open Module

namespace Functoriality

/-- A **homogeneous system of linear equations with integral coefficients** in `n` variables, in a form with which Lean
can compute. An entry that is missing in a row counts as zero. -/
structure IntegralSystem (n : ℕ) where
  /-- The coefficients of the equations: one list for each equation, with one entry for each variable. -/
  rows : List (List ℤ)

namespace IntegralSystem

/-- The system with one variable for each entry `v` of the list `V` and one equation for each entry `w` of the list `W`,
with the coefficients `f w v`. -/
@[simps]
def ofLists {α β : Type*} (V : List α) (W : List β) (f : β → α → ℤ) : IntegralSystem V.length where
  rows := W.map fun w ↦ V.map (f w)

/-- The system of the rows of an integral matrix. -/
@[simps]
def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : IntegralSystem n where
  rows := List.ofFn fun i ↦ List.ofFn (A i)

/-- The system of all equations of two systems in the same variables. -/
instance {n : ℕ} : Append (IntegralSystem n) where
  append S S' := ⟨S.rows ++ S'.rows⟩

/-! ### The space of solutions -/

section Solutions

variable (K : Type*) [CommRing K] {n : ℕ}

/-- The space of the solutions of the system in `Kⁿ`. -/
def solutions (S : IntegralSystem n) : Submodule K (Fin n → K) where
  carrier := {x | ∀ r ∈ S.rows, ∑ j : Fin n, (r.getD j 0 : K) * x j = 0}
  add_mem' hx hy r hr := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx r hr, hy r hr, add_zero]
  zero_mem' r _ := by simp
  smul_mem' a x hx r hr := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hx r hr, mul_zero]

variable {K}

/-- The condition for a solution: all equations hold. -/
theorem mem_solutions {S : IntegralSystem n} {x : Fin n → K} :
    x ∈ S.solutions K ↔ ∀ r ∈ S.rows, ∑ j : Fin n, (r.getD j 0 : K) * x j = 0 :=
  Iff.rfl

/-- The condition for a solution of a system that is given by two lists and the function of the coefficients. -/
theorem mem_solutions_ofLists {α β : Type*} {V : List α} {W : List β} {f : β → α → ℤ} {x : Fin V.length → K} :
    x ∈ (ofLists V W f).solutions K ↔ ∀ w ∈ W, ∑ j, (f w (V.get j) : K) * x j = 0 := by
  rw [mem_solutions, ofLists_rows, List.forall_mem_map]
  refine forall₂_congr fun w _ ↦ Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The solutions of two systems together. -/
theorem mem_solutions_append {S S' : IntegralSystem n} {x : Fin n → K} :
    x ∈ (S ++ S').solutions K ↔ x ∈ S.solutions K ∧ x ∈ S'.solutions K :=
  List.forall_mem_append

variable (K) in
/-- The kernel of an integral matrix over `K` is the space of the solutions of the system of its rows. -/
theorem solutions_ofMatrix {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (ofMatrix A).solutions K = LinearMap.ker (A.map (Int.cast : ℤ → K)).mulVecLin := by
  ext x
  rw [mem_solutions, ofMatrix_rows, List.forall_mem_ofFn_iff]
  simp [funext_iff, Matrix.mulVec, dotProduct]

end Solutions

/-! ### The algorithm -/

/-- The elimination of the first variable from the equation `r'` with the equation `r`, modulo `p`: a multiple of `r'`
minus a multiple of `r`, without the first entry. An equation without the first variable is only shortened. -/
def eliminate (p : ℕ) (r r' : List ℤ) : List ℤ :=
  if r'.headD 0 % (p : ℤ) = 0 then r'.tail
  else List.zipWithAll (fun a a' ↦ (r.headD 0 * a'.getD 0 - r'.headD 0 * a.getD 0) % (p : ℤ)) r.tail r'.tail

/-- **Gaussian elimination without fractions.** The number of free variables of the system with `n` variables and the
equations `rows`, computed modulo `p`. Only entries `a` with `pivot a = true` are used as pivots. The answer is `none`
if some variable has a nonzero coefficient but no pivot. -/
def nullity? (p : ℕ) (pivot : ℤ → Bool) : ℕ → List (List ℤ) → Option ℕ
  | 0, _ => some 0
  | n + 1, rows =>
    match rows.find? fun r ↦ pivot (r.headD 0) with
    | some r => nullity? p pivot n (rows.map (eliminate p r))
    | none =>
      if rows.all fun r ↦ r.headD 0 % (p : ℤ) = 0 then (nullity? p pivot n (rows.map List.tail)).map (· + 1) else none

/-- The number of free variables of the system modulo `p`: the dimension of its space of solutions over every field of
characteristic `p`, see `finrank_solutions`. -/
def nullityMod (p : ℕ) {n : ℕ} (S : IntegralSystem n) : ℕ :=
  (nullity? p (fun a ↦ a % (p : ℤ) ≠ 0) n S.rows).getD 0

/-- The number of free variables of the system, if the elimination over `ℤ` needs only pivots that divide a power of
`N`: the dimension of its space of solutions over every field in which `N` is invertible, see `finrank_solutions_away`.
The exponent `100` is a bound that is large enough for small systems. -/
def nullityAway (N : ℤ) {n : ℕ} (S : IntegralSystem n) : Option ℕ :=
  nullity? 0 (fun a ↦ a ∣ N ^ 100) n S.rows

/-! ### Correctness -/

section Correctness

variable {K : Type*} [Field K] {n : ℕ}

/-- Reduction modulo `p` does not change the image in a ring in which `p` is zero. -/
private theorem intCast_emod {p : ℕ} (hp : (p : K) = 0) (a : ℤ) : ((a % (p : ℤ) : ℤ) : K) = a := by
  rw [Int.emod_def]
  push_cast
  rw [hp, zero_mul, sub_zero]

/-- The left hand side of an equation, split into the part of the first variable and the rest. -/
private theorem sum_getD_succ (r : List ℤ) (x : Fin (n + 1) → K) :
    ∑ j : Fin (n + 1), (r.getD j 0 : K) * x j =
      (r.headD 0 : K) * x 0 + ∑ j : Fin n, (r.tail.getD j 0 : K) * x j.succ := by
  rw [Fin.sum_univ_succ]
  cases r <;> simp

/-- The eliminated equation is the combination `u • r' - v • r` with `u ≠ 0`. -/
private theorem exists_eliminate_eq {p : ℕ} (hp : (p : K) = 0) {r : List ℤ} (h0 : (r.headD 0 : K) ≠ 0) (r' : List ℤ) :
    ∃ u v : K, u ≠ 0 ∧ ∀ x : Fin (n + 1) → K, ∑ j : Fin n, ((eliminate p r r').getD j 0 : K) * x j.succ =
      u * ∑ j : Fin (n + 1), (r'.getD j 0 : K) * x j - v * ∑ j : Fin (n + 1), (r.getD j 0 : K) * x j := by
  simp only [sum_getD_succ]
  by_cases h : r'.headD 0 % (p : ℤ) = 0
  · have h' : (r'.headD 0 : K) = 0 := by rw [← intCast_emod hp, h, Int.cast_zero]
    exact ⟨1, 0, one_ne_zero, fun x ↦ by simp only [eliminate, ite_eq_left h, h']; ring⟩
  · refine ⟨r.headD 0, r'.headD 0, h0, fun x ↦ ?_⟩
    have key (j : ℕ) : ((eliminate p r r').getD j 0 : K) =
        r.headD 0 * r'.tail.getD j 0 - r'.headD 0 * r.tail.getD j 0 := by
      rw [eliminate, ite_eq_right h]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWithAll]
      cases r.tail[j]? <;> cases r'.tail[j]? <;> simp [intCast_emod hp]
    simp only [key, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring

/-- Elimination of the first variable by an equation in which it has a nonzero coefficient. -/
private theorem finrank_solutions_pivot {p : ℕ} (hp : (p : K) = 0) {rows : List (List ℤ)} {r : List ℤ}
    (hr : r ∈ rows) (h0 : (r.headD 0 : K) ≠ 0) :
    finrank K (solutions K (n := n + 1) ⟨rows⟩) = finrank K (solutions K (n := n) ⟨rows.map (eliminate p r)⟩) := by
  have key (r' : List ℤ) := exists_eliminate_eq (n := n) hp h0 r'
  let f : solutions K (n := n + 1) ⟨rows⟩ →ₗ[K] solutions K (n := n) ⟨rows.map (eliminate p r)⟩ :=
    ((LinearMap.funLeft K K Fin.succ).comp (solutions K (n := n + 1) ⟨rows⟩).subtype).codRestrict _ fun x ↦ by
      refine List.forall_mem_map.mpr fun r' hr' ↦ ?_
      obtain ⟨u, v, -, h⟩ := key r'
      exact (h x.1).trans (by rw [x.2 r hr, x.2 r' hr', mul_zero, mul_zero, sub_zero])
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).finrank_eq
  · -- The first variable is determined by the others.
    refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ Subtype.ext (funext fun j ↦ ?_)
    have hs (j : Fin n) : x.1 j.succ = 0 := congr_fun (congrArg Subtype.val hx) j
    refine Fin.cases ?_ hs j
    have h := (sum_getD_succ r x.1).symm.trans (x.2 r hr)
    simp only [hs, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left h0
  · rintro ⟨y, hy⟩
    let x : Fin (n + 1) → K := Fin.cons (-(∑ j : Fin n, (r.tail.getD j 0 : K) * y j) / r.headD 0) y
    have hx : ∑ j : Fin (n + 1), (r.getD j 0 : K) * x j = 0 := by
      rw [sum_getD_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      field_simp
      ring
    refine ⟨⟨x, fun r' hr' ↦ ?_⟩, Subtype.ext rfl⟩
    obtain ⟨u, v, hu, h⟩ := key r'
    have h' := (h x).symm.trans (hy _ (List.mem_map_of_mem hr'))
    rw [hx, mul_zero, sub_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hu

/-- A variable that occurs in no equation is free. -/
private theorem finrank_solutions_free {rows : List (List ℤ)} (h0 : ∀ r ∈ rows, (r.headD 0 : K) = 0) :
    finrank K (solutions K (n := n + 1) ⟨rows⟩) = finrank K (solutions K (n := n) ⟨rows.map List.tail⟩) + 1 := by
  have key (x : Fin (n + 1) → K) (r) (hr : r ∈ rows) :
      ∑ j : Fin (n + 1), (r.getD j 0 : K) * x j = ∑ j : Fin n, (r.tail.getD j 0 : K) * x j.succ := by
    rw [sum_getD_succ, h0 r hr, zero_mul, zero_add]
  let e : solutions K (n := n + 1) ⟨rows⟩ ≃ₗ[K] solutions K (n := n) ⟨rows.map List.tail⟩ × K :=
    { toFun x := (⟨fun j ↦ x.1 j.succ, List.forall_mem_map.mpr fun r hr ↦ (key x.1 r hr).symm.trans (x.2 r hr)⟩, x.1 0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun y := ⟨Fin.cons y.2 y.1.1, fun r hr ↦ (key _ r hr).trans (y.1.2 _ (List.mem_map_of_mem hr))⟩
      left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
      right_inv y := rfl }
  rw [e.finrank_eq, finrank_prod, finrank_self]

/-- **The answer of the elimination is the dimension of the space of solutions**, if `p` is zero in `K` and the
allowed pivots are not zero in `K`. -/
theorem finrank_solutions_of_nullity? {p : ℕ} (hp : (p : K) = 0) {pivot : ℤ → Bool}
    (hpivot : ∀ a, pivot a = true → (a : K) ≠ 0) :
    ∀ {n : ℕ} {rows : List (List ℤ)} {d : ℕ}, nullity? p pivot n rows = some d →
      finrank K (solutions K (n := n) ⟨rows⟩) = d
  | 0, rows, d, h => by
    obtain rfl : 0 = d := Option.some_injective _ h
    exact finrank_zero_of_subsingleton
  | n + 1, rows, d, h => by
    rw [nullity?] at h
    split at h
    next r hr =>
      have h0 : pivot (r.headD 0) = true := by simpa using List.find?_some hr
      rw [finrank_solutions_pivot hp (List.mem_of_find?_eq_some hr) (hpivot _ h0)]
      exact finrank_solutions_of_nullity? hp hpivot h
    next =>
      split at h
      next hz =>
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [finrank_solutions_free, finrank_solutions_of_nullity? hp hpivot hd']
        intro r hr
        rw [← intCast_emod hp, of_decide_eq_true (List.all_eq_true.mp hz r hr), Int.cast_zero]
      next => exact absurd h (by simp)

/-- Modulo `p` the elimination never stops: an entry is a pivot or zero. -/
private theorem isSome_nullity? (p : ℕ) :
    ∀ (n : ℕ) (rows : List (List ℤ)), (nullity? p (fun a ↦ a % (p : ℤ) ≠ 0) n rows).isSome
  | 0, _ => rfl
  | n + 1, rows => by
    rw [nullity?]
    split
    next => exact isSome_nullity? p n _
    next h =>
      rw [ite_eq_left, Option.isSome_map]
      · exact isSome_nullity? p n _
      · simpa using h

/-- **The dimension of the space of solutions over any field of characteristic `p`** is the natural number
`S.nullityMod p`, which `decide` computes. -/
theorem finrank_solutions (S : IntegralSystem n) (p : ℕ) [CharP K p] :
    finrank K (S.solutions K) = S.nullityMod p := by
  refine finrank_solutions_of_nullity? (CharP.cast_eq_zero K p) (pivot := fun a ↦ a % (p : ℤ) ≠ 0) (fun a ha h ↦ ?_)
    (Option.some_get (isSome_nullity? p n S.rows)).symm |>.trans ?_
  · exact of_decide_eq_true ha (Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff K p a).mp h))
  · rw [nullityMod, ← Option.get_eq_getD]

/-- **The dimension of the space of solutions over any field in which `N` is invertible.** -/
theorem finrank_solutions_away (S : IntegralSystem n) {N : ℤ} (hN : (N : K) ≠ 0) {d : ℕ}
    (h : S.nullityAway N = some d) : finrank K (S.solutions K) = d := by
  refine finrank_solutions_of_nullity? (by simp) (fun a ha h0 ↦ ?_) h
  obtain ⟨m, hm⟩ := of_decide_eq_true ha
  refine pow_ne_zero 100 hN ?_
  rw [← Int.cast_pow, hm, Int.cast_mul, h0, zero_mul]

/-- The dimension of the kernel of an integral matrix over any field of characteristic `p`. -/
theorem finrank_ker_mulVecLin (p : ℕ) [CharP K p] {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    finrank K (LinearMap.ker (A.map (Int.cast : ℤ → K)).mulVecLin) = (ofMatrix A).nullityMod p := by
  rw [← solutions_ofMatrix, finrank_solutions _ p]

/-! ### Subspaces of a vector space -/

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **The solutions of a linear system as a subspace.** Let `v` be a linearly independent family in a vector space, and
`U` a subspace whose intersection with the span of the family is given by a linear system for the coefficients. Then the
dimension of this intersection is the dimension of the space of solutions. -/
theorem finrank_span_inf {S : IntegralSystem n} {v : Fin n → V} (hv : LinearIndependent K v)
    (U : Submodule K V) (h : ∀ x : Fin n → K, ∑ j, x j • v j ∈ U ↔ x ∈ S.solutions K) :
    finrank K ↥(Submodule.span K (Set.range v) ⊓ U) = finrank K (S.solutions K) := by
  have hinj : Function.Injective (Fintype.linearCombination K v) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hv
  have hmap : (S.solutions K).map (Fintype.linearCombination K v) = Submodule.span K (Set.range v) ⊓ U := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_span_range_iff_exists_fun,
      Fintype.linearCombination_apply, ← h]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-- **The kernel of a linear map on a subspace.** Let the linear map `f` send the members of a linearly independent
family `v` to the combinations of a linearly independent family `u` with the coefficients in the columns of an integral
matrix `A`. Then the dimension of the intersection of the kernel of `f` with the span of `v` is found by elimination. -/
theorem finrank_span_inf_ker (p : ℕ) [CharP K p] {V' : Type*} [AddCommGroup V'] [Module K V'] {m : ℕ}
    {v : Fin n → V} (hv : LinearIndependent K v) {u : Fin m → V'} (hu : LinearIndependent K u) (f : V →ₗ[K] V')
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : ∀ j, f (v j) = ∑ i, (A i j : K) • u i) :
    finrank K ↥(Submodule.span K (Set.range v) ⊓ LinearMap.ker f) = (ofMatrix A).nullityMod p := by
  refine (finrank_span_inf (S := ofMatrix A) hv _ fun x ↦ ?_).trans (finrank_solutions _ p)
  have h : f (∑ j, x j • v j) = ∑ i, (∑ j, (A i j : K) * x j) • u i := by
    simp only [map_sum, map_smul, hA, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (x _)]
    exact Finset.sum_comm
  rw [LinearMap.mem_ker, h, solutions_ofMatrix, LinearMap.mem_ker, funext_iff]
  exact ⟨Fintype.linearIndependent_iff.mp hu _, fun h ↦ Finset.sum_eq_zero fun i _ ↦ by
    rw [show ∑ j, (A i j : K) * x j = 0 from h i, zero_smul]⟩

end Correctness

end IntegralSystem

end Functoriality
