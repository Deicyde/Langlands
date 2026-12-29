/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weighted incidence matrices of trees

Let `G` be a finite graph and let `A` be a matrix over a field with a row for every edge and a column for every
vertex, whose entry at an edge and a vertex is nonzero exactly if the vertex is an end of the edge. The row of an edge
`{u, v}` is a relation `a x_u + b x_v = 0` with `a, b ≠ 0`.

* If `G` is connected, a vector in the kernel of `A` that vanishes at one vertex vanishes everywhere.
* If `G` is a tree, then `A` is surjective, its kernel has dimension one, and a nonzero vector of the kernel has no
  zero coordinate. The dimension follows from the first statement, since a tree has one vertex more than it has edges.

The weights are arbitrary, since multiplication by a hyperplane class gives a matrix of this kind in which only the
positivity of the multiplicities is known. The unweighted case is the incidence matrix `SimpleGraph.incMatrix`.

Used for Theorems 22.9 and 25.14, where the graph is the Dynkin diagram of type `E₇` or `E₈`.
-/

@[expose] public section

open Matrix Module

namespace Functoriality

variable {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V} {A : Matrix G.edgeSet V K}

/-- Let `A` be a matrix over a field with a row for every edge and a column for every vertex of a connected graph,
whose entry at `(e, v)` is nonzero exactly if `v` is an end of `e`. If `A x = 0` and `x` vanishes at one vertex, then
`x = 0`. -/
theorem eq_zero_of_incidence_mulVec_eq_zero (hG : G.Connected) (hA : ∀ e v, A e v ≠ 0 ↔ v ∈ (e : Sym2 V))
    {x : V → K} (hx : A *ᵥ x = 0) {v : V} (hv : x v = 0) : x = 0 := by
  classical
  -- if `x` vanishes at one end of an edge, then it vanishes at the other end
  have step {u w : V} (h : G.Adj u w) (hu : x u = 0) : x w = 0 := by
    have hrow : ∑ i, A ⟨s(u, w), h⟩ i * x i = 0 := congrFun hx ⟨s(u, w), h⟩
    rw [Finset.sum_eq_single w] at hrow
    · exact (mul_eq_zero.1 hrow).resolve_left ((hA _ _).2 (Sym2.mem_mk_right u w))
    · intro i _ hi
      by_cases hiu : i = u
      · rw [hiu, hu, mul_zero]
      · rw [not_not.1 (mt (hA ⟨s(u, w), h⟩ i).1 (by simp [hiu, hi])), zero_mul]
    · simp
  funext w
  obtain ⟨p⟩ := hG.preconnected v w
  induction p with
  | nil => exact hv
  | cons h _ ih => exact ih (step h hv)

/-- Let `A` be a matrix over a field with a row for every edge and a column for every vertex of a finite tree, whose
entry at `(e, v)` is nonzero exactly if `v` is an end of `e`. Then the kernel of `A` has dimension one. -/
theorem finrank_ker_incidence_of_isTree (hG : G.IsTree) (hA : ∀ e v, A e v ≠ 0 ↔ v ∈ (e : Sym2 V)) :
    finrank K (LinearMap.ker A.mulVecLin) = 1 := by
  classical
  obtain ⟨v⟩ := hG.connected.nonempty
  apply le_antisymm
  · -- the coordinate at `v` is injective on the kernel
    refine (LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.proj v).comp (LinearMap.ker A.mulVecLin).subtype) ?_).trans_eq (finrank_self K)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ Subtype.ext (eq_zero_of_incidence_mulVec_eq_zero hG.connected hA x.2 hx)
  · -- there is one vertex more than there are edges
    have h1 := A.mulVecLin.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range A.mulVecLin).finrank_le
    have h3 := hG.card_edgeFinset
    rw [finrank_fintype_fun_eq_card] at h1 h2
    rw [← SimpleGraph.card_edgeSet] at h3
    omega

/-- Let `A` be a matrix over a field with a row for every edge and a column for every vertex of a finite tree, whose
entry at `(e, v)` is nonzero exactly if `v` is an end of `e`. Then `x ↦ A x` is surjective. -/
theorem incidence_mulVec_surjective_of_isTree (hG : G.IsTree) (hA : ∀ e v, A e v ≠ 0 ↔ v ∈ (e : Sym2 V)) :
    Function.Surjective A.mulVec := by
  classical
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h3 := hG.card_edgeFinset
  rw [finrank_ker_incidence_of_isTree hG hA, finrank_fintype_fun_eq_card] at h1
  rw [← SimpleGraph.card_edgeSet] at h3
  have h : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega)
  exact LinearMap.range_eq_top.1 h

/-- Over every field, the transposed incidence matrix of a finite tree, which sends a function on the vertices to the
function on the edges whose value at an edge is the sum of the values at its two ends, is surjective and has a kernel of
dimension one. -/
theorem incMatrix_transpose_surjective_and_finrank_ker [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsTree) :
    Function.Surjective ((G.incMatrix K)ᵀ.submatrix ((↑) : G.edgeSet → Sym2 V) id).mulVec ∧
      finrank K (LinearMap.ker ((G.incMatrix K)ᵀ.submatrix ((↑) : G.edgeSet → Sym2 V) id).mulVecLin) = 1 := by
  have hA (e : G.edgeSet) (v : V) :
      (G.incMatrix K)ᵀ.submatrix ((↑) : G.edgeSet → Sym2 V) id e v ≠ 0 ↔ v ∈ (e : Sym2 V) := by
    simp [SimpleGraph.incMatrix_apply_eq_zero_iff, SimpleGraph.incidenceSet]
  exact ⟨incidence_mulVec_surjective_of_isTree hG hA, finrank_ker_incidence_of_isTree hG hA⟩

end Functoriality
