/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootLattice

/-!
# Unimodular subdiagrams of Dynkin diagrams

Let `A` be a Cartan matrix of finite type and let `J` be a set of nodes such that the block of `A` on `J` has
determinant one. We prove that no node outside `J` is joined to a node of `J`
(`Functoriality.apply_eq_zero_of_isUnit_det_submatrix`). The Cartan matrices of type `E₈`, `F₄` and `G₂` have
determinant one, so a full subdiagram of one of these types is a whole connected component, and it is the whole
diagram if the diagram is connected. Nothing is assumed on the lengths of the roots, and the numbering of the
nodes is arbitrary; reversing the arrows of a diagram of type `F₄` or `G₂` only changes the numbering.

*Proof.* Let `j ∉ J`. As the block is invertible over `ℤ`, the orthogonal projection of `α_j` to the span of `J`
is an integral combination `∑ c_i α_i` of the simple roots of `J`, and the projection of `α_j^∨` is an integral
combination `∑ b_i α_i^∨`. The pairing `N` of the two projections is an even integer: the terms
`b_i ⟨α_i^∨, α_k⟩ c_k` are symmetric in `i` and `k`, because `b` and `c` are proportional up to the lengths of the
roots, and the term for `i = k` is `2 b_i c_i`. The invariant form is positive on `α_j` minus its projection, so
`N < 2`, and it is positive on the projection if this is not zero, so then `0 < N`. Hence the projection is zero.

This is used for Theorem 11.2, where a component of type `E₈`, `F₄` or `G₂` must not occur in a proper Levi
subgroup of a simple group.
-/

@[expose] public section

namespace Functoriality

open Matrix

variable {B J : Type*} {A : Matrix B B ℤ}

/-- A sum of integers over all pairs is even if the terms are symmetric and the diagonal terms are even. -/
private theorem even_sum_sum_of_symm [Fintype J] (S : J → J → ℤ) (hS : ∀ i k, S i k = S k i)
    (hdiag : ∀ i, Even (S i i)) : Even (∑ i, ∑ k, S i k) := by
  classical
  rw [← ZMod.intCast_eq_zero_iff_even]
  push_cast
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp h ↦ hp ?_)
    (fun _ _ ↦ Finset.mem_univ _) fun p _ ↦ p.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, hS p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨i, k⟩ := p
    obtain rfl : k = i := congrArg Prod.fst h
    exact ZMod.intCast_eq_zero_iff_even.mpr (hdiag k)

/-- **A unimodular block of a Cartan matrix of finite type splits off.** Let `A` be a Cartan matrix of finite type
and let `e` number some of its nodes such that the block of `A` on these nodes has determinant one. Then no
other node `j` is joined to one of them: both entries of `A` at `e i` and `j` vanish. -/
theorem apply_eq_zero_of_isUnit_det_submatrix [Fintype J] [DecidableEq J] (hA : TauCeti.IsFiniteType A)
    {e : J → B} (he : Function.Injective e) (hdet : IsUnit (A.submatrix e e).det) {j : B}
    (hj : j ∉ Set.range e) (i : J) : A (e i) j = 0 ∧ A j (e i) = 0 := by
  suffices h : A (e i) j = 0 from ⟨h, (hA.isGeneralizedCartan.zero_comm _ _).mp h⟩
  -- Restrict to the nodes of `e` together with `j`, and take a symmetrizer `d` there.
  let e' : Option J → B := fun o ↦ o.elim j e
  have he' : Function.Injective e' := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact (hj ⟨k, h.symm⟩).elim
    · exact (hj ⟨i, h⟩).elim
    · exact congrArg some (he h)
  obtain ⟨d, hd, hpos⟩ := (hA.submatrix he').exists_symmetrizer
  have hsymm (i : J) : d (some i) * (A (e i) j : ℚ) = d none * A j (e i) :=
    TauCeti.IsFiniteType.symmetrization_apply_comm hpos none (some i)
  have hsymm' (i k : J) : d (some i) * (A (e i) (e k) : ℚ) = d (some k) * A (e k) (e i) :=
    TauCeti.IsFiniteType.symmetrization_apply_comm hpos (some k) (some i)
  -- The projections of the root and of the coroot at `j` have integral coefficients `c` and `b`.
  obtain ⟨c, hc⟩ : ∃ c : J → ℤ, A.submatrix e e *ᵥ c = fun i ↦ A (e i) j :=
    ⟨(A.submatrix e e)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
  obtain ⟨b, hb⟩ : ∃ b : J → ℤ, b ᵥ* A.submatrix e e = fun i ↦ A j (e i) :=
    ⟨_ ᵥ* (A.submatrix e e)⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]⟩
  have hc' (i : J) : ∑ k, (A (e i) (e k) : ℚ) * c k = A (e i) j := by exact_mod_cast congrFun hc i
  have hb' (k : J) : ∑ i, (b i : ℚ) * A (e i) (e k) = A j (e k) := by exact_mod_cast congrFun hb k
  -- They are proportional up to the root lengths.
  have hbc (i : J) : d none * (b i : ℚ) = d (some i) * c i := by
    have hdet' : ((A.submatrix e e).map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (hdet.map _).ne_zero
    refine sub_eq_zero.mp (congrFun (eq_zero_of_vecMul_eq_zero hdet'
      (v := fun i ↦ d none * (b i : ℚ) - d (some i) * c i) (funext fun k ↦ ?_)) i)
    calc ∑ i, (d none * (b i : ℚ) - d (some i) * c i) * (A (e i) (e k) : ℚ)
        = d none * ∑ i, (b i : ℚ) * A (e i) (e k) -
            d (some k) * ∑ i, (A (e k) (e i) : ℚ) * c i := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          linear_combination (-(c i : ℚ)) * hsymm' i k
      _ = 0 := by rw [hb', hc', hsymm, sub_self]
  -- So the pairing `N` of the two projections is even.
  have heven : Even (∑ k, A j (e k) * c k) := by
    have h := even_sum_sum_of_symm (fun i k ↦ b i * A (e i) (e k) * c k) (fun i k ↦ ?_) fun i ↦ ?_
    · convert h using 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]
      exact congrArg (· * c k) (congrFun hb k).symm
    · have h : d none * ((b i * A (e i) (e k) * c k : ℤ) : ℚ) =
          d none * ((b k * A (e k) (e i) * c i : ℤ) : ℚ) := by
        push_cast
        linear_combination (A (e i) (e k) * c k : ℚ) * hbc i - (A (e k) (e i) * c i : ℚ) * hbc k +
          (c i * c k : ℚ) * hsymm' i k
      exact_mod_cast mul_left_cancel₀ (hd none).ne' h
    · rw [show A (e i) (e i) = 2 from hA.isGeneralizedCartan.diag (e i)]
      exact ⟨b i * c i, by ring⟩
  have hQ (x : Option J → ℚ) (hx : x ≠ 0) :
      0 < x none * (d none * (2 * x none + ∑ k, (A j (e k) : ℚ) * x (some k))) +
        ∑ i, x (some i) *
          (d (some i) * (A (e i) j * x none + ∑ k, (A (e i) (e k) : ℚ) * x (some k))) := by
    have h := hpos.dotProduct_mulVec_pos hx
    simpa [dotProduct, mulVec, Fintype.sum_option, e', hA.isGeneralizedCartan.diag, mul_add,
      Finset.mul_sum, mul_assoc] using h
  -- The form is positive on the root at `j` minus its projection: `N < 2`.
  have hlt : (∑ k, A j (e k) * c k) < 2 := by
    have h := hQ (fun o ↦ o.elim 1 fun i ↦ -(c i : ℚ)) fun h ↦ one_ne_zero (congrFun h none)
    simp only [Option.elim_none, Option.elim_some, mul_neg, Finset.sum_neg_distrib, hc', mul_one,
      one_mul, add_neg_cancel, mul_zero, Finset.sum_const_zero, add_zero] at h
    have h' := pos_of_mul_pos_right h (hd none).le
    have : ((∑ k, A j (e k) * c k : ℤ) : ℚ) < 2 := by push_cast; linarith
    exact_mod_cast this
  -- The form is positive on the projection, if this is not zero: `0 < N`.
  have hc0 : c = 0 := by
    by_contra hne
    have h := hQ (fun o ↦ o.elim 0 fun i ↦ (c i : ℚ)) fun h ↦ hne <| funext fun i ↦ by
      simpa using congrFun h (some i)
    simp only [Option.elim_none, Option.elim_some, hc', mul_zero, zero_add, zero_mul, hsymm] at h
    have h' : 0 < d none * ((∑ k, A j (e k) * c k : ℤ) : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      convert h using 2
      ring
    have h'' : 0 < ∑ k, A j (e k) * c k := by exact_mod_cast pos_of_mul_pos_right h' (hd none).le
    obtain ⟨n, hn⟩ := heven
    omega
  simpa [hc0] using (congrFun hc i).symm

/-- Let `A` be a Cartan matrix of finite type and let `e` number some of its nodes such that the block of `A` on
these nodes has determinant one and a connected diagram. Then these nodes are the nodes of a connected
component of the diagram of `A`. -/
theorem exists_connectedComponent_supp_eq_range [Fintype J] [DecidableEq J] (hA : TauCeti.IsFiniteType A)
    {e : J → B} (he : Function.Injective e) (hdet : IsUnit (A.submatrix e e).det)
    (hconn : (TauCeti.diagramGraph (A.submatrix e e)).Connected) :
    ∃ C : (TauCeti.diagramGraph A).ConnectedComponent, C.supp = Set.range e := by
  obtain ⟨i₀⟩ := hconn.nonempty
  refine ⟨(TauCeti.diagramGraph A).connectedComponentMk (e i₀), Set.Subset.antisymm (fun p hp ↦ ?_) ?_⟩
  · -- The numbered nodes are closed under adjacency.
    obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact hp).symm
    suffices ∀ {p q}, (TauCeti.diagramGraph A).Walk p q → p ∈ Set.range e → q ∈ Set.range e from
      this w ⟨i₀, rfl⟩
    intro p q w hp
    induction w with
    | nil => exact hp
    | cons h _ ih =>
      obtain ⟨i, rfl⟩ := hp
      refine ih (by_contra fun hq ↦ ?_)
      exact (TauCeti.diagramGraph_adj.mp h).2.1 (apply_eq_zero_of_isUnit_det_submatrix hA he hdet hq i).1
  · rintro _ ⟨i, rfl⟩
    rw [TauCeti.diagramGraph_submatrix he] at hconn
    exact SimpleGraph.ConnectedComponent.sound ((hconn i i₀).map (SimpleGraph.Embedding.comap ⟨e, he⟩ _).toHom)

/-! ### Subdiagrams of type `E₈`, `F₄` and `G₂` -/

section DynkinType

variable {t : TauCeti.DynkinType}

/-- **A subdiagram of type `E₈`, `F₄` or `G₂` is a connected component.** Let `A` be a Cartan matrix of finite
type, let `t` be one of the types `E₈`, `F₄` and `G₂`, and let `e` number some nodes of `A` such that the block of
`A` on these nodes is the Cartan matrix of type `t`. Then these nodes are the nodes of a connected component of
the diagram of `A`. -/
theorem exists_connectedComponent_supp_eq_range_of_cartanMatrix (ht : t = .E8 ∨ t = .F4 ∨ t = .G2)
    (hA : TauCeti.IsFiniteType A) {e : Fin t.rank → B} (he : A.submatrix e e = t.cartanMatrix) :
    ∃ C : (TauCeti.diagramGraph A).ConnectedComponent, C.supp = Set.range e := by
  have hvalid : t.Valid := by rcases ht with rfl | rfl | rfl <;> trivial
  have hinj : Function.Injective e := fun i k hik ↦ by_contra fun hne ↦ by
    have h : A (e i) (e k) ≤ 0 := (congrFun₂ he i k).trans_le (t.cartanMatrix_apply_le_zero_of_ne hne)
    rw [hik, show A (e k) (e k) = 2 from hA.isGeneralizedCartan.diag (e k)] at h
    omega
  refine exists_connectedComponent_supp_eq_range hA hinj ?_ ?_
  · rw [he]
    exact (t.isUnit_det_cartanMatrix_iff hvalid).mpr ht
  · rw [he]
    exact TauCeti.DynkinType.connected_diagramGraph_cartanMatrix hvalid

/-- **A connected diagram of finite type with a subdiagram of type `E₈`, `F₄` or `G₂` is equal to it.** Let `A` be
a Cartan matrix of finite type whose diagram is connected, let `t` be one of the types `E₈`, `F₄` and `G₂`, and
let `e` number some nodes of `A` such that the block of `A` on these nodes is the Cartan matrix of type `t`. Then
`e` numbers all nodes. -/
theorem surjective_of_submatrix_eq_cartanMatrix (ht : t = .E8 ∨ t = .F4 ∨ t = .G2)
    (hA : TauCeti.IsFiniteType A) (hconn : (TauCeti.diagramGraph A).Preconnected) {e : Fin t.rank → B}
    (he : A.submatrix e e = t.cartanMatrix) : Function.Surjective e := by
  obtain ⟨C, hC⟩ := exists_connectedComponent_supp_eq_range_of_cartanMatrix ht hA he
  have := hconn.subsingleton_connectedComponent
  exact fun p ↦ hC.subset (Subsingleton.elim ((TauCeti.diagramGraph A).connectedComponentMk p) C)

/-- **An irreducible root system does not have type `E₈`, `F₄` or `G₂` on a proper subset of its simple roots.**
Let `b` be a base of an irreducible reduced crystallographic root system, let `t` be one of the types `E₈`, `F₄`
and `G₂`, and let `e` number some of the simple roots such that their Cartan matrix is that of type `t`. Then `e`
numbers all simple roots, and the root system has type `t`. -/
theorem surjective_and_hasCartanType_of_cartanMatrix_eq {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R]
    [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)
    (ht : t = .E8 ∨ t = .F4 ∨ t = .G2) {e : Fin t.rank → b.support}
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = t.cartanMatrix i j) :
    Function.Surjective e ∧ TauCeti.HasCartanType P b t := by
  have hsurj := surjective_of_submatrix_eq_cartanMatrix ht (TauCeti.isFiniteType_cartanMatrix b)
    (TauCeti.preconnected_diagramGraph_cartanMatrix b) (Matrix.ext he)
  have hinj : Function.Injective e := fun i k hik ↦ by_contra fun hne ↦ by
    have h := (he i k).trans_le (t.cartanMatrix_apply_le_zero_of_ne hne)
    rw [hik, b.cartanMatrix_apply_same] at h
    omega
  exact ⟨hsurj, TauCeti.hasCartanType_of_cartanMatrix_eq (Equiv.ofBijective e ⟨hinj, hsurj⟩) he⟩

end DynkinType

end Functoriality
