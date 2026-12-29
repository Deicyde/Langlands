/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Structure constants from a realization in a Lie ring, and folding

TauCeti's `RootPairing.ChevalleyConstants P` is a table `N i j` of integers, indexed by pairs of roots, with the
identities that make `Y ⊕ ⨁ᵢ ℤ eᵢ` a Lie algebra over `ℤ`. A direct proof of the Jacobi identity for a given table is
long. This file gets it from a Lie ring that is already known.

* `Functoriality.ChevalleyRealization P N L`: elements of a Lie ring `L`, one for each coweight and one for each root,
  whose brackets are those of a Chevalley basis with the table `N`.
* `Functoriality.ChevalleyRealization.chevalleyConstants`: then `N` is a table of Chevalley structure constants.
* `Functoriality.chevalleyConstantsOfExists`: a function `N` that is known to be such a table, as a table whose only
  data is `N`. So Lean can compute with it, although the realization behind it is noncomputable.
* `Functoriality.Folding P' P`: a map of the roots of `P'` onto the roots of `P` as it comes from an automorphism of
  the Dynkin diagram of `P'`. The roots of `P` are the restrictions of the roots of `P'` to the torus of fixed points.
* `Functoriality.Folding.realization`: in the Chevalley algebra of `P'`, the sums of the root vectors over the fibres
  of the folding are a realization of `P`. The structure constants of `P` are sums of structure constants of `P'`.

Folding gives the table of `F₄` from that of `E₆`, and the table of `G₂` from that of `D₄`.
-/

@[expose] public section

open Function RootPairing Set

namespace Functoriality

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- A function `N` that is known to be a table of Chevalley structure constants, as such a table. The proof is not used
as data, so Lean can compute with the result if it can compute with `N`. -/
def chevalleyConstantsOfExists [Finite ι] (N : ι → ι → ℤ) (h : ∃ c : P.ChevalleyConstants, c.structConst = N) :
    P.ChevalleyConstants where
  structConst := N
  structConst_eq_zero_of_notMem_range := by obtain ⟨c, rfl⟩ := h; exact c.structConst_eq_zero_of_notMem_range
  structConst_swap := by obtain ⟨c, rfl⟩ := h; exact c.structConst_swap
  natAbs_structConst := by obtain ⟨c, rfl⟩ := h; exact c.natAbs_structConst
  structConst_reflectionPerm := by obtain ⟨c, rfl⟩ := h; exact c.structConst_reflectionPerm
  coroot_jacobi := by obtain ⟨c, rfl⟩ := h; exact c.coroot_jacobi
  root_jacobi := by obtain ⟨c, rfl⟩ := h; exact c.root_jacobi

/-- The entries of the table are the given numbers. -/
@[simp]
theorem chevalleyConstantsOfExists_structConst [Finite ι] (N : ι → ι → ℤ) (h) :
    (chevalleyConstantsOfExists (P := P) N h).structConst = N :=
  rfl

/-! ### Realizations -/

/-- A **realization** of the root pairing `P` with the table of structure constants `N` in a Lie ring `L`: an embedding
`cartan` of the coweights and a root vector for each root, with the brackets of a Chevalley basis. -/
structure ChevalleyRealization (P : RootPairing ι ℤ X Y) (N : ι → ι → ℤ) (L : Type*) [LieRing L] where
  /-- The embedding of the coweights. -/
  cartan : Y →ₗ[ℤ] L
  /-- The root vectors. -/
  root : ι → L
  /-- The coweights are embedded. -/
  cartan_injective : Injective cartan
  /-- The root vectors are torsion-free. -/
  eq_zero_of_smul_root_eq_zero : ∀ i (m : ℤ), m • root i = 0 → m = 0
  /-- A root vector is an eigenvector for the coweights, with the root as its weight. -/
  cartan_lie_root : ∀ y i, ⁅cartan y, root i⁆ = P.toLinearMap (P.root i) y • root i
  /-- The bracket of the root vectors of two opposite roots is the coroot of the first one. -/
  root_lie_root_of_add_eq_zero : ∀ i j, P.root i + P.root j = 0 → ⁅root i, root j⁆ = cartan (P.coroot i)
  /-- If the sum of two roots is a root, the bracket is the structure constant times the root vector of the sum. -/
  root_lie_root_of_root_eq_add : ∀ i j k, P.root k = P.root i + P.root j → ⁅root i, root j⁆ = N i j • root k
  /-- In the other cases the bracket is zero. -/
  root_lie_root_of_notMem_of_add_ne_zero : ∀ i j, P.root i + P.root j ∉ range P.root → P.root i + P.root j ≠ 0 →
    ⁅root i, root j⁆ = 0

namespace ChevalleyRealization

variable {N : ι → ι → ℤ} {L : Type*} [LieRing L] (x : ChevalleyRealization P N L)

/-- A double bracket of root vectors whose sum is a root. -/
private theorem lie_lie_eq_tripleRootCoeff_smul {a b c l : ι} (hl : P.root l = P.root a + P.root b + P.root c) :
    ⁅x.root a, ⁅x.root b, x.root c⁆⁆ = P.tripleRootCoeff N a b c l • x.root l := by
  by_cases hbc0 : P.root b + P.root c = 0
  · obtain rfl : l = a := P.root.injective (by rw [hl, add_assoc, hbc0, add_zero])
    rw [P.tripleRootCoeff_of_add_eq_zero _ hbc0, ite_eq_left rfl, x.root_lie_root_of_add_eq_zero b c hbc0, ← lie_skew,
      x.cartan_lie_root, neg_smul, P.root_coroot_eq_pairing]
  · by_cases hmem : P.root b + P.root c ∈ range P.root
    · obtain ⟨m, hm⟩ := hmem
      have hlm : P.root l = P.root a + P.root m := by rw [hl, hm, add_assoc]
      rw [P.tripleRootCoeff_of_root_eq_add _ hm, ite_eq_left hlm, x.root_lie_root_of_root_eq_add b c m hm, lie_smul,
        x.root_lie_root_of_root_eq_add a m l hlm, smul_smul, mul_comm]
    · rw [P.tripleRootCoeff_of_notMem_of_add_ne_zero _ hmem hbc0, zero_smul,
        x.root_lie_root_of_notMem_of_add_ne_zero b c hmem hbc0, lie_zero]

/-- A double bracket of root vectors whose sum is zero. -/
private theorem lie_lie_eq_smul_cartan {a b c : ι} (h : P.root a + P.root b + P.root c = 0) :
    ⁅x.root a, ⁅x.root b, x.root c⁆⁆ = N b c • x.cartan (P.coroot a) := by
  rw [x.root_lie_root_of_root_eq_add b c _ (root_reflectionPerm_self_eq_add_of_add_add_eq_zero h), lie_smul,
    x.root_lie_root_of_add_eq_zero a _ (by simp)]

include x in
/-- The table of a realization is antisymmetric. -/
private theorem swap (hN : ∀ i j, P.root i + P.root j ∉ range P.root → N i j = 0) (i j : ι) : N j i = -N i j := by
  by_cases hmem : P.root i + P.root j ∈ range P.root
  · obtain ⟨k, hk⟩ := hmem
    refine eq_neg_of_add_eq_zero_left (x.eq_zero_of_smul_root_eq_zero k _ ?_)
    rw [add_smul, ← x.root_lie_root_of_root_eq_add i j k hk,
      ← x.root_lie_root_of_root_eq_add j i k (hk.trans (add_comm _ _)), ← lie_skew, neg_add_cancel]
  · rw [hN i j hmem, hN j i (add_comm (P.root i) _ ▸ hmem), neg_zero]

/-- **The table of a realization is a table of Chevalley structure constants**, if its entries have the right absolute
values and change the sign under the passage to the opposite roots. The entries `N i j` for which the sum of the two
roots is not a root are zero by convention. -/
def chevalleyConstants [Finite ι] (hN : ∀ i j, P.root i + P.root j ∉ range P.root → N i j = 0)
    (habs : ∀ i j k, P.root k = P.root i + P.root j → (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hneg : ∀ i j k, P.root k = P.root i + P.root j →
      N (P.reflectionPerm i i) (P.reflectionPerm j j) = -N i j) : P.ChevalleyConstants where
  structConst := N
  structConst_eq_zero_of_notMem_range := hN
  structConst_swap := by exact x.swap hN
  natAbs_structConst := habs _ _ _
  structConst_reflectionPerm i j := by
    by_cases hmem : P.root i + P.root j ∈ range P.root
    · obtain ⟨k, hk⟩ := hmem
      exact hneg i j k hk
    · rw [hN i j hmem, hN _ _ (mt (P.root_reflectionPerm_add_mem_range_iff i j).mp hmem), neg_zero]
  coroot_jacobi {i j k} h := by
    have hjac := lie_jacobi (x.root i) (x.root j) (x.root k)
    rw [x.lie_lie_eq_smul_cartan h, x.lie_lie_eq_smul_cartan (by rw [← h]; abel),
      x.lie_lie_eq_smul_cartan (by rw [← h]; abel)] at hjac
    refine x.cartan_injective ?_
    rwa [map_add, map_add, map_smul, map_smul, map_smul, map_zero]
  root_jacobi i j k l := by
    by_cases hl : P.root l = P.root i + P.root j + P.root k
    · have hjac := lie_jacobi (x.root i) (x.root j) (x.root k)
      rw [x.lie_lie_eq_tripleRootCoeff_smul hl, x.lie_lie_eq_tripleRootCoeff_smul (l := l) (by rw [hl]; abel),
        x.lie_lie_eq_tripleRootCoeff_smul (l := l) (by rw [hl]; abel), ← add_smul, ← add_smul] at hjac
      exact x.eq_zero_of_smul_root_eq_zero l _ hjac
    · rw [P.tripleRootCoeff_eq_zero_of_ne_sum _ hl,
        P.tripleRootCoeff_eq_zero_of_ne_sum _ (fun h ↦ hl (by rw [h]; abel)),
        P.tripleRootCoeff_eq_zero_of_ne_sum _ (fun h ↦ hl (by rw [h]; abel)), add_zero, add_zero]

/-- The entries of the table are the given numbers. -/
@[simp]
theorem chevalleyConstants_structConst [Finite ι] (hN) (habs) (hneg) :
    (x.chevalleyConstants hN habs hneg).structConst = N :=
  rfl

end ChevalleyRealization

/-! ### Folding -/

variable {ι' X' Y' : Type*} [Fintype ι'] [AddCommGroup X'] [AddCommGroup Y'] {P' : RootPairing ι' ℤ X' Y'}

/-- A **folding** of the root pairing `P'` onto the root pairing `P`: a surjection of the roots that is the restriction
of weights along an embedding of the coweights, such that a coroot of `P` is the sum of the coroots in its fibre.
This is the situation of an automorphism of the Dynkin diagram of `P'` for which the nodes of an orbit are pairwise not
joined; `P` belongs to the subgroup of fixed points. -/
structure Folding [DecidableEq ι] (P' : RootPairing ι' ℤ X' Y') (P : RootPairing ι ℤ X Y) where
  /-- The map on the roots. -/
  toFun : ι' → ι
  /-- The embedding of the coweights. -/
  coweight : Y →ₗ[ℤ] Y'
  /-- Each root of `P` is the restriction of a root of `P'`. -/
  surjective : Surjective toFun
  /-- The coweights of `P` are embedded. -/
  coweight_injective : Injective coweight
  /-- The map on the roots is the restriction along the embedding of the coweights. -/
  root_coweight : ∀ x y, P'.toLinearMap (P'.root x) (coweight y) = P.toLinearMap (P.root (toFun x)) y
  /-- A coroot of `P` is the sum of the coroots of `P'` in its fibre. -/
  coweight_coroot : ∀ a, coweight (P.coroot a) = ∑ x with toFun x = a, P'.coroot x

namespace Folding

/-- A weight is determined by its values on the coweights. -/
private theorem weight_ext {v w : X} (h : ∀ y, P.toLinearMap v y = P.toLinearMap w y) : v = w :=
  P.toLinearMap.toPerfPair.injective (LinearMap.ext h)

variable [DecidableEq ι] (f : Folding P' P)

/-- The folding is compatible with sums of roots. -/
theorem root_toFun_eq_add {x y z : ι'} (h : P'.root z = P'.root x + P'.root y) :
    P.root (f.toFun z) = P.root (f.toFun x) + P.root (f.toFun y) :=
  weight_ext (P := P) fun v ↦ by
    rw [map_add, LinearMap.add_apply, ← f.root_coweight, ← f.root_coweight, ← f.root_coweight, h, map_add,
      LinearMap.add_apply]

/-- The folding is compatible with the passage to the opposite root. -/
theorem toFun_reflectionPerm (x : ι') :
    f.toFun (P'.reflectionPerm x x) = P.reflectionPerm (f.toFun x) (f.toFun x) :=
  P.root.injective <| weight_ext (P := P) fun v ↦ by
    rw [← f.root_coweight, root_reflectionPerm_self, root_reflectionPerm_self, map_neg, map_neg, LinearMap.neg_apply,
      LinearMap.neg_apply, f.root_coweight]

/-- No root of `P'` restricts to zero. -/
theorem add_notMem_range {x y : ι'} (h : P.root (f.toFun x) + P.root (f.toFun y) = 0) :
    P'.root x + P'.root y ∉ range P'.root := by
  rintro ⟨z, hz⟩
  exact P.ne_zero (f.toFun z) (by rw [f.root_toFun_eq_add hz, h])

/-- If the sum of the restrictions is not zero, then the sum is not zero. -/
theorem add_ne_zero {x y : ι'} (h : P.root (f.toFun x) + P.root (f.toFun y) ≠ 0) : P'.root x + P'.root y ≠ 0 := by
  refine fun h0 ↦ h (weight_ext (P := P) fun v ↦ ?_)
  rw [map_add, LinearMap.add_apply, ← f.root_coweight, ← f.root_coweight, ← LinearMap.add_apply, ← map_add, h0,
    map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

variable [DecidableEq X'] (c : P'.ChevalleyConstants) {N : ι → ι → ℤ}

/-- The bracket of two root vectors of `P'` over the roots `a` and `b` whose sum is the root `k`, as a sum over the
fibre of `k`. -/
private theorem root_lie_root_eq_sum {a b k : ι} (hk : P.root k = P.root a + P.root b) {x y : ι'} (hx : f.toFun x = a)
    (hy : f.toFun y = b) : ⁅ChevalleyLieAlgebra.root c x, ChevalleyLieAlgebra.root c y⁆ =
      ∑ z with f.toFun z = k,
        (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) • ChevalleyLieAlgebra.root c z := by
  subst hx hy
  by_cases hmem : P'.root x + P'.root y ∈ range P'.root
  · obtain ⟨z, hz⟩ := hmem
    have hzk : f.toFun z = k := P.root.injective (by rw [f.root_toFun_eq_add hz, hk])
    rw [ChevalleyLieAlgebra.root_lie_root_of_root_eq_add c hz, Finset.sum_eq_single z, ite_eq_left hz]
    · intro w _ hw
      rw [ite_eq_right fun h ↦ hw (P'.root.injective (h.trans hz.symm)), zero_smul]
    · exact fun h ↦ absurd (by simpa using hzk) h
  · rw [ChevalleyLieAlgebra.root_lie_root_of_notMem_of_add_ne_zero c hmem
      (f.add_ne_zero (hk ▸ P.ne_zero k)), Finset.sum_eq_zero]
    intro z _
    rw [ite_eq_right fun h ↦ hmem ⟨z, h⟩, zero_smul]

/-- **The realization of a folded root pairing.** The root vector of a root `a` of `P` is the sum of the root vectors of
the roots of `P'` in the fibre over `a`. The condition `hN` says that `N a b` is the sum of the structure constants of
`P'` over all decompositions of `z` into a root over `a` and a root over `b`, for each `z` in the fibre over `a + b`. -/
noncomputable def realization
    (hN : ∀ a b z, P.root (f.toFun z) = P.root a + P.root b →
      ∑ x with f.toFun x = a, ∑ y with f.toFun y = b,
        (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) = N a b) :
    ChevalleyRealization P N (ChevalleyLieAlgebra c) where
  cartan := (ChevalleyLieAlgebra.cartan c).comp f.coweight
  root a := ∑ x with f.toFun x = a, ChevalleyLieAlgebra.root c x
  cartan_injective := (ChevalleyLieAlgebra.cartan_injective c).comp f.coweight_injective
  eq_zero_of_smul_root_eq_zero a m h := by
    classical
    obtain ⟨x, rfl⟩ := f.surjective a
    have h' := congrArg (fun z ↦ (ChevalleyLieAlgebra.equivProd c z).2 x) h
    simpa [Prod.snd_sum, sum_apply, Finsupp.single_apply] using h'
  cartan_lie_root y a := by
    rw [LinearMap.comp_apply, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [ChevalleyLieAlgebra.cartan_lie_root, f.root_coweight, (Finset.mem_filter.mp hx).2]
  root_lie_root_of_add_eq_zero a b hab := by
    rw [LinearMap.comp_apply, f.coweight_coroot, map_sum, sum_lie]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain rfl := (Finset.mem_filter.mp hx).2
    have hb : f.toFun (P'.reflectionPerm x x) = b := by
      refine P.root.injective ?_
      rw [f.toFun_reflectionPerm, root_reflectionPerm_self]
      exact (eq_neg_of_add_eq_zero_right hab).symm
    rw [lie_sum, Finset.sum_eq_single (P'.reflectionPerm x x)]
    · exact ChevalleyLieAlgebra.root_lie_root_of_add_eq_zero c (by simp)
    · intro y hy hyx
      obtain rfl := (Finset.mem_filter.mp hy).2
      refine ChevalleyLieAlgebra.root_lie_root_of_notMem_of_add_ne_zero c (f.add_notMem_range hab) fun h ↦ hyx ?_
      refine P'.root.injective ?_
      rw [root_reflectionPerm_self]
      exact eq_neg_of_add_eq_zero_right h
    · exact fun h ↦ absurd (by simpa using hb) h
  root_lie_root_of_root_eq_add a b k hk := by
    calc
      _ = ∑ x with f.toFun x = a, ∑ y with f.toFun y = b, ∑ z with f.toFun z = k,
          (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) • ChevalleyLieAlgebra.root c z := by
        rw [sum_lie]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [lie_sum]
        exact Finset.sum_congr rfl fun y hy ↦
          f.root_lie_root_eq_sum c hk (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      _ = ∑ z with f.toFun z = k, ∑ x with f.toFun x = a, ∑ y with f.toFun y = b,
          (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) • ChevalleyLieAlgebra.root c z := by
        rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = _ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp only [← Finset.sum_smul]
        rw [hN a b z (by rw [(Finset.mem_filter.mp hz).2, hk])]
  root_lie_root_of_notMem_of_add_ne_zero a b hmem h0 := by
    rw [sum_lie]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [lie_sum]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    obtain rfl := (Finset.mem_filter.mp hx).2
    obtain rfl := (Finset.mem_filter.mp hy).2
    exact ChevalleyLieAlgebra.root_lie_root_of_notMem_of_add_ne_zero c
      (fun ⟨z, hz⟩ ↦ hmem ⟨f.toFun z, f.root_toFun_eq_add hz⟩) (f.add_ne_zero h0)

/-- Under the condition of `Folding.realization`, the table of a folded root pairing changes the sign under the passage
to the opposite roots. -/
theorem reflectionPerm_eq_neg
    (hN : ∀ a b z, P.root (f.toFun z) = P.root a + P.root b →
      ∑ x with f.toFun x = a, ∑ y with f.toFun y = b,
        (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) = N a b)
    {a b k : ι} (hk : P.root k = P.root a + P.root b) :
    N (P.reflectionPerm a a) (P.reflectionPerm b b) = -N a b := by
  obtain ⟨z, rfl⟩ := f.surjective k
  have hz : P.root (f.toFun (P'.reflectionPerm z z)) =
      P.root (P.reflectionPerm a a) + P.root (P.reflectionPerm b b) := by
    rw [f.toFun_reflectionPerm, root_reflectionPerm_self, root_reflectionPerm_self, root_reflectionPerm_self, hk,
      neg_add]
  -- The passage to the opposite root is a bijection of the fibre over `a` onto the fibre over `-a`.
  have hsum (a : ι) (g : ι' → ℤ) : ∑ x with f.toFun x = P.reflectionPerm a a, g x =
      ∑ x with f.toFun x = a, g (P'.reflectionPerm x x) := by
    refine Finset.sum_nbij' (fun x ↦ P'.reflectionPerm x x) (fun x ↦ P'.reflectionPerm x x) ?_ ?_ (by simp) (by simp)
      (by simp)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [f.toFun_reflectionPerm, hx, reflectionPerm_reflectionPerm_self]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [f.toFun_reflectionPerm, hx]
  rw [← hN _ _ _ hz, ← hN a b z hk, hsum a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hsum b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : P'.root (P'.reflectionPerm z z) = P'.root (P'.reflectionPerm x x) + P'.root (P'.reflectionPerm y y) ↔
      P'.root z = P'.root x + P'.root y := by
    rw [root_reflectionPerm_self, root_reflectionPerm_self, root_reflectionPerm_self, ← neg_add, neg_inj]
  simp only [hiff, c.structConst_reflectionPerm]
  split_ifs <;> simp

/-- **The table of a folded root pairing is a table of Chevalley structure constants.** -/
noncomputable def chevalleyConstants [Finite ι]
    (hN : ∀ a b z, P.root (f.toFun z) = P.root a + P.root b →
      ∑ x with f.toFun x = a, ∑ y with f.toFun y = b,
        (if P'.root z = P'.root x + P'.root y then c.structConst x y else 0) = N a b)
    (hN0 : ∀ a b, P.root a + P.root b ∉ range P.root → N a b = 0)
    (habs : ∀ a b k, P.root k = P.root a + P.root b → (N a b).natAbs = P.chainBotCoeff a b + 1) :
    P.ChevalleyConstants :=
  (f.realization c hN).chevalleyConstants hN0 habs fun _ _ _ ↦ f.reflectionPerm_eq_neg c hN

/-- The entries of the table are the given numbers. -/
@[simp]
theorem chevalleyConstants_structConst [Finite ι] (hN) (hN0) (habs) :
    (f.chevalleyConstants c (N := N) hN hN0 habs).structConst = N :=
  rfl

end Folding

end Functoriality
