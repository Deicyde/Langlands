/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.Algebra.Lie.Chevalley.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# The bracket with the principal field in type `D₄`

The Dynkin diagram of type `D₄` has a central node and three outer nodes. In Mathlib's numbering of `CartanMatrix.D 4`
the centre is the node `2`, and the outer nodes are `0`, `1`, `3`. For a root system of this type with a base, let `f i`
be the root vector of the negative of the simple root `α i` in the Chevalley Lie algebra over `ℤ`, and let
`f = f 0 + f 1 + f 2 + f 3`. The roots of height `-3` are the three roots `-(α 2 + α i + α j)` with two outer nodes `i`
and `j`, and the only root of height `-4` is `-(α 0 + α 1 + α 2 + α 3)`. This file computes the bracket with `f` from
height `-3` to height `-4`.

For an outer node `k` let `v k = ⁅f i, ⁅f j, f 2⁆⁆`, where `i` and `j` are the two other outer nodes, and let
`w = ⁅f 0, ⁅f 1, ⁅f 3, f 2⁆⁆⁆`. The vectors `f 0`, `f 1`, `f 3` commute, so neither `v k` nor `w` depends on the order
of the outer nodes. The bracket with `f` maps each `v k` to `w`: the bracket with `f k` does, and `v k` commutes with
the other three vectors `f i`, because there is no root of height `-4` other than `-(α 0 + α 1 + α 2 + α 3)`. So the
bracket with `f` maps the combination of the `v k` with coefficients `a k` in a commutative ring to `(∑ a k) w`.

A diagram automorphism that fixes the pinning permutes the vectors `v k` like the outer nodes, and it fixes `w`. So if a
group `Γ` acts on a commutative ring `B` and on the diagram, and if it permutes the outer nodes transitively, then the
invariant vectors of height `-3` over `B` are the sums `∑ γ (c ⊗ v k)` over the cosets `γ` of the stabilizer `Γ₁` of an
outer node `k`, for the elements `c` of `B` that are fixed by `Γ₁`. The bracket with `f` maps such a sum to
`(∑ γ c) ⊗ w`. The file `OrderThreeAutomorphism` shows that these coefficients vanish at a point of characteristic three
that is fixed by an element of order three.

## Main results

* `outerPair`, `outerTriple`, `lie_add_sum_outerPair`, `map_outerPair`: the computation in any Lie ring, from the
  relations between the four elements.
* `root_lie_root_eq_zero`, `exists_root_lie_root_eq`: the brackets of root vectors in the simply laced case.
* `exists_equiv_heightThreeVector_eq`, `exists_heightFourVector_eq`: the vectors `v k` and `w` are up to signs the root
  vectors of the roots of height `-3` and `-4`.
* `lie_sum_heightThreeVector`, `lie_sum_tmul_heightThreeVector`: the bracket with `f`, over `ℤ` and over any commutative
  ring.
* `map_heightThreeVector`, `map_heightFourVector`: the action of the diagram automorphisms.

Used for Theorem 11.6.
-/

@[expose] public section

open RootPairing (ChevalleyLieAlgebra)
open Set
open scoped TensorProduct

namespace Functoriality

/-! ### Three commuting elements and a fourth one -/

section LieRing

variable {L : Type*} [LieRing L] {f : L} {g : Fin 3 → L}

/-- The bracket `⁅g (k + 1), ⁅g (k + 2), f⁆⁆`. The indices are read modulo three, so all `g i` with `i ≠ k` occur. -/
def outerPair (f : L) (g : Fin 3 → L) (k : Fin 3) : L := ⁅g (k + 1), ⁅g (k + 2), f⁆⁆

/-- The bracket `⁅g 0, ⁅g 1, ⁅g 2, f⁆⁆⁆`. -/
def outerTriple (f : L) (g : Fin 3 → L) : L := ⁅g 0, ⁅g 1, ⁅g 2, f⁆⁆⁆

/-- The brackets with two commuting elements commute. -/
private theorem lie_lie_comm_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) (z : L) : ⁅x, ⁅y, z⁆⁆ = ⁅y, ⁅x, z⁆⁆ := by
  rw [leibniz_lie, h, zero_lie, zero_add]

/-- If the elements `g i` commute, the bracket of `g k` with `outerPair f g k` does not depend on `k`. -/
theorem lie_outerPair_self (hg : ∀ i j, ⁅g i, g j⁆ = 0) (k : Fin 3) : ⁅g k, outerPair f g k⁆ = outerTriple f g := by
  fin_cases k
  · rfl
  · change ⁅g 1, ⁅g 2, ⁅g 0, f⁆⁆⁆ = ⁅g 0, ⁅g 1, ⁅g 2, f⁆⁆⁆
    rw [lie_lie_comm_of_lie_eq_zero (hg 2 0), lie_lie_comm_of_lie_eq_zero (hg 1 0)]
  · change ⁅g 2, ⁅g 0, ⁅g 1, f⁆⁆⁆ = ⁅g 0, ⁅g 1, ⁅g 2, f⁆⁆⁆
    rw [lie_lie_comm_of_lie_eq_zero (hg 2 0), lie_lie_comm_of_lie_eq_zero (hg 2 1)]

/-- If the elements `g i` commute and `⁅g i, ⁅g i, f⁆⁆ = 0`, then `g i` commutes with `outerPair f g k` for `i ≠ k`. -/
theorem lie_outerPair_of_ne (hg : ∀ i j, ⁅g i, g j⁆ = 0) (hs : ∀ i, ⁅g i, ⁅g i, f⁆⁆ = 0) {i k : Fin 3} (hik : i ≠ k) :
    ⁅g i, outerPair f g k⁆ = 0 := by
  have h (i j : Fin 3) : ⁅g i, ⁅g i, ⁅g j, f⁆⁆⁆ = 0 := by
    rw [lie_lie_comm_of_lie_eq_zero (hg i j) f, lie_lie_comm_of_lie_eq_zero (hg i j), hs, lie_zero]
  have h' (i j : Fin 3) : ⁅g i, ⁅g j, ⁅g i, f⁆⁆⁆ = 0 := by
    rw [lie_lie_comm_of_lie_eq_zero (hg i j), hs, lie_zero]
  obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by revert i k; decide
  · exact h ..
  · exact h' ..

/-- Let `g 0`, `g 1`, `g 2` be commuting elements of a Lie ring and `f` an element with `⁅g i, ⁅g i, f⁆⁆ = 0`. If `f`
commutes with the three elements `outerPair f g k`, then the bracket with `f + g 0 + g 1 + g 2` maps each of them to the
same element `outerTriple f g`. -/
theorem lie_add_sum_outerPair (hg : ∀ i j, ⁅g i, g j⁆ = 0) (hs : ∀ i, ⁅g i, ⁅g i, f⁆⁆ = 0)
    (hf : ∀ k, ⁅f, outerPair f g k⁆ = 0) (k : Fin 3) : ⁅f + ∑ i, g i, outerPair f g k⁆ = outerTriple f g := by
  rw [add_lie, hf, zero_add, sum_lie, Finset.sum_eq_single k (fun i _ hi ↦ lie_outerPair_of_ne hg hs hi) (by simp),
    lie_outerPair_self hg]

/-- A homomorphism of Lie rings that fixes `f` and permutes the commuting elements `g i` permutes the elements
`outerPair f g k` in the same way. -/
theorem map_outerPair (hg : ∀ i j, ⁅g i, g j⁆ = 0) (τ : L →ₗ⁅ℤ⁆ L) (hf : τ f = f) {π : Equiv.Perm (Fin 3)}
    (hτ : ∀ i, τ (g i) = g (π i)) (k : Fin 3) : τ (outerPair f g k) = outerPair f g (π k) := by
  have h : ∀ (π : Equiv.Perm (Fin 3)) (k : Fin 3), (π (k + 1) = π k + 1 ∧ π (k + 2) = π k + 2) ∨
      (π (k + 1) = π k + 2 ∧ π (k + 2) = π k + 1) := by decide
  simp only [outerPair, LieHom.map_lie, hf, hτ]
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h π k
  · rw [h1, h2]
  · rw [h1, h2, lie_lie_comm_of_lie_eq_zero (hg _ _)]

/-- A homomorphism of Lie rings that fixes `f` and permutes the commuting elements `g i` fixes `outerTriple f g`. -/
theorem map_outerTriple (hg : ∀ i j, ⁅g i, g j⁆ = 0) (τ : L →ₗ⁅ℤ⁆ L) (hf : τ f = f) {π : Equiv.Perm (Fin 3)}
    (hτ : ∀ i, τ (g i) = g (π i)) : τ (outerTriple f g) = outerTriple f g := by
  rw [← lie_outerPair_self hg 0, LieHom.map_lie, map_outerPair hg τ hf hτ, hτ, lie_outerPair_self hg,
    lie_outerPair_self hg]

end LieRing

/-! ### Brackets of root vectors in the simply laced case -/

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- The pairing is additive in the root. -/
private theorem pairing_eq_add {i j m : ι} (h : P.root m = P.root i + P.root j) (l : ι) :
    P.pairing m l = P.pairing i l + P.pairing j l := by
  simp only [← P.root_coroot'_eq_pairing, h, map_add]

variable [Finite ι] (c : P.ChevalleyConstants) {b : P.Base}

/-- In a simply laced root system, the root vectors of two roots `α` and `β` with `⟨α, β^∨⟩ ≥ 0` commute. -/
theorem root_lie_root_eq_zero (hsl : b.cartanMatrix.IsSimplyLaced) {i j : ι} (h : 0 ≤ P.pairing i j) :
    ⁅ChevalleyLieAlgebra.root c i, ChevalleyLieAlgebra.root c j⁆ = 0 := by
  have := c.isReduced
  refine ChevalleyLieAlgebra.root_lie_root_of_notMem_of_add_ne_zero c ?_ fun h0 ↦ ?_
  · rintro ⟨m, hm⟩
    have h1 := b.pairingIn_eq_neg_one_of_isSimplyLaced hsl hm
    rw [RootPairing.pairingIn_eq_pairing] at h1
    omega
  · have h1 : P.coroot' j (P.root i + P.root j) = 0 := by rw [h0, map_zero]
    rw [map_add, P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, P.pairing_same] at h1
    omega

/-- In a simply laced root system, let `α` and `β` be roots with `⟨α, β^∨⟩ = -1`. Then `α + β` is a root, and the
bracket of the root vectors of `α` and `β` is the root vector of `α + β` or its negative. -/
theorem exists_root_lie_root_eq (hsl : b.cartanMatrix.IsSimplyLaced) {i j : ι} (h : P.pairing i j = -1) :
    ∃ k, P.root k = P.root i + P.root j ∧ ∃ u : ℤˣ,
      ⁅ChevalleyLieAlgebra.root c i, ChevalleyLieAlgebra.root c j⁆ = (u : ℤ) • ChevalleyLieAlgebra.root c k := by
  have := c.isReduced
  have hne : P.root i ≠ - P.root j := by
    intro h0
    have h1 : P.coroot' j (P.root i + P.root j) = 0 := by rw [h0, neg_add_cancel, map_zero]
    rw [map_add, P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, P.pairing_same] at h1
    omega
  obtain ⟨k, hk⟩ := RootPairing.root_add_root_mem_of_pairingIn_neg (P := P) (i := i) (j := j)
    (by rw [RootPairing.pairingIn_eq_pairing]; omega) hne
  -- the difference `β - α` is not a root, so the structure constant is `1` or `-1`
  have hbot : P.chainBotCoeff i j = 0 := by
    by_contra hne
    have hli : LinearIndependent ℤ ![P.root i, P.root j] := by
      by_contra hli
      exact hne (P.chainBotCoeff_of_not_linearIndependent hli)
    obtain ⟨m, hm⟩ := (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli (n := 1)).mpr (by omega)
    have h1 : P.root j = P.root m + P.root i := by rw [hm, one_smul, sub_add_cancel]
    have h2 := b.pairingIn_eq_neg_one_of_isSimplyLaced hsl h1
    rw [RootPairing.pairingIn_eq_pairing] at h2
    have h3 := pairing_eq_add h1 i
    rw [P.pairing_same, h2, b.pairing_comm_of_isSimplyLaced hsl, h] at h3
    omega
  refine ⟨k, hk, ?_⟩
  rw [ChevalleyLieAlgebra.root_lie_root_of_root_eq_add c hk]
  have h1 := c.natAbs_structConst hk
  rw [hbot, zero_add] at h1
  exact ⟨(Int.isUnit_iff_natAbs_eq.mpr h1).unit, rfl⟩

/-! ### The heights three and four in type `D₄` -/

/-- The coordinates of a root of height `-3` or `-4` in type `D₄`. -/
private theorem coords_of_sum_eq {x y z w : ℤ} (hx : x ≤ 0) (hy : y ≤ 0) (hz : z ≤ 0) (hw : w ≤ 0)
    (hq : x * x + y * y + z * z + w * w - z * (x + y + w) = 1) :
    (x + y + z + w = -3 → z = -1 ∧ (x = 0 ∧ y = -1 ∧ w = -1 ∨ x = -1 ∧ y = 0 ∧ w = -1 ∨ x = -1 ∧ y = -1 ∧ w = 0)) ∧
      (x + y + z + w = -4 → x = -1 ∧ y = -1 ∧ z = -1 ∧ w = -1) := by
  constructor <;> intro hs
  · obtain rfl : w = -3 - x - y - z := by omega
    have : -3 ≤ x := by omega
    have : -3 ≤ y := by omega
    have : -3 ≤ z := by omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> omega
  · obtain rfl : w = -4 - x - y - z := by omega
    have : -4 ≤ x := by omega
    have : -4 ≤ y := by omega
    have : -4 ≤ z := by omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

section TypeD4

variable (e : Fin 4 ≃ b.support)

/-- The root vector of the negative of the simple root with the number `i`. -/
noncomputable def negSimpleRootVector (i : Fin 4) : ChevalleyLieAlgebra c :=
  ChevalleyLieAlgebra.root c (P.reflectionPerm (e i) (e i))

/-- The numbers of the three outer nodes of the Dynkin diagram of type `D₄` in Mathlib's numbering. The central node has
the number `2`. -/
def outerNode : Fin 3 → Fin 4 := ![0, 1, 3]

/-- The three vectors `⁅f i, ⁅f j, f 2⁆⁆` in the Chevalley Lie algebra of type `D₄`. Here `f 2` is the root vector of
the negative of the central simple root, and `f i` and `f j` are the root vectors of the negatives of the two outer
simple roots with a number different from `k`. -/
noncomputable def heightThreeVector (k : Fin 3) : ChevalleyLieAlgebra c :=
  outerPair (negSimpleRootVector c e 2) (fun i ↦ negSimpleRootVector c e (outerNode i)) k

/-- The vector `⁅f 0, ⁅f 1, ⁅f 3, f 2⁆⁆⁆` in the Chevalley Lie algebra of type `D₄`, where `f i` is the root vector of
the negative of the simple root with the number `i`. -/
noncomputable def heightFourVector : ChevalleyLieAlgebra c :=
  outerTriple (negSimpleRootVector c e 2) (fun i ↦ negSimpleRootVector c e (outerNode i))

variable {e} (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.D 4 i j)

include he

omit [Finite ι] in
/-- The base is simply laced. -/
private theorem isSimplyLaced : b.cartanMatrix.IsSimplyLaced := by
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [he]
  exact CartanMatrix.isSimplyLaced_D 4 fun h ↦ hij (congrArg e h)

omit [Finite ι] in
/-- The pairings of the simple roots. -/
private theorem pairing_eq (i j : Fin 4) : P.pairing (e i) (e j) = CartanMatrix.D 4 i j := by
  rw [← he, b.cartanMatrix_apply_int]

/-- The coordinates `x` of a root in the simple roots have the same sign, their sum is the height, and the quadratic
form of the Cartan matrix has the value two. -/
private theorem exists_coords [P.IsReduced] (i : ι) : ∃ x : Fin 4 → ℤ, (0 ≤ x ∨ x ≤ 0) ∧
    P.root i = ∑ j, x j • P.root (e j) ∧ b.height i = ∑ j, x j ∧
    ∑ j, x j * ∑ k, x k * CartanMatrix.D 4 k j = 2 := by
  obtain ⟨f, -, hf, hi⟩ := b.exists_root_eq_sum_int i
  have hx : P.root i = ∑ j, f (e j) • P.root (e j) := by
    rw [hi, ← Finset.sum_coe_sort b.support, ← e.sum_comp]
  have hh : b.height i = ∑ j, f (e j) := by
    rw [b.height_eq_sum hi, ← Finset.sum_coe_sort b.support, ← e.sum_comp]
  have hp (l : ι) : P.pairing i l = ∑ j, f (e j) * P.pairing (e j) l := by
    simp only [← P.root_coroot'_eq_pairing, hx, map_sum, map_smul, smul_eq_mul]
  refine ⟨fun j ↦ f (e j), hf.imp (fun h j ↦ h.le _) (fun h j ↦ h.le _), hx, hh, ?_⟩
  rw [← P.pairing_same i, hp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.pairing_comm_of_isSimplyLaced (isSimplyLaced he), hp]
  simp only [pairing_eq he]

/-- The coordinates `x` of a root of negative height are not positive, and the quadratic form has the value one. -/
private theorem exists_coords_of_height_neg [P.IsReduced] {i : ι} (hi : b.height i < 0) : ∃ x : Fin 4 → ℤ,
    P.root i = x 0 • P.root (e 0) + x 1 • P.root (e 1) + x 2 • P.root (e 2) + x 3 • P.root (e 3) ∧
    x 0 + x 1 + x 2 + x 3 = b.height i ∧ x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ x 2 ≤ 0 ∧ x 3 ≤ 0 ∧
    x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 - x 2 * (x 0 + x 1 + x 3) = 1 := by
  obtain ⟨x, hx, hr, hh, hq⟩ := exists_coords he i
  simp only [Fin.sum_univ_four] at hr hh
  simp [Fin.sum_univ_four, CartanMatrix.D_four] at hq
  replace hx (j : Fin 4) : x j ≤ 0 := by
    obtain hx | hx := hx
    · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [Pi.zero_apply] at h0 h1 h2 h3
      omega
    · exact hx j
  exact ⟨x, hr, hh.symm, hx 0, hx 1, hx 2, hx 3, by linarith⟩

/-- A root of height `-3` is the negative of the sum of the central simple root and of two outer simple roots. -/
private theorem exists_root_eq_of_height_eq_neg_three [P.IsReduced] {i : ι} (hi : b.height i = -3) :
    ∃ k : Fin 3, P.root i = -(P.root (e 2) + P.root (e (outerNode (k + 1))) + P.root (e (outerNode (k + 2)))) := by
  obtain ⟨x, hr, hh, h0, h1, h2, h3, hq⟩ := exists_coords_of_height_neg he (i := i) (by omega)
  obtain ⟨hz, ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩ | ⟨hx, hy, hw⟩⟩ := (coords_of_sum_eq h0 h1 h2 h3 hq).1 (hh.trans hi) <;>
    rw [hx, hy, hz, hw] at hr
  · exact ⟨0, by rw [hr]; change _ = -(P.root (e 2) + P.root (e 1) + P.root (e 3)); module⟩
  · exact ⟨1, by rw [hr]; change _ = -(P.root (e 2) + P.root (e 3) + P.root (e 0)); module⟩
  · exact ⟨2, by rw [hr]; change _ = -(P.root (e 2) + P.root (e 0) + P.root (e 1)); module⟩

/-- A root of height `-4` is the negative of the sum of the simple roots. -/
private theorem root_eq_of_height_eq_neg_four [P.IsReduced] {i : ι} (hi : b.height i = -4) :
    P.root i = -(P.root (e 0) + P.root (e 1) + P.root (e 2) + P.root (e 3)) := by
  obtain ⟨x, hr, hh, h0, h1, h2, h3, hq⟩ := exists_coords_of_height_neg he (i := i) (by omega)
  obtain ⟨hx, hy, hz, hw⟩ := (coords_of_sum_eq h0 h1 h2 h3 hq).2 (hh.trans hi)
  rw [hr, hx, hy, hz, hw]
  module

omit [Finite ι] in
/-- The pairings of the negatives of the simple roots. -/
private theorem pairing_neg_neg (i j : Fin 4) :
    P.pairing (P.reflectionPerm (e i) (e i)) (P.reflectionPerm (e j) (e j)) = CartanMatrix.D 4 i j := by
  rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, neg_neg, pairing_eq he]

omit [Finite ι] he in
/-- The negatives of the simple roots have height `-1`. -/
private theorem height_neg (i : Fin 4) : b.height (P.reflectionPerm (e i) (e i)) = -1 :=
  (b.height_reflectionPerm_self (e i)).trans (by rw [RootPairing.Base.height_one_of_mem_support (e i).2])

/-- The root vectors of the negatives of the outer simple roots commute. -/
theorem lie_negSimpleRootVector_outerNode (i j : Fin 3) :
    ⁅negSimpleRootVector c e (outerNode i), negSimpleRootVector c e (outerNode j)⁆ = 0 := by
  refine root_lie_root_eq_zero c (isSimplyLaced he) ?_
  rw [pairing_neg_neg he]
  revert i j; decide

/-- The bracket of the root vectors of the negatives of an outer simple root and of the central simple root. -/
private theorem exists_lie_center (j : Fin 3) : ∃ m,
    P.root m = P.root (P.reflectionPerm (e (outerNode j)) (e (outerNode j))) + P.root (P.reflectionPerm (e 2) (e 2)) ∧
    ∃ u : ℤˣ, ⁅negSimpleRootVector c e (outerNode j), negSimpleRootVector c e 2⁆ =
      (u : ℤ) • ChevalleyLieAlgebra.root c m := by
  refine exists_root_lie_root_eq c (isSimplyLaced he) ?_
  rw [pairing_neg_neg he]
  revert j; decide

/-- The vector `heightThreeVector c e k` is up to its sign the root vector of a root of height `-3`. -/
private theorem exists_heightThreeVector_eq (k : Fin 3) : ∃ r, b.height r = -3 ∧
    P.root r = P.root (P.reflectionPerm (e (outerNode (k + 1))) (e (outerNode (k + 1)))) +
      (P.root (P.reflectionPerm (e (outerNode (k + 2))) (e (outerNode (k + 2)))) +
        P.root (P.reflectionPerm (e 2) (e 2))) ∧
    ∃ u : ℤˣ, heightThreeVector c e k = (u : ℤ) • ChevalleyLieAlgebra.root c r := by
  have := c.isReduced
  have hsl := isSimplyLaced he
  obtain ⟨m, hm, u, hu⟩ := exists_lie_center c he (k + 2)
  have hp : P.pairing (P.reflectionPerm (e (outerNode (k + 1))) (e (outerNode (k + 1)))) m = -1 := by
    rw [b.pairing_comm_of_isSimplyLaced hsl, pairing_eq_add hm, pairing_neg_neg he, pairing_neg_neg he]
    clear hm hu
    revert k; decide
  obtain ⟨r, hr, v, hv⟩ := exists_root_lie_root_eq c hsl hp
  refine ⟨r, ?_, by rw [hr, hm], u * v, ?_⟩
  · rw [b.height_add hr, b.height_add hm, height_neg, height_neg, height_neg]; norm_num
  · rw [heightThreeVector, outerPair, hu, lie_smul, negSimpleRootVector, hv, smul_smul, Units.val_mul]

/-- The Serre relation of an outer node and the central node. -/
private theorem lie_lie_center (j : Fin 3) : ⁅negSimpleRootVector c e (outerNode j),
    ⁅negSimpleRootVector c e (outerNode j), negSimpleRootVector c e 2⁆⁆ = 0 := by
  have := c.isReduced
  have hsl := isSimplyLaced he
  obtain ⟨m, hm, u, hu⟩ := exists_lie_center c he j
  rw [hu, lie_smul, negSimpleRootVector, root_lie_root_eq_zero c hsl, smul_zero]
  rw [b.pairing_comm_of_isSimplyLaced hsl, pairing_eq_add hm, pairing_neg_neg he, pairing_neg_neg he]
  clear hm hu
  revert j; decide

/-- The root vector of the negative of the central simple root commutes with the vectors `heightThreeVector c e k`. -/
private theorem lie_center_heightThreeVector (k : Fin 3) :
    ⁅negSimpleRootVector c e 2, heightThreeVector c e k⁆ = 0 := by
  have := c.isReduced
  have hsl := isSimplyLaced he
  obtain ⟨r, -, hr, u, hu⟩ := exists_heightThreeVector_eq c he k
  rw [hu, lie_smul, negSimpleRootVector, root_lie_root_eq_zero c hsl, smul_zero]
  rw [b.pairing_comm_of_isSimplyLaced hsl, ← P.root_coroot'_eq_pairing, hr]
  simp only [map_add, P.root_coroot'_eq_pairing, pairing_neg_neg he]
  clear hr hu
  revert k; decide

/-- **The bracket with the principal field from height `-3` to height `-4`.** In the Chevalley Lie algebra of type `D₄`,
the bracket with the sum of the root vectors of the negatives of the simple roots maps each of the three vectors
`heightThreeVector c e k` to `heightFourVector c e`. -/
theorem lie_sum_heightThreeVector (k : Fin 3) :
    ⁅∑ i, negSimpleRootVector c e i, heightThreeVector c e k⁆ = heightFourVector c e := by
  rw [heightThreeVector, heightFourVector, ← lie_add_sum_outerPair (lie_negSimpleRootVector_outerNode c he)
    (lie_lie_center c he) (lie_center_heightThreeVector c he) k]
  congr 1
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  change _ = _ + (negSimpleRootVector c e 0 + negSimpleRootVector c e 1 + negSimpleRootVector c e 3)
  abel

/-- The bracket of `lie_sum_heightThreeVector` over any commutative ring `A`: it maps the combination of the three
vectors of height `-3` with the coefficients `a k` to the vector of height `-4` with the coefficient `∑ k, a k`. -/
theorem lie_sum_tmul_heightThreeVector {A : Type*} [CommRing A] (a : Fin 3 → A) :
    ⁅∑ i, (1 : A) ⊗ₜ[ℤ] negSimpleRootVector c e i, ∑ k, a k ⊗ₜ[ℤ] heightThreeVector c e k⁆ =
      (∑ k, a k) ⊗ₜ[ℤ] heightFourVector c e := by
  rw [← TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  refine (lie_sum (L := A ⊗[ℤ] ChevalleyLieAlgebra c) (M := A ⊗[ℤ] ChevalleyLieAlgebra c) _ _ _).trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_sum_heightThreeVector c he]

/-- **The vectors of height `-3`.** The three vectors `heightThreeVector c e k` are up to signs the root vectors of the
roots of height `-3` in type `D₄`, each root occurring once. -/
theorem exists_equiv_heightThreeVector_eq : ∃ (r : Fin 3 ≃ {i : ι // b.height i = -3}) (u : Fin 3 → ℤˣ),
    ∀ k, heightThreeVector c e k = (u k : ℤ) • ChevalleyLieAlgebra.root c (r k) := by
  have := c.isReduced
  choose r h3 hr u hu using exists_heightThreeVector_eq c he
  have hbij : Function.Bijective fun k ↦ (⟨r k, h3 k⟩ : {i : ι // b.height i = -3}) := by
    refine ⟨fun k l hkl ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · -- the pairing with the negative of the outer simple root number `l` is `-1` for `l = k` and `1` otherwise
      have hp (k l : Fin 3) : P.pairing (r k) (P.reflectionPerm (e (outerNode l)) (e (outerNode l))) =
          if l = k then -1 else 1 := by
        rw [← P.root_coroot'_eq_pairing, hr]
        simp only [map_add, P.root_coroot'_eq_pairing, pairing_neg_neg he]
        revert k l; decide
      have h0 : r k = r l := congrArg Subtype.val hkl
      have h1 := hp k l
      rw [h0, hp l l] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    · obtain ⟨k, hk⟩ := exists_root_eq_of_height_eq_neg_three he hi
      refine ⟨k, Subtype.ext (P.root.injective ?_)⟩
      rw [hk, hr]
      simp only [P.root_reflectionPerm, P.reflection_apply_self]
      abel
  exact ⟨.ofBijective _ hbij, u, hu⟩

/-- **The vector of height `-4`.** There is exactly one root of height `-4` in type `D₄`, and `heightFourVector c e` is
up to its sign the root vector of this root. -/
theorem exists_heightFourVector_eq : ∃ (s : ι) (u : ℤˣ), (∀ i, b.height i = -4 ↔ i = s) ∧
    heightFourVector c e = (u : ℤ) • ChevalleyLieAlgebra.root c s := by
  have := c.isReduced
  have hsl := isSimplyLaced he
  obtain ⟨r, h3, hr, u, hu⟩ := exists_heightThreeVector_eq c he 0
  have hp : P.pairing (P.reflectionPerm (e (outerNode 0)) (e (outerNode 0))) r = -1 := by
    rw [b.pairing_comm_of_isSimplyLaced hsl, ← P.root_coroot'_eq_pairing, hr]
    simp only [map_add, P.root_coroot'_eq_pairing, pairing_neg_neg he]
    decide
  obtain ⟨s, hs, v, hv⟩ := exists_root_lie_root_eq c hsl hp
  have h4 : b.height s = -4 := by rw [b.height_add hs, h3, height_neg]; norm_num
  refine ⟨s, u * v, fun i ↦ ⟨fun hi ↦ P.root.injective ?_, fun hi ↦ hi ▸ h4⟩, ?_⟩
  · rw [root_eq_of_height_eq_neg_four he hi, root_eq_of_height_eq_neg_four he h4]
  · have h : heightFourVector c e = ⁅negSimpleRootVector c e (outerNode 0), heightThreeVector c e 0⁆ := rfl
    rw [h, hu, lie_smul, negSimpleRootVector, hv, smul_smul, Units.val_mul]

/-- An endomorphism of the Lie ring that fixes the root vector for the central node and permutes the root vectors for
the outer nodes permutes the three vectors of height `-3` in the same way. This applies to the triality automorphisms
that respect a pinning. -/
theorem map_heightThreeVector (τ : ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ ChevalleyLieAlgebra c)
    (h2 : τ (negSimpleRootVector c e 2) = negSimpleRootVector c e 2) {π : Equiv.Perm (Fin 3)}
    (hτ : ∀ i, τ (negSimpleRootVector c e (outerNode i)) = negSimpleRootVector c e (outerNode (π i))) (k : Fin 3) :
    τ (heightThreeVector c e k) = heightThreeVector c e (π k) :=
  map_outerPair (lie_negSimpleRootVector_outerNode c he) τ h2 hτ k

/-- An endomorphism of the Lie ring as in `map_heightThreeVector` fixes the vector of height `-4`. -/
theorem map_heightFourVector (τ : ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ ChevalleyLieAlgebra c)
    (h2 : τ (negSimpleRootVector c e 2) = negSimpleRootVector c e 2) {π : Equiv.Perm (Fin 3)}
    (hτ : ∀ i, τ (negSimpleRootVector c e (outerNode i)) = negSimpleRootVector c e (outerNode (π i))) :
    τ (heightFourVector c e) = heightFourVector c e :=
  map_outerTriple (lie_negSimpleRootVector_outerNode c he) τ h2 hτ

end TypeD4

end Functoriality
