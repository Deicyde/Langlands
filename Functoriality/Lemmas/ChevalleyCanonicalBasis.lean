/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyTable
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# The canonical normalization of a Chevalley basis

M. Geck and A. Lang (*Canonical structure constants for simple Lie algebras*, arXiv 2404.07652), after G. Lusztig,
choose the root vectors `e⁺_v` of a simple Lie algebra in such a way that the brackets with the Chevalley generators
`Eᵢ` and `Fᵢ` have no signs:

* `⁅Eᵢ, e⁺_v⁆ = (q + 1) e⁺_{v + αᵢ}`, where `q` is the largest integer for which `v - q αᵢ` is a root;
* `⁅Fᵢ, e⁺_v⁆ = (p + 1) e⁺_{v - αᵢ}`, where `p` is the largest integer for which `v + p αᵢ` is a root.

Here `e⁺_{αᵢ} = cᵢ Eᵢ` and `e⁺_{-αᵢ} = -cᵢ Fᵢ` for a sign function `c` on the nodes that takes opposite values at the
two ends of each edge of the Dynkin diagram. These vectors are not a Chevalley basis in the usual sense, because
`⁅e⁺_v, e⁺_{-v}⁆` is `(-1) ^ ht v` times the coroot vector.

The tables of this project (`Functoriality.ChevalleyTable`) use a Chevalley basis `e_v` with `⁅e_v, e_{-v}⁆ = h_v`. This
file states exactly how the two bases differ (`canonicalSign`):

* `e⁺_v = e_v` for a positive root `v`, and `e⁺_v = (-1) ^ ht v • e_v` for a negative root `v`;
* `Eᵢ = cᵢ e_{αᵢ}` and `Fᵢ = cᵢ e_{-αᵢ}`, where `cᵢ` is the sign `nodeSign i` of the table.

The main results are the two brackets above, `ChevalleyTable.simpleE_lie_canonicalVector` and
`ChevalleyTable.simpleF_lie_canonicalVector`. They hold over every commutative ring. The remaining brackets of the
generators `Eᵢ`, `Fᵢ` and of the coroot vectors `hᵢ` are the usual ones.
-/

@[expose] public section

open Matrix

namespace Functoriality

/-- The opposite of a simple root. -/
def CoordinateRootSystem.negSimpleRoot {n : ℕ} (D : CoordinateRootSystem n) (i : Fin n) : D.Root :=
  ⟨-Pi.single i 1, D.isRoot_neg (D.isRoot_single i)⟩

/-- The coordinates of the opposite of a simple root. -/
@[simp]
theorem CoordinateRootSystem.coe_negSimpleRoot {n : ℕ} (D : CoordinateRootSystem n) (i : Fin n) :
    (D.negSimpleRoot i : Fin n → ℤ) = -Pi.single i 1 :=
  rfl

/-- The opposite of a simple root is its image under its own reflection. -/
theorem CoordinateRootSystem.negSimpleRoot_eq_reflectionPerm {n : ℕ} (D : CoordinateRootSystem n) (i : Fin n) :
    D.negSimpleRoot i = D.rootPairing.reflectionPerm (D.simpleRoot i) (D.simpleRoot i) :=
  Subtype.ext (D.coe_reflectionPerm_self (D.simpleRoot i)).symm

/-- The sign of the canonical root vector of the root `v` with respect to the root vector of a Chevalley table: it is
`1` for a positive root, and `(-1) ^ ht v` for a negative root. -/
def canonicalSign {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  if 0 ≤ v then 1 else if (∑ i, v i) % 2 = 0 then 1 else -1

/-- The sign `canonicalSign v` is `1` or `-1`, so its square is `1`. -/
theorem canonicalSign_mul_self {n : ℕ} (v : Fin n → ℤ) : canonicalSign v * canonicalSign v = 1 := by
  rw [canonicalSign]
  split_ifs <;> rfl

namespace ChevalleyTable

variable {n : ℕ} {D : CoordinateRootSystem n} (T : ChevalleyTable D)

/-- A root is nonnegative if and only if its height is positive. -/
private theorem nonneg_iff_sum_pos (v : D.Root) : 0 ≤ v.1 ↔ 0 < ∑ i, v.1 i := by
  rw [← D.isPos_base_iff, RootPairing.Base.isPos_iff, D.height_base]

/-- The structure constants with a simple root or its opposite in the first place, in the canonical normalization. -/
private theorem nodeSign_mul_structConst (i : Fin n) {u v w : D.Root} (hu : u = D.simpleRoot i ∨ u = D.negSimpleRoot i)
    (h : w.1 = u.1 + v.1) : (T.nodeSign i : ℤ) * T.structConst u.1 v.1 * canonicalSign v.1 =
      (D.rootPairing.chainBotCoeff u v + 1 : ℕ) * canonicalSign w.1 := by
  have habs := T.constants.natAbs_structConst (D.root_eq_add_iff.mpr h)
  rw [T.constants_structConst] at habs
  -- The sum of a positive root and `±αᵢ` is a positive root, and the sum of a negative root and `±αᵢ` is negative.
  have hsum : ∑ k, w.1 k = ∑ k, v.1 k + 1 ∨ ∑ k, w.1 k = ∑ k, v.1 k - 1 := by
    rw [h]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    obtain rfl | rfl := hu
    · exact .inl (by simp [add_comm])
    · exact .inr (by simp [add_comm, sub_eq_add_neg])
  have hv0 : ∑ k, v.1 k ≠ 0 := D.height_base v ▸ D.base.height_ne_zero v
  have hw0 : ∑ k, w.1 k ≠ 0 := D.height_base w ▸ D.base.height_ne_zero w
  -- The sign of the structure constant for a positive root.
  have key {u v w : D.Root} (hu : u = D.simpleRoot i ∨ u = D.negSimpleRoot i) (h : w.1 = u.1 + v.1) (hv : 0 ≤ v.1) :
      0 < (T.nodeSign i : ℤ) * T.structConst u.1 v.1 := by
    have hv := T.mem_positiveRoots_iff.mpr ⟨v.2, hv⟩
    obtain rfl | rfl := hu
    · exact T.structConst_single_pos v.1 hv i ((T.isRoot_iff _).mpr (h ▸ w.2))
    · exact T.structConst_neg_single_pos v.1 hv i ((T.isRoot_iff _).mpr (h ▸ w.2))
  simp only [canonicalSign, nonneg_iff_sum_pos]
  obtain hc | hc := Int.units_eq_one_or (T.nodeSign i) <;> rw [hc] at key ⊢ <;>
    simp only [Units.val_neg, Units.val_one, one_mul, neg_mul] at key ⊢
  all_goals
    by_cases hv : 0 < ∑ k, v.1 k
    · have hpos := key hu h ((nonneg_iff_sum_pos v).mpr hv)
      rw [ite_eq_left hv, ite_eq_left (by omega)]
      omega
    · have hneg := key (u := ⟨-u.1, D.isRoot_neg u.2⟩) (v := ⟨-v.1, D.isRoot_neg v.2⟩)
        (w := ⟨-w.1, D.isRoot_neg w.2⟩) ?_ (by simp [h, add_comm]) ?_
      · rw [T.structConst_neg_neg] at hneg
        rw [ite_eq_right hv, ite_eq_right (by omega : ¬ 0 < ∑ k, w.1 k)]
        split_ifs <;> omega
      · obtain rfl | rfl := hu
        · exact .inr rfl
        · exact .inl (Subtype.ext (neg_neg _))
      · exact neg_nonneg.mpr ((D.nonneg_or_nonpos v).resolve_left (mt (nonneg_iff_sum_pos v).mp hv))

section Basis

variable (R : Type*) [CommRing R]

/-! ### The canonical root vectors and the generators -/

/-- The canonical root vector `e⁺_v` of the root `v`: the root vector `e_v` of the table for a positive root, and
`(-1) ^ ht v • e_v` for a negative root. -/
noncomputable def canonicalVector (v : D.Root) : ChevalleyAlgebra T.constants R :=
  ((canonicalSign v.1 : ℤ) : R) • ChevalleyAlgebra.rootVector T.constants R v

/-- The Chevalley generator `Eᵢ`, a root vector of the simple root `αᵢ`. -/
noncomputable def simpleE (i : Fin n) : ChevalleyAlgebra T.constants R :=
  ((T.nodeSign i : ℤ) : R) • ChevalleyAlgebra.rootVector T.constants R (D.simpleRoot i)

/-- The Chevalley generator `Fᵢ`, a root vector of the root `-αᵢ`. -/
noncomputable def simpleF (i : Fin n) : ChevalleyAlgebra T.constants R :=
  ((T.nodeSign i : ℤ) : R) • ChevalleyAlgebra.rootVector T.constants R (D.negSimpleRoot i)

/-- The root vector of the table as a multiple of the canonical root vector. -/
theorem rootVector_eq_canonicalSign_smul (v : D.Root) :
    ChevalleyAlgebra.rootVector T.constants R v = ((canonicalSign v.1 : ℤ) : R) • T.canonicalVector R v := by
  rw [canonicalVector, smul_smul, ← Int.cast_mul, canonicalSign_mul_self, Int.cast_one, one_smul]

/-- For a positive root the canonical root vector is the root vector of the table. -/
theorem canonicalVector_of_nonneg {v : D.Root} (hv : 0 ≤ v.1) :
    T.canonicalVector R v = ChevalleyAlgebra.rootVector T.constants R v := by
  simp [canonicalVector, canonicalSign, hv]

/-- The generator `Eᵢ` is `cᵢ` times the canonical root vector of `αᵢ`, where `cᵢ` is the sign of the node. -/
theorem simpleE_eq (i : Fin n) :
    T.simpleE R i = ((T.nodeSign i : ℤ) : R) • T.canonicalVector R (D.simpleRoot i) := by
  rw [simpleE, canonicalVector_of_nonneg]
  simp

/-- The generator `Fᵢ` is `-cᵢ` times the canonical root vector of `-αᵢ`, where `cᵢ` is the sign of the node. -/
theorem simpleF_eq (i : Fin n) :
    T.simpleF R i = -((T.nodeSign i : ℤ) : R) • T.canonicalVector R (D.negSimpleRoot i) := by
  have h : canonicalSign (-Pi.single i 1 : Fin n → ℤ) = -1 := by
    rw [canonicalSign, ite_eq_right fun h ↦ absurd (h i) (by simp), ite_eq_right (by simp)]
  simp [simpleF, canonicalVector, h]

/-! ### The canonical brackets -/

/-- The bracket of a simple root vector, or of the root vector of the opposite of a simple root, with a canonical root
vector. -/
private theorem lie_canonicalVector (i : Fin n) {u v w : D.Root} (hu : u = D.simpleRoot i ∨ u = D.negSimpleRoot i)
    (h : w.1 = u.1 + v.1) :
    ⁅((T.nodeSign i : ℤ) : R) • ChevalleyAlgebra.rootVector T.constants R u, T.canonicalVector R v⁆ =
      ((D.rootPairing.chainBotCoeff u v + 1 : ℕ) : R) • T.canonicalVector R w := by
  have key := congrArg (Int.cast : ℤ → R) (T.nodeSign_mul_structConst i hu h)
  push_cast at key
  rw [canonicalVector, canonicalVector, smul_lie, lie_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_root_eq_add _ _ (D.root_eq_add_iff.mpr h), T.constants_structConst,
    smul_smul, smul_smul, smul_smul]
  push_cast
  rw [← key]
  ring_nf

/-- **The canonical brackets with `Eᵢ`.** If `w = v + αᵢ` is a root, then `⁅Eᵢ, e⁺_v⁆ = (q + 1) e⁺_w`, where `q` is the
largest integer for which `v - q αᵢ` is a root. -/
theorem simpleE_lie_canonicalVector (i : Fin n) {v w : D.Root} (h : w.1 = v.1 + Pi.single i 1) :
    ⁅T.simpleE R i, T.canonicalVector R v⁆ =
      ((D.rootPairing.chainBotCoeff (D.simpleRoot i) v + 1 : ℕ) : R) • T.canonicalVector R w :=
  T.lie_canonicalVector R i (.inl rfl) (h.trans (add_comm _ _))

/-- **The canonical brackets with `Fᵢ`.** If `w = v - αᵢ` is a root, then `⁅Fᵢ, e⁺_v⁆ = (p + 1) e⁺_w`, where `p` is the
largest integer for which `v + p αᵢ` is a root. -/
theorem simpleF_lie_canonicalVector (i : Fin n) {v w : D.Root} (h : w.1 = v.1 - Pi.single i 1) :
    ⁅T.simpleF R i, T.canonicalVector R v⁆ =
      ((D.rootPairing.chainTopCoeff (D.simpleRoot i) v + 1 : ℕ) : R) • T.canonicalVector R w := by
  rw [← D.rootPairing.chainBotCoeff_reflectionPerm_left, ← D.negSimpleRoot_eq_reflectionPerm]
  exact T.lie_canonicalVector R i (.inr rfl) (h.trans (sub_eq_neg_add _ _))

/-- If `v + αᵢ` is neither a root nor zero, then `⁅Eᵢ, e⁺_v⁆ = 0`. -/
theorem simpleE_lie_canonicalVector_eq_zero (i : Fin n) {v : D.Root} (h : ¬ D.IsRoot (v.1 + Pi.single i 1))
    (h0 : v.1 + Pi.single i 1 ≠ 0) : ⁅T.simpleE R i, T.canonicalVector R v⁆ = 0 := by
  rw [add_comm] at h h0
  rw [simpleE, canonicalVector, smul_lie, lie_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_notMem_of_add_ne_zero _ _ (mt D.root_add_mem_range_iff.mp h)
      (mt D.root_add_eq_zero_iff.mp h0), smul_zero, smul_zero]

/-- If `v - αᵢ` is neither a root nor zero, then `⁅Fᵢ, e⁺_v⁆ = 0`. -/
theorem simpleF_lie_canonicalVector_eq_zero (i : Fin n) {v : D.Root} (h : ¬ D.IsRoot (v.1 - Pi.single i 1))
    (h0 : v.1 - Pi.single i 1 ≠ 0) : ⁅T.simpleF R i, T.canonicalVector R v⁆ = 0 := by
  rw [sub_eq_neg_add] at h h0
  rw [simpleF, canonicalVector, smul_lie, lie_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_notMem_of_add_ne_zero _ _ (mt D.root_add_mem_range_iff.mp h)
      (mt D.root_add_eq_zero_iff.mp h0), smul_zero, smul_zero]

/-- The bracket of the canonical root vectors of opposite roots: `⁅e⁺_v, e⁺_{-v}⁆ = (-1) ^ ht v • h_v`. -/
theorem canonicalVector_lie_canonicalVector_of_add_eq_zero {v w : D.Root} (h : v.1 + w.1 = 0) :
    ⁅T.canonicalVector R v, T.canonicalVector R w⁆ =
      (((∑ i, v.1 i).negOnePow : ℤ) : R) • ChevalleyAlgebra.cartanVector T.constants R (D.coroot v.1) := by
  have hw : w.1 = -v.1 := eq_neg_of_add_eq_zero_right h
  rw [canonicalVector, canonicalVector, smul_lie, lie_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_add_eq_zero _ _ (D.root_add_eq_zero_iff.mpr h), smul_smul,
    D.coroot_rootPairing, ← Int.cast_mul]
  congr 2
  -- One of the two roots is positive and the other one is negative.
  have hv0 : ∑ k, v.1 k ≠ 0 := D.height_base v ▸ D.base.height_ne_zero v
  simp only [canonicalSign, nonneg_iff_sum_pos]
  simp only [hw, Pi.neg_apply, Finset.sum_neg_distrib]
  obtain he | he := Int.even_or_odd (∑ k, v.1 k)
  · rw [Int.negOnePow_even _ he, Units.val_one]
    rw [Int.even_iff] at he
    split_ifs <;> omega
  · rw [Int.negOnePow_odd _ he, Units.val_neg, Units.val_one]
    rw [Int.odd_iff] at he
    split_ifs <;> omega

/-! ### The brackets of the generators -/

/-- `⁅Eᵢ, Fᵢ⁆` is the vector `hᵢ` of the simple coroot. -/
theorem simpleE_lie_simpleF_self (i : Fin n) :
    ⁅T.simpleE R i, T.simpleF R i⁆ = ChevalleyAlgebra.cartanVector T.constants R (Pi.single i 1) := by
  have h : ((T.nodeSign i : ℤ) : R) * ((T.nodeSign i : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [simpleE, simpleF, smul_lie, lie_smul, smul_smul, h, one_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_add_eq_zero _ _ (D.root_add_eq_zero_iff.mpr (by simp)),
    D.coroot_rootPairing, D.coe_simpleRoot, D.coroot_single]

/-- `⁅Eᵢ, Fⱼ⁆ = 0` for different nodes: the difference of two simple roots is not a root. -/
theorem simpleE_lie_simpleF_of_ne {i j : Fin n} (hij : i ≠ j) : ⁅T.simpleE R i, T.simpleF R j⁆ = 0 := by
  have h0 : (Pi.single i 1 + -Pi.single j 1 : Fin n → ℤ) ≠ 0 := fun h ↦ by
    simpa [Pi.single_eq_of_ne hij] using congrFun h i
  have h : ¬ D.IsRoot (Pi.single i 1 + -Pi.single j 1) := fun h ↦ by
    obtain h' | h' := D.nonneg_or_nonpos ⟨_, h⟩
    · simpa [Pi.single_eq_of_ne hij.symm] using h' j
    · simpa [Pi.single_eq_of_ne hij] using h' i
  rw [simpleE, simpleF, smul_lie, lie_smul,
    ChevalleyAlgebra.rootVector_lie_rootVector_of_notMem_of_add_ne_zero _ _ (mt D.root_add_mem_range_iff.mp h)
      (mt D.root_add_eq_zero_iff.mp h0), smul_zero, smul_zero]

/-- `⁅hⱼ, Eᵢ⁆ = ⟨αᵢ, αⱼ^∨⟩ Eᵢ`. -/
theorem cartanVector_lie_simpleE (i j : Fin n) :
    ⁅ChevalleyAlgebra.cartanVector T.constants R (Pi.single j 1), T.simpleE R i⁆ =
      (D.cartan i j : R) • T.simpleE R i := by
  rw [simpleE, lie_smul, ChevalleyAlgebra.cartanVector_lie_rootVector, smul_comm]
  simp

/-- `⁅hⱼ, Fᵢ⁆ = -⟨αᵢ, αⱼ^∨⟩ Fᵢ`. -/
theorem cartanVector_lie_simpleF (i j : Fin n) :
    ⁅ChevalleyAlgebra.cartanVector T.constants R (Pi.single j 1), T.simpleF R i⁆ =
      -((D.cartan i j : R) • T.simpleF R i) := by
  rw [simpleF, lie_smul, ChevalleyAlgebra.cartanVector_lie_rootVector, smul_comm]
  simp [neg_vecMul]

end Basis

end ChevalleyTable

end Functoriality
