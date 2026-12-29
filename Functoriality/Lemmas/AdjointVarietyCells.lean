/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep
import Functoriality.Lemmas.TreeIncidence
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.CoxeterNumber
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The cells of adjoint varieties

Let `θ` be the highest root of an irreducible root system with Weyl group `W`. The flag variety of the stabilizer of `θ`
is the orbit of the highest root line in the projective space of the adjoint representation. Its Schubert cells are
labelled by the cosets of the stabilizer of `θ` in `W`, that is, by the roots `δ = w θ` in the orbit of `θ` (all long
roots). The dimension of a cell is the length of a minimal representative `w`, and the dimension of the opposite cell is
the number of positive roots that pair positively with the coroot of `δ`. This file computes both numbers from the
height of the coroot of `δ`, for every irreducible root system. In the simply laced case this is the height of `δ`.

* `ncard_isPos_pairingIn_highestRoot_ne_zero`: the dimension of the variety is `2 ht θ^∨ - 1`.
* `ncard_isPos_pairingIn_pos_eq`, `ncard_isPos_pairingIn_neg_eq`: the number of positive roots that pair positively, or
  negatively, with the coroot of `δ`.
* `length_eq_height_highestRoot_sub_height`: the length of a minimal representative `w` is `ht θ^∨ - ht δ^∨` for a
  positive root `δ = w θ`, and one less for a negative root.
* `ncard_isMinimalCosetRep_length_eq_height_add`: so there are as many minimal representatives of length `ht θ^∨ + n` as
  there are roots in the orbit of `θ` whose coroot has height `n + 1`.
* `ncard_isMinimalCosetRep_of_hasCartanType_E7`: in type `E₇` the variety has dimension `33`, with `7` cells of
  dimension `17` and `6` cells of dimension `18`.
* `ncard_isMinimalCosetRep_of_hasCartanType_E8`: in type `E₈` the variety has dimension `57`, with `8` cells of
  dimension `29` and `7` cells of dimension `30`.
* `height_two_mulVec`: the roots of height two are the edges of the Dynkin diagram, which is a tree. In the simply laced
  case the cells of the dimensions `ht θ` and `ht θ + 1`, the first two dimensions above the middle, belong to the
  negatives of the roots of height one and two. So the multiplication by the hyperplane class from degree `2 ht θ` to
  degree `2 ht θ + 2` of the cohomology is given by an incidence matrix of a tree. Such a matrix is surjective, its
  kernel is a line, and no coordinate of a nonzero vector in the kernel vanishes.

The proofs use that the pairing of a root with `θ^∨` is `-1`, `0` or `1`, except for `θ` and `-θ`. Hence the sum of the
pairings of all positive roots with `δ^∨`, which is twice the height of `δ^∨`, is up to a correction by one the
difference of the numbers of positive and of negative pairings. The sum of these two numbers is invariant under `W`.

These facts are used for Theorem 9.7 (and through it for Theorems 20.7 and 23.5), Theorem 22.9 (type `E₇`) and
Theorem 25.14 (type `E₈`).
-/

@[expose] public section

open Matrix Module RootPairing TauCeti

namespace Functoriality

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  [P.IsCrystallographic]

/-! ### The dimensions of the cells -/

/-- The Weyl group preserves the pairings of roots with coroots. -/
private theorem pairingIn_weylGroupToPerm (w : P.weylGroup) (i k : ι) :
    P.pairingIn ℤ (P.weylGroupToPerm w i) (P.weylGroupToPerm w k) = P.pairingIn ℤ i k := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  rw [P.algebraMap_pairingIn ℤ, P.algebraMap_pairingIn ℤ, ← root_coroot'_eq_pairing, ← weylGroup_apply_root,
    coroot'_weylGroupToPerm_smul, root_coroot'_eq_pairing]

/-- Whether a root and a coroot pair to zero does not depend on which of the two is taken as the coroot. -/
private theorem pairingIn_ne_zero_iff (i j : ι) : P.pairingIn ℤ i j ≠ 0 ↔ P.coroot' i (P.root j) ≠ 0 := by
  rw [root_coroot'_eq_pairing, Ne, Ne, P.pairing_eq_zero_iff', ← P.algebraMap_pairingIn ℤ,
    FaithfulSMul.algebraMap_eq_zero_iff ℤ R]

variable [Finite ι]

/-- The positive roots that are not orthogonal to a root in the orbit of the highest root are as many as those that are
not orthogonal to the highest root. -/
private theorem ncard_isPos_pairingIn_ne_zero [Nonempty ι] {b : P.Base} (w : P.weylGroup) :
    {i | b.IsPos i ∧ P.pairingIn ℤ i (P.weylGroupToPerm w b.highestRoot) ≠ 0}.ncard =
      {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0}.ncard := by
  simp only [pairingIn_ne_zero_iff, ← weylGroup_apply_root]
  exact ncard_setOf_isPos_and_coroot'_smul_ne_zero P b w _

variable [P.IsReduced] {b : P.Base}

/-- The sum of the pairings of the positive roots with a coroot is twice the height of the coroot. -/
private theorem sum_pairingIn_posRootsFinset (j : ι) :
    ∑ i ∈ posRootsFinset P b, P.pairingIn ℤ i j = 2 * b.flip.height j := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  rw [map_sum]
  simp only [algebraMap_pairingIn, ← root_coroot'_eq_pairing]
  rw [← map_sum, ← twoWeylVector_def, coroot'_twoWeylVector_eq_two_mul_height_flip]
  simp

variable [Nonempty ι] [P.IsIrreducible]

/-- For a root `j` in the orbit of the highest root, the pairing of a root with the coroot of `j` is `1`, `0` or `-1`,
except for the values `2` and `-2` at `j` and `-j`. -/
private theorem pairingIn_eq_sign [DecidableEq ι] {w : P.weylGroup} {j : ι}
    (hj : P.weylGroupToPerm w b.highestRoot = j) (i : ι) :
    P.pairingIn ℤ i j = (if 0 < P.pairingIn ℤ i j then 1 else 0) - (if P.pairingIn ℤ i j < 0 then 1 else 0) +
      (if i = j then 1 else 0) - (if i = P.reflectionPerm j j then 1 else 0) := by
  -- move `j` to the highest root by the Weyl group
  obtain ⟨k, rfl⟩ := (P.weylGroupToPerm w).surjective i
  subst hj
  rw [← weylGroupToPerm_reflectionPerm_self, pairingIn_weylGroupToPerm]
  simp only [(P.weylGroupToPerm w).injective.eq_iff]
  have hpos : b.highestRoot ∈ posRoots P b := (mem_posRoots P b _).2 b.isPos_highestRoot
  have hne : b.highestRoot ≠ P.reflectionPerm b.highestRoot b.highestRoot :=
    fun e ↦ reflectionPerm_self_notMem_posRoots P b hpos (e ▸ hpos)
  rcases eq_or_ne k b.highestRoot with rfl | h
  · simp [hne]
  rcases eq_or_ne k (P.reflectionPerm b.highestRoot b.highestRoot) with rfl | h'
  · simp [hne.symm]
  · have := b.pairingIn_highestRoot_right_mem (j := k) (P.root.injective.ne h)
      fun e ↦ h' (P.root.injective (by simp [e]))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    simp only [h, h', ↓reduceIte]
    omega

/-- The difference of the numbers of positive roots with positive and with negative pairing. -/
private theorem ncard_pos_sub_ncard_neg {w : P.weylGroup} {j : ι} (hj : P.weylGroupToPerm w b.highestRoot = j)
    [Decidable (b.IsPos j)] :
    ({i | b.IsPos i ∧ 0 < P.pairingIn ℤ i j}.ncard : ℤ) - {i | b.IsPos i ∧ P.pairingIn ℤ i j < 0}.ncard =
      2 * b.flip.height j - if b.IsPos j then 1 else -1 := by
  classical
  have h (p : ι → Prop) [DecidablePred p] :
      ({i | b.IsPos i ∧ p i}.ncard : ℤ) = ∑ i ∈ posRootsFinset P b, if p i then 1 else 0 := by
    rw [Finset.sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext i
    simp
  have h1 := Finset.sum_congr rfl fun i (_ : i ∈ posRootsFinset P b) ↦ pairingIn_eq_sign hj i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pairingIn_posRootsFinset,
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at h1
  simp only [mem_posRootsFinset, mem_posRoots, isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots] at h1
  rw [h, h]
  by_cases hpos : b.IsPos j <;> simp only [hpos, not_true, not_false_iff, ↓reduceIte] at h1 ⊢ <;> omega

/-- **The dimension of the adjoint variety.** The number of positive roots that are not orthogonal to the highest root
`θ` is `2 ht θ^∨ - 1`, where `ht θ^∨` is the height of the coroot of `θ`. -/
theorem ncard_isPos_pairingIn_highestRoot_ne_zero (b : P.Base) :
    ({i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0}.ncard : ℤ) = 2 * b.flip.height b.highestRoot - 1 := by
  classical
  have h := ncard_pos_sub_ncard_neg (b := b) (w := 1) (j := b.highestRoot) (by simp)
  have h1 : {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot < 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi ↦ (b.pairingIn_highestRoot_right_nonneg hi.1).not_gt hi.2
  have h2 : {i | b.IsPos i ∧ 0 < P.pairingIn ℤ i b.highestRoot} =
      {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0} :=
    Set.ext fun i ↦ and_congr_right fun hi ↦ (b.pairingIn_highestRoot_right_nonneg hi).lt_iff_ne'
  rw [h1, Set.ncard_empty, h2, ite_eq_left b.isPos_highestRoot] at h
  simpa using h

/-- The sum of the numbers of positive roots with positive and with negative pairing. -/
private theorem ncard_pos_add_ncard_neg {w : P.weylGroup} {j : ι} (hj : P.weylGroupToPerm w b.highestRoot = j) :
    ({i | b.IsPos i ∧ 0 < P.pairingIn ℤ i j}.ncard : ℤ) + {i | b.IsPos i ∧ P.pairingIn ℤ i j < 0}.ncard =
      2 * b.flip.height b.highestRoot - 1 := by
  rw [← ncard_isPos_pairingIn_highestRoot_ne_zero, ← ncard_isPos_pairingIn_ne_zero w, hj, ← Nat.cast_add,
    ← Set.ncard_union_eq]
  · congr 2
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_iff_lt_or_gt]
    tauto
  · exact Set.disjoint_left.2 fun i hi hi' ↦ hi.2.not_gt hi'.2

omit [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- A root in the orbit of the highest root is the image of the highest root under an element of the Weyl group, which
acts by a permutation of the roots. -/
private theorem exists_weylGroupToPerm_eq {j : ι}
    (hj : P.root j ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot)) :
    ∃ w : P.weylGroup, P.weylGroupToPerm w b.highestRoot = j := by
  obtain ⟨w, hw⟩ := hj
  exact ⟨w, P.root.injective ((weylGroup_apply_root _ _ _).symm.trans hw)⟩

/-- Let `δ` be a root in the Weyl group orbit of the highest root `θ`. The number of positive roots that pair positively
with the coroot of `δ` is `ht θ^∨ + ht δ^∨ - 1` if `δ` is positive, and `ht θ^∨ + ht δ^∨` if `δ` is negative. -/
theorem ncard_isPos_pairingIn_pos_eq {j : ι} (hj : P.root j ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot))
    [Decidable (b.IsPos j)] :
    ({i | b.IsPos i ∧ 0 < P.pairingIn ℤ i j}.ncard : ℤ) =
      b.flip.height b.highestRoot + b.flip.height j - if b.IsPos j then 1 else 0 := by
  obtain ⟨w, hw⟩ := exists_weylGroupToPerm_eq hj
  have h1 := ncard_pos_add_ncard_neg hw
  have h2 := ncard_pos_sub_ncard_neg hw
  split_ifs at h2 ⊢ <;> omega

/-- Let `δ` be a root in the Weyl group orbit of the highest root `θ`. The number of positive roots that pair negatively
with the coroot of `δ` is `ht θ^∨ - ht δ^∨` if `δ` is positive, and `ht θ^∨ - ht δ^∨ - 1` if `δ` is negative. -/
theorem ncard_isPos_pairingIn_neg_eq {j : ι} (hj : P.root j ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot))
    [Decidable (b.IsPos j)] :
    ({i | b.IsPos i ∧ P.pairingIn ℤ i j < 0}.ncard : ℤ) =
      b.flip.height b.highestRoot - b.flip.height j - if b.IsPos j then 0 else 1 := by
  obtain ⟨w, hw⟩ := exists_weylGroupToPerm_eq hj
  have h1 := ncard_pos_add_ncard_neg hw
  have h2 := ncard_pos_sub_ncard_neg hw
  split_ifs at h2 ⊢ <;> omega

/-! ### Minimal representatives of the cosets of the stabilizer of the highest root -/

omit [P.IsReduced] [P.IsIrreducible] in
/-- The highest root is dominant. -/
private theorem highestRoot_mem_dominantChamber : P.root b.highestRoot ∈ dominantChamber P b := by
  refine (mem_dominantChamber P b _).2 fun i hi ↦ ?_
  rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]
  exact Int.cast_nonneg (b.pairingIn_highestRoot_nonneg hi)

/-- **The length of a minimal representative.** Let `w` be the element of minimal length in its coset of the stabilizer
of the highest root `θ` in the Weyl group, and let `δ = w θ`. The length of `w` is `ht θ^∨ - ht δ^∨` if `δ` is positive,
and `ht θ^∨ - ht δ^∨ - 1` if `δ` is negative. -/
theorem length_eq_height_highestRoot_sub_height {w : P.weylGroup} {j : ι}
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w)
    (hj : w • P.root b.highestRoot = P.root j) [Decidable (b.IsPos j)] :
    ((weylCoxeterSystem P b).length w : ℤ) =
      b.flip.height b.highestRoot - b.flip.height j - if b.IsPos j then 0 else 1 := by
  have := P.flip_isReduced
  rw [← ncard_isPos_pairingIn_neg_eq ⟨w, hj⟩,
    ← ncard_setOf_isPos_and_coroot'_smul_neg highestRoot_mem_dominantChamber hw, hj]
  congr 2
  ext i
  refine and_congr_right fun _ ↦ ?_
  rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← P.pairingIn_lt_zero_iff ℤ]
  exact Int.cast_lt_zero

/-- **The number of minimal representatives of given length.** For `n ≥ 0`, the minimal representatives of length
`ht θ^∨ + n` for the cosets of the stabilizer of the highest root `θ` are as many as the roots in the orbit of `θ` whose
coroot has height `n + 1`. (Such a representative `w` corresponds to the root `-w θ`.) -/
theorem ncard_isMinimalCosetRep_length_eq_height_add (b : P.Base) (n : ℕ) :
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      ((weylCoxeterSystem P b).length w : ℤ) = b.flip.height b.highestRoot + n}.ncard =
      {j | P.root j ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot) ∧ b.flip.height j = n + 1}.ncard := by
  classical
  have := P.flip_isReduced
  let := P.indexNeg
  have hneg (j : ι) : b.flip.height (-j) = -b.flip.height j := b.flip.height_reflectionPerm_self j
  have hlen {w : P.weylGroup} {j : ι}
      (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w)
      (hj : w • P.root b.highestRoot = P.root (-j)) :
      ((weylCoxeterSystem P b).length w : ℤ) = b.flip.height b.highestRoot + n ↔ b.flip.height j = n + 1 := by
    rw [length_eq_height_highestRoot_sub_height hw hj, hneg, ← b.isPos_flip_iff, b.flip.isPos_iff, hneg]
    split_ifs <;> omega
  -- the orbit is stable under negation, because the highest root is moved to its negative by its reflection
  have horb {j : ι} (hj : P.root j ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot)) :
      P.root (-j) ∈ MulAction.orbit P.weylGroup (P.root b.highestRoot) := by
    obtain ⟨u, hu⟩ := hj
    refine ⟨u * weylGroup.ofIdx P b.highestRoot, ?_⟩
    change (u * weylGroup.ofIdx P b.highestRoot) • P.root b.highestRoot = _
    rw [mul_smul, weylGroup.ofIdx_smul, show Equiv.reflection P b.highestRoot • P.root b.highestRoot =
      P.reflection b.highestRoot (P.root b.highestRoot) from rfl, P.reflection_apply_self, smul_neg]
    simpa using hu
  refine Set.ncard_congr (fun w _ ↦ -P.weylGroupToPerm w b.highestRoot) ?_ ?_ ?_
  · rintro w ⟨hw, h⟩
    exact ⟨horb ⟨w, weylGroup_apply_root _ _ _⟩, (hlen hw (by rw [neg_neg, weylGroup_apply_root])).1 h⟩
  · rintro w w' ⟨hw, -⟩ ⟨hw', -⟩ h
    refine eq_of_isMinimalCosetRep_of_smul_eq highestRoot_mem_dominantChamber hw hw' ?_
    rw [weylGroup_apply_root, weylGroup_apply_root, neg_injective h]
  · rintro j ⟨hj, hj'⟩
    obtain ⟨u, hu⟩ := horb hj
    obtain ⟨w, ⟨hw, hwu⟩, -⟩ := existsUnique_isMinimalCosetRep_smul_eq highestRoot_mem_dominantChamber u
    replace hwu := hwu.trans hu
    refine ⟨w, ⟨hw, (hlen hw hwu).2 hj'⟩, ?_⟩
    rw [weylGroup_apply_root] at hwu
    rw [P.root.injective hwu, neg_neg]

omit [Nonempty ι] [P.IsIrreducible] in
/-- In a simply laced root system the coroot of a root has the same height as the root. -/
theorem height_flip_eq_height_of_isSimplyLaced (hsl : b.cartanMatrix.IsSimplyLaced) (i : ι) :
    b.flip.height i = b.height i := by
  obtain ⟨f, h1, h2⟩ := b.exists_root_and_coroot_eq_sum_int_of_isSimplyLaced hsl i
  rw [b.height_eq_sum h1]
  exact b.flip.height_eq_sum h2

/-- For a simply laced root system with highest root `θ` and for `n ≥ 0`, the minimal representatives of length
`ht θ + n` for the cosets of the stabilizer of `θ` are as many as the roots of height `n + 1`. -/
theorem ncard_isMinimalCosetRep_length_eq_height_add_of_isSimplyLaced (hsl : b.cartanMatrix.IsSimplyLaced) (n : ℕ) :
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      ((weylCoxeterSystem P b).length w : ℤ) = b.height b.highestRoot + n}.ncard =
      {j | b.height j = n + 1}.ncard := by
  rw [← height_flip_eq_height_of_isSimplyLaced hsl, ncard_isMinimalCosetRep_length_eq_height_add]
  congr 1
  ext j
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, height_flip_eq_height_of_isSimplyLaced hsl,
    b.orbit_root_eq_range_of_isSimplyLaced hsl]
  exact and_iff_right (Set.mem_range_self j)

/-! ### Roots of height two and incidence matrices -/

omit [Nonempty ι] [P.IsIrreducible] in
/-- A root of height two is the sum of two simple roots that are joined in the Dynkin diagram. -/
private theorem exists_root_eq_add_of_height_eq_two {i : ι} (hi : b.height i = 2) :
    ∃ j k : b.support, (diagramGraph b.cartanMatrix).Adj j k ∧ P.root i = P.root j + P.root k := by
  have hpos : b.IsPos i := by rw [b.isPos_iff]; omega
  have hsimple : i ∉ b.support := fun h ↦ by rw [b.height_one_of_mem_support h] at hi; omega
  obtain ⟨k, hk, j, -, h⟩ := exists_isPos_root_eq_add_of_notMem_support hpos hsimple
  have hj : j ∈ b.support := by
    rw [← b.height_eq_one_iff]
    have := b.height_add h
    rw [b.height_one_of_mem_support hk] at this
    omega
  have hjk : j ≠ k := by
    -- the system is reduced, so twice a root is not a root
    rintro rfl
    have hne : i ≠ j := fun e ↦ hsimple (e ▸ hj)
    have hne' : P.root i ≠ -P.root j := fun e ↦ not_isPos_of_root_eq_neg (b.isPos_of_mem_support hj) e hpos
    exact one_ne_zero (LinearIndependent.pair_iff.1 (IsReduced.linearIndependent P hne hne') 1 (-2)
      (by rw [h]; module)).1
  -- if the two simple roots were orthogonal, then a reflection would give their difference
  have h0 : b.cartanMatrix ⟨j, hj⟩ ⟨k, hk⟩ ≠ 0 := fun h0 ↦ by
    rw [b.cartanMatrix_apply_eq_zero_iff_pairing] at h0
    refine b.sub_notMem_range_root hj hk ⟨P.reflectionPerm k i, ?_⟩
    rw [root_reflectionPerm, h, map_add, P.reflection_apply_self, reflection_apply_root, h0, zero_smul, sub_zero,
      sub_eq_add_neg]
  exact ⟨⟨j, hj⟩, ⟨k, hk⟩, diagramGraph_adj.2
    ⟨fun e ↦ hjk (congrArg Subtype.val e), h0, fun e ↦ h0 (b.cartanMatrix_apply_eq_zero_iff_symm.1 e)⟩, h⟩

omit [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- The simple roots that can be subtracted from a sum of two simple roots are these two. -/
private theorem root_sub_root_mem_range_iff {i : ι} {j k : b.support} (h : P.root i = P.root j + P.root k)
    (l : b.support) : P.root i - P.root l ∈ Set.range P.root ↔ l = j ∨ l = k := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm1 : b.height m = 1 := by
      rw [b.height_sub hm, b.height_add h, b.height_one_of_mem_support j.2, b.height_one_of_mem_support k.2,
        b.height_one_of_mem_support l.2]
      norm_num
    rw [b.height_eq_one_iff] at hm1
    -- compare the coefficients of two sums of two simple roots
    have hli : LinearIndependent R fun x : b.support ↦ P.root x := b.linearIndepOn_root
    have e : Finsupp.single j (1 : R) + Finsupp.single k 1 = Finsupp.single ⟨m, hm1⟩ 1 + Finsupp.single l 1 := by
      apply hli
      simp [hm, h]
    have := DFunLike.congr_fun e l
    simp only [add_apply, Finsupp.single_apply, ↓reduceIte] at this
    by_contra! hl
    simp only [hl.1, hl.2, ↓reduceIte] at this
    split_ifs at this <;> linarith
  · rintro (rfl | rfl)
    · exact ⟨k, by rw [h, add_sub_cancel_left]⟩
    · exact ⟨j, by rw [h, add_sub_cancel_right]⟩

omit [Nonempty ι] [P.IsIrreducible] in
/-- **The roots of height two are the edges of the Dynkin diagram.** There is a bijection such that the two ends of the
edge of a root of height two are the simple roots that can be subtracted from it. -/
theorem exists_height_two_equiv_edgeSet (b : P.Base) :
    ∃ f : {i // b.height i = 2} ≃ (diagramGraph b.cartanMatrix).edgeSet, ∀ i (j : b.support),
      j ∈ (f i : Sym2 b.support) ↔ P.root i - P.root j ∈ Set.range P.root := by
  choose j k hadj hroot using fun i : {i // b.height i = 2} ↦ exists_root_eq_add_of_height_eq_two i.2
  let f (i : {i // b.height i = 2}) : (diagramGraph b.cartanMatrix).edgeSet := ⟨s(j i, k i), hadj i⟩
  have key (i) (l : b.support) : l ∈ (f i : Sym2 b.support) ↔ P.root i - P.root l ∈ Set.range P.root :=
    Sym2.mem_iff.trans (root_sub_root_mem_range_iff (hroot i) l).symm
  refine ⟨Equiv.ofBijective f ⟨fun i i' h ↦ ?_, ?_⟩, key⟩
  · refine Subtype.ext (P.root.injective ?_)
    rw [hroot, hroot]
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  · rintro ⟨e, he⟩
    induction e with
    | _ u v =>
      -- the sum of two joined simple roots is a root, because their pairing is negative
      obtain ⟨huv, h1, -⟩ := diagramGraph_adj.1 (show (diagramGraph b.cartanMatrix).Adj u v from he)
      have hneg : P.pairingIn ℤ u v < 0 :=
        (b.pairingIn_le_zero_of_ne (fun e ↦ huv (Subtype.ext e)) u.2 v.2).lt_of_ne h1
      obtain ⟨i, hi⟩ := P.root_add_root_mem_of_pairingIn_neg hneg fun h ↦
        not_isPos_of_root_eq_neg (b.isPos_of_mem_support v.2) h (b.isPos_of_mem_support u.2)
      have hi2 : b.height i = 2 := by
        rw [b.height_add hi, b.height_one_of_mem_support u.2, b.height_one_of_mem_support v.2]
        norm_num
      refine ⟨⟨i, hi2⟩, Subtype.ext ((Sym2.mem_and_mem_iff huv).1 ⟨(key _ _).2 ?_, (key _ _).2 ?_⟩)⟩
      · exact ⟨v, by rw [hi, add_sub_cancel_left]⟩
      · exact ⟨u, by rw [hi, add_sub_cancel_right]⟩

variable [P.IsRootSystem]

/-- An irreducible root system has one root of height two less than it has simple roots. -/
theorem ncard_height_eq_two_add_one (b : P.Base) : {i | b.height i = 2}.ncard + 1 = b.support.card := by
  classical
  obtain ⟨f, -⟩ := exists_height_two_equiv_edgeSet b
  have := Fintype.ofFinite ι
  rw [← card_edgeFinset_add_one_eq_card_support b, ← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr f, ← Nat.card_coe_set_eq]
  rfl

/-- **Incidence matrices of roots of height two and simple roots.** Let `A` be a matrix over a field whose rows are
labelled by the roots of height two and whose columns are labelled by the simple roots of an irreducible root system.
Suppose that an entry of `A` is nonzero exactly if the simple root of the column can be subtracted from the root of the
row. Then `A` is surjective, its kernel is one-dimensional, and no coordinate of a nonzero vector in the kernel is zero.

In the simply laced case an example is the multiplication by the hyperplane class from degree `2 ht θ` to degree
`2 ht θ + 2` of the cohomology of the adjoint variety, where `θ` is the highest root. Its matrix has the entries `0` and
`1` in the bases of the cells, which are labelled by the negatives of the simple roots and of the roots of height
two. -/
theorem height_two_mulVec {K : Type*} [Field K] {A : Matrix {i // b.height i = 2} b.support K}
    (hA : ∀ i j, A i j ≠ 0 ↔ P.root i - P.root j ∈ Set.range P.root) :
    Function.Surjective A.mulVec ∧ finrank K (LinearMap.ker A.mulVecLin) = 1 ∧
      ∀ x, A *ᵥ x = 0 → x ≠ 0 → ∀ j, x j ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_height_two_equiv_edgeSet b
  have hG := isTree_diagramGraph_cartanMatrix b
  -- after relabelling the rows, `A` is a weighted incidence matrix of the Dynkin diagram
  have hB (e) (j : b.support) : A.submatrix f.symm id e j ≠ 0 ↔ j ∈ (e : Sym2 b.support) := by
    rw [submatrix_apply, id, hA, ← hf, f.apply_symm_apply]
  have hAB (x : b.support → K) : A.submatrix f.symm id *ᵥ x = (A *ᵥ x) ∘ f.symm := rfl
  have hker (x : b.support → K) : A.submatrix f.symm id *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
    rw [hAB, ← f.symm.surjective.injective_comp_right.eq_iff]
    rfl
  refine ⟨fun y ↦ ?_, ?_, fun x hx hx0 j hj ↦ hx0 ?_⟩
  · obtain ⟨x, hx⟩ := incidence_mulVec_surjective_of_isTree hG hB (y ∘ f.symm)
    exact ⟨x, f.symm.surjective.injective_comp_right hx⟩
  · have h : LinearMap.ker (A.submatrix f.symm id).mulVecLin = LinearMap.ker A.mulVecLin := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, hker]
    rw [← h, finrank_ker_incidence_of_isTree hG hB]
  · exact eq_zero_of_incidence_mulVec_eq_zero hG.connected hB ((hker x).2 hx) hj

/-! ### Types `E₇` and `E₈` -/

/-- For a simply laced type with Coxeter number `h`, the dimension is `2 h - 3`, and the numbers of cells of dimension
`h - 1` and `h` are the rank and the rank minus one. -/
private theorem ncard_of_hasCartanType {t : DynkinType} (h : HasCartanType P b t) (ht : t.Valid)
    (hsl : t.IsSimplyLaced) :
    {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0}.ncard + 3 = 2 * t.coxeterNumber ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w + 1 = t.coxeterNumber}.ncard = t.rank ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w = t.coxeterNumber}.ncard + 1 = t.rank := by
  have hsl' : b.cartanMatrix.IsSimplyLaced := h.isSimplyLaced_iff.2 (.inl hsl)
  have hht := h.height_highestRoot_add_one ht
  refine ⟨?_, ?_, ?_⟩
  · have := ncard_isPos_pairingIn_highestRoot_ne_zero b
    rw [height_flip_eq_height_of_isSimplyLaced hsl'] at this
    omega
  · have := ncard_isMinimalCosetRep_length_eq_height_add_of_isSimplyLaced hsl' 0
    simp only [Nat.cast_zero, zero_add, b.height_eq_one_iff] at this
    rw [← h.card_support, ← Set.ncard_coe_finset]
    refine Eq.trans ?_ this
    congr! 4
    omega
  · have := ncard_isMinimalCosetRep_length_eq_height_add_of_isSimplyLaced hsl' 1
    rw [← h.card_support, ← ncard_height_eq_two_add_one b]
    congr 1
    refine Eq.trans ?_ this
    congr! 4
    omega

/-- **The adjoint variety of type `E₇`.** There are `33` positive roots that are not orthogonal to the highest root. Of
the minimal representatives for the cosets of the stabilizer of the highest root in the Weyl group, `7` have length `17`
and `6` have length `18`. -/
theorem ncard_isMinimalCosetRep_of_hasCartanType_E7 (h : HasCartanType P b .E7) :
    {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0}.ncard = 33 ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w = 17}.ncard = 7 ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w = 18}.ncard = 6 := by
  simpa using ncard_of_hasCartanType h DynkinType.valid_E7 DynkinType.isSimplyLaced_E7

/-- **The adjoint variety of type `E₈`.** There are `57` positive roots that are not orthogonal to the highest root. Of
the minimal representatives for the cosets of the stabilizer of the highest root in the Weyl group, `8` have length `29`
and `7` have length `30`. -/
theorem ncard_isMinimalCosetRep_of_hasCartanType_E8 (h : HasCartanType P b .E8) :
    {i | b.IsPos i ∧ P.pairingIn ℤ i b.highestRoot ≠ 0}.ncard = 57 ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w = 29}.ncard = 8 ∧
    {w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
      (weylCoxeterSystem P b).length w = 30}.ncard = 7 := by
  simpa using ncard_of_hasCartanType h DynkinType.valid_E8 DynkinType.isSimplyLaced_E8

/-- For type `E₇`, a linear map from the functions on the minimal representatives of length `17` to the functions on
those of length `18` has a nonzero kernel. An example is the multiplication by the hyperplane class from degree `34` to
degree `36` of the cohomology of the adjoint variety. -/
theorem ker_ne_bot_of_hasCartanType_E7 (h : HasCartanType P b .E7) {K : Type*} [Field K]
    (f : ({w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
        (weylCoxeterSystem P b).length w = 17} → K) →ₗ[K]
      ({w | (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b (P.root b.highestRoot)) w ∧
        (weylCoxeterSystem P b).length w = 18} → K)) : LinearMap.ker f ≠ ⊥ := by
  obtain ⟨-, h7, h6⟩ := ncard_isMinimalCosetRep_of_hasCartanType_E7 h
  have := (Set.finite_of_ncard_ne_zero (h7.trans_ne (by norm_num))).fintype
  have := (Set.finite_of_ncard_ne_zero (h6.trans_ne (by norm_num))).fintype
  refine LinearMap.ker_ne_bot_of_finrank_lt ?_
  rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, h7, h6]
  norm_num

end Functoriality
