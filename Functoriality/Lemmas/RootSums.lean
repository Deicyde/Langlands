/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import Functoriality.Lemmas.LoopUnipotentCosets
import Functoriality.Lemmas.ExceptionalCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Lattice

/-!
# Sums over the roots of E₈ and the quotients of `N(k⟦X⟧)` by its conjugates

The nodes of the Dynkin diagram of type E₈ are numbered as in `Functoriality.Lemmas.ExceptionalRoots`. For a node `j`
let `N` be the product of the root groups with positive coefficient at `j`, the unipotent radical of a maximal
parabolic subgroup. The nodes `7` and `3` are the ends of the arms of length four and two. The largest coefficient of a
root at these nodes is two. At the node `7` only the highest root `63425432` has it (`coords_eq_two_iff_node7`). At the
node `3` there are fourteen such roots, the conjugates of the highest root under the Levi subgroup; one of them is
`42323210`. Let `β` be a root with coefficient two at `j`.

* For a root `γ` with positive coefficient at `j` the pairing `⟨γ, β^∨⟩` is `0`, `1` or `2`, and it is `2` only for
  `γ = β` (`pairing_mem_Icc`).
* The sums of these pairings over the roots with coefficient one and two at `j` are `56` and `2` for `j = 7`
  (`sum_pairing_node7`), and `32` and `14` for `j = 3` (`sum_pairing_node3`).
* Every coset of `β^∨(X) N(k⟦X⟧) β^∨(X)⁻¹` in `N(k⟦X⟧)` contains exactly one ordered product of root elements
  `x_γ(p_γ)`, the roots `γ` in an order of increasing coefficient at `j`, with polynomials `p_γ` of degree less than
  `⟨γ, β^∨⟩` (`existsUnique_polynomialRootProduct`). So the quotient has dimension `58 = 56 + 2` for `j = 7` and
  `46 = 32 + 14` for `j = 3` (`finrank_entries_node7`, `finrank_entries_node3`), and over a finite field with `q`
  elements the index is `q ^ 58` and `q ^ 46` (`relIndex_loopUnipotent_node7`, `relIndex_loopUnipotent_node3`).
* For the sum of several such coroots, the products of the conjugated representatives of the steps are unique
  representatives (`existsUnique_ofFn_polynomialRootProduct`).

The group is given by any Chevalley datum of type E₈, and `k` is any commutative ring. The results on cosets come from
`Functoriality.Lemmas.LoopUnipotentCosets`. The coordinates `coords` connect TauCeti's enumeration of the roots with
the coordinate vectors used here. The sums are evaluated on a table of the positive roots, which is complete because it
has `120` entries and TauCeti proves that there are `240` roots.

Used for Theorem 40.6.
-/

@[expose] public section

open TauCeti
open scoped LaurentSeries Matrix PowerSeries

namespace Functoriality.E8

/-! ### The roots of E₈ in the numbering of the paper -/

/-- TauCeti's simply connected root datum of type E₈. -/
noncomputable abbrev rootDatum :
    RootDatum (Fin DynkinType.E8.numRoots) (Fin DynkinType.E8.rank → ℤ) (Fin DynkinType.E8.rank → ℤ) :=
  DynkinType.E8.simplyConnectedRootDatum DynkinType.valid_E8

/-- The coordinates in the simple roots, in the numbering of the paper, of the root of E₈ with index `γ` in TauCeti's
enumeration. The type is simply laced, so these are also the coordinates of the coroot in the simple coroots. -/
noncomputable def coords (γ : Fin DynkinType.E8.numRoots) : Fin 8 → ℤ :=
  fun i ↦ rootDatum.coroot γ (toBourbaki i)

/-- The coroots are the entries of TauCeti's table. -/
private theorem coroot_eq (γ : Fin DynkinType.E8.numRoots) : rootDatum.coroot γ = DynkinType.e8Coroot γ := by
  rw [rootDatum, DynkinType.simplyConnectedRootDatum_E8, DynkinType.e8SimplyConnectedRootDatum_coroot]
  rfl

/-- The root is the image of the coroot under the Cartan matrix. -/
private theorem root_eq (γ : Fin DynkinType.E8.numRoots) :
    rootDatum.root γ = CartanMatrix.E 8 *ᵥ rootDatum.coroot γ := by
  rw [coroot_eq, rootDatum, DynkinType.simplyConnectedRootDatum_E8, DynkinType.e8SimplyConnectedRootDatum_root]
  exact DynkinType.e8Root_eq_mulVec γ

/-- The form in the numbering of the paper and the Cartan matrix in Bourbaki's numbering. -/
private theorem form_comp_toBourbaki (v w : Fin 8 → ℤ) :
    form (v ∘ toBourbaki) (w ∘ toBourbaki) = v ⬝ᵥ CartanMatrix.E 8 *ᵥ w := by
  rw [form, cartan_eq_submatrix]
  have h : (CartanMatrix.E 8).submatrix toBourbaki toBourbaki *ᵥ (w ∘ toBourbaki) =
      (CartanMatrix.E 8 *ᵥ w) ∘ toBourbaki :=
    funext fun i ↦ toBourbaki_involutive.bijective.sum_comp fun j ↦ CartanMatrix.E 8 (toBourbaki i) j * w j
  rw [h]
  exact toBourbaki_involutive.bijective.sum_comp fun j ↦ v j * (CartanMatrix.E 8 *ᵥ w) j

/-- The pairing of a root with a coroot is the form of the coordinate vectors. -/
theorem form_coords (γ δ : Fin DynkinType.E8.numRoots) : form (coords γ) (coords δ) = rootDatum.pairing γ δ := by
  have hsymm : ∀ v w : Fin 8 → ℤ, v ⬝ᵥ CartanMatrix.E 8 *ᵥ w = CartanMatrix.E 8 *ᵥ v ⬝ᵥ w := fun v w ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, CartanMatrix.E_isSymm 8]
  refine (form_comp_toBourbaki _ _).trans ((hsymm _ _).trans ?_)
  rw [← RootPairing.root_coroot_eq_pairing, DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply, root_eq]
  rfl

/-- The coordinate vectors are roots. -/
theorem isRoot_coords (γ : Fin DynkinType.E8.numRoots) : IsRoot (coords γ) :=
  (form_coords γ γ).trans (RootPairing.pairing_same _ γ)

/-- A root is determined by its coordinates. -/
theorem coords_injective : Function.Injective coords := fun _ _ h ↦
  rootDatum.coroot.injective (toBourbaki_involutive.surjective.injective_comp_right h)

/-- Every root in the sense of `IsRoot` occurs in the enumeration. -/
theorem exists_coords_eq {v : Fin 8 → ℤ} (hv : IsRoot v) : ∃ γ, coords γ = v := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin 8 → ℤ, w ∘ toBourbaki = v :=
    ⟨v ∘ toBourbaki, funext fun i ↦ congrArg v (toBourbaki_involutive i)⟩
  rw [IsRoot, form_comp_toBourbaki, Matrix.dotProduct_mulVec] at hv
  obtain ⟨γ, hγ⟩ := DynkinType.exists_e8Coroot_eq hv
  exact ⟨γ, congrArg (· ∘ toBourbaki) ((coroot_eq γ).trans hγ)⟩

/-- The coefficient at the node `j`, as an additive function on the weight lattice of E₈. -/
noncomputable def coeffDegree (j : Fin 8) : (Fin DynkinType.E8.rank → ℤ) →+ ℚ :=
  (Int.castAddHom ℚ).comp ((Pi.evalAddMonoidHom (fun _ : Fin 8 ↦ ℤ) (toBourbaki j)).comp
    (Matrix.mulVecLin (CartanMatrix.E 8)⁻¹).toAddMonoidHom)

/-- On a root, `coeffDegree j` is the coordinate at the node `j`. -/
theorem coeffDegree_root (j : Fin 8) (γ : Fin DynkinType.E8.numRoots) :
    coeffDegree j (rootDatum.root γ) = coords γ j := by
  have h : ∀ c : Fin 8 → ℤ, (CartanMatrix.E 8)⁻¹ *ᵥ CartanMatrix.E 8 *ᵥ c = c := fun c ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [CartanMatrix.E₈_det]; exact isUnit_one),
      Matrix.one_mulVec]
  rw [root_eq]
  exact congrArg (Int.cast : ℤ → ℚ) (congrFun (h _) (toBourbaki j))

/-- An enumeration of the roots with positive coefficient at the node `j`, in an order of increasing coefficient, is a
graded list, so the results on cosets of unipotent groups apply to it. -/
theorem isGradedRootList {j : Fin 8} {l : List (Fin DynkinType.E8.numRoots)} (hl : l.Nodup)
    (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ j) (hsorted : l.Pairwise fun γ δ ↦ coords γ j ≤ coords δ j) :
    IsGradedRootList DynkinType.valid_E8 (coeffDegree j) l :=
  .of_forall_mem_iff hl (fun γ ↦ by rw [hmem, coeffDegree_root, Int.cast_pos])
    (hsorted.imp fun h ↦ by rw [coeffDegree_root, coeffDegree_root]; exact_mod_cast h)

/-! ### A table of the positive roots -/

/-- The positive roots of E₈, each written as a number with the coordinates as digits. -/
private def digits : List ℕ := [
  1, 10, 11, 100, 110, 111, 1000, 1100, 1110, 1111, 10000, 100000, 110000, 1000000, 10000000, 10001000, 10001100,
  10001110, 10001111, 10100000, 10101000, 10101100, 10101110, 10101111, 10110000, 10111000, 10111100, 10111110,
  10111111, 11000000, 11001000, 11001100, 11001110, 11001111, 11100000, 11101000, 11101100, 11101110, 11101111,
  11110000, 11111000, 11111100, 11111110, 11111111, 21101000, 21101100, 21101110, 21101111, 21102100, 21102110,
  21102111, 21102210, 21102211, 21102221, 21111000, 21111100, 21111110, 21111111, 21112100, 21112110, 21112111,
  21112210, 21112211, 21112221, 21211000, 21211100, 21211110, 21211111, 21212100, 21212110, 21212111, 21212210,
  21212211, 21212221, 31212100, 31212110, 31212111, 31212210, 31212211, 31212221, 31213210, 31213211, 31213221,
  31213321, 32212100, 32212110, 32212111, 32212210, 32212211, 32212221, 32213210, 32213211, 32213221, 32213321,
  42213210, 42213211, 42213221, 42213321, 42214321, 42313210, 42313211, 42313221, 42313321, 42314321, 42323210,
  42323211, 42323221, 42323321, 42324321, 52314321, 52324321, 52424321, 53314321, 53324321, 53424321, 63424321,
  63425321, 63425421, 63425431, 63425432]

/-- The coordinate vector of an entry of the table. -/
private def decode (n : ℕ) : Fin 8 → ℤ := fun i ↦ (n / 10 ^ (7 - (i : ℕ)) % 10 : ℕ)

/-- The entries of the table are roots. -/
private theorem isRoot_decode : ∀ n ∈ digits, IsRoot (decode n) := by decide +kernel

/-- The entries of the table have at most eight digits. -/
private theorem digits_lt : ∀ n ∈ digits, n < 10 ^ 8 := by decide +kernel

/-- The entries of the table are distinct. -/
private theorem nodup_digits : digits.Nodup := by decide +kernel

/-- An entry is determined by its digits. -/
private theorem decode_injOn {m n : ℕ} (hm : m ∈ digits) (hn : n ∈ digits) (h : decode m = decode n) : m = n := by
  have hm := digits_lt m hm
  have hn := digits_lt n hn
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp only [decode, Nat.cast_inj] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 hm hn
  omega

/-- The coordinates of the entries of the table are nonnegative. -/
private theorem decode_nonneg (n : ℕ) (i : Fin 8) : 0 ≤ decode n i := Int.natCast_nonneg _

/-- The table is complete: a root with a positive coordinate occurs in the table. Indeed the table and its negative
have `240` elements together, as many as there are roots. -/
private theorem exists_decode_eq {v : Fin 8 → ℤ} (hv : IsRoot v) {i : Fin 8} (hi : 0 < v i) :
    ∃ n ∈ digits, decode n = v := by
  classical
  let s : Finset (Fin 8 → ℤ) := digits.toFinset.image decode
  let s' : Finset (Fin 8 → ℤ) := digits.toFinset.image fun n ↦ -decode n
  let r : Finset (Fin 8 → ℤ) := Finset.univ.image coords
  have hcard : digits.toFinset.card = 120 := List.toFinset_card_of_nodup nodup_digits
  have hs : s.card = 120 := by
    rw [Finset.card_image_of_injOn, hcard]
    exact fun m hm n hn h ↦ decode_injOn (List.mem_toFinset.1 hm) (List.mem_toFinset.1 hn) h
  have hs' : s'.card = 120 := by
    rw [Finset.card_image_of_injOn, hcard]
    exact fun m hm n hn h ↦ decode_injOn (List.mem_toFinset.1 hm) (List.mem_toFinset.1 hn) (neg_injective h)
  have hr : r.card = 240 := by
    rw [Finset.card_image_of_injective _ coords_injective, Finset.card_univ]
    exact Fintype.card_fin 240
  -- a vector and its negative cannot both have nonnegative coordinates
  have hdisj : Disjoint s s' := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨n, hn, h⟩ := Finset.mem_image.1 hw'
    have hzero : decode m = 0 := funext fun j ↦ le_antisymm
      (by rw [← h]; exact neg_nonpos.2 (decode_nonneg n j)) (decode_nonneg m j)
    have := isRoot_decode m (List.mem_toFinset.1 hm)
    rw [hzero] at this
    exact absurd this (by decide)
  have hmem : ∀ {w}, IsRoot w → w ∈ r := fun hw ↦ by
    obtain ⟨γ, hγ⟩ := exists_coords_eq hw
    exact Finset.mem_image.2 ⟨γ, Finset.mem_univ _, hγ⟩
  have hsub : s ∪ s' ⊆ r := by
    refine Finset.union_subset (fun w hw ↦ hmem ?_) (fun w hw ↦ hmem ?_)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hw
      exact isRoot_decode m (List.mem_toFinset.1 hm)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hw
      have := isRoot_decode m (List.mem_toFinset.1 hm)
      rwa [IsRoot, form, Matrix.mulVec_neg, neg_dotProduct_neg]
  have heq : s ∪ s' = r := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint hdisj, hs, hs', hr])
  obtain hw | hw := Finset.mem_union.1 (heq ▸ hmem hv)
  · obtain ⟨n, hn, h⟩ := Finset.mem_image.1 hw
    exact ⟨n, List.mem_toFinset.1 hn, h⟩
  · obtain ⟨n, -, h⟩ := Finset.mem_image.1 hw
    rw [← h] at hi
    exact absurd hi (neg_nonpos.2 (decode_nonneg n i)).not_gt

/-- A sum over the roots whose coefficient at a node is a given positive number is a sum over the table. -/
private theorem sum_coords_eq (j : Fin 8) {d : ℤ} (hd : 0 < d) (f : (Fin 8 → ℤ) → ℤ) :
    ∑ γ with coords γ j = d, f (coords γ) = ((digits.filter fun n ↦ decode n j = d).map fun n ↦ f (decode n)).sum := by
  classical
  rw [← List.sum_toFinset _ (nodup_digits.filter _)]
  symm
  have : Nonempty (Fin DynkinType.E8.numRoots) := ⟨(0 : Fin 240)⟩
  choose! g hg using fun (n : ℕ) (hn : n ∈ digits) ↦ exists_coords_eq (isRoot_decode n hn)
  refine Finset.sum_nbij g (fun n hn ↦ ?_) (fun m hm n hn h ↦ ?_) (fun γ hγ ↦ ?_) (fun n hn ↦ ?_)
  · obtain ⟨hn, h⟩ := List.mem_filter.1 (List.mem_toFinset.1 hn)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hg n hn]; exact of_decide_eq_true h⟩
  · have hm := List.mem_of_mem_filter (List.mem_toFinset.1 hm)
    have hn := List.mem_of_mem_filter (List.mem_toFinset.1 hn)
    exact decode_injOn hm hn (by rw [← hg m hm, ← hg n hn, h])
  · have hγ := (Finset.mem_filter.1 hγ).2
    obtain ⟨n, hn, h⟩ := exists_decode_eq (isRoot_coords γ) (i := j) (by omega)
    refine ⟨n, List.mem_toFinset.2 (List.mem_filter.2 ⟨hn, ?_⟩), coords_injective ((hg n hn).trans h)⟩
    rw [h]
    exact decide_eq_true hγ
  · rw [hg n (List.mem_of_mem_filter (List.mem_toFinset.1 hn))]

/-! ### The pairings with a root of maximal coefficient, and their sums -/

/-- The coefficients of the roots at the nodes `7` and `3` are at most two. -/
theorem coords_le_two {j : Fin 8} (hj : j = 7 ∨ j = 3) (γ : Fin DynkinType.E8.numRoots) : coords γ j ≤ 2 := by
  have htable : ∀ n ∈ digits, decode n 7 ≤ 2 ∧ decode n 3 ≤ 2 := by decide +kernel
  by_contra h
  obtain ⟨n, hn, hγ⟩ := exists_decode_eq (isRoot_coords γ) (i := j) (by omega)
  rw [← hγ] at h
  obtain rfl | rfl := hj
  exacts [h (htable n hn).1, h (htable n hn).2]

/-- The highest root is the only root with coefficient two at the node `7`. -/
theorem coords_eq_two_iff_node7 {β : Fin DynkinType.E8.numRoots} : coords β 7 = 2 ↔ coords β = highestRoot := by
  have htable : ∀ n ∈ digits, decode n 7 = 2 → decode n = highestRoot := by decide +kernel
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  obtain ⟨n, hn, hβ⟩ := exists_decode_eq (isRoot_coords β) (i := 7) (by omega)
  rw [← hβ] at h ⊢
  exact htable n hn h

/-- Let `β` be a root with coefficient two at the node `7` or `3`, for example the highest root. For every root `γ`
with positive coefficient at this node, the pairing `⟨γ, β^∨⟩` is `0`, `1` or `2`, and it is `2` only for `γ = β`. -/
theorem pairing_mem_Icc {j : Fin 8} (hj : j = 7 ∨ j = 3) {β γ : Fin DynkinType.E8.numRoots} (hβ : coords β j = 2)
    (hγ : 0 < coords γ j) :
    rootDatum.pairing γ β ∈ Set.Icc 0 2 ∧ (rootDatum.pairing γ β = 2 ↔ γ = β) := by
  have htable : ∀ i ∈ ([7, 3] : List (Fin 8)), ∀ m ∈ digits, decode m i = 2 → ∀ n ∈ digits, 0 < decode n i →
      (0 ≤ form (decode n) (decode m) ∧ form (decode n) (decode m) ≤ 2) ∧
        (form (decode n) (decode m) = 2 ↔ n = m) := by
    decide +kernel
  obtain ⟨m, hm, hβ'⟩ := exists_decode_eq (isRoot_coords β) (i := j) (by omega)
  obtain ⟨n, hn, hγ'⟩ := exists_decode_eq (isRoot_coords γ) hγ
  have h := htable j (by simpa using hj) m hm (by rw [hβ', hβ]) n hn (by rwa [hγ'])
  rw [hβ', hγ', form_coords] at h
  refine ⟨h.1, h.2.trans ⟨fun hmn ↦ coords_injective ?_, fun hγβ ↦ decode_injOn hn hm ?_⟩⟩
  · rw [← hβ', ← hγ', hmn]
  · rw [hβ', hγ', hγβ]

/-- The sum of the pairings over one grade, evaluated on the table. -/
private theorem sum_pairing_eq (j : Fin 8) {β : Fin DynkinType.E8.numRoots} (hβ : coords β j = 2) {d : ℤ} (hd : 0 < d)
    {c : ℤ} (h : ∀ m ∈ digits, decode m j = 2 →
      ((digits.filter fun n ↦ decode n j = d).map fun n ↦ form (decode n) (decode m)).sum = c) :
    ∑ γ with coords γ j = d, rootDatum.pairing γ β = c := by
  obtain ⟨m, hm, hβ'⟩ := exists_decode_eq (isRoot_coords β) (i := j) (by omega)
  simp only [← form_coords, ← hβ']
  rw [sum_coords_eq j hd fun v ↦ form v (decode m)]
  exact h m hm (by rw [hβ', hβ])

/-- **The sums for the node `7`.** For the highest root `β`, the only root with coefficient two at the node `7`, the
pairings `⟨γ, β^∨⟩` have the sum `56` over the roots `γ` with coefficient one at this node, and the sum `2` over those
with coefficient two. -/
theorem sum_pairing_node7 {β : Fin DynkinType.E8.numRoots} (hβ : coords β 7 = 2) :
    ∑ γ with coords γ 7 = 1, rootDatum.pairing γ β = 56 ∧
      ∑ γ with coords γ 7 = 2, rootDatum.pairing γ β = 2 :=
  ⟨sum_pairing_eq 7 hβ one_pos (by decide +kernel), sum_pairing_eq 7 hβ two_pos (by decide +kernel)⟩

/-- **The sums for the node `3`.** For each root `β` with coefficient two at the node `3`, for example the highest root
`63425432` or `42323210`, the pairings `⟨γ, β^∨⟩` have the sum `32` over the roots `γ` with coefficient one at this
node, and the sum `14` over those with coefficient two. -/
theorem sum_pairing_node3 {β : Fin DynkinType.E8.numRoots} (hβ : coords β 3 = 2) :
    ∑ γ with coords γ 3 = 1, rootDatum.pairing γ β = 32 ∧
      ∑ γ with coords γ 3 = 2, rootDatum.pairing γ β = 14 :=
  ⟨sum_pairing_eq 3 hβ one_pos (by decide +kernel), sum_pairing_eq 3 hβ two_pos (by decide +kernel)⟩

/-! ### The quotients of the unipotent loop groups -/

variable {k : Type*} [CommRing k] {D : DynkinType.ChevalleyDatum DynkinType.E8 DynkinType.valid_E8} {j : Fin 8}
  {β : Fin DynkinType.E8.numRoots} {l : List (Fin DynkinType.E8.numRoots)}

/-- The roots with positive coefficient at a node can be listed in an order of increasing coefficient. -/
theorem exists_sorted_list (j : Fin 8) : ∃ l : List (Fin DynkinType.E8.numRoots), l.Nodup ∧
    (∀ γ, γ ∈ l ↔ 0 < coords γ j) ∧ l.Pairwise fun γ δ ↦ coords γ j ≤ coords δ j := by
  classical
  let r : Fin DynkinType.E8.numRoots → Fin DynkinType.E8.numRoots → Prop := fun γ δ ↦ coords γ j ≤ coords δ j
  have : Std.Total r := ⟨fun γ δ ↦ le_total _ _⟩
  have : IsTrans _ r := ⟨fun _ _ _ ↦ le_trans⟩
  refine ⟨(Finset.univ.filter fun γ ↦ 0 < coords γ j).toList.insertionSort r, ?_, fun γ ↦ ?_,
    List.pairwise_insertionSort r _⟩
  · exact (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
  · rw [(List.perm_insertionSort r _).mem_iff, Finset.mem_toList, Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The pairings with `β^∨` are natural numbers on the roots with positive coefficient. -/
private theorem toNat_pairing (hj : j = 7 ∨ j = 3) (hβ : coords β j = 2) {γ : Fin DynkinType.E8.numRoots}
    (hγ : 0 < coords γ j) :
    ((rootDatum.pairing γ β).toNat : ℤ) = rootDatum.root γ ⬝ᵥ rootDatum.coroot β := by
  rw [Int.toNat_of_nonneg (pairing_mem_Icc hj hβ hγ).1.1, ← RootPairing.root_coroot_eq_pairing,
    DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply]

/-- **Representatives for one step.** Let `j` be the node `7` or `3` of E₈, let `N` be the product of the root groups
with positive coefficient at `j`, and let `β` be a root with coefficient two at `j`, for example the highest root. List
the roots of `N` in an order `l` of increasing coefficient at `j`. Then every left coset of `β^∨(X) N(k⟦X⟧) β^∨(X)⁻¹` in
`N(k⟦X⟧)` contains exactly one ordered product `∏ x_γ(p_γ)` with polynomials `p_γ` of degree less than
`⟨γ, β^∨⟩`. -/
theorem existsUnique_polynomialRootProduct (hj : j = 7 ∨ j = 3) (hβ : coords β j = 2) (hl : l.Nodup)
    (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ j) (hsorted : l.Pairwise fun γ δ ↦ coords γ j ≤ coords δ j) {g : D.points k⸨X⸩}
    (hg : g ∈ loopUnipotent D k {γ | 0 < coords γ j} 0) :
    ∃! p : (γ : {γ // γ ∈ l}) → Polynomial.degreeLT k (rootDatum.pairing γ β).toNat,
      (polynomialRootProduct D p)⁻¹ * g ∈ loopUnipotent D k {γ | 0 < coords γ j} (rootDatum.coroot β) := by
  simp only [← hmem] at hg ⊢
  exact Functoriality.existsUnique_polynomialRootProduct (by decide) (isGradedRootList hl hmem hsorted)
    (b := fun γ ↦ (rootDatum.pairing γ β).toNat) (fun γ hγ ↦ toNat_pairing hj hβ ((hmem γ).1 hγ)) hg

/-- **Representatives for several steps.** In the situation of `existsUnique_polynomialRootProduct` let `β 0, β 1, …` be
roots with coefficient two at the node `j`, and put `ν a = ∑_{b < a} (β b)^∨`. Then every left coset of
`ν n (X) N(k⟦X⟧) ν n (X)⁻¹` in `N(k⟦X⟧)` contains exactly one product, over the steps `a < n` in increasing order, of
the conjugates by `ν a (X)` of ordered products `∏ x_γ(p_{a,γ})` with polynomials `p_{a,γ}` of degree less than
`⟨γ, (β a)^∨⟩`. -/
theorem existsUnique_ofFn_polynomialRootProduct (hj : j = 7 ∨ j = 3) (n : ℕ) {β : ℕ → Fin DynkinType.E8.numRoots}
    (hβ : ∀ a < n, coords (β a) j = 2) (hl : l.Nodup) (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ j)
    (hsorted : l.Pairwise fun γ δ ↦ coords γ j ≤ coords δ j) {ν : ℕ → Fin DynkinType.E8.rank → ℤ}
    (hν : ∀ a, ν a = ∑ i ∈ Finset.range a, rootDatum.coroot (β i)) {g : D.points k⸨X⸩}
    (hg : g ∈ loopUnipotent D k {γ | 0 < coords γ j} 0) :
    ∃! p : (a : Fin n) → (γ : {γ // γ ∈ l}) → Polynomial.degreeLT k (rootDatum.pairing γ (β a)).toNat,
      (List.ofFn fun a : Fin n ↦
        cocharacterX D k (ν a) * polynomialRootProduct D (p a) * (cocharacterX D k (ν a))⁻¹).prod⁻¹ * g ∈
          loopUnipotent D k {γ | 0 < coords γ j} (ν n) := by
  have h0 : ν 0 = 0 := by rw [hν, Finset.sum_range_zero]
  simp only [← hmem] at hg ⊢
  refine Functoriality.existsUnique_ofFn_polynomialRootProduct (by decide) (isGradedRootList hl hmem hsorted) n
    (b := fun a γ ↦ (rootDatum.pairing γ (β a)).toNat) (fun a ha γ hγ ↦ ?_) (by rwa [h0])
  rw [toNat_pairing hj (hβ a ha) ((hmem γ).1 hγ), hν, hν, Finset.sum_range_succ, dotProduct_add]

/-- The number of coefficients of the representatives is the sum over the two grades. -/
private theorem sum_toNat_pairing (hj : j = 7 ∨ j = 3) (hβ : coords β j = 2)
    (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ j) :
    ((∑ γ ∈ l.toFinset, (rootDatum.pairing γ β).toNat : ℕ) : ℤ) =
      ∑ γ with coords γ j = 1, rootDatum.pairing γ β + ∑ γ with coords γ j = 2, rootDatum.pairing γ β := by
  classical
  have hunion : l.toFinset = (Finset.univ.filter fun γ ↦ coords γ j = 1) ∪
      (Finset.univ.filter fun γ ↦ coords γ j = 2) := by
    ext γ
    have := coords_le_two hj γ
    simp only [List.mem_toFinset, hmem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [Nat.cast_sum, ← Finset.sum_union (Finset.disjoint_filter.2 fun γ _ h1 h2 ↦ by omega), ← hunion]
  exact Finset.sum_congr rfl fun γ hγ ↦
    Int.toNat_of_nonneg (pairing_mem_Icc hj hβ ((hmem γ).1 (List.mem_toFinset.1 hγ))).1.1

/-- **The dimension for the node `7`.** For the highest root `β` the representatives in
`existsUnique_polynomialRootProduct` depend on `58 = 56 + 2` free coefficients. -/
theorem finrank_entries_node7 [Nontrivial k] (hβ : coords β 7 = 2) (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ 7) :
    Module.finrank k ((γ : {γ // γ ∈ l}) → Polynomial.degreeLT k (rootDatum.pairing γ β).toNat) = 58 := by
  have h := sum_toNat_pairing (.inl rfl) hβ hmem
  rw [(sum_pairing_node7 hβ).1, (sum_pairing_node7 hβ).2] at h
  exact (finrank_pi_degreeLT fun γ ↦ (rootDatum.pairing γ β).toNat).trans (by exact_mod_cast h)

/-- **The dimension for the node `3`.** For each root `β` with coefficient two at the node `3` the representatives in
`existsUnique_polynomialRootProduct` depend on `46 = 32 + 14` free coefficients. -/
theorem finrank_entries_node3 [Nontrivial k] (hβ : coords β 3 = 2) (hmem : ∀ γ, γ ∈ l ↔ 0 < coords γ 3) :
    Module.finrank k ((γ : {γ // γ ∈ l}) → Polynomial.degreeLT k (rootDatum.pairing γ β).toNat) = 46 := by
  have h := sum_toNat_pairing (.inr rfl) hβ hmem
  rw [(sum_pairing_node3 hβ).1, (sum_pairing_node3 hβ).2] at h
  exact (finrank_pi_degreeLT fun γ ↦ (rootDatum.pairing γ β).toNat).trans (by exact_mod_cast h)

/-- The index is a power of the number of elements of `k`, with the sum of the pairings as exponent. -/
private theorem relIndex_eq_pow (D : DynkinType.ChevalleyDatum DynkinType.E8 DynkinType.valid_E8) (k : Type*)
    [CommRing k] (hj : j = 7 ∨ j = 3) (hβ : coords β j = 2) {n : ℕ}
    (hn : ∑ γ with coords γ j = 1, rootDatum.pairing γ β + ∑ γ with coords γ j = 2, rootDatum.pairing γ β = n) :
    (loopUnipotent D k {γ | 0 < coords γ j} (rootDatum.coroot β)).relIndex
      (loopUnipotent D k {γ | 0 < coords γ j} 0) = Nat.card k ^ n := by
  obtain ⟨l, hl, hmem, hsorted⟩ := exists_sorted_list j
  have h : ∑ γ ∈ l.toFinset, (rootDatum.pairing γ β).toNat = n := by
    exact_mod_cast (sum_toNat_pairing hj hβ hmem).trans hn
  simp only [← hmem]
  exact h ▸ Functoriality.relIndex_loopUnipotent (by decide) (isGradedRootList hl hmem hsorted)
    fun γ hγ ↦ toNat_pairing hj hβ ((hmem γ).1 hγ)

/-- **The index for the node `7`.** For the highest root `β`, the index of `β^∨(X) N(k⟦X⟧) β^∨(X)⁻¹` in `N(k⟦X⟧)` is
`q ^ 58` for a finite ring `k` with `q` elements. For infinite `k` it is infinite, and both sides are zero. -/
theorem relIndex_loopUnipotent_node7 (D : DynkinType.ChevalleyDatum DynkinType.E8 DynkinType.valid_E8) (k : Type*)
    [CommRing k] (hβ : coords β 7 = 2) :
    (loopUnipotent D k {γ | 0 < coords γ 7} (rootDatum.coroot β)).relIndex
      (loopUnipotent D k {γ | 0 < coords γ 7} 0) = Nat.card k ^ 58 :=
  relIndex_eq_pow D k (.inl rfl) hβ (by rw [(sum_pairing_node7 hβ).1, (sum_pairing_node7 hβ).2]; rfl)

/-- **The index for the node `3`.** For each root `β` with coefficient two at the node `3`, the index of
`β^∨(X) N(k⟦X⟧) β^∨(X)⁻¹` in `N(k⟦X⟧)` is `q ^ 46` for a finite ring `k` with `q` elements. For infinite `k` it is
infinite, and both sides are zero. -/
theorem relIndex_loopUnipotent_node3 (D : DynkinType.ChevalleyDatum DynkinType.E8 DynkinType.valid_E8) (k : Type*)
    [CommRing k] (hβ : coords β 3 = 2) :
    (loopUnipotent D k {γ | 0 < coords γ 3} (rootDatum.coroot β)).relIndex
      (loopUnipotent D k {γ | 0 < coords γ 3} 0) = Nat.card k ^ 46 :=
  relIndex_eq_pow D k (.inr rfl) hβ (by rw [(sum_pairing_node3 hβ).1, (sum_pairing_node3 hβ).2]; rfl)

end Functoriality.E8
