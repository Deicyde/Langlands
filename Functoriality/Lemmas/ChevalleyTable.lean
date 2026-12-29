/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyRealization
public import Functoriality.Lemmas.ChevalleyStabilizer
public import Functoriality.Lemmas.IntegralSystem
public import Functoriality.Lemmas.RootTable

/-!
# Chevalley algebras with a computable table of structure constants

Let `D` be a root system in simple root coordinates. A `Functoriality.ChevalleyTable D` consists of a table of the roots
(`RootTable D`) and a function `structConst` on pairs of vectors, together with a proof that its values `N(v, w)` are
the structure constants of a Chevalley basis. All data can be evaluated by Lean. `ChevalleyTable.constants` is the
function as a table of Chevalley structure constants in the sense of TauCeti, which includes the Jacobi identity. The
tables of the exceptional types are in `Functoriality/Lemmas/ChevalleyTypeE.lean` and
`Functoriality/Lemmas/ChevalleyTypeFG.lean`.

TauCeti also has a table of structure constants for each Dynkin type,
`TauCeti.DynkinType.simplyConnectedChevalleyConstants`. Its signs are those of a chosen Chevalley system, so Lean cannot
evaluate them. The tables here are given by formulas. For one root pairing, all tables give isomorphic Lie algebras
(`ChevalleyAlgebra.exists_lieEquiv`).

## The Lie algebra

For a table `T` and a commutative ring `R` the Lie algebra is `ChevalleyAlgebra T.constants R`. It is the simply
connected form: its basis `ChevalleyTable.basis` consists of the vectors `h_1, …, h_n` of the simple coroots and the
root vectors `e_v`. In coordinates the brackets are

* `⁅h_i, e_v⁆ = ⟨v, αᵢ^∨⟩ e_v`, and the number `⟨v, αᵢ^∨⟩` is the entry `i` of `v ᵥ* D.cartan`;
* `⁅e_v, e_w⁆ = N(v, w) e_{v + w}` if `v + w` is a root, `⁅e_v, e_{-v}⁆ = h_{v^∨}`, and `⁅e_v, e_w⁆ = 0` in the other
  cases.

The field `nodeSign` compares the signs with the canonical normalization, see
`Functoriality/Lemmas/ChevalleyCanonicalBasis.lean`.

## From subspaces to finite computations

Let `K` be a field. Many subspaces of the span of given root vectors are the solutions of a system of linear equations
with integral coefficients that Lean can compute. Each theorem below says that the dimension of such a subspace is
`finrank K (S.solutions K)`, for an explicit system `S : IntegralSystem _`. If `K` has the characteristic `p`, then this
is the number `S.nullityMod p` by `IntegralSystem.finrank_solutions`, and `decide +kernel` evaluates it.
`IntegralSystem.finrank_solutions_away` covers all characteristics that do not divide a given number. The root vectors
are selected by decidable properties `P` and `Q` of the coordinates of the roots, such as `fun v ↦ v 3 = 1`.

* **Linear forms.** Let `ψ` be a linear form on the Lie algebra that has integral values on the root vectors and is zero
  on the Cartan part. `ChevalleyTable.finrank_rootSpan_inf_orthogonal` is about the `x` in the span of the root vectors
  with the property `P` that satisfy `ψ ⁅y, x⁆ = 0` for all `y` in the span of the root vectors with the property `Q`.
  `ChevalleyTable.finrank_rootSpan_inf_lieAnnihilator` is the version for all `y` in the Lie algebra.
* **Brackets.** Let `z` be a combination of root vectors with integral coefficients.
  `ChevalleyTable.finrank_rootSpan_inf_ker_ad` is about the `x` in the span of the root vectors with the property `P`
  that satisfy `⁅z, x⁆ = 0`.
* **A parameter.** `ChevalleyTable.finrank_rootSpan_inf_orthogonal_add_mul` treats the linear forms `ψ + t ψ'`, and
  `ChevalleyTable.finrank_rootSpan_inf_ker_ad_add_smul` the elements `z + t z'`, for an arbitrary scalar `t` in `K`. The
  two parts must live in two different heights. Then a rescaling reduces each `t ≠ 0` to `t = 1`, so two systems with
  integral coefficients are enough.
* **The form `ξ`**, which is `1` on the simple root vectors and `0` on the other basis vectors. For the subspace `s(ξ)`
  of the positive part `n`, the equations respect the height, and `ChevalleyTable.stabilizerSystem h` is the system in
  the height `h`. The results are `ChevalleyTable.finrank_simpleStabilizer_inf_heightPart` for the part of height `h`,
  `ChevalleyTable.finrank_simpleStabilizer` for the dimension, `ChevalleyTable.toSubmodule_simpleStabilizer_le` for the
  heights that occur, `ChevalleyTable.simpleStabilizer_of_nullityMod` for all of this together if no part has a
  dimension greater than one, and `ChevalleyTable.simpleStabilizer_eq_bot` for all characteristics that do not divide a
  number `N`. These results hold for every choice of the structure constants, not only for those of the table.
* **Other values on the simple root vectors.** `CoordinateRootSystem.positivePart_inf_lieAnnihilator_of_ne_zero` carries
  such a result over from `ξ` to the linear forms with other nonzero values on the simple root vectors.
-/

@[expose] public section

open Function Matrix Module Set TauCeti

namespace Functoriality

/-- A **Chevalley table** of a root system in simple root coordinates: a table of the roots, and structure constants of
a Chevalley basis that Lean can compute. The last three fields say which signs the brackets with the simple root vectors
have; their absolute values are determined by the root system. -/
structure ChevalleyTable {n : ℕ} (D : CoordinateRootSystem n) extends RootTable D where
  /-- The structure constant `N(v, w)`, as a function of the coordinates of the two roots. -/
  structConst : (Fin n → ℤ) → (Fin n → ℤ) → ℤ
  /-- The structure constants belong to a Chevalley basis. -/
  exists_constants : ∃ c : D.rootPairing.ChevalleyConstants, c.structConst = fun v w ↦ structConst v.1 w.1
  /-- The signs of the nodes in the comparison with the canonical normalization. -/
  nodeSign : Fin n → ℤˣ
  /-- The structure constant of a simple root `αᵢ` and a positive root has the sign of the node `i`. -/
  structConst_single_pos : ∀ v ∈ toRootTable.positiveRoots, ∀ i, isRoot (Pi.single i 1 + v) = true →
    0 < (nodeSign i : ℤ) * structConst (Pi.single i 1) v
  /-- The structure constant of the opposite of a simple root `αᵢ` and a positive root has the sign of the node `i`. -/
  structConst_neg_single_pos : ∀ v ∈ toRootTable.positiveRoots, ∀ i, isRoot (-Pi.single i 1 + v) = true →
    0 < (nodeSign i : ℤ) * structConst (-Pi.single i 1) v

namespace ChevalleyTable

variable {n : ℕ} {D : CoordinateRootSystem n} (T : ChevalleyTable D)

/-! ### The structure constants -/

/-- **The structure constants of a Chevalley table**, as Chevalley structure constants for the root pairing. -/
def constants : D.rootPairing.ChevalleyConstants :=
  chevalleyConstantsOfExists (fun v w ↦ T.structConst v.1 w.1) T.exists_constants

/-- The structure constants in terms of the coordinates of the roots. -/
theorem constants_structConst (v w : D.Root) : T.constants.structConst v w = T.structConst v.1 w.1 :=
  rfl

/-- The structure constants are antisymmetric. -/
theorem structConst_swap (v w : D.Root) : T.structConst w.1 v.1 = -T.structConst v.1 w.1 := by
  rw [← T.constants_structConst, ← T.constants_structConst, T.constants.structConst_swap]

/-- The structure constants change the sign under the passage to the opposite roots. -/
theorem structConst_neg_neg (v w : D.Root) : T.structConst (-v.1) (-w.1) = -T.structConst v.1 w.1 := by
  rw [← T.constants_structConst, ← T.constants.structConst_reflectionPerm, T.constants_structConst,
    D.coe_reflectionPerm_self, D.coe_reflectionPerm_self]

/-- **The absolute values of the structure constants**: if `v + w` is a root, then `N(v, w) = ±(q + 1)`, where `q` is
the largest integer for which `w - q v` is a root. -/
theorem natAbs_structConst {v w : D.Root} (h : D.IsRoot (v.1 + w.1)) :
    (T.structConst v.1 w.1).natAbs = D.rootPairing.chainBotCoeff v w + 1 := by
  rw [← T.constants_structConst]
  exact T.constants.natAbs_structConst (k := ⟨_, h⟩) (D.root_eq_add_iff.mpr rfl)

/-! ### The Lie algebra in coordinates -/

section Brackets

variable (R : Type*) [CommRing R]

/-- **The Chevalley basis** of the Lie algebra over `R`: the vectors `h_1, …, h_n` of the simple coroots, and the root
vectors `e_v`. -/
noncomputable def basis : Basis (Fin n ⊕ D.Root) R (ChevalleyAlgebra T.constants R) :=
  ChevalleyAlgebra.basis T.constants R (Pi.basisFun ℤ (Fin n))

/-- The first basis vectors are the vectors `h_i` of the simple coroots. -/
@[simp]
theorem basis_inl (i : Fin n) :
    T.basis R (Sum.inl i) = ChevalleyAlgebra.cartanVector T.constants R (Pi.single i 1) := by
  simp [basis]

/-- The other basis vectors are the root vectors. -/
@[simp]
theorem basis_inr (v : D.Root) : T.basis R (Sum.inr v) = ChevalleyAlgebra.rootVector T.constants R v := by
  simp [basis]

/-- `⁅h_i, e_v⁆ = ⟨v, αᵢ^∨⟩ e_v`. -/
theorem cartanVector_single_lie_rootVector (i : Fin n) (v : D.Root) :
    ⁅ChevalleyAlgebra.cartanVector T.constants R (Pi.single i 1), ChevalleyAlgebra.rootVector T.constants R v⁆ =
      ((v.1 ᵥ* D.cartan) i : R) • ChevalleyAlgebra.rootVector T.constants R v := by
  simp

/-- `⁅e_v, e_w⁆ = N(v, w) e_u` for roots with `u = v + w`. -/
theorem rootVector_lie_rootVector {u v w : D.Root} (h : u.1 = v.1 + w.1) :
    ⁅ChevalleyAlgebra.rootVector T.constants R v, ChevalleyAlgebra.rootVector T.constants R w⁆ =
      (T.structConst v.1 w.1 : R) • ChevalleyAlgebra.rootVector T.constants R u := by
  rw [ChevalleyAlgebra.rootVector_lie_rootVector_of_root_eq_add _ _ (D.root_eq_add_iff.mpr h), T.constants_structConst]

/-- `⁅e_v, e_{-v}⁆` is the vector of the coroot of `v`. -/
theorem rootVector_lie_rootVector_of_add_eq_zero {v w : D.Root} (h : v.1 + w.1 = 0) :
    ⁅ChevalleyAlgebra.rootVector T.constants R v, ChevalleyAlgebra.rootVector T.constants R w⁆ =
      ChevalleyAlgebra.cartanVector T.constants R (D.coroot v.1) :=
  ChevalleyAlgebra.rootVector_lie_rootVector_of_add_eq_zero _ _ (D.root_add_eq_zero_iff.mpr h)

/-- `⁅e_v, e_w⁆ = 0` if `v + w` is neither a root nor zero. -/
theorem rootVector_lie_rootVector_of_not_isRoot {v w : D.Root} (h : ¬ D.IsRoot (v.1 + w.1)) (h0 : v.1 + w.1 ≠ 0) :
    ⁅ChevalleyAlgebra.rootVector T.constants R v, ChevalleyAlgebra.rootVector T.constants R w⁆ = 0 :=
  ChevalleyAlgebra.rootVector_lie_rootVector_of_notMem_of_add_ne_zero _ _ (mt D.root_add_mem_range_iff.mp h)
    (mt D.root_add_eq_zero_iff.mp h0)

end Brackets

/-! ### Linear systems for subspaces -/

section Systems

open ChevalleyAlgebra

variable {K : Type*} [Field K]

/-- The roots of a list. -/
private def rootOfList {V : List (Fin n → ℤ)} (hV : ∀ v ∈ V, D.IsRoot v) (j : Fin V.length) : D.Root :=
  ⟨V.get j, hV _ (List.get_mem V j)⟩

/-- A subspace of a span of root vectors, as a linear system. Let `V` be a list of roots without repetitions, and let
`U` be a subspace. The combinations of the root vectors of `V` that lie in `U` are the solutions of a system `S`. -/
private theorem finrank_rootSpan_inf (c : D.rootPairing.ChevalleyConstants) {V : List (Fin n → ℤ)}
    (hV : ∀ v ∈ V, D.IsRoot v) (hV' : V.Nodup) {S : IntegralSystem V.length} {U : Submodule K (ChevalleyAlgebra c K)}
    (hU : ∀ x : Fin V.length → K, ∑ j, x j • rootVector c K (rootOfList hV j) ∈ U ↔ x ∈ S.solutions K) :
    finrank K ↥(rootSpan c K {v | v.1 ∈ V} ⊓ U) = finrank K (S.solutions K) := by
  have hinj : Injective (rootOfList hV) := fun _ _ h ↦
    List.nodup_iff_injective_get.mp hV' (congrArg Subtype.val h)
  have hrange : {v : D.Root | v.1 ∈ V} = range (rootOfList hV) := by
    ext v
    simp only [mem_ofPred_eq, mem_range, rootOfList, Subtype.ext_iff]
    exact List.mem_iff_get
  rw [rootSpan, hrange, ← range_comp]
  exact IntegralSystem.finrank_span_inf ((linearIndependent_rootVector c K).comp _ hinj) U hU

/-- The entries of the list `T.roots.filter P` are roots. -/
private theorem isRoot_of_mem_filter (P : (Fin n → ℤ) → Prop) [DecidablePred P] : ∀ v ∈ T.roots.filter P, D.IsRoot v :=
  fun _ hv ↦ T.mem_roots_iff.mp (List.mem_of_mem_filter hv)

/-- The version of `finrank_rootSpan_inf` for the roots with the property `P`. -/
private theorem finrank_rootSpan_inf_filter {c : D.rootPairing.ChevalleyConstants} (P : (Fin n → ℤ) → Prop)
    [DecidablePred P] {S : IntegralSystem (T.roots.filter P).length} {U : Submodule K (ChevalleyAlgebra c K)}
    (hU : ∀ x : Fin (T.roots.filter P).length → K,
      ∑ j, x j • rootVector c K (rootOfList (T.isRoot_of_mem_filter P) j) ∈ U ↔ x ∈ S.solutions K) :
    finrank K ↥(rootSpan c K {v | P v.1} ⊓ U) = finrank K (S.solutions K) := by
  have h : {v : D.Root | P v.1} = {v | v.1 ∈ T.roots.filter P} := by
    ext v
    simp [T.mem_roots_iff.mpr v.2]
  rw [h]
  exact finrank_rootSpan_inf c _ (T.nodup_roots.filter _) hU

/-- The value of a linear form with integral values `f v` at the root vectors `e_v`. -/
private theorem map_sum_rootVector {c : D.rootPairing.ChevalleyConstants} {V : List (Fin n → ℤ)}
    (hV : ∀ v ∈ V, D.IsRoot v) (Λ : Dual K (ChevalleyAlgebra c K)) {f : (Fin n → ℤ) → ℤ}
    (hΛ : ∀ v : D.Root, Λ (rootVector c K v) = f v.1) (x : Fin V.length → K) :
    Λ (∑ j, x j • rootVector c K (rootOfList hV j)) = ∑ j, (f (V.get j) : K) * x j := by
  simp [hΛ, mul_comm, rootOfList]

/-- The value of the linear form with the values `ψ` on the bracket `⁅e_w, e_v⁆`. The test in front saves time, because
the sum of two roots is rarely a root at which `ψ` is not zero. -/
def bracketValue (ψ : (Fin n → ℤ) → ℤ) (w v : Fin n → ℤ) : ℤ :=
  if ψ (w + v) = 0 then 0 else T.structConst w v * ψ (w + v)

/-- The number `bracketValue` is the value of the linear form on the bracket. -/
private theorem rootForm_rootVector_lie_rootVector (ψ : (Fin n → ℤ) → ℤ) (w v : D.Root) :
    rootForm T.constants K (fun u ↦ (ψ u.1 : K)) ⁅rootVector T.constants K w, rootVector T.constants K v⁆ =
      T.bracketValue ψ w.1 v.1 := by
  have h : T.bracketValue ψ w.1 v.1 = T.structConst w.1 v.1 * ψ (w.1 + v.1) := by
    rw [bracketValue]
    split_ifs with h
    exacts [by rw [h, mul_zero], rfl]
  rw [h, Int.cast_mul]
  by_cases hr : D.IsRoot (w.1 + v.1)
  · rw [T.rootVector_lie_rootVector K (u := ⟨_, hr⟩) rfl, map_smul, rootForm_rootVector, smul_eq_mul]
  · rw [← T.constants_structConst, T.constants.structConst_eq_zero_of_notMem_range _ _
      (mt D.root_add_mem_range_iff.mp hr), Int.cast_zero, zero_mul]
    by_cases h0 : w.1 + v.1 = 0
    · rw [T.rootVector_lie_rootVector_of_add_eq_zero K h0, rootForm_cartanVector]
    · rw [T.rootVector_lie_rootVector_of_not_isRoot K hr h0, map_zero]

/-! #### Linear forms -/

/-- The linear system for the combinations `x` of the root vectors `e_v` of the roots with `P v` that satisfy
`ψ ⁅e_w, x⁆ = 0` for all roots `w` with `Q w`. Here `ψ` is the linear form that is given by its values on the root
vectors, and is zero on the Cartan part. -/
def orthogonalSystem (ψ : (Fin n → ℤ) → ℤ) (P Q : (Fin n → ℤ) → Prop) [DecidablePred P] [DecidablePred Q] :
    IntegralSystem (T.roots.filter P).length :=
  .ofLists (T.roots.filter P) (T.roots.filter Q) (T.bracketValue ψ)

/-- **Two spans of root vectors that are paired by a linear form.** Let `ψ` be a linear form that has integral values on
the root vectors and vanishes on the Cartan part. The space of the `x` in the span of the root vectors with the property
`P` with `ψ ⁅y, x⁆ = 0`, for all `y` in the span of the root vectors with the property `Q`, has the dimension of the
space of solutions of `orthogonalSystem`. -/
theorem finrank_rootSpan_inf_orthogonal (ψ : (Fin n → ℤ) → ℤ) (P Q : (Fin n → ℤ) → Prop) [DecidablePred P]
    [DecidablePred Q] : finrank K ↥(rootSpan T.constants K {v | P v.1} ⊓
      (rootForm T.constants K fun v ↦ (ψ v.1 : K)).kirillovForm.orthogonal (rootSpan T.constants K {w | Q w.1})) =
        finrank K ((T.orthogonalSystem ψ P Q).solutions K) := by
  refine T.finrank_rootSpan_inf_filter P fun x ↦ ?_
  have key (w : D.Root) := map_sum_rootVector (T.isRoot_of_mem_filter P)
    (Dual.kirillovForm (rootForm T.constants K fun v ↦ (ψ v.1 : K)) (rootVector T.constants K w))
    (fun v ↦ (Dual.kirillovForm_apply _ _ _).trans (T.rootForm_rootVector_lie_rootVector ψ w v)) x
  simp only [Dual.kirillovForm_apply] at key
  simp only [mem_orthogonal_rootSpan_iff, orthogonalSystem, IntegralSystem.mem_solutions_ofLists, key, mem_ofPred_eq,
    List.mem_filter, decide_eq_true_eq, and_imp]
  exact T.forall_root (p := fun w ↦ Q w → ∑ j, (T.bracketValue ψ w ((T.roots.filter P).get j) : K) * x j = 0)

/-- The equations for the stabilizer of a linear form, for a combination of the root vectors of a list. -/
private theorem sum_rootVector_mem_lieAnnihilator_iff (ψ : (Fin n → ℤ) → ℤ) {V : List (Fin n → ℤ)}
    (hV : ∀ v ∈ V, D.IsRoot v) (x : Fin V.length → K) :
    ∑ j, x j • rootVector T.constants K (rootOfList hV j) ∈
        lieAnnihilator K _ (rootForm T.constants K fun v ↦ (ψ v.1 : K)) ↔
      (∀ k, ∑ j, (((V.get j ᵥ* D.cartan) k * ψ (V.get j) : ℤ) : K) * x j = 0) ∧
        ∀ w : D.Root, ∑ j, (T.bracketValue ψ w.1 (V.get j) : K) * x j = 0 := by
  set z := ∑ j, x j • rootVector T.constants K (rootOfList hV j)
  set B := (rootForm T.constants K fun v ↦ (ψ v.1 : K)).kirillovForm
  have h1 (k) : B (T.basis K (Sum.inl k)) z = ∑ j, (((V.get j ᵥ* D.cartan) k * ψ (V.get j) : ℤ) : K) * x j :=
    map_sum_rootVector hV _ (f := fun v ↦ (v ᵥ* D.cartan) k * ψ v) (fun v ↦ by simp [B]) x
  have h2 (w) : B (T.basis K (Sum.inr w)) z = ∑ j, (T.bracketValue ψ w.1 (V.get j) : K) * x j :=
    map_sum_rootVector hV _ (fun v ↦ by simpa [B] using T.rootForm_rootVector_lie_rootVector ψ w v) x
  have h3 : z ∈ lieAnnihilator K _ (rootForm T.constants K fun v ↦ (ψ v.1 : K)) ↔ LinearMap.flip B z = 0 := by
    rw [mem_lieAnnihilator_dual_iff, LinearMap.ext_iff]
    refine forall_congr' fun y ↦ ?_
    rw [← lie_skew, map_neg, neg_eq_zero, LinearMap.flip_apply, Dual.kirillovForm_apply, LinearMap.zero_apply]
  rw [h3]
  simp only [← h1, ← h2]
  refine ⟨fun h ↦ ⟨fun k ↦ LinearMap.congr_fun h _, fun w ↦ LinearMap.congr_fun h _⟩, fun h ↦ (T.basis K).ext ?_⟩
  exact Sum.rec h.1 h.2

/-- The linear system for the combinations of the root vectors `e_v` of the roots with `P v` that stabilize the linear
form `ψ`. The equations are `ψ ⁅h_k, x⁆ = 0` for the simple coroots, and `ψ ⁅e_w, x⁆ = 0` for all roots `w`. -/
def annihilatorSystem (ψ : (Fin n → ℤ) → ℤ) (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    IntegralSystem (T.roots.filter P).length :=
  .ofLists (T.roots.filter P) (List.finRange n) (fun k v ↦ (v ᵥ* D.cartan) k * ψ v) ++
    .ofLists (T.roots.filter P) T.roots (T.bracketValue ψ)

/-- **The stabilizer of a linear form in a span of root vectors.** Let `ψ` be a linear form that has integral values on
the root vectors and vanishes on the Cartan part. The space of the `x` in the span of the root vectors with the property
`P` with `ψ ⁅y, x⁆ = 0`, for all `y` in the Lie algebra, has the dimension of the space of solutions of
`annihilatorSystem`. -/
theorem finrank_rootSpan_inf_lieAnnihilator (ψ : (Fin n → ℤ) → ℤ) (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    finrank K ↥(rootSpan T.constants K {v | P v.1} ⊓
      (lieAnnihilator K _ (rootForm T.constants K fun v ↦ (ψ v.1 : K))).toSubmodule) =
        finrank K ((T.annihilatorSystem ψ P).solutions K) := by
  refine T.finrank_rootSpan_inf_filter P fun x ↦ ?_
  rw [LieSubalgebra.mem_toSubmodule, T.sum_rootVector_mem_lieAnnihilator_iff, annihilatorSystem,
    IntegralSystem.mem_solutions_append, IntegralSystem.mem_solutions_ofLists, IntegralSystem.mem_solutions_ofLists]
  simp only [List.mem_finRange, true_imp_iff]
  exact and_congr_right'
    (T.forall_root (p := fun w ↦ ∑ j, (T.bracketValue ψ w ((T.roots.filter P).get j) : K) * x j = 0))

/-- **Linear forms with a parameter.** Let `ψ` and `ψ'` be functions that are zero on the roots of height different
from `k` and from `k'`, respectively, with `k ≠ k'`. For the linear form with the values `ψ + t ψ'`, two systems with
integral coefficients cover all scalars `t`: the system of `ψ` for `t = 0`, and the system of `ψ + ψ'` for `t ≠ 0`. -/
theorem finrank_rootSpan_inf_orthogonal_add_mul {ψ ψ' : (Fin n → ℤ) → ℤ} {k k' : ℤ} (hk : k ≠ k')
    (hψ : ∀ v ∈ T.roots, ψ v ≠ 0 → ∑ i, v i = k) (hψ' : ∀ v ∈ T.roots, ψ' v ≠ 0 → ∑ i, v i = k') (t : K)
    [Decidable (t = 0)] (P Q : (Fin n → ℤ) → Prop) [DecidablePred P] [DecidablePred Q] :
    finrank K ↥(rootSpan T.constants K {v | P v.1} ⊓
      (rootForm T.constants K fun v ↦ (ψ v.1 : K) + t * ψ' v.1).kirillovForm.orthogonal
        (rootSpan T.constants K {w | Q w.1})) =
      if t = 0 then finrank K ((T.orthogonalSystem ψ P Q).solutions K)
        else finrank K ((T.orthogonalSystem (ψ + ψ') P Q).solutions K) := by
  split_ifs with ht
  · rw [← T.finrank_rootSpan_inf_orthogonal, show (fun v : D.Root ↦ (ψ v.1 : K) + t * ψ' v.1) = fun v ↦ (ψ v.1 : K) from
      funext fun v ↦ by rw [ht, zero_mul, add_zero]]
  have h {φ : (Fin n → ℤ) → ℤ} {l : ℤ} (hφ : ∀ v ∈ T.roots, φ v ≠ 0 → ∑ i, v i = l) (v : D.Root)
      (hv : D.base.height v ≠ l) : (φ v.1 : K) = 0 := by
    rw [D.height_base] at hv
    rw [not_not.mp (mt (hφ v.1 (T.mem_roots_iff.mpr v.2)) hv), Int.cast_zero]
  refine (ChevalleyAlgebra.finrank_rootSpan_inf_orthogonal_add_smul (b := D.base) hk (Units.mk0 t ht) (h hψ) (h hψ')
    _ _).trans ?_
  rw [← T.finrank_rootSpan_inf_orthogonal, show (fun v : D.Root ↦ ((ψ + ψ') v.1 : K)) =
    (fun v ↦ (ψ v.1 : K)) + fun v ↦ (ψ' v.1 : K) from funext fun v ↦ Int.cast_add _ _]

/-! #### Brackets -/

/-- The linear system for the combinations `x` of the root vectors `e_v` of the roots with `P v` that satisfy
`⁅z, x⁆ = 0`, where `z` is the sum of the vectors `a i • e_{U i}`. The first equations are about the component of the
bracket in the Cartan part. The others are about its coefficients at the root vectors `e_w` for which some `w - U i` has
the property `P`; the other coefficients are zero. -/
def adSystem {κ : Type*} [Fintype κ] (a : κ → ℤ) (U : κ → Fin n → ℤ) (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    IntegralSystem (T.roots.filter P).length :=
  .ofLists (T.roots.filter P) (List.finRange n) (fun k v ↦ ∑ i, if U i + v = 0 then a i * D.coroot (U i) k else 0) ++
    .ofLists (T.roots.filter P) (T.roots.filter fun w ↦ ∃ i, P (w - U i)) fun w v ↦
      ∑ i, if U i + v = w then a i * T.structConst (U i) v else 0

/-- The coefficient of `h_k` in an element. -/
private noncomputable def simpleCorootCoeff (c : D.rootPairing.ChevalleyConstants) (k : Fin n) :
    Dual K (ChevalleyAlgebra c K) :=
  LinearMap.proj k ∘ₗ (TensorProduct.piScalarRight ℤ K K (Fin n)).toLinearMap ∘ₗ cartanCoeff c K

/-- An element is zero if and only if its coefficients are zero. -/
private theorem eq_zero_iff_coeff {c : D.rootPairing.ChevalleyConstants} {y : ChevalleyAlgebra c K} :
    y = 0 ↔ (∀ k, simpleCorootCoeff c k y = 0) ∧ ∀ w, rootCoeff c K w y = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ext_coeff ?_ fun w ↦ (h.2 w).trans (map_zero _).symm⟩
  exact (TensorProduct.piScalarRight ℤ K K (Fin n)).injective ((funext h.1).trans (by rw [map_zero, map_zero]; rfl))

variable {κ : Type*} [Fintype κ]

/-- The coefficient of `h_k` in the bracket of a combination of root vectors with a root vector. -/
private theorem simpleCorootCoeff_sum_lie (a : κ → ℤ) (U : κ → D.Root) (v : D.Root) (k : Fin n) :
    simpleCorootCoeff T.constants k ⁅∑ i, (a i : K) • rootVector T.constants K (U i), rootVector T.constants K v⁆ =
      ((∑ i, if (U i).1 + v.1 = 0 then a i * D.coroot (U i).1 k else 0 : ℤ) : K) := by
  classical
  rw [sum_lie, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_lie, map_smul, simpleCorootCoeff, LinearMap.comp_apply, LinearMap.comp_apply,
    cartanCoeff_rootVector_lie_rootVector]
  by_cases h : (U i).1 + v.1 = 0
  · rw [ite_eq_left (D.root_add_eq_zero_iff.mpr h), ite_eq_left h]
    simp
  · rw [ite_eq_right (mt D.root_add_eq_zero_iff.mp h), ite_eq_right h]
    simp

/-- The coefficient of `e_w` in the bracket of a combination of root vectors with a root vector. -/
private theorem rootCoeff_sum_lie (a : κ → ℤ) (U : κ → D.Root) (v w : D.Root) :
    rootCoeff T.constants K w ⁅∑ i, (a i : K) • rootVector T.constants K (U i), rootVector T.constants K v⁆ =
      ((∑ i, if (U i).1 + v.1 = w.1 then a i * T.structConst (U i).1 v.1 else 0 : ℤ) : K) := by
  classical
  rw [sum_lie, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_lie, map_smul, rootCoeff_rootVector_lie_rootVector, T.constants_structConst]
  by_cases h : (U i).1 + v.1 = w.1
  · rw [ite_eq_left (D.root_eq_add_iff.mpr h.symm), ite_eq_left h, smul_eq_mul, Int.cast_mul]
  · rw [ite_eq_right fun h' ↦ h (D.root_eq_add_iff.mp h').symm, ite_eq_right h, smul_zero, Int.cast_zero]

/-- **The kernel of a bracket on a span of root vectors.** Let `z` be a combination of root vectors with the integral
coefficients `a i`. The space of the `x` in the span of the root vectors with the property `P` with `⁅z, x⁆ = 0` has the
dimension of the space of solutions of `adSystem`. -/
theorem finrank_rootSpan_inf_ker_ad (a : κ → ℤ) (U : κ → D.Root) (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    finrank K ↥(rootSpan T.constants K {v | P v.1} ⊓
      LinearMap.ker (LieAlgebra.ad K _ (∑ i, (a i : K) • rootVector T.constants K (U i)))) =
        finrank K ((T.adSystem a (fun i ↦ (U i).1) P).solutions K) := by
  refine T.finrank_rootSpan_inf_filter P fun x ↦ ?_
  have h1 (k) := map_sum_rootVector (T.isRoot_of_mem_filter P) (simpleCorootCoeff T.constants k ∘ₗ LieAlgebra.ad K _ _)
    (f := fun v ↦ ∑ i, if (U i).1 + v = 0 then a i * D.coroot (U i).1 k else 0)
    (T.simpleCorootCoeff_sum_lie (K := K) a U · k) x
  have h2 (w : D.Root) := map_sum_rootVector (T.isRoot_of_mem_filter P)
    (rootCoeff T.constants K w ∘ₗ LieAlgebra.ad K _ _)
    (f := fun v ↦ ∑ i, if (U i).1 + v = w.1 then a i * T.structConst (U i).1 v else 0)
    (T.rootCoeff_sum_lie (K := K) a U · w) x
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.mem_ker, eq_zero_iff_coeff, h1, h2, adSystem, IntegralSystem.mem_solutions_append,
    IntegralSystem.mem_solutions_ofLists]
  refine and_congr (by simp) ⟨fun h w hw ↦ h ⟨w, T.isRoot_of_mem_filter _ w hw⟩, fun h w ↦ ?_⟩
  by_cases hw : ∃ i, P (w.1 - (U i).1)
  · exact h w.1 (List.mem_filter.mpr ⟨T.mem_roots_iff.mpr w.2, decide_eq_true hw⟩)
  · -- The other coefficients of the bracket are zero.
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h' ↦ hw ⟨i, ?_⟩, Int.cast_zero, zero_mul]
    rw [← h', add_sub_cancel_left]
    exact of_decide_eq_true (List.mem_filter.mp (List.get_mem _ j)).2

/-- **Brackets with a parameter.** Let `z` and `z'` be combinations of root vectors of the height `k` and of the height
`k'`, respectively, with integral coefficients and with `k ≠ k'`. For the kernel of the bracket with `z + t z'`, two
systems with integral coefficients cover all scalars `t`: the system of `z` for `t = 0`, and the system of `z + z'` for
`t ≠ 0`. -/
theorem finrank_rootSpan_inf_ker_ad_add_smul {κ' : Type*} [Fintype κ'] (a : κ → ℤ) {U : κ → D.Root} (a' : κ' → ℤ)
    {U' : κ' → D.Root} {k k' : ℤ} (hk : k ≠ k') (hU : ∀ i, ∑ j, (U i).1 j = k) (hU' : ∀ i, ∑ j, (U' i).1 j = k') (t : K)
    [Decidable (t = 0)] (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    finrank K ↥(rootSpan T.constants K {v | P v.1} ⊓ LinearMap.ker (LieAlgebra.ad K _
      (∑ i, (a i : K) • rootVector T.constants K (U i) + t • ∑ i, (a' i : K) • rootVector T.constants K (U' i)))) =
      if t = 0 then finrank K ((T.adSystem a (fun i ↦ (U i).1) P).solutions K)
        else finrank K ((T.adSystem (Sum.elim a a') (fun i ↦ (Sum.elim U U' i).1) P).solutions K) := by
  split_ifs with ht
  · rw [ht, zero_smul, add_zero, T.finrank_rootSpan_inf_ker_ad]
  have h {l : ℤ} {w : D.Root} (hw : ∑ j, w.1 j = l) : rootVector T.constants K w ∈ heightPart T.constants K D.base l :=
    (D.height_base _).trans hw ▸ rootVector_mem_heightPart T.constants K D.base w
  refine (ChevalleyAlgebra.finrank_rootSpan_inf_ker_ad_add_smul hk (Units.mk0 t ht)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h (hU i)))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h (hU' i))) _).trans ?_
  have hadd : ∑ i, ((Sum.elim a a' i : ℤ) : K) • rootVector T.constants K (Sum.elim U U' i) =
      ∑ i, (a i : K) • rootVector T.constants K (U i) + ∑ i, (a' i : K) • rootVector T.constants K (U' i) :=
    Fintype.sum_sum_type _
  rw [← T.finrank_rootSpan_inf_ker_ad, hadd]

/-! #### The stabilizer of the form `ξ` -/

/-- The linear system for the part of height `h` of the stabilizer `s(ξ)`. For `h = 1` the equations come from the
vectors `h_k`, and for `h > 1` from the root vectors of height `1 - h`. -/
def stabilizerSystem (h : ℕ) : IntegralSystem (T.level h).length :=
  if h = 1 then .ofLists (T.level h) (List.finRange n) fun k v ↦ (v ᵥ* D.cartan) k
  else .ofLists (T.level h) (T.level (h - 1)) fun w v ↦ T.structConst (-w) v

/-- The simple roots are the roots of height one, so `ξ` is the form with the value `1` at the height one. -/
private theorem simpleForm_eq (c : D.rootPairing.ChevalleyConstants) :
    simpleForm c K D.base = rootForm c K fun v ↦ ((if ∑ i, v.1 i = 1 then 1 else 0 : ℤ) : K) := by
  refine linearMap_ext (fun y ↦ by simp) fun v ↦ ?_
  have h : v ∈ D.base.support ↔ ∑ i, v.1 i = 1 := by
    rw [D.mem_support_base_iff, ← and_iff_right (a := D.IsRoot v.1) (b := ∑ i, v.1 i = 1) v.2,
      D.isRoot_and_sum_eq_one_iff]
    simp only [Subtype.ext_iff, D.coe_simpleRoot]
  by_cases hv : ∑ i, v.1 i = 1
  · simp [simpleForm_rootVector_of_mem _ _ _ (h.mpr hv), hv]
  · simp [simpleForm_rootVector_of_notMem _ _ _ (mt h.mp hv), hv]

/-- The part of positive height `h` is the span of the root vectors of the list `level h`. -/
private theorem heightPart_eq_rootSpan_level (c : D.rootPairing.ChevalleyConstants) {h : ℕ} (hh : h ≠ 0) :
    heightPart c K D.base h = rootSpan c K {v | v.1 ∈ T.level h} := by
  rw [heightPart_eq_rootSpan _ _ _ (by exact_mod_cast hh)]
  congr 1
  ext v
  simp only [mem_ofPred_eq, D.height_base, T.mem_level_iff_sum, v.2, true_and]

variable (K) in
/-- **The dimension of the part of height `h` of the stabilizer `s(ξ)`** is the dimension of the space of solutions of
the system `stabilizerSystem h`. -/
theorem finrank_simpleStabilizer_inf_heightPart (c : D.rootPairing.ChevalleyConstants) {h : ℕ} (hh : h ≠ 0) :
    finrank K ↥((simpleStabilizer c K D.base).toSubmodule ⊓ heightPart c K D.base h) =
      finrank K ((T.stabilizerSystem h).solutions K) := by
  rw [finrank_simpleStabilizer_inf_heightPart_congr c T.constants]
  have hV : ∀ v ∈ T.level h, D.IsRoot v := fun v hv ↦ (T.mem_level_iff.mp hv).1
  have h1 : (simpleStabilizer T.constants K D.base).toSubmodule ⊓ heightPart T.constants K D.base h =
      rootSpan T.constants K {v | v.1 ∈ T.level h} ⊓
        (lieAnnihilator K _ (simpleForm T.constants K D.base)).toSubmodule := by
    rw [← T.heightPart_eq_rootSpan_level _ hh]
    ext x
    rw [Submodule.mem_inf, Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule,
      simpleStabilizer, LieSubalgebra.mem_inf]
    refine ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨?_, hx.2⟩, hx.1⟩⟩
    exact heightPart_le_positivePart _ _ _ (by positivity) hx.1
  rw [h1]
  refine finrank_rootSpan_inf _ hV (T.nodup_level h) fun x ↦ ?_
  have hs (j) : ∑ i, (T.level h).get j i = h := (T.mem_level_iff.mp (List.get_mem _ j)).2.2
  have hb (w : D.Root) (j) : T.bracketValue (fun v ↦ if ∑ i, v i = 1 then 1 else 0) w.1 ((T.level h).get j) =
      if ∑ i, w.1 i = 1 - h then T.structConst w.1 ((T.level h).get j) else 0 := by
    simp only [bracketValue, Pi.add_apply, Finset.sum_add_distrib, hs, ← eq_sub_iff_add_eq]
    split_ifs <;> simp_all
  rw [LieSubalgebra.mem_toSubmodule, simpleForm_eq,
    T.sum_rootVector_mem_lieAnnihilator_iff (fun v ↦ if ∑ i, v i = 1 then 1 else 0)]
  simp only [hb, hs, stabilizerSystem]
  obtain rfl | h1 := eq_or_ne h 1
  · -- No root has the height zero, so the root vectors give no equations.
    have h0 (w : D.Root) : ∑ i, w.1 i ≠ 0 := D.height_base w ▸ D.base.height_ne_zero w
    simp [IntegralSystem.mem_solutions_ofLists, h0]
  · have h2 : (h : ℤ) ≠ 1 := by exact_mod_cast h1
    simp only [ite_eq_right h1, ite_eq_right h2, IntegralSystem.mem_solutions_ofLists]
    refine (and_iff_right (by simp)).trans ⟨fun H w hw ↦ ?_, fun H w ↦ ?_⟩
    · have hw' := T.mem_level_iff_sum.mp hw
      have hsum : ∑ i, (-w) i = 1 - h := by
        simp only [Pi.neg_apply, Finset.sum_neg_distrib, hw'.2]
        omega
      simpa only [hsum, ite_eq_left] using H ⟨-w, D.isRoot_neg hw'.1⟩
    · by_cases hw : ∑ i, w.1 i = 1 - h
      · have hsum : ∑ i, (-w.1) i = (h - 1 : ℕ) := by
          simp only [Pi.neg_apply, Finset.sum_neg_distrib, hw]
          omega
        simpa [hw] using H (-w.1) (T.mem_level_iff_sum.mpr ⟨D.isRoot_neg w.2, hsum⟩)
      · simp [hw]

/-- **The dimension of the stabilizer `s(ξ)`** is the sum of the dimensions of its parts of positive height. -/
theorem finrank_simpleStabilizer (c : D.rootPairing.ChevalleyConstants) :
    finrank K (simpleStabilizer c K D.base) =
      ∑ h ∈ Finset.Icc 1 T.topHeight, finrank K ((T.stabilizerSystem h).solutions K) := by
  rw [finrank_simpleStabilizer_eq_sum c K D.base T.height_le]
  exact Finset.sum_congr rfl fun h hh ↦ T.finrank_simpleStabilizer_inf_heightPart K c
    (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hh).1)

/-- **The heights of the stabilizer `s(ξ)`**: it lies in the sum of the parts of the heights for which the system has
nonzero solutions. -/
theorem toSubmodule_simpleStabilizer_le (c : D.rootPairing.ChevalleyConstants) (s : Finset ℕ)
    (hs : ∀ h ∈ Finset.Icc 1 T.topHeight, h ∉ s → finrank K ((T.stabilizerSystem h).solutions K) = 0) :
    (simpleStabilizer c K D.base).toSubmodule ≤ ⨆ h ∈ s, heightPart c K D.base (h : ℕ) := by
  rw [toSubmodule_simpleStabilizer_eq_iSup c K D.base T.height_le]
  refine iSup₂_le fun h hh ↦ ?_
  by_cases hhs : h ∈ s
  · exact inf_le_right.trans (le_biSup (fun h : ℕ ↦ heightPart c K D.base h) hhs)
  · have h0 : h ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hh).1
    have : Module.Finite K ↥((simpleStabilizer c K D.base).toSubmodule ⊓ heightPart c K D.base h) :=
      Submodule.finiteDimensional_of_le (S₂ := rootSpan c K {v | v.1 ∈ T.level h})
        (inf_le_right.trans (T.heightPart_eq_rootSpan_level c h0).le)
    rw [Submodule.finrank_eq_zero.mp ((T.finrank_simpleStabilizer_inf_heightPart K c h0).trans (hs h hh hhs))]
    exact bot_le

/-- **The stabilizer `s(ξ)` in characteristic `p`.** Suppose that the computation gives the dimension one for the
heights in the finite set `s` and the dimension zero for the other heights. Then `s(ξ)` has the dimension `#s`, it lies
in the sum of the parts of the heights in `s`, and its part of each of these heights is a line. -/
theorem simpleStabilizer_of_nullityMod (p : ℕ) [CharP K p] (c : D.rootPairing.ChevalleyConstants) (s : Finset ℕ)
    (hsub : s ⊆ Finset.Icc 1 T.topHeight)
    (hs : ∀ h ∈ Finset.Icc 1 T.topHeight, (T.stabilizerSystem h).nullityMod p = if h ∈ s then 1 else 0) :
    finrank K (simpleStabilizer c K D.base) = s.card ∧
      (simpleStabilizer c K D.base).toSubmodule ≤ ⨆ h ∈ s, heightPart c K D.base (h : ℕ) ∧
      ∀ h ∈ s, finrank K ↥((simpleStabilizer c K D.base).toSubmodule ⊓ heightPart c K D.base (h : ℕ)) = 1 := by
  have hs' (h) (hh : h ∈ Finset.Icc 1 T.topHeight) :
      finrank K ((T.stabilizerSystem h).solutions K) = if h ∈ s then 1 else 0 :=
    (IntegralSystem.finrank_solutions _ p).trans (hs h hh)
  refine ⟨?_, T.toSubmodule_simpleStabilizer_le c s fun h hh hhs ↦ (hs' h hh).trans (ite_eq_right hhs), fun h hh ↦ ?_⟩
  · rw [T.finrank_simpleStabilizer c, Finset.sum_congr rfl hs', Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, smul_eq_mul, mul_one]
  · have h1 := hsub hh
    rw [T.finrank_simpleStabilizer_inf_heightPart K c (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp h1).1), hs' h h1,
      ite_eq_left hh]

/-- **The stabilizer `s(ξ)` in good characteristic.** If the elimination over the integers needs only pivots that divide
a power of `N`, and leaves no free variable, then `s(ξ)` is zero over each field in which `N` is not zero. -/
theorem simpleStabilizer_eq_bot {N : ℤ} (hN : (N : K) ≠ 0) (c : D.rootPairing.ChevalleyConstants)
    (hs : ∀ h ∈ Finset.Icc 1 T.topHeight, (T.stabilizerSystem h).nullityAway N = some 0) :
    simpleStabilizer c K D.base = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.bot_toSubmodule, ← le_bot_iff]
  simpa using T.toSubmodule_simpleStabilizer_le c ∅ fun h hh _ ↦ IntegralSystem.finrank_solutions_away _ hN (hs h hh)

end Systems

end ChevalleyTable

/-! ### Other values on the simple root vectors -/

namespace CoordinateRootSystem

variable {n : ℕ} {D : CoordinateRootSystem n}

/-- The product `∏ i, a i ^ v i` is multiplicative in `v`. -/
private theorem prod_zpow_add {G : Type*} [CommGroup G] (a : Fin n → G) (v w : Fin n → ℤ) :
    ∏ i, a i ^ (v + w) i = (∏ i, a i ^ v i) * ∏ i, a i ^ w i := by
  simp [_root_.zpow_add, Finset.prod_mul_distrib]

/-- The product `∏ j, a j ^ v j` for the simple root `v = αᵢ` is `a i`. -/
private theorem prod_zpow_single {G : Type*} [CommGroup G] (a : Fin n → G) (i : Fin n) :
    ∏ j, a j ^ (Pi.single i 1 : Fin n → ℤ) j = a i := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, _root_.zpow_zero]) (by simp),
    Pi.single_eq_same, _root_.zpow_one]

/-- **Arbitrary units as values on the simple root vectors.** Let `ψ` be a linear form that has units as values on the
simple root vectors, and vanishes on the other root vectors and on the Cartan part. There is an automorphism of the
Chevalley algebra, given by a point of the torus of the adjoint group, that preserves the heights and maps the
stabilizer `s(ξ)` to the stabilizer of `ψ` in the positive part `n`. -/
theorem exists_lieEquiv_map_simpleStabilizer (c : D.rootPairing.ChevalleyConstants) {R : Type*} [CommRing R]
    {ψ : Dual R (ChevalleyAlgebra c R)} (hY : ∀ y, ψ (ChevalleyAlgebra.cartanVector c R y) = 0)
    (h1 : ∀ i, IsUnit (ψ (ChevalleyAlgebra.rootVector c R (D.simpleRoot i))))
    (h0 : ∀ v ∉ D.base.support, ψ (ChevalleyAlgebra.rootVector c R v) = 0) :
    ∃ e : ChevalleyAlgebra c R ≃ₗ⁅R⁆ ChevalleyAlgebra c R,
      (∀ h, (ChevalleyAlgebra.heightPart c R D.base h).map e.toLinearEquiv.toLinearMap =
        ChevalleyAlgebra.heightPart c R D.base h) ∧
      (ChevalleyAlgebra.simpleStabilizer c R D.base).toSubmodule.map e.toLinearEquiv.toLinearMap =
        (ChevalleyAlgebra.positivePart c R D.base ⊓ lieAnnihilator R _ ψ).toSubmodule := by
  choose a ha using h1
  refine ⟨ChevalleyAlgebra.torusEquiv c R (fun v ↦ ∏ i, (a i)⁻¹ ^ v.1 i) (fun v w hvw ↦ ?_) fun v w u hu ↦ ?_,
    ChevalleyAlgebra.map_heightPart_of_units (ChevalleyAlgebra.torusEquiv_cartanVector c R _ _ _)
      (ChevalleyAlgebra.torusEquiv_rootVector c R _ _ _),
    ChevalleyAlgebra.map_torusEquiv_simpleStabilizer _ _ _ hY (fun v hv ↦ ?_) h0⟩
  · rw [← prod_zpow_add, D.root_add_eq_zero_iff.mp hvw]
    simp
  · rw [← prod_zpow_add, D.root_eq_add_iff.mp hu]
  · obtain ⟨i, rfl⟩ := D.mem_support_base_iff.mp hv
    rw [D.coe_simpleRoot, prod_zpow_single, ← ha, Units.inv_mul]

/-- **Arbitrary nonzero values on the simple root vectors.** Suppose that `s(ξ)` has the dimension `d` and lies in the
sum of the parts of the heights in `s`. Then the same holds for the stabilizer in `n` of each linear form that is not
zero on the simple root vectors, and vanishes on the other root vectors and on the Cartan part. -/
theorem positivePart_inf_lieAnnihilator_of_ne_zero (c : D.rootPairing.ChevalleyConstants) {K : Type*} [Field K]
    {ψ : Dual K (ChevalleyAlgebra c K)} (hY : ∀ y, ψ (ChevalleyAlgebra.cartanVector c K y) = 0)
    (h1 : ∀ i, ψ (ChevalleyAlgebra.rootVector c K (D.simpleRoot i)) ≠ 0)
    (h0 : ∀ v ∉ D.base.support, ψ (ChevalleyAlgebra.rootVector c K v) = 0) {d : ℕ} {s : Set ℤ}
    (hs : finrank K (ChevalleyAlgebra.simpleStabilizer c K D.base) = d ∧
      (ChevalleyAlgebra.simpleStabilizer c K D.base).toSubmodule ≤ ⨆ h ∈ s, ChevalleyAlgebra.heightPart c K D.base h) :
    finrank K ↥(ChevalleyAlgebra.positivePart c K D.base ⊓ lieAnnihilator K _ ψ) = d ∧
      (ChevalleyAlgebra.positivePart c K D.base ⊓ lieAnnihilator K _ ψ).toSubmodule ≤
        ⨆ h ∈ s, ChevalleyAlgebra.heightPart c K D.base h := by
  obtain ⟨e, he, hS⟩ := D.exists_lieEquiv_map_simpleStabilizer c hY (fun i ↦ (h1 i).isUnit) h0
  refine ⟨?_, ?_⟩
  · rw [← hs.1]
    exact ((e.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hS)).finrank_eq.symm
  · rw [← hS]
    refine (Submodule.map_mono hs.2).trans ?_
    simp only [Submodule.map_iSup, he, le_refl]

end CoordinateRootSystem

end Functoriality
