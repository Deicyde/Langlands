/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyMatrices
public import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.Algebra.Lie.Chevalley.Basis
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.Chevalley.Frame.Components
import TauCeti.Algebra.Lie.HighestWeight.Basis
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.LinearAlgebra.RootSystem.IntegralDominance

/-!
# Chevalley matrices exist

Every reduced root datum with a base has Chevalley matrices over every field `k` of characteristic zero
(`exists_chevalleyMatrices`).

*Proof.* Let `𝔰` be the derived ideal of the Chevalley Lie algebra of the root datum over `k`. It is semisimple, and it
is spanned by the root vectors `x i` and the coroot vectors `h i`. So every dominant character `l` gives an irreducible
representation of `𝔰` of finite dimension with a nonzero vector of weight `l` (`exists_dominant_block`).

In this representation, the vectors with a weight in `l + ℤΦ` span a subspace that is stable under `𝔰`, because `x i`
raises the weights by the root `α i`. So they span everything, and there is a basis of such vectors. A weight in
`l + ℤΦ` is determined by its pairings with the coroots, so in this basis the entry `(a, b)` of `x i` is zero unless
the weights of `a` and `b` differ by `α i` (`exists_block`).

Finitely many dominant characters generate the character lattice. The direct sum of their representations gives the
matrices (`exists_of_blocks`).

*Reference.* J. E. Humphreys, *Introduction to Lie algebras and representation theory*, 20 and 21.
-/

open Matrix Module

namespace Functoriality

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Block

variable {k : Type*} [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra k 𝔰] {x h : ι → 𝔰}

/-- An element of the root lattice is zero if its pairings with all coroots are zero. -/
private theorem eq_zero_of_mem_rootSpan [Finite ι] {q : X} (hq : q ∈ P.rootSpan ℤ) (h : ∀ i, P.coroot' i q = 0) :
    q = 0 := by
  have := Fintype.ofFinite ι
  refine Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm q hq
    (LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_))
  rw [P.rootForm_apply_apply]
  simp [h]

variable {L : Type*} [AddCommGroup L] [Module k L] [LieRingModule 𝔰 L] [LieModule k 𝔰 L]

variable (P k h L) in
/-- The vectors of a representation on which the coroots act through the character `μ`. -/
private def weightSpace (μ : X) : Submodule k L where
  carrier := {v | ∀ i, ⁅h i, v⁆ = ((P.coroot' i μ : ℤ) : k) • v}
  zero_mem' i := by rw [lie_zero, smul_zero]
  add_mem' hv hw i := by rw [lie_add, hv i, hw i, smul_add]
  smul_mem' a v hv i := by rw [lie_smul, hv i, smul_comm]

/-- A root vector raises the weights by its root. -/
private theorem lie_mem_weightSpace (hx : ∀ i j, ⁅h i, x j⁆ = ((P.coroot' i (P.root j) : ℤ) : k) • x j) {μ : X}
    {v : L} (hv : v ∈ weightSpace k P h L μ) (j : ι) : ⁅x j, v⁆ ∈ weightSpace k P h L (μ + P.root j) := fun i ↦ by
  rw [leibniz_lie, hx, hv i, lie_smul, smul_lie, ← add_smul, map_add, Int.cast_add, add_comm]

/-- A subspace that is stable under the root vectors is stable under the Lie algebra. -/
private theorem lie_mem_of_forall_lie_mem (hh : ∀ i, ⁅x i, x (P.reflectionPerm i i)⁆ = h i)
    (hspan : Submodule.span k (Set.range h ∪ Set.range x) = ⊤) {U : Submodule k L}
    (hU : ∀ i, ∀ v ∈ U, ⁅x i, v⁆ ∈ U) (y : 𝔰) {v : L} (hv : v ∈ U) : ⁅y, v⁆ ∈ U := by
  have hy : y ∈ Submodule.span k (Set.range h ∪ Set.range x) := hspan ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← hh, lie_lie]
      exact U.sub_mem (hU _ _ (hU _ _ hv)) (hU _ _ (hU _ _ hv))
    · exact hU i v hv
  | zero => rw [zero_lie]; exact U.zero_mem
  | add y z _ _ hy hz => rw [add_lie]; exact U.add_mem hy hz
  | smul a y _ hy => rw [smul_lie]; exact U.smul_mem a hy

/-- A nonzero subspace of an irreducible representation that is stable under the root vectors is everything. -/
private theorem eq_bot_or_eq_top_of_forall_lie_mem (hh : ∀ i, ⁅x i, x (P.reflectionPerm i i)⁆ = h i)
    (hspan : Submodule.span k (Set.range h ∪ Set.range x) = ⊤) [LieModule.IsIrreducible k 𝔰 L] {U : Submodule k L}
    (hU : ∀ i, ∀ v ∈ U, ⁅x i, v⁆ ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let N : LieSubmodule k 𝔰 L := { U with lie_mem := fun {y _} hv ↦ lie_mem_of_forall_lie_mem hh hspan hU y hv }
  have hN : N.toSubmodule = U := rfl
  rcases eq_bot_or_eq_top N with h | h
  · left
    rw [← hN, h, LieSubmodule.bot_toSubmodule]
  · right
    rw [← hN, h, LieSubmodule.top_toSubmodule]

/-- **The matrices of an irreducible representation** in a basis of weight vectors. -/
private theorem exists_block [CharZero k] [Finite ι]
    (hx : ∀ i j, ⁅h i, x j⁆ = ((P.coroot' i (P.root j) : ℤ) : k) • x j)
    (hh : ∀ i, ⁅x i, x (P.reflectionPerm i i)⁆ = h i)
    (hspan : Submodule.span k (Set.range h ∪ Set.range x) = ⊤) [LieModule.IsIrreducible k 𝔰 L]
    [FiniteDimensional k L] {l : X} {v₀ : L} (hv₀ : v₀ ≠ 0) (hl : v₀ ∈ weightSpace k P h L l) :
    ∃ (m : ℕ) (wt : Fin m → X) (ρ : 𝔰 →ₗ⁅k⁆ Matrix (Fin m) (Fin m) k), (∃ a, wt a = l) ∧
      (∀ i a b, ρ (x i) a b ≠ 0 → wt a = wt b + P.root i) ∧
      (∀ i, ρ (h i) = diagonal fun a ↦ ((P.coroot' i (wt a) : ℤ) : k)) ∧
      ∀ U : Submodule k (Fin m → k), (∀ i, ∀ u ∈ U, ρ (x i) *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤ := by
  classical
  -- the weight vectors of weights in the coset of the root lattice span the representation
  let s : Set L := {v | ∃ μ, μ - l ∈ P.rootSpan ℤ ∧ v ∈ weightSpace k P h L μ}
  have hs : Submodule.span k s = ⊤ := by
    refine (eq_bot_or_eq_top_of_forall_lie_mem hh hspan fun i v hv ↦ ?_).resolve_left fun h₀ ↦ hv₀ ?_
    · induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨μ, hμ, hv⟩ := hv
        refine Submodule.subset_span ⟨μ + P.root i, ?_, lie_mem_weightSpace hx hv i⟩
        rw [add_sub_right_comm]
        exact add_mem hμ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => rw [lie_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
      | smul a v _ hv => rw [lie_smul]; exact Submodule.smul_mem _ a hv
    · rw [← Submodule.mem_bot k, ← h₀]
      exact Submodule.subset_span ⟨l, by rw [sub_self]; exact zero_mem _, hl⟩
  -- a basis of weight vectors
  let B₀ := Basis.ofSpan hs.ge
  have : Finite _ := Module.Finite.finite_basis B₀
  have := Fintype.ofFinite ((linearIndepOn_empty k id).extend (Set.empty_subset s))
  let B := B₀.reindex (Fintype.equivFin _)
  have hB (a) : ∃ μ, μ - l ∈ P.rootSpan ℤ ∧ B a ∈ weightSpace k P h L μ := by
    refine Basis.ofSpan_subset hs.ge ⟨(Fintype.equivFin _).symm a, ?_⟩
    exact (B₀.reindex_apply _ _).symm
  choose wt hwt hBwt using hB
  -- the coordinates of a weight vector
  have hcoord {μ : X} (hμ : μ - l ∈ P.rootSpan ℤ) {v : L} (hv : v ∈ weightSpace k P h L μ) {a} (ha : B.repr v a ≠ 0) :
      wt a = μ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_rootSpan (P := P) ?_ fun i ↦ ?_
    · rw [← sub_sub_sub_cancel_right _ _ l]
      exact sub_mem (hwt a) hμ
    · have h₀ : (B.coord a).comp (LieModule.toEnd k 𝔰 L (h i)) = ((P.coroot' i (wt a) : ℤ) : k) • B.coord a := by
        refine B.ext fun b ↦ ?_
        rw [LinearMap.comp_apply, LieModule.toEnd_apply_apply, hBwt b i, map_smul, LinearMap.smul_apply]
        by_cases hab : b = a
        · rw [hab]
        · simp [Finsupp.single_eq_of_ne' hab]
      have h₁ : B.coord a ⁅h i, v⁆ = ((P.coroot' i (wt a) : ℤ) : k) • B.coord a v := LinearMap.congr_fun h₀ v
      rw [hv i, map_smul, smul_eq_mul, smul_eq_mul] at h₁
      rw [map_sub, sub_eq_zero]
      exact Int.cast_injective (α := k) (mul_right_cancel₀ ha h₁).symm
  let ρ := (LinearMap.toMatrixAlgEquiv B).toLieEquiv.toLieHom.comp (LieModule.toEnd k 𝔰 L)
  have hρ (y : 𝔰) (a b) : ρ y a b = B.repr ⁅y, B b⁆ a := LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  have hρv (y : 𝔰) (v : L) : ρ y *ᵥ B.equivFun v = B.equivFun ⁅y, v⁆ :=
    LinearMap.toMatrix_mulVec_repr B B (LieModule.toEnd k 𝔰 L y) v
  refine ⟨_, wt, ρ, ?_, fun i a b hab ↦ ?_, fun i ↦ ?_, fun U hU ↦ ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, B.repr v₀ a ≠ 0 := by
      by_contra! h₀
      exact hv₀ (B.repr.map_eq_zero_iff.mp (Finsupp.ext h₀))
    exact ⟨a, hcoord (by rw [sub_self]; exact zero_mem _) hl ha⟩
  · rw [hρ] at hab
    refine hcoord ?_ (lie_mem_weightSpace hx (hBwt b) i) hab
    rw [add_sub_right_comm]
    exact add_mem (hwt b) (Submodule.subset_span ⟨i, rfl⟩)
  · ext a b
    rw [hρ, hBwt b i, map_smul, B.repr_self, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, Finsupp.single_eq_of_ne hab]
  · have h₁ := eq_bot_or_eq_top_of_forall_lie_mem (L := L) hh hspan (U := U.comap B.equivFun.toLinearMap)
      fun i v hv ↦ by
        rw [Submodule.mem_comap] at hv ⊢
        exact (hρv (x i) v) ▸ hU i _ hv
    rcases h₁ with h₁ | h₁
    · left
      refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
      have : B.equivFun.symm u ∈ U.comap B.equivFun.toLinearMap := by
        rwa [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      rwa [h₁, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at this
    · right
      refine eq_top_iff.mpr fun u _ ↦ ?_
      have : B.equivFun.symm u ∈ U.comap B.equivFun.toLinearMap := h₁ ▸ Submodule.mem_top
      rwa [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at this

end Block

section Glue

variable {k : Type*} [Field k] {J : Type*} [Fintype J] [DecidableEq J] {m : J → ℕ}

/-- A block matrix acts blockwise. -/
private theorem blockDiagonal'_mulVec (M : ∀ j, Matrix (Fin (m j)) (Fin (m j)) k) (v : (Σ j, Fin (m j)) → k)
    (j : J) (a : Fin (m j)) : (blockDiagonal' M *ᵥ v) ⟨j, a⟩ = (M j *ᵥ fun a' ↦ v ⟨j, a'⟩) a := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [blockDiagonal'_apply_eq]
  · intro j' _ hj
    exact Finset.sum_eq_zero fun b _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

variable {ι : Type*}

/-- **The span of one block.** If the blocks with index `j` have no common proper invariant subspace, then every basis
vector of the block `j` lies in a subspace that is irreducible under the block matrices and stable under diagonal
matrices. -/
private theorem exists_irreducible_block (M : ι → ∀ j, Matrix (Fin (m j)) (Fin (m j)) k) (j : J)
    (hM : ∀ U : Submodule k (Fin (m j) → k), (∀ i, ∀ u ∈ U, M i j *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤) (a : Fin (m j)) :
    ∃ U : Submodule k ((Σ j, Fin (m j)) → k), Pi.single ⟨j, a⟩ 1 ∈ U ∧
      (∀ i, ∀ u ∈ U, blockDiagonal' (M i) *ᵥ u ∈ U) ∧
      (∀ d : (Σ j, Fin (m j)) → k, ∀ u ∈ U, diagonal d *ᵥ u ∈ U) ∧
      ∀ U' ≤ U, (∀ i, ∀ u ∈ U', blockDiagonal' (M i) *ᵥ u ∈ U') → U' = ⊥ ∨ U' = U := by
  -- the inclusion of the block
  let f : (Fin (m j) → k) →ₗ[k] (Σ j, Fin (m j)) → k :=
    { toFun w x := (Pi.single j w : ∀ j, Fin (m j) → k) x.1 x.2
      map_add' v w := by
        ext x
        rw [Pi.single_add]
        rfl
      map_smul' r w := by
        ext x
        rw [Pi.single_smul]
        rfl }
  have hf (w a') : f w ⟨j, a'⟩ = w a' := congrFun (Pi.single_eq_same (M := fun j ↦ Fin (m j) → k) j w) a'
  have hf' (w) {j'} (hj : j' ≠ j) (a') : f w ⟨j', a'⟩ = 0 :=
    congrFun (Pi.single_eq_of_ne (M := fun j ↦ Fin (m j) → k) hj w) a'
  have hfM (i w) : blockDiagonal' (M i) *ᵥ f w = f (M i j *ᵥ w) := by
    ext ⟨j', a'⟩
    rw [blockDiagonal'_mulVec]
    by_cases hj : j' = j
    · subst hj
      rw [hf]
      simp only [hf]
    · rw [hf' _ hj]
      simp only [hf' _ hj]
      exact congrFun (mulVec_zero _) a'
  have hfr {u : (Σ j, Fin (m j)) → k} (hu : ∀ j' a', j' ≠ j → u ⟨j', a'⟩ = 0) : f (fun a' ↦ u ⟨j, a'⟩) = u := by
    ext ⟨j', a'⟩
    by_cases hj : j' = j
    · subst hj
      rw [hf]
    · rw [hf' _ hj, hu _ _ hj]
  refine ⟨LinearMap.range f, ⟨Pi.single a 1, ?_⟩, ?_, ?_, fun U' hU' hU'M ↦ ?_⟩
  · ext ⟨j', a'⟩
    by_cases hj : j' = j
    · subst hj
      rw [hf]
      by_cases ha : a' = a
      · subst ha
        simp
      · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (by simpa using ha)]
    · rw [hf' _ hj, Pi.single_eq_of_ne fun h ↦ hj (congrArg Sigma.fst h)]
  · rintro i _ ⟨w, rfl⟩
    exact ⟨_, (hfM i w).symm⟩
  · rintro d _ ⟨w, rfl⟩
    refine ⟨_, hfr fun j' a' hj ↦ ?_⟩
    rw [mulVec_diagonal, hf' _ hj, mul_zero]
  · rcases hM (U'.comap f) fun i u hu ↦ by
      rw [Submodule.mem_comap, ← hfM]
      exact hU'M i _ hu with h | h
    · left
      refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
      obtain ⟨w, rfl⟩ := hU' hu
      have hw : w ∈ U'.comap f := hu
      rw [h, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    · right
      refine le_antisymm hU' ?_
      rintro _ ⟨w, rfl⟩
      exact (h ▸ Submodule.mem_top : w ∈ U'.comap f)

/-- The conclusion of `exists_irreducible_block` does not depend on the numbering of the basis. -/
private theorem exists_irreducible_reindex {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} (e : σ ≃ Fin n)
    (M : ι → Matrix σ σ k) (a : σ) (h : ∃ U : Submodule k (σ → k), Pi.single a 1 ∈ U ∧
      (∀ i, ∀ u ∈ U, M i *ᵥ u ∈ U) ∧ (∀ d : σ → k, ∀ u ∈ U, diagonal d *ᵥ u ∈ U) ∧
      ∀ U' ≤ U, (∀ i, ∀ u ∈ U', M i *ᵥ u ∈ U') → U' = ⊥ ∨ U' = U) :
    ∃ U : Submodule k (Fin n → k), Pi.single (e a) 1 ∈ U ∧
      (∀ i, ∀ u ∈ U, (M i).submatrix e.symm e.symm *ᵥ u ∈ U) ∧ (∀ d : Fin n → k, ∀ u ∈ U, diagonal d *ᵥ u ∈ U) ∧
      ∀ U' ≤ U, (∀ i, ∀ u ∈ U', (M i).submatrix e.symm e.symm *ᵥ u ∈ U') → U' = ⊥ ∨ U' = U := by
  obtain ⟨U, haU, hUM, hUd, hU⟩ := h
  let T : (σ → k) ≃ₗ[k] (Fin n → k) := LinearEquiv.funCongrLeft k k e.symm
  have hT (u) : T u = u ∘ e.symm := rfl
  have hMT (N : Matrix σ σ k) (u) : N.submatrix e.symm e.symm *ᵥ T u = T (N *ᵥ u) := by
    rw [submatrix_mulVec_equiv, hT, hT, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨U.map T.toLinearMap, ⟨_, haU, ?_⟩, ?_, ?_, fun U' hU' hU'M ↦ ?_⟩
  · ext b
    simp [hT, Pi.single_apply, Equiv.symm_apply_eq]
  · rintro i _ ⟨u, hu, rfl⟩
    exact ⟨_, hUM i u hu, (hMT _ _).symm⟩
  · rintro d _ ⟨u, hu, rfl⟩
    refine ⟨_, hUd (d ∘ e) u hu, ?_⟩
    ext b
    simp [hT, mulVec_diagonal]
  · have h := hU (U'.comap T.toLinearMap)
      (fun u hu ↦ by
        obtain ⟨u', hu', h⟩ := hU' hu
        rwa [← T.injective h])
      (fun i u hu ↦ by
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ← hMT]
        exact hU'M i _ hu)
    have h' : (U'.comap T.toLinearMap).map T.toLinearMap = U' :=
      Submodule.map_comap_eq_of_surjective T.surjective _
    rw [← h']
    exact h.imp (fun h ↦ by rw [h, Submodule.map_bot]) fun h ↦ by rw [h]

/-- The direct sum of finitely many representations by matrices. -/
private def blockHom {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra k 𝔰]
    (ρ : ∀ j, 𝔰 →ₗ⁅k⁆ Matrix (Fin (m j)) (Fin (m j)) k) : 𝔰 →ₗ⁅k⁆ Matrix (Σ j, Fin (m j)) (Σ j, Fin (m j)) k where
  toFun y := blockDiagonal' fun j ↦ ρ j y
  map_add' y z := by
    rw [← blockDiagonal'_add]
    exact congrArg _ (funext fun j ↦ map_add (ρ j) y z)
  map_smul' r y := by
    rw [RingHom.id_apply, ← blockDiagonal'_smul]
    exact congrArg _ (funext fun j ↦ map_smul (ρ j) r y)
  map_lie' {y z} := by
    rw [LieRing.of_associative_ring_bracket, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_sub]
    exact congrArg _ (funext fun j ↦ (ρ j).map_lie y z)

/-- **The direct sum of finitely many blocks** whose weights generate the character lattice. -/
private theorem exists_of_blocks {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
    {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra k 𝔰] {x h : ι → 𝔰} (hh : ∀ i, ⁅x i, x (P.reflectionPerm i i)⁆ = h i)
    (hspan : Submodule.span k (Set.range h ∪ Set.range x) = ⊤) (wt : ∀ j, Fin (m j) → X)
    (ρ : ∀ j, 𝔰 →ₗ⁅k⁆ Matrix (Fin (m j)) (Fin (m j)) k) {s : Set X} (hs : AddSubgroup.closure s = ⊤)
    (hwt : ∀ l ∈ s, ∃ j a, wt j a = l) (hρ : ∀ j i a b, ρ j (x i) a b ≠ 0 → wt j a = wt j b + P.root i)
    (hρh : ∀ j i, ρ j (h i) = diagonal fun a ↦ ((P.coroot' i (wt j a) : ℤ) : k))
    (hρU : ∀ j, ∀ U : Submodule k (Fin (m j) → k), (∀ i, ∀ u ∈ U, ρ j (x i) *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ n, Nonempty (ChevalleyMatrices k P.root (fun i ↦ (P.coroot' i).toAddMonoidHom)
      (fun i ↦ P.reflectionPerm i i) n) := by
  let e := Fintype.equivFin (Σ j, Fin (m j))
  let R : 𝔰 →ₗ⁅k⁆ Matrix (Fin _) (Fin _) k := (reindexLieEquiv e).toLieHom.comp (blockHom ρ)
  have hR (y : 𝔰) : R y = (blockDiagonal' fun j ↦ ρ j y).submatrix e.symm e.symm := rfl
  have hRh (i : ι) : R (h i) = diagonal fun a ↦ ((P.coroot' i (wt (e.symm a).1 (e.symm a).2) : ℤ) : k) := by
    rw [hR]
    simp only [hρh]
    rw [blockDiagonal'_diagonal, submatrix_diagonal_equiv]
    rfl
  refine ⟨_, ⟨{
    weight a := wt (e.symm a).1 (e.symm a).2
    rootMatrix i := R (x i)
    closure_weight := ?_
    weight_eq i a b hab := ?_
    lie_neg i := ?_
    lie_mem i j := ?_
    exists_irreducible a := ?_ }⟩⟩
  · refine top_le_iff.mp (hs.ge.trans (AddSubgroup.closure_mono fun l hl ↦ ?_))
    obtain ⟨j, a, rfl⟩ := hwt l hl
    exact ⟨e ⟨j, a⟩, congrArg (fun x : Σ j, Fin (m j) ↦ wt x.1 x.2) (e.symm_apply_apply ⟨j, a⟩)⟩
  · rw [hR, submatrix_apply] at hab
    generalize e.symm a = a' at hab ⊢
    generalize e.symm b = b' at hab ⊢
    obtain ⟨j, a'⟩ := a'
    obtain ⟨j', b'⟩ := b'
    by_cases hj : j = j'
    · subst hj
      rw [blockDiagonal'_apply_eq] at hab
      exact hρ _ _ _ _ hab
    · exact (hab (blockDiagonal'_apply_ne _ _ _ hj)).elim
  · rw [← R.map_lie, hh, hRh]
    rfl
  · rw [← R.map_lie]
    have h₁ := Submodule.mem_map_of_mem (f := R.toLinearMap)
      (hspan ▸ Submodule.mem_top : ⁅x i, x j⁆ ∈ Submodule.span k (Set.range h ∪ Set.range x))
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, Set.union_comm] at h₁
    refine Submodule.span_mono (Set.union_subset_union_right _ ?_) h₁
    rintro _ ⟨l, rfl⟩
    exact ⟨l, (hRh l).symm⟩
  · obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective a
    exact exists_irreducible_reindex e _ _ (exists_irreducible_block (fun i j ↦ ρ j (x i)) j (hρU j) a)

end Glue

section Rep

open LieAlgebra TauCeti TensorProduct RootPairing.ChevalleyLieAlgebra

variable {k : Type*} [Field k] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) (c : P.ChevalleyConstants)

/-- The coroot vectors depend additively on the coroots: a linear form that takes the prescribed values on the simple
coroot vectors takes them on all coroot vectors. -/
private theorem coroot_values {H : LieSubalgebra k (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1)}
    (hH : ∀ i ∈ b.support, c.derivedCoroot k i ∈ H) (μ : Dual k H) (l : X)
    (hμ : ∀ i (hi : i ∈ b.support), μ ⟨c.derivedCoroot k i, hH i hi⟩ = ((P.coroot' i l : ℤ) : k)) (i : ι) :
    ∃ hi : c.derivedCoroot k i ∈ H, μ ⟨c.derivedCoroot k i, hi⟩ = ((P.coroot' i l : ℤ) : k) := by
  have key : ∀ y ∈ Submodule.span ℤ (P.coroot '' b.support), ∃ z : H,
      ((z : derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) :
        k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) = 1 ⊗ₜ[ℤ] cartan c y ∧ μ z = ((P.toLinearMap l y : ℤ) : k) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact ⟨⟨c.derivedCoroot k j, hH j hj⟩, c.coe_derivedCoroot k j, hμ j hj⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', hy', hy''⟩ := hy
      obtain ⟨z', hz', hz''⟩ := hz
      refine ⟨y' + z', ?_, ?_⟩
      · rw [AddMemClass.coe_add, AddMemClass.coe_add, hy', hz', map_add, tmul_add]
      · rw [map_add, hy'', hz'', map_add, Int.cast_add]
    | smul n y _ hy =>
      obtain ⟨y', hy', hy''⟩ := hy
      refine ⟨n • y', ?_, ?_⟩
      · push_cast
        rw [hy', map_smul, tmul_smul]
      · rw [map_zsmul, hy'', map_smul, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
  obtain ⟨z, hz, hz'⟩ := key _ (b.coroot_mem_span_int i)
  have hzi : (z : derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) = c.derivedCoroot k i :=
    Subtype.ext (hz.trans (c.coe_derivedCoroot k i).symm)
  have hi : c.derivedCoroot k i ∈ H := hzi ▸ z.2
  exact ⟨hi, (congrArg μ (Subtype.ext hzi)).symm.trans hz'⟩

variable [Invertible (2 : k)]

/-- The derived ideal is spanned by the coroot vectors and the root vectors. -/
private theorem span_eq_top : Submodule.span k (Set.range (c.derivedCoroot k) ∪ Set.range (c.derivedRoot k)) = ⊤ := by
  have h : (Submodule.span k (Set.range (c.derivedCoroot k) ∪ Set.range (c.derivedRoot k))).map
      (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1).toSubmodule.subtype =
      (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1).toSubmodule := by
    refine Eq.trans ?_ (derivedSeries_one_eq_span c k).symm
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 3
    · exact funext fun i ↦ c.coe_derivedCoroot k i
    · exact funext fun i ↦ c.coe_derivedRoot k i
  refine Submodule.map_injective_of_injective (Submodule.injective_subtype _) (h.trans ?_)
  rw [Submodule.map_top, Submodule.range_subtype]

/-- The coroot vectors act on the root vectors through the pairing of the roots with the coroots. -/
private theorem coroot_lie_root (i j : ι) :
    ⁅c.derivedCoroot k i, c.derivedRoot k j⁆ = ((P.coroot' i (P.root j) : ℤ) : k) • c.derivedRoot k j := by
  have := c.tmul_cartan_lie_derivedRoot k (P.coroot i) j
  rw [Int.cast_smul_eq_zsmul]
  rw [← c.coe_derivedCoroot k i] at this
  exact this

/-- The bracket of a root vector with the root vector of the negative root is the coroot vector. -/
private theorem root_lie_neg (i : ι) :
    ⁅c.derivedRoot k i, c.derivedRoot k (P.reflectionPerm i i)⁆ = c.derivedCoroot k i := by
  have := c.tmul_root_lie_derivedRoot_reflectionPerm k i
  rw [← c.coe_derivedRoot k i] at this
  exact this

/-- **The matrices of the irreducible representation of highest weight `l`** of the derived ideal of the Chevalley Lie
algebra. -/
private theorem exists_dominant_block [CharZero k] [Algebra ℚ k] [Module.Finite ℤ Y] {l : X}
    (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    ∃ (m : ℕ) (wt : Fin m → X)
      (ρ : derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1 →ₗ⁅k⁆ Matrix (Fin m) (Fin m) k),
      (∃ a, wt a = l) ∧ (∀ i a b, ρ (c.derivedRoot k i) a b ≠ 0 → wt a = wt b + P.root i) ∧
      (∀ i, ρ (c.derivedCoroot k i) = diagonal fun a ↦ ((P.coroot' i (wt a) : ℤ) : k)) ∧
      ∀ U : Submodule k (Fin m → k), (∀ i, ∀ u ∈ U, ρ (c.derivedRoot k i) *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤ := by
  classical
  have := Fintype.ofFinite b.support
  have : FiniteDimensional k (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) := finite_of_isKilling
  let B := b.chevalleyLieBasis c k
  have := B.isCartanSubalgebra
  have := B.isTriangularizable
  let μ : Dual k (LieSubalgebra.lieSpan k (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1)
      (Set.range fun i : b.support ↦ c.derivedCoroot k i)) :=
    B.cartanBasis.constr k fun i ↦ ((P.coroot' i l : ℤ) : k)
  have hμ (i : b.support) : μ (B.h' i) = ((P.coroot' i l : ℤ) : k) := by
    rw [← B.cartanBasis_apply]
    exact B.cartanBasis.constr_basis k _ i
  have hdom : IsDominantIntegral B.base μ := by
    refine B.isDominantIntegral_base_iff.mpr fun i ↦ ⟨(P.coroot' i l).toNat, ?_⟩
    rw [hμ, ← Int.cast_natCast, Int.toNat_of_nonneg (hl i i.2)]
  have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  have hv := isHighestWeightVector_irreducibleQuotientGenerator B.base μ
  refine exists_block (coroot_lie_root c) (root_lie_neg c) (span_eq_top c) hv.ne_zero fun i ↦ ?_
  obtain ⟨hi, hi'⟩ := coroot_values b c
    (H := LieSubalgebra.lieSpan k (derivedSeries k (k ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1)
      (Set.range fun i : b.support ↦ c.derivedCoroot k i))
    (fun i hi ↦ LieSubalgebra.subset_lieSpan ⟨⟨i, hi⟩, rfl⟩) μ l
    (fun i hi ↦ (congrArg μ (Subtype.ext (b.chevalleyLieBasis_h c k ⟨i, hi⟩).symm)).trans (hμ ⟨i, hi⟩)) i
  rw [← hi']
  exact hv.lie_eq_smul ⟨_, hi⟩

end Rep

@[expose] public section

/-- **Chevalley matrices exist** for every reduced root datum with a base, over every field of characteristic zero. -/
theorem exists_chevalleyMatrices (k : Type*) [Field k] [CharZero k] {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base) [Module.Finite ℤ X] :
    ∃ n, Nonempty (ChevalleyMatrices k P.root (fun i ↦ (P.coroot' i).toAddMonoidHom)
      (fun i ↦ P.reflectionPerm i i) n) := by
  classical
  have : Module.Finite ℤ Y := .of_injective P.flip.toLinearMap P.flip.toPerfPair.injective
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨s, hs, hspan⟩ := P.exists_finset_dominantChamber_span_eq_top b ℤ
  choose m wt ρ hl hρ hρh hρU using fun l : s ↦ exists_dominant_block (k := k) b b.chevalleyConstants
    ((P.mem_dominantChamber b (l : X)).mp (hs l.2))
  refine exists_of_blocks (s := s) (root_lie_neg b.chevalleyConstants) (span_eq_top b.chevalleyConstants) wt ρ ?_
    (fun l hl' ↦ ⟨⟨l, hl'⟩, hl ⟨l, hl'⟩⟩) hρ hρh hρU
  rw [← Submodule.span_int_eq_addSubgroupClosure, hspan]
  rfl

end

end Functoriality
