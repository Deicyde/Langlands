/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyRealization
public import Functoriality.Lemmas.ChevalleyTable

/-!
# Folding of Chevalley tables

An automorphism of a simply laced Dynkin diagram, such as the one of order two of E₆ or one of order three of D₄, gives
a root system with two root lengths: its roots are the restrictions of the roots to the torus of fixed points. In simple
root coordinates the restriction adds the coordinates over each orbit of nodes. In the Chevalley algebra of the simply
laced type, the sums of the root vectors over the fibres of the restriction are root vectors for the new type. This file
turns `Functoriality.Folding` into a finite computation.

* `Functoriality.CoordinateFolding T' T`: a folding of the root system of the Chevalley table `T'` onto that of the
  table of roots `T`. All its conditions are finite checks.
* `CoordinateFolding.structConst`: the structure constants of the folded root system, a function that Lean can compute.
  For roots `a` and `b` whose sum is a root, choose a root `z` over `a + b`. Then `N(a, b)` is the sum of the
  constants `N'(x, z - x)` over the roots `x` over `a` for which `z - x` is a root.
* `CoordinateFolding.exists_constants`: they belong to a Chevalley basis.
-/

@[expose] public section

open Function Matrix

namespace Functoriality

variable {m n : ℕ} {D' : CoordinateRootSystem m} {D : CoordinateRootSystem n}

/-- The coefficient at a root `z` of the bracket of the sum of the root vectors of a list of roots `x` with the sum of
all root vectors: the sum of the structure constants `N'(x, z - x)` over the `x` for which `z - x` is a root. -/
def ChevalleyTable.fibreSum (T' : ChevalleyTable D') (fibre : List (Fin m → ℤ)) (z : Fin m → ℤ) : ℤ :=
  (fibre.map fun x ↦ if T'.isRoot (z - x) = true then T'.structConst x (z - x) else 0).sum

/-- A **folding** of the root system `D'` with the Chevalley table `T'` onto the root system `D` with the table of roots
`T`, in coordinates. The conditions are finite checks. -/
structure CoordinateFolding (T' : ChevalleyTable D') (T : RootTable D) where
  /-- The map of the nodes. -/
  node : Fin m → Fin n
  /-- Each node of the folded diagram comes from an orbit of nodes. -/
  node_surjective : Surjective node
  /-- The restriction of roots, in coordinates. -/
  fold : (Fin m → ℤ) → Fin n → ℤ
  /-- The restriction adds the coordinates over the fibres of `node`. -/
  fold_apply : ∀ x j, fold x j = ∑ i with node i = j, x i
  /-- The list of the roots of `D'` over a root of `D`. -/
  fibre : (Fin n → ℤ) → List (Fin m → ℤ)
  /-- The Cartan matrix of `D` is the matrix of the pairings of the simple roots of `D'` with the sums of the simple
  coroots of `D'` over the fibres of `node`. -/
  cartan_fold : ∀ i j, ∑ k with node k = j, D'.cartan i k = D.cartan (node i) j
  /-- The restriction of a root is a root. -/
  isRoot_fold : ∀ x ∈ T'.roots, T.isRoot (fold x) = true
  /-- The list `fibre a` contains each root over `a` exactly once. -/
  fibre_perm : ∀ a ∈ T.roots, (T'.roots.filter (fold · = a)).Perm (fibre a)
  /-- Each root of `D` is the restriction of a root of `D'`. -/
  fibre_ne_nil : ∀ a ∈ T.roots, fibre a ≠ []
  /-- A coroot of `D` is the sum of the coroots of `D'` in its fibre. -/
  coroot_fold : ∀ a ∈ T.roots, ∀ i, D.coroot a (node i) = ((fibre a).map fun x ↦ D'.coroot x i).sum
  /-- The sum in the definition of the structure constants does not depend on the choice of the root over `a + b`. -/
  fibreSum_fold : ∀ z ∈ T'.roots, (fibre (fold z)).headD 0 ≠ z → ∀ a ∈ T.roots, T.isRoot (fold z - a) = true →
    T'.fibreSum (fibre a) z = T'.fibreSum (fibre a) ((fibre (fold z)).headD 0)
  /-- The absolute values of the structure constants are determined by the root strings. -/
  natAbs_fibreSum : ∀ a ∈ T.roots, ∀ b ∈ T.roots, T.isRoot (a + b) = true →
    ∃ q ∈ Finset.range 3, T.isRoot (b - q • a) = true ∧ T.isRoot (b - (q + 1) • a) = false ∧
      (T'.fibreSum (fibre a) ((fibre (a + b)).headD 0)).natAbs = q + 1

namespace CoordinateFolding

variable {T' : ChevalleyTable D'} {T : RootTable D} (F : CoordinateFolding T' T)

/-- **The structure constants of a folded root system**, as a function of the coordinates of two roots. -/
def structConst (a b : Fin n → ℤ) : ℤ :=
  if T.isRoot (a + b) = true then T'.fibreSum (F.fibre a) ((F.fibre (a + b)).headD 0) else 0

/-- The restriction of a sum. -/
private theorem fold_add (x y : Fin m → ℤ) : F.fold (x + y) = F.fold x + F.fold y := by
  funext j
  simp only [Pi.add_apply, F.fold_apply, Finset.sum_add_distrib]

/-- The restriction of a root is a root. -/
theorem isRoot_fold_of_isRoot (x : D'.Root) : D.IsRoot (F.fold x.1) :=
  (T.isRoot_iff _).mp (F.isRoot_fold x.1 (T'.mem_roots_iff.mpr x.2))

/-- The restriction of a combination of roots, evaluated at a coweight. -/
private theorem vecMul_cartan_dotProduct_comp (x : Fin m → ℤ) (y : Fin n → ℤ) :
    x ᵥ* D'.cartan ⬝ᵥ (y ∘ F.node) = F.fold x ᵥ* D.cartan ⬝ᵥ y := by
  have h1 (i : Fin m) : (D'.cartan *ᵥ (y ∘ F.node)) i = (D.cartan *ᵥ y) (F.node i) := by
    simp only [mulVec, dotProduct, Function.comp_apply, ← F.cartan_fold, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (F.node k))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, dotProduct, dotProduct,
    ← Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (F.node k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [F.fold_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h1, (Finset.mem_filter.mp hk).2]

section Folding

variable [Fintype D'.Root]

/-- A sum over the fibre of a root is a sum over the list `fibre`. -/
private theorem sum_fibre {M : Type*} [AddCommMonoid M] (a : D.Root) (f : (Fin m → ℤ) → M) :
    ∑ x : D'.Root with (⟨F.fold x.1, F.isRoot_fold_of_isRoot x⟩ : D.Root) = a, f x.1 =
      ((F.fibre a.1).map f).sum := by
  have h : ∀ l : List (Fin m → ℤ), (l.map fun v ↦ if F.fold v = a.1 then f v else 0).sum =
      ((l.filter (F.fold · = a.1)).map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => by_cases hv : F.fold v = a.1 <;> simp [hv, ih]
  simp only [Subtype.ext_iff]
  rw [Finset.sum_filter, T'.sum_root fun v ↦ if F.fold v = a.1 then f v else 0, h]
  exact ((F.fibre_perm a.1 (T.mem_roots_iff.mpr a.2)).map f).sum_eq

/-- **The folding of the root pairings.** -/
def folding : Folding D'.rootPairing D.rootPairing where
  toFun x := ⟨F.fold x.1, F.isRoot_fold_of_isRoot x⟩
  coweight := LinearMap.funLeft ℤ ℤ F.node
  surjective a := by
    have ha := T.mem_roots_iff.mpr a.2
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (F.fibre_ne_nil a.1 ha)
    have hx := (F.fibre_perm a.1 ha).mem_iff.mpr hx
    rw [List.mem_filter, T'.mem_roots_iff, decide_eq_true_iff] at hx
    exact ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩
  coweight_injective := LinearMap.funLeft_injective_of_surjective _ _ _ F.node_surjective
  root_coweight x y := by exact F.vecMul_cartan_dotProduct_comp x.1 y
  coweight_coroot a := by
    simp only [CoordinateRootSystem.coroot_rootPairing]
    rw [F.sum_fibre a fun x ↦ D'.coroot x]
    funext i
    rw [LinearMap.funLeft_apply, F.coroot_fold a.1 (T.mem_roots_iff.mpr a.2), Pi.list_sum_apply, List.map_map]
    rfl

omit [Fintype D'.Root] in
/-- For roots `x` and `z` the only possible root `y` with `z = x + y` is `z - x`. -/
private theorem sum_ite_root_eq_add (T' : ChevalleyTable D') (s : Finset D'.Root) (x z : D'.Root)
    (hs : ∀ y : D'.Root, z.1 = x.1 + y.1 → y ∈ s) :
    ∑ y ∈ s, (if D'.rootPairing.root z = D'.rootPairing.root x + D'.rootPairing.root y then
      T'.constants.structConst x y else 0) =
      if T'.isRoot (z.1 - x.1) = true then T'.structConst x.1 (z.1 - x.1) else 0 := by
  simp only [D'.root_eq_add_iff, T'.constants_structConst]
  split_ifs with hzx
  · have hz : z.1 = x.1 + (z.1 - x.1) := (add_sub_cancel _ _).symm
    rw [Finset.sum_eq_single (⟨z.1 - x.1, (T'.isRoot_iff _).mp hzx⟩ : D'.Root), ite_eq_left hz]
    · exact fun y _ hy ↦ ite_eq_right fun h ↦ hy (Subtype.ext (eq_sub_of_add_eq' h.symm))
    · exact fun h ↦ absurd (hs _ hz) h
  · refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hzx ((T'.isRoot_iff _).mpr ?_)
    rw [h, add_sub_cancel_left]
    exact y.2

/-- The structure constants of the folded root system are the sums that occur in the bracket of two sums of root
vectors. -/
private theorem sum_structConst (a b : D.Root) (z : D'.Root)
    (h : D.rootPairing.root (F.folding.toFun z) = D.rootPairing.root a + D.rootPairing.root b) :
    ∑ x with F.folding.toFun x = a, ∑ y with F.folding.toFun y = b,
      (if D'.rootPairing.root z = D'.rootPairing.root x + D'.rootPairing.root y then T'.constants.structConst x y
        else 0) = F.structConst a.1 b.1 := by
  have h : F.fold z.1 = a.1 + b.1 := D.root_eq_add_iff.mp h
  have hinner (x : D'.Root) (hx : F.folding.toFun x = a) := sum_ite_root_eq_add T' {y | F.folding.toFun y = b} x z
    fun y hy ↦ by
      have hx : F.fold x.1 = a.1 := congrArg Subtype.val hx
      rw [hy, fold_add, hx] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (add_left_cancel h)⟩
  rw [Finset.sum_congr rfl fun x hx ↦ hinner x (Finset.mem_filter.mp hx).2]
  refine (F.sum_fibre a fun x ↦ if T'.isRoot (z.1 - x) = true then T'.structConst x (z.1 - x) else 0).trans ?_
  have hab : T.isRoot (a.1 + b.1) = true := (T.isRoot_iff _).mpr (h ▸ F.isRoot_fold_of_isRoot z)
  rw [structConst, ite_eq_left hab, ← h]
  by_cases hz : (F.fibre (F.fold z.1)).headD 0 = z.1
  · rw [hz, ChevalleyTable.fibreSum]
  refine F.fibreSum_fold z.1 (T'.mem_roots_iff.mpr z.2) hz a.1 (T.mem_roots_iff.mpr a.2) ?_
  rw [h, add_sub_cancel_left]
  exact (T.isRoot_iff _).mpr b.2

end Folding

variable [D.rootPairing.IsReduced]

/-- **The structure constants of a folded root system belong to a Chevalley basis.** -/
theorem exists_constants : ∃ c : D.rootPairing.ChevalleyConstants, c.structConst = fun a b ↦ F.structConst a.1 b.1 :=
  letI := T'.fintypeRoot
  ⟨F.folding.chevalleyConstants T'.constants (N := fun a b ↦ F.structConst a.1 b.1) F.sum_structConst
    (fun a b h ↦ by
      rw [D.root_add_mem_range_iff, ← T.isRoot_iff] at h
      exact ite_eq_right h)
    fun a b k h ↦ by
      rw [D.root_eq_add_iff] at h
      have hk := (T.isRoot_iff _).mpr (h ▸ k.2)
      obtain ⟨q, -, h1, h2, hq⟩ := F.natAbs_fibreSum a.1 (T.mem_roots_iff.mpr a.2) b.1 (T.mem_roots_iff.mpr b.2) hk
      rw [structConst, ite_eq_left hk, hq, D.chainBotCoeff_eq (h ▸ k.2) ((T.isRoot_iff _).mp h1)]
      rw [← T.isRoot_iff, h2]
      exact Bool.false_ne_true, rfl⟩

end CoordinateFolding

end Functoriality
