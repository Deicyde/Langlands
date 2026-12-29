/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.CoordinateRootSystem
public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.LinearAlgebra.Matrix.OrderedSignCover
import Functoriality.Lemmas.ChevalleyRealization
import TauCeti.Algebra.Lie.NormTwoShell.ChevalleyBasis

/-!
# Structure constants of simply laced root systems

In a simply laced root system all structure constants of a Chevalley basis are `±1`, and the signs can be given by a
formula. Let `C` be the Cartan matrix, so that the roots are the integral vectors `v` with `v ⬝ᵥ C *ᵥ v = 2`. Choose an
order of the nodes. The strictly lower triangular part of `C` for this order is a bilinear form `G` on `ℤⁿ` with
integral values (`Matrix.orderedSignForm` in TauCeti), and `ε(v, w) = (-1) ^ G v w` is a bimultiplicative sign with
`ε(v, w) ε(w, v) = (-1) ^ (v ⬝ᵥ C *ᵥ w)`. There is a Lie algebra over `ℤ` with root vectors `x_v` and the brackets
`⁅x_v, x_w⁆ = ε(v, w) x_{v + w}` if `v + w` is a root; TauCeti constructs it as the shell Lie algebra of `C`. In a
Chevalley basis one also wants `⁅e_v, e_{-v}⁆` to be the coroot vector of `v` without a sign, and this changes the signs
of the root vectors of some negative roots.

* `Functoriality.signedStructConst isRoot G` is the resulting table: `N(v, w) = ± ε(v, w)` if `v + w` is a root, and `0`
  otherwise. Lean can compute it from the coordinates, and there is no list of pairs of roots.
* `Functoriality.simplyLacedConstants`: these numbers are the structure constants of a Chevalley basis, for every simply
  laced Cartan matrix, every order `σ` of the nodes, and every function `G` with the parity of the triangular form.

The Jacobi identity comes from the shell Lie algebra of TauCeti, with the reordered Cartan matrix.
-/

@[expose] public section

open Function Matrix Module

namespace Functoriality

variable {n : ℕ}

/-- The sign of the root vector `e_v` of the Chevalley basis with respect to the root vector `x_v` with
`⁅x_v, x_w⁆ = ε(v, w) x_{v + w}`: it is `1` for a positive root, and `-(-1) ^ ht v` for a negative root. -/
def rootSign (v : Fin n → ℤ) : ℤ :=
  if 0 ≤ v then 1 else if (∑ i, v i) % 2 = 0 then -1 else 1

/-- **The structure constants of a simply laced root system**: if `v + w` is a root, then `N(v, w)` is the sign
`(-1) ^ G v w` times the signs `rootSign` of `v`, `w` and `v + w`, and otherwise `N(v, w) = 0`. Here `isRoot` is a test
for roots, and `G` has the parity of the triangular part of the Cartan matrix for an order of the nodes. -/
def signedStructConst (isRoot : (Fin n → ℤ) → Prop) [DecidablePred isRoot]
    (G : (Fin n → ℤ) → (Fin n → ℤ) → ℤ) (v w : Fin n → ℤ) : ℤ :=
  if isRoot (v + w) then rootSign v * rootSign w * rootSign (v + w) * (if G v w % 2 = 0 then 1 else -1) else 0

section Shell

variable {C : Matrix (Fin n) (Fin n) ℤ} (σ : Fin n ≃ Fin n)

/-- The reordered matrix. -/
private theorem dotProduct_submatrix (v w : Fin n → ℤ) :
    v ∘ σ ⬝ᵥ C.submatrix σ σ *ᵥ (w ∘ σ) = v ⬝ᵥ C *ᵥ w := by
  rw [submatrix_mulVec_equiv, comp_assoc, Equiv.self_comp_symm, comp_id, comp_equiv_dotProduct_comp_equiv]

/-- Roots in the reordered coordinates. -/
private theorem comp_mem_normTwoShell_iff {v : Fin n → ℤ} :
    v ∘ σ ∈ (C.submatrix σ σ).normTwoShell ↔ v ⬝ᵥ C *ᵥ v = 2 := by
  rw [mem_normTwoShell, dotProduct_submatrix]

/-- The parity of an integer as a sign. -/
private theorem ite_eq_negOnePow {z y : ℤ} (h : Even (z + y)) :
    (if z % 2 = 0 then 1 else -1 : ℤ) = (y.negOnePow : ℤ) := by
  rw [Int.even_iff] at h
  split_ifs with hz
  · rw [Int.negOnePow_even y (Int.even_iff.mpr (by omega)), Units.val_one]
  · rw [Int.negOnePow_odd y (Int.odd_iff.mpr (by omega)), Units.val_neg, Units.val_one]

/-- The ordered form of a root with itself has the parity of the height plus one. -/
private theorem even_sum_add_orderedSignForm (hC : C.PosDef) (hdiag : ∀ i, C i i = 2) {v : Fin n → ℤ}
    (hv : v ⬝ᵥ C *ᵥ v = 2) :
    Even (∑ i, v i + 1 + (C.submatrix σ σ).orderedSignForm (v ∘ σ) (v ∘ σ)) := by
  have h1 := orderedSignForm_add_orderedSignForm_swap (C.submatrix σ σ) (hC.isHermitian.isSymm.submatrix σ)
    (v ∘ σ) (v ∘ σ)
  have h2 : ∑ i, (v ∘ σ) i * (C.submatrix σ σ) i i * (v ∘ σ) i = 2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum, ← Equiv.sum_comp σ fun i ↦ 2 * (v i * v i)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hdiag]; ring
  have h3 : Even (∑ i, v i * v i - ∑ i, v i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.even_sum _ fun i _ ↦ by simpa [mul_sub] using Int.even_mul_pred_self (v i)
  rw [dotProduct_submatrix, hv, h2] at h1
  rw [Int.even_iff] at h3 ⊢
  omega

/-- The signs of the root vectors agree with those of the normalized basis of the shell Lie algebra. -/
private theorem rootSign_eq (hC : C.PosDef) (hdiag : ∀ i, C i i = 2) {v : Fin n → ℤ} (hv : v ⬝ᵥ C *ᵥ v = 2) :
    rootSign v = (ShellLieAlgebra.normalizationSign (C.submatrix σ σ) (v ∘ σ) : ℤ) := by
  have h0 : 0 ≤ v ∘ σ ↔ 0 ≤ v := ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  rw [rootSign]
  split_ifs with h h1
  · rw [ShellLieAlgebra.normalizationSign_of_nonneg (h0.mpr h), Units.val_one]
  all_goals
    have h2 := even_sum_add_orderedSignForm σ hC hdiag hv
    rw [ShellLieAlgebra.normalizationSign_of_not_nonneg (h0.not.mpr h), ← ite_eq_negOnePow h2]
    split_ifs <;> omega

variable {isRoot : (Fin n → ℤ) → Prop} [DecidablePred isRoot] {G : (Fin n → ℤ) → (Fin n → ℤ) → ℤ}

/-- The table agrees with the structure constants of the normalized basis of the shell Lie algebra. -/
private theorem signedStructConst_eq (hC : C.PosDef) (hdiag : ∀ i, C i i = 2)
    (hroot : ∀ v, isRoot v ↔ v ⬝ᵥ C *ᵥ v = 2)
    (hG : ∀ v w, Even (G v w + (C.submatrix σ σ).orderedSignForm (v ∘ σ) (w ∘ σ))) {v w : Fin n → ℤ}
    (hv : isRoot v) (hw : isRoot w) (hvw : isRoot (v + w)) :
    signedStructConst isRoot G v w =
      (ShellLieAlgebra.structureConstant (C.submatrix σ σ) (v ∘ σ) (w ∘ σ) : ℤ) := by
  rw [signedStructConst, ite_eq_left hvw, rootSign_eq σ hC hdiag ((hroot v).mp hv),
    rootSign_eq σ hC hdiag ((hroot w).mp hw), rootSign_eq σ hC hdiag ((hroot _).mp hvw), ite_eq_negOnePow (hG v w),
    ShellLieAlgebra.structureConstant_def]
  push_cast
  rfl

/-- The reordered matrix has an even diagonal. -/
private theorem even_submatrix_apply (hdiag : ∀ i, C i i = 2) (i : Fin n) : Even (C.submatrix σ σ i i) := by
  rw [submatrix_apply, hdiag]
  exact even_two

/-- The normalized basis of the shell Lie algebra realizes the table. -/
private noncomputable def shellRealization (hC : C.PosDef) (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hroot : ∀ v, isRoot v ↔ v ⬝ᵥ C *ᵥ v = 2)
    (hG : ∀ v w, Even (G v w + (C.submatrix σ σ).orderedSignForm (v ∘ σ) (w ∘ σ))) :
    letI := ShellLieAlgebra.lieRing (hC.submatrix σ.injective) (even_submatrix_apply σ hdiag)
    ChevalleyRealization (CoordinateRootSystem.ofPosDef C hC hdiag hoff).rootPairing
      (fun v w ↦ signedStructConst isRoot G v.1 w.1) (ShellLieAlgebra (C.submatrix σ σ)) :=
  letI := ShellLieAlgebra.lieRing (hC.submatrix σ.injective) (even_submatrix_apply σ hdiag)
  { cartan := ShellLieAlgebra.cartan _ ∘ₗ LinearMap.funLeft ℤ ℤ σ
    root v := ShellLieAlgebra.normalizedRoot _ ⟨v.1 ∘ σ, (comp_mem_normTwoShell_iff σ).mpr v.2⟩
    cartan_injective := (ShellLieAlgebra.cartan_injective _).comp
      (LinearMap.funLeft_injective_of_surjective _ _ _ σ.surjective)
    eq_zero_of_smul_root_eq_zero v m h := by
      rw [← ShellLieAlgebra.normalizedBasis_inr] at h
      exact ((smul_eq_zero.mp h).resolve_right (Basis.ne_zero _ _))
    cartan_lie_root y v := by
      change ⁅ShellLieAlgebra.cartan _ (y ∘ σ), _⁆ = _
      rw [ShellLieAlgebra.cartan_lie_normalizedRoot, dotProduct_submatrix, hC.isHermitian.isSymm.dotProduct_mulVec_comm,
        CoordinateRootSystem.toLinearMap_rootPairing, CoordinateRootSystem.root_rootPairing, dotProduct_mulVec]
      rfl
    root_lie_root_of_add_eq_zero v w h := by
      rw [CoordinateRootSystem.root_add_eq_zero_iff] at h
      refine ShellLieAlgebra.normalizedRoot_lie_normalizedRoot_of_add_eq_zero (hC.submatrix σ.injective)
        (even_submatrix_apply σ hdiag) (fun i j hij ↦ hoff _ _ (σ.injective.ne hij)) ?_
      exact congrArg (· ∘ σ) h
    root_lie_root_of_root_eq_add v w u h := by
      rw [CoordinateRootSystem.root_eq_add_iff] at h
      have hu : isRoot (v.1 + w.1) := (hroot _).mpr (h ▸ u.2)
      rw [signedStructConst_eq σ hC hdiag hroot hG ((hroot _).mpr v.2) ((hroot _).mpr w.2) hu]
      have hm : v.1 ∘ σ + w.1 ∘ σ ∈ (C.submatrix σ σ).normTwoShell :=
        (comp_mem_normTwoShell_iff σ (v := v.1 + w.1)).mpr (h ▸ u.2)
      refine (ShellLieAlgebra.normalizedRoot_lie_normalizedRoot_of_mem hm).trans ?_
      have hu' : (⟨u.1 ∘ σ, (comp_mem_normTwoShell_iff σ).mpr u.2⟩ : (C.submatrix σ σ).normTwoShell) = ⟨_, hm⟩ :=
        Subtype.ext (congrArg (· ∘ σ) h)
      rw [hu']
      rfl
    root_lie_root_of_notMem_of_add_ne_zero v w h h0 := by
      rw [CoordinateRootSystem.root_add_mem_range_iff] at h
      refine ShellLieAlgebra.normalizedRoot_lie_normalizedRoot_of_notMem_of_add_ne_zero ?_ ?_
      · exact fun h' ↦ h ((comp_mem_normTwoShell_iff σ).mp h')
      · refine fun h' ↦ h0 ((CoordinateRootSystem.root_add_eq_zero_iff _).mpr (funext fun i ↦ ?_))
        simpa using congrFun h' (σ.symm i) }

/-- In a simply laced root system, if the sum of two roots is a root, their difference is not. -/
private theorem chainBotCoeff_eq_zero (hC : C.PosDef) (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    {v w : (CoordinateRootSystem.ofPosDef C hC hdiag hoff).Root} (h : (v.1 + w.1) ⬝ᵥ C *ᵥ (v.1 + w.1) = 2) :
    (CoordinateRootSystem.ofPosDef C hC hdiag hoff).rootPairing.chainBotCoeff v w = 0 := by
  have := CoordinateRootSystem.isReduced_ofPosDef hC hdiag hoff
  refine CoordinateRootSystem.chainBotCoeff_eq _ h (by simpa using w.2) fun h' ↦ ?_
  have hv : v.1 ⬝ᵥ C *ᵥ v.1 = 2 := v.2
  have hw : w.1 ⬝ᵥ C *ᵥ w.1 = 2 := w.2
  have h' : (w.1 - (0 + 1) • v.1) ⬝ᵥ C *ᵥ (w.1 - (0 + 1) • v.1) = 2 := h'
  simp only [zero_add, one_smul, mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_add, add_dotProduct,
    dotProduct_add] at h h'
  omega

/-- **Structure constants of a simply laced root system.** Let `C` be a simply laced Cartan matrix, `σ` an ordering of
the nodes, and `G` a function on pairs of vectors with the parity of the ordered form of `C` for this ordering. Then the
table `signedStructConst` with the signs of `G` is a table of Chevalley structure constants. -/
@[no_expose]
noncomputable def simplyLacedConstants (hC : C.PosDef) (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0)
    (hroot : ∀ v, isRoot v ↔ v ⬝ᵥ C *ᵥ v = 2)
    (hG : ∀ v w, Even (G v w + (C.submatrix σ σ).orderedSignForm (v ∘ σ) (w ∘ σ))) :
    (CoordinateRootSystem.ofPosDef C hC hdiag hoff).rootPairing.ChevalleyConstants :=
  letI := ShellLieAlgebra.lieRing (hC.submatrix σ.injective) (even_submatrix_apply σ hdiag)
  (shellRealization σ hC hdiag hoff hroot hG).chevalleyConstants
    (fun v w h ↦ by
      rw [CoordinateRootSystem.root_add_mem_range_iff] at h
      exact ite_eq_right (mt (hroot _).mp h))
    (fun v w u h ↦ by
      rw [CoordinateRootSystem.root_eq_add_iff] at h
      have hu : isRoot (v.1 + w.1) := (hroot _).mpr (h ▸ u.2)
      rw [signedStructConst_eq σ hC hdiag hroot hG ((hroot _).mpr v.2) ((hroot _).mpr w.2) hu, Int.units_natAbs,
        chainBotCoeff_eq_zero hC hdiag hoff (h ▸ u.2)])
    fun v w u h ↦ by
      rw [CoordinateRootSystem.root_eq_add_iff] at h
      have hneg {v : Fin n → ℤ} (hv : isRoot v) : isRoot (-v) := by
        rw [hroot] at hv ⊢
        rwa [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      have hv := (hroot _).mpr v.2
      have hw := (hroot _).mpr w.2
      have hu : isRoot (v.1 + w.1) := (hroot _).mpr (h ▸ u.2)
      simp only [CoordinateRootSystem.coe_reflectionPerm_self]
      rw [signedStructConst_eq σ hC hdiag hroot hG hv hw hu,
        signedStructConst_eq σ hC hdiag hroot hG (hneg hv) (hneg hw) (by rw [← neg_add]; exact hneg hu)]
      exact congrArg Units.val (ShellLieAlgebra.structureConstant_neg_neg (hC.submatrix σ.injective)
        (even_submatrix_apply σ hdiag) (fun i j hij ↦ hoff _ _ (σ.injective.ne hij))
        ((comp_mem_normTwoShell_iff σ).mpr v.2) ((comp_mem_normTwoShell_iff σ).mpr w.2)
        ((comp_mem_normTwoShell_iff σ (v := v.1 + w.1)).mpr (h ▸ u.2)))

/-- The entries of the table `simplyLacedConstants`. -/
theorem simplyLacedConstants_structConst (hC : C.PosDef) (hdiag) (hoff) (hroot : ∀ v, isRoot v ↔ v ⬝ᵥ C *ᵥ v = 2)
    (hG : ∀ v w, Even (G v w + (C.submatrix σ σ).orderedSignForm (v ∘ σ) (w ∘ σ))) (v w) :
    (simplyLacedConstants σ hC hdiag hoff hroot hG).structConst v w = signedStructConst isRoot G v.1 w.1 :=
  (rfl)

end Shell

end Functoriality
