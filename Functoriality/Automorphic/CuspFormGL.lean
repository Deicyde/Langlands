/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import Functoriality.Automorphic.NormCharacter
public import Functoriality.Group.ParabolicGL
import Functoriality.Group.Character
import Functoriality.Group.ParabolicOrder
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Cusp forms and norm characters for `GL_n`

This file works out the definitions of `Functoriality.Automorphic.CuspForm` and
`Functoriality.Automorphic.NormCharacter` for the group `GL_n` over the global function field `F`.

* `ParabolicSubgroup.standardMaximal F n r` is the group of block upper triangular matrices with two diagonal blocks, of
  size `r` and `n - r`. The group `N` consists of the matrices with identity matrices as diagonal blocks. For
  `0 < r < n` this is a maximal proper parabolic subgroup (`ParabolicSubgroup.maximal_standardMaximal`), and every
  proper parabolic subgroup is contained in a conjugate of one of these
  (`ParabolicSubgroup.exists_le_smul_standardMaximal`).
* An automorphic form on `GL_n(𝔸)` is a cusp form exactly when its constant terms along these `n - 1` groups vanish
  (`isCuspForm_generalLinear_iff`).
* The norm characters of `GL_n(𝔸)` are the characters `g ↦ |det g| ^ s` for `s ∈ ℂ`
  (`mem_normCharacters_generalLinear_iff`).
-/

@[expose] public section

open TauCeti
open scoped NNReal RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### The standard maximal parabolic subgroups of `GL_n` -/

namespace ParabolicSubgroup

variable (F : Type) [Field F] (n : ℕ)

/-- The **standard maximal parabolic subgroup** of `GL_n` of type `(r, n - r)`: the group of block upper triangular
matrices with two diagonal blocks, of size `r` and `n - r`. -/
noncomputable def standardMaximal (r : ℕ) : ParabolicSubgroup (generalLinear F n) :=
  ofWeight F fun i ↦ if (i : ℕ) < r then 1 else 0

variable {F n} {r : ℕ} {A : Type} [CommRing A] [Algebra F A]

/-- The group `P(A)` consists of the invertible matrices whose lower left block, of size `(n - r) × r`, vanishes. -/
theorem mem_points_standardMaximal_iff {x : Points (generalLinear F n) A} :
    x ∈ (standardMaximal F n r).points A ↔
      ∀ i j : Fin n, (j : ℕ) < r → r ≤ i → (GeneralLinear.pointsMulEquiv n x).val i j = 0 := by
  refine mem_points_ofWeight_iff.trans (forall₂_congr fun i j ↦ ?_)
  rw [← not_lt]
  split_ifs with hi hj hj <;> simp [hi, hj]

/-- The group `N(A)` consists of the matrices whose entries outside of the upper right block, of size `r × (n - r)`, are
those of the identity matrix. -/
theorem mem_unipotentPoints_standardMaximal_iff {x : Points (generalLinear F n) A} :
    x ∈ (standardMaximal F n r).unipotentPoints A ↔ ∀ i j : Fin n, ((i : ℕ) < r → (j : ℕ) < r) →
      (GeneralLinear.pointsMulEquiv n x).val i j = (1 : Matrix (Fin n) (Fin n) A) i j := by
  refine mem_unipotentPoints_ofWeight_iff.trans (forall₂_congr fun i j ↦ ?_)
  split_ifs with hi hj hj <;> simp [hi, hj]

/-- The elementary matrix `1 + E i j` lies in the parabolic subgroup of the weights `w` exactly when `w j ≤ w i`. -/
private theorem transvection_mem_points_ofWeight_iff {w : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j) :
    (GeneralLinear.pointsMulEquiv n).symm (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j (1 : F))
      (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact one_ne_zero)) ∈ (ofWeight F w).points F ↔ w j ≤ w i := by
  rw [mem_points_ofWeight_iff, MulEquiv.apply_symm_apply]
  refine ⟨fun h ↦ ?_, fun h a b hab ↦ ?_⟩
  · by_contra! hlt
    simpa [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.transvection, hij] using h i j hlt
  · have h1 : a ≠ b := fun e ↦ hab.ne (congrArg w e)
    have h2 : ¬ (i = a ∧ j = b) := fun ⟨e, e'⟩ ↦ (e ▸ e' ▸ h).not_gt hab
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.transvection, h1, h2]

/-- The parabolic subgroup of the weights `w` is proper exactly when `w` is not constant. -/
theorem ofWeight_lt_top_iff {w : Fin n → ℤ} : ofWeight F w < ⊤ ↔ ∃ i j, w i < w j := by
  rw [lt_top_iff_not_top_le, le_iff_points_le]
  refine ⟨fun h ↦ ?_, fun ⟨i, j, hij⟩ h ↦ ?_⟩
  · by_contra! hw
    exact h fun A _ _ x _ ↦ mem_points_ofWeight_iff.2 fun i j hij ↦ ((hw i j).not_gt hij).elim
  · have hne : i ≠ j := fun h ↦ hij.ne (congrArg w h)
    exact ((transvection_mem_points_ofWeight_iff hne).1 (h F (by rw [points_top]; trivial))).not_gt hij

/-- The standard maximal parabolic subgroups for `0 < r < n` are proper. -/
theorem standardMaximal_lt_top (h0 : 0 < r) (hr : r < n) : standardMaximal F n r < ⊤ :=
  ofWeight_lt_top_iff.2 ⟨⟨r, hr⟩, ⟨0, h0.trans hr⟩, by simp [h0]⟩

/-- If the weights `w` decrease and are not constant, then there is a place `r` where they jump. -/
private theorem exists_forall_lt_of_antitone {w : Fin n → ℤ} (hw : Antitone w) (h : ∃ i j, w i < w j) :
    ∃ r, 0 < r ∧ r < n ∧ ∀ i j : Fin n, (j : ℕ) < r → r ≤ i → w i < w j := by
  obtain ⟨i, j, hij⟩ := h
  obtain _ | n := n
  · exact i.elim0
  obtain ⟨r, hr⟩ : ∃ r : Fin n, w r.succ < w r.castSucc := by
    by_contra! h
    exact hij.not_ge ((le_total i j).elim (fun h' ↦ hw h') fun h' ↦ Fin.monotone_iff_le_succ.2 h h')
  exact ⟨r + 1, r.val.succ_pos, by omega, fun i j hj hi ↦
    (hw (show r.succ ≤ i from hi)).trans_lt (hr.trans_le (hw (show j ≤ r.castSucc from Nat.le_of_lt_succ hj)))⟩

/-- **The standard maximal parabolic subgroups are maximal** among the proper parabolic subgroups, for `0 < r < n`. -/
theorem maximal_standardMaximal (h0 : 0 < r) (hr : r < n) : Maximal (· < ⊤) (standardMaximal F n r) := by
  refine ⟨standardMaximal_lt_top h0 hr, fun P hP hle ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h0.trans hr).ne'
  -- `P` contains the upper triangular matrices, so it is given by decreasing weights `w`
  have hB : P.ideal ≤ GeneralLinear.UpperTriangular.definingHopfIdeal F (n + 1) := by
    refine (le_def.1 hle).trans (ideal_ofWeight.trans_le ?_)
    refine GeneralLinear.weightParabolicDefiningHopfIdeal_le_upperTriangular_definingHopfIdeal F fun i j hij ↦ ?_
    split_ifs <;> omega
  have : Algebra.Smooth F (CommHopfAlgCat.quotient (generalLinear F (n + 1)).obj P.ideal) := P.smooth_group
  have : IsReduced (CommHopfAlgCat.quotient (generalLinear F (n + 1)).obj P.ideal) := isReduced_of_smooth F _
  obtain ⟨w, hw, hPw⟩ := GeneralLinear.exists_antitone_eq_weightParabolicDefiningHopfIdeal hB
  replace hPw : P.ideal = (ofWeight F w).ideal := hPw.trans ideal_ofWeight.symm
  -- there is a place `s` where the weights jump
  obtain ⟨s, hs0, hsn, hs⟩ := exists_forall_lt_of_antitone hw <| (ofWeight_lt_top_iff (F := F)).1 <|
    (lt_top_iff_ideal_ne_bot _).2 (hPw ▸ (lt_top_iff_ideal_ne_bot _).1 hP)
  have hpoints (A : Type) [CommRing A] [Algebra F A] : P.points A = (ofWeight F w).points A :=
    ideal_eq_iff_points_eq.1 hPw A
  -- the elementary matrix `1 + E s (s - 1)` shows that `s = r`
  have hsr : s = r := by
    by_contra hsr
    have hne : (⟨s, hsn⟩ : Fin (n + 1)) ≠ ⟨s - 1, by omega⟩ := by simp; omega
    have h := le_iff_points_le.1 hle F ((transvection_mem_points_ofWeight_iff hne).2 (by simp; split_ifs <;> omega))
    rw [hpoints, transvection_mem_points_ofWeight_iff hne] at h
    exact h.not_gt (hs _ _ (Nat.sub_lt hs0 one_pos) le_rfl)
  subst hsr
  refine le_iff_points_le.2 fun A _ _ x hx ↦ mem_points_standardMaximal_iff.2 fun i j hj hi ↦ ?_
  rw [hpoints] at hx
  exact mem_points_ofWeight_iff.1 hx i j (hs i j hj hi)

/-- Conjugation by the inverse of a permutation matrix permutes the entries. -/
private theorem pointsMulEquiv_conj_permutationGL (σ : Equiv.Perm (Fin n)) (x : Points (generalLinear F n) A)
    (i j : Fin n) :
    let s := AlgHom.mapValue (Algebra.ofId F A) ((GeneralLinear.pointsMulEquiv n).symm (permutationGL σ))
    (GeneralLinear.pointsMulEquiv n (s⁻¹ * x * s)).val i j = (GeneralLinear.pointsMulEquiv n x).val (σ i) (σ j) := by
  intro s
  have hs : GeneralLinear.pointsMulEquiv n s = permutationGL σ := by
    refine (GeneralLinear.pointsMulEquiv_mapValue _ _ _).trans ?_
    rw [MulEquiv.apply_symm_apply]
    exact map_permutationGL _ _
  rw [map_mul, map_mul, map_inv, hs, coe_permutationGL_inv_mul_mul_permutationGL_apply]

/-- **Every proper parabolic subgroup of `GL_n` is contained in a conjugate of a standard maximal one**, and it contains
the group `N` of this conjugate. -/
theorem exists_le_smul_standardMaximal {Q : ParabolicSubgroup (generalLinear F n)} (hQ : Q < ⊤) :
    ∃ r, 0 < r ∧ r < n ∧ ∃ γ : Points (generalLinear F n) F,
      Q ≤ γ • standardMaximal F n r ∧ Q.unipotentIdeal ≤ (γ • standardMaximal F n r).unipotentIdeal := by
  obtain ⟨g, w, rfl⟩ := Q.exists_eq_smul_ofWeight
  have hw : ofWeight F w < ⊤ := by
    refine (lt_top_iff_ideal_ne_bot _).2 fun h ↦ (lt_top_iff_ideal_ne_bot _).1 hQ ?_
    rw [ideal_smul, h, ← ideal_top, ← ideal_smul, smul_top]
  -- after a permutation the weights decrease, and there is a place `r` where they jump
  let σ := Tuple.sortDesc w
  obtain ⟨r, h0, hr, h⟩ := exists_forall_lt_of_antitone (Tuple.antitone_sortDesc w) <|
    let ⟨i, j, hij⟩ := ofWeight_lt_top_iff.1 hw
    ⟨σ.symm i, σ.symm j, by simpa [σ] using hij⟩
  refine ⟨r, h0, hr, g * (GeneralLinear.pointsMulEquiv n).symm (permutationGL σ), ?_, ?_⟩
  · rw [mul_smul, le_def, ideal_smul, ideal_smul _ g]
    refine HopfIdeal.conjugate_mono g (le_def.1 (le_iff_points_le.2 fun A _ _ x hx ↦ ?_))
    rw [mem_points_smul_iff, mem_points_standardMaximal_iff]
    intro i j hj hi
    rw [pointsMulEquiv_conj_permutationGL]
    exact mem_points_ofWeight_iff.1 hx _ _ (h i j hj hi)
  · rw [mul_smul, unipotentIdeal_smul, unipotentIdeal_smul _ g]
    refine HopfIdeal.conjugate_mono g (unipotentIdeal_le_iff_unipotentPoints_le.2 fun A _ _ x hx ↦ ?_)
    rw [mem_unipotentPoints_smul_iff, mem_unipotentPoints_standardMaximal_iff] at hx
    refine mem_unipotentPoints_ofWeight_iff.2 fun i j hij ↦ ?_
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    rw [← pointsMulEquiv_conj_permutationGL, hx i j fun hi ↦ ?_]
    · simp [Matrix.one_apply]
    · by_contra! hj
      exact hij.not_gt (h j i hi hj)

end ParabolicSubgroup

/-! ### Cusp forms and norm characters -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {n : ℕ}
  {φ : Points (generalLinear F n) (Adele k F) → ℂ}

/-- **Cusp forms on `GL_n(𝔸)`**: an automorphic form is a cusp form exactly when its constant terms along the `n - 1`
groups of block upper triangular matrices with two diagonal blocks vanish. -/
theorem isCuspForm_generalLinear_iff : IsCuspForm φ ↔ IsAutomorphicForm φ ∧
    ∀ r, 0 < r → r < n → (ParabolicSubgroup.standardMaximal F n r).constantTerm φ = 0 := by
  refine (isCuspForm_iff_forall_mem (S := {P | ∃ r, 0 < r ∧ r < n ∧ P = .standardMaximal F n r}) ?_ ?_).trans
    (and_congr_right' ⟨fun h r h0 hr ↦ h _ ⟨r, h0, hr, rfl⟩, ?_⟩)
  · rintro _ ⟨r, h0, hr, rfl⟩
    exact ParabolicSubgroup.standardMaximal_lt_top h0 hr
  · intro Q hQ
    obtain ⟨r, h0, hr, γ, -, h⟩ := ParabolicSubgroup.exists_le_smul_standardMaximal hQ
    exact ⟨_, ⟨r, h0, hr, rfl⟩, γ, h⟩
  · rintro h _ ⟨r, h0, hr, rfl⟩
    exact h r h0 hr

/-- **The norm characters of `GL_n(𝔸)`** are the characters `g ↦ |det g| ^ s` for `s ∈ ℂ`. -/
theorem mem_normCharacters_generalLinear_iff {ν : Points (generalLinear F n) (Adele k F) →* ℂˣ} :
    ν ∈ normCharacters k (generalLinear F n) ↔ ∃ s : ℂ, ∀ g,
      (ν g : ℂ) = (((Idele.absoluteValue (GeneralLinear.pointsMulEquiv n g).det : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [mem_normCharacters_iff_exists_normCharacter_eq exists_eq_determinantGroupLike_zpow]
  refine exists_congr fun s ↦ ⟨?_, fun h ↦ MonoidHom.ext fun g ↦ Units.ext ?_⟩
  · rintro rfl g
    rw [coe_normCharacter_apply, characterValue_determinantGroupLike]
  · rw [h, coe_normCharacter_apply, characterValue_determinantGroupLike]

end Functoriality
