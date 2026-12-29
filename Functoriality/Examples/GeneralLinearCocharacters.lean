/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
public import Functoriality.Local.Satake
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# The cocharacters of `GL_n` over a completion

The definition of `IsSatakeParameter` compares the values of an unramified character of a Borel subgroup `B(F_v)` at
dominant cocharacters over `F_v` with the values of a point of the dual torus at cocharacters `y ∈ ℤⁿ` of the root
datum. This file works out for `GL_n` and the upper triangular matrices which cocharacters are dominant, and to which
`y` they are conjugate.

* `generalLinearCocharacter v y` is the cocharacter `t ↦ diag(t ^ y₁, …, t ^ yₙ)` over `F_v`. Its values are described
  by `pointsMulEquiv_generalLinearCocharacter_eval`.
* `isTorusCocharacterValue_generalLinear_iff`: the value at `c` of the cocharacter `y` of the root datum is the matrix
  `diag(c ^ y₁, …, c ^ yₙ)`.
* `isConjugateTo_generalLinearCocharacter_iff`: the cocharacter `generalLinearCocharacter v y` is conjugate to `y'`
  exactly if `y'` is a permutation of `y`.
* `isDominantCoweight_generalLinear_iff` and `isDominant_generalLinearCocharacter_iff`: both the element `y` of the root
  datum and the cocharacter over `F_v` are dominant exactly if `y₁ ≥ ⋯ ≥ yₙ`. So the two conditions of the definition
  agree, with the same sign.
* `LocalCocharacter.IsDominant.generalLinearBorelDiagonal_eq`: if any dominant cocharacter over `F_v`, with values in
  `B`, is conjugate to a dominant `y`, then the diagonal of its value at `c` is `(c ^ y₁, …, c ^ yₙ)`. An unramified
  character of `B(F_v)` sees only the diagonal, so in the definition it is enough to consider the cocharacters
  `generalLinearCocharacter v y`.

A dominant cocharacter over `F_v` has upper triangular values, but these need not be diagonal. The diagonal entries are
powers `t ^ wᵢ` of the coordinate, because they are group-like elements of the ring of Laurent polynomials. The
exponents satisfy `w₁ ≥ ⋯ ≥ wₙ`: the condition that the matrix `1 + E_ij` with `i < j` belongs to the parabolic subgroup
of the cocharacter says that `t ^ (wᵢ - wⱼ)` has no pole at `t = 0`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

/-- The cocharacter `t ↦ diag(t ^ y₁, …, t ^ yₙ)` of `GL_n` over the completion `F_v`. -/
noncomputable def generalLinearCocharacter (v : Place k F) (y : Fin n → ℤ) : LocalCocharacter (generalLinear F n) v :=
  (GeneralLinear.weightCocharacter (R := F) y).baseChangeCocharacter v.Completion

/-- The value of the cocharacter `y` at `c` is the diagonal matrix with the entries `c ^ y i`. -/
theorem pointsMulEquiv_generalLinearCocharacter_eval (y : Fin n → ℤ) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) :
    GeneralLinear.pointsMulEquiv n ((generalLinearCocharacter v y).eval Ω c) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ c ^ y i := by
  have h : (generalLinearCocharacter v y).eval Ω c =
      Cocharacter.pointsHom Ω (GeneralLinear.weightCocharacter (R := F) y) c :=
    (MulEquiv.symm_apply_eq _).mpr (Cocharacter.baseChangePointsMulEquiv_pointsHom _ _).symm
  rw [h]
  exact (GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter y c).trans
    (congrArg _ (funext fun i ↦ GeneralLinear.weightDiagonalUnits_apply ..))

/-- The value of the cocharacter `y` at `c ∈ F_vˣ` is the element `diag(c ^ y₁, …, c ^ yₙ)` of the Borel subgroup. -/
theorem generalLinearCocharacter_eval (y : Fin n → ℤ) (c : v.Completionˣ) :
    (generalLinearCocharacter v y).eval v.Completion c = generalLinearBorelTorus n v fun i ↦ c ^ y i := by
  refine (generalLinearPoints F n v.Completion).injective ?_
  rw [coe_generalLinearBorelTorus, generalLinearPoints_apply, pointsMulEquiv_generalLinearCocharacter_eval]
  exact ((generalLinearPoints F n v.Completion).apply_symm_apply _).symm

/-- The parabolic subgroup over `F_v` that belongs to the cocharacter `y` is the base change of the one over `F` for the
weights `y₁, …, yₙ` of the coordinates. -/
private theorem parabolicDefiningHopfIdeal_generalLinearCocharacter (y : Fin n → ℤ) :
    Cocharacter.parabolicDefiningHopfIdeal (generalLinearCocharacter v y) = CommHopfAlgCat.baseChangeHopfIdeal
      (K := v.Completion) (GeneralLinear.weightParabolicDefiningHopfIdeal F y) := by
  rw [generalLinearCocharacter, ← Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    GeneralLinear.Dynamic.parabolicDefiningHopfIdeal_weightCocharacter]

/-- The value of a character at a point of a torus is multiplicative in the character. -/
private noncomputable def torusCharacterValueHom {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) (i : PlaceEmbedding v)
    (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) :
    Multiplicative X →* AlgebraicClosure v.Completion where
  toFun χ := torusCharacterValue D i χ.toAdd t
  map_one' := by simp [torusCharacterValue]
  map_mul' χ χ' := by simp [torusCharacterValue]

/-- The character `e_a` of the diagonal torus has the value `p_aa` at a point `p` of the torus. -/
private theorem torusCharacterValue_generalLinear {i : PlaceEmbedding v}
    {t : WithConv (CommHopfAlgCat.quotient (generalLinear F n).obj (generalLinearRootData F n).torus →ₐ[F]
      AlgebraicClosure v.Completion)} (a : Fin n) :
    torusCharacterValue (generalLinearRootData F n) i (Finsupp.single (ULift.up a) 1) t =
      (GeneralLinear.pointsMulEquiv n (BialgHom.mapDomain
        (CommHopfAlgCat.mkQuotient (generalLinear F n).obj (generalLinearRootData F n).torus).hom t)).val a a := by
  rw [torusCharacterValue, generalLinearRootData_characterEquiv_single_val, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, ← generalLinear_ofConv_genericMatrix, BialgHom.mapDomain_apply_apply]

/-- The value of the cocharacter `y` of the diagonal torus at `c` is `diag(c ^ y₁, …, c ^ yₙ)`. -/
theorem isTorusCocharacterValue_generalLinear_iff {i : PlaceEmbedding v} {y : ULift.{0} (Fin n) → ℤ}
    {c : (AlgebraicClosure v.Completion)ˣ} {p : Points (generalLinear F n) (AlgebraicClosure v.Completion)} :
    IsTorusCocharacterValue (generalLinearRootData F n) i y c p ↔
      GeneralLinear.pointsMulEquiv n p = Matrix.GeneralLinearGroup.diagonal fun j ↦ c ^ y (ULift.up j) := by
  have hy (a : Fin n) : (generalLinearRootData F n).rootDatum.toLinearMap (Finsupp.single (ULift.up a) 1) y =
      y (ULift.up a) := by
    simp [generalLinearRootData_toLinearMap_apply, Finsupp.single_apply]
  -- a point is diagonal exactly if it comes from the torus
  have hp : p ∈ Set.range (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient (generalLinear F n).obj
      (generalLinearRootData F n).torus).hom) ↔ (GeneralLinear.pointsMulEquiv n p).val.IsDiag := by
    rw [CommHopfAlgCat.range_mapDomain_mkQuotient, generalLinearRootData_torus]
    exact GeneralLinear.mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff F n (AlgebraicClosure v.Completion) p
  constructor
  · rintro ⟨t, rfl, ht⟩
    refine Matrix.GeneralLinearGroup.ext fun a b ↦ ?_
    rw [Matrix.GeneralLinearGroup.coe_diagonal_apply]
    obtain rfl | hab := eq_or_ne a b
    · rw [← torusCharacterValue_generalLinear, ht, hy]
      simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact hp.mp ⟨t, rfl⟩ hab
  · intro h
    obtain ⟨t, rfl⟩ := hp.mpr (by
      rw [h]
      exact Matrix.isDiag_diagonal _)
    -- both sides are multiplicative in the character, so it suffices to compare the values at the characters `e_a`
    let f : Multiplicative (ULift.{0} (Fin n) →₀ ℤ) →* (AlgebraicClosure v.Completion)ˣ :=
      (torusCharacterValueHom (generalLinearRootData F n) i t).toHomUnits
    let g : Multiplicative (ULift.{0} (Fin n) →₀ ℤ) →* (AlgebraicClosure v.Completion)ˣ :=
      (zpowersHom _ c).comp (AddMonoidHom.toMultiplicative
        ((generalLinearRootData F n).rootDatum.toLinearMap.flip y).toAddMonoidHom)
    have hfg : f = g := freeAbelianCharEquiv.injective (funext fun a ↦ Units.ext ?_)
    · exact ⟨t, rfl, fun χ ↦ congrArg Units.val (DFunLike.congr_fun hfg (Multiplicative.ofAdd χ))⟩
    · rw [freeAbelianCharEquiv_apply, freeAbelianCharEquiv_apply]
      refine (torusCharacterValue_generalLinear a.down).trans ?_
      rw [h, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_eq, ← hy a.down]
      rfl

/-- The powers of an element of order one, in the algebraic closure of `F_v`, are distinct. -/
private theorem zpow_injective_of_ord_eq_one {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    Function.Injective fun m : ℤ ↦
      (Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom ϖ) ^ m := by
  intro m m' h
  have h' : ϖ ^ m = ϖ ^ m' := Units.map_injective (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
    (by simpa only [map_zpow] using h)
  simpa [Place.ord_zpow, hϖ] using congrArg (fun u : v.Completionˣ ↦ v.completionPlace.ord (u : v.Completion)) h'

/-- **The conjugacy classes of cocharacters of `GL_n`**: the cocharacter `diag(t ^ y₁, …, t ^ yₙ)` over `F_v` is
conjugate to the cocharacter `y'` of the diagonal torus exactly if `y'` is a permutation of `y`. -/
theorem isConjugateTo_generalLinearCocharacter_iff {y : Fin n → ℤ} {i : PlaceEmbedding v} {y' : ULift.{0} (Fin n) → ℤ} :
    (generalLinearCocharacter v y).IsConjugateTo (generalLinearRootData F n) i y' ↔
      ∃ s : Equiv.Perm (Fin n), ∀ j, y' (ULift.up j) = y (s j) := by
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : v.Completionˣ, v.completionPlace.ord (ϖ : v.Completion) = 1 := by
    obtain ⟨x, hx, h⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    exact ⟨.mk0 x hx, h⟩
  constructor
  · rintro ⟨g, hg⟩
    have h := isTorusCocharacterValue_generalLinear_iff.mp
      (hg (Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom ϖ))
    rw [map_mul, map_mul, map_inv, pointsMulEquiv_generalLinearCocharacter_eval] at h
    obtain ⟨s, hs⟩ := isConj_diagonal_generalLinear_iff.mp (isConj_iff.mpr ⟨_, h⟩)
    exact ⟨s, fun j ↦ zpow_injective_of_ord_eq_one hϖ (congrFun hs j)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨P, hP⟩ := exists_conj_diagonal_generalLinear_eq_comp (AlgebraicClosure v.Completion) s
    refine ⟨(GeneralLinear.pointsMulEquiv n).symm P, fun c ↦ isTorusCocharacterValue_generalLinear_iff.mpr ?_⟩
    rw [map_mul, map_mul, map_inv, pointsMulEquiv_generalLinearCocharacter_eval, MulEquiv.apply_symm_apply, hP]
    simp only [hs, Function.comp_def]

/-- A cocharacter `y` of the diagonal torus is dominant for the simple roots `e_i - e_{i+1}` exactly if
`y₁ ≥ ⋯ ≥ yₙ`. -/
theorem isDominantCoweight_generalLinear_iff {y : ULift.{0} (Fin n) → ℤ} :
    IsDominantCoweight (generalLinearRootData F n) y ↔ Antitone fun j : Fin n ↦ y (ULift.up j) := by
  have h (p : GeneralLinear.DiagonalRootIndex.{0} n) : (generalLinearRootData F n).rootDatum.toLinearMap
      ((generalLinearRootData F n).rootDatum.root p) y = y p.val.1 - y p.val.2 :=
    GeneralLinear.diagonalRootDatum_root'_apply p y
  simp only [IsDominantCoweight, mem_support_generalLinearRootData_base_iff, h, sub_nonneg]
  cases n with
  | zero => exact iff_of_true (fun p ↦ isEmptyElim p.val.1.down) fun a ↦ isEmptyElim a
  | succ r =>
    rw [Fin.antitone_iff_succ_le]
    refine ⟨fun h i ↦ h ⟨(ULift.up i.castSucc, ULift.up i.succ), ?_⟩ (by simp), fun h p hp ↦ ?_⟩
    · simp [Fin.ext_iff]
    · obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩ := p
      have hp' : (a : ℕ) + 1 = b := hp
      obtain ⟨i, rfl⟩ : ∃ i : Fin r, a = i.castSucc := ⟨⟨a, by omega⟩, rfl⟩
      obtain rfl : b = i.succ := Fin.ext hp'.symm
      exact h i

/-- The diagonal entries of a cocharacter with values in the upper triangular matrices are powers of the coordinate. -/
private theorem exists_eq_T {l : LocalCocharacter (generalLinear F n) v}
    (hl : ∀ i j, j < i → l (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) = 0) (a : Fin n) :
    ∃ w : ℤ, l (1 ⊗ₜ GeneralLinear.genericMatrix F n a a) = LaurentPolynomial.T w := by
  -- the same cocharacter for the coordinate ring of `GL_n` over `F_v`
  let e := GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv F v.Completion n
  let l' : GeneralLinear.coordinateHopfAlgebra v.Completion n →ₐc[v.Completion] LaurentPolynomial v.Completion :=
    l.comp e.symm.toBialgHom
  have hl' (i j) : l' (GeneralLinear.genericMatrix v.Completion n i j) =
      l (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) := by
    refine congrArg l (e.symm_apply_eq.mpr ?_)
    rw [GeneralLinear.genericMatrix_apply, GeneralLinear.genericMatrix_apply]
    exact (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X ..).symm
  -- the diagonal entries are group-like
  have hΔ := congrFun₂ (GeneralLinear.map_comul_map_genericMatrix l') a a
  have hε := congrFun₂ (GeneralLinear.map_counit_map_genericMatrix l') a a
  simp only [Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, hl'] at hΔ hε
  have h₀ (b : Fin n) (_ : b ∈ Finset.univ) (hb : b ≠ a) :
      Algebra.TensorProduct.includeLeft (R := v.Completion) (S := v.Completion)
          (l (1 ⊗ₜ GeneralLinear.genericMatrix F n a b)) *
        Algebra.TensorProduct.includeRight (l (1 ⊗ₜ GeneralLinear.genericMatrix F n b a)) = 0 := by
    obtain h | h := hb.lt_or_gt
    · rw [hl a b h, map_zero, zero_mul]
    · rw [hl b a h, map_zero, mul_zero]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) h₀] at hΔ
  obtain ⟨w, hw⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.mp
    ⟨hε.trans (Matrix.one_apply_eq a), by simpa using hΔ⟩
  exact ⟨w, hw.symm⟩

/-- The coordinate functions below the diagonal vanish on the upper triangular matrices. -/
private theorem one_tmul_genericMatrix_mem {i j : Fin n} (hij : j < i) :
    (1 : v.Completion) ⊗ₜ[F] GeneralLinear.genericMatrix F n i j ∈ generalLinearBorel n v := by
  refine CommHopfAlgCat.tmul_mem_baseChangeHopfIdeal _ ?_
  rw [← HopfIdeal.mem_toIdeal, GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
  exact Ideal.subset_span ((GeneralLinear.UpperTriangular.mem_definingRelationSet_iff ..).mpr
    ⟨i, j, hij, GeneralLinear.genericMatrix_apply ..⟩)

/-- If a cocharacter with the diagonal entries `t ^ wᵢ` is dominant for the upper triangular matrices, then
`w₁ ≥ ⋯ ≥ wₙ`: conjugation by its value at `t` multiplies the entry at `(i, j)` of `1 + E_ij` by `t ^ (wᵢ - wⱼ)`. -/
private theorem le_of_isDominant {l : LocalCocharacter (generalLinear F n) v}
    (hl : l.IsDominant (generalLinearBorel n v)) {w : Fin n → ℤ}
    (hw : ∀ a, l (1 ⊗ₜ GeneralLinear.genericMatrix F n a a) = LaurentPolynomial.T (w a)) {i j : Fin n} (hij : i < j) :
    w j ≤ w i := by
  let R := LaurentPolynomial v.Completion
  -- the matrix of a point with values in the Laurent polynomials
  let M : WithConv ((localGroup (generalLinear F n) v).obj →ₐ[v.Completion] R) ≃* GL (Fin n) R :=
    (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := (generalLinear F n).obj)
      (R := R)).symm.trans (GeneralLinear.pointsMulEquiv n)
  have hM (p a b) : (M p).val a b = p.ofConv (1 ⊗ₜ GeneralLinear.genericMatrix F n a b) := by
    refine (generalLinear_ofConv_genericMatrix _ a b).symm.trans ?_
    exact AlgHom.baseChangePointsMulEquiv_symm_apply _ _
  let L := M (Cocharacter.genericPoint v.Completion l)
  have hL (a b) : L.val a b = l (1 ⊗ₜ GeneralLinear.genericMatrix F n a b) := by
    rw [hM, BialgHom.genericPoint_self]
    rfl
  -- the point `1 + E_ij` of the Borel subgroup
  let p : Points (generalLinear F n) v.Completion :=
    (GeneralLinear.pointsMulEquiv n).symm (transvectionUnit hij.ne 1)
  have hp : p ∈ closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) := by
    rw [mem_closedSubgroupPoints_generalLinearBorel_iff, generalLinearPoints_apply, MulEquiv.apply_symm_apply,
      UpperTriangularGroup.mem_iff, coe_transvectionUnit_eq_one_add_single]
    intro a b (hab : b < a)
    rw [Matrix.add_apply, Matrix.one_apply_ne hab.ne', zero_add]
    exact Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact hab.not_gt hij)
  have hx : localPointsEquiv (generalLinear F n) v p ∈ Cocharacter.parabolic v.Completion l := by
    rw [closedSubgroupPoints, Subgroup.mem_comap, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hp
    rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact fun b hb ↦ hp b (hl.parabolic_le hb)
  have hc := Cocharacter.mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp hx
    (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) (w i - w j)
  have hMp : M (Cocharacter.constPoint v.Completion (localPointsEquiv (generalLinear F n) v p)) =
      transvectionUnit hij.ne 1 := by
    refine Matrix.GeneralLinearGroup.ext fun a b ↦ ?_
    rw [hM, Cocharacter.constPoint_ofConv_apply]
    have h : (localPointsEquiv (generalLinear F n) v p).ofConv (1 ⊗ₜ GeneralLinear.genericMatrix F n a b) =
        (1 + Matrix.single i j (1 : v.Completion)) a b := by
      rw [← coe_transvectionUnit_eq_one_add_single hij.ne, ←
        (GeneralLinear.pointsMulEquiv (R := F) (A := v.Completion) n).apply_symm_apply (transvectionUnit hij.ne 1),
        ← generalLinear_ofConv_genericMatrix]
      simp [localPointsEquiv, p]
    rw [h, coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.add_apply, map_add]
    simp [Matrix.one_apply, Matrix.single_apply, apply_ite LaurentPolynomial.C]
  have hval : (Cocharacter.conjugate v.Completion l (localPointsEquiv (generalLinear F n) v p)).ofConv
      (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) = LaurentPolynomial.T (w i - w j) := by
    have hLB : L ∈ upperTriangularGroup (Fin n) R := UpperTriangularGroup.mem_iff.mpr fun a b hab ↦
      (hL a b).trans (hl.apply_eq_zero _ (one_tmul_genericMatrix_mem hab))
    have hj : L.val j j * (L⁻¹).val j j = 1 := by
      have h := congrArg Units.val (congrFun ((map_mul UpperTriangularGroup.diag ⟨L, hLB⟩ ⟨L, hLB⟩⁻¹).symm.trans
        ((congrArg _ (mul_inv_cancel _)).trans (map_one _))) j)
      rwa [Pi.mul_apply, Units.val_mul, UpperTriangularGroup.diag_apply_val, UpperTriangularGroup.diag_apply_val] at h
    rw [← hM, Cocharacter.conjugate_apply, map_mul, map_mul, map_inv, hMp]
    rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_add, mul_one, add_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.add_apply, Matrix.one_apply_ne hij.ne, zero_add,
      Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb ↦ by
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul], Matrix.mul_single_apply_same, mul_one]
    rw [hL, hw] at hj ⊢
    calc _ = LaurentPolynomial.T (w i - w j) * (LaurentPolynomial.T (w j) * (L⁻¹).val j j) := by
          rw [← mul_assoc, ← LaurentPolynomial.T_add, sub_add_cancel]
      _ = _ := by rw [hj, mul_one]
  rw [hval] at hc
  by_contra h
  simpa using hc (by omega)

/-- The matrix entries of the value of a cocharacter at `c`. -/
private theorem pointsMulEquiv_eval_apply (l : LocalCocharacter (generalLinear F n) v) (Ω : Type) [CommRing Ω]
    [Algebra F Ω] [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) (a b : Fin n) :
    (GeneralLinear.pointsMulEquiv n (l.eval Ω c)).val a b =
      laurentEval (R := v.Completion) c (l (1 ⊗ₜ GeneralLinear.genericMatrix F n a b)) := by
  refine (generalLinear_ofConv_genericMatrix _ a b).symm.trans
    ((AlgHom.baseChangePointsMulEquiv_symm_apply _ _).trans ?_)
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply]

/-- **The dominant cocharacters of `GL_n`**: a cocharacter over `F_v` that is dominant for the upper triangular matrices
has upper triangular values, whose diagonal entries at `c` are `c ^ w₁, …, c ^ wₙ` with `w₁ ≥ ⋯ ≥ wₙ`. -/
theorem LocalCocharacter.IsDominant.exists_antitone_generalLinear {l : LocalCocharacter (generalLinear F n) v}
    (hl : l.IsDominant (generalLinearBorel n v)) : ∃ w : Fin n → ℤ, Antitone w ∧
      ∀ (Ω : Type) [CommRing Ω] [Algebra F Ω] [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ),
        (GeneralLinear.pointsMulEquiv n (l.eval Ω c)).val.IsUpperTriangular ∧
          ∀ a, (GeneralLinear.pointsMulEquiv n (l.eval Ω c)).val a a = ((c ^ w a : Ωˣ) : Ω) := by
  have h₀ (i j : Fin n) (hij : j < i) : l (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) = 0 :=
    hl.apply_eq_zero _ (one_tmul_genericMatrix_mem hij)
  choose w hw using exists_eq_T h₀
  refine ⟨w, fun i j hij ↦ ?_, fun Ω _ _ _ _ c ↦ ⟨fun i j hij ↦ ?_, fun a ↦ ?_⟩⟩
  · obtain rfl | hij := hij.eq_or_lt
    · exact le_rfl
    · exact le_of_isDominant hl hw hij
  · rw [pointsMulEquiv_eval_apply, h₀ i j hij, map_zero]
  · rw [pointsMulEquiv_eval_apply, hw]
    simp

/-- The cocharacter `y` sends the coordinate function `X_ij` to `T ^ yᵢ` if `i = j` and to zero otherwise. -/
theorem generalLinearCocharacter_apply (y : Fin n → ℤ) (i j : Fin n) :
    generalLinearCocharacter v y (1 ⊗ₜ GeneralLinear.genericMatrix F n i j) =
      if i = j then LaurentPolynomial.T (y i) else 0 := by
  -- the value at the generic point `T`
  have h := pointsMulEquiv_eval_apply (generalLinearCocharacter v y) (LaurentPolynomial v.Completion)
    (LaurentPolynomial.genericUnit v.Completion) i j
  rw [LaurentPolynomial.laurentEval_genericUnit_apply, pointsMulEquiv_generalLinearCocharacter_eval,
    Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply, LaurentPolynomial.genericUnit_zpow_val] at h
  exact h.symm

/-- The cocharacter `diag(t ^ y₁, …, t ^ yₙ)` is dominant for the upper triangular matrices exactly if `y₁ ≥ ⋯ ≥ yₙ`. -/
theorem isDominant_generalLinearCocharacter_iff {y : Fin n → ℤ} :
    (generalLinearCocharacter v y).IsDominant (generalLinearBorel n v) ↔ Antitone y := by
  constructor
  · intro hl
    obtain ⟨w, hw, h⟩ := hl.exists_antitone_generalLinear
    obtain ⟨x, hx, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    convert hw using 1
    funext a
    have ha := (h v.Completion (.mk0 x hx)).2 a
    rw [pointsMulEquiv_generalLinearCocharacter_eval, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.diagonal_apply_eq] at ha
    simpa [Place.ord_zpow, hϖ] using congrArg v.completionPlace.ord ha
  · intro hy
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · -- the values are diagonal matrices
      have h : (generalLinearBorel n v).toIdeal ≤
          RingHom.ker (generalLinearCocharacter v y).toAlgHom.toRingHom := by
        rw [generalLinearBorel, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
          GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal, Ideal.span_le]
        intro x hx
        obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.UpperTriangular.mem_definingRelationSet_iff ..).mp hx
        rw [← GeneralLinear.genericMatrix_apply]
        exact (generalLinearCocharacter_apply y i j).trans (ite_eq_right hij.ne')
      exact h hb
    · rw [parabolicDefiningHopfIdeal_generalLinearCocharacter]
      exact CommHopfAlgCat.baseChangeHopfIdeal_mono (GeneralLinear.weightParabolicDefiningHopfIdeal_mono F
        fun i j hij ↦ (GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mpr (hy.reflect_lt hij))

/-- If an upper triangular matrix is conjugate to a diagonal matrix, then their diagonal entries agree up to a
permutation. -/
private theorem exists_perm_of_conj_eq_diagonal {R : Type*} [CommRing R] [IsDomain R] {P A : GL (Fin n) R}
    {t : Fin n → Rˣ} (hA : A.val.IsUpperTriangular) (h : P * A * P⁻¹ = Matrix.GeneralLinearGroup.diagonal t) :
    ∃ s : Equiv.Perm (Fin n), ∀ a, A.val a a = t (s a) := by
  have h₁ : (Matrix.diagonal fun a ↦ A.val a a).charpoly = (Matrix.diagonal fun a ↦ (t a : R)).charpoly := by
    rw [Matrix.charpoly_diagonal, ← Matrix.charpoly_of_isUpperTriangular _ hA, ← Matrix.charpoly_units_conj P,
      ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, h, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  obtain ⟨s, hs⟩ := Matrix.charpoly_diagonal_eq_iff_exists_perm.mp h₁
  exact ⟨s, congrFun hs⟩

/-- **The diagonal of a dominant cocharacter**: if the cocharacter `l` over `F_v` is dominant for the upper triangular
matrices and conjugate to the dominant cocharacter `y` of the diagonal torus, then the diagonal entries of `l(c)` are
`c ^ y₁, …, c ^ yₙ`. -/
theorem LocalCocharacter.IsDominant.generalLinearBorelDiagonal_eq {l : LocalCocharacter (generalLinear F n) v}
    (hl : l.IsDominant (generalLinearBorel n v)) {i : PlaceEmbedding v} {y : ULift.{0} (Fin n) → ℤ}
    (hly : l.IsConjugateTo (generalLinearRootData F n) i y) (hy : IsDominantCoweight (generalLinearRootData F n) y)
    {c : v.Completionˣ} {b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)}
    (hb : (b : Points (generalLinear F n) v.Completion) = l.eval v.Completion c) :
    generalLinearBorelDiagonal n v b = fun a ↦ c ^ y (ULift.up a) := by
  obtain ⟨w, hw, h⟩ := hl.exists_antitone_generalLinear
  obtain ⟨x, hx, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  let c₀ := Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom (.mk0 x hx)
  obtain ⟨g, hg⟩ := hly
  -- the matrices `l(c₀)` and `diag(c₀ ^ y₁, …, c₀ ^ yₙ)` are conjugate
  have h₁ := isTorusCocharacterValue_generalLinear_iff.mp (hg c₀)
  rw [map_mul, map_mul, map_inv] at h₁
  obtain ⟨s, hs⟩ := exists_perm_of_conj_eq_diagonal (h _ c₀).1 h₁
  have hwy : w = fun a ↦ y (ULift.up a) := by
    have hws : w = (fun a ↦ y (ULift.up a)) ∘ s :=
      funext fun a ↦ zpow_injective_of_ord_eq_one (ϖ := .mk0 x hx) hϖ (Units.ext (((h _ c₀).2 a).symm.trans (hs a)))
    rw [hws]
    exact Tuple.unique_antitone (τ := 1) (hws ▸ hw) (isDominantCoweight_generalLinear_iff.mp hy)
  funext a
  refine Units.ext ?_
  rw [generalLinearBorelDiagonal_apply_val, hb, generalLinearPoints_apply, (h v.Completion c).2, hwy]

end Functoriality
