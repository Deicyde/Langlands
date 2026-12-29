/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyDatumGroup
public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Dense
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# The Lie algebra of the Chevalley group of a datum

Let `D` be a Chevalley datum and let `k` be a field of any characteristic. The Lie algebra of the group
`chevalleyGroup D k` consists of the derivations of its coordinate ring at `1`, as in TauCeti. This file describes it by
the root vectors and by the tangent vectors of the torus.

## Main definitions and results

* `chevalleyTangentPoint D k`: the map `x ↦ 1 + ε x` from the Lie algebra to the points over the dual numbers `k[ε]`. It
  turns sums into products, it is injective, and its image consists of the points that reduce to `1`
  (`exists_chevalleyTangentPoint_eq_iff`). The multiplication by `c` corresponds to the substitution of `c ε` for `ε`,
  and the adjoint action corresponds to conjugation.
* `chevalleyRootVector D k γ`: the root vector `e_γ`. It satisfies `1 + ε e_γ = x_γ(ε)`.
* `chevalleyTorusVector D k c`: the tangent vector `h` of the torus with `1 + ε h = T(1 + c ε)`, where `c` is a vector
  in the coordinates of the torus.
* `adjointRepresentation_torusPoints_rootVector`, `adjointRepresentation_torusPoints_torusVector`: the torus acts on
  `e_γ` by the root `γ`, and it acts trivially on its tangent vectors.
* `chevalleyLieBasis D k`: the tangent vectors of the torus for the coordinate directions and the root vectors form a
  basis of the Lie algebra. The matrices of these elements and their brackets are in
  `Functoriality.Lemmas.ChevalleyDatumMatrix`, and the comparison with the Chevalley Lie algebra over `ℤ` is in
  `Functoriality.Lemmas.ChevalleyDatumAlgebra`.

## Choices

* The Lie algebra is the one of the group, for every isogeny type.
* The Lie algebra of the torus is described by the coordinates of the torus and not by the coroots, because the coroots
  need not span it if the characteristic is small and the group is not simply connected.

## Proof of the basis

A point over the dual numbers that reduces to `1` lies in the big cell. So it is a product of elements `x_γ(b_γ ε)` of
the root groups and of an element `T(1 + c ε)` of the torus in a unique way, and it is `1 + ε x` for the linear
combination `x` with the coefficients `b_γ` and `c`.

## References

* R. Steinberg, *Lectures on Chevalley groups*, §§3 and 5.
* J. C. Jantzen, *Representations of algebraic groups*, second edition, II.1.
-/

@[expose] public section

open CategoryTheory DualNumber Multiplicative TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra
  TensorProduct TrivSqZeroExt WithConv

namespace Functoriality

universe u v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (k : Type u) [Field k]

/-- The Lie algebra of the Chevalley group of the datum `D` over `k`. -/
local notation "𝔏[" D ", " k "]" =>
  Derivation k (chevalleyGroup D k) (Bialgebra.CounitAlgebra k (chevalleyGroup D k) k)

/-- The point `1 + ε x` of the Chevalley group over the dual numbers, for `x` in the Lie algebra. It turns sums into
products. -/
noncomputable def chevalleyTangentPoint : Multiplicative 𝔏[D, k] →* D.points k[ε] where
  toFun x := chevalleyPoints D k k[ε] x.toAdd.dualNumberPoint
  map_one' := by rw [toAdd_one, Derivation.dualNumberPoint_zero, map_one]
  map_mul' x y := by rw [toAdd_mul, Derivation.dualNumberPoint_add, map_mul]

variable {k}

/-- The point `1 + ε x` in terms of the coordinate ring. -/
theorem chevalleyTangentPoint_ofAdd (x : 𝔏[D, k]) :
    chevalleyTangentPoint D k (ofAdd x) = chevalleyPoints D k k[ε] x.dualNumberPoint :=
  rfl

/-- An element `x` of the Lie algebra is determined by the point `1 + ε x`. -/
theorem chevalleyTangentPoint_injective : Function.Injective (chevalleyTangentPoint D k) :=
  fun _ _ h ↦ toAdd.injective (Derivation.dualNumberPoint_injective ((chevalleyPoints D k k[ε]).injective h))

/-- The points `1 + ε x` are the points over the dual numbers that reduce to `1`. -/
theorem exists_chevalleyTangentPoint_eq_iff {g : D.points k[ε]} :
    (∃ x, chevalleyTangentPoint D k (ofAdd x) = g) ↔
      (D.pointsPresentation k[ε]).map (D.pointsPresentation k) (fstHom k k k).toRingHom g = 1 := by
  obtain ⟨g, rfl⟩ := (chevalleyPoints D k k[ε]).surjective g
  rw [map_chevalleyPoints, EmbeddingLike.map_eq_one_iff]
  exact (exists_congr fun x ↦ (chevalleyPoints D k k[ε]).injective.eq_iff).trans
    Derivation.mem_ker_mapValue_fstHom_iff.symm

/-- Multiplication by `c` in the Lie algebra corresponds to the substitution of `c ε` for `ε`. -/
theorem chevalleyTangentPoint_smul (c : k) (x : 𝔏[D, k]) :
    chevalleyTangentPoint D k (ofAdd (c • x)) = (D.pointsPresentation k[ε]).map (D.pointsPresentation k[ε])
      (TrivSqZeroExt.map (LinearMap.lsmul k k c)).toRingHom (chevalleyTangentPoint D k (ofAdd x)) := by
  rw [chevalleyTangentPoint_ofAdd, chevalleyTangentPoint_ofAdd, map_chevalleyPoints]
  refine congrArg _ (ofConv_injective (AlgHom.ext fun a ↦ ?_))
  rw [Derivation.dualNumberPoint_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    Derivation.dualNumberPoint_apply, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr]
  exact congrArg (fun y ↦ inl _ + inr y) (algEquivSelf_derivation_smul_apply c x a)

/-- The adjoint action corresponds to conjugation by constant points. -/
theorem chevalleyTangentPoint_adjointRepresentation (g : WithConv (chevalleyGroup D k →ₐ[k] k)) (x : 𝔏[D, k]) :
    chevalleyTangentPoint D k (ofAdd (Derivation.adjointRepresentation k (chevalleyGroup D k) k g x)) =
      (D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) (chevalleyPoints D k k g) *
        chevalleyTangentPoint D k (ofAdd x) *
        ((D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) (chevalleyPoints D k k g))⁻¹ := by
  have h : Derivation.adjointRepresentation k (chevalleyGroup D k) k g x =
      derivationComp (B := k) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom x := by
    rw [derivationComp_pointConjugationBialgEquiv, Derivation.adjointRepresentation_apply,
      Derivation.mapValue_ofId_eq_pointInCounitAlgebra]
  have hg : (D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) (chevalleyPoints D k k g) =
      chevalleyPoints D k k[ε] (AlgHom.mapValue (Algebra.ofId k k[ε]) g) :=
    map_chevalleyPoints D (Algebra.ofId k k[ε]) g
  rw [hg, chevalleyTangentPoint_ofAdd, chevalleyTangentPoint_ofAdd, h, ← Derivation.mapDomain_dualNumberPoint,
    HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  exact (map_mul _ _ _).trans (congrArg₂ _ (map_mul _ _ _) (map_inv (chevalleyPoints D k k[ε]) _))

section RootVectors

variable (k) in
/-- **The root vector `e_γ`** of the Lie algebra of the Chevalley group: the tangent vector of the root group `x_γ` at
`1`. It is the element with `1 + ε e_γ = x_γ(ε)`. -/
noncomputable def chevalleyRootVector (γ : Fin t.numRoots) : 𝔏[D, k] :=
  ((exists_chevalleyTangentPoint_eq_iff D (g := D.rootSubgroupPoints γ k[ε] (ofAdd ε))).mpr (by
    rw [D.map_rootSubgroupPoints, toAdd_ofAdd]
    exact (congrArg _ (congrArg ofAdd fst_eps)).trans (map_one _))).choose

/-- The points `x_γ(c ε)` of the root group are the points `1 + ε x` for `x = c e_γ`. -/
theorem chevalleyTangentPoint_smul_rootVector (γ : Fin t.numRoots) (c : k) :
    chevalleyTangentPoint D k (ofAdd (c • chevalleyRootVector D k γ)) =
      D.rootSubgroupPoints γ k[ε] (ofAdd (inr c)) := by
  have h : chevalleyTangentPoint D k (ofAdd (chevalleyRootVector D k γ)) = D.rootSubgroupPoints γ k[ε] (ofAdd ε) :=
    Exists.choose_spec (p := fun x ↦ chevalleyTangentPoint D k (ofAdd x) = D.rootSubgroupPoints γ k[ε] (ofAdd ε)) _
  rw [chevalleyTangentPoint_smul, h, D.map_rootSubgroupPoints, toAdd_ofAdd]
  refine congrArg _ (congrArg ofAdd ?_)
  exact (TrivSqZeroExt.map_inr _ _).trans (congrArg inr (mul_one c))

/-- The point `x_γ(ε)` of the root group is the point `1 + ε e_γ`. -/
theorem chevalleyTangentPoint_rootVector (γ : Fin t.numRoots) :
    chevalleyTangentPoint D k (ofAdd (chevalleyRootVector D k γ)) = D.rootSubgroupPoints γ k[ε] (ofAdd ε) := by
  rw [← one_smul k (chevalleyRootVector D k γ), chevalleyTangentPoint_smul_rootVector]
  rfl

variable (k) in
/-- **The tangent vectors of the torus** of the Chevalley group, in the coordinates of the torus: the element `h` for
the vector `c` satisfies `1 + ε h = T(1 + c ε)`. -/
noncomputable def chevalleyTorusVector : (Fin t.rank → k) →ₗ[k] 𝔏[D, k] :=
  have h (c : Fin t.rank → k) : ∃ x, chevalleyTangentPoint D k (ofAdd x) =
      D.torusPoints k[ε] fun i ↦ dualNumberUnit (c i) := (exists_chevalleyTangentPoint_eq_iff D).mpr (by
    rw [D.map_torusPoints]
    exact (congrArg _ (funext fun i ↦ map_fstHom_dualNumberUnit (R := k) (c i))).trans (map_one _))
  { toFun c := (h c).choose
    map_add' c d := by
      refine ofAdd.injective (chevalleyTangentPoint_injective D ?_)
      rw [ofAdd_add, map_mul, (h _).choose_spec, (h _).choose_spec, (h _).choose_spec, ← map_mul]
      exact congrArg _ (funext fun i ↦ (dualNumberUnit_mul _ _).symm)
    map_smul' a c := by
      refine ofAdd.injective (chevalleyTangentPoint_injective D ?_)
      refine Eq.trans ?_ (chevalleyTangentPoint_smul D a _).symm
      rw [(h _).choose_spec, (h _).choose_spec, D.map_torusPoints]
      refine congrArg _ (funext fun i ↦ Units.ext ?_)
      rw [Units.coe_map, coe_dualNumberUnit, coe_dualNumberUnit]
      exact ((map_add (TrivSqZeroExt.map (LinearMap.lsmul k k a)) _ _).trans
        (congrArg₂ _ (map_one _) (TrivSqZeroExt.map_inr _ _))).symm }

/-- The points `T(1 + c ε)` of the torus are the points `1 + ε x` for the tangent vectors `x` of the torus. -/
theorem chevalleyTangentPoint_torusVector (c : Fin t.rank → k) :
    chevalleyTangentPoint D k (ofAdd (chevalleyTorusVector D k c)) =
      D.torusPoints k[ε] fun i ↦ dualNumberUnit (c i) :=
  Exists.choose_spec (p := fun x ↦ chevalleyTangentPoint D k (ofAdd x) = _) _

/-- The torus acts on the root vector `e_γ` by the root `γ`. -/
theorem adjointRepresentation_torusPoints_rootVector (s : Fin t.rank → kˣ) (γ : Fin t.numRoots) :
    Derivation.adjointRepresentation k (chevalleyGroup D k) k ((chevalleyPoints D k k).symm (D.torusPoints k s))
        (chevalleyRootVector D k γ) =
      ((torusCharacter s (D.coordinateRoot γ) : kˣ) : k) • chevalleyRootVector D k γ := by
  refine ofAdd.injective (chevalleyTangentPoint_injective D ?_)
  rw [chevalleyTangentPoint_adjointRepresentation, chevalleyTangentPoint_smul_rootVector, MulEquiv.apply_symm_apply,
    chevalleyTangentPoint_rootVector, D.map_torusPoints, D.torusPoints_conj_rootSubgroupPoints]
  refine congrArg _ (congrArg ofAdd ?_)
  have h := congrArg Units.val (map_torusCharacter (algebraMap k k[ε]) s (D.coordinateRoot γ))
  refine (congrArg (· * ε) h.symm).trans ((inl_mul_inr _ _).trans (congrArg inr (mul_one _)))

/-- The torus acts trivially on its tangent vectors. -/
theorem adjointRepresentation_torusPoints_torusVector (s : Fin t.rank → kˣ) (c : Fin t.rank → k) :
    Derivation.adjointRepresentation k (chevalleyGroup D k) k ((chevalleyPoints D k k).symm (D.torusPoints k s))
        (chevalleyTorusVector D k c) = chevalleyTorusVector D k c := by
  refine ofAdd.injective (chevalleyTangentPoint_injective D ?_)
  rw [chevalleyTangentPoint_adjointRepresentation, chevalleyTangentPoint_torusVector, MulEquiv.apply_symm_apply,
    D.map_torusPoints, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]

end RootVectors

section Basis

/-- The point `1 + ε x` for a sum `x` is the product of the points of the summands. -/
private theorem chevalleyTangentPoint_list_sum {ι : Type*} (l : List ι) (f : ι → 𝔏[D, k]) :
    chevalleyTangentPoint D k (ofAdd (l.map f).sum) = (l.map fun i ↦ chevalleyTangentPoint D k (ofAdd (f i))).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.sum_cons, ofAdd_add, map_mul, ih, List.map_cons, List.prod_cons]

/-- The linear combination of the root vectors and the tangent vectors of the torus with the coefficients `b` and `c`
corresponds to the point of the big cell with the coordinates `b ε` and `1 + c ε`. -/
private theorem chevalleyTangentPoint_add_sum (c : Fin t.rank → k) (b : Fin t.numRoots → k) :
    chevalleyTangentPoint D k (ofAdd (chevalleyTorusVector D k c + ∑ γ, b γ • chevalleyRootVector D k γ)) =
      (D.pointsPresentation _).map (D.pointsPresentation k[ε])
        (bigCellCoordinateRingLift (fun γ ↦ inr (b γ)) fun i ↦ dualNumberUnit (c i)) D.genericBigCellPoint := by
  classical
  obtain ⟨lₙ, lₚ, hlₙ, hmemₙ, hlₚ, hmemₚ, -, hgen⟩ := D.exists_list_prod_eq_genericBigCellPoint
  -- Every root is either in the list of negative roots or in the list of positive roots.
  have huniv : (Finset.univ : Finset (Fin t.numRoots)) = lₙ.toFinset ∪ lₚ.toFinset := by
    ext γ
    simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, hmemₙ, hmemₚ, true_iff]
    exact (mem_posRoots_or_mem_negRoots _ _ γ).symm
  have hdisj : Disjoint lₙ.toFinset lₚ.toFinset := by
    refine Finset.disjoint_left.mpr fun γ hγ hγ' ↦ ?_
    rw [List.mem_toFinset, hmemₙ, mem_negRoots] at hγ
    rw [List.mem_toFinset, hmemₚ, mem_posRoots] at hγ'
    exact hγ hγ'
  have hsum : chevalleyTorusVector D k c + ∑ γ, b γ • chevalleyRootVector D k γ =
      (lₙ.map fun γ ↦ b γ • chevalleyRootVector D k γ).sum + chevalleyTorusVector D k c +
        (lₚ.map fun γ ↦ b γ • chevalleyRootVector D k γ).sum := by
    rw [huniv, Finset.sum_union hdisj, List.sum_toFinset _ hlₙ, List.sum_toFinset _ hlₚ]
    abel
  have htorus : (fun i ↦ Units.map (bigCellCoordinateRingLift (fun γ ↦ inr (b γ))
      fun i ↦ dualNumberUnit (c i)).toMonoidHom (t.bigCellTorusCoordinate i)) = fun i ↦ dualNumberUnit (c i) :=
    funext fun i ↦ Units.ext (bigCellCoordinateRingLift_bigCellTorusCoordinate _ _ i)
  rw [hsum, ofAdd_add, ofAdd_add, map_mul, map_mul, chevalleyTangentPoint_list_sum, chevalleyTangentPoint_list_sum,
    chevalleyTangentPoint_torusVector, hgen, htorus]
  simp only [chevalleyTangentPoint_smul_rootVector, bigCellCoordinateRingLift_bigCellRootCoordinate]

/-- A point over the dual numbers that reduces to `1` lies in the big cell. -/
private theorem mem_range_bigCellMul_of_map_fst_eq_one {g : D.points k[ε]}
    (hg : (D.pointsPresentation k[ε]).map (D.pointsPresentation k) (fstHom k k k).toRingHom g = 1) :
    g ∈ Set.range (D.bigCellMul k[ε]) := by
  rw [D.mem_range_bigCellMul_iff_forall_isUnit_det_toSquareBlockProp]
  intro a
  -- The leading minors are `1` modulo `ε`.
  have h : ((g : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]) : Matrix (Fin D.dim) (Fin D.dim) k[ε]).map
      (fstHom k k k).toRingHom = 1 := by
    ext i j
    have := (D.pointsPresentation k[ε]).coe_map_apply (D.pointsPresentation k) (fstHom k k k).toRingHom g i j
    rw [hg] at this
    simpa using this.symm
  refine isUnit_iff_isUnit_fst.mpr ?_
  have h₁ : fst (Matrix.det (((g : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]) :
      Matrix (Fin D.dim) (Fin D.dim) k[ε]).toBlock
        (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
        (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a))) = 1 := by
    have h₂ := (congrArg (fun M ↦ Matrix.toBlock M (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)
      (fun j ↦ orderedWeightBlock (t.weightDegree ht) D.weight j ≤ a)) h).trans (Matrix.toBlock_one_self _)
    exact (RingHom.map_det (fstHom k k k).toRingHom _).trans ((congrArg Matrix.det h₂).trans Matrix.det_one)
  rw [h₁]
  exact isUnit_one

/-- Every element of the Lie algebra is a linear combination of the root vectors and of the tangent vectors of
the torus. -/
private theorem exists_eq_add_sum (x : 𝔏[D, k]) : ∃ (c : Fin t.rank → k) (b : Fin t.numRoots → k),
    chevalleyTorusVector D k c + ∑ γ, b γ • chevalleyRootVector D k γ = x := by
  have hg : (D.pointsPresentation k[ε]).map (D.pointsPresentation k) (fstHom k k k).toRingHom
      (chevalleyTangentPoint D k (ofAdd x)) = 1 := (exists_chevalleyTangentPoint_eq_iff D).mp ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := mem_range_bigCellMul_of_map_fst_eq_one D hg
  obtain ⟨a, ha⟩ := D.exists_map_genericBigCellPoint_eq_bigCellMul y
  -- The coordinates of the point `1 + ε x` of the big cell are `0` and `1` modulo `ε`.
  have hred : (fstHom k k k).toRingHom.comp (bigCellCoordinateRingLift a y.2.1) =
      bigCellCoordinateRingLift (0 : Fin t.numRoots → k) 1 := by
    apply D.map_genericBigCellPoint_injective k
    have h₁ := DFunLike.congr_fun ((D.pointsPresentation _).map_comp (D.pointsPresentation k[ε])
      (D.pointsPresentation k) (bigCellCoordinateRingLift a y.2.1) (fstHom k k k).toRingHom) D.genericBigCellPoint
    dsimp only
    rw [h₁, MonoidHom.comp_apply, ha, hy, hg, D.map_genericBigCellPoint_bigCellCoordinateRingLift_zero, map_one]
  have ha' (γ : Fin t.numRoots) : inr (snd (a γ)) = a γ := by
    have h₁ := RingHom.congr_fun hred (t.bigCellRootCoordinate γ)
    rw [RingHom.comp_apply, bigCellCoordinateRingLift_bigCellRootCoordinate,
      bigCellCoordinateRingLift_bigCellRootCoordinate] at h₁
    exact TrivSqZeroExt.ext h₁.symm rfl
  have hs' (i : Fin t.rank) : dualNumberUnit (snd (y.2.1 i : k[ε])) = y.2.1 i := by
    have h₁ := RingHom.congr_fun hred (t.bigCellTorusCoordinate i)
    rw [RingHom.comp_apply, bigCellCoordinateRingLift_bigCellTorusCoordinate,
      bigCellCoordinateRingLift_bigCellTorusCoordinate] at h₁
    refine Units.ext (TrivSqZeroExt.ext ?_ ?_)
    · simpa using h₁.symm
    · simp
  refine ⟨fun i ↦ snd (y.2.1 i : k[ε]), fun γ ↦ snd (a γ), ?_⟩
  refine ofAdd.injective (chevalleyTangentPoint_injective D ?_)
  rw [chevalleyTangentPoint_add_sum, ← hy, ← ha]
  simp only [ha', hs']

/-- The coefficients of a linear combination of the root vectors and of the tangent vectors of the torus are unique. -/
private theorem eq_and_eq_of_add_sum_eq {c c' : Fin t.rank → k} {b b' : Fin t.numRoots → k}
    (h : chevalleyTorusVector D k c + ∑ γ, b γ • chevalleyRootVector D k γ =
      chevalleyTorusVector D k c' + ∑ γ, b' γ • chevalleyRootVector D k γ) : c = c' ∧ b = b' := by
  have h₁ := congrArg (fun x ↦ chevalleyTangentPoint D k (ofAdd x)) h
  simp only [chevalleyTangentPoint_add_sum] at h₁
  have h₂ := D.map_genericBigCellPoint_injective k[ε] h₁
  refine ⟨funext fun i ↦ ?_, funext fun γ ↦ ?_⟩
  · have h₃ := RingHom.congr_fun h₂ (t.bigCellTorusCoordinate i)
    rw [bigCellCoordinateRingLift_bigCellTorusCoordinate, bigCellCoordinateRingLift_bigCellTorusCoordinate] at h₃
    exact dualNumberUnit_injective (Units.ext h₃)
  · have h₃ := RingHom.congr_fun h₂ (t.bigCellRootCoordinate γ)
    rw [bigCellCoordinateRingLift_bigCellRootCoordinate, bigCellCoordinateRingLift_bigCellRootCoordinate] at h₃
    exact inr_injective h₃

/-- A tangent vector of the torus is a linear combination of the tangent vectors for the coordinate directions. -/
theorem chevalleyTorusVector_eq_sum (c : Fin t.rank → k) :
    chevalleyTorusVector D k c = ∑ i, c i • chevalleyTorusVector D k (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

variable (k) in
/-- **The basis of the Lie algebra** of the Chevalley group that consists of the root vectors `e_γ` and of the tangent
vectors of the torus for the coordinate directions. -/
noncomputable def chevalleyLieBasis : Module.Basis (Fin t.rank ⊕ Fin t.numRoots) k 𝔏[D, k] :=
  Module.Basis.mk (v := Sum.elim (fun i ↦ chevalleyTorusVector D k (Pi.single i 1)) (chevalleyRootVector D k))
    (by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fintype.sum_sum_type] at hg
      have hg' : chevalleyTorusVector D k (fun i ↦ g (Sum.inl i)) + ∑ γ, g (Sum.inr γ) • chevalleyRootVector D k γ =
          0 := by
        rw [chevalleyTorusVector_eq_sum]
        exact hg
      have h := eq_and_eq_of_add_sum_eq D (c' := 0) (b' := 0) (hg'.trans (by
        rw [map_zero, zero_add]
        exact (Finset.sum_eq_zero fun γ _ ↦ zero_smul k _).symm))
      rintro (i | γ)
      · exact congrFun h.1 i
      · exact congrFun h.2 γ)
    (by
      rintro x -
      obtain ⟨c, b, rfl⟩ := exists_eq_add_sum D x
      rw [chevalleyTorusVector_eq_sum]
      refine add_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr γ, rfl⟩)))

/-- The basis vectors with a label `Sum.inl i` are the tangent vectors of the torus for the coordinate directions. -/
@[simp]
theorem chevalleyLieBasis_inl (i : Fin t.rank) :
    chevalleyLieBasis D k (Sum.inl i) = chevalleyTorusVector D k (Pi.single i 1) := by
  rw [chevalleyLieBasis, Module.Basis.mk_apply, Sum.elim_inl]

/-- The basis vectors with a label `Sum.inr γ` are the root vectors. -/
@[simp]
theorem chevalleyLieBasis_inr (γ : Fin t.numRoots) :
    chevalleyLieBasis D k (Sum.inr γ) = chevalleyRootVector D k γ := by
  rw [chevalleyLieBasis, Module.Basis.mk_apply, Sum.elim_inr]

/-- The coordinates of a root vector. -/
@[simp]
theorem chevalleyLieBasis_repr_rootVector (γ : Fin t.numRoots) :
    (chevalleyLieBasis D k).repr (chevalleyRootVector D k γ) = Finsupp.single (Sum.inr γ) 1 := by
  rw [← chevalleyLieBasis_inr, Module.Basis.repr_self]

/-- The coordinates of a tangent vector of the torus. -/
@[simp]
theorem chevalleyLieBasis_repr_torusVector (c : Fin t.rank → k) (j : Fin t.rank ⊕ Fin t.numRoots) :
    (chevalleyLieBasis D k).repr (chevalleyTorusVector D k c) j = Sum.elim c 0 j := by
  classical
  have h (i : Fin t.rank) : (chevalleyLieBasis D k).repr (c i • chevalleyTorusVector D k (Pi.single i 1)) =
      c i • Finsupp.single (Sum.inl i) 1 := by
    rw [← chevalleyLieBasis_inl]
    exact (map_smul (chevalleyLieBasis D k).repr _ _).trans (congrArg _ (Module.Basis.repr_self _ _))
  rw [chevalleyTorusVector_eq_sum, map_sum, sum_apply]
  rcases j with j | γ
  · simp [h, Finsupp.single_apply]
  · simp [h]

end Basis

variable (k) in
/-- The root vectors are linearly independent. -/
theorem linearIndependent_chevalleyRootVector : LinearIndependent k (chevalleyRootVector D k) := by
  have h := (chevalleyLieBasis D k).linearIndependent.comp _ Sum.inr_injective
  rwa [show chevalleyLieBasis D k ∘ Sum.inr = chevalleyRootVector D k from funext (chevalleyLieBasis_inr D)] at h

end Functoriality
