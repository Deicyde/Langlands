/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyDatumLie
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import Functoriality.Lemmas.ChevalleyGeneration

/-!
# The Lie algebra of the Chevalley group of a datum in matrices

Let `D` be a Chevalley datum and let `k` be a field of any characteristic. The Chevalley group is a closed subgroup of
`GLₙ`, so its Lie algebra is a Lie algebra of matrices. This file computes the matrices of the elements of the basis
`chevalleyLieBasis D k` and all brackets of these elements. So the root vectors of
`Functoriality.Lemmas.ChevalleyDatumLie` can be compared with the root vectors in an explicit description of the group.

## Main definitions and results

* `chevalleyLieMatrix D k`: the homomorphism from the Lie algebra of the Chevalley group to the Lie algebra of matrices.
  It is injective (`chevalleyLieMatrix_injective`), and the adjoint action corresponds to conjugation
  (`chevalleyLieMatrix_adjointRepresentation`).
* `chevalleyRootMatrix D γ`: the integral matrix of the root vector `e_γ` of the Lie algebra over `ℚ`, which acts on the
  lattice of `D`. This root vector is `TauCeti.DynkinType.chevalleySystem t ht γ`. By `chevalleyRootMatrix_eq_of_forall`
  the matrix is determined by the images of the basis vectors.
* `chevalleyLieMatrix_rootVector`: the matrix of `chevalleyRootVector D k γ` is the image of `chevalleyRootMatrix D γ`.
* `chevalleyLieMatrix_torusVector`: the matrix of a tangent vector of the torus is diagonal, and its entries are the
  values of the differentials of the weights.
* `lie_chevalleyRootVector_of_root_eq_add`, `lie_chevalleyRootVector_eq_zero`: the brackets `⁅e_α, e_β⁆` for
  `α + β ≠ 0`, with the structure constants `TauCeti.DynkinType.structureConstant`.
* `lie_chevalleyRootVector_reflectionPerm`, `lie_chevalleyTorusVector_rootVector`,
  `lie_chevalleyTorusVector_torusVector`: the bracket of `e_γ` and `e_{-γ}` belongs to the coroot of `γ`, the bracket
  with a tangent vector of the torus multiplies `e_γ` by the value of the differential of `γ`, and the tangent vectors
  of the torus commute.

## References

* R. Steinberg, *Lectures on Chevalley groups*, §§1–3.
* J. C. Jantzen, *Representations of algebraic groups*, second edition, II.1.
-/

@[expose] public section

open CategoryTheory DualNumber Matrix Multiplicative TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra
  TensorProduct TrivSqZeroExt WithConv

namespace Functoriality

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (k : Type u) [Field k]

/-- The Lie algebra of the Chevalley group of the datum `D` over `k`. -/
local notation "𝔏[" D ", " k "]" =>
  Derivation k (chevalleyGroup D k) (Bialgebra.CounitAlgebra k (chevalleyGroup D k) k)

section Matrix

/-- The comultiplication of a matrix coordinate. -/
private theorem comul_chevalleyMatrix (i j : Fin D.dim) : Coalgebra.comul (R := k) (chevalleyMatrix D k i j) =
    ∑ l, chevalleyMatrix D k i l ⊗ₜ[k] chevalleyMatrix D k l j := by
  have h := congrFun (congrFun (map_comul_chevalleyMatrix D k) i) j
  rw [Matrix.map_apply, Matrix.mul_apply] at h
  refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [Matrix.map_apply, Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- **The matrix of an element of the Lie algebra** of the Chevalley group: its values at the matrix coordinates. This
is a homomorphism of Lie algebras. -/
noncomputable def chevalleyLieMatrix : 𝔏[D, k] →ₗ⁅k⁆ Matrix (Fin D.dim) (Fin D.dim) k where
  toFun x := Matrix.of fun i j ↦
    Bialgebra.CounitAlgebra.algEquivSelf k (chevalleyGroup D k) k (x (chevalleyMatrix D k i j))
  map_add' x y := by
    ext i j
    exact map_add (Bialgebra.CounitAlgebra.algEquivSelf k (chevalleyGroup D k) k) _ _
  map_smul' c x := by
    ext i j
    exact algEquivSelf_derivation_smul_apply c x _
  map_lie' {x y} := by
    ext i j
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply,
      Derivation.bracket_apply, comul_chevalleyMatrix]
    simp
    rfl

variable {k}

/-- The entries of the matrix of an element of the Lie algebra. -/
theorem chevalleyLieMatrix_apply (x : 𝔏[D, k]) (i j : Fin D.dim) :
    chevalleyLieMatrix D k x i j =
      Bialgebra.CounitAlgebra.algEquivSelf k (chevalleyGroup D k) k (x (chevalleyMatrix D k i j)) :=
  rfl

/-- The matrix of the point `1 + ε x` over the dual numbers, for an element `x` of the Lie algebra with the matrix `X`,
is `1 + ε X`. -/
theorem coe_chevalleyTangentPoint (x : 𝔏[D, k]) :
    ((chevalleyTangentPoint D k (ofAdd x) : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]) :
      Matrix (Fin D.dim) (Fin D.dim) k[ε]) = 1 + (chevalleyLieMatrix D k x).map inr := by
  ext1 i j
  rw [chevalleyTangentPoint_ofAdd, coe_chevalleyPoints, Matrix.map_apply, Derivation.dualNumberPoint_apply,
    Matrix.add_apply, Matrix.map_apply, chevalleyLieMatrix_apply]
  refine congrArg (· + _) ?_
  have h := congrFun (congrFun (map_counit_chevalleyMatrix D k) i) j
  rw [Matrix.map_apply] at h
  refine (congrArg (fun a ↦ inl (algebraMap k k a)) h).trans ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- An element of the Lie algebra is determined by its matrix. -/
theorem chevalleyLieMatrix_injective : Function.Injective (chevalleyLieMatrix D k) := fun x y h ↦
  ofAdd.injective <| chevalleyTangentPoint_injective D <| Subtype.ext <| Units.ext <| by
    rw [coe_chevalleyTangentPoint, coe_chevalleyTangentPoint, h]

/-- The matrix `ε X` over the dual numbers, multiplied by matrices with entries in `k`. -/
private theorem map_inl_mul_map_inr_mul_map_inl {n : ℕ} (A X B : Matrix (Fin n) (Fin n) k) :
    A.map (inl : k → k[ε]) * X.map inr * B.map inl = (A * X * B).map inr := by
  ext i j
  · simp [Matrix.mul_apply, fst_sum]
  · simp [Matrix.mul_apply, snd_sum, fst_sum, mul_comm]

/-- The adjoint action corresponds to conjugation of matrices. -/
theorem chevalleyLieMatrix_adjointRepresentation (g : WithConv (chevalleyGroup D k →ₐ[k] k)) (x : 𝔏[D, k]) :
    chevalleyLieMatrix D k (Derivation.adjointRepresentation k (chevalleyGroup D k) k g x) =
      ((chevalleyPoints D k k g : Matrix.GeneralLinearGroup (Fin D.dim) k) : Matrix (Fin D.dim) (Fin D.dim) k) *
        chevalleyLieMatrix D k x *
        (((chevalleyPoints D k k g)⁻¹ : D.points k) : Matrix.GeneralLinearGroup (Fin D.dim) k).val := by
  have hmap (p : D.points k) : (((D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) p :
      Matrix.GeneralLinearGroup (Fin D.dim) k[ε]) : Matrix (Fin D.dim) (Fin D.dim) k[ε]) =
        (p : Matrix.GeneralLinearGroup (Fin D.dim) k).val.map inl :=
    Matrix.ext fun i j ↦ GeneralLinear.IntegralPointsPresentation.coe_map_apply _ _ _ _ _ _
  have h := congrArg (fun p : D.points k[ε] ↦ (p : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]).val)
    (chevalleyTangentPoint_adjointRepresentation D g x)
  have h1 := congrArg (fun p : D.points k[ε] ↦ (p : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]).val)
    (mul_inv_cancel ((D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε])
      (chevalleyPoints D k k g)))
  simp only [← map_inv, Subgroup.coe_mul, Units.val_mul, coe_chevalleyTangentPoint, hmap, Matrix.mul_add,
    Matrix.add_mul, mul_one, OneMemClass.coe_one, Units.val_one] at h h1
  rw [h1, map_inl_mul_map_inr_mul_map_inl, add_right_inj] at h
  exact (Matrix.map_injective inr_injective h).trans (by rw [map_inv])

end Matrix

section RootVectors

/-- **The integral matrix of the root vector `e_γ`** of the Lie algebra over `ℚ`, which is `t.chevalleySystem ht γ` in
TauCeti: the matrix of its action on the lattice of the datum, in the basis of weight vectors. -/
noncomputable def chevalleyRootMatrix (γ : Fin t.numRoots) : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
  LinearMap.toMatrixAlgEquiv D.basis (integralDividedPower
    (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) D.lattice 1
    (dividedPower_chevalleySystem_smul_mem D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ 1))

/-- The columns of the integral matrix of the root vector `e_γ` are the coordinates of the images of the basis vectors
under `e_γ`. -/
theorem sum_chevalleyRootMatrix_smul_basis (γ : Fin t.numRoots) (j : Fin D.dim) :
    ∑ i, chevalleyRootMatrix D γ i j • (D.basis i : D.carrier) =
      D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)) (D.basis j : D.carrier) := by
  have h := congrArg (fun v : D.lattice ↦ (v : D.carrier)) (D.basis.sum_repr (integralDividedPower
    (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) D.lattice 1
    (dividedPower_chevalleySystem_smul_mem D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ 1) (D.basis j)))
  rw [coe_integralDividedPower_one_apply, AddSubmonoidClass.coe_finsetSum] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [AddSubgroupClass.coe_zsmul, chevalleyRootMatrix, LinearMap.toMatrixAlgEquiv_apply]

/-- The integral matrix of a root vector is determined by the images of the basis vectors. -/
theorem chevalleyRootMatrix_eq_of_forall {γ : Fin t.numRoots} {M : Matrix (Fin D.dim) (Fin D.dim) ℤ}
    (h : ∀ j, ∑ i, M i j • (D.basis i : D.carrier) =
      D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)) (D.basis j : D.carrier)) :
    chevalleyRootMatrix D γ = M := by
  refine Matrix.ext fun i j ↦ ?_
  have h1 : ∑ i, chevalleyRootMatrix D γ i j • D.basis i = ∑ i, M i j • D.basis i := by
    refine Subtype.ext ?_
    simpa only [AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul] using
      (sum_chevalleyRootMatrix_smul_basis D γ j).trans (h j).symm
  simpa [Finsupp.single_apply] using congrArg (fun v ↦ D.basis.repr v i) h1

variable {k}

/-- **The matrix of a root vector** of the Lie algebra of the Chevalley group is the reduction of the integral matrix of
the root vector of the Lie algebra over `ℚ`. -/
theorem chevalleyLieMatrix_rootVector (γ : Fin t.numRoots) :
    chevalleyLieMatrix D k (chevalleyRootVector D k γ) = (chevalleyRootMatrix D γ).map (Int.castRingHom k) := by
  have h := (coe_chevalleyTangentPoint D (chevalleyRootVector D k γ)).symm.trans
    (congrArg (fun p : D.points k[ε] ↦ (p : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]).val)
      (chevalleyTangentPoint_rootVector D γ))
  obtain ⟨N, hN⟩ := isNilpotent_apply_ι_chevalleySystem D.representation D.isNilpotent_representation_rootGenerator γ
  have hN' : (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) ^ (N + 2) = 0 := by
    rw [pow_add, hN, zero_mul]
  refine Matrix.ext fun i j ↦ ?_
  -- The coefficient of `ε` in the exponential of `ε e_γ`.
  have hij := congrArg snd (congrFun (congrFun h i) j)
  rw [D.coe_rootSubgroupPoints, Units.coe_map] at hij
  have hsnd : ((1 : Matrix (Fin D.dim) (Fin D.dim) k[ε]) i j).snd = 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [Matrix.add_apply, Matrix.map_apply, snd_add, snd_inr, hsnd, zero_add] at hij
  rw [hij, Matrix.map_apply]
  have hexp := baseChangeExp_tmul_of_pow_eq_zero
    (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) D.lattice
    (dividedPower_chevalleySystem_smul_mem D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator γ) hN' (ε : k[ε]) 1 (D.basis j)
  have hentry : LinearMap.toMatrixAlgEquiv (D.basis.baseChange k[ε]) (chevalleyRootSubgroup D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator γ (CommAlgCat.of ℤ k[ε]) (ofAdd ε)).val
        i j = ∑ n ∈ Finset.range (N + 2), D.basis.repr (integralDividedPower
          (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ))) D.lattice n
          (dividedPower_chevalleySystem_smul_mem D.representation D.lattice D.representation_mem_lattice
            D.isNilpotent_representation_rootGenerator γ n) (D.basis j)) i • (ε : k[ε]) ^ n := by
    rw [LinearMap.toMatrixAlgEquiv_apply, chevalleyRootSubgroup_val, Module.Basis.baseChange_apply]
    refine (congrArg (fun v ↦ (D.basis.baseChange k[ε]).repr v i) hexp).trans ?_
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_one, Module.Basis.baseChange_repr_tmul]
  refine (congrArg snd hentry).trans ?_
  have hε (n : ℕ) : (ε : k[ε]) ^ (n + 1 + 1) = 0 := by rw [pow_add, pow_add, pow_one, mul_assoc, eps_mul_eps, mul_zero]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun n _ ↦ by rw [hε, smul_zero], zero_add,
    zero_add, pow_one, pow_zero, snd_add, snd_smul, snd_smul, snd_eps, snd_one, smul_zero, add_zero,
    chevalleyRootMatrix, LinearMap.toMatrixAlgEquiv_apply]
  simp

end RootVectors

section TorusVectors

variable {k}

/-- The value of a character of the torus at the point with the coordinates `1 + c ε`. -/
private theorem torusCharacter_dualNumberUnit (c : Fin t.rank → k) (μ : Fin t.rank → ℤ) :
    torusCharacter (fun i ↦ dualNumberUnit (c i)) μ = dualNumberUnit (∑ i, (μ i : k) * c i) := by
  let f : Multiplicative k →* k[ε]ˣ :=
    { toFun x := dualNumberUnit x.toAdd
      map_one' := dualNumberUnit_zero
      map_mul' _ _ := (dualNumberUnit_mul _ _).symm }
  have h : f (∏ i, ofAdd (c i) ^ μ i) = dualNumberUnit (∑ i, (μ i : k) * c i) := by
    refine congrArg dualNumberUnit ?_
    rw [toAdd_prod]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
  rw [torusCharacter_def, ← h, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (map_zpow f _ _).symm

/-- **The matrix of a tangent vector of the torus** is diagonal. Its entries are the values of the differentials of the
weights. -/
theorem chevalleyLieMatrix_torusVector (c : Fin t.rank → k) :
    chevalleyLieMatrix D k (chevalleyTorusVector D k c) =
      Matrix.diagonal fun j ↦ ∑ i, (D.coordinateWeight j i : k) * c i := by
  have h := (coe_chevalleyTangentPoint D (chevalleyTorusVector D k c)).symm.trans
    (congrArg (fun p : D.points k[ε] ↦ (p : Matrix.GeneralLinearGroup (Fin D.dim) k[ε]).val)
      (chevalleyTangentPoint_torusVector D c))
  rw [coe_torusPoints_eq_diagonal] at h
  ext i j
  have hij := congrArg snd (congrFun (congrFun h i) j)
  rw [Matrix.add_apply, Matrix.map_apply, snd_add, snd_inr] at hij
  by_cases h' : i = j
  · subst h'
    rw [Matrix.one_apply_eq, snd_one, zero_add, Matrix.diagonal_apply_eq, torusCharacter_dualNumberUnit,
      coe_dualNumberUnit, snd_add, snd_one, zero_add, snd_inr] at hij
    rw [hij, Matrix.diagonal_apply_eq]
  · rw [Matrix.one_apply_ne h', snd_zero, zero_add, Matrix.diagonal_apply_ne _ h', snd_zero] at hij
    rw [hij, Matrix.diagonal_apply_ne _ h']

end TorusVectors

section Bracket

/-- The basis of weight vectors of the lattice as a basis over `ℚ` of the representation. -/
private noncomputable def rationalBasis : Module.Basis (Fin D.dim) ℚ D.carrier :=
  .mk (v := fun j ↦ (D.basis j : D.carrier))
    ((LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (D.basis.linearIndependent.map' D.lattice.subtype.toIntLinearMap
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)))
    D.span_range_basis_eq_top.ge

/-- The basis vectors are the same as those of the lattice. -/
private theorem rationalBasis_apply (j : Fin D.dim) : rationalBasis D j = (D.basis j : D.carrier) :=
  Module.Basis.mk_apply _ _ _

/-- The matrix of an element of the Lie algebra over `ℚ` in the basis of weight vectors. -/
private noncomputable def rationalMatrix : t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) ℚ :=
  ((LinearMap.toMatrixAlgEquiv (rationalBasis D)).toAlgHom.comp D.representation).toLieHom.comp
    (_root_.UniversalEnvelopingAlgebra.ι ℚ)

/-- The entries of this matrix. -/
private theorem rationalMatrix_apply (x : t.lieAlgebra ht) (i j : Fin D.dim) : rationalMatrix D x i j =
    (rationalBasis D).repr (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ x) (D.basis j : D.carrier)) i := by
  rw [← rationalBasis_apply]
  exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _

/-- The matrix of the root vector `e_γ` over `ℚ` is the integral matrix. -/
private theorem rationalMatrix_chevalleySystem (γ : Fin t.numRoots) :
    rationalMatrix D (t.chevalleySystem ht γ) = (chevalleyRootMatrix D γ).map (Int.castRingHom ℚ) := by
  ext i j
  have h : ∑ i, (chevalleyRootMatrix D γ i j : ℚ) • rationalBasis D i =
      D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)) (D.basis j : D.carrier) := by
    simp only [rationalBasis_apply, ← sum_chevalleyRootMatrix_smul_basis, Int.cast_smul_eq_zsmul]
  rw [rationalMatrix_apply, ← h, Module.Basis.repr_sum_self]
  rfl

/-- The matrix of a Cartan generator is the diagonal matrix of the coordinates of the weights. -/
private theorem rationalMatrix_h (l : Fin t.rank) :
    rationalMatrix D ((t.lieBasis ht).h l) = (Matrix.diagonal fun j ↦ D.weight j l).map (Int.castRingHom ℚ) := by
  ext i j
  rw [rationalMatrix_apply, (isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis j) l, map_smul,
    ← rationalBasis_apply, Module.Basis.repr_self]
  by_cases h' : i = j
  · subst h'; simp
  · simp [h']

/-- A homomorphism of rings maps commutators of matrices to commutators. -/
private theorem map_matrix_lie {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : ⁅A, B⁆.map f = ⁅A.map f, B.map f⁆ := by
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, ← RingHom.mapMatrix_apply, map_sub,
    map_mul, map_mul]
  rfl

/-- The image of an integral multiple of an integral matrix. -/
private theorem map_zsmul_matrix {R : Type*} [CommRing R] {n : ℕ} (c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (c • M).map (Int.castRingHom R) = (c : R) • M.map (Int.castRingHom R) :=
  Matrix.ext fun _ _ ↦ Int.cast_mul _ _

/-- An identity of commutators of integral matrices can be checked over `ℚ`. -/
private theorem matrix_lie_eq_of_map {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℤ}
    (h : ⁅A.map (Int.castRingHom ℚ), B.map (Int.castRingHom ℚ)⁆ = C.map (Int.castRingHom ℚ)) : ⁅A, B⁆ = C :=
  Matrix.map_injective (RingHom.injective_int (Int.castRingHom ℚ)) ((map_matrix_lie _ _ _).trans h)

/-- The brackets of the root vectors over `ℚ` in integral matrices. -/
private theorem chevalleyRootMatrix_lie {α β γ : Fin t.numRoots} {c : ℤ}
    (h : ⁅t.chevalleySystem ht α, t.chevalleySystem ht β⁆ = c • t.chevalleySystem ht γ) :
    ⁅chevalleyRootMatrix D α, chevalleyRootMatrix D β⁆ = c • chevalleyRootMatrix D γ := by
  refine matrix_lie_eq_of_map ?_
  rw [← rationalMatrix_chevalleySystem, ← rationalMatrix_chevalleySystem, ← LieHom.map_lie, h, map_zsmul,
    rationalMatrix_chevalleySystem, map_zsmul_matrix, Int.cast_smul_eq_zsmul]

/-- The bracket of the root vectors of opposite roots over `ℚ` in integral matrices. -/
private theorem chevalleyRootMatrix_lie_reflectionPerm (γ : Fin t.numRoots) :
    ⁅chevalleyRootMatrix D γ, chevalleyRootMatrix D ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)⁆ =
      Matrix.diagonal fun j ↦ (t.simplyConnectedRootDatum ht).coroot' γ (D.weight j) := by
  refine matrix_lie_eq_of_map ?_
  rw [← rationalMatrix_chevalleySystem, ← rationalMatrix_chevalleySystem, ← LieHom.map_lie,
    lie_chevalleySystem_reflectionPerm_self, coroot_rootEquiv_eq_sum, map_sum]
  ext i j
  rw [Matrix.sum_apply, Matrix.map_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, coroot'_simplyConnectedRootDatum_apply, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_zsmul, rationalMatrix_h, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, zsmul_eq_mul,
      map_mul, mul_comm]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h, map_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_zsmul, rationalMatrix_h, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ h, map_zero,
      smul_zero]

/-- The entries of the integral matrix of `e_γ` are zero except for pairs of weights with the difference `γ`. -/
private theorem coordinateWeight_sub_mul_chevalleyRootMatrix (γ : Fin t.numRoots) (i j : Fin D.dim) (l : Fin t.rank) :
    (D.coordinateWeight i l - D.coordinateWeight j l) * chevalleyRootMatrix D γ i j =
      D.coordinateRoot γ l * chevalleyRootMatrix D γ i j := by
  by_cases h0 : chevalleyRootMatrix D γ i j = 0
  · rw [h0, mul_zero, mul_zero]
  -- The brackets with the Cartan generators show that the difference of the weights is the root.
  have h (l : Fin t.rank) : D.weight i l - D.weight j l = (t.simplyConnectedRootDatum ht).root γ l := by
    have h1 : ⁅Matrix.diagonal fun j ↦ D.weight j l, chevalleyRootMatrix D γ⁆ =
        (t.simplyConnectedRootDatum ht).root γ l • chevalleyRootMatrix D γ := by
      refine matrix_lie_eq_of_map ?_
      rw [← rationalMatrix_h, ← rationalMatrix_chevalleySystem, ← LieHom.map_lie, lie_lieBasis_h_chevalleySystem,
        map_smul, rationalMatrix_chevalleySystem, map_zsmul_matrix]
    have h2 := congrFun (congrFun h1 i) j
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, mul_comm (chevalleyRootMatrix D γ i j), ← sub_mul] at h2
    exact mul_right_cancel₀ h0 h2
  have h' : (⟨D.weight i, D.weight_mem_weightLattice i⟩ : D.weightLattice) -
      ⟨D.weight j, D.weight_mem_weightLattice j⟩ = ⟨_, D.root_mem_weightLattice γ⟩ := Subtype.ext (funext h)
  have h'' := congrArg (fun v ↦ D.weightLatticeBasis.repr v l) h'
  simp only [map_sub, sub_apply] at h''
  rw [D.coordinateWeight_def, D.coordinateWeight_def, D.coordinateRoot_def, h'']

variable {k}

/-- A relation `⁅e_α, e_β⁆ = c e_γ` with an integer `c` in the Lie algebra over `ℚ` holds in the Lie algebra of the
Chevalley group over every field. -/
private theorem lie_chevalleyRootVector_of_lie_eq {α β γ : Fin t.numRoots} {c : ℤ}
    (h : ⁅t.chevalleySystem ht α, t.chevalleySystem ht β⁆ = c • t.chevalleySystem ht γ) :
    ⁅chevalleyRootVector D k α, chevalleyRootVector D k β⁆ = (c : k) • chevalleyRootVector D k γ := by
  refine chevalleyLieMatrix_injective D ?_
  refine Eq.trans ?_ (map_smul (chevalleyLieMatrix D k) _ _).symm
  rw [LieHom.map_lie, chevalleyLieMatrix_rootVector, chevalleyLieMatrix_rootVector, chevalleyLieMatrix_rootVector,
    ← map_matrix_lie, chevalleyRootMatrix_lie D h, map_zsmul_matrix]

/-- **The bracket of the root vectors of two roots whose sum is a root**: if `γ = α + β`, then
`⁅e_α, e_β⁆ = N_{α,β} e_γ`, where `N_{α,β}` is the structure constant of the Lie algebra over `ℤ`. -/
theorem lie_chevalleyRootVector_of_root_eq_add {α β γ : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    ⁅chevalleyRootVector D k α, chevalleyRootVector D k β⁆ =
      (t.structureConstant ht α β : k) • chevalleyRootVector D k γ :=
  lie_chevalleyRootVector_of_lie_eq D (lie_chevalleySystem_eq_structureConstant_zsmul h)

/-- The root vectors of two roots commute if the sum of the roots is neither a root nor zero. -/
theorem lie_chevalleyRootVector_eq_zero {α β : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (h₀ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0) :
    ⁅chevalleyRootVector D k α, chevalleyRootVector D k β⁆ = 0 := by
  rw [lie_chevalleyRootVector_of_lie_eq D (γ := α) (c := 0) (by rw [lie_chevalleySystem_eq_zero h h₀, zero_smul]),
    Int.cast_zero]
  exact zero_smul k _

/-- **The bracket of the root vectors of opposite roots** `γ` and `-γ` is the tangent vector of the torus that belongs
to the coroot of `γ`. -/
theorem lie_chevalleyRootVector_reflectionPerm (γ : Fin t.numRoots) :
    ⁅chevalleyRootVector D k γ, chevalleyRootVector D k ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)⁆ =
      chevalleyTorusVector D k fun i ↦ ((t.simplyConnectedRootDatum ht).coroot' γ (D.weightLatticeBasis i) : k) := by
  refine chevalleyLieMatrix_injective D ?_
  rw [LieHom.map_lie, chevalleyLieMatrix_rootVector, chevalleyLieMatrix_rootVector, chevalleyLieMatrix_torusVector,
    ← map_matrix_lie, chevalleyRootMatrix_lie_reflectionPerm, Matrix.diagonal_map (map_zero _)]
  refine congrArg _ (funext fun j ↦ ?_)
  have h := congrArg ((t.simplyConnectedRootDatum ht).coroot' γ) (D.sum_coordinateWeight_smul j)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _

/-- **The bracket of a tangent vector of the torus and a root vector**: the root vector `e_γ` is an eigenvector, and the
eigenvalue is the value of the differential of `γ`. -/
theorem lie_chevalleyTorusVector_rootVector (c : Fin t.rank → k) (γ : Fin t.numRoots) :
    ⁅chevalleyTorusVector D k c, chevalleyRootVector D k γ⁆ =
      (∑ i, (D.coordinateRoot γ i : k) * c i) • chevalleyRootVector D k γ := by
  refine chevalleyLieMatrix_injective D ?_
  refine Eq.trans ?_ (map_smul (chevalleyLieMatrix D k) _ _).symm
  rw [LieHom.map_lie, chevalleyLieMatrix_rootVector, chevalleyLieMatrix_torusVector]
  ext i j
  have h (l : Fin t.rank) := congrArg (Int.cast (R := k)) (coordinateWeight_sub_mul_chevalleyRootMatrix D γ i j l)
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm _ (∑ i, _), ← sub_mul, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := h l
  push_cast at hl
  rw [eq_intCast]
  linear_combination c l * hl

/-- The tangent vectors of the torus commute. -/
theorem lie_chevalleyTorusVector_torusVector (c d : Fin t.rank → k) :
    ⁅chevalleyTorusVector D k c, chevalleyTorusVector D k d⁆ = 0 := by
  refine chevalleyLieMatrix_injective D ?_
  rw [LieHom.map_lie, map_zero, chevalleyLieMatrix_torusVector, chevalleyLieMatrix_torusVector,
    LieRing.of_associative_ring_bracket, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
  exact congrArg _ (funext fun _ ↦ mul_comm _ _)

end Bracket

end Functoriality
