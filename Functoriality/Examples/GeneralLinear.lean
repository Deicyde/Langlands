/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicGL
public import Functoriality.Group.SplitRootData
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Positive
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# The general linear group: points and root datum

The main theorem takes an absolute root datum, a dual group and a pinned form as data. The files
`Functoriality.Examples.GeneralLinear*` give the data for `GL_n` over a field `F` and work out what the statement of the
theorem says for this group. It is the first example with roots. All `n` are allowed: `GL_0` is the trivial group and
`GL_1` is the multiplicative group.

This file treats the group and its absolute root datum.

* The group is `generalLinear F n`, from `Functoriality.Group.ParabolicGL`. It is reductive (`reductive_generalLinear`).
  For a topological `F`-algebra `A` its points are the topological group `GL (Fin n) A` (`generalLinearPoints`), and
  this identification is natural in `A` (`generalLinearPoints_mapValue`).
* `generalLinearRootData F n` is the absolute root datum. The maximal torus is the group of diagonal matrices. The
  characters and the cocharacters are `ℤⁿ` with the standard pairing (`generalLinearRootData_toLinearMap_apply`): the
  character `m` maps `diag(t₁, …, tₙ)` to `∏ i, tᵢ ^ mᵢ`, and the cocharacter `y` maps `t` to `diag(t ^ y₁, …, t ^ yₙ)`.
  The roots are `e_i - e_j` for `i ≠ j`, and so are the coroots.
* The base consists of the roots `e_i - e_{i+1}` (`mem_support_generalLinearRootData_base_iff`). These are the simple
  roots for the Borel subgroup of upper triangular matrices (`isSimpleRoot_generalLinear_iff`).
* The torus splits over `F` itself, and the Galois group acts trivially (`generalLinearRootData_galoisAction`).
* Two invertible diagonal matrices are conjugate exactly if their entries agree up to a permutation
  (`isConj_diagonal_generalLinear_iff`). The later files use this for the Satake parameters.

The lattices are written as in `Functoriality.Examples.SplitTorus`: the characters are finitely supported functions
`ULift (Fin n) →₀ ℤ` and the cocharacters are functions `ULift (Fin n) → ℤ`. The root datum with these coordinates is
`TauCeti.GeneralLinear.diagonalRootDatum`.

An absolute root datum refers to characters over the algebraic closure of `F`. The comparison with the diagonal torus
over `F` is the general construction `AbsoluteRootData.ofSplit` in `Functoriality.Group.SplitRootData`.

## The other files

The following files are in `Functoriality/Examples/`.

* `GeneralLinearDual`: the dual group, its points, and the elements `diag(x₁, …, xₙ) ⋊ w` of the L-group.
* `GeneralLinearPinnedForm`: the pinned form over the field of constants and its standard subgroups `GL_n(𝒪_v)`.
* `GeneralLinearModels` and `GeneralLinearHyperspecial`: the hyperspecial subgroups are the conjugates of `GL_n(𝒪_v)`.
* `GeneralLinearBorel`, `GeneralLinearBorelConjugacy`, `GeneralLinearModulus` and `GeneralLinearCocharacters`: the Borel
  subgroups over `F_v`, their unramified characters and modulus characters, and the dominant cocharacters.
* `GeneralLinearSatake`: the Satake parameters of the constituents of unramified principal series.
* `GeneralLinearDeterminant`: the Satake parameters of one-dimensional representations.
* `GeneralLinearHecke`: the Hecke eigenvalues, and the uniqueness of the Satake parameter.
* `GeneralLinearSpherical`: the existence of the Satake parameter, and its relation to the Hecke polynomial.
* `GeneralLinearGlobal`: good places and Satake parameters of representations of `GL_n(𝔸)`.
* `GeneralLinearPrincipalHom` and `GeneralLinearLift`: an L-homomorphism from `𝔾ₘ` to `GL_n`, and the functorial lifts
  `ω ∘ det` along it. The characters `ω` as representations of `𝔾ₘ(𝔸)` are in `MultiplicativeGroup`.

The facts that hold for other groups too are in the other folders. The most important ones are:

* `Functoriality.Local.ChangeOfBorel`: the constituents of a principal series, and how the notions in the definition of
  a Satake parameter change if the Borel subgroup is conjugated. So it is enough to consider one Borel subgroup.
* `Functoriality.Local.HyperspecialConjugate` and `Functoriality.Local.ReductiveModelMaximal`: the conjugates of a
  hyperspecial subgroup are hyperspecial, and a reductive model cannot be enlarged.
* `Functoriality.Local.UnramifiedCharacter` and `Functoriality.Weil.SqrtNorm`: the unramified characters of `F_vˣ`, and
  the square root of the norm of the Weil group.
* `Functoriality.Dual.HomOfTrivialAction`: L-homomorphisms between L-groups with trivial actions of the Weil group.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv

namespace Functoriality

/-! ### The group and its points -/

section Points

variable (F : Type) [Field F] (n : ℕ)

/-- The group `GL_n` is connected and reductive. -/
theorem reductive_generalLinear : reductiveCommHopfAlgProperty F (generalLinear F n) :=
  (GeneralLinear.reductiveCoordinateHopfAlgebra F n).property

/-- The group `GL_n` is smooth. -/
instance smooth_generalLinear : Algebra.Smooth F (generalLinear F n).obj :=
  inferInstanceAs (Algebra.Smooth F (GeneralLinear.coordinateHopfAlgebra F n))

variable (A B : Type) [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [Algebra F B] [TopologicalSpace B] [IsTopologicalRing B]

open scoped TauCeti.PointTopology in
/-- The points of `GL_n` with values in a topological `F`-algebra `A` are the invertible `n × n` matrices over `A`, as a
topological group. The topology on the matrices is that of the unit group of the matrix ring: the entries of the matrix
and of its inverse are the coordinates. -/
noncomputable def generalLinearPoints : Points (generalLinear F n) A ≃ₜ* GL (Fin n) A :=
  GeneralLinear.pointsContinuousMulEquiv n

variable {F n A B}

open scoped TauCeti.PointTopology in
/-- As an isomorphism of groups, `generalLinearPoints` is the identification `GeneralLinear.pointsMulEquiv` of TauCeti,
which needs no topology on `A`. -/
@[simp]
theorem generalLinearPoints_apply (x : Points (generalLinear F n) A) :
    generalLinearPoints F n A x = GeneralLinear.pointsMulEquiv n x :=
  GeneralLinear.pointsContinuousMulEquiv_apply n x

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The value of a point of `GL_n` at the coordinate function `X_{ab}` is the entry of its matrix at `(a, b)`. -/
theorem generalLinear_ofConv_genericMatrix (x : Points (generalLinear F n) A) (a b : Fin n) :
    x.ofConv (GeneralLinear.genericMatrix F n a b) = (GeneralLinear.pointsMulEquiv n x).val a b := by
  rw [GeneralLinear.genericMatrix_apply, GeneralLinear.pointsMulEquiv_apply]
  exact (GeneralLinear.pointToGeneralLinear_apply n x a b).symm

open scoped TauCeti.PointTopology in
/-- The matrix of a point is natural in the algebra: a homomorphism `A → B` is applied to the entries. -/
theorem generalLinearPoints_mapValue (f : A →ₐ[F] B) (x : Points (generalLinear F n) A) :
    generalLinearPoints F n B (AlgHom.mapValue f x) =
      Matrix.GeneralLinearGroup.map (f : A →+* B) (generalLinearPoints F n A x) := by
  rw [generalLinearPoints_apply, generalLinearPoints_apply]
  exact GeneralLinear.pointsMulEquiv_mapValue n f x

end Points

/-! ### Conjugacy of diagonal matrices -/

section Diagonal

variable {n : ℕ}

/-- Conjugation by a permutation matrix permutes the entries of all diagonal matrices. -/
theorem exists_conj_diagonal_generalLinear_eq_comp (R : Type*) [CommRing R] (s : Equiv.Perm (Fin n)) :
    ∃ P : GL (Fin n) R, ∀ x : Fin n → Rˣ, P * Matrix.GeneralLinearGroup.diagonal x * P⁻¹ =
      Matrix.GeneralLinearGroup.diagonal (x ∘ s) :=
  ⟨permutationGL s⁻¹, fun x ↦ by
    rw [permutationGL_mul_diagGL_mul_inv, inv_inv]
    rfl⟩

/-- Two invertible diagonal matrices are conjugate exactly if their entries agree up to a permutation. -/
theorem isConj_diagonal_generalLinear_iff {R : Type*} [CommRing R] [IsDomain R] {x y : Fin n → Rˣ} :
    IsConj (Matrix.GeneralLinearGroup.diagonal x) (Matrix.GeneralLinearGroup.diagonal y) ↔
      ∃ s : Equiv.Perm (Fin n), y = x ∘ s := by
  constructor
  · intro hxy
    obtain ⟨s, hs⟩ := Matrix.isConj_diagonal_iff_exists_perm.mp
      (by simpa using (Units.coeHom (Matrix (Fin n) (Fin n) R)).map_isConj hxy)
    exact ⟨s, funext fun i ↦ Units.ext (congrFun hs i)⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨P, hP⟩ := exists_conj_diagonal_generalLinear_eq_comp R s
    exact isConj_iff.mpr ⟨P, hP x⟩

end Diagonal

/-! ### The root datum of `GL_n` -/

section RootDatum

/-- The base of the root datum of `GL_n` that belongs to the upper triangular matrices. The simple roots are
`e_i - e_{i+1}` (`mem_support_generalLinearBase_iff`); for `n = 0` there are none. -/
noncomputable def generalLinearBase : (n : ℕ) → (GeneralLinear.diagonalRootDatum.{0} n).Base
  | 0 => .ofIsEmpty _
  | r + 1 => GeneralLinear.diagonalRootBase r

/-- The simple roots of `GL_n` are the roots `e_i - e_{i+1}`. -/
theorem mem_support_generalLinearBase_iff {n : ℕ} {p : GeneralLinear.DiagonalRootIndex.{0} n} :
    p ∈ (generalLinearBase n).support ↔ (p.val.1.down : ℕ) + 1 = p.val.2.down := by
  cases n with
  | zero => exact isEmptyElim p
  | succ r =>
    refine (GeneralLinear.mem_diagonalRootBase_support r p).trans ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      simp
    · refine ⟨⟨p.val.1.down, by omega⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (GeneralLinear.diagonalSimpleRootIndex_fst r _).trans (ULift.down_injective (Fin.ext rfl))
      · exact (GeneralLinear.diagonalSimpleRootIndex_snd r _).trans (ULift.down_injective (Fin.ext h))

/-- The roots in the base of `GL_n` are the simple roots of the pair of the diagonal torus and the Borel subgroup of
upper triangular matrices, over every ring. -/
theorem isSimpleRoot_generalLinear_iff {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (m : ULift.{0} (Fin n) →₀ ℤ) :
    (GeneralLinear.splitMaximalTorus R n).IsSimpleRoot (GeneralLinear.UpperTriangular.definingHopfIdeal R n) m ↔
      ∃ p ∈ (generalLinearBase n).support, (GeneralLinear.diagonalRootDatum n).root p = m := by
  cases n with
  | zero =>
    refine iff_of_false (fun h ↦ ?_) fun ⟨p, _⟩ ↦ isEmptyElim p
    have hpos := ((SplitMaximalTorus.isSimpleRoot_iff _ _ _).mp h).1
    exact (Derivation.mem_nontrivialAdjointWeights.mp ((SplitMaximalTorus.isPositiveRoot_iff _ _ _).mp hpos).1).1
      (Subsingleton.elim _ _)
  | succ r =>
    refine (GeneralLinear.isSimpleRoot_iff_exists_diagonalSimpleRoot m).trans ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (GeneralLinear.mem_diagonalRootBase_support r _).mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, rfl⟩ := (GeneralLinear.mem_diagonalRootBase_support r p).mp hp
      exact ⟨i, rfl⟩

variable (F : Type) [Field F] (n : ℕ)

/-- The roots `e_i - e_j` are the nonzero weights of the diagonal torus on the Lie algebra. -/
private theorem range_root_eq_nontrivialAdjointWeights :
    Set.range (fun p ↦ Multiplicative.ofAdd ((GeneralLinear.diagonalRootDatum.{0} n).root p)) =
      Derivation.nontrivialAdjointWeights (GeneralLinear.splitMaximalTorus F n).coordinateMap.hom := by
  rw [GeneralLinear.splitMaximalTorus_coordinateMap]
  exact GeneralLinear.range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights

/-- The reflection for the root `e_i - e_j` of `GL_n` belongs to the Weyl group of the diagonal torus: it is given by
the matrix of the transposition of `i` and `j`. -/
theorem exists_mem_weylGroup_reflection_generalLinear (p : GeneralLinear.DiagonalRootIndex.{0} n) :
    ∃ w ∈ BialgHom.weylGroup (GeneralLinear.splitMaximalTorus F n).coordinateMap.hom
      (GeneralLinear.splitMaximalTorus F n).surjective, ∀ m : ULift.{0} (Fin n) →₀ ℤ, w (Multiplicative.ofAdd m) =
        Multiplicative.ofAdd ((GeneralLinear.diagonalRootDatum n).reflection p m) := by
  simp only [GeneralLinear.splitMaximalTorus_coordinateMap]
  refine ⟨_, GeneralLinear.characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap (R := F)
    (Equiv.swap p.val.1.down p.val.2.down), fun m ↦ (SplitTorus.characterRelabel_apply _ _).trans ?_⟩
  refine congrArg Multiplicative.ofAdd (Finsupp.ext fun a ↦ ?_)
  rw [GeneralLinear.diagonalRootDatum_reflection_apply, Finsupp.equivMapDomain_apply, Equiv.permCongr_def,
    Equiv.symm_trans_swap_trans, Equiv.symm_swap]
  rfl

/-- The **absolute root datum** of `GL_n`: the diagonal torus, the lattices `ℤⁿ` and `ℤⁿ` with the standard pairing, the
roots `e_i - e_j` and the simple roots `e_i - e_{i+1}`. -/
noncomputable def generalLinearRootData :
    AbsoluteRootData (generalLinear F n) (GeneralLinear.DiagonalRootIndex.{0} n) (ULift.{0} (Fin n) →₀ ℤ)
      (ULift.{0} (Fin n) → ℤ) :=
  AbsoluteRootData.ofSplit (reductive_generalLinear F n) (GeneralLinear.splitMaximalTorus F n)
    (GeneralLinear.diagonalRootDatum n) (generalLinearBase n) (by exact range_root_eq_nontrivialAdjointWeights F n)
    (by exact fun p _ ↦ exists_mem_weylGroup_reflection_generalLinear F n p)

/-- The torus of the absolute root datum is the group of diagonal matrices. -/
theorem generalLinearRootData_torus :
    (generalLinearRootData F n).torus = GeneralLinear.diagonalTorusDefiningIdeal F n :=
  GeneralLinear.splitMaximalTorus_definingIdeal F n

/-- The root datum of `GL_n` is the coordinate root datum of TauCeti. -/
theorem generalLinearRootData_rootDatum :
    (generalLinearRootData F n).rootDatum = GeneralLinear.diagonalRootDatum n :=
  rfl

/-- The base of the root datum of `GL_n` consists of the roots `e_i - e_{i+1}`. -/
theorem mem_support_generalLinearRootData_base_iff {p : GeneralLinear.DiagonalRootIndex.{0} n} :
    p ∈ (generalLinearRootData F n).base.support ↔ (p.val.1.down : ℕ) + 1 = p.val.2.down :=
  mem_support_generalLinearBase_iff

/-- The pairing of characters and cocharacters of the diagonal torus is the standard one, `⟨m, y⟩ = ∑ i, m i * y i`. -/
theorem generalLinearRootData_toLinearMap_apply (m : ULift.{0} (Fin n) →₀ ℤ) (y : ULift.{0} (Fin n) → ℤ) :
    (generalLinearRootData F n).rootDatum.toLinearMap m y = ∑ i, m i * y i := by
  rw [generalLinearRootData_rootDatum, GeneralLinear.diagonalRootDatum_toLinearMap, SplitTorus.dotPairing_apply]
  exact Finsupp.sum_fintype _ _ fun i ↦ zero_mul _

/-- The root with the index `(i, j)` is `e_i - e_j`. -/
theorem generalLinearRootData_root (p : GeneralLinear.DiagonalRootIndex.{0} n) :
    (generalLinearRootData F n).rootDatum.root p = Finsupp.single p.val.1 1 - Finsupp.single p.val.2 1 := by
  ext a
  simp [generalLinearRootData_rootDatum, Finsupp.single_apply]

/-- The coroot with the index `(i, j)` is `e_i - e_j`. -/
theorem generalLinearRootData_coroot (p : GeneralLinear.DiagonalRootIndex.{0} n) :
    (generalLinearRootData F n).rootDatum.coroot p = Pi.single p.val.1 1 - Pi.single p.val.2 1 := by
  ext a
  simp [generalLinearRootData_rootDatum, Pi.single_apply]

/-- The character `e_i` of the diagonal torus is the matrix entry at `(i, i)`. -/
theorem generalLinearRootData_characterEquiv_single_val (i : Fin n) :
    ((generalLinearRootData F n).characterEquiv (Finsupp.single (ULift.up i) 1)).toMul.val = 1 ⊗ₜ[F]
      (CommHopfAlgCat.mkQuotient (generalLinear F n).obj (generalLinearRootData F n).torus).hom
        (GeneralLinear.genericMatrix F n i i) :=
  SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq _ (by
    rw [GeneralLinear.splitMaximalTorus_coordinateMap, GeneralLinear.genericMatrix_apply]
    exact (GeneralLinear.diagonalTorusCoordinateMap_X i i).trans (ite_eq_left rfl))

/-- The Galois group acts trivially on the root datum of `GL_n`. -/
theorem generalLinearRootData_galoisAction : (generalLinearRootData F n).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

end RootDatum

end Functoriality
