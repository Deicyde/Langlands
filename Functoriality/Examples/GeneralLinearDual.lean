/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
public import Functoriality.Examples.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.Basic
import Functoriality.Local.ChangeOfFrobenius
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple

/-!
# The dual group of `GL_n`

This file gives the dual group of `GL_n` over a field `F`, for the absolute root datum `generalLinearRootData F n`. It
is the group `GL_n` over `ℂ` with the trivial action of the Galois group.

* `generalLinearPinning K n` is the standard pinning of `GL_n` over a field `K`: the diagonal torus, the Borel subgroup
  of upper triangular matrices, and the matrix unit `E_{i,i+1}` as the root vector for the simple root `e_i - e_{i+1}`.
  TauCeti has it for `n ≥ 1`. For `n = 0` there are no simple roots, and so no root vectors to choose. The dual group
  uses this pinning over `ℂ`, and the pinned form in `Functoriality.Examples.GeneralLinearPinnedForm` uses it over the
  field of constants.
* `generalLinearDualGroup F n` is the dual group. The characters of its diagonal torus are the cocharacters `ℤⁿ` of the
  diagonal torus of `GL_n` over `F`, with the same coordinates. The simple roots match because the root `e_i - e_j` and
  its coroot have the same coordinates.
* `generalLinearDualPoints F n` identifies the group of complex points with `GL (Fin n) ℂ`. The point of the dual torus
  that belongs to a homomorphism `τ : ℤⁿ → ℂˣ` is `diag(τ(e₁), …, τ(eₙ))` (`generalLinearDualPoints_torusPoint`).
* `generalLinearParameter x w` is the element `diag(x₁, …, xₙ) ⋊ w` of the L-group. The Satake parameters in
  `Functoriality.Examples.GeneralLinearSatake` have this form.
* `exists_generalLinearParameter_eq_conj_iff`: two elements `diag(x) ⋊ w` and `diag(y) ⋊ w` are conjugate under the dual
  group exactly if `y` is a permutation of `x`.

The action on the dual group is trivial (`generalLinearDualGroup_action`, `generalLinearDualGroup_weilAction`), so in
the L-group the Weil group commutes with the dual group (`generalLinearDualGroup_inr_mul_inl`), and conjugation by the
dual group is conjugation of the first component (`generalLinearDualGroup_conj`).
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv SemidirectProduct

namespace Functoriality

/-! ### The standard pinning -/

section Pinning

variable (K : Type) [Field K]

/-- The group `GL_n` is reductive over the spectrum of a field, in the form that a pinning uses. -/
private theorem reductiveOver_generalLinear (n : ℕ) :
    reductiveCommHopfAlgPropertyOver K (FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n)) := by
  have h : GeneralLinear.finiteTypeCoordinateHopfAlgebra K n =
      FiniteTypeCommHopfAlgCat.of K (GeneralLinear.coordinateHopfAlgebra K n) :=
    ObjectProperty.FullSubcategory.ext (GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj K n)
  exact h ▸ GeneralLinear.reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra K n

/-- The **standard pinning** of `GL_n` over a field: the diagonal torus, the Borel subgroup of upper triangular
matrices, and the matrix units `E_{i,i+1}` as root vectors. For `n ≥ 1` this is `TauCeti.GeneralLinear.standardPinning`;
for `n = 0` there are no root vectors. -/
noncomputable def generalLinearPinning : (n : ℕ) → Pinning K (GeneralLinear.coordinateHopfAlgebra K n) n
  | 0 =>
    { reductive := by exact reductiveOver_generalLinear K 0
      torus := GeneralLinear.splitMaximalTorus K 0
      borel := GeneralLinear.UpperTriangular.definingHopfIdeal K 0
      isBorel := by exact GeneralLinear.UpperTriangular.isBorelOver_definingHopfIdeal K 0
      borel_le_torus := by exact GeneralLinear.UpperTriangular.definingHopfIdeal_le_splitMaximalTorus_definingIdeal K 0
      rootSpaceEquiv α := False.elim (by
        obtain ⟨p, -⟩ := (isSimpleRoot_generalLinear_iff α.val).mp α.property
        exact isEmptyElim p) }
  | r + 1 => GeneralLinear.standardPinning K r

variable (n : ℕ)

/-- The torus of the standard pinning is the group of diagonal matrices. -/
@[simp]
theorem generalLinearPinning_torus : (generalLinearPinning K n).torus = GeneralLinear.splitMaximalTorus K n := by
  cases n with
  | zero => rfl
  | succ r => exact GeneralLinear.standardPinning_torus

/-- The Borel subgroup of the standard pinning is the group of upper triangular matrices. -/
@[simp]
theorem generalLinearPinning_borel :
    (generalLinearPinning K n).borel = GeneralLinear.UpperTriangular.definingHopfIdeal K n := by
  cases n with
  | zero => rfl
  | succ r => exact GeneralLinear.standardPinning_borel

/-- The simple roots of the standard pinning are the roots `e_i - e_{i+1}`. -/
theorem isSimpleRoot_generalLinearPinning_iff (m : ULift.{0} (Fin n) →₀ ℤ) :
    (generalLinearPinning K n).torus.IsSimpleRoot (generalLinearPinning K n).borel m ↔
      ∃ p ∈ (generalLinearBase n).support, (GeneralLinear.diagonalRootDatum n).root p = m := by
  rw [generalLinearPinning_torus, generalLinearPinning_borel, isSimpleRoot_generalLinear_iff]

/-- The root vector of the standard pinning for the simple root `e_i - e_{i+1}` is the matrix unit `E_{i,i+1}`. -/
theorem generalLinearPinning_rootVector {p : GeneralLinear.DiagonalRootIndex.{0} n}
    (hp : (generalLinearPinning K n).torus.IsSimpleRoot (generalLinearPinning K n).borel
      ((GeneralLinear.diagonalRootDatum n).root p)) :
    (generalLinearPinning K n).rootVector ⟨_, hp⟩ =
      GeneralLinear.matrixUnitTangent p.val.1.down p.val.2.down := by
  obtain ⟨q, hq, hqp⟩ := (isSimpleRoot_generalLinearPinning_iff K n _).mp hp
  obtain rfl := (GeneralLinear.diagonalRootDatum n).root.injective hqp
  cases n with
  | zero => exact (IsEmpty.false q).elim
  | succ r =>
    obtain ⟨i, rfl⟩ := (GeneralLinear.mem_diagonalRootBase_support r q).mp hq
    refine (congrArg (GeneralLinear.standardPinning K r).rootVector (Subtype.ext ?_)).trans
      ((GeneralLinear.standardPinning_rootVector i).trans ?_)
    · exact (GeneralLinear.standardPinningSimpleRootEquiv_apply i).symm
    · simp

end Pinning

section DualGroup

variable (F : Type) [Field F] (n : ℕ)

/-- The **dual group** of `GL_n`: the group `GL_n` over `ℂ` with its standard pinning and the trivial action of the
Galois group. The characters of its diagonal torus are the cocharacters `ℤⁿ` of the diagonal torus over `F`. -/
noncomputable def generalLinearDualGroup : DualGroup (generalLinearRootData F n) where
  coord := GeneralLinear.coordinateHopfAlgebra ℂ n
  rank := n
  pinning := generalLinearPinning ℂ n
  charEquiv := (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm.toAddEquiv
  isSimpleRoot_iff y := by
    refine (isSimpleRoot_generalLinearPinning_iff ℂ n _).trans (exists_congr fun p ↦ and_congr_right fun _ ↦ ?_)
    rw [generalLinearRootData_rootDatum, GeneralLinear.diagonalRootDatum_root, GeneralLinear.diagonalRootDatum_coroot,
      ← GeneralLinear.coe_diagonalRoot]
    exact ⟨fun h ↦ congrArg (⇑) h, fun h ↦ DFunLike.coe_injective h⟩
  reflection_mem_weylGroup p _ := by
    simp only [generalLinearPinning_torus]
    obtain ⟨w, hw, h⟩ := exists_mem_weylGroup_reflection_generalLinear ℂ n p
    convert hw using 1
    refine MulEquiv.ext fun m ↦ (congrArg Multiplicative.ofAdd (Finsupp.ext fun a ↦ ?_)).trans (h m.toAdd).symm
    refine Eq.trans ?_ (GeneralLinear.diagonalRootDatum_reflection_apply p m.toAdd a).symm
    exact GeneralLinear.diagonalRootDatum_coreflection_apply p _ a
  action := 1
  isOpen_ker_action := by simp
  comapOfIso_action σ := by
    rw [generalLinearRootData_galoisAction]
    refine (Pinning.comapOfIso_refl _).trans ((Pinning.reindex_refl _).symm.trans (congrArg _ ?_))
    ext m
    simp

/-- The Galois group acts trivially on the dual group of `GL_n`. -/
theorem generalLinearDualGroup_action : (generalLinearDualGroup F n).action = 1 :=
  rfl

open scoped TauCeti.PointTopology in
/-- The group of complex points of the dual group of `GL_n` is `GL_n(ℂ)`, as a topological group. -/
noncomputable def generalLinearDualPoints : (generalLinearDualGroup F n).Points ≃ₜ* GL (Fin n) ℂ :=
  generalLinearPoints ℂ n ℂ

/-- The homomorphism from the dual torus to the dual group of `GL_n` is the inclusion of the diagonal matrices. -/
theorem generalLinearDualPoints_mapDomain
    (t : WithConv (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin n) →₀ ℤ)) →ₐ[ℂ] ℂ)) :
    generalLinearDualPoints F n (BialgHom.mapDomain (generalLinearPinning ℂ n).torus.coordinateMap.hom t) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ SplitTorus.pointsMulEquiv t (ULift.up i) := by
  have h : BialgHom.mapDomain (generalLinearPinning ℂ n).torus.coordinateMap.hom t = GeneralLinear.diagonalPoint
      (GeneralLinear.diagonalTorusCoordinates (SplitTorus.pointsMulEquiv t)) := by
    rw [← GeneralLinear.diagonalTorusPoints_eq_diagonalPoint,
      ← GeneralLinear.mapPointsFunctor_diagonalTorusCoordinateMap_app (CommAlgCat.of ℂ ℂ) t,
      generalLinearPinning_torus, GeneralLinear.splitMaximalTorus_coordinateMap]
    rfl
  rw [h]
  refine (generalLinearPoints_apply _).trans ((GeneralLinear.pointsMulEquiv_diagonalPoint _).trans
    (congrArg _ (funext fun i ↦ ?_)))
  exact GeneralLinear.diagonalTorusCoordinates_apply _ _

/-- The diagonal matrices are semisimple elements of the dual group of `GL_n`. -/
theorem isSemisimplePoint_generalLinearDualPoints_symm_diagonal (x : Fin n → ℂˣ) :
    HopfAlgebra.IsSemisimplePoint ((generalLinearDualPoints F n).symm (Matrix.GeneralLinearGroup.diagonal x)) := by
  have h := (generalLinearDualPoints_mapDomain F n ((SplitTorus.pointsMulEquiv (R := ℂ)).symm fun i ↦ x i.down)).trans
    (congrArg _ (funext fun i ↦ congrFun (MulEquiv.apply_symm_apply _ _) (ULift.up i)))
  exact ((congrArg _ h.symm).trans ((generalLinearDualPoints F n).symm_apply_apply _)).symm ▸
    (DiagonalizableGroup.isSemisimplePoint _).mapDomain _

/-- The point of the dual torus with the parameter `τ ∈ Hom(ℤⁿ, ℂˣ)` is the diagonal matrix with the entries
`τ(e_i)`. -/
theorem generalLinearDualPoints_torusPoint (τ : Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ) :
    generalLinearDualPoints F n ((generalLinearDualGroup F n).torusPoint τ) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ τ (Multiplicative.ofAdd (Pi.single (ULift.up i) 1)) := by
  simp only [DualGroup.torusPoint, MonoidHom.comp_apply]
  refine (generalLinearDualPoints_mapDomain F n _).trans (congrArg _ (funext fun i ↦ Units.ext ?_))
  refine (SplitTorus.pointsMulEquiv_apply_coe _ _).trans ((DiagonalizableGroup.point_single_one _ _).trans ?_)
  exact congrArg (fun y ↦ ((τ (Multiplicative.ofAdd y) : ℂˣ) : ℂ)) (Finsupp.coe_single _ _)

end DualGroup

section LGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {n : ℕ}

/-- The Weil group acts trivially on the dual group of `GL_n`. -/
theorem generalLinearDualGroup_weilAction (w : WeilGroup k F) : (generalLinearDualGroup F n).weilAction k w = 1 :=
  rfl

/-- The Weil group commutes with the dual group of `GL_n` in the L-group. -/
theorem generalLinearDualGroup_inr_mul_inl (g : (generalLinearDualGroup F n).Points) (w : WeilGroup k F) :
    (inr w * inl g : (generalLinearDualGroup F n).LGroup k) = inl g * inr w :=
  DualGroup.inr_mul_inl_of_weilAction_eq_one _ (generalLinearDualGroup_weilAction w) g

/-- Conjugation by the dual group of `GL_n` in the L-group: `g (x ⋊ w) g⁻¹ = g x g⁻¹ ⋊ w`. -/
theorem generalLinearDualGroup_conj (g x : (generalLinearDualGroup F n).Points) (w : WeilGroup k F) :
    (inl g * (inl x * inr w) * (inl g)⁻¹ : (generalLinearDualGroup F n).LGroup k) = inl (g * x * g⁻¹) * inr w := by
  rw [← map_inv, mul_assoc, mul_assoc, generalLinearDualGroup_inr_mul_inl, map_mul, map_mul]
  simp only [mul_assoc]

/-- The element `diag(x₁, …, xₙ) ⋊ w` of the L-group of `GL_n`. -/
noncomputable def generalLinearParameter (x : Fin n → ℂˣ) (w : WeilGroup k F) : (generalLinearDualGroup F n).LGroup k :=
  inl ((generalLinearDualPoints F n).symm (Matrix.GeneralLinearGroup.diagonal x)) * inr w

/-- The element `τ ⋊ w` for a point `τ` of the dual torus is `diag(τ(e₁), …, τ(eₙ)) ⋊ w`. -/
theorem generalLinearDualGroup_inl_torusPoint_mul_inr (τ : Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ)
    (w : WeilGroup k F) :
    (inl ((generalLinearDualGroup F n).torusPoint τ) * inr w : (generalLinearDualGroup F n).LGroup k) =
      generalLinearParameter (fun i ↦ τ (Multiplicative.ofAdd (Pi.single (ULift.up i) 1))) w := by
  rw [generalLinearParameter, ← generalLinearDualPoints_torusPoint F, ContinuousMulEquiv.symm_apply_apply]

/-- Two elements `diag(x) ⋊ w` and `diag(y) ⋊ w` of the L-group of `GL_n` are conjugate under the dual group exactly if
`y` is a permutation of `x`. -/
theorem exists_generalLinearParameter_eq_conj_iff {x y : Fin n → ℂˣ} {w : WeilGroup k F} :
    (∃ g : (generalLinearDualGroup F n).Points,
      generalLinearParameter y w = inl g * generalLinearParameter x w * (inl g)⁻¹) ↔
        ∃ s : Equiv.Perm (Fin n), y = x ∘ s := by
  -- both sides say that the diagonal matrices are conjugate
  have h (g : (generalLinearDualGroup F n).Points) :
      generalLinearParameter y w = inl g * generalLinearParameter x w * (inl g)⁻¹ ↔
        generalLinearDualPoints F n g * Matrix.GeneralLinearGroup.diagonal x * (generalLinearDualPoints F n g)⁻¹ =
          Matrix.GeneralLinearGroup.diagonal y := by
    rw [generalLinearParameter, generalLinearParameter, generalLinearDualGroup_conj, mul_left_inj, inl_inj, eq_comm,
      ContinuousMulEquiv.eq_symm_apply, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
  simp only [h]
  exact (((generalLinearDualPoints F n).toEquiv.exists_congr fun g ↦ .rfl).trans isConj_iff.symm).trans
    isConj_diagonal_generalLinear_iff

end LGroup

end Functoriality
