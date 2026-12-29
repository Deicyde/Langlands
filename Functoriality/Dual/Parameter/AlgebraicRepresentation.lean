/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.MonodromyGroup
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Semisimple.CommutativeImage
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# Parameters in algebraic representations

An `n`-dimensional algebraic representation of the affine group `D ⋊ Δ` is a homomorphism `D ⋊ Δ → GL_n` of affine
groups. It is given by a homomorphism `r` of Hopf algebras in the other direction, from TauCeti's coordinate ring
`GeneralLinear.coordinateHopfAlgebra K n` to the coordinate ring of `D ⋊ Δ`. Its composition with a parameter `φ` of `Γ`
is a representation of `Γ` on `K ^ n` (`LParameter.toGL φ r`, a homomorphism to `GL_n(K)`; as a representation it is
TauCeti's `Representation.ofGL (toGL φ r)`).

## Main results

* `LParameter.continuous_toGL`: this representation is continuous.
* `LParameter.toGL_semidirectFst_apply`: if `Δ` acts trivially on `D`, then the algebraic representations of `D` itself
  are among these representations.
* `LParameter.mulVec_mem_of_mem_subgroupPoints_zariskiClosure`: a subspace of `K ^ n` that is stable under the image of
  `φ` is stable under the Zariski closure `J` of this image.
* `LParameter.isSemisimpleRepresentation_toGL`: if the identity component `J°` is reductive, then the representation is
  semisimple. For reductive `D` this applies to all semisimple parameters
  (`LParameter.isSemisimple_iff_reductive_zariskiClosure`).
* `LParameter.exists_det_pow_eq_one`: if `J°` is semisimple, then the determinant of every subrepresentation has finite
  order.
* `LParameter.centerWeightSpace φ r c`: the weight space in `K ^ n` of the connected centre of `J` for the character
  that is the restriction of `c`. If the connected centre is a torus, then `K ^ n` is the sum of these spaces
  (`LParameter.iSup_centerWeightSpace_eq_top`).

*Proof of the main results.* The condition that a point of `D ⋊ Δ` maps a subspace of `K ^ n` to itself is closed, so
the subspace is stable under `Γ` if and only if it is stable under `J`. The group `J` is linearly reductive if `J°` is
reductive. If `J°` is semisimple, then it has no nontrivial characters, so the determinant of a representation of `J`
factors through the finite group `J/J°`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 22.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)

namespace Functoriality

universe u

section

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q]
  {ρ : Q →* Aut H.obj} {n : ℕ}

/-- The homomorphism `D(K) ⋊ Δ → GL_n(K)` of an `n`-dimensional **algebraic representation** of `D ⋊ Δ`. The
representation is a homomorphism `D ⋊ Δ → GL_n` of affine groups, given by a homomorphism `r` of the coordinate rings in
the other direction. -/
noncomputable def pointsRepresentation (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) :
    WithConv (H →ₐ[K] K) ⋊[pointsAction ρ K] Q →* GL (Fin n) K :=
  (pointsMulEquiv n).toMonoidHom.comp ((BialgHom.mapDomain r).comp (semidirectPoint ρ K))

end

/-- **Eigenvectors in the summands.** Let `f` be an endomorphism of a finite-dimensional space `V`, and let `V` be the
sum of subspaces `W i` that `f` maps to themselves. Then `f` has for every eigenvalue an eigenvector that lies in one of
the subspaces `W i`. -/
theorem exists_hasEigenvector_mem_of_iSup_eq_top {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} {W : ι → Submodule K V} (hW : ⨆ i, W i = ⊤)
    (hf : ∀ i, ∀ w ∈ W i, f w ∈ W i) {α : K} (hα : f.HasEigenvalue α) : ∃ i, ∃ w ∈ W i, f.HasEigenvector α w := by
  by_contra! h
  -- otherwise `f - α` is injective, hence surjective, on all `W i`
  have hle (i : ι) : W i ≤ LinearMap.range (f - α • 1) := fun w hw ↦ by
    let g : Module.End K (W i) := f.restrict (hf i) - α • 1
    have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun u hu ↦ by_contra fun hu₀ ↦ h i u u.2
      ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 (congrArg Subtype.val hu)), fun h₀ ↦ hu₀ (Subtype.ext h₀)⟩
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hg ⟨w, hw⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  -- so `f - α` is surjective, hence injective, on `V`
  exact hα (Module.End.eigenspace_def.trans
    (LinearMap.ker_eq_bot_iff_range_eq_top.2 (top_le_iff.1 (hW.ge.trans (iSup_le hle)))))

/-! ### Algebraic representations of an affine group -/

section AffineGroup

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {n : ℕ}

/-- An algebraic representation `r` of an affine group makes `K ^ n` a comodule. A point `x` acts on it by the matrix
`r(x)`. -/
private theorem basePointsRepresentation_corestrictStandardComodule (r : coordinateHopfAlgebra K n →ₐc[K] H)
    (x : WithConv (H →ₐ[K] K)) (v : Fin n → K) :
    letI := GeneralLinear.corestrictStandardComodule K n r
    Comodule.basePointsRepresentation (H := H) (Fin n → K) x v =
      (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v := by
  let _ := GeneralLinear.standardComodule K n
  rw [GeneralLinear.pointsMulEquiv_apply]
  exact (LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict r x) v).trans
    (GeneralLinear.basePointsRepresentation_eq_mulVec K n _ v)

/-- The matrix coefficients `x ↦ l (r(x) v)` of an algebraic representation `r` are regular functions. -/
private theorem exists_ofConv_eq_apply_mulVec (r : coordinateHopfAlgebra K n →ₐc[K] H)
    (l : Module.Dual K (Fin n → K)) (v : Fin n → K) :
    ∃ c : H, ∀ x : WithConv (H →ₐ[K] K),
      x.ofConv c = l ((pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v) := by
  let _ := GeneralLinear.corestrictStandardComodule K n r
  refine ⟨Comodule.matrixCoefficient (C := H) l v, fun x ↦ ?_⟩
  rw [Comodule.apply_matrixCoefficient, basePointsRepresentation_corestrictStandardComodule]

/-- Let `r` be an algebraic representation of a linearly reductive group over an algebraically closed field of
characteristic zero. Every subspace that is stable under the group of the points has a stable complement. -/
private theorem exists_isCompl_of_linearlyReductive [IsAlgClosed K] [CharZero K]
    (hH : linearlyReductiveCommHopfAlgProperty K H.obj) (r : coordinateHopfAlgebra K n →ₐc[K] H)
    {W : Submodule K (Fin n → K)}
    (hW : ∀ x : WithConv (H →ₐ[K] K), ∀ v ∈ W, (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v ∈ W) :
    ∃ W', IsCompl W W' ∧
      ∀ x : WithConv (H →ₐ[K] K), ∀ v ∈ W', (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v ∈ W' := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero K _
  let _ := GeneralLinear.corestrictStandardComodule K n r
  simp only [← basePointsRepresentation_corestrictStandardComodule] at hW ⊢
  obtain ⟨N, hN⟩ := ((linearlyReductiveCommHopfAlgProperty_iff K _).1 hH).isCompletelyReducible.exists_isCompl
    (Subcomodule.ofBasePointsStable W fun x v hv ↦ hW x v hv)
  rw [Subcomodule.ofBasePointsStable_toSubmodule] at hN
  exact ⟨N.toSubmodule, hN, fun x v hv ↦ Comodule.basePointsRepresentation_mem N x hv⟩

/-- Let `r` be an algebraic representation of a semisimple group over an algebraically closed field of characteristic
zero. The points act on a stable subspace `W` with determinant one, because the determinant is a character of the group,
and a semisimple group has no nontrivial characters. -/
private theorem det_eq_one_of_semisimple [IsAlgClosed K] [CharZero K] (hH : semisimpleCommHopfAlgProperty K H)
    (r : coordinateHopfAlgebra K n →ₐc[K] H) {W : Submodule K (Fin n → K)}
    (hW : ∀ x : WithConv (H →ₐ[K] K), ∀ v ∈ W, (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v ∈ W)
    {x : WithConv (H →ₐ[K] K)} {T : Module.End K W}
    (hT : ∀ v : W, (T v : Fin n → K) = (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v) :
    LinearMap.det T = 1 := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero K _
  let _ := GeneralLinear.corestrictStandardComodule K n r
  simp only [← basePointsRepresentation_corestrictStandardComodule] at hW hT
  let N : Subcomodule K H (Fin n → K) := .ofBasePointsStable W fun x v hv ↦ hW x v hv
  have hN : N.toSubmodule = W := Subcomodule.ofBasePointsStable_toSubmodule _ _
  let b := Module.finBasis K N
  -- the determinant of the matrix of the coefficients of `N` is a group-like element, so it is `1`
  have h₁ : (Comodule.coefficientMatrix (C := H) b).det = 1 :=
    congrArg GroupLike.val (hH.groupLike_eq_one ⟨_, Comodule.isGroupLikeElem_det_coefficientMatrix b⟩)
  have h₂ : LinearMap.det (Comodule.basePointsRepresentation (H := H) N x) = 1 := by
    rw [Comodule.basePointsRepresentation_eq_conj_endOfPoint, LinearEquiv.conj_apply, LinearMap.comp_assoc,
      LinearMap.det_conj, ← LinearMap.det_toMatrix (b.baseChange K), Comodule.toMatrix_endOfPoint,
      ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h₁, map_one]
  let e : N ≃ₗ[K] W := N.toSubmoduleEquiv.trans (LinearEquiv.ofEq _ _ hN)
  have he (w : N) : (e w : Fin n → K) = w := N.coe_toSubmoduleEquiv_apply w
  rw [← h₂, ← LinearMap.det_conj _ e]
  congr 1
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [hT, he, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    e.symm_apply_apply, he, N.coe_basePointsRepresentation]

/-- The restriction of an algebraic representation `r` to a closed subgroup `I` has the matrix `r(x)` at a point `x` of
`I`. -/
private theorem mapDomain_mkQuotient_comp (r : coordinateHopfAlgebra K n →ₐc[K] H) (I : HopfIdeal K H)
    (x : WithConv (CommHopfAlgCat.quotient H.obj I →ₐ[K] K)) :
    BialgHom.mapDomain ((CommHopfAlgCat.mkQuotient H.obj I).hom.comp r) x =
      BialgHom.mapDomain r (quotientPointsHom H.obj I (.of K K) x) := by
  ext c
  rw [mapDomain_apply_apply, mapDomain_apply_apply, quotientPointsHom_apply_apply, BialgHom.comp_apply,
    CommHopfAlgCat.mkQuotient_apply]

end AffineGroup

namespace LParameter

variable {K : Type u} [Field K] [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {n : ℕ}

/-! ### The representation of a parameter -/

/-- The representation of `Γ` on `K ^ n` that is the composition of a parameter `φ` with an algebraic representation of
`D ⋊ Δ`, as a homomorphism to `GL_n(K)`. The algebraic representation is given by the homomorphism `r` of coordinate
rings. -/
noncomputable def toGL (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) : Γ →* GL (Fin n) K :=
  (pointsMulEquiv n).toMonoidHom.comp ((BialgHom.mapDomain r).comp (semidirectPointHom φ))

/-- The value at `γ` of the representation of a parameter `φ` is the matrix of the point `(φ γ, η γ)`. -/
theorem toGL_apply (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) (γ : Γ) :
    toGL φ r γ = pointsRepresentation r ⟨φ γ, η γ⟩ :=
  congrArg (fun x ↦ pointsMulEquiv n (BialgHom.mapDomain r x)) (semidirectPointHom_apply φ γ)

/-- An element `γ` of `Γ` acts on `K ^ n` by the matrix `toGL φ r γ`. -/
theorem ofGL_toGL_apply (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) (γ : Γ) (v : Fin n → K) :
    Representation.ofGL (toGL φ r) γ v = (toGL φ r γ).val.mulVec v := by
  rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]

/-- The representation of the restriction of a parameter along `f` is the restriction of its representation. -/
@[simp]
theorem toGL_comap_apply {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ'] (f : Γ' →ₜ* Γ) (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) (γ : Γ') :
    toGL (φ.comap f) r γ = toGL φ r (f γ) := by
  rw [toGL_apply, toGL_apply, LParameter.comap_apply]
  rfl

/-- **Algebraic representations of `D`.** If `Δ` acts trivially on `D`, then an algebraic representation `r` of `D` is,
by the projection from `D ⋊ Δ` to `D`, an algebraic representation of `D ⋊ Δ`. In this representation an element `γ` of
`Γ` acts by the matrix `r(φ γ)`. -/
theorem toGL_semidirectFst_apply (φ : LParameter (1 : Q →* Aut H.obj) η K) (r : coordinateHopfAlgebra K n →ₐc[K] H)
    (γ : Γ) :
    toGL φ ((semidirectFst H.obj Q).hom.comp r) γ = pointsMulEquiv n (BialgHom.mapDomain r (φ γ)) := by
  rw [toGL_apply, pointsRepresentation, MonoidHom.comp_apply, MonoidHom.comp_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, mapDomain_semidirectFst]
  rfl

/-- The representation of a parameter of a locally compact group is continuous. -/
theorem continuous_toGL [IsTopologicalRing K] [DiscreteTopology Q] [WeaklyLocallyCompactSpace Γ] (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) : Continuous (toGL φ r) := by
  have h : Continuous fun γ ↦ BialgHom.mapDomain r (semidirectPointHom φ γ) :=
    PointTopology.continuous_withConv_iff.2 fun c ↦ by
      simp only [mapDomain_apply_apply]
      exact (PointTopology.continuous_eval_ofConv (r c)).comp (continuous_semidirectPointHom φ)
  exact ((GeneralLinear.pointsContinuousMulEquiv (k := K) (R := K) n).continuous.comp h).congr fun γ ↦
    GeneralLinear.pointsContinuousMulEquiv_apply n _

/-- **Stable subspaces.** A subspace of `K ^ n` that is stable under the image of `φ` is stable under all points of the
Zariski closure of this image. -/
theorem mulVec_mem_of_mem_subgroupPoints_zariskiClosure {φ : LParameter ρ η K}
    {r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra} {W : Submodule K (Fin n → K)}
    (hW : ∀ γ, ∀ v ∈ W, (toGL φ r γ).val.mulVec v ∈ W) {x : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[K] K)}
    (hx : x ∈ subgroupPoints (zariskiClosure φ)) {v : Fin n → K} (hv : v ∈ W) :
    (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v ∈ W := by
  by_contra h
  -- a functional `l` that vanishes on `W` gives a regular function that vanishes on the image of `φ`
  obtain ⟨l, hl, hlW⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨c, hc⟩ := exists_ofConv_eq_apply_mulVec (H := semidirectGroup ρ) r l v
  refine hl ((hc x).symm.trans (mem_subgroupPoints_iff.1 hx c (mem_zariskiClosure_iff.2 fun γ ↦ ?_)))
  have h₁ := hW γ v hv
  rw [toGL_apply] at h₁
  exact (hc _).trans (hlW h₁)

/-! ### Weight spaces of the connected centre -/

/-- The **weight space** of the connected centre `A_φ` of the Zariski closure of the image of `φ` in an algebraic
representation of `D ⋊ Δ`, for the character of `A_φ` that is the restriction of the function `c` on `D`. It consists of
the vectors `v` with `t v = c(t) v` for all points `t` of `A_φ`. -/
noncomputable def centerWeightSpace [PerfectField K] (φ : LParameter ρ η K)
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) (c : H) : Submodule K (Fin n → K) where
  carrier := {v | ∀ t ∈ subgroupPoints (connectedCenter φ),
    (pointsRepresentation r (inl t)).val.mulVec v = t.ofConv c • v}
  add_mem' {v w} hv hw t ht := by rw [Matrix.mulVec_add, hv t ht, hw t ht, smul_add]
  zero_mem' t _ := by rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' a v hv t ht := by rw [Matrix.mulVec_smul, hv t ht, smul_comm]

/-- A vector `v` lies in the weight space if and only if `t v = c(t) v` for all points `t` of the connected centre. -/
theorem mem_centerWeightSpace_iff [PerfectField K] {φ : LParameter ρ η K}
    {r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra} {c : H} {v : Fin n → K} :
    v ∈ centerWeightSpace φ r c ↔
      ∀ t ∈ subgroupPoints (connectedCenter φ), (pointsRepresentation r (inl t)).val.mulVec v = t.ofConv c • v :=
  .rfl

/-- **Decomposition into weight spaces.** If the connected centre `A_φ` is a torus over an algebraically closed field,
then `K ^ n` is the sum of the weight spaces for the characters of `A_φ`. A character of `A_φ` is the restriction of a
function `c` on `D`. -/
theorem iSup_centerWeightSpace_eq_top [IsAlgClosed K] {φ : LParameter ρ η K}
    (hφ : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (connectedCenter φ)))
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) :
    ⨆ c : {c : H // IsGroupLikeElem K ((CommHopfAlgCat.mkQuotient H.obj (connectedCenter φ)).hom c)},
      centerWeightSpace φ r c = ⊤ := by
  -- the restriction of the representation to the torus `A_φ`, whose coordinate ring is spanned by the characters
  let r' : coordinateHopfAlgebra K n →ₐc[K] FiniteTypeCommHopfAlgCat.quotient H (connectedCenter φ) :=
    (CommHopfAlgCat.mkQuotient H.obj (connectedCenter φ)).hom.comp ((action ρ).coordinateInl.hom.comp r)
  let _ := GeneralLinear.corestrictStandardComodule K n r'
  have hspan := (DiagonalizableGroup.groupLikeSpannedProperty_iff K _).1 (hφ.split.groupLikeSpanned)
  refine top_le_iff.1 ((Comodule.iSup_groupLikeWeightSpace_eq_top (M := Fin n → K) hspan).ge.trans
    (iSup_le fun χ v hv ↦ ?_))
  obtain ⟨c, hc⟩ := CommHopfAlgCat.mkQuotient_surjective H.obj (connectedCenter φ) χ.val
  refine Submodule.mem_iSup_of_mem ⟨c, hc ▸ χ.isGroupLikeElem_val⟩ fun t ht ↦ ?_
  obtain ⟨t, rfl⟩ := (range_mapDomain_mkQuotient _).ge ht
  -- a point `t` of `A_φ` acts on the weight space of `χ` by `χ(t)`
  have h := (basePointsRepresentation_corestrictStandardComodule (H := .quotient H _) r' t v).symm.trans
    (Comodule.basePointsRepresentation_apply_of_mem_weightSpace t hv)
  rw [mapDomain_apply_apply, hc, ← h, pointsRepresentation, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ConstantGroup.semidirectPoint_inl, BialgHom.mapDomain_comp, BialgHom.mapDomain_comp]
  rfl

/-! ### Semisimplicity and determinants -/

variable [IsAlgClosed K] [CharZero K] {φ : LParameter ρ η K}

omit [IsAlgClosed K] [CharZero K] in
/-- A subrepresentation is stable under all points of the Zariski closure of the image of `φ`. -/
private theorem mulVec_mem_toSubmodule {r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra}
    (W : Subrepresentation (Representation.ofGL (toGL φ r)))
    {x : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[K] K)} (hx : x ∈ subgroupPoints (zariskiClosure φ))
    {v : Fin n → K} (hv : v ∈ W.toSubmodule) :
    (pointsMulEquiv n (BialgHom.mapDomain r x)).val.mulVec v ∈ W.toSubmodule :=
  mulVec_mem_of_mem_subgroupPoints_zariskiClosure (fun γ v hv ↦ ofGL_toGL_apply φ r γ v ▸ W.apply_mem_toSubmodule γ hv)
    hx hv

/-- **Parameters with a reductive monodromy group are semisimple in every algebraic representation.** If the identity
component of the Zariski closure of the image of `φ` is reductive, then for every algebraic representation of `D ⋊ Δ`
the representation of `Γ` on `K ^ n` is semisimple. -/
theorem isSemisimpleRepresentation_toGL (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra) :
    (Representation.ofGL (toGL φ r)).IsSemisimpleRepresentation where
  exists_isCompl W := by
    have hJ : linearlyReductiveCommHopfAlgProperty K
        (FiniteTypeCommHopfAlgCat.quotient (semidirectGroup ρ) (zariskiClosure φ)).obj :=
      (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).2 <|
        HopfIdeal.reductive_quotient_identityComponent_iff.1 hφ
    -- a complement that is stable under the Zariski closure `J` is stable under `Γ`
    obtain ⟨W', h, hW'⟩ := exists_isCompl_of_linearlyReductive hJ
      ((CommHopfAlgCat.mkQuotient (semidirectGroup ρ).obj (zariskiClosure φ)).hom.comp r) (W := W.toSubmodule)
      fun x v hv ↦ by
        rw [mapDomain_mkQuotient_comp]
        exact mulVec_mem_toSubmodule W ⟨x, rfl⟩ hv
    refine ⟨⟨W', fun γ v hv ↦ ?_⟩, Subrepresentation.isCompl_toSubmodule.1 h⟩
    obtain ⟨x, hx⟩ := semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ
    have h₁ := hW' x v hv
    rw [mapDomain_mkQuotient_comp, hx] at h₁
    exact (ofGL_toGL_apply φ r γ v).symm ▸ h₁

/-- **Determinants of finite order.** If the identity component of the Zariski closure of the image of `φ` is
semisimple, then for every algebraic representation of `D ⋊ Δ` and every subspace `W` of `K ^ n` that is stable under
`Γ`, the determinant of the representation of `Γ` on `W` has finite order. -/
theorem exists_det_pow_eq_one (hφ : semisimpleCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (r : coordinateHopfAlgebra K n →ₐc[K] (action ρ).coordinateHopfAlgebra)
    (W : Subrepresentation (Representation.ofGL (toGL φ r))) :
    ∃ m, 0 < m ∧ ∀ γ, LinearMap.det (W.toRepresentation γ) ^ m = 1 := by
  -- the determinant is `1` for the elements of `Γ` with values in the identity component `J°`
  have h (γ : Γ) (hγ : semidirectPointHom φ γ ∈ subgroupPoints (zariskiClosure φ).identityComponent) :
      LinearMap.det (W.toRepresentation γ) = 1 := by
    obtain ⟨x, hx⟩ := hγ
    refine det_eq_one_of_semisimple hφ
      ((CommHopfAlgCat.mkQuotient (semidirectGroup ρ).obj (zariskiClosure φ).identityComponent).hom.comp r)
      (x := x) (fun x v hv ↦ ?_) fun v ↦ ?_
    · rw [mapDomain_mkQuotient_comp]
      exact mulVec_mem_toSubmodule W (subgroupPoints_antitone (HopfIdeal.le_identityComponent _) ⟨x, rfl⟩) hv
    · rw [mapDomain_mkQuotient_comp, hx]
      exact ofGL_toGL_apply φ r γ v
  -- the subgroup `J°(K)` contains the `m`-th powers of all points of `J`
  obtain ⟨m, hm, hJ⟩ := exists_pow_mem_subgroupPoints_identityComponent (zariskiClosure φ)
  refine ⟨m, hm, fun γ ↦ ?_⟩
  rw [← map_pow, ← map_pow]
  refine h _ ?_
  rw [map_pow]
  exact hJ _ (semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ)

end LParameter

end Functoriality
