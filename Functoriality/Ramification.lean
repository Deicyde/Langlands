/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
public import Functoriality.Weil.Frobenius
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Nonarchimedean.Basic

/-!
# Ramification is finite

* `eventually_smul_eq_of_isInertiaElement`: the inertia groups at almost all places fix a given algebraic element `x`.
  An element of an inertia group maps `x` to a conjugate of `x` with the same residue. At almost all places `x` and the
  inverses of its nonzero differences with its conjugates are integral, so that different conjugates have different
  residues.
* `LHom.exists_forall_mem_fixingSubgroup`: an L-homomorphism is trivial on the geometric Galois group of some finite
  extension of `F`, because the group `Ĥ(ℂ)` has no small subgroups.
-/

@[expose] public section

open TauCeti ValuativeRel Filter CategoryTheory
open scoped PlaceCompletionExtension IntermediateField Polynomial TauCeti.PointTopology SemidirectProduct Topology

namespace Functoriality

section Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem mem_integer_of_isIntegral (L : IntermediateField K (AlgebraicClosure K)) [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] {y : L}
    (hy : IsIntegral 𝒪[K] (algebraMap L (AlgebraicClosure K) y)) : y ∈ 𝒪[L] := by
  have : IsScalarTower 𝒪[K] L (AlgebraicClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower 𝒪[K] 𝒪[L] L := .of_algebraMap_eq fun _ ↦ rfl
  have h₁ : IsIntegral 𝒪[K] y := isIntegral_algebraMap_iff.1 hy
  have h₂ : IsIntegral 𝒪[L] y := h₁.tower_top
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h₂
  exact z.2

private theorem apply_eq_of_mem_inertiaSubgroup_aux (L : IntermediateField K (AlgebraicClosure K)) [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] [FiniteDimensional K L] [Normal K L]
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) (x : L)
    (hx : IsIntegral 𝒪[K] (algebraMap L (AlgebraicClosure K) x))
    (h : IsIntegral 𝒪[K] (algebraMap L (AlgebraicClosure K) (σ.restrictNormal L x - x)⁻¹)) :
    σ.restrictNormal L x = x := by
  by_contra hne
  let x' : 𝒪[L] := ⟨x, mem_integer_of_isIntegral L hx⟩
  let y : 𝒪[L] := ⟨_, mem_integer_of_isIntegral L h⟩
  have hmem := Ideal.mul_mem_right y _
    (LocalFieldsRamification.mem_lowerRamificationGroup_iff.1 (restrictNormal_mem_lowerRamificationGroup_zero L hσ) x')
  have hone : (σ.restrictNormal L • x' - x') * y = 1 := by
    refine Subtype.ext ?_
    rw [Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hne)
  rw [hone, zero_add, Int.toNat_one, pow_one] at hmem
  exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal 𝒪[L]).ne_top hmem

/-- Let `x` be an integral element of the algebraic closure of a local field, and `σ` an element of the inertia group.
If `σ x ≠ x`, then the inverse of `σ x - x` is not integral, since `σ` acts trivially on the residue field. -/
theorem apply_eq_of_mem_inertiaSubgroup {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    {x : AlgebraicClosure K} (hx : IsIntegral 𝒪[K] x) (h : IsIntegral 𝒪[K] (σ x - x)⁻¹) : σ x = x := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.normalClosure K K⟮x⟯ (AlgebraicClosure K)
  have : FiniteDimensional K L := inferInstance
  have : Normal K L := inferInstance
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let x' : L := ⟨x, IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self K x)⟩
  have hσx : algebraMap L (AlgebraicClosure K) (σ.restrictNormal L x') = σ x :=
    AlgEquiv.restrictNormal_commutes σ L x'
  have key := apply_eq_of_mem_inertiaSubgroup_aux L hσ x' hx (by rw [map_inv₀, map_sub, hσx]; exact h)
  rw [← hσx, key]
  rfl

end Local

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An algebraic element over a global function field is integral at almost all places. -/
theorem eventually_isIntegral (x : AlgebraicClosure F) :
    ∀ᶠ v : Place k F in cofinite, ∀ i : PlaceEmbedding v, IsIntegral 𝒪[v.Completion] (i x) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have h : ∀ᶠ v : Place k F in cofinite, ∀ n ∈ Finset.range ((minpoly F x).natDegree + 1),
      v.completionEmbedding ((minpoly F x).coeff n) ∈ v.completionPlace.integers :=
    (eventually_all_finset _).2 fun n _ ↦ Adele.eventually_mem_integers k F _
  filter_upwards [h] with v hv i
  have hcoeff (n : ℕ) : algebraMap F v.Completion ((minpoly F x).coeff n) ∈ 𝒪[v.Completion] := by
    rw [v.integer_completion_eq, v.algebraMap_completion]
    rcases le_or_gt n (minpoly F x).natDegree with hn | hn
    · exact hv n (Finset.mem_range.2 (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
      exact zero_mem _
  obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap 𝒪[v.Completion] v.Completion) (p := (minpoly F x).map (algebraMap F v.Completion))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ by
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hcoeff n⟩, rfl⟩) ((minpoly.monic hx).map _)
  refine ⟨p, hpm, ?_⟩
  rw [IsScalarTower.algebraMap_eq 𝒪[v.Completion] v.Completion (AlgebraicClosure v.Completion),
    ← Polynomial.eval₂_map, hp, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq,
    ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- An element of the algebraic closure of a global function field is fixed by the inertia groups at almost all
places. -/
theorem eventually_smul_eq_of_isInertiaElement (x : AlgebraicClosure F) :
    ∀ᶠ v : Place k F in cofinite, ∀ w : WeilGroup k F, IsInertiaElement v w →
      WeilGroup.toGalois k F w • x = x := by
  classical
  have h : ∀ᶠ v : Place k F in cofinite, ∀ y ∈ ((minpoly F x).aroots (AlgebraicClosure F)).toFinset,
      ∀ i : PlaceEmbedding v, IsIntegral 𝒪[v.Completion] (i (y - x)⁻¹) :=
    (eventually_all_finset _).2 fun y _ ↦ eventually_isIntegral _
  filter_upwards [eventually_isIntegral (k := k) x, h] with v hv₁ hv₂ w ⟨i, w', hw', hi⟩
  have hσ : ClassFieldTheory.weilToAbsolute v.Completion w' ∈ inertiaSubgroup v.Completion := by
    have := (ClassFieldTheory.ker_weilDegree (K := v.Completion)).le (MonoidHom.mem_ker.2 hw')
    simpa using this
  let τ : Gal(AlgebraicClosure F/F) := WeilGroup.toGalois k F w
  refine i.injective ((hi x).trans (apply_eq_of_mem_inertiaSubgroup hσ (hv₁ i) ?_))
  have := hv₂ (WeilGroup.toGalois k F w • x) (by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
    have := Polynomial.aeval_algHom_apply τ x (minpoly F x)
    exact this.trans (by rw [minpoly.aeval, map_zero])) i
  rw [map_inv₀, map_sub, hi x] at this
  exact this

/-- A finite extension of a global function field is unramified at almost all places. -/
theorem eventually_mem_fixingSubgroup (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] :
    ∀ᶠ v : Place k F in cofinite, ∀ w : WeilGroup k F, IsInertiaElement v w →
      WeilGroup.toGalois k F w ∈ (E.fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)) := by
  obtain ⟨S, hS⟩ := IntermediateField.essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType F E)
  have h : ∀ᶠ v : Place k F in cofinite, ∀ x ∈ S, ∀ w : WeilGroup k F, IsInertiaElement v w →
      WeilGroup.toGalois k F w • x = x :=
    (eventually_all_finset S).2 fun x _ ↦ eventually_smul_eq_of_isInertiaElement x
  filter_upwards [h] with v hv w hw
  let τ : Gal(AlgebraicClosure F/F) := WeilGroup.toGalois k F w
  have hE : E ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [← hS, IntermediateField.adjoin_le_iff]
    rintro x hx ⟨σ, hσ⟩
    exact (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (hv x hx w hw)) hσ : σ ∈ MulAction.stabilizer _ x)
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).1 hE (Subgroup.mem_zpowers τ)

/-- The Frobenius of the algebraic closure of the constants has infinite order. -/
theorem constantFrobenius_zpow_eq_one_iff {n : ℤ} : constantFrobenius k F ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  by_contra hn
  have : Finite k := IsGlobalFunctionField.finite F
  have hq : 1 < Nat.card k ^ n.natAbs := Nat.one_lt_pow (Int.natAbs_ne_zero.2 hn) Finite.one_lt_card
  have : IsAlgClosed (algebraicClosure k (AlgebraicClosure F)) := IsAlgClosure.isAlgClosed k
  have : Infinite (algebraicClosure k (AlgebraicClosure F)) := IsAlgClosed.instInfinite
  refine Set.infinite_univ (α := algebraicClosure k (AlgebraicClosure F)) <|
    ((Polynomial.X ^ (Nat.card k ^ n.natAbs) - Polynomial.X : k[X]).rootSet_finite _).subset fun x _ ↦ ?_
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.X_pow_sub_X_ne_zero hq, ?_⟩
  have hx := constantFrobenius_pow_apply (F := F) n.natAbs x
  rw [pow_natAbs_eq_one.2 h] at hx
  simpa [sub_eq_zero] using hx.symm

/-- Inertia elements have degree zero. -/
theorem IsInertiaElement.degree_eq_one {v : Place k F} {w : WeilGroup k F} (hw : IsInertiaElement v w) :
    WeilGroup.degree k F w = 1 := by
  obtain ⟨i, w', hw', hi⟩ := hw
  have hσ : ClassFieldTheory.weilToAbsolute v.Completion w' ∈ inertiaSubgroup v.Completion := by
    simpa using (ClassFieldTheory.ker_weilDegree (K := v.Completion)).le (MonoidHom.mem_ker.2 hw')
  have h : constantAction k F (WeilGroup.toGalois k F w) = 1 := by
    ext x
    refine i.injective ?_
    change i (constantAction k F (WeilGroup.toGalois k F w) x : AlgebraicClosure F) = i (x : AlgebraicClosure F)
    have h : ((constantAction k F (WeilGroup.toGalois k F w) x : algebraicClosure k (AlgebraicClosure F)) :
        AlgebraicClosure F) = WeilGroup.toGalois k F w • (x : AlgebraicClosure F) :=
      AlgEquiv.restrictNormal_commutes _ _ x
    obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v x
    rw [h, hi]
    exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hσ (i x) r hr (by rw [← map_pow, hx])
  rw [WeilGroup.constantAction_toGalois, constantFrobenius_zpow_eq_one_iff] at h
  exact toAdd_eq_zero.1 h

/-- The group of complex points of an affine algebraic group has no small subgroups. -/
theorem hasNoSmallSubgroups_points (A : Type) [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A] :
    HasNoSmallSubgroups (WithConv (A →ₐ[ℂ] ℂ)) := by
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := ℂ) (H := A)
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have : NormSMulClass ℤ (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨fun m x ↦ by rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Int.norm_cast_real]⟩
  let φ := Comodule.coordinateBialgHom (H := A) b
  let f : WithConv (A →ₐ[ℂ] ℂ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    (GeneralLinear.pointsMulEquiv n).toMonoidHom.comp (BialgHom.mapDomain φ)
  have hf (x : WithConv (A →ₐ[ℂ] ℂ)) := GeneralLinear.entriesAndInv_pointsMulEquiv_mapDomain φ x
  refine (hasNoSmallSubgroups_units (Matrix (Fin n) (Fin n) ℂ)).of_injective f (Continuous.continuousAt ?_)
    fun x y h ↦ (GeneralLinear.isClosedEmbedding_entriesAndInv_mapDomain hb).injective (congrArg _ h)
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
  · exact (PointTopology.continuous_eval_ofConv _).congr fun x ↦
      (congrFun (hf x) (.inl (i, j))).symm.trans (Matrix.GeneralLinearGroup.entriesAndInv_inl _ _)
  · exact (PointTopology.continuous_eval_ofConv _).congr fun x ↦
      (congrFun (hf x) (.inr (i, j))).symm.trans (Matrix.GeneralLinearGroup.entriesAndInv_inr _ _)

variable {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}

/-- The cocycle of an L-homomorphism is trivial on the geometric Galois group of some finite extension of `F`. -/
theorem LHom.exists_forall_mem_fixingSubgroup (r : LHom k Gd Hd) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ ∀ w : WeilGroup k F,
      WeilGroup.degree k F w = 1 →
      WeilGroup.toGalois k F w ∈ (E.fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)) →
      r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w := by
  -- on the open subgroup `N` that acts trivially on `Ĥ` the cocycle is a homomorphism `f`
  let N := (Hd.weilAction k).ker
  have hN : IsOpen (N : Set (WeilGroup k F)) := Hd.isOpen_ker_weilAction k
  let f : N →ₜ* Hd.Points :=
    { toFun := fun w ↦ (r.toMonoidHom (SemidirectProduct.inr (w : WeilGroup k F))).left
      map_one' := by simp
      map_mul' := fun w w' ↦ by
        have hw : Hd.weilAction k (w : WeilGroup k F) = 1 := w.2
        have hr : (r.toMonoidHom (SemidirectProduct.inr (w : WeilGroup k F))).right = w := r.right_apply _
        have h₁ : CommHopfAlgCat.pointsAction (Hd.weilAction k) ℂ (w : WeilGroup k F) = 1 := by
          rw [← MonoidHom.id_comp (Hd.weilAction k), CommHopfAlgCat.pointsAction_comp, MonoidHom.comp_apply, hw,
            map_one]
        rw [Subgroup.coe_mul, map_mul, map_mul, SemidirectProduct.mul_left, hr, h₁, MulAut.one_apply]
      continuous_toFun := SemidirectProduct.continuous_left.comp
        (r.continuous_toFun.comp (SemidirectProduct.continuous_inr.comp continuous_subtypeVal)) }
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  have : NonarchimedeanGroup (WeilGroup k F) :=
    inferInstanceAs (NonarchimedeanGroup
      ↥(((constantAction k F).comp (MonoidHom.fst _ (Multiplicative ℤ))).eqLocus
        ((zpowersHom _ (constantFrobenius k F)).comp (MonoidHom.snd (Field.absoluteGaloisGroup F) _))))
  -- so it is trivial on an open subgroup
  have hf : IsOpen (f.ker : Set N) := f.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_points _)
  have h₁ : ((↑) : N → WeilGroup k F) '' f.ker ∈ 𝓝 (1 : WeilGroup k F) :=
    (hN.isOpenMap_subtypeVal _ hf).mem_nhds ⟨1, one_mem _, rfl⟩
  have hind : Topology.IsInducing fun w : WeilGroup k F ↦ (WeilGroup.toGalois k F w, WeilGroup.degree k F w) :=
    Topology.IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, mem_comap] at h₁
  obtain ⟨T, hT, hTN⟩ := h₁
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) U).1 hU
  refine ⟨E, hE, fun w hd hw ↦ ?_⟩
  obtain ⟨w', hw', rfl⟩ := hTN (show (WeilGroup.toGalois k F w, WeilGroup.degree k F w) ∈ T from
    hUV ⟨hEU hw, hd ▸ mem_of_mem_nhds hV⟩)
  exact SemidirectProduct.ext hw' (r.right_apply _)

end Functoriality
