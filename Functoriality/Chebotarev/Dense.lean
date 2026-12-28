/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Chebotarev.FrobeniusClass
public import Functoriality.Weil.Global
public import TauCeti.FieldTheory.FunctionField.Place.Extension.MaximalUnramified
import Functoriality.Chebotarev.Theorem
import Functoriality.Weil.Decomposition
import Functoriality.Weil.Frobenius
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.Normal.Closure

/-!
# The Frobenius elements are dense in the absolute Galois group

Let `F` be a global function field. For every finite set `T` of places, the geometric Frobenius elements at the places
outside `T` are dense in the absolute Galois group of `F`. This is the form in which Chebotarev's theorem is mostly
used: a continuous function on the Galois group that is known at almost all Frobenius elements is known everywhere.

* `dense_setOf_toGalois_geometricFrobenius`: the theorem for the absolute Galois group.
* `dense_setOf_map_toGalois_geometricFrobenius`: the same for every quotient of the absolute Galois group, because the
  image of a dense set under a continuous surjective map is dense.
* `dense_setOf_restrictNormalHom_geometricFrobenius`: the same for the Galois group of a normal extension of `F` inside
  the algebraic closure, finite or infinite.
* `dense_setOf_restrictNormalHom_maximalUnramifiedOutside`: the same for the Galois group of the largest extension of
  `F` that is unramified outside `T`.
* `eq_of_forall_geometricFrobenius`: a continuous function is determined by its values at the Frobenius elements.

The geometric Frobenius elements of the Weil group restrict to the inverses of the arithmetic Frobenius elements of
`FrobeniusClass.lean` (`GeometricFrobenius.exists_isArithFrobeniusAt`).
-/

@[expose] public section

open TauCeti ValuativeRel
open scoped IntermediateField PlaceCompletionExtension Topology

namespace Functoriality

/-- An arithmetic Frobenius lift of a local field acts on the residue field of the algebraic closure as `x ↦ x ^ q`. -/
private theorem valuation_apply_sub_pow_lt_one {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
    {σ : Gal(AlgebraicClosure K/K)} (hσ : IsArithFrobeniusLift K σ) {x : AlgebraicClosure K}
    (hx : valuation (AlgebraicClosure K) x ≤ 1) :
    valuation (AlgebraicClosure K) (σ x - x ^ Nat.card 𝓀[K]) < 1 := by
  -- `x` is an integer of a finite normal extension `L` of `K`
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.normalClosure K K⟮x⟯ (AlgebraicClosure K)
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have : ValuativeExtension L (AlgebraicClosure K) := L.valuativeExtension
  have hL := ValuativeRel.isEquiv
    ((valuation (AlgebraicClosure K)).comap (algebraMap L (AlgebraicClosure K))) (valuation L)
  let y : 𝒪[L] := ⟨⟨x, IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self K x)⟩,
    hL.le_one_iff_le_one.1 hx⟩
  -- a Frobenius lift acts on the residue field of `L` as `x ↦ x ^ q`
  have h : σ.restrictNormal L • y - y ^ Nat.card 𝓀[K] ∈ 𝓂[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, IsLocalRing.ResidueField.residue_smul,
      hσ.restrictNormal_smul_residueField_eq_pow, sub_self]
  have h' : valuation L (σ.restrictNormal L y - y ^ Nat.card 𝓀[K]) < 1 :=
    (valuation L).mem_maximalIdeal_iff.1 h
  rwa [← hL.lt_one_iff_lt_one, Valuation.comap_apply, map_sub, map_pow, AlgEquiv.restrictNormal_commutes] at h'

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An embedding of the algebraic closure of `F` in the one of `F_v` induces a place of `M` above `v`. -/
private theorem PlaceEmbedding.exists_place {v : Place k F} (i : PlaceEmbedding v)
    [ValuativeRel (AlgebraicClosure v.Completion)] [ValuativeExtension v.Completion (AlgebraicClosure v.Completion)]
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M] :
    ∃ P : Place k M, P.restrict k F = v ∧
      P.valuation.IsEquiv ((valuation (AlgebraicClosure v.Completion)).comap (i.comp M.val).toRingHom) := by
  set w := (valuation (AlgebraicClosure v.Completion)).comap (i.comp M.val).toRingHom
  -- the valuation ring of `w` lies over the one of `v`
  have hF (x : F) : w (algebraMap F M x) ≤ 1 ↔ x ∈ v.integers := by
    have h := ValuativeRel.isEquiv ((valuation (AlgebraicClosure v.Completion)).comap
      (algebraMap v.Completion (AlgebraicClosure v.Completion))) (valuation v.Completion)
    have h₁ : w (algebraMap F M x) = valuation (AlgebraicClosure v.Completion)
        (algebraMap v.Completion (AlgebraicClosure v.Completion) (algebraMap F v.Completion x)) := by
      rw [← IsScalarTower.algebraMap_apply]
      exact congrArg (valuation (AlgebraicClosure v.Completion)) ((i.comp M.val).commutes x)
    rw [h₁, ← Valuation.comap_apply, h.le_one_iff_le_one, ← Valuation.mem_integer_iff, v.integer_completion_eq,
      ValuationSubring.mem_toSubring, v.algebraMap_completion, Place.mem_integers_iff, Place.mem_integers_iff,
      v.completionPlace_valuation, v.valuation_completionEmbedding]
  have hk (c : k) : algebraMap k M c ∈ w.valuationSubring := by
    rw [IsScalarTower.algebraMap_apply k F M]
    exact (hF _).2 (v.algebraMap_mem_integers c)
  have hw : w.valuationSubring ≠ ⊤ := fun h ↦ v.integers_ne_top (eq_top_iff.2 fun x _ ↦ (hF x).1 (h.ge trivial))
  obtain ⟨P, hP, -⟩ := Place.existsUnique_integers_eq
    ((IsGlobalFunctionField.isFunctionField k F).finite_extension (E := M)) hk hw
  exact ⟨P, (P.restrict_eq_iff_integers_le k F v).2 fun x hx ↦ hP.ge ((hF x).2 hx),
    (Valuation.isEquiv_iff_valuationSubring _ _).2 (P.integers_def.symm.trans hP)⟩

/-- For a geometric Frobenius element `Φ` at `v` and a finite Galois extension `M / F` inside the algebraic closure, the
inverse of the restriction of `Φ` to `M` is an arithmetic Frobenius element at a place of `M` above `v`. -/
theorem GeometricFrobenius.exists_isArithFrobeniusAt {v : Place k F} (Φ : GeometricFrobenius v)
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M] [IsGalois F M] :
    ∃ P : Place k M, P.restrict k F = v ∧
      IsArithFrobeniusAt (AlgEquiv.restrictNormalHom M (WeilGroup.toGalois k F Φ.element))⁻¹ P := by
  let _ := algebraicExtensionValuativeRel v.Completion (AlgebraicClosure v.Completion)
  have := algebraicExtension_valuativeExtension v.Completion (AlgebraicClosure v.Completion)
  obtain ⟨P, hPv, hP⟩ := Φ.embedding.exists_place M
  refine ⟨P, hPv, fun x hx ↦ hP.lt_one_iff_lt_one.2 ?_⟩
  -- the inverse of the local element is an arithmetic Frobenius lift
  have hσ : IsArithFrobeniusLift v.Completion (ClassFieldTheory.weilToAbsolute v.Completion Φ.localElement⁻¹) :=
    ClassFieldTheory.weilDegree_eq_ofAdd_one_iff.1 (by rw [map_inv, Φ.weilDegree_localElement]; rfl)
  have h := valuation_apply_sub_pow_lt_one hσ (hP.le_one_iff_le_one.1 (P.mem_integers_iff.1 hx))
  -- its restriction to `M` is the inverse of the restriction of `Φ`
  have hr : (AlgEquiv.restrictNormalHom M (WeilGroup.toGalois k F Φ.element))⁻¹ =
      AlgEquiv.restrictNormalHom M (WeilGroup.toGalois k F Φ.element⁻¹) :=
    (map_inv ((AlgEquiv.restrictNormalHom M).comp (WeilGroup.toGalois k F)) _).symm
  rw [hr, hPv, ← Nat.card_congr v.valuativeResidueFieldEquiv.toEquiv, Valuation.comap_apply, map_sub, map_pow]
  convert h using 3
  exact (congrArg Φ.embedding (AlgEquiv.restrictNormalHom_apply M _ x)).trans (Φ.isWeilRestriction.inv x)

/-- The conjugate of a geometric Frobenius element by an element `γ` of the absolute Galois group is a geometric
Frobenius element at the same place, for another embedding. Its degree is the same, because `γ` commutes with the
Frobenius of the constants. -/
theorem GeometricFrobenius.exists_toGalois_eq_conj {v : Place k F} (Φ : GeometricFrobenius v)
    (γ : Field.absoluteGaloisGroup F) :
    ∃ Φ' : GeometricFrobenius v,
      WeilGroup.toGalois k F Φ'.element = γ * WeilGroup.toGalois k F Φ.element * γ⁻¹ := by
  have hγ : Commute (constantAction k F γ) (constantFrobenius k F) := by
    ext x
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, constantFrobenius_apply, constantFrobenius_apply, map_pow]
  let γ' : Gal(AlgebraicClosure F/F) := γ⁻¹
  refine ⟨⟨Φ.embedding.comp γ'.toAlgHom, Φ.localElement, Φ.weilDegree_localElement,
    ⟨(γ * WeilGroup.toGalois k F Φ.element * γ⁻¹, WeilGroup.degree k F Φ.element), ?_⟩, fun x ↦ ?_⟩, rfl⟩
  · change constantAction k F (γ * WeilGroup.toGalois k F Φ.element * γ⁻¹) =
      constantFrobenius k F ^ (WeilGroup.degree k F Φ.element).toAdd
    rw [map_mul, map_mul, map_inv, WeilGroup.constantAction_toGalois, (hγ.zpow_right _).eq, mul_inv_cancel_right]
  · change Φ.embedding (γ⁻¹ • (γ * WeilGroup.toGalois k F Φ.element * γ⁻¹) • x) = _ • Φ.embedding (γ⁻¹ • x)
    rw [← Φ.isWeilRestriction, smul_smul, smul_smul, mul_assoc, inv_mul_cancel_left]

/-- For a place `v` that is unramified in `M`, every element of the Frobenius class of `v` comes from a geometric
Frobenius element in the Weil group. -/
theorem exists_geometricFrobenius_restrict_eq (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M]
    [IsGalois F M] {σ : M ≃ₐ[F] M} {v : Place k F} (hv : v ∈ frobeniusPlaces k M (ConjClasses.mk σ)) :
    ∃ Φ : GeometricFrobenius v, AlgEquiv.restrictNormalHom M (WeilGroup.toGalois k F Φ.element) = σ⁻¹ := by
  have : Finite k := IsGlobalFunctionField.finite F
  let r : Field.absoluteGaloisGroup F →* (M ≃ₐ[F] M) := AlgEquiv.restrictNormalHom M
  obtain ⟨hur, P, hPv, hP⟩ := mem_frobeniusPlaces_mk_iff.1 hv
  obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
  obtain ⟨Q, hQv, hQ⟩ := Φ.exists_isArithFrobeniusAt M
  -- `P` is the conjugate of `Q` by the restriction of some `γ`
  obtain ⟨g, rfl⟩ := Place.exists_smul_eq_of_restrict_eq (hQv.trans hPv.symm)
  obtain ⟨γ, rfl⟩ : ∃ γ, r γ = g := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
  obtain ⟨Φ', hΦ'⟩ := Φ.exists_toGalois_eq_conj γ
  -- the Frobenius element at the unramified place `P` is unique
  have h := (hQ.conj (r γ)).eq (IsGlobalFunctionField.isFunctionField k F) (hur.ramificationIdx_eq_one hPv) hP
  refine ⟨Φ', ?_⟩
  rw [← h, conj_inv, inv_inv, hΦ']
  exact (map_mul r _ _).trans (congrArg₂ (· * ·) (map_mul r _ _) (map_inv r _))

/-- For every finite set `T` of places, the geometric Frobenius elements at the places outside `T` are dense in the
absolute Galois group. -/
theorem dense_setOf_toGalois_geometricFrobenius {T : Set (Place k F)} (hT : T.Finite) :
    Dense {σ : Field.absoluteGaloisGroup F |
      ∃ v ∉ T, ∃ Φ : GeometricFrobenius v, WeilGroup.toGalois k F Φ.element = σ} := by
  refine dense_iff_inter_open.2 fun W hW ⟨ρ, hρ⟩ ↦ ?_
  -- `W` contains `ρ * Gal(F̄ / E)` for a finite normal extension `E` of `F`
  have hW' : (ρ * ·) ⁻¹' W ∈ 𝓝 (1 : Field.absoluteGaloisGroup F) :=
    (hW.preimage (continuous_const_mul ρ)).mem_nhds (by rwa [Set.mem_preimage, mul_one])
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) _).1 hW'
  -- the separable part `M` of `E` is Galois over `F` and has the same fixing subgroup
  let M := E ⊓ separableClosure F (AlgebraicClosure F)
  have : IsGalois F M := ⟨⟩
  -- by Chebotarev's theorem the inverse of the restriction of `ρ` to `M` is a Frobenius element at some `v ∉ T`
  obtain ⟨v, hv, hvT⟩ := (infinite_frobeniusPlaces (k := k)
    (ConjClasses.mk (AlgEquiv.restrictNormalHom M ρ)⁻¹)).exists_notMem_finite hT
  obtain ⟨Φ, hΦ⟩ := exists_geometricFrobenius_restrict_eq M hv
  have hmem : ρ⁻¹ * WeilGroup.toGalois k F Φ.element ∈ E.fixingSubgroup := by
    rw [← E.fixingSubgroup_inf_separableClosure, ← M.restrictNormalHom_ker]
    exact (MonoidHom.eq_iff _).1 (hΦ.trans (inv_inv _))
  have hΦW : ρ * (ρ⁻¹ * WeilGroup.toGalois k F Φ.element) ∈ W := hE hmem
  exact ⟨_, by rwa [mul_inv_cancel_left] at hΦW, v, hvT, Φ, rfl⟩

/-- A continuous surjective map from the absolute Galois group to a topological space, for example to a quotient group,
maps the geometric Frobenius elements at the places outside a finite set to a dense set. -/
theorem dense_setOf_map_toGalois_geometricFrobenius {T : Set (Place k F)} (hT : T.Finite) {X : Type*}
    [TopologicalSpace X] {π : Field.absoluteGaloisGroup F → X} (hπ : Continuous π) (hπ' : Function.Surjective π) :
    Dense {x : X | ∃ v ∉ T, ∃ Φ : GeometricFrobenius v, π (WeilGroup.toGalois k F Φ.element) = x} := by
  refine (hπ'.denseRange.dense_image hπ (dense_setOf_toGalois_geometricFrobenius hT)).mono ?_
  rintro _ ⟨_, ⟨v, hv, Φ, rfl⟩, rfl⟩
  exact ⟨v, hv, Φ, rfl⟩

/-- For a normal extension `L / F` inside the algebraic closure, finite or infinite, the geometric Frobenius elements at
the places outside a finite set are dense in the Galois group of `L / F`. -/
theorem dense_setOf_restrictNormalHom_geometricFrobenius {T : Set (Place k F)} (hT : T.Finite)
    (L : IntermediateField F (AlgebraicClosure F)) [Normal F L] :
    Dense {σ : L ≃ₐ[F] L | ∃ v ∉ T, ∃ Φ : GeometricFrobenius v,
      AlgEquiv.restrictNormalHom L (WeilGroup.toGalois k F Φ.element) = σ} :=
  dense_setOf_map_toGalois_geometricFrobenius hT (InfiniteGalois.restrictNormalHom_continuous L)
    (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))

/-- Let `F_T` be the largest extension of `F` in the algebraic closure that is unramified outside the finite set `T` of
places. The geometric Frobenius elements at the places outside `T` are dense in the Galois group of `F_T / F`. -/
theorem dense_setOf_restrictNormalHom_maximalUnramifiedOutside {T : Set (Place k F)} (hT : T.Finite) :
    Dense {σ : maximalUnramifiedOutside (AlgebraicClosure F) T ≃ₐ[F] maximalUnramifiedOutside (AlgebraicClosure F) T |
      ∃ v ∉ T, ∃ Φ : GeometricFrobenius v, AlgEquiv.restrictNormalHom
        (maximalUnramifiedOutside (AlgebraicClosure F) T) (WeilGroup.toGalois k F Φ.element) = σ} :=
  dense_setOf_restrictNormalHom_geometricFrobenius hT _

/-- A continuous function on the absolute Galois group with values in a Hausdorff space is determined by its values at
the geometric Frobenius elements at the places outside a finite set. -/
theorem eq_of_forall_geometricFrobenius {T : Set (Place k F)} (hT : T.Finite) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f g : Field.absoluteGaloisGroup F → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v ∉ T, ∀ Φ : GeometricFrobenius v,
      f (WeilGroup.toGalois k F Φ.element) = g (WeilGroup.toGalois k F Φ.element)) : f = g :=
  hf.ext_on (dense_setOf_toGalois_geometricFrobenius hT) hg fun _ ⟨v, hv, Φ, hΦ⟩ ↦ hΦ ▸ h v hv Φ

/-- A continuous function on a quotient of the absolute Galois group with values in a Hausdorff space is determined by
its values at the images of the geometric Frobenius elements at the places outside a finite set. -/
theorem eq_of_forall_map_geometricFrobenius {T : Set (Place k F)} (hT : T.Finite) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : Field.absoluteGaloisGroup F → X} (hπ : Continuous π)
    (hπ' : Function.Surjective π) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v ∉ T, ∀ Φ : GeometricFrobenius v,
      f (π (WeilGroup.toGalois k F Φ.element)) = g (π (WeilGroup.toGalois k F Φ.element))) : f = g :=
  hπ'.injective_comp_right (eq_of_forall_geometricFrobenius hT (hf.comp hπ) (hg.comp hπ) h)

end Functoriality
