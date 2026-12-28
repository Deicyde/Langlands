/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorus
public import Functoriality.Local.Satake
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Functoriality.Local.ChangeOfFrobenius
import Functoriality.Local.Hyperspecial
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.SplitTorus
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# The Satake relation for a split torus

Let `T = 𝔾ₘⁿ` be the split torus over a global function field `F`, let `v` be a place and `χ` a character of `T(F_v)`.
This file computes the Satake parameters of the one-dimensional representation of `T(F_v)` through `χ`, for the dual
group `splitTorusDualGroup F n`, the torus over `ℂ` whose characters are the cocharacters of `T`.

* `isSatakeParameter_splitTorus_iff`: an element of the L-group is a Satake parameter over the geometric Frobenius `Φ`
  exactly if `χ` is unramified and the element is `t ⋊ Φ`, for the point `t` of the dual torus with `t(y) = χ(y(ϖ))` for
  all cocharacters `y`. Here `ϖ` is any uniformizer of `F_v`.
* `isSatakeParameter_gm_iff`: for `𝔾ₘ` the element is `χ(ϖ) ⋊ Φ`.

So an unramified character has exactly one Satake parameter, and there is no inverse in it. This checks the signs in the
definition of `IsSatakeParameter`, as they are described in `Functoriality.Local.Satake`.

## The proof

* The only Borel subgroup of `T` is `T` itself. Its modulus character is trivial, so the principal series of a character
  `χ'` consists of the smooth functions `f` with `f (b * g) = χ'(b) * f g` (`mem_principalSeries_splitTorus_iff`). If
  `χ'` is unramified, these are the multiples of `χ'`. So `χ` is a constituent of it exactly if `χ' = χ`.
* Every cocharacter over `F_v` is dominant (`isDominant_splitTorus`), and it is conjugate to `y ∈ ℤⁿ` exactly if it is
  the cocharacter `y` (`isConjugateTo_splitTorus_iff`). So the last condition of `IsSatakeParameter` determines all
  values of the parameter: `τ(y) = χ(y(ϖ))`.
* The dual torus is commutative and the Weil group acts trivially on it, so conjugation by the dual torus is trivial on
  the L-group (`splitTorusDualGroup_conj`).
* The hyperspecial subgroup with a fixed vector is the group `T(𝒪_v)` of integral points (`splitTorusIntegralPoints`).
  It contains every compact subgroup of `T(F_v)`, so a character is unramified exactly if it is trivial on `T(𝒪_v)`
  (`isUnramifiedCharacter_splitTorus_iff`). Hence `χ(y(ϖ))` does not depend on `ϖ`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

section Cocharacters

/-- The cocharacter `y ∈ ℤⁿ` of the split torus over the completion `F_v`. -/
noncomputable def splitTorusCocharacter (v : Place k F) (y : ULift.{0} (Fin n) → ℤ) :
    LocalCocharacter (splitTorus F n) v :=
  ((_root_.BialgHom.id v.Completion (MonoidAlgebra v.Completion (Multiplicative (ULift.{0} (Fin n) →₀ ℤ)))).cocharacter
    (SplitTorus.dotPairing.coweightCocharacter y)).comp (MonoidAlgebra.scalarTensorBialgEquiv F v.Completion).toBialgHom

/-- The character `m ∈ ℤⁿ` has the value `c ^ ⟨m, y⟩` at the point `y(c)`. -/
theorem splitTorusCocharacter_eval_single (y : ULift.{0} (Fin n) → ℤ) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) (m : ULift.{0} (Fin n) →₀ ℤ) :
    ((splitTorusCocharacter v y).eval Ω c).ofConv (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) =
      ((c ^ SplitTorus.dotPairing m y : Ωˣ) : Ω) := by
  have h₁ : MonoidAlgebra.scalarTensorBialgEquiv F v.Completion
      (1 ⊗ₜ MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = MonoidAlgebra.single (Multiplicative.ofAdd m) 1 := by
    simp
  have h₂ : splitTorusCocharacter v y (1 ⊗ₜ MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) =
      LaurentPolynomial.T (SplitTorus.dotPairing m y) := by
    refine (congrArg _ h₁).trans ((BialgHom.cocharacter_id_single _ _ _).trans ?_)
    rw [LinearMap.coweightCocharacter_apply]
    rfl
  refine (AlgHom.baseChangePointsMulEquiv_symm_apply _ _).trans ?_
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, h₂]
  simp

/-- The coordinates of the point `y(c)` are the powers `c ^ y i`. -/
theorem splitTorusCocharacter_eval (y : ULift.{0} (Fin n) → ℤ) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) :
    (splitTorusCocharacter v y).eval Ω c = (SplitTorus.pointsMulEquiv (R := F)).symm fun i ↦ c ^ y i :=
  (MulEquiv.eq_symm_apply _).mpr (funext fun i ↦ Units.ext ((SplitTorus.pointsMulEquiv_apply_coe _ i).trans
    ((splitTorusCocharacter_eval_single y Ω c _).trans (by simp))))

/-- The cocharacter `y` of the root datum has the same values as the cocharacter `y` over `F_v`. -/
private theorem isTorusCocharacterValue_splitTorus_iff {i : PlaceEmbedding v} {y : ULift.{0} (Fin n) → ℤ}
    {c : (AlgebraicClosure v.Completion)ˣ} {p : Points (splitTorus F n) (AlgebraicClosure v.Completion)} :
    IsTorusCocharacterValue (splitTorusRootData F n) i y c p ↔
      p = (splitTorusCocharacter v y).eval (AlgebraicClosure v.Completion) c := by
  -- the maximal torus is the whole group, and its characters are the monomials
  have hval (t : WithConv (CommHopfAlgCat.quotient (splitTorus F n).obj ⊥ →ₐ[F] AlgebraicClosure v.Completion))
      (m : ULift.{0} (Fin n) →₀ ℤ) : torusCharacterValue (splitTorusRootData F n) i m t =
        (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient (splitTorus F n).obj ⊥).hom t).ofConv
          (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : F)) := by
    refine (congrArg _ (splitTorusRootData_characterEquiv_val F n m)).trans ?_
    rw [BialgHom.mapDomain_apply_apply]
    exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  constructor
  · rintro ⟨t, rfl, ht⟩
    refine WithConv.ofConv_injective (MonoidAlgebra.algHom_ext (fun m ↦ (hval t _).symm.trans ((ht _).trans ?_)) ?_)
    · rw [splitTorusRootData_toLinearMap]
      exact (splitTorusCocharacter_eval_single ..).symm
    · ext
  · rintro rfl
    obtain ⟨t, ht⟩ : (splitTorusCocharacter v y).eval (AlgebraicClosure v.Completion) c ∈
        Set.range (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient (splitTorus F n).obj ⊥).hom) := by
      rw [CommHopfAlgCat.range_mapDomain_mkQuotient, CommHopfAlgCat.quotientPointsSubgroup_bot]
      trivial
    exact ⟨t, ht, fun m ↦ by rw [hval, ht, splitTorusCocharacter_eval_single, splitTorusRootData_toLinearMap]⟩

/-- A cocharacter of the split torus over `F_v` is conjugate to `y ∈ ℤⁿ` exactly if it is the cocharacter `y`. -/
theorem isConjugateTo_splitTorus_iff {l : LocalCocharacter (splitTorus F n) v} {i : PlaceEmbedding v}
    {y : ULift.{0} (Fin n) → ℤ} :
    l.IsConjugateTo (splitTorusRootData F n) i y ↔ l = splitTorusCocharacter v y := by
  constructor
  · rintro ⟨g, hg⟩
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := AlgebraicClosure v.Completion)
      (FaithfulSMul.algebraMap_injective _ _) (Set.infinite_univ.mono fun c _ ↦ ?_)
    have h := isTorusCocharacterValue_splitTorus_iff.mp (hg c)
    rw [mul_comm g, mul_inv_cancel_right] at h
    exact (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := (splitTorus F n).obj)
      (R := AlgebraicClosure v.Completion)).symm.injective h
  · rintro rfl
    exact ⟨1, fun c ↦ isTorusCocharacterValue_splitTorus_iff.mpr (by simp)⟩

/-- Every cocharacter of the split torus is dominant for its only Borel subgroup. -/
theorem isDominant_splitTorus (l : LocalCocharacter (splitTorus F n) v) : l.IsDominant ⊥ where
  apply_eq_zero b hb := by rw [HopfIdeal.mem_bot.mp hb, map_zero]
  parabolic_le := (BialgHom.parabolicDefiningHopfIdeal_eq_bot l).le

end Cocharacters

section IntegralPoints

variable (n v) in
/-- The group `T(𝒪_v)` of **integral points** of the split torus: the points of `T(F_v)` whose coordinates are units of
the ring of integers. -/
noncomputable def splitTorusIntegralPoints : Subgroup (Points (splitTorus F n) v.Completion) :=
  (Subgroup.pi Set.univ fun _ ↦ v.completionPlace.integers.unitGroup).comap
    (SplitTorus.pointsMulEquiv (R := F) (σ := ULift.{0} (Fin n))).toMonoidHom

/-- A point of the split torus is integral exactly if its coordinates have order zero. -/
theorem mem_splitTorusIntegralPoints_iff {g : Points (splitTorus F n) v.Completion} :
    g ∈ splitTorusIntegralPoints n v ↔
      ∀ i, v.completionPlace.ord (SplitTorus.pointsMulEquiv (R := F) g i : v.Completion) = 0 := by
  rw [splitTorusIntegralPoints, Subgroup.mem_comap, Subgroup.mem_pi]
  exact forall_congr' fun i ↦
    (forall_prop_of_true (Set.mem_univ i)).trans (v.completionPlace.mem_unitGroup_iff_ord_eq_zero _)

/-- The preimage of a hyperspecial subgroup under an isomorphism of groups is hyperspecial. -/
private theorem isHyperspecialSubgroup_comap {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]
    {H H' : FiniteTypeCommHopfAlgCat.{0, 0} K} (e : H ≅ H') {P : Subgroup (WithConv (H →ₐ[K] K))}
    (hP : IntegralModel.IsHyperspecialSubgroup O P) : IntegralModel.IsHyperspecialSubgroup O
      (P.comap (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) :
        WithConv (H' →ₐ[K] K) →* WithConv (H →ₐ[K] K))) := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hP
  refine (IntegralModel.isHyperspecialSubgroup_iff _ _).mpr
    ⟨⟨𝒢.coord, 𝒢.smooth, 𝒢.genericFiberIso ≪≫ e⟩, (IntegralModel.SmoothModel.isReductive_iff _).mpr
      ⟨(reductiveCommHopfAlgProperty K).prop_of_iso e h𝒢.genericFiber, h𝒢.specialFiber⟩, ?_⟩
  ext g
  rw [Subgroup.mem_comap, IntegralModel.SmoothModel.mem_integralPoints_iff_mapDomain,
    IntegralModel.SmoothModel.mem_integralPoints_iff_mapDomain, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← FiniteTypeCommHopfAlgCat.toBialgHom_comp]
  rfl

/-- The group of integral points of the split torus is **hyperspecial**: the split torus over the ring of integers is a
reductive model. -/
theorem isHyperspecial_splitTorusIntegralPoints : IsHyperspecial (splitTorus F n) v (splitTorusIntegralPoints n v) := by
  let e := (DiagonalizableGroup.baseChangeCoordinateRingIso F v.Completion
    (SplitTorus.characterGroup (ULift.{0} (Fin n)))).symm
  have h : (splitTorusIntegralPoints n v).map (localPointsEquiv (splitTorus F n) v).toMulEquiv.toMonoidHom =
      (IntegralModel.SmoothModel.splitTorus v.completionPlace.integers v.Completion n).integralPoints.comap
        (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) := by
    ext g'
    obtain ⟨g, rfl⟩ := (localPointsEquiv (splitTorus F n) v).surjective g'
    -- the coordinates of the point do not change under the identifications
    have hg (i) : SplitTorus.pointsMulEquiv (R := v.Completion) (BialgHom.mapDomain
        (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) (localPointsEquiv (splitTorus F n) v g)) i =
          SplitTorus.pointsMulEquiv (R := F) g i := by
      refine Units.ext ((SplitTorus.pointsMulEquiv_apply_coe _ i).trans
        (Eq.trans ?_ (SplitTorus.pointsMulEquiv_apply_coe _ i).symm))
      rw [BialgHom.mapDomain_apply_apply]
      refine (congrArg (localPointsEquiv (splitTorus F n) v g).ofConv
        (MonoidAlgebra.scalarTensorBialgEquiv_symm_single F v.Completion _ _)).trans ?_
      simp [localPointsEquiv]
    rw [Subgroup.mem_comap, IntegralModel.SmoothModel.mem_integralPoints_splitTorus_iff]
    simp only [hg]
    refine (Subgroup.mem_map_iff_mem (localPointsEquiv (splitTorus F n) v).injective).trans
      ⟨fun h i ↦ ⟨ValuationSubring.unitGroupMulEquiv _ ⟨_, h i trivial⟩, Units.ext rfl⟩, fun h i _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := h i
    exact hu ▸ ((ValuationSubring.unitGroupMulEquiv _).symm u).2
  rw [IsHyperspecial, h]
  exact isHyperspecialSubgroup_comap e (IntegralModel.SmoothModel.isHyperspecialSubgroup_splitTorus _ _ n)

/-- Every compact subgroup of the split torus consists of integral points. -/
theorem le_splitTorusIntegralPoints_of_isCompact {K : Subgroup (Points (splitTorus F n) v.Completion)}
    (hK : IsCompact (K : Set (Points (splitTorus F n) v.Completion))) : K ≤ splitTorusIntegralPoints n v := by
  -- the integral points in `K` have finite index, so a power of every element of `K` is integral
  intro g hg i hi
  obtain ⟨m, hm, -, hgm, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact isHyperspecial_splitTorusIntegralPoints.isOpen hK) hg
  have h := hgm i hi
  rw [map_pow] at h
  exact (ValuationSubring.pow_mem_unitGroup_iff _ hm.ne').mp h

/-- A character of the split torus is **unramified** exactly if it is trivial on the integral points. -/
theorem isUnramifiedCharacter_splitTorus_iff [IsGlobalFunctionField k F]
    {χ : Points (splitTorus F n) v.Completion →* ℂˣ} :
    IsUnramifiedCharacter χ ↔ ∀ g ∈ splitTorusIntegralPoints n v, χ g = 1 :=
  ⟨fun h ↦ h _ isHyperspecial_splitTorusIntegralPoints.isCompact,
    fun h _ hK g hg ↦ h g (le_splitTorusIntegralPoints_of_isCompact hK hg)⟩

end IntegralPoints

section DualTorus

/-- The point of the dual torus with the parameter `τ ∈ Hom(ℤⁿ, ℂˣ)`: a cocharacter `y` of the split torus is a
character of the dual torus, and it has the value `τ(y)` at this point. -/
theorem splitTorusDualGroup_torusPoint_single (τ : Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ)
    (y : ULift.{0} (Fin n) →₀ ℤ) : ((splitTorusDualGroup F n).torusPoint τ).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd y) 1) = τ (Multiplicative.ofAdd ⇑y) := by
  simp only [DualGroup.torusPoint, MonoidHom.comp_apply, BialgHom.mapDomain_apply]
  exact DiagonalizableGroup.point_single_one _ _

/-- The coordinates of the point of the dual torus with the parameter `τ` are the values `τ(eᵢ)`. -/
theorem splitTorusDualGroup_torusPoint (τ : Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ) :
    (splitTorusDualGroup F n).torusPoint τ =
      (SplitTorus.pointsMulEquiv (R := ℂ)).symm fun i ↦ τ (Multiplicative.ofAdd (Pi.single i 1)) := by
  refine (MulEquiv.eq_symm_apply _).mpr (funext fun i ↦ Units.ext ((SplitTorus.pointsMulEquiv_apply_coe _ i).trans
    ((splitTorusDualGroup_torusPoint_single τ _).trans ?_)))
  rw [Finsupp.coe_single]

/-- Conjugation by the dual torus is trivial on the L-group of the split torus. -/
theorem splitTorusDualGroup_conj [IsGlobalFunctionField k F] (g : (splitTorusDualGroup F n).Points)
    (x : (splitTorusDualGroup F n).LGroup k) : inl g * x * (inl g)⁻¹ = x := by
  have hgx : g * x.left = x.left * g :=
    mul_comm (G := WithConv (MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin n) →₀ ℤ)) →ₐ[ℂ] ℂ)) g x.left
  rw [mul_inv_eq_iff_eq_mul, ← inl_left_mul_inr_right x, mul_assoc, DualGroup.inr_mul_inl_of_weilAction_eq_one _ rfl,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hgx]

end DualTorus

section SatakeParameter

/-- The parameter of the character `χ` of `T(F_v)` with respect to `ϖ`, as a character of the cocharacter lattice: it
sends the cocharacter `y` to `χ(y(ϖ))`. -/
noncomputable def splitTorusParameter (χ : Points (splitTorus F n) v.Completion →* ℂˣ) (ϖ : v.Completionˣ) :
    Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ where
  toFun y := χ ((splitTorusCocharacter v y.toAdd).eval v.Completion ϖ)
  map_one' := by
    rw [splitTorusCocharacter_eval]
    exact (congrArg (fun p ↦ χ ((SplitTorus.pointsMulEquiv (R := F)).symm p)) (funext fun i ↦ zpow_zero ϖ)).trans
      ((congrArg χ (map_one _)).trans (map_one χ))
  map_mul' y z := by
    rw [← map_mul, splitTorusCocharacter_eval, splitTorusCocharacter_eval, splitTorusCocharacter_eval, ← map_mul]
    exact congrArg (fun p ↦ χ ((SplitTorus.pointsMulEquiv (R := F)).symm p)) (funext fun i ↦ zpow_add ϖ _ _)

/-- Every point belongs to the whole group, the closed subgroup given by the zero ideal. -/
private theorem mem_closedSubgroupPoints_bot {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (g : Points G v.Completion) :
    g ∈ closedSubgroupPoints G v ⊥ := by
  rw [closedSubgroupPoints, CommHopfAlgCat.quotientPointsSubgroup_bot, Subgroup.comap_top]
  trivial

variable [IsGlobalFunctionField k F]

/-- The parameter of an unramified character does not depend on the uniformizer. -/
theorem splitTorusParameter_eq {χ : Points (splitTorus F n) v.Completion →* ℂˣ} (hχ : IsUnramifiedCharacter χ)
    {ϖ ϖ' : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1)
    (hϖ' : v.completionPlace.ord (ϖ' : v.Completion) = 1) : splitTorusParameter χ ϖ = splitTorusParameter χ ϖ' := by
  refine MonoidHom.ext fun y ↦ ?_
  change χ ((splitTorusCocharacter v y.toAdd).eval v.Completion ϖ) =
    χ ((splitTorusCocharacter v y.toAdd).eval v.Completion ϖ')
  rw [← div_eq_one, ← map_div, ← map_div]
  refine isUnramifiedCharacter_splitTorus_iff.mp hχ _ (mem_splitTorusIntegralPoints_iff.mpr fun i ↦ ?_)
  rw [splitTorusCocharacter_eval, MulEquiv.apply_symm_apply]
  refine Place.ord_zpow_eq_zero ?_ _
  rw [Units.val_div_eq_div_val, Place.ord_div _ ϖ.ne_zero ϖ'.ne_zero, hϖ, hϖ', sub_self]

/-- The principal series of a character `χ` of the split torus is the space of the smooth functions `f` with
`f (b * g) = χ(b) * f g`: the modulus character is trivial, since the group is commutative. -/
theorem mem_principalSeries_splitTorus_iff {χ : closedSubgroupPoints (splitTorus F n) v ⊥ →* ℂˣ}
    {f : Points (splitTorus F n) v.Completion → ℂ} :
    f ∈ principalSeries ⊥ χ ↔ f ∈ (rightTranslation (Points (splitTorus F n) v.Completion)).smoothVectors ∧
      ∀ (b : closedSubgroupPoints (splitTorus F n) v ⊥) (g : Points (splitTorus F n) v.Completion),
        f (b * g) = χ b * f g := by
  have := locallyCompactSpace_closedSubgroupPoints (G := splitTorus F n) (v := v) ⊥
  refine and_congr_right fun _ ↦ forall₂_congr fun b g ↦ ?_
  rw [modularCharacter_eq_one_of_mem_center (Subgroup.mem_center_iff.mpr fun a ↦ Subtype.ext (mul_comm _ _)),
    NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- A character of the split torus with a Satake parameter is unramified, and it determines the parameter. -/
private theorem eq_of_isSatakeParameter_splitTorus {χ : Points (splitTorus F n) v.Completion →* ℂˣ}
    {Φ : GeometricFrobenius v} {x : (splitTorusDualGroup F n).LGroup k}
    (hx : IsSatakeParameter (splitTorusDualGroup F n) Φ (Representation.ofLinearCharacter χ) x) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) : IsUnramifiedCharacter χ ∧
      x = inl ((splitTorusDualGroup F n).torusPoint (splitTorusParameter χ ϖ)) * inr Φ.element := by
  obtain ⟨-, B, χ', τ, hB, hχ', ⟨S, f, hf⟩, ⟨g, rfl⟩, hτ⟩ := hx
  obtain rfl : B = ⊥ :=
    (isBorelOver_iff_eq_bot_of_torus ((SplitTorus.splitTorus_coordinateRing F _).baseChange _).torus).mp hB
  -- `T(F_v)` acts by `χ'` on the principal series of `χ'`, so also on its quotient, the representation through `χ`
  have hχ (b : Points (splitTorus F n) v.Completion) : χ b = χ' ⟨b, mem_closedSubgroupPoints_bot b⟩ := by
    obtain ⟨s, hs⟩ := hf 1
    have h : S.toRepresentation b s = (χ' ⟨b, mem_closedSubgroupPoints_bot b⟩ : ℂ) • s :=
      Subtype.ext (Subtype.ext (funext fun g ↦ (congrArg s.1.1 (mul_comm g b)).trans
        ((mem_principalSeries_splitTorus_iff.mp s.1.2).2 ⟨b, _⟩ g)))
    have h' := Representation.IntertwiningMap.isIntertwining _ _ f b s
    rw [h, map_smul, hs] at h'
    exact Units.ext (by simpa using h'.symm)
  refine ⟨fun K hK b hb ↦ (hχ b).trans (hχ' (K.comap (closedSubgroupPoints _ v ⊥).subtype)
    ((isClosed_closedSubgroupPoints ⊥).isClosedEmbedding_subtypeVal.isCompact_preimage hK) _ hb), ?_⟩
  -- every cocharacter is dominant, so the relation determines all values of `τ`
  have hτ' : τ = splitTorusParameter χ ϖ := MonoidHom.ext fun y ↦
    (hτ _ y.toAdd (isDominant_splitTorus _) (fun j ↦ j.elim) (isConjugateTo_splitTorus_iff.mpr rfl) ϖ
      ⟨_, mem_closedSubgroupPoints_bot _⟩ hϖ rfl).symm.trans (hχ _).symm
  rw [splitTorusDualGroup_conj, hτ']

/-- **The Satake relation for a split torus**: let `ϖ` be a uniformizer of `F_v`. If the character `χ` of `T(F_v)` is
unramified, then the representation through `χ` has exactly one Satake parameter over the geometric Frobenius `Φ`, the
element `t ⋊ Φ` for the point `t` of the dual torus with `t(y) = χ(y(ϖ))` for all cocharacters `y`. If `χ` is ramified,
then it has none. -/
theorem isSatakeParameter_splitTorus_iff {χ : Points (splitTorus F n) v.Completion →* ℂˣ} {Φ : GeometricFrobenius v}
    {x : (splitTorusDualGroup F n).LGroup k} {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameter (splitTorusDualGroup F n) Φ (Representation.ofLinearCharacter χ) x ↔ IsUnramifiedCharacter χ ∧
      x = inl ((splitTorusDualGroup F n).torusPoint (splitTorusParameter χ ϖ)) * inr Φ.element := by
  refine ⟨fun hx ↦ eq_of_isSatakeParameter_splitTorus hx hϖ, ?_⟩
  rintro ⟨hχ, rfl⟩
  have hK := isUnramifiedCharacter_splitTorus_iff.mp hχ
  -- the multiples of the function `χ` lie in the principal series of `χ`
  have hmem (z : ℂ) : (fun g ↦ χ g * z) ∈ principalSeries (G := splitTorus F n) (v := v) ⊥
      (χ.comp (closedSubgroupPoints (splitTorus F n) v ⊥).subtype) := by
    refine mem_principalSeries_splitTorus_iff.mpr ⟨Representation.mem_smoothVectors_iff_exists_openSubgroup.mpr
      ⟨⟨splitTorusIntegralPoints n v, isHyperspecial_splitTorusIntegralPoints.isOpen⟩, fun u hu ↦
        Representation.mem_stabilizer.mpr (funext fun g ↦ ?_)⟩, fun b g ↦ ?_⟩
    · rw [rightTranslation_apply, map_mul, hK u hu, mul_one]
    · simp [mul_assoc]
  -- the evaluation at `1` maps the principal series onto the representation through `χ`
  refine ⟨⟨_, isHyperspecial_splitTorusIntegralPoints, 1, one_ne_zero, fun g hg ↦ ?_⟩, ⊥,
    χ.comp (closedSubgroupPoints (splitTorus F n) v ⊥).subtype, splitTorusParameter χ ϖ,
    (isBorelOver_iff_eq_bot_of_torus ((SplitTorus.splitTorus_coordinateRing F _).baseChange _).torus).mpr rfl,
    fun K hK b hb ↦ hχ (K.map (closedSubgroupPoints _ v ⊥).subtype) (hK.image continuous_subtypeVal) b ⟨b, hb, rfl⟩,
    ⟨⊤, LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      { toFun := fun s ↦ s.1.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } fun g s ↦ ?_,
      fun z ↦ ⟨⟨⟨_, hmem z⟩, trivial⟩, by simp⟩⟩, ⟨1, by simp⟩, fun l y _ _ hl ϖ' b hϖ' hb ↦ ?_⟩
  · rw [Representation.ofLinearCharacter_apply, hK g hg, Units.val_one, one_mul]
  · rw [Representation.ofLinearCharacter_apply]
    exact (congrArg s.1.1 (mul_comm 1 g)).trans
      ((mem_principalSeries_splitTorus_iff.mp s.1.2).2 ⟨g, mem_closedSubgroupPoints_bot g⟩ 1)
  · obtain rfl := isConjugateTo_splitTorus_iff.mp hl
    rw [splitTorusParameter_eq hχ hϖ hϖ']
    exact congrArg χ hb

end SatakeParameter

section MultiplicativeGroup

/-- The points of the split torus of rank one, the multiplicative group `𝔾ₘ`, are the units. -/
noncomputable def gmPointsEquiv (F A : Type) [Field F] [CommRing A] [Algebra F A] : Points (splitTorus F 1) A ≃* Aˣ :=
  (SplitTorus.pointsMulEquiv (R := F)).trans (.funUnique (ULift.{0} (Fin 1)) Aˣ)

/-- The unit that belongs to a point of `𝔾ₘ` is the value of the coordinate, the character `1 ∈ ℤ`, at this point. -/
@[simp]
theorem gmPointsEquiv_apply_coe {F A : Type} [Field F] [CommRing A] [Algebra F A] (g : Points (splitTorus F 1) A) :
    (gmPointsEquiv F A g : A) =
      g.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single default 1)) (1 : F)) :=
  SplitTorus.pointsMulEquiv_apply_coe g default

variable [IsGlobalFunctionField k F]

/-- **The Satake relation for `𝔾ₘ`**: if the character `χ` of `F_vˣ` is trivial on the units of the ring of integers,
then it has exactly one Satake parameter over the geometric Frobenius `Φ`, the element `χ(ϖ) ⋊ Φ` for a uniformizer `ϖ`.
Otherwise it has none. -/
theorem isSatakeParameter_gm_iff {χ : v.Completionˣ →* ℂˣ} {Φ : GeometricFrobenius v}
    {x : (splitTorusDualGroup F 1).LGroup k} {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameter (splitTorusDualGroup F 1) Φ
        (Representation.ofLinearCharacter (χ.comp (gmPointsEquiv F v.Completion).toMonoidHom)) x ↔
      (∀ u : v.Completionˣ, v.completionPlace.ord (u : v.Completion) = 0 → χ u = 1) ∧
        x = inl (N := (splitTorusDualGroup F 1).Points) ((gmPointsEquiv ℂ ℂ).symm (χ ϖ)) * inr Φ.element := by
  -- the cocharacter `c ↦ c` has the value `ϖ` at `ϖ`
  have h (i) : splitTorusParameter (χ.comp (gmPointsEquiv F v.Completion).toMonoidHom) ϖ
      (Multiplicative.ofAdd (Pi.single i 1)) = χ ϖ := by
    refine congrArg χ (?_ : gmPointsEquiv F v.Completion ((splitTorusCocharacter v (Pi.single i 1)).eval _ ϖ) = ϖ)
    obtain rfl := Subsingleton.elim i default
    rw [splitTorusCocharacter_eval]
    exact (congrFun (MulEquiv.apply_symm_apply _ _) default).trans
      ((congrArg (ϖ ^ ·) (Pi.single_eq_same _ _)).trans (zpow_one ϖ))
  rw [isSatakeParameter_splitTorus_iff hϖ, isUnramifiedCharacter_splitTorus_iff, splitTorusDualGroup_torusPoint]
  simp only [h]
  exact and_congr ((gmPointsEquiv F v.Completion).toEquiv.forall_congr fun g ↦
    imp_congr_left (mem_splitTorusIntegralPoints_iff.trans Unique.forall_iff)) .rfl

end MultiplicativeGroup

end Functoriality
