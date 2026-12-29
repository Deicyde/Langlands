/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Group.CocharacterLimit
import Functoriality.Lemmas.BoundedLaurentPolynomial
import Functoriality.Lemmas.InvariantCharacters
import Functoriality.Lemmas.SplitTorusConjugation
import Functoriality.Local.ReductiveModel.BorelConjugacy
import Functoriality.Local.ReductiveModel.Compact
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.RingTheory.LocalRing.MaximalIdeal.FiniteOrder

/-!
# The relative Weyl group and the chambers

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`, let `K = 𝒢(𝒪)`, and let
`T` be a maximal split torus of `𝒢` with the group `Y₀ = T.CocharacterGroup` of cocharacters. The relative Weyl group
`T.weylGroup` consists of the automorphisms of `Y₀` that are induced by elements of `K`.

* The Weyl group permutes the weights of the torus (`exists_mem_weights_pairing_eq`) and preserves their multiplicities.
  We only need the consequence for the weighted sums, `weightSum_weylGroup_apply`.
* The values of the cocharacters in one orbit lie in the same double coset of `K`
  (`pointsHom_generic_weylGroup_apply_mem_doubleCoset`). At a uniformizer they represent different cosets of `K`, and
  a double coset consists of finitely many cosets. So the Weyl group is finite (`finite_weylGroup`).
* For a regular cocharacter `ψ` all cocharacters over `F` of the maximal torus `Z(ψ)` belong to `Y₀`
  (`exists_eq_generic`).
* The chambers of `Y₀` are the classes of regular cocharacters that are positive on the same weights. The Weyl group
  acts transitively on them (`exists_mem_weylGroup_pairing_pos_iff`). Therefore every orbit of the Weyl group in `Y₀`
  meets every closed chamber (`exists_mem_weylGroup_isDominant`).

## The action on the weights

Let `w` be the element of the Weyl group that is induced by `n ∈ K`, and let `σ` be the automorphism of the group of
characters that is dual to `w`. Then the conjugation by `n` acts on the split torus over `F` by `σ`
(`Functoriality.Lemmas.SplitTorusConjugation`). Since `n` is an integral point, the same relation holds over `𝒪`. So `σ`
belongs to the Weyl group of the split torus in the model, as it is defined in TauCeti. By a theorem of TauCeti the
weight spaces of `χ` and of `σ χ` on the Lie algebra have the same rank.

## The proof of transitivity

Let `ψ` and `ψ'` be regular. The groups `P(ψ)` and `P(ψ')` are Borel subgroups over `F`, so they are conjugate under `K`
(`Functoriality.Local.ReductiveModel.BorelConjugacy`), and there is `k ∈ K` with `k P(ψ) k⁻¹ = P(ψ')`. So the
cocharacters `k ψ k⁻¹` and `ψ'` of the model have the same parabolic subgroup. By a theorem on cocharacters over
arbitrary rings (`Functoriality.Group.CocharacterLimit`) there is a point `u` of this subgroup over `𝒪` such that `u`
conjugates `k ψ k⁻¹` to a cocharacter with values in `Z(ψ')`. So the point `n = u k` of `K` conjugates `ψ` to a
cocharacter of `Z(ψ')`.

The groups `Z(ψ)(F)` and `Z(ψ')(F)` are the centralizers of the values of `ψ` and of `ψ'`. They are equal and
commutative, and it follows that `n` normalizes this group. All cocharacters over `F` with values in this group belong
to `Y₀`. In fact, by the defining property of `T`, the value of such a cocharacter `l` at a uniformizer is the product
of `μ(ϖ)`, for some `μ ∈ Y₀`, and an integral point. So the functions of the model are bounded on the points
`l(ϖ ^ m) μ(ϖ ^ m)⁻¹` with `m ∈ ℤ`. A Laurent polynomial that is bounded at all integral powers of `ϖ` is constant
(`Functoriality.Lemmas.BoundedLaurentPolynomial`), and therefore `l = μ`. So the conjugation by `n` defines an element
`w` of the Weyl group. The groups `P(w ψ)` and `P(ψ')` are equal, and hence `w ψ` and `ψ'` are positive on the same
weights.

A counting argument with reductions modulo the maximal ideal would need many points over the residue field. The proof
above works for every residue field.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv

namespace Functoriality.MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}
  {ψ ψ' : T.CocharacterGroup} {w : MulAut T.CocharacterGroup}

/-! ### The action on the weights -/

/-- A nonarchimedean local field has a unit of infinite order. -/
private theorem exists_not_isOfFinOrder (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ∃ v : Fˣ, ¬IsOfFinOrder v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  refine ⟨Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero), fun h ↦ ?_⟩
  exact (algebraMap 𝒪[F] F).not_isOfFinOrder_map_of_mem_maximalIdeal
    ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit) (Units.isOfFinOrder_val.mpr h)

/-- Every element `w` of the relative Weyl group is dual to an automorphism of the characters of the split torus that
belongs to the Weyl group of the split torus in the model over `𝒪[F]`. -/
private theorem exists_mem_weylGroup_pairing_apply_eq (hw : w ∈ T.weylGroup) :
    ∃ σ ∈ BialgHom.weylGroup T.coordinateMap T.surjective, ∀ (χ : T.CharacterGroup) (μ : T.CocharacterGroup),
      DiagonalizableGroup.pairing (σ χ) μ = DiagonalizableGroup.pairing χ (w μ) := by
  obtain ⟨n, hn, h⟩ := T.mem_weylGroup_iff.mp hw
  obtain ⟨x, hx⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hn
  obtain ⟨σ, hσ⟩ := exists_pairing_apply_eq w
  refine ⟨σ, (BialgHom.mem_weylGroup_iff _ _).mpr ⟨x⁻¹, ?_⟩, hσ⟩
  rw [inv_inv, ← BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom,
    ← BialgHom.conjugatesBy_mapValue_iff (φ := Algebra.ofId 𝒪[F] F) (FaithfulSMul.algebraMap_injective _ _), hx]
  obtain ⟨v, hv⟩ := exists_not_isOfFinOrder F
  refine conjugatesBy_of_forall_pointsHom hv fun ψ u ↦ ?_
  have hψ : ψ.comp σ.toMonoidHom = w ψ := MonoidHom.ext fun χ ↦ by
    have h' := hσ χ ψ
    rw [DiagonalizableGroup.pairing_def, DiagonalizableGroup.pairing_def] at h'
    exact Multiplicative.toAdd.injective h'
  rw [hψ]
  refine Eq.trans ?_ (genericPointsEquiv_pointsHom (T.cocharacter (w ψ)) u)
  rw [← generic, ← h, BialgHom.pointsHom_self_conjCocharacter, map_mul, map_mul, map_inv, genericPointsEquiv_pointsHom]

/-- The relative Weyl group permutes the weights of the split torus. -/
theorem exists_mem_weights_pairing_eq (hw : w ∈ T.weylGroup) {χ : T.CharacterGroup} (hχ : χ ∈ T.weights) :
    ∃ χ' ∈ T.weights, ∀ μ : T.CocharacterGroup,
      DiagonalizableGroup.pairing χ (w μ) = DiagonalizableGroup.pairing χ' μ := by
  have := 𝒢.smooth
  obtain ⟨σ, hσ, h⟩ := exists_mem_weylGroup_pairing_apply_eq hw
  exact ⟨σ χ, (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ T.surjective hσ χ).mpr hχ,
    fun μ ↦ (h χ μ).symm⟩

/-- The relative Weyl group preserves the sums of the weights with multiplicities. -/
theorem weightSum_weylGroup_apply (hw : w ∈ T.weylGroup) (ψ μ : T.CocharacterGroup) :
    T.weightSum (w ψ) (w μ) = T.weightSum ψ μ := by
  have := 𝒢.smooth
  obtain ⟨σ, hσ, h⟩ := exists_mem_weylGroup_pairing_apply_eq hw
  have hσ' (χ : T.CharacterGroup) : σ χ ∈ T.weights ↔ χ ∈ T.weights :=
    BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup T.coordinateMap T.surjective hσ χ
  refine finsum_mem_eq_of_bijOn σ (σ.toEquiv.bijOn fun χ ↦ ?_) fun χ _ ↦ ?_
  · exact and_congr (hσ' χ) (by rw [← h]; rfl)
  · rw [BialgHom.finrank_adjointWeightSpace_apply_of_mem_weylGroup _ _ hσ, h]

/-- The relative Weyl group preserves the regular cocharacters. -/
theorem isRegularCocharacter_weylGroup_apply (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hw : w ∈ T.weylGroup) : IsRegularCocharacter 𝒢 (T.cocharacter (w ψ)) := by
  rw [isRegularCocharacter_iff h𝒢] at hψ ⊢
  intro χ hχ
  obtain ⟨χ', hχ', h⟩ := exists_mem_weights_pairing_eq hw hχ
  exact h ψ ▸ hψ χ' hχ'

/-! ### The orbits -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For an element `w` of the relative Weyl group the values of `μ` and of `w μ` lie in the same double coset of the
group of integral points. -/
theorem pointsHom_generic_weylGroup_apply_mem_doubleCoset (hw : w ∈ T.weylGroup) (μ : T.CocharacterGroup) (u : Fˣ) :
    Cocharacter.pointsHom F (T.generic (w μ)) u ∈
      DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic μ) u) 𝒢.integralPoints 𝒢.integralPoints := by
  obtain ⟨n, hn, h⟩ := T.mem_weylGroup_iff.mp hw
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨n, hn, n⁻¹, inv_mem hn, by rw [← h, BialgHom.pointsHom_self_conjCocharacter]⟩

/-- The orbits of the relative Weyl group in the group of cocharacters are finite. -/
private theorem finite_setOf_weylGroup_apply (μ : T.CocharacterGroup) :
    {μ' | ∃ w ∈ T.weylGroup, w μ = μ'}.Finite := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let u : Fˣ := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)
  -- the values at a uniformizer of the cocharacters in an orbit represent different cosets in one double coset
  refine (finite_image_doubleCoset 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints
    (Cocharacter.pointsHom F (T.generic μ) u)).of_injOn
    (f := fun μ' ↦ (Cocharacter.pointsHom F (T.generic μ') u : _ ⧸ 𝒢.integralPoints)) ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact Set.mem_image_of_mem _ (pointsHom_generic_weylGroup_apply_mem_doubleCoset hw μ u)
  · rintro μ₁ - μ₂ - h
    have h₁ := QuotientGroup.eq.mp h
    have h₂ : μ₂ = μ₁ * (μ₁⁻¹ * μ₂) := (mul_inv_cancel_left _ _).symm
    rw [h₂, pointsHom_generic_mul, inv_mul_cancel_left] at h₁
    exact inv_mul_eq_one.mp (eq_one_of_pointsHom_mem_integralPoints hϖ rfl h₁)

/-- **The relative Weyl group is finite.** -/
instance finite_weylGroup : Finite T.weylGroup :=
  finite_of_forall_finite_setOf_apply finite_setOf_weylGroup_apply

/-! ### The cocharacters of the maximal torus -/

/-- Let `D` be a point of the group over `F[T, T⁻¹]` with the value `1` at `T = 1`. If its values at all integral powers
of a uniformizer are integral, then `D = 1`. -/
private theorem eq_one_of_forall_mapValue_laurentEval_mem {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ}
    (hu : (u : F) = ϖ) {D : WithConv (H →ₐ[F] LaurentPolynomial F)}
    (h₁ : AlgHom.mapValue (laurentEval (R := F) (1 : Fˣ)) D = 1)
    (hD : ∀ n : ℤ, AlgHom.mapValue (laurentEval (R := F) (u ^ n)) D ∈ 𝒢.integralPoints) : D = 1 := by
  refine (genericPointsEquiv 𝒢 (LaurentPolynomial F)).injective (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))
  -- the value of `D` at a function `a` on the model is a Laurent polynomial
  have hval (v : Fˣ) : laurentEval (R := F) v ((genericPointsEquiv 𝒢 (LaurentPolynomial F) D).ofConv a) =
      (genericPointsEquiv 𝒢 F (AlgHom.mapValue (laurentEval (R := F) v) D)).ofConv a := by
    rw [genericPointsEquiv_mapValue, AlgHom.mapValue_apply]
    rfl
  -- it is bounded at all powers of the uniformizer, so it is constant
  have hP := eq_C_of_forall_laurentEval_eq hϖ (u := u) hu fun n ↦ ⟨⟨_, genericPointsEquiv_apply_mem (hD n) a⟩, hval _⟩
  have h : ((genericPointsEquiv 𝒢 (LaurentPolynomial F) D).ofConv a).coeff 0 =
      algebraMap 𝒪[F] F (Coalgebra.counit a) := by
    have h := hval 1
    rw [h₁, map_one, hP] at h
    simpa using h
  rw [hP, h, map_one]
  simp

/-- **The cocharacters over `F` of the maximal torus `Z(ψ)`.** Let `ψ` be a regular cocharacter of the split torus.
Every cocharacter over `F` with values in `Z(ψ)` is a cocharacter of the split torus. -/
theorem exists_eq_generic (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {l : H →ₐc[F] LaurentPolynomial F}
    (hl : ∀ c : Fˣ, Cocharacter.pointsHom F l c ∈ Cocharacter.levi F (T.generic ψ)) :
    ∃ μ : T.CocharacterGroup, l = T.generic μ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let u : Fˣ := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)
  -- the value of `l` at the uniformizer is `μ(ϖ) t₀` with an integral point `t₀`
  obtain ⟨μ, t₀, ht₀, h⟩ := hψ.exists_eq_pointsHom_mul_integralPoints h𝒢 hϖ (u := u) rfl (hl u)
  have hcomm : Commute (Cocharacter.pointsHom F (T.generic μ) u) t₀ := by
    have h' : Commute (Cocharacter.pointsHom F (T.generic μ) u) (Cocharacter.pointsHom F l u) :=
      hψ.mul_comm_of_mem_levi (pointsHom_generic_mem_levi μ ψ u) (hl u)
    simpa [h] using (Commute.refl (Cocharacter.pointsHom F (T.generic μ) u)).inv_right.mul_right h'
  -- so the ratio of the generic points of `l` and `μ` has integral values at all powers of the uniformizer
  have hD := eq_one_of_forall_mapValue_laurentEval_mem (𝒢 := 𝒢) hϖ (u := u) rfl
    (D := (Cocharacter.genericPoint F (T.generic μ))⁻¹ * Cocharacter.genericPoint F l) ?_ fun n ↦ ?_
  · exact ⟨μ, Cocharacter.genericPoint_injective (inv_mul_eq_one.mp hD).symm⟩
  · rw [map_mul, map_inv]
    have h₂ := BialgHom.mapValue_laurentEval_genericPoint (T.generic μ) (1 : Fˣ)
    have h₃ := BialgHom.mapValue_laurentEval_genericPoint l (1 : Fˣ)
    rw [map_one] at h₂ h₃
    exact (congrArg₂ (fun x y ↦ x⁻¹ * y) h₂ h₃).trans (by simp)
  · rw [map_mul, map_inv]
    have h₂ := BialgHom.mapValue_laurentEval_genericPoint (T.generic μ) (u ^ n)
    have h₃ := BialgHom.mapValue_laurentEval_genericPoint l (u ^ n)
    refine (congrArg₂ (fun x y ↦ x⁻¹ * y) h₂ h₃).symm ▸ ?_
    rw [map_zpow, map_zpow, h, hcomm.mul_zpow, inv_mul_cancel_left]
    exact zpow_mem ht₀ n

/-! ### The action on the chambers -/

/-- The passage from the model to the group over `F` is compatible with the conjugation of cocharacters by integral
points. -/
private theorem genericCocharacter_conjCocharacter (l : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F])
    {x : WithConv (𝒢.coord →ₐ[𝒪[F]] 𝒪[F])} {k : WithConv (H →ₐ[F] F)}
    (h : AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x = genericPointsEquiv 𝒢 F k) :
    genericCocharacter 𝒢 (l.conjCocharacter x) = (genericCocharacter 𝒢 l).conjCocharacter k := by
  obtain ⟨v, hv⟩ := exists_not_isOfFinOrder F
  refine BialgHom.eq_of_pointsHom_eq (algebraMap F F).injective hv ((genericPointsEquiv 𝒢 F).injective ?_)
  rw [genericPointsEquiv_pointsHom, BialgHom.pointsHom_conjCocharacter, h, BialgHom.pointsHom_self_conjCocharacter,
    map_mul, map_mul, map_inv, genericPointsEquiv_pointsHom]

/-- Let `l` and `μ` be cocharacters of the model that have the same parabolic subgroup over `F`. Then some integral
point `n` of this subgroup conjugates `μ` to a cocharacter with values in `Z(l)`. -/
private theorem exists_mem_integralPoints_conjCocharacter {l μ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}
    (h : Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 l) =
      Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 μ)) :
    ∃ n ∈ 𝒢.integralPoints, n ∈ Cocharacter.parabolic F (genericCocharacter 𝒢 μ) ∧ ∀ c : Fˣ,
      Cocharacter.pointsHom F ((genericCocharacter 𝒢 μ).conjCocharacter n) c ∈
        Cocharacter.levi F (genericCocharacter 𝒢 l) := by
  -- over `𝒪` each cocharacter has values in the parabolic subgroup of the other one, because this is true over `F`
  have key {l μ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}
      (h : Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 l) =
        Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 μ)) :
      Cocharacter.genericPoint 𝒪[F] μ ∈ Cocharacter.parabolic (LaurentPolynomial 𝒪[F]) l := by
    rw [← mapValue_mem_parabolic_iff (φ := AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId 𝒪[F] F)) ?_,
      Cocharacter.mapValue_genericPoint, Cocharacter.genericPoint_eq_pointsHom, ← genericPointsEquiv_pointsHom,
      genericPointsEquiv_mem_parabolic_iff, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal
        (A := CommAlgCat.of F (LaurentPolynomial F)), h,
      Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    · exact Cocharacter.levi_le_parabolic (Cocharacter.pointsHom_mem_levi _)
    · exact AddMonoidAlgebra.mapAlgHom_injective (FaithfulSMul.algebraMap_injective 𝒪[F] F)
  obtain ⟨u, hu, hZ⟩ := exists_mem_unipotent_genericPoint_conjCocharacter_mem_levi (key h) (key h.symm)
  let n := (genericPointsEquiv 𝒢 F).symm (AlgHom.mapValue (Algebra.ofId 𝒪[F] F) u)
  have hn : AlgHom.mapValue (Algebra.ofId 𝒪[F] F) u = genericPointsEquiv 𝒢 F n :=
    ((genericPointsEquiv 𝒢 F).apply_symm_apply _).symm
  refine ⟨n, (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨u, hn⟩, ?_, fun c ↦ ?_⟩
  · rw [← genericPointsEquiv_mem_parabolic_iff, ← hn]
    exact Cocharacter.parabolic_le_comap _ (Cocharacter.unipotent_le_parabolic hu)
  · rw [← genericCocharacter_conjCocharacter μ hn, ← genericPointsEquiv_mem_levi_iff, genericPointsEquiv_pointsHom,
      ← BialgHom.mapValue_laurentEval_genericPoint, ← Cocharacter.mapValue_genericPoint (Algebra.ofId 𝒪[F] F)]
    exact Cocharacter.levi_le_comap _ (Cocharacter.levi_le_comap _ hZ)

/-- Let the commutative subgroup `M` of a group be the centralizer of the set `s`, and also the centralizer of the
subset `s'` of `M`. If `n s n⁻¹` is contained in `M`, then `n` normalizes `M`. -/
private theorem conj_mem_of_eq_centralizer {G : Type*} [Group G] {M : Subgroup G}
    (hM : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) {s s' : Set G} (hs : M = Subgroup.centralizer s)
    (hs' : M = Subgroup.centralizer s') (hs'M : s' ⊆ M) {n : G} (hn : ∀ a ∈ s, n * a * n⁻¹ ∈ M) {m : G} (hm : m ∈ M) :
    n * m * n⁻¹ ∈ M ∧ n⁻¹ * m * n ∈ M := by
  have h₁ {m : G} (hm : m ∈ M) : n⁻¹ * m * n ∈ M := by
    refine hs ▸ Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_
    calc a * (n⁻¹ * m * n) = n⁻¹ * ((n * a * n⁻¹) * m) * n := by group
      _ = n⁻¹ * (m * (n * a * n⁻¹)) * n := by rw [hM _ (hn a ha) m hm]
      _ = n⁻¹ * m * n * a := by group
  refine ⟨hs' ▸ Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_, h₁ hm⟩
  calc a * (n * m * n⁻¹) = n * ((n⁻¹ * a * n) * m) * n⁻¹ := by group
    _ = n * (m * (n⁻¹ * a * n)) * n⁻¹ := by rw [hM _ (h₁ (hs'M ha)) m hm]
    _ = n * m * n⁻¹ * a := by group

/-- The points of `Z(l)` over a field with a unit of infinite order are the points that commute with all values of the
cocharacter `l`. -/
private theorem levi_eq_centralizer {F H : Type*} [Field F] {v : Fˣ} (hv : ¬IsOfFinOrder v) [CommRing H]
    [HopfAlgebra F H] (l : H →ₐc[F] LaurentPolynomial F) :
    Cocharacter.levi F l = Subgroup.centralizer (Set.range (Cocharacter.pointsHom F l)) := by
  have := Infinite.of_injective _ (injective_pow_iff_not_isOfFinOrder.mpr hv)
  ext g
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  exact ⟨fun hg u ↦ (l.commute_pointsHom_of_mem_levi hg u).eq.symm, fun h ↦
    l.mem_levi_of_infinite_commute_pointsHom (Set.infinite_univ.mono fun u _ ↦ (h u).symm)⟩

/-- Let `ψ` and `ψ'` be regular, and let the integral point `n` conjugate `ψ` to a cocharacter with values in `Z(ψ')`.
Then the conjugation by `n` induces an element of the relative Weyl group. -/
private theorem exists_mem_weylGroup_generic_eq (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ')) {n : WithConv (H →ₐ[F] F)} (hn : n ∈ 𝒢.integralPoints)
    (h : ∀ c : Fˣ, Cocharacter.pointsHom F ((T.generic ψ).conjCocharacter n) c ∈ Cocharacter.levi F (T.generic ψ')) :
    ∃ w ∈ T.weylGroup, ∀ μ, T.generic (w μ) = (T.generic μ).conjCocharacter n := by
  obtain ⟨v, hv⟩ := exists_not_isOfFinOrder F
  -- the commutative groups `Z(ψ)(F)` and `Z(ψ')(F)` are equal
  have hZ : Cocharacter.levi F (T.generic ψ) = Cocharacter.levi F (T.generic ψ') :=
    le_antisymm (levi_generic_le h𝒢 fun χ hχ h₀ ↦ absurd h₀ ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ))
      (levi_generic_le h𝒢 fun χ hχ h₀ ↦ absurd h₀ ((isRegularCocharacter_iff h𝒢).mp hψ' χ hχ))
  -- so `n` normalizes this group
  have hnorm {m : WithConv (H →ₐ[F] F)} (hm : m ∈ Cocharacter.levi F (T.generic ψ)) :=
    conj_mem_of_eq_centralizer (fun _ hs _ ht ↦ hψ.mul_comm_of_mem_levi hs ht) (levi_eq_centralizer hv (T.generic ψ))
      (hZ.trans (levi_eq_centralizer hv (T.generic ψ'))) (Set.range_subset_iff.mpr (pointsHom_generic_mem_levi ψ' ψ))
      (Set.forall_mem_range.mpr fun c ↦ hZ ▸ (T.generic ψ).pointsHom_self_conjCocharacter n c ▸ h c) hm
  -- therefore `n` and `n⁻¹` carry the cocharacters of the split torus to cocharacters of the split torus
  have hact {g : WithConv (H →ₐ[F] F)}
      (hg : ∀ m ∈ Cocharacter.levi F (T.generic ψ), g * m * g⁻¹ ∈ Cocharacter.levi F (T.generic ψ))
      (μ : T.CocharacterGroup) : ∃ μ' : T.CocharacterGroup, (T.generic μ).conjCocharacter g = T.generic μ' :=
    exists_eq_generic h𝒢 hψ fun c ↦
      (T.generic μ).pointsHom_self_conjCocharacter g c ▸ hg _ (pointsHom_generic_mem_levi μ ψ c)
  choose f hf using hact fun m hm ↦ (hnorm hm).1
  choose f' hf' using hact (g := n⁻¹) fun m hm ↦ by simpa only [inv_inv] using (hnorm hm).2
  have hinj : Function.Injective T.generic := fun μ μ' h ↦ by
    refine BialgHom.cocharacter_injective T.surjective
      (BialgHom.eq_of_pointsHom_eq (FaithfulSMul.algebraMap_injective 𝒪[F] F) hv ?_)
    rw [← genericPointsEquiv_pointsHom, ← genericPointsEquiv_pointsHom]
    exact congrArg (fun l ↦ genericPointsEquiv 𝒢 F (Cocharacter.pointsHom F l v)) h
  let w : MulAut T.CocharacterGroup :=
    { toFun := f
      invFun := f'
      left_inv := fun μ ↦ hinj <| by
        rw [← hf', ← hf, BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one]
      right_inv := fun μ ↦ hinj <| by
        rw [← hf, ← hf', BialgHom.conjCocharacter_conjCocharacter, mul_inv_cancel, BialgHom.conjCocharacter_one]
      map_mul' := fun μ μ' ↦ hinj <| BialgHom.eq_of_pointsHom_eq (algebraMap F F).injective hv <| by
        simp only [pointsHom_generic_mul, ← hf, BialgHom.pointsHom_self_conjCocharacter]
        group }
  exact ⟨w, T.mem_weylGroup_iff.mpr ⟨n, hn, hf⟩, fun μ ↦ (hf μ).symm⟩

/-- **The relative Weyl group acts transitively on the chambers**: it carries every regular cocharacter `ψ` to one that
is positive on the same weights as a given regular cocharacter `ψ'`. -/
theorem exists_mem_weylGroup_pairing_pos_iff (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ')) : ∃ w ∈ T.weylGroup, ∀ χ ∈ T.weights,
      0 < DiagonalizableGroup.pairing χ (w ψ) ↔ 0 < DiagonalizableGroup.pairing χ ψ' := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  -- a point `k` of `K` conjugates the Borel subgroup `P(ψ)` to `P(ψ')`
  obtain ⟨k, hk, hP⟩ := exists_mem_integralPoints_eq_conjugate h𝒢 (hψ.isBorelOver h𝒢) (hψ'.isBorelOver h𝒢)
  rw [← BialgHom.parabolicDefiningHopfIdeal_conjCocharacter] at hP
  obtain ⟨x, hx⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hk
  -- a point `n` of `K ∩ P(ψ')(F)` conjugates `k ψ k⁻¹` to a cocharacter of `Z(ψ')`
  have hkψ := genericCocharacter_conjCocharacter (T.cocharacter ψ) hx
  obtain ⟨n, hn, hnP, hnZ⟩ := exists_mem_integralPoints_conjCocharacter (hP.trans (congrArg _ hkψ.symm))
  rw [hkψ] at hnP hnZ
  -- so `n k` acts on the cocharacters of the split torus, as an element `w` with `P(w ψ) = P(ψ')`
  obtain ⟨w, hw, h⟩ := exists_mem_weylGroup_generic_eq h𝒢 hψ hψ' (mul_mem hn hk) fun c ↦
    BialgHom.conjCocharacter_conjCocharacter (T.generic ψ) k n ▸ hnZ c
  have hPw : Cocharacter.parabolicDefiningHopfIdeal (T.generic (w ψ)) =
      Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ') := by
    rw [h, ← BialgHom.conjCocharacter_conjCocharacter,
      BialgHom.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic _ hnP, hP]
  -- so `w ψ` and `ψ'` are nonnegative on the same weights, and these pairings are not zero
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap] at hPw
  have h₁ := (T.genericMap.parabolicDefiningHopfIdeal_cocharacter_le_iff (w ψ) ψ').mp hPw.ge
  have h₂ := (T.genericMap.parabolicDefiningHopfIdeal_cocharacter_le_iff ψ' (w ψ)).mp hPw.le
  rw [T.nontrivialAdjointWeights_genericMap] at h₁ h₂
  have h₃ := (isRegularCocharacter_iff h𝒢).mp (isRegularCocharacter_weylGroup_apply h𝒢 hψ hw)
  have h₄ := (isRegularCocharacter_iff h𝒢).mp hψ'
  exact ⟨w, hw, fun χ hχ ↦ ⟨fun h ↦ (h₁ χ hχ h.le).lt_of_ne' (h₄ χ hχ), fun h ↦ (h₂ χ hχ h.le).lt_of_ne' (h₃ χ hχ)⟩⟩

/-- Every orbit of the relative Weyl group contains a cocharacter in the closed chamber of `ψ`. -/
theorem exists_mem_weylGroup_isDominant (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (μ : T.CocharacterGroup) : ∃ w ∈ T.weylGroup, T.IsDominant ψ (w μ) := by
  -- for large `a` the cocharacter `μ ^ a * ψ` is regular, and `μ` is nonnegative on the weights on which it is positive
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul μ ψ
  have h₁ := ha a le_rfl
  have hreg : IsRegularCocharacter 𝒢 (T.cocharacter (μ ^ a * ψ)) :=
    (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦
      (isRegularCocharacter_iff h𝒢).mp hψ χ hχ ((h₁ χ hχ).2.mp h).2
  -- an element `w` of the Weyl group carries it to the chamber of `ψ`
  obtain ⟨w, hw, h⟩ := exists_mem_weylGroup_pairing_pos_iff h𝒢 hreg hψ
  refine ⟨w, hw, fun χ hχ hpos ↦ ?_⟩
  obtain ⟨χ', hχ', hw'⟩ := exists_mem_weights_pairing_eq hw hχ
  rw [hw']
  have h₂ := (h χ hχ).mpr hpos
  rw [hw', (h₁ χ' hχ').1] at h₂
  exact h₂.elim le_of_lt fun h ↦ h.1.ge

end Functoriality.MaximalSplitTorus
