/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.GeometricallyInner
public import Functoriality.Local.Satake
import Functoriality.Automorphic.RightTranslation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Local representations and isomorphisms of groups

An isomorphism `θ` of two groups `G` and `H` over a global function field `F`, given on coordinate rings, identifies the
groups `H(F_v)` and `G(F_v)` by `Points.map`. Here the objects that define Satake parameters are transported along this
identification: hyperspecial subgroups, closed subgroups, unramified characters, the normalized induction, and
cocharacters over `F_v`.

## Main results

* `IsHyperspecial.comap`: the preimage in `H(F_v)` of a hyperspecial subgroup of `G(F_v)` is hyperspecial.
* `transportIdeal θ B` is the closed subgroup of `H` over `F_v` that corresponds to the subgroup `B` of `G`, and
  `comp_mem_principalSeries_iff` compares the normalized inductions of corresponding characters.
* `LocalCocharacter.map θ l` is the cocharacter of `G` that corresponds to the cocharacter `l` of `H`.
* `IsSatakeParameter.comp_map`: an automorphism of `H` that is inner over the algebraic closure does not change Satake
  parameters. So the representations `σ` and `σ ∘ θ` of `H(F_v)` have the same Satake parameters, although they need not
  be isomorphic.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

/-! ### Hyperspecial subgroups -/

open IntegralModel FiniteTypeCommHopfAlgCat in
/-- A reductive model of a group is also a reductive model of an isomorphic group. -/
private theorem isHyperspecialSubgroup_comap {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]
    {H L : FiniteTypeCommHopfAlgCat.{0, 0} K} {P : Subgroup (WithConv (H →ₐ[K] K))} (hP : IsHyperspecialSubgroup O P)
    (e : H ≅ L) : IsHyperspecialSubgroup O (P.comap (BialgHom.mapDomain (toBialgHom e.hom))) := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := (isHyperspecialSubgroup_iff O P).mp hP
  let 𝒢' : SmoothModel O K L := ⟨𝒢.coord, 𝒢.smooth, 𝒢.genericFiberIso ≪≫ e⟩
  refine (isHyperspecialSubgroup_iff O _).mpr ⟨𝒢', (SmoothModel.isReductive_iff 𝒢').mpr
    ⟨(reductiveCommHopfAlgProperty K).prop_of_iso e h𝒢.genericFiber, h𝒢.specialFiber⟩, Subgroup.ext fun g ↦ ?_⟩
  rw [Subgroup.mem_comap, SmoothModel.mem_integralPoints_iff_mapDomain, SmoothModel.mem_integralPoints_iff_mapDomain]
  have h : toBialgHom 𝒢'.genericFiberIso.hom = (toBialgHom e.hom).comp (toBialgHom 𝒢.genericFiberIso.hom) :=
    toBialgHom_comp _ _
  rw [h, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  (θ : G.obj ≃ₐc[F] H.obj)

variable (v) in
/-- The isomorphism over `F_v` that belongs to an isomorphism of groups over `F`. -/
noncomputable def localGroupIso : (localGroup G v).obj ≃ₐc[v.Completion] (localGroup H v).obj :=
  θ.baseChange v.Completion

/-- The isomorphism over `F_v` as a homomorphism is the base change of the isomorphism over `F`. -/
private theorem toBialgHom_localGroupIso : (localGroupIso v θ).toBialgHom =
    Bialgebra.TensorProduct.map (BialgHom.id v.Completion v.Completion) θ.toBialgHom := by
  refine BialgHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c a =>
    exact (θ.baseChange_tmul (A := v.Completion) c a).trans
      (Bialgebra.TensorProduct.map_tmul (BialgHom.id v.Completion v.Completion) θ.toBialgHom c a).symm

/-- An isomorphism of groups acts on the points over `F_v` through the isomorphism over `F_v`. -/
theorem localPointsEquiv_map (x : Points H v.Completion) :
    localPointsEquiv G v (Points.map θ.toBialgHom v.Completion x) =
      BialgHom.mapDomain (localGroupIso v θ).toBialgHom (localPointsEquiv H v x) := by
  rw [toBialgHom_localGroupIso]
  refine (PointTopology.baseChangePointsContinuousMulEquiv_apply (Points.map θ.toBialgHom v.Completion x)).trans ?_
  refine (BialgHom.baseChangePointsMulEquiv_mapDomain θ.toBialgHom x).trans (congrArg _ ?_)
  exact (PointTopology.baseChangePointsContinuousMulEquiv_apply x).symm

/-- **Hyperspecial subgroups are transported along isomorphisms of groups.** -/
theorem IsHyperspecial.comap {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) :
    IsHyperspecial H v (K.comap (Points.map θ.toBialgHom v.Completion)) := by
  have h := isHyperspecialSubgroup_comap (H := localGroup G v) (L := localGroup H v) hK
    (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk (localGroupIso v θ)))
  rw [IsHyperspecial]
  convert h using 1
  ext y
  obtain ⟨x, rfl⟩ := (localPointsEquiv H v).surjective y
  refine (Subgroup.mem_map_iff_mem (localPointsEquiv H v).injective).trans (.trans ?_ Subgroup.mem_comap.symm)
  refine .trans ?_ (iff_of_eq (congrArg (· ∈ _) (localPointsEquiv_map θ x)))
  exact (Subgroup.mem_map_iff_mem (f := (localPointsEquiv G v).toMulEquiv.toMonoidHom)
    (localPointsEquiv G v).injective).symm

/-! ### Closed subgroups and the normalized induction -/

section PrincipalSeries

variable (B : HopfIdeal v.Completion (localGroup G v).obj)

/-- The closed subgroup of `H` over `F_v` that corresponds to the closed subgroup `B` of `G` under an isomorphism. -/
noncomputable def transportIdeal : HopfIdeal v.Completion (localGroup H v).obj :=
  B.comapOfSurjective (localGroupIso v θ).symm.toBialgHom (localGroupIso v θ).symm.surjective

variable {B} in
/-- The equations of the transported subgroup. -/
theorem mem_transportIdeal {a : (localGroup H v).obj} : a ∈ transportIdeal θ B ↔ (localGroupIso v θ).symm a ∈ B :=
  HopfIdeal.mem_comapOfSurjective ..

variable {B} in
/-- Borel subgroups are transported along isomorphisms of groups. -/
theorem isBorelOver_transportIdeal (hB : B.IsBorelOver v.Completion (localGroup G v).obj) :
    (transportIdeal θ B).IsBorelOver v.Completion (localGroup H v).obj :=
  hB.comapOfIso (H := (localGroup H v).obj) (_root_.CommHopfAlgCat.isoMk (localGroupIso v θ).symm)

/-- A point of `H(F_v)` belongs to the transported subgroup exactly if the corresponding point of `G(F_v)` belongs to
the given one. -/
theorem map_mem_closedSubgroupPoints_iff {x : Points H v.Completion} :
    Points.map θ.toBialgHom v.Completion x ∈ closedSubgroupPoints G v B ↔
      x ∈ closedSubgroupPoints H v (transportIdeal θ B) := by
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).trans
    (.trans ?_ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff ..).symm)
  have h (b : (localGroup G v).obj) : (localPointsEquiv G v (Points.map θ.toBialgHom v.Completion x)).ofConv b =
      (localPointsEquiv H v x).ofConv (localGroupIso v θ b) :=
    (DFunLike.congr_fun (congrArg ofConv (localPointsEquiv_map θ x)) b).trans (BialgHom.mapDomain_apply_apply ..)
  refine ⟨fun hx a ha ↦ ?_, fun hx b hb ↦ (h b).trans (hx _ ?_)⟩
  · have := (h _).symm.trans (hx _ ((mem_transportIdeal θ).mp ha))
    rwa [BialgEquiv.apply_symm_apply] at this
  · rw [mem_transportIdeal, BialgEquiv.symm_apply_apply]
    exact hb

/-- The isomorphism of the topological groups of points of the transported subgroup and of the given one. -/
noncomputable def transportPointsEquiv :
    closedSubgroupPoints H v (transportIdeal θ B) ≃ₜ* closedSubgroupPoints G v B :=
  let e := Points.mapEquiv θ v.Completion
  { toFun := fun x ↦ ⟨e x, (map_mem_closedSubgroupPoints_iff θ B).mpr x.2⟩
    invFun := fun x ↦ ⟨e.symm x, (map_mem_closedSubgroupPoints_iff θ B).mp ((e.apply_symm_apply x).symm ▸ x.2)⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
    right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
    continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }

/-- The map `transportPointsEquiv θ B` is the restriction of `Points.map`. -/
@[simp]
theorem coe_transportPointsEquiv (x : closedSubgroupPoints H v (transportIdeal θ B)) :
    (transportPointsEquiv θ B x : Points G v.Completion) = Points.map θ.toBialgHom v.Completion x :=
  rfl

/-- Unramified characters are transported along isomorphisms of topological groups. -/
theorem IsUnramifiedCharacter.comp_continuousMulEquiv {A A' : Type} [Group A] [TopologicalSpace A] [Group A']
    [TopologicalSpace A'] {χ : A →* ℂˣ} (hχ : IsUnramifiedCharacter χ) (e : A' ≃ₜ* A) :
    IsUnramifiedCharacter (χ.comp e.toMulEquiv.toMonoidHom) :=
  fun K hK b hb ↦ hχ (K.map e.toMulEquiv.toMonoidHom) (hK.image e.continuous) _ ⟨b, hb, rfl⟩

/-- The composition of functions with an isomorphism of topological groups respects smoothness for the right
translations. -/
private theorem comp_mem_smoothVectors_iff {A A' : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group A'] [TopologicalSpace A'] [IsTopologicalGroup A'] (e : A' ≃ₜ* A) {φ : A → ℂ} :
    φ ∘ e ∈ (rightTranslation A').smoothVectors ↔ φ ∈ (rightTranslation A).smoothVectors :=
  ((rightTranslationCongr e.toMulEquiv).toIntertwiningMap.mem_smoothVectors_apply_iff
    (rightTranslationCongr e.toMulEquiv).injective).trans
      (Representation.mem_smoothVectors_comp_iff (φ := e.toMulEquiv.toMonoidHom) e.continuous e.toHomeomorph.isOpenMap)

variable [IsGlobalFunctionField k F]

/-- **The normalized induction is transported along isomorphisms of groups**: a function `φ` on `G(F_v)` belongs to the
induction of a character of `B` exactly if the corresponding function on `H(F_v)` belongs to the induction of the
corresponding character. -/
theorem comp_mem_principalSeries_iff (χ : closedSubgroupPoints G v B →* ℂˣ) {φ : Points G v.Completion → ℂ} :
    φ ∘ Points.map θ.toBialgHom v.Completion ∈
        principalSeries (transportIdeal θ B) (χ.comp (transportPointsEquiv θ B).toMulEquiv.toMonoidHom) ↔
      φ ∈ principalSeries B χ := by
  let e := Points.mapEquiv θ v.Completion
  refine and_congr (comp_mem_smoothVectors_iff e) ⟨fun h b g ↦ ?_, fun h b g ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := (transportPointsEquiv θ B).surjective b
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [ContinuousMulEquiv.modularCharacter_apply]
    exact (congrArg φ (map_mul e (b : Points H v.Completion) g)).symm.trans (h b g)
  · have h' := h (transportPointsEquiv θ B b) (e g)
    rw [ContinuousMulEquiv.modularCharacter_apply] at h'
    exact (congrArg φ (map_mul e (b : Points H v.Completion) g)).trans h'

/-- The composition of functions with the inverse of `θ` maps the normalized induction for `H` onto the restriction of
the normalized induction for `G`. -/
private theorem exists_principalSeries_surjective (χ : closedSubgroupPoints G v B →* ℂˣ) :
    ∃ T : (principalSeries (transportIdeal θ B)
        (χ.comp (transportPointsEquiv θ B).toMulEquiv.toMonoidHom)).toRepresentation.IntertwiningMap
          ((principalSeries B χ).toRepresentation.comp (Points.map θ.toBialgHom v.Completion)),
      Function.Surjective T := by
  let e := Points.mapEquiv θ v.Completion
  let T := (rightTranslationCongr e.toMulEquiv).symm
  refine ⟨{ toLinearMap := T.toLinearMap.restrict fun φ hφ ↦ (comp_mem_principalSeries_iff θ B χ (φ := T φ)).mp
              (Set.mem_of_eq_of_mem (T.symm_apply_apply φ) hφ)
            isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ Subtype.ext (T.toIntertwiningMap.isIntertwining _ _ g φ) },
    fun φ ↦ ⟨⟨φ.1 ∘ e, (comp_mem_principalSeries_iff θ B χ).mpr φ.2⟩, Subtype.ext (T.apply_symm_apply φ.1)⟩⟩

end PrincipalSeries

/-! ### Cocharacters -/

/-- The cocharacter of `G` over `F_v` that corresponds to a cocharacter of `H` under an isomorphism. -/
noncomputable def LocalCocharacter.map (l : LocalCocharacter H v) : LocalCocharacter G v :=
  l.comp (localGroupIso v θ).toBialgHom

/-- The values of corresponding cocharacters are corresponding points. -/
theorem LocalCocharacter.eval_map (l : LocalCocharacter H v) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) :
    (l.map θ).eval Ω c = Points.map θ.toBialgHom Ω (l.eval Ω c) := by
  refine (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj) (R := Ω)).symm_apply_eq.mpr ?_
  refine .trans ?_ (BialgHom.baseChangePointsMulEquiv_mapDomain (K := v.Completion) θ.toBialgHom (l.eval Ω c)).symm
  have h : AlgHom.baseChangePointsMulEquiv (K := v.Completion) (l.eval Ω c) = Cocharacter.pointsHom Ω l c :=
    MulEquiv.apply_symm_apply _ _
  rw [h, LocalCocharacter.map, Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, toBialgHom_localGroupIso]

/-- Dominant cocharacters are transported along isomorphisms of groups. -/
theorem LocalCocharacter.IsDominant.map {l : LocalCocharacter H v} {B : HopfIdeal v.Completion (localGroup G v).obj}
    (h : l.IsDominant (transportIdeal θ B)) : (l.map θ).IsDominant B where
  apply_eq_zero b hb :=
    h.apply_eq_zero _ ((mem_transportIdeal θ).mpr (((localGroupIso v θ).symm_apply_apply b).symm ▸ hb))
  parabolic_le b hb := by
    have h' := BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective (localGroupIso v θ).toBialgHom
      (localGroupIso v θ).surjective l
    have hb' : localGroupIso v θ b ∈ Cocharacter.parabolicDefiningHopfIdeal l :=
      h' ▸ (HopfIdeal.mem_map_iff_of_surjective (localGroupIso v θ).surjective).mpr ⟨b, hb, rfl⟩
    exact (localGroupIso v θ).symm_apply_apply b ▸ (mem_transportIdeal θ).mp (h.parabolic_le hb')

/-! ### Satake parameters -/

section Inner

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData H ι X Y} {θ : H.obj ≃ₐc[F] H.obj}

/-- An automorphism that is inner over the algebraic closure preserves the conjugacy class of a cocharacter over
`F_v`. -/
theorem LocalCocharacter.IsConjugateTo.map_of_isGeometricallyInner {l : LocalCocharacter H v} {i : PlaceEmbedding v}
    {y : Y} (h : l.IsConjugateTo D i y) (hθ : IsGeometricallyInner θ) : (l.map θ).IsConjugateTo D i y := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g₀, hg₀⟩ := hθ
  refine ⟨g * (AlgHom.mapValue i g₀)⁻¹, fun c ↦ ?_⟩
  have h : g * (AlgHom.mapValue i g₀)⁻¹ * (l.map θ).eval (AlgebraicClosure v.Completion) c *
      (g * (AlgHom.mapValue i g₀)⁻¹)⁻¹ = g * l.eval (AlgebraicClosure v.Completion) c * g⁻¹ := by
    rw [LocalCocharacter.eval_map, hg₀ _ i]
    group
  exact h.symm ▸ hg c

/-- **Satake parameters do not change under automorphisms that are inner over the algebraic closure.** -/
theorem IsSatakeParameter.comp_map [IsGlobalFunctionField k F] {Hd : DualGroup D} {Φ : GeometricFrobenius v} {W : Type}
    [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points H v.Completion) W} {x : Hd.LGroup k}
    (h : IsSatakeParameter Hd Φ σ x) (hθ : IsGeometricallyInner θ) :
    IsSatakeParameter Hd Φ (σ.comp (Points.map θ.toBialgHom v.Completion)) x where
  exists_fixed := by
    obtain ⟨K, hK, w, hw, hKw⟩ := h.exists_fixed
    exact ⟨_, hK.comap θ, w, hw, fun g hg ↦ hKw _ hg⟩
  exists_principalSeries := by
    obtain ⟨B, χ, τ, hB, hχ, ⟨S, f, hf⟩, hx, hτ⟩ := h.exists_principalSeries
    refine ⟨transportIdeal θ B, χ.comp (transportPointsEquiv θ B).toMulEquiv.toMonoidHom, τ,
      isBorelOver_transportIdeal θ hB, hχ.comp_continuousMulEquiv _, ?_, hx, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
    · obtain ⟨T, hT⟩ := exists_principalSeries_surjective θ B χ
      exact ⟨_, exists_surjective_intertwiningMap_comap T hT hf⟩
    · refine hτ (l.map θ) y hl.map hy (hly.map_of_isGeometricallyInner hθ) ϖ (transportPointsEquiv θ B b) hϖ ?_
      rw [coe_transportPointsEquiv, hb, LocalCocharacter.eval_map]

end Inner

end Functoriality
