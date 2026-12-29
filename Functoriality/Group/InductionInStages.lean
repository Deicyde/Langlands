/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicInduction
public import Functoriality.Group.ParabolicLevi

/-!
# Normalized parabolic induction in stages

Let `P` be a parabolic subgroup of `G` with Levi quotient `M`, let `R` be a parabolic subgroup of `M`, and let `Q` be
the preimage of `R` in `G`, in the sense of `ParabolicSubgroup.IsPreimage`. The Levi quotients of `Q` and `R` are
identified by `ParabolicSubgroup.IsPreimage.leviEquiv`, and `N_P(A) → N_Q(A) → N_R(A)` is an extension.

* `ParabolicSubgroup.IsPreimage.modulus_eq_mul`: `δ_Q(q) = δ_P(q) δ_R(r)` for `q ∈ Q(A)` with image `r` in `R(A)`,
  because the Haar factor of an automorphism is multiplicative in extensions. The versions for the square roots and for
  the characters of the Levi quotients follow.
* `ParabolicSubgroup.IsPreimage.normalizedIndCompIso`: normalized induction through `R` followed by normalized induction
  through `P` is normalized induction through `Q`, naturally in the representation. The isomorphism maps `F` to the
  function `g ↦ F(g)(1)`, see `ParabolicSubgroup.IsPreimage.normalizedIndCompIso_hom_app_apply`. The inverse is given by
  `F(g)(m) = δ_P(m) ^ (-1 / 2) f(m g)`, see `ParabolicSubgroup.IsPreimage.normalizedIndCompIso_inv_app_apply`.
* `ParabolicSubgroup.IsPreimage.normalizedInductionCompEquiv`: the same statement, with the same formulas, for the
  spaces of functions `ParabolicSubgroup.normalizedInduction` instead of the functors.

The formula `δ_Q = δ_P δ_R` is the reason why no character appears in the second statement: the square roots of the two
modulus characters combine to the one of `δ_Q`. Without the normalization the statement is the transitivity
`TauCeti.SmoothRep.parabolicIndCompIso` of induction, from which it is deduced here.

## The pairs `R`, `Q`

There are two sources of pairs `R`, `Q` with `P.IsPreimage R Q`.

* Let `Q ≤ P` be a parabolic subgroup with `M_Q ⊆ M_P` that contains `N_P`. Then one takes `R = P.restrictLevi Q`, the
  intersection of `Q` with `M_P`, see `ParabolicSubgroup.isPreimage_restrictLevi`.
* Let `R` be any parabolic subgroup of the Levi quotient of `P`. Then one takes `Q = P.preimage R`, see
  `ParabolicSubgroup.isPreimage_preimage` in `Functoriality.Group.ParabolicPreimage`.
-/

@[expose] public section

open CategoryTheory TauCeti Topology WithConv
open scoped NNReal TauCeti.PointTopology

universe u v v' w

namespace Functoriality

namespace ParabolicSubgroup.IsPreimage

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
variable {P : ParabolicSubgroup G} {R : ParabolicSubgroup P.levi} {Q : ParabolicSubgroup G} (h : P.IsPreimage R Q)
variable {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [T1Space A] [TotallyDisconnectedSpace A]

/-! ### The modulus characters -/

/-- **The modulus character of the preimage.** If `Q` is the preimage of the parabolic subgroup `R` of the Levi quotient
of `P`, then `δ_Q(q) = δ_P(q) * δ_R(r)` for `q ∈ Q(A)` with image `r ∈ R(A)`. -/
theorem modulus_eq_mul (q : Q.points A) :
    Q.modulus A q = P.modulus A ⟨q, h.points_le A q.2⟩ * R.modulus A (h.projection A q) :=
  haarModulus_eq_mul_of_range_eq_ker (h.isClosedEmbedding_inclusion_unipotentPoints A)
    (h.continuous_unipotentProjection A) (h.isOpenQuotientMap_unipotentProjection A).isOpenMap
    h.range_inclusion_unipotentPoints
    (fun n ↦ Subtype.ext (by simp)) fun x ↦ Subtype.ext <| by
      have hx := h.points_le A (Q.unipotentPoints_le_points A x.2)
      have e : P.toLeviGroup A (⟨q, h.points_le A q.2⟩ * ⟨x, hx⟩ * ⟨q, h.points_le A q.2⟩⁻¹) =
          P.toLeviGroup A ⟨q, h.points_le A q.2⟩ * P.toLeviGroup A ⟨x, hx⟩ *
            (P.toLeviGroup A ⟨q, h.points_le A q.2⟩)⁻¹ := by rw [map_mul, map_mul, map_inv]
      simp only [coe_unipotentProjection_apply, coe_conjUnipotentPoints_apply, coe_projection_apply]
      exact e

/-- The formula `δ_Q = δ_P δ_R` for the positive square roots. -/
theorem sqrtModulus_eq_mul (q : Q.points A) :
    Q.sqrtModulus A q = P.sqrtModulus A ⟨q, h.points_le A q.2⟩ * R.sqrtModulus A (h.projection A q) :=
  Units.ext <| by simp [h.modulus_eq_mul q, Real.sqrt_mul]

variable [(𝓝[{a : A | IsUnit a}] 0).NeBot]

/-- The formula `δ_Q = δ_P δ_R` for the characters of the Levi quotients. The character `δ_P` of `M_P(A)` is restricted
to the Levi quotient `M_R(A)` of `R(A)`, which is isomorphic to `M_Q(A)`. -/
theorem leviModulus_eq_mul (m : Points Q.levi A) :
    Q.leviModulus A m =
      R.leviRestrict (P.leviModulus A) (h.leviMulEquiv A m) * R.leviModulus A (h.leviMulEquiv A m) := by
  obtain ⟨q, rfl⟩ := Q.toLeviGroup_surjective A m
  have h₁ : R.leviRestrict (P.leviModulus A) (R.toLeviGroup A (h.projection A q)) =
      P.leviModulus A (h.projection A q) :=
    R.map_ofLeviGroup_toLeviGroup (χ := (P.leviModulus A).comp (R.points A).subtype)
      ((P.continuous_leviModulus A).comp continuous_subtypeVal) _
  rw [leviMulEquiv_toLeviGroup, leviModulus_toLeviGroup, leviModulus_toLeviGroup, h₁, coe_projection_apply,
    leviModulus_toLeviGroup, h.modulus_eq_mul]

/-- The formula `δ_Q = δ_P δ_R` for the positive square roots on the Levi quotients. -/
theorem leviSqrtModulus_eq_mul (m : Points Q.levi A) :
    Q.leviSqrtModulus A m =
      R.leviRestrict (P.leviSqrtModulus A) (h.leviMulEquiv A m) * R.leviSqrtModulus A (h.leviMulEquiv A m) :=
  Units.ext <| by
    have h₁ : ((R.leviRestrict (P.leviSqrtModulus A) (h.leviMulEquiv A m) : ℂˣ) : ℂ) =
        Real.sqrt (R.leviRestrict (P.leviModulus A) (h.leviMulEquiv A m)) := P.coe_leviSqrtModulus_apply _
    rw [Units.val_mul, h₁, coe_leviSqrtModulus_apply, coe_leviSqrtModulus_apply, h.leviModulus_eq_mul, NNReal.coe_mul,
      Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]

end ParabolicSubgroup.IsPreimage

/-! ### Induction in stages -/

section Twist

variable {R : Type u} [CommRing R] {H : Type v} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
  {K : Type v'} [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K]
  {P : Type*} [Group P] [TopologicalSpace P]

/-- The twists by `χ₁` and `χ₂` and the restriction along `e ∘ ψ`, compared with the restriction along `e`, the twist by
`χ = (χ₁ χ₂) ∘ e` and the restriction along `ψ`. The components are the identity maps. -/
private noncomputable def twistTwistResFunctorIso {φ : P →ₜ* H} (e : K →ₜ* H) (ψ : P →ₜ* K) (hφ : ∀ p, φ p = e (ψ p))
    {χ₁ χ₂ : H →* Rˣ} (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) {χ : K →* Rˣ} (hχ : IsSmoothCharacter χ)
    (h : ∀ x, χ x = χ₁ (e x) * χ₂ (e x)) :
    (SmoothRep.twist.{w} χ₁ h₁ ⋙ SmoothRep.twist χ₂ h₂) ⋙ SmoothRep.resFunctor R φ ≅
      SmoothRep.resFunctor R e ⋙ SmoothRep.twist.{w} χ hχ ⋙ SmoothRep.resFunctor R ψ :=
  NatIso.ofComponents (fun V ↦ SmoothRep.mkIso (LinearEquiv.refl R V.obj.V) fun p ↦ LinearMap.ext fun x ↦ by
      have l₁ := LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply φ
        ((SmoothRep.twist.{w} χ₁ h₁ ⋙ SmoothRep.twist χ₂ h₂).obj V) p) x
      have l₂ := Representation.charTwist_apply_apply χ₂ ((SmoothRep.twist.{w} χ₁ h₁).obj V).obj.ρ (φ p) x
      have l₃ := Representation.charTwist_apply_apply χ₁ V.obj.ρ (φ p) x
      have r₁ := LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply ψ
        ((SmoothRep.resFunctor R e ⋙ SmoothRep.twist.{w} χ hχ).obj V) p) x
      have r₂ := Representation.charTwist_apply_apply χ ((SmoothRep.resFunctor R e).obj V).obj.ρ (ψ p) x
      have r₃ := LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply e V (ψ p)) x
      have key : χ₂ (φ p) • χ₁ (φ p) • V.obj.ρ (φ p) x = χ (ψ p) • V.obj.ρ (e (ψ p)) x := by
        rw [h, hφ, smul_smul, mul_comm]
      exact ((l₁.trans l₂).trans (congrArg (χ₂ (φ p) • ·) l₃)).trans
        (key.trans ((r₁.trans r₂).trans (congrArg (χ (ψ p) • ·) r₃)).symm)) fun {V W} f ↦ by
    ext x
    have l₁ := congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv χ₂
      ((SmoothRep.twist.{w} χ₁ h₁).map f).hom.hom) x
    have l₂ := congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv χ₁ f.hom.hom) x
    have r₁ := congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv χ
      ((SmoothRep.resFunctor R e).map f).hom.hom) x
    exact (l₁.trans l₂).trans r₁.symm

/-- A morphism `f` acts on the induced representations by `x ↦ f ∘ x`. -/
private theorem parabolicInd_map_apply {H : Type v} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]
    {P : Subgroup H} {M : Type v'} [Group M] [TopologicalSpace M]
    (φ : P →ₜ* M) {X Y : SmoothRep.{max v w} R M} (f : X ⟶ Y)
    (x : ((SmoothRep.parabolicInd.{u, v, v', w} R P φ).obj X).obj) (g : H) :
    (((SmoothRep.parabolicInd.{u, v, v', w} R P φ).map f).hom.hom x).val.val g = f.hom.hom (x.val.val g) :=
  SmoothRep.indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((SmoothRep.resFunctor R φ).map f) x g

end Twist

namespace ParabolicSubgroup.IsPreimage

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
variable {P : ParabolicSubgroup G} {R : ParabolicSubgroup P.levi} {Q : ParabolicSubgroup G} (h : P.IsPreimage R Q)

variable (A : Type) [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [T1Space A] [TotallyDisconnectedSpace A] [(𝓝[{a : A | IsUnit a}] 0).NeBot]

/-- The projection `Q(A) → R(A)` as a continuous homomorphism. -/
private noncomputable def continuousProjection : Q.points A →ₜ* R.points A :=
  ⟨h.projection A, h.continuous_projection A⟩

variable (P R) in
/-- The twist by `δ_P ^ (1 / 2) δ_R ^ (1 / 2)` on the Levi quotient of `R`. -/
private noncomputable abbrev twistTwist : SmoothRep.{w} ℂ (Points R.levi A) ⥤ SmoothRep.{w} ℂ (Points R.levi A) :=
  SmoothRep.twist.{w} (R.leviRestrict (P.leviSqrtModulus A))
      (R.isSmoothCharacter_leviRestrict (P.isSmoothCharacter_leviSqrtModulus A)) ⋙
    SmoothRep.twist (R.leviSqrtModulus A) (R.isSmoothCharacter_leviSqrtModulus A)

variable (P R) in
/-- The first step: move the twist by `δ_P ^ (1 / 2)` through the induction from `R`. -/
private noncomputable def compIso₁ : R.normalizedInd A ⋙ P.normalizedInd A ≅ twistTwist P R A ⋙
    SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (R.points A) (R.continuousToLeviGroup A) ⋙
      SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A) :=
  Functor.isoWhiskerRight (R.twistNormalizedIndIso (P.isSmoothCharacter_leviSqrtModulus A)).symm
    (SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A))

/-- The second step: unnormalized induction in stages. -/
private noncomputable def compIso₂ :
    SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (R.points A) (R.continuousToLeviGroup A) ⋙
      SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A) ≅
    SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (Q.points A) ((R.continuousToLeviGroup A).comp (h.continuousProjection A)) :=
  SmoothRep.parabolicIndCompIso.{0, 0, 0, w} ℂ (h.points_le A) (P.continuousToLeviGroup A)
    (P.isOpenQuotientMap_toLeviGroup A).isQuotientMap (h.continuousProjection A) (fun _ ↦ rfl)
    (fun p hp ↦ h.mem_points_iff.2 ⟨p.2, hp⟩) (R.continuousToLeviGroup A)

/-- The third step: compare the twists and the projections to the Levi quotients. -/
private noncomputable def compIso₃ : twistTwist P R A ⋙
    SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (Q.points A) ((R.continuousToLeviGroup A).comp (h.continuousProjection A)) ≅
      SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom ⋙ Q.normalizedInd A :=
  Functor.isoWhiskerRight
    (twistTwistResFunctorIso (h.leviEquiv A).toContinuousMonoidHom (Q.continuousToLeviGroup A)
      (fun q ↦ (h.leviMulEquiv_toLeviGroup q).symm) _ _ (Q.isSmoothCharacter_leviSqrtModulus A)
      h.leviSqrtModulus_eq_mul)
    (SmoothRep.indFunctor.{0, 0, w} ℂ (Q.points A))

/-- **Normalized parabolic induction in stages.** Let `R` be a parabolic subgroup of the Levi quotient of `P`, and let
`Q` be its preimage in `G`. Normalized induction from the Levi quotient of `R` through `R`, followed by normalized
induction through `P`, is normalized induction through `Q`, where the Levi quotients of `Q` and `R` are identified by
`leviEquiv`. The isomorphism maps `F` to the function `g ↦ F(g)(1)`. -/
@[no_expose]
noncomputable def normalizedIndCompIso :
    R.normalizedInd A ⋙ P.normalizedInd A ≅
      SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom ⋙ Q.normalizedInd A :=
  compIso₁ P R A ≪≫ Functor.isoWhiskerLeft (twistTwist P R A) (h.compIso₂ A) ≪≫ h.compIso₃ A

variable {A}

/-- At `1` the isomorphism `twistNormalizedIndIso` does not change the value of a function. -/
private theorem twistNormalizedIndIso_inv_app_apply_one {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (X : SmoothRep.{w} ℂ (Points P.levi A))
    (f : ((SmoothRep.twist.{w} χ hχ).obj ((P.normalizedInd A).obj X)).obj) :
    (((P.twistNormalizedIndIso hχ).inv.app X).hom.hom f).val.val 1 = f.val.val 1 := by
  refine (P.twistNormalizedIndIso_inv_app_apply hχ X f 1).trans ?_
  rw [map_one, one_smul]

/-- The first step does not change the values at `1`. -/
private theorem compIso₁_hom_app_apply (X : SmoothRep.{w} ℂ (Points R.levi A))
    (F : ((P.normalizedInd A).obj ((R.normalizedInd A).obj X)).obj) (g : Points G A) :
    ((((compIso₁ P R A).hom.app X).hom.hom F).val.val g).val.val 1 = (F.val.val g).val.val 1 := by
  have hχ := P.isSmoothCharacter_leviSqrtModulus A
  -- the value of `F` at `g`, as a vector of the twist by `δ_P ^ (1 / 2)`
  let v : ((SmoothRep.twist.{w} (P.leviSqrtModulus A) hχ).obj ((R.normalizedInd A).obj X)).obj := F.val.val g
  have h₁ : (((compIso₁ P R A).hom.app X).hom.hom F).val.val g =
      ((R.twistNormalizedIndIso hχ).inv.app X).hom.hom v :=
    parabolicInd_map_apply (P.continuousToLeviGroup A) ((R.twistNormalizedIndIso hχ).inv.app X) F g
  exact (congrArg (fun f ↦ f.val.val 1) h₁).trans (twistNormalizedIndIso_inv_app_apply_one hχ X v)

omit [LocallyCompactSpace A] [T1Space A] [TotallyDisconnectedSpace A] [(𝓝[{a : A | IsUnit a}] 0).NeBot] in
/-- The second step maps `F` to the function `g ↦ F(g)(1)`. -/
private theorem compIso₂_hom_app_apply (Y : SmoothRep.{w} ℂ (Points R.levi A))
    (F : ((SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (R.points A) (R.continuousToLeviGroup A) ⋙
      SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A)).obj Y).obj) (g : Points G A) :
    (((h.compIso₂ A).hom.app Y).hom.hom F).val.val g = (F.val.val g).val.val 1 :=
  SmoothRep.parabolicIndCompIso_hom_app_hom_hom_apply_val_val.{0, 0, 0, w} ℂ (h.points_le A)
    (P.continuousToLeviGroup A) (P.isOpenQuotientMap_toLeviGroup A).isQuotientMap (h.continuousProjection A)
    (fun _ ↦ rfl) (fun p hp ↦ h.mem_points_iff.2 ⟨p.2, hp⟩) (R.continuousToLeviGroup A) Y F g

/-- The third step does not change the values. -/
private theorem compIso₃_hom_app_apply (X : SmoothRep.{w} ℂ (Points R.levi A))
    (f : ((twistTwist P R A ⋙ SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (Q.points A)
      ((R.continuousToLeviGroup A).comp (h.continuousProjection A))).obj X).obj) (g : Points G A) :
    (((h.compIso₃ A).hom.app X).hom.hom f).val.val g = f.val.val g :=
  SmoothRep.indFunctor_map_hom_hom_apply_val_val.{0, 0, w} _ f g

/-- The isomorphism of induction in stages maps `F` to the function `g ↦ F(g)(1)`. -/
theorem normalizedIndCompIso_hom_app_apply (X : SmoothRep.{w} ℂ (Points R.levi A))
    (F : ((P.normalizedInd A).obj ((R.normalizedInd A).obj X)).obj) (g : Points G A) :
    (((h.normalizedIndCompIso A).hom.app X).hom.hom F).val.val g = (F.val.val g).val.val 1 := by
  let Y := (twistTwist P R A).obj X
  let F₁ : ((SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (R.points A) (R.continuousToLeviGroup A) ⋙
      SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A)).obj Y).obj :=
    ((compIso₁ P R A).hom.app X).hom.hom F
  let F₂ : ((twistTwist P R A ⋙ SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (Q.points A)
      ((R.continuousToLeviGroup A).comp (h.continuousProjection A))).obj X).obj :=
    ((h.compIso₂ A).hom.app Y).hom.hom F₁
  have h₀ : ((h.normalizedIndCompIso A).hom.app X).hom.hom F = ((h.compIso₃ A).hom.app X).hom.hom F₂ := rfl
  rw [h₀]
  exact (h.compIso₃_hom_app_apply X F₂ g).trans <|
    (h.compIso₂_hom_app_apply Y F₁ g).trans (compIso₁_hom_app_apply X F g)

/-- The inverse of the isomorphism of induction in stages maps `f` to the function `F` on `G(A)` with values in
functions on `M(A)` that is given by `F(g)(m) = δ_P(m) ^ (-1 / 2) f(m g)`. Here `M` is the Levi quotient of `P`, and
`M(A)` is a subgroup of `G(A)` by the section `ofLeviGroup`. -/
theorem normalizedIndCompIso_inv_app_apply (X : SmoothRep.{w} ℂ (Points R.levi A))
    (f : ((SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom ⋙ Q.normalizedInd A).obj X).obj)
    (g : Points G A) (m : Points P.levi A) :
    ((((h.normalizedIndCompIso A).inv.app X).hom.hom f).val.val g).val.val m =
      (Real.sqrt (P.leviModulus A m) : ℂ)⁻¹ • f.val.val (P.ofLeviGroup A m * g) := by
  let F : ((P.normalizedInd A).obj ((R.normalizedInd A).obj X)).obj :=
    ((h.normalizedIndCompIso A).inv.app X).hom.hom f
  let v : ((R.normalizedInd A).obj X).obj := F.val.val g
  have hF : ((h.normalizedIndCompIso A).hom.app X).hom.hom F = f :=
    congrArg (fun φ ↦ φ.hom.hom f) ((h.normalizedIndCompIso A).inv_hom_id_app X)
  -- `f(m g) = F(m g)(1)` and `F(m g) = δ_P(m) ^ (1 / 2) • ρ(m) F(g)`, where `ρ` is right translation
  have h₁ := h.normalizedIndCompIso_hom_app_apply X F (P.ofLeviGroup A m * g)
  have h₂ := normalizedInd_obj_apply_mul ((R.normalizedInd A).obj X) F (P.ofLeviGroup A m) g
  have h₃ (c : ℂ) (y : ((R.normalizedInd A).obj X).obj) : (c • y).val.val 1 = c • y.val.val 1 := rfl
  have h₄ : (((R.normalizedInd A).obj X).obj.ρ m v).val.val 1 = v.val.val m := congrArg v.val.val (one_mul m)
  rw [hF] at h₁
  rw [toLeviGroup_ofLeviGroup] at h₂
  have h₅ : f.val.val (P.ofLeviGroup A m * g) = (Real.sqrt (P.leviModulus A m) : ℂ) • v.val.val m :=
    h₁.trans <| (congrArg (fun y ↦ y.val.val 1) h₂).trans <| (h₃ _ _).trans (congrArg _ h₄)
  have h₀ : (Real.sqrt (P.leviModulus A m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (P.modulus_pos _))
  exact (eq_inv_smul_iff₀ h₀).2 h₅.symm

/-! ### Induction in stages for the spaces of functions -/

section Functions

variable {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (Points R.levi A) V) [σ.IsSmooth]

/-- **Induction in stages for the spaces of functions `normalizedInduction`.** Let `σ` be a smooth representation of the
Levi quotient of `R`. The induction of `σ` through `R`, followed by the induction through `P`, is the induction of `σ`
through `Q`, where the Levi quotients of `Q` and `R` are identified by `leviEquiv`. The equivalence maps `F` to the
function `g ↦ F(g)(1)`. -/
@[no_expose]
noncomputable def normalizedInductionCompEquiv :
    (P.normalizedInduction (R.normalizedInduction σ).toRepresentation).toRepresentation.Equiv
      (Q.normalizedInduction (σ.comp (h.leviEquiv A).toMulEquiv.toMonoidHom)).toRepresentation :=
  let X := SmoothRep.of σ
  (P.normalizedInductionCongr (R.normalizedIndEquiv A X).symm).trans <|
    (P.normalizedIndEquiv A ((R.normalizedInd A).obj X)).symm.trans <|
      (Representation.equivOfIso ((SmoothRep.ι ℂ (Points G A)).mapIso ((h.normalizedIndCompIso A).app X))).trans <|
        Q.normalizedIndEquiv A ((SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom).obj X)

/-- The equivalence of induction in stages maps `F` to the function `g ↦ F(g)(1)`. -/
theorem normalizedInductionCompEquiv_apply
    (F : P.normalizedInduction (R.normalizedInduction σ).toRepresentation) (g : Points G A) :
    (h.normalizedInductionCompEquiv σ F).val g = (F.val g).val 1 := by
  let X := SmoothRep.of σ
  let F₁ := (P.normalizedIndEquiv A ((R.normalizedInd A).obj X)).symm
    (P.normalizedInductionCongr (R.normalizedIndEquiv A X).symm F)
  have h₁ : F₁.val.val g = (R.normalizedIndEquiv A X).symm (F.val g) :=
    congrFun (coe_normalizedIndEquiv_symm_apply _ _) g
  refine (congrFun (coe_normalizedIndEquiv_apply _ _) g).trans ((h.normalizedIndCompIso_hom_app_apply X F₁ g).trans ?_)
  rw [h₁, coe_normalizedIndEquiv_symm_apply]

/-- The inverse of the equivalence of induction in stages maps `f` to the function `F` that is given by
`F(g)(m) = δ_P(m) ^ (-1 / 2) f(m g)`, where `m` is an element of the Levi quotient `M(A)` of `P`. -/
theorem normalizedInductionCompEquiv_symm_apply
    (f : Q.normalizedInduction (σ.comp (h.leviEquiv A).toMulEquiv.toMonoidHom)) (g : Points G A)
    (m : Points P.levi A) : (((h.normalizedInductionCompEquiv σ).symm f).val g).val m =
      (Real.sqrt (P.leviModulus A m) : ℂ)⁻¹ • f.val (P.ofLeviGroup A m * g) := by
  let X := SmoothRep.of σ
  let f₁ : ((SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom ⋙ Q.normalizedInd A).obj X).obj :=
    (Q.normalizedIndEquiv A ((SmoothRep.resFunctor.{w} ℂ (h.leviEquiv A).toContinuousMonoidHom).obj X)).symm f
  let F₁ : ((P.normalizedInd A).obj ((R.normalizedInd A).obj X)).obj :=
    ((h.normalizedIndCompIso A).inv.app X).hom.hom f₁
  let v : ((R.normalizedInd A).obj X).obj := F₁.val.val g
  have h₁ : ((h.normalizedInductionCompEquiv σ).symm f).val g = R.normalizedIndEquiv A X v :=
    congrArg (R.normalizedIndEquiv A X) (congrFun (coe_normalizedIndEquiv_apply _ F₁) g)
  have h₂ : f₁.val.val = f.val := coe_normalizedIndEquiv_symm_apply _ _
  have h₃ : (R.normalizedIndEquiv A X v).val m = v.val.val m := congrFun (coe_normalizedIndEquiv_apply _ _) m
  have h₄ := h.normalizedIndCompIso_inv_app_apply X f₁ g m
  rw [h₂] at h₄
  exact (congrArg (fun y ↦ y.val m) h₁).trans (h₃.trans h₄)

end Functions

end ParabolicSubgroup.IsPreimage

end Functoriality
