/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.Satake
import Functoriality.Local.ParabolicInduction
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Subrepresentation.Comap

/-!
# Principal series for conjugate Borel subgroups

Let `G` be an affine algebraic group over a global function field `F` and `v` a place. In the definition of
`IsSatakeParameter` a representation of `G(F_v)` is a constituent of a principal series for some Borel subgroup of `G`
over `F_v`. This file compares the principal series for a closed subgroup `B` and for its conjugate `h B h⁻¹` by an
element `h` of `G(F_v)`. So if all Borel subgroups over `F_v` are conjugate, the one in the definition can be
prescribed.

* `IsConstituentOfPrincipalSeries χ σ` says that `σ` is a constituent of the principal series of a character `χ` of
  `B(F_v)`: a quotient of a subrepresentation of `principalSeries B χ`. This is the condition in the definition of
  `IsSatakeParameter`.
* `closedSubgroupPointsConjugate B h` is the isomorphism `b ↦ h b h⁻¹` from `B(F_v)` to the points of `h B h⁻¹`.
* `principalSeriesConjugateEquiv B h χ`: for a character `χ` of the points of `h B h⁻¹`, the principal series of the
  character `b ↦ χ(h b h⁻¹)` of `B(F_v)` is isomorphic to the one of `χ`, by a translation of functions from the left.
  So the two have the same constituents (`isConstituentOfPrincipalSeries_conjugate_iff`).
* `LocalCocharacter.IsDominant.conjugate` and `LocalCocharacter.IsConjugateTo.conjugate`: if a cocharacter `λ` is
  dominant for `B`, then `h λ h⁻¹` is dominant for `h B h⁻¹`, and it is conjugate to the same cocharacters as `λ`.
* `IsSatakeParameter.exists_principalSeries_of_forall_conjugate`: if all Borel subgroups of `G` over `F_v` are conjugate
  to `B`, then the condition in the definition of `IsSatakeParameter` holds for `B` itself.

The file does not prove that the Borel subgroups are conjugate. For `GL_n` this is
`exists_eq_conjugate_generalLinearBorel` in `Functoriality.Examples.GeneralLinearBorelConjugacy`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}

section Constituents

variable [IsGlobalFunctionField k F] {B : HopfIdeal v.Completion (localGroup G v).obj}
  {χ : closedSubgroupPoints G v B →* ℂˣ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (Points G v.Completion) W}

/-- The representation `σ` of `G(F_v)` is a **constituent of the principal series** of the character `χ` of `B(F_v)`: it
is a quotient of a subrepresentation of the normalized induction `principalSeries B χ`. -/
def IsConstituentOfPrincipalSeries (χ : closedSubgroupPoints G v B →* ℂˣ)
    (σ : Representation ℂ (Points G v.Completion) W) : Prop :=
  ∃ S : Subrepresentation (principalSeries B χ).toRepresentation,
    ∃ f : S.toRepresentation.IntertwiningMap σ, Function.Surjective f

/-- A representation with an injective homomorphism to a principal series is a constituent. -/
theorem IsConstituentOfPrincipalSeries.of_injective (f : σ.IntertwiningMap (principalSeries B χ).toRepresentation)
    (hf : Function.Injective f) : IsConstituentOfPrincipalSeries χ σ :=
  ⟨f.range, (f.equivOfRange hf rfl).symm.toIntertwiningMap, (f.equivOfRange hf rfl).symm.surjective⟩

/-- The constituents of a principal series are smooth representations. -/
theorem IsConstituentOfPrincipalSeries.isSmooth (hσ : IsConstituentOfPrincipalSeries χ σ) : σ.IsSmooth := by
  obtain ⟨S, f, hf⟩ := hσ
  have := isSmooth_principalSeries B χ
  exact .of_surjective f hf

/-- Isomorphic principal series have the same constituents. -/
private theorem IsConstituentOfPrincipalSeries.of_equiv {B' : HopfIdeal v.Completion (localGroup G v).obj}
    {χ' : closedSubgroupPoints G v B' →* ℂˣ}
    (e : (principalSeries B' χ').toRepresentation.Equiv (principalSeries B χ).toRepresentation)
    (hσ : IsConstituentOfPrincipalSeries χ σ) : IsConstituentOfPrincipalSeries χ' σ := by
  obtain ⟨S, f, hf⟩ := hσ
  let e' := e.ofSubrepresentations (S.comap e.toIntertwiningMap) S (by
    rw [Subrepresentation.toSubmodule_comap]
    exact Submodule.map_comap_eq_of_surjective e.surjective S.toSubmodule)
  exact ⟨_, f.comp e'.toIntertwiningMap, hf.comp e'.surjective⟩

end Constituents

section Conjugate

variable (B : HopfIdeal v.Completion (localGroup G v).obj) (h : Points G v.Completion)

/-- The points of the conjugate `h B h⁻¹` of a closed subgroup `B` of `G` over `F_v` are the elements of
`h B(F_v) h⁻¹`. -/
theorem mem_closedSubgroupPoints_conjugate_iff {x : Points G v.Completion} :
    x ∈ closedSubgroupPoints G v (B.conjugate (localPointsEquiv G v h)) ↔ h⁻¹ * x * h ∈ closedSubgroupPoints G v B := by
  refine Iff.trans ?_ (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff B (localPointsEquiv G v h)
    (localPointsEquiv G v (h⁻¹ * x * h)))
  rw [← map_inv, ← map_mul, ← map_mul, show h * (h⁻¹ * x * h) * h⁻¹ = x by group]
  rfl

/-- Conjugation by `h` as an isomorphism from `B(F_v)` to the group of points of `h B h⁻¹`. -/
noncomputable def closedSubgroupPointsConjugate :
    closedSubgroupPoints G v B ≃ₜ* closedSubgroupPoints G v (B.conjugate (localPointsEquiv G v h)) where
  toFun b := ⟨h * b.1 * h⁻¹, by exact (mem_closedSubgroupPoints_conjugate_iff B h).mpr (by simp [mul_assoc])⟩
  invFun b := ⟨h⁻¹ * b.1 * h, by exact (mem_closedSubgroupPoints_conjugate_iff B h).mp b.2⟩
  left_inv b := Subtype.ext (by simp [mul_assoc])
  right_inv b := Subtype.ext (by simp [mul_assoc])
  map_mul' b c := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  continuous_invFun := by exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _

/-- The isomorphism `closedSubgroupPointsConjugate B h` maps `b` to `h b h⁻¹`. -/
@[simp]
theorem coe_closedSubgroupPointsConjugate (b : closedSubgroupPoints G v B) :
    (closedSubgroupPointsConjugate B h b : Points G v.Completion) = h * b.1 * h⁻¹ :=
  rfl

/-! ### Cocharacters -/

/-- The value of the cocharacter `h λ h⁻¹` at `c` is `h λ(c) h⁻¹`. -/
theorem LocalCocharacter.eval_conjCocharacter (l : LocalCocharacter G v) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) :
    LocalCocharacter.eval (l.conjCocharacter (localPointsEquiv G v h)) Ω c =
      AlgHom.mapValue (IsScalarTower.toAlgHom F v.Completion Ω) h * l.eval Ω c *
        (AlgHom.mapValue (IsScalarTower.toAlgHom F v.Completion Ω) h)⁻¹ := by
  let e := AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj) (R := Ω)
  have hh : e.symm (AlgHom.mapValue (Algebra.ofId v.Completion Ω) (localPointsEquiv G v h)) =
      AlgHom.mapValue (IsScalarTower.toAlgHom F v.Completion Ω) h := by
    refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ (AlgHom.baseChangePointsMulEquiv_symm_apply _ _).trans ?_)
    simp [localPointsEquiv, AlgHom.mapValue_apply]
  rw [← hh]
  exact (congrArg e.symm (BialgHom.pointsHom_conjCocharacter l _ c)).trans (by rw [map_mul, map_mul, map_inv]; rfl)

variable {B} in
/-- If the cocharacter `λ` is dominant for `B`, then `h λ h⁻¹` is dominant for `h B h⁻¹`. -/
theorem LocalCocharacter.IsDominant.conjugate {l : LocalCocharacter G v} (hl : l.IsDominant B) :
    LocalCocharacter.IsDominant (l.conjCocharacter (localPointsEquiv G v h))
      (B.conjugate (localPointsEquiv G v h)) where
  apply_eq_zero b hb := (l.conjCocharacter_apply _ b).trans (hl.apply_eq_zero _ (HopfIdeal.mem_conjugate.mp hb))
  parabolic_le := by
    rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]
    exact HopfIdeal.conjugate_mono _ hl.parabolic_le

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y}

/-- The cocharacters `λ` and `h λ h⁻¹` are conjugate to the same cocharacters of the torus of `D`. -/
theorem LocalCocharacter.IsConjugateTo.conjugate {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y}
    (hl : l.IsConjugateTo D i y) :
    LocalCocharacter.IsConjugateTo D (l.conjCocharacter (localPointsEquiv G v h)) i y := by
  obtain ⟨g, hg⟩ := hl
  refine ⟨g * (AlgHom.mapValue (IsScalarTower.toAlgHom F v.Completion (AlgebraicClosure v.Completion)) h)⁻¹,
    fun c ↦ ?_⟩
  rw [LocalCocharacter.eval_conjCocharacter]
  simpa [mul_assoc] using hg c

/-! ### Principal series -/

/-- Translation from the left preserves the smooth functions. -/
private theorem translate_mem_smoothVectors {f : Points G v.Completion → ℂ}
    (hf : f ∈ (rightTranslation (Points G v.Completion)).smoothVectors) :
    (fun g ↦ f (h * g)) ∈ (rightTranslation (Points G v.Completion)).smoothVectors := by
  obtain ⟨U, hU⟩ := Representation.mem_smoothVectors_iff_exists_openSubgroup.mp hf
  refine Representation.mem_smoothVectors_iff_exists_openSubgroup.mpr ⟨U, fun u hu ↦
    Representation.mem_stabilizer.mpr (funext fun g ↦ ?_)⟩
  rw [rightTranslation_apply, ← mul_assoc]
  exact congrFun (Representation.mem_stabilizer.mp (hU hu)) (h * g)

variable [IsGlobalFunctionField k F]

variable {B h} in
/-- A function `f` belongs to the principal series for the subgroup `h B h⁻¹` exactly if its translate `g ↦ f (h * g)`
belongs to the one for `B`. -/
theorem translate_mem_principalSeries_iff
    {χ : closedSubgroupPoints G v (B.conjugate (localPointsEquiv G v h)) →* ℂˣ} {f : Points G v.Completion → ℂ} :
    (fun g ↦ f (h * g)) ∈ principalSeries B (χ.comp (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom) ↔
      f ∈ principalSeries (B.conjugate (localPointsEquiv G v h)) χ := by
  have hδ (b : closedSubgroupPoints G v B) :
      MeasureTheory.Measure.modularCharacter (closedSubgroupPointsConjugate B h b) =
        MeasureTheory.Measure.modularCharacter b :=
    (closedSubgroupPointsConjugate B h).modularCharacter_apply b
  constructor
  · rintro ⟨hf, hfB⟩
    refine ⟨?_, fun b g ↦ ?_⟩
    · simpa using translate_mem_smoothVectors h⁻¹ hf
    · obtain ⟨b, rfl⟩ := (closedSubgroupPointsConjugate B h).surjective b
      have hb := hfB b (h⁻¹ * g)
      rw [hδ, coe_closedSubgroupPointsConjugate]
      simpa [mul_assoc] using hb
  · rintro ⟨hf, hfB⟩
    refine ⟨translate_mem_smoothVectors h hf, fun b g ↦ ?_⟩
    have hb := hfB (closedSubgroupPointsConjugate B h b) (h * g)
    rw [hδ, coe_closedSubgroupPointsConjugate] at hb
    simpa [mul_assoc] using hb

variable (χ : closedSubgroupPoints G v (B.conjugate (localPointsEquiv G v h)) →* ℂˣ)

/-- **The principal series for conjugate subgroups are isomorphic**: the translation `f ↦ (g ↦ f (h⁻¹ * g))` is an
isomorphism from the principal series of the character `b ↦ χ(h b h⁻¹)` of `B(F_v)` to the principal series of the
character `χ` of the points of `h B h⁻¹`. -/
noncomputable def principalSeriesConjugateEquiv :
    (principalSeries B (χ.comp (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom)).toRepresentation.Equiv
      (principalSeries (B.conjugate (localPointsEquiv G v h)) χ).toRepresentation :=
  .mk
    { toFun := fun f ↦ ⟨fun g ↦ f.1 (h⁻¹ * g), translate_mem_principalSeries_iff.mp (by simpa using f.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun g ↦ f.1 (h * g), translate_mem_principalSeries_iff.mpr f.2⟩
      left_inv := fun f ↦ Subtype.ext (by simp)
      right_inv := fun f ↦ Subtype.ext (by simp) }
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ congrArg f.1 (mul_assoc h⁻¹ x g))

/-- The isomorphism `principalSeriesConjugateEquiv` maps `f` to the function `g ↦ f (h⁻¹ * g)`. -/
theorem coe_principalSeriesConjugateEquiv_apply
    (f : (principalSeries B (χ.comp (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom)).toSubmodule) :
    (principalSeriesConjugateEquiv B h χ f : Points G v.Completion → ℂ) = fun g ↦ f.1 (h⁻¹ * g) :=
  rfl

variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points G v.Completion) W}

variable {B h χ} in
/-- The principal series of the character `b ↦ χ(h b h⁻¹)` of `B(F_v)` has the same constituents as the principal series
of the character `χ` of the points of `h B h⁻¹`. -/
theorem isConstituentOfPrincipalSeries_conjugate_iff :
    IsConstituentOfPrincipalSeries (χ.comp (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom) σ ↔
      IsConstituentOfPrincipalSeries χ σ :=
  ⟨.of_equiv (principalSeriesConjugateEquiv B h χ).symm, .of_equiv (principalSeriesConjugateEquiv B h χ)⟩

/-! ### Satake parameters -/

/-- **The Borel subgroup in the definition of Satake parameters** can be prescribed, if all Borel subgroups of `G` over
`F_v` are conjugate by elements of `G(F_v)`. -/
theorem IsSatakeParameter.exists_principalSeries_of_forall_conjugate {Gd : DualGroup D} {Φ : GeometricFrobenius v}
    {x : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x)
    (hB : ∀ B' : HopfIdeal v.Completion (localGroup G v).obj, B'.IsBorelOver v.Completion (localGroup G v).obj →
      ∃ h : Points G v.Completion, B' = B.conjugate (localPointsEquiv G v h)) :
    ∃ (χ : closedSubgroupPoints G v B →* ℂˣ) (τ : Multiplicative Y →* ℂˣ), IsUnramifiedCharacter χ ∧
      IsConstituentOfPrincipalSeries χ σ ∧
      (∃ g : Gd.Points, x = inl g * (inl (Gd.torusPoint τ) * inr Φ.element) * (inl g)⁻¹) ∧
      ∀ (l : LocalCocharacter G v) (y : Y), l.IsDominant B → IsDominantCoweight D y →
        l.IsConjugateTo D Φ.embedding y →
          ∀ (ϖ : v.Completionˣ) (b : closedSubgroupPoints G v B), v.completionPlace.ord (ϖ : v.Completion) = 1 →
            (b : Points G v.Completion) = l.eval v.Completion ϖ → χ b = τ (Multiplicative.ofAdd y) := by
  obtain ⟨-, B', χ, τ, hB', hχ, hσ, hx, hτ⟩ := hx
  obtain ⟨h, rfl⟩ := hB B' hB'
  refine ⟨χ.comp (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom, τ, fun K hK b hb ↦ ?_,
    isConstituentOfPrincipalSeries_conjugate_iff.mpr hσ, hx, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
  · exact hχ (K.map (closedSubgroupPointsConjugate B h).toMulEquiv.toMonoidHom)
      (hK.image (closedSubgroupPointsConjugate B h).continuous) _ ⟨b, hb, rfl⟩
  · refine hτ _ y (hl.conjugate h) hy (hly.conjugate h) ϖ (closedSubgroupPointsConjugate B h b) hϖ ?_
    have hh : AlgHom.mapValue (IsScalarTower.toAlgHom F v.Completion v.Completion) h = h :=
      WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [AlgHom.mapValue_apply])
    rw [LocalCocharacter.eval_conjCocharacter, coe_closedSubgroupPointsConjugate, hb, hh]

end Conjugate

end Functoriality
