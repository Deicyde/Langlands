/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.TorusParameter
public import Functoriality.Group.CocharacterModulus
public import Functoriality.Local.SatakeTwist
public import Functoriality.Local.UnramifiedCharacter
import Functoriality.Lemmas.CompactInductionFunctional
import Functoriality.Local.ChangeOfBorel
import Functoriality.Local.CocharacterWeights
import Functoriality.Local.ParabolicInduction
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Torus
import Functoriality.Local.SatakeExistence.Main
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The Satake parameter of the trivial representation

Let `G` be a connected reductive group over a global function field `F`, and let `v` be a place at which `G(F_v)` has a
hyperspecial subgroup. The trivial representation of `G(F_v)` has nonzero vectors that are fixed by this subgroup. This
file proves that `2ρ(q_v ^ (1/2)) ⋊ Φ` is a Satake parameter of the trivial representation, and that
`2ρ(q_v ^ (-1/2)) ⋊ Φ` is one as well. Here `2ρ` is the sum of the positive roots of `G`, which is a cocharacter of the
dual torus (`sumPositiveRoots`), `q_v` is the number of elements of the residue field at `v`, and `Φ` is a geometric
Frobenius element. The square root of `q_v` is the element `sqrtResidueCard v` of `ℂˣ`. The uniqueness of Satake
parameters up to conjugation is a separate statement (`IsSatakeParameter.exists_conj`). This file neither proves it nor
uses it.

* `isSatakeParameter_trivial` is the main theorem. Its only hypothesis on `G` is that `G(F_v)` has a hyperspecial
  subgroup. A Borel subgroup over `F_v` then exists (`IsHyperspecial.exists_isBorelOver`), so it need not be given.
* `IsUnramifiedWithParameter.isSatakeParameter_ofLinearCharacter` is the same for the other one-dimensional
  representations of `G(F_v)`: an unramified character with the central parameter `τ` has the Satake parameters
  `τ 2ρ(q_v ^ (1/2)) ⋊ Φ` and `τ 2ρ(q_v ^ (-1/2)) ⋊ Φ`.

## The proof

Let `B` be a Borel subgroup of `G` over `F_v`, and `δ` the modular character of `B(F_v)`. It is the absolute value of
the determinant of the adjoint action on the Lie algebra of the unipotent radical of `B`. The functions `f` in the
normalized principal series of a character `χ` of `B(F_v)` satisfy `f(b g) = δ(b) ^ (1/2) χ(b) f(g)`. We use two
characters `χ` for which the trivial representation is a constituent of the principal series.

* For `χ = δ ^ (-1/2)` the constant functions satisfy the condition. So the trivial representation is a
  subrepresentation of this principal series.
* For `χ = δ ^ (1/2) / δ_G`, where `δ_G` is the modular character of `G(F_v)`, the functions satisfy
  `f(b g) = δ(b) / δ_G(b) * f(g)`. The integral over the quotient of `G(F_v)` by `B(F_v)` is an invariant functional on
  these functions, see `Functoriality.Lemmas.CompactInductionFunctional`. So the trivial representation is a quotient.
  (The group `G(F_v)` is unimodular, but the proof needs this only for the values of cocharacters.)

It remains to compute the two characters. Let `λ` be a cocharacter of `G` over `F_v` that is dominant for `B`, and let
`y ∈ Y` be the dominant cocharacter that is conjugate to `λ` over the algebraic closure. Then `λ` acts on the
determinant of the Lie algebra of the unipotent radical with the weight `⟨2ρ, y⟩`, because the root spaces have the
dimension one (`Functoriality.Group.RootMultiplicity`). A uniformizer `ϖ` has the absolute value `q_v⁻¹`, so
`δ(λ(ϖ)) = q_v ^ (-⟨2ρ, y⟩)` (`modularCharacter_eval_of_isDominant`). On the whole Lie algebra the weights `n` and `-n`
of `λ` have the same multiplicity, so `δ_G(λ(ϖ)) = 1` (`LocalCocharacter.IsConjugateTo.modularCharacter_eval`). So the
value of `χ` at `λ(ϖ)` is `q_v ^ (⟨2ρ, y⟩ / 2)` in the first case and `q_v ^ (-⟨2ρ, y⟩ / 2)` in the second case. This is
the value at `y` of the point `2ρ(q_v ^ (1/2))` or `2ρ(q_v ^ (-1/2))` of the dual torus.

## The two signs

That both signs occur is no contradiction. The elements `2ρ(q_v ^ (1/2)) ⋊ Φ` and `2ρ(q_v ^ (-1/2)) ⋊ Φ` are conjugate
under the dual group, by a point that is fixed by the Galois group and maps `2ρ` to `-2ρ`. This is proved in
`Functoriality.Dual.SumPositiveRoots`, see `DualGroup.exists_conj_inl_torusPoint_sumPositiveRoots`. So each of the two
cases follows from the other one. We prove both of them directly, because this confirms that the definitions of the
principal series, of the Satake parameter and of the L-group fit together.

So the trivial representation cannot distinguish the two signs, and it does not test whether the Frobenius elements are
normalized correctly. But it does test the factor `δ ^ (1/2)` in the definition of the principal series. Without this
factor the two characters would be `1` and `δ / δ_G`, so the trivial representation would have the parameters `1 ⋊ Φ`
and `2ρ(q_v⁻¹) ⋊ Φ`. These are not conjugate if `G` is not a torus: if `n > 0` is a number such that `Φ ^ n` acts
trivially on the dual group, then their powers with the exponent `n` are `1 ⋊ Φ ^ n` and `2ρ(q_v ^ (-n)) ⋊ Φ ^ n`.
-/

@[expose] public section

open MeasureTheory.Measure TauCeti CategoryTheory WithConv SemidirectProduct
open scoped NNReal PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### The square root of the modular character -/

section Modular

variable (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]

/-- The square root of the modular character of a locally compact group, as a character with values in `ℂˣ`. -/
private noncomputable def sqrtModularCharacter : A →* ℂˣ :=
  (((Complex.ofRealHom : ℝ →* ℂ).comp (NNReal.toRealHom : ℝ≥0 →* ℝ)).comp
    ((NNReal.sqrtHom : ℝ≥0 →* ℝ≥0).comp modularCharacter)).toHomUnits

variable {A}

/-- The values of the square root of the modular character. -/
private theorem coe_sqrtModularCharacter (a : A) :
    (sqrtModularCharacter A a : ℂ) = Real.sqrt (modularCharacter a) :=
  congrArg Complex.ofReal (Real.coe_sqrt (x := modularCharacter a))

/-- The modular character is the square of its square root. -/
private theorem coe_modularCharacter_eq_sq (a : A) :
    ((modularCharacter a : ℝ≥0) : ℂ) = (Real.sqrt (modularCharacter a) : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- The square root of the modular character is trivial on compact subgroups. -/
private theorem isUnramifiedCharacter_sqrtModularCharacter : IsUnramifiedCharacter (sqrtModularCharacter A) :=
  fun K hK a ha ↦ Units.ext <| by
    rw [coe_sqrtModularCharacter, MonoidHom.mem_ker.1 (le_ker_modularCharacter_of_isCompact hK ha)]
    simp

variable (A) in
/-- The inverse of the square root of the modular character is an unramified character. -/
private theorem exists_mul_eq_one :
    ∃ χ : A →* ℂˣ, IsUnramifiedCharacter χ ∧ ∀ a, (Real.sqrt (modularCharacter a) : ℂ) * χ a = 1 := by
  refine ⟨(sqrtModularCharacter A)⁻¹, fun K hK a ha ↦ ?_, fun a ↦ ?_⟩
  · rw [_root_.inv_apply, isUnramifiedCharacter_sqrtModularCharacter K hK a ha, inv_one]
  · rw [← coe_sqrtModularCharacter]
    exact Units.mul_inv _

/-- For a subgroup `C` of `A` the quotient `δ_C ^ (1/2) / δ_A` is an unramified character of `C`. -/
private theorem exists_mul_eq_div (C : Subgroup A) [LocallyCompactSpace C] :
    ∃ χ : C →* ℂˣ, IsUnramifiedCharacter χ ∧ ∀ b, (Real.sqrt (modularCharacter b) : ℂ) * χ b =
      ((modularCharacter b / modularCharacter (b : A) : ℝ≥0) : ℂ) := by
  refine ⟨sqrtModularCharacter C * ((sqrtModularCharacter A).comp C.subtype ^ 2)⁻¹, fun K hK b hb ↦ ?_, fun b ↦ ?_⟩
  · have h := isUnramifiedCharacter_sqrtModularCharacter.comp (f := C.subtype) continuous_subtypeVal K hK b hb
    rw [_root_.mul_apply, _root_.inv_apply, _root_.pow_apply, h, isUnramifiedCharacter_sqrtModularCharacter K hK b hb]
    simp
  · rw [NNReal.coe_div, Complex.ofReal_div, coe_modularCharacter_eq_sq, coe_modularCharacter_eq_sq (b : A),
      ← coe_sqrtModularCharacter, ← coe_sqrtModularCharacter, div_eq_mul_inv, sq (Units.val _), mul_assoc]
    simp

end Modular

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {v : Place k F}

/-! ### Modular characters at the values of cocharacters over the completion -/

omit [IsGlobalFunctionField k F] in
/-- The value of a cocharacter over `F_v`, as a point of the base change of `G`. -/
private theorem localPointsEquiv_eval (l : LocalCocharacter G v) (t : v.Completionˣ) :
    localPointsEquiv G v (l.eval v.Completion t) = Cocharacter.pointsHom v.Completion l t :=
  (PointTopology.baseChangePointsContinuousMulEquiv_apply _).trans (MulEquiv.apply_symm_apply _ _)

/-- **The modular character of `G(F_v)` is trivial at the values of cocharacters**, for a connected reductive group `G`:
the weights `n` and `-n` of a cocharacter on the Lie algebra of `G` have the same multiplicity. -/
theorem LocalCocharacter.IsConjugateTo.modularCharacter_eval {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y}
    (hl : l.IsConjugateTo D i y) (t : v.Completionˣ) : modularCharacter (l.eval v.Completion t) = 1 := by
  have := D.reductive.smooth
  have : Algebra.Smooth v.Completion (localGroup G v).obj :=
    inferInstanceAs (Algebra.Smooth v.Completion (TensorProduct F v.Completion G.obj))
  rw [← (localPointsEquiv G v).modularCharacter_apply, localPointsEquiv_eval, modularCharacter_pointsHom,
    hl.finsum_finrank_mul_eq_zero, zpow_zero]

/-- **The modular character of a Borel subgroup at a dominant cocharacter.** Let `B` be a Borel subgroup of `G` over
`F_v`, and let `l` be a cocharacter that is dominant for `B`. The modular character of `B(F_v)` has the value
`q_v ^ (-n)` at `l(ϖ)`, for a uniformizer `ϖ`, where `n` is the weight of `l` on the determinant of the Lie algebra of
the unipotent radical of `B`. -/
theorem modularCharacter_eval_of_isDominant [Algebra.Smooth F G.obj] {B : HopfIdeal v.Completion (localGroup G v).obj}
    (hB : B.IsBorelOver v.Completion (localGroup G v).obj) {l : LocalCocharacter G v} (hl : l.IsDominant B)
    {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) (b : closedSubgroupPoints G v B)
    (hb : (b : Points G v.Completion) = l.eval v.Completion ϖ) :
    modularCharacter b = (Nat.card v.ResidueField : ℝ≥0) ^ (-(⟨l⟩ : ParabolicSubgroup (localGroup G v)).detWeight) := by
  have : Algebra.Smooth v.Completion (localGroup G v).obj :=
    inferInstanceAs (Algebra.Smooth v.Completion (TensorProduct F v.Completion G.obj))
  -- the group `B(F_v)` as a group of points of the base change of `G`
  let T : Subgroup (Points (localGroup G v) v.Completion) :=
    CommHopfAlgCat.quotientPointsSubgroup (localGroup G v).obj B (.of v.Completion v.Completion)
  have hT (x) : x ∈ T ↔ ∀ f ∈ B, x.ofConv f = 0 := CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _
  have : LocallyCompactSpace T :=
    (PointTopology.isClosed_quotientPointsSubgroup v.Completion (localGroup G v).obj B).isClosedEmbedding_subtypeVal
      |>.locallyCompactSpace
  let e : closedSubgroupPoints G v B ≃ₜ* T :=
    { toFun b := ⟨localPointsEquiv G v b, b.2⟩
      invFun p := ⟨(localPointsEquiv G v).symm p, by
        change localPointsEquiv G v ((localPointsEquiv G v).symm p) ∈ T
        rw [ContinuousMulEquiv.apply_symm_apply]
        exact p.2⟩
      left_inv b := Subtype.ext ((localPointsEquiv G v).symm_apply_apply _)
      right_inv p := Subtype.ext ((localPointsEquiv G v).apply_symm_apply _)
      map_mul' b b' := Subtype.ext (map_mul (localPointsEquiv G v) _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : (e b : Points (localGroup G v) v.Completion) = Cocharacter.pointsHom v.Completion l ϖ :=
    (congrArg (localPointsEquiv G v) hb).trans (localPointsEquiv_eval l ϖ)
  rw [← e.modularCharacter_apply b, ParabolicSubgroup.modularCharacter_pointsHom_of_isBorelOver ⟨l⟩ hB hl.parabolic_le
    hT (e b) ϖ he, normalizedAbsoluteValue_completion, hϖ]
  simp

/-! ### Two principal series with the trivial representation as a constituent -/

section PrincipalSeries

variable {B : HopfIdeal v.Completion (localGroup G v).obj} {χ : closedSubgroupPoints G v B →* ℂˣ}

/-- The trivial representation is a constituent of the principal series of `δ ^ (-1/2)`, for the modular character `δ`
of `B(F_v)`: this principal series contains the constant functions. -/
private theorem isConstituentOfPrincipalSeries_of_mul_eq_one
    (hχ : ∀ b, (Real.sqrt (modularCharacter b) : ℂ) * χ b = 1) :
    IsConstituentOfPrincipalSeries χ (Representation.trivial ℂ (Points G v.Completion) ℂ) := by
  have hz (z : ℂ) : (fun _ ↦ z) ∈ principalSeries B χ :=
    mem_principalSeries_iff.2 ⟨⟨⊤, fun _ _ _ ↦ rfl⟩, fun b _ ↦ by rw [hχ, one_mul]⟩
  -- a number is mapped to the constant function with this value
  exact .of_injective ⟨{ toFun z := ⟨_, hz z⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
    fun _ _ h ↦ congrFun (congrArg Subtype.val h) 1

open Representation in
/-- The trivial representation is a constituent of the principal series of `δ ^ (1/2) / δ_G`, for the modular characters
`δ` of `B(F_v)` and `δ_G` of `G(F_v)`: there is an invariant functional on the functions with compact support modulo
`B(F_v)`. -/
private theorem isConstituentOfPrincipalSeries_of_mul_eq_div
    (hχ : ∀ b, (Real.sqrt (modularCharacter b) : ℂ) * χ b =
      ((modularCharacter b / modularCharacter (b : Points G v.Completion) : ℝ≥0) : ℂ)) :
    IsConstituentOfPrincipalSeries χ (trivial ℂ (Points G v.Completion) ℂ) := by
  let c := sqrtModularCharacter (closedSubgroupPoints G v B) * χ
  have hc (b) : (Real.sqrt (modularCharacter b) : ℂ) * χ b = c b := by rw [← coe_sqrtModularCharacter]; rfl
  obtain ⟨l, hl⟩ := exists_surjective_intertwiningMap_compactInduction_trivial (isClosed_closedSubgroupPoints B)
    fun b ↦ (hc b).symm.trans (hχ b)
  -- the compact induction of `c` is a subrepresentation of the principal series
  have hi (f : (ofLinearCharacter c).compactInduction.toSubmodule) : f.1.1 ∈ principalSeries B χ := by
    obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 (mem_compactInduction_iff.1 f.2).1
    refine mem_principalSeries_iff.2 ⟨⟨U, fun u hu g ↦
      congrFun (congrArg Subtype.val (mem_stabilizer.1 (hU hu))) g⟩, fun b g ↦ ?_⟩
    rw [hc, ← ofLinearCharacter_apply]
    exact f.1.2 b g
  let i : (ofLinearCharacter c).compactInduction.toRepresentation.IntertwiningMap
      (principalSeries B χ).toRepresentation :=
    ⟨{ toFun f := ⟨f.1.1, hi f⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
  let e := i.equivOfRange (P := i.range) (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h :))) rfl
  exact ⟨i.range, l.comp e.symm.toIntertwiningMap, hl.comp e.symm.surjective⟩

/-- Let `z` be `q_v ^ (1/2)` or `q_v ^ (-1/2)`. There is an unramified character `χ` of `B(F_v)` such that the trivial
representation is a constituent of its principal series and `χ(b) = z ^ n` for all `b` where the modular character of
`B(F_v)` has the value `q_v ^ (-n)` and the modular character of `G(F_v)` has the value `1`. -/
private theorem exists_isUnramifiedCharacter (B : HopfIdeal v.Completion (localGroup G v).obj) {z : ℂˣ}
    (hz : z = sqrtResidueCard v ∨ z = (sqrtResidueCard v)⁻¹) :
    ∃ χ : closedSubgroupPoints G v B →* ℂˣ, IsUnramifiedCharacter χ ∧
      IsConstituentOfPrincipalSeries χ (Representation.trivial ℂ (Points G v.Completion) ℂ) ∧
      ∀ (b : closedSubgroupPoints G v B) (n : ℤ), modularCharacter b = (Nat.card v.ResidueField : ℝ≥0) ^ (-n) →
        modularCharacter (b : Points G v.Completion) = 1 → χ b = z ^ n := by
  have hq (n : ℤ) : ((Real.sqrt ((Nat.card v.ResidueField : ℝ≥0) ^ n : ℝ≥0) : ℝ) : ℂ) =
      (sqrtResidueCard v ^ n : ℂˣ) := by
    have h : NNReal.sqrt ((Nat.card v.ResidueField : ℝ≥0) ^ n) = NNReal.sqrt (Nat.card v.ResidueField) ^ n :=
      map_zpow₀ NNReal.sqrtHom _ _
    rw [← Real.coe_sqrt, h, NNReal.coe_zpow, Real.coe_sqrt, NNReal.coe_natCast, Complex.ofReal_zpow,
      Units.val_zpow_eq_zpow_val, val_sqrtResidueCard]
  obtain rfl | rfl := hz
  · obtain ⟨χ, hχ, h⟩ := exists_mul_eq_one (closedSubgroupPoints G v B)
    refine ⟨χ, hχ, isConstituentOfPrincipalSeries_of_mul_eq_one h, fun b n hb _ ↦ ?_⟩
    have h₁ := h b
    rw [hb, hq, ← Units.val_mul, Units.val_eq_one] at h₁
    rw [eq_inv_of_mul_eq_one_right h₁, zpow_neg, inv_inv]
  · obtain ⟨χ, hχ, h⟩ := exists_mul_eq_div (closedSubgroupPoints G v B)
    refine ⟨χ, hχ, isConstituentOfPrincipalSeries_of_mul_eq_div h, fun b n hb hb' ↦ ?_⟩
    have h₁ := h b
    have h₂ : (Real.sqrt (modularCharacter b) : ℂ) ≠ 0 := coe_sqrtModularCharacter b ▸ Units.ne_zero _
    rw [hb', div_one, coe_modularCharacter_eq_sq, sq] at h₁
    refine Units.ext ?_
    rw [mul_left_cancel₀ h₂ h₁, hb, hq, inv_zpow, zpow_neg]

end PrincipalSeries

/-! ### The Satake parameter -/

/-- A group with a hyperspecial subgroup at `v` is quasi-split over `F_v`: it has a Borel subgroup over `F_v`. -/
theorem IsHyperspecial.exists_isBorelOver {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) :
    ∃ B : HopfIdeal v.Completion (localGroup G v).obj, B.IsBorelOver v.Completion (localGroup G v).obj := by
  -- a reductive model over the integers has a regular cocharacter, which defines a Borel subgroup
  obtain ⟨𝒢, h𝒢, -⟩ := hK.exists_smoothModel
  obtain ⟨ψ, hψ⟩ := exists_isRegularCocharacter h𝒢
  exact ⟨_, hψ.isBorelOver h𝒢⟩

/-- **The Satake parameter of the trivial representation.** Let `K` be a hyperspecial subgroup of `G(F_v)`, and let `z`
be one of the two numbers `q_v ^ (1/2)` and `q_v ^ (-1/2)`, where `q_v` is the number of elements of the residue field.
Then the trivial representation of `G(F_v)` has the Satake parameter `2ρ(z) ⋊ Φ`, where `2ρ` is the sum of the positive
roots of `G`. -/
theorem isSatakeParameter_trivial (Gd : DualGroup D) (Φ : GeometricFrobenius v)
    {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) {z : ℂˣ}
    (hz : z = sqrtResidueCard v ∨ z = (sqrtResidueCard v)⁻¹) :
    IsSatakeParameter Gd Φ (Representation.trivial ℂ (Points G v.Completion) ℂ)
      (inl (Gd.torusPoint (torusCocharacter D (sumPositiveRoots D) z)) * inr Φ.element) := by
  have := D.reductive.smooth
  obtain ⟨B, hB⟩ := hK.exists_isBorelOver
  obtain ⟨χ, hχ, hS, h⟩ := exists_isUnramifiedCharacter B hz
  refine ⟨⟨K, hK, 1, one_ne_zero, fun _ _ ↦ rfl⟩, B, χ, torusCocharacter D (sumPositiveRoots D) z, hB, hχ, hS,
    ⟨1, by simp⟩, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
  -- the value of `χ` at `l(ϖ)`
  have h₁ := modularCharacter_eval_of_isDominant hB hl hϖ b hb
  have h₂ : modularCharacter (b : Points G v.Completion) = 1 := hb ▸ hly.modularCharacter_eval ϖ
  rw [hly.detWeight_eq hy] at h₁
  rw [h b _ h₁ h₂, torusCocharacter_apply]
  rfl

/-- **Satake parameters of one-dimensional representations.** Let `K` be a hyperspecial subgroup of `G(F_v)`. Let `η`
be a character of `G(F_v)` that is unramified with the parameter `τ`, and let `τ` be central, that is, trivial on the
simple coroots. Then the representation of `G(F_v)` through `η` has the Satake parameter `τ 2ρ(z) ⋊ Φ` for
`z = q_v ^ (1/2)` and for `z = q_v ^ (-1/2)`. -/
theorem IsUnramifiedWithParameter.isSatakeParameter_ofLinearCharacter {Φ : GeometricFrobenius v}
    {η : Points G v.Completion →* ℂˣ} {τ : Multiplicative Y →* ℂˣ} (hη : IsUnramifiedWithParameter D Φ.embedding η τ)
    (hτ : ∀ i ∈ D.base.support, τ (.ofAdd (D.rootDatum.coroot i)) = 1) (Gd : DualGroup D)
    {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) {z : ℂˣ}
    (hz : z = sqrtResidueCard v ∨ z = (sqrtResidueCard v)⁻¹) :
    IsSatakeParameter Gd Φ (Representation.ofLinearCharacter η)
      (inl (Gd.torusPoint (τ * torusCocharacter D (sumPositiveRoots D) z)) * inr Φ.element) := by
  rw [← Representation.charTwist_trivial, map_mul, map_mul, mul_assoc]
  exact (isSatakeParameter_trivial Gd Φ hK hz).charTwist hη hτ

end Functoriality
