/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.ParabolicInduction
public import Functoriality.Group.InductionTransport
public import Functoriality.Group.ParabolicPreimage
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The principal series as normalized parabolic induction

Let `G` be an affine algebraic group over a global function field `F` and `v` a place. For a closed subgroup `B` of `G`
over `F_v` and a character `χ` of `B(F_v)` the space `principalSeries B χ` consists of the smooth functions `f` on
`G(F_v)` with `f (b * g) = Δ(b) ^ (1 / 2) * χ(b) * f g`, where `Δ` is the modular character of the group `B(F_v)`. This
file shows that this is a normalized parabolic induction, if `B` is a parabolic subgroup that is given by a cocharacter
and its Levi quotient `M` has a unimodular group of points, for example if `B` is a Borel subgroup and `M` a torus.

There are two versions, because a parabolic subgroup over `F_v` does not always come from `F`.

* **Over `F_v`** (`principalSeriesIdealEquiv`). Let `Q` be a parabolic subgroup of the base change `localGroup G v`, and
  let `χ` be the inflation to `Q(F_v)` of a character `ψ` of `M(F_v)`. Then `principalSeries Q.ideal χ` is isomorphic to
  `Q.normalizedInduction ψ`, by an isomorphism that is the identity on functions, up to the isomorphism
  `localPointsEquiv G v` between `G(F_v)` and the group of points of `localGroup G v`.
* **Over `F`** (`principalSeriesBaseChangeIdealEquiv`). Let `P` be a parabolic subgroup of `G`. Then the principal
  series for the base change of the ideal of `P` and `P.normalizedInduction ψ` consist of the same functions on
  `G(F_v)`.

Every smooth character `χ` of `Q(F_v)` is the inflation of its restriction to `M(F_v)`
(`map_closedSubgroupPointsOfLevi_toLevi`), and unramified characters are smooth
(`IsUnramifiedCharacter.isSmoothCharacter`). So if `M(F_v)` is commutative, then all principal series for `Q` with a
smooth character are normalized inductions (`principalSeriesIdealEquivOfIsSmoothCharacter`).

## Induction of a principal series

Let `P` be a parabolic subgroup of `G` over `F`, let `B'` be any closed subgroup over `F_v` of its Levi quotient, and
let `B` be a closed subgroup of `G` over `F_v` such that `B(F_v)` is the preimage of `B'(F_v)` in `P(F_v)`. Then the
normalized induction of `principalSeries B' χ'` from `P` is `principalSeries B χ`, where `χ` is the inflation of `χ'`
(`ParabolicSubgroup.inducedFunctions_principalSeries`). Here the groups `B'` and `B` do not have to be given by
cocharacters, and nothing has to be unimodular. If `B'` is a parabolic subgroup that is given by a cocharacter, then
there is such a group `B`, and it is given by a cocharacter too (`ParabolicSubgroup.localPreimage`).

## Why the two normalizations agree

The definition of `principalSeries` uses the modular character of `B(F_v)`, and parabolic induction uses the modulus
character `δ`, the factor by which conjugation scales Haar measure on the unipotent subgroup. The modular character of
`B(F_v)` is the product of `δ` and the modular character of `M(F_v)`
(`ParabolicSubgroup.modularCharacter_eq_modulus_mul`). This is why `M(F_v)` has to be unimodular.
-/

@[expose] public section

open MeasureTheory.Measure TauCeti Topology WithConv
open scoped NNReal PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}

/-! ### The groups of points -/

section Points

variable (Q : ParabolicSubgroup (localGroup G v))

/-- For a parabolic subgroup `Q` of `G` over `F_v`, the subgroup `Q(F_v)` of `G(F_v)` is isomorphic to the group of
points of `Q`. -/
noncomputable def closedSubgroupPointsEquiv : closedSubgroupPoints G v Q.ideal ≃ₜ* Q.points v.Completion where
  toFun b := ⟨localPointsEquiv G v b, (closedSubgroupPoints_ideal Q).le b.2⟩
  invFun p := ⟨(localPointsEquiv G v).symm p, (closedSubgroupPoints_ideal Q).ge (by simp)⟩
  left_inv b := Subtype.ext ((localPointsEquiv G v).symm_apply_apply _)
  right_inv p := Subtype.ext ((localPointsEquiv G v).apply_symm_apply _)
  map_mul' b b' := Subtype.ext (map_mul (localPointsEquiv G v) _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The isomorphism `closedSubgroupPointsEquiv` is the restriction of `localPointsEquiv`. -/
@[simp]
theorem coe_closedSubgroupPointsEquiv_apply (b : closedSubgroupPoints G v Q.ideal) :
    (closedSubgroupPointsEquiv Q b : Points (localGroup G v) v.Completion) = localPointsEquiv G v b :=
  rfl

/-- The inverse of `closedSubgroupPointsEquiv` is the restriction of the inverse of `localPointsEquiv`. -/
@[simp]
theorem coe_closedSubgroupPointsEquiv_symm_apply (p : Q.points v.Completion) :
    ((closedSubgroupPointsEquiv Q).symm p : Points G v.Completion) = (localPointsEquiv G v).symm p :=
  rfl

/-- The projection from the subgroup `Q(F_v)` of `G(F_v)` to the points of the Levi quotient of `Q`. -/
noncomputable def closedSubgroupPointsToLevi : closedSubgroupPoints G v Q.ideal →* Points Q.levi v.Completion :=
  (Q.toLeviGroup v.Completion).comp (closedSubgroupPointsEquiv Q).toMulEquiv.toMonoidHom

/-- The projection `closedSubgroupPointsToLevi` is the projection `Q.toLeviGroup`, up to the isomorphism
`closedSubgroupPointsEquiv`. -/
theorem closedSubgroupPointsToLevi_apply (b : closedSubgroupPoints G v Q.ideal) :
    closedSubgroupPointsToLevi Q b = Q.toLeviGroup v.Completion (closedSubgroupPointsEquiv Q b) :=
  rfl

/-- The embedding of the points of the Levi quotient of `Q` in the subgroup `Q(F_v)` of `G(F_v)`. -/
noncomputable def closedSubgroupPointsOfLevi : Points Q.levi v.Completion →* closedSubgroupPoints G v Q.ideal :=
  (closedSubgroupPointsEquiv Q).symm.toMulEquiv.toMonoidHom.comp (Q.ofLeviGroup v.Completion)

/-- The embedding `closedSubgroupPointsOfLevi` is the embedding `Q.ofLeviGroup`, up to the isomorphism
`closedSubgroupPointsEquiv`. -/
theorem closedSubgroupPointsOfLevi_apply (m : Points Q.levi v.Completion) :
    closedSubgroupPointsOfLevi Q m = (closedSubgroupPointsEquiv Q).symm (Q.ofLeviGroup v.Completion m) :=
  rfl

/-- The embedding of the points of the Levi quotient is a section of the projection. -/
@[simp]
theorem closedSubgroupPointsToLevi_ofLevi (m : Points Q.levi v.Completion) :
    closedSubgroupPointsToLevi Q (closedSubgroupPointsOfLevi Q m) = m := by
  rw [closedSubgroupPointsToLevi_apply, closedSubgroupPointsOfLevi_apply, ContinuousMulEquiv.apply_symm_apply,
    ParabolicSubgroup.toLeviGroup_ofLeviGroup]

variable {Q} in
/-- **The smooth characters of `Q(F_v)` are the inflations of the smooth characters of `M(F_v)`**: such a character is
the inflation of its restriction to `M(F_v)`. If `Q` is a Borel subgroup and `M` a torus, these are the smooth
characters of the torus. -/
theorem map_closedSubgroupPointsOfLevi_toLevi [IsGlobalFunctionField k F]
    {χ : closedSubgroupPoints G v Q.ideal →* ℂˣ} (hχ : IsSmoothCharacter χ) (b : closedSubgroupPoints G v Q.ideal) :
    χ (closedSubgroupPointsOfLevi Q (closedSubgroupPointsToLevi Q b)) = χ b := by
  let e := closedSubgroupPointsEquiv Q
  have h : IsSmoothCharacter (χ.comp e.symm.toMulEquiv.toMonoidHom) := hχ.comp e.symm.continuous
  exact (h.map_ofLeviGroup_toLeviGroup (e b)).trans (congrArg χ (e.symm_apply_apply b))

end Points

/-- Let `P` be a parabolic subgroup of `G` over `F`, and let `R` be a parabolic subgroup over `F_v` of its Levi
quotient. This is the **preimage of `R` over `F_v`**, a parabolic subgroup of `G` over `F_v`. It is constructed from the
base change of `P`, whose Levi quotient is the base change of the Levi quotient of `P`. -/
noncomputable def ParabolicSubgroup.localPreimage (P : ParabolicSubgroup G)
    (R : ParabolicSubgroup (localGroup P.levi v)) : ParabolicSubgroup (localGroup G v) :=
  (P.baseChange v.Completion).preimage (R.mapIso (P.leviBaseChangeIso v.Completion).symm)

/-- The group of points of `P.localPreimage R` in `F_v` is the preimage of `R(F_v)` in `P(F_v)`. -/
theorem ParabolicSubgroup.mem_closedSubgroupPoints_localPreimage_iff (P : ParabolicSubgroup G)
    (R : ParabolicSubgroup (localGroup P.levi v)) (g : Points G v.Completion) :
    g ∈ closedSubgroupPoints G v (P.localPreimage R).ideal ↔ ∃ hg : g ∈ P.points v.Completion,
      P.toLeviGroup v.Completion ⟨g, hg⟩ ∈ closedSubgroupPoints P.levi v R.ideal := by
  have he (H : FiniteTypeCommHopfAlgCat.{0, 0} F) (x : Points H v.Completion) :
      localPointsEquiv H v x = AlgHom.baseChangePointsMulEquiv (K := v.Completion) x :=
    PointTopology.baseChangePointsContinuousMulEquiv_apply x
  -- the projection of `P(F_v)` to the Levi quotient and the one of its base change agree
  have h₁ (hg : g ∈ P.points v.Completion) := (P.mapDomain_leviBaseChangeIso_toLeviGroup v.Completion ⟨g, hg⟩).trans
    (he _ _).symm
  have h₂ (hg : g ∈ P.points v.Completion) := mem_points_mapIso_iff (P := R)
    (φ := (P.leviBaseChangeIso v.Completion).symm) (x := (P.baseChange v.Completion).toLeviGroup v.Completion
      ⟨AlgHom.baseChangePointsMulEquiv (K := v.Completion) g, P.baseChangePointsMulEquiv_mem_points_iff.2 hg⟩)
  rw [closedSubgroupPoints_ideal, closedSubgroupPoints_ideal]
  change localPointsEquiv G v g ∈ (P.localPreimage R).points v.Completion ↔
    ∃ hg, localPointsEquiv P.levi v (P.toLeviGroup v.Completion ⟨g, hg⟩) ∈ R.points v.Completion
  rw [he]
  refine (isPreimage_preimage _ _).mem_points_iff.trans ⟨fun ⟨hg', h⟩ ↦ ?_, fun ⟨hg, h⟩ ↦
    ⟨P.baseChangePointsMulEquiv_mem_points_iff.2 hg, (h₂ hg).2 (h₁ hg ▸ h)⟩⟩
  have hg := P.baseChangePointsMulEquiv_mem_points_iff.1 hg'
  exact ⟨hg, h₁ hg ▸ (h₂ hg).1 h⟩

/-- The pullback of an unramified character along a continuous homomorphism is unramified. -/
theorem IsUnramifiedCharacter.comp {A A' : Type} [Group A] [TopologicalSpace A] [Group A'] [TopologicalSpace A']
    {χ : A →* ℂˣ} (hχ : IsUnramifiedCharacter χ) {f : A' →* A} (hf : Continuous f) :
    IsUnramifiedCharacter (χ.comp f) :=
  fun K hK a ha ↦ hχ (K.map f) (hK.image hf) (f a) ⟨a, ha, rfl⟩

/-- An unramified character of a locally profinite group is smooth. -/
theorem IsUnramifiedCharacter.isSmoothCharacter {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [TotallyDisconnectedSpace A] {χ : A →* ℂˣ} (hχ : IsUnramifiedCharacter χ) :
    IsSmoothCharacter χ := by
  obtain ⟨U, hU⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := A)).ex_mem
  exact isSmoothCharacter_iff.2 (Subgroup.isOpen_of_openSubgroup _ (U := U) (hχ U hU))

/-! ### The comparison -/

variable [IsGlobalFunctionField k F]

/-- The definition of the principal series: right invariance under an open subgroup, and the transformation rule under
`B(F_v)`. -/
theorem mem_principalSeries_iff {B : HopfIdeal v.Completion (localGroup G v).obj}
    {χ : closedSubgroupPoints G v B →* ℂˣ} {f : Points G v.Completion → ℂ} : f ∈ principalSeries B χ ↔
      (∃ U : OpenSubgroup (Points G v.Completion), ∀ u ∈ U, ∀ g, f (g * u) = f g) ∧
        ∀ (b : closedSubgroupPoints G v B) (g : Points G v.Completion),
          f (b * g) = (Real.sqrt (modularCharacter b) : ℂ) * χ b * f g := by
  refine and_congr_left fun _ ↦ Representation.mem_smoothVectors_iff_exists_openSubgroup.trans ?_
  exact exists_congr fun U ↦ forall₂_congr fun u _ ↦ funext_iff

/-- The principal series is a smooth representation. -/
instance isSmooth_principalSeries (B : HopfIdeal v.Completion (localGroup G v).obj)
    (χ : closedSubgroupPoints G v B →* ℂˣ) : (principalSeries B χ).toRepresentation.IsSmooth :=
  Representation.le_smoothVectors_iff.1 fun _ hf ↦ hf.1

/-- The groups `B'(F_v)` for closed subgroups `B'` of a Levi quotient are locally compact. This is a case of
`locallyCompactSpace_closedSubgroupPoints` that Lean does not find by itself. -/
instance locallyCompactSpace_closedSubgroupPoints_levi (P : ParabolicSubgroup G)
    (B' : HopfIdeal v.Completion (localGroup P.levi v).obj) : LocallyCompactSpace (closedSubgroupPoints P.levi v B') :=
  locallyCompactSpace_closedSubgroupPoints B'

/-- The principal series of a Levi quotient is a smooth representation. This is a case of `isSmooth_principalSeries`
that Lean does not find by itself. -/
instance isSmooth_principalSeries_levi (P : ParabolicSubgroup G)
    (B' : HopfIdeal v.Completion (localGroup P.levi v).obj) (χ' : closedSubgroupPoints P.levi v B' →* ℂˣ) :
    (principalSeries B' χ').toRepresentation.IsSmooth :=
  isSmooth_principalSeries B' χ'

section OverCompletion

variable (Q : ParabolicSubgroup (localGroup G v)) (hQ : ∀ m : Points Q.levi v.Completion, modularCharacter m = 1)
  {χ : closedSubgroupPoints G v Q.ideal →* ℂˣ} {ψ : Points Q.levi v.Completion →* ℂˣ}
  (h : ∀ b, χ b = ψ (closedSubgroupPointsToLevi Q b))

include hQ h in
/-- The comparison `principalSeriesIdealEquiv` in terms of functions. -/
theorem comp_localPointsEquiv_mem_principalSeries_iff {f : Points (localGroup G v) v.Completion → ℂ} :
    f ∘ localPointsEquiv G v ∈ principalSeries Q.ideal χ ↔
      f ∈ Q.normalizedInduction (Representation.ofLinearCharacter ψ) := by
  let e := localPointsEquiv G v
  rw [mem_principalSeries_iff, ParabolicSubgroup.mem_normalizedInduction_iff]
  refine and_congr ⟨fun ⟨U, hU⟩ ↦ ⟨U.comap e.symm e.symm.continuous, fun u hu g ↦ ?_⟩,
    fun ⟨U, hU⟩ ↦ ⟨U.comap e e.continuous, fun u hu g ↦ ?_⟩⟩ ?_
  · have h := hU _ hu (e.symm g)
    simp only [Function.comp_apply] at h
    rw [map_mul] at h
    simpa [e] using h
  · exact (congrArg f (map_mul e g u)).trans (hU _ hu (e g))
  · refine (closedSubgroupPointsEquiv Q).toEquiv.forall_congr fun {b} ↦ e.toEquiv.forall_congr fun {g} ↦ ?_
    have h₁ : f (e (b * g)) = f (closedSubgroupPointsEquiv Q b * e g) := congrArg f (map_mul e _ _)
    have h₂ : modularCharacter b = Q.modulus v.Completion (closedSubgroupPointsEquiv Q b) := by
      rw [Q.modulus_eq_modularCharacter hQ, ContinuousMulEquiv.modularCharacter_apply]
    refine Eq.congr h₁ ?_
    rw [h, h₂, smul_eq_mul, Representation.ofLinearCharacter_apply, mul_assoc]
    rfl

/-- **Comparison with the principal series, over `F_v`.** Let `Q` be a parabolic subgroup of `G` over `F_v`, given by a
cocharacter, such that the group `M(F_v)` is unimodular, for example a Borel subgroup with a torus `M`. Let `χ` be the
inflation to `Q(F_v)` of a character `ψ` of `M(F_v)`. Then `principalSeries Q.ideal χ` is the normalized parabolic
induction of `ψ`. The equivalence is the composition with the isomorphism `localPointsEquiv G v` of `G(F_v)` with the
points of the base change of `G` to `F_v`. -/
noncomputable def principalSeriesIdealEquiv :
    Representation.Equiv ((Q.normalizedInduction (Representation.ofLinearCharacter ψ)).toRepresentation.comp
      (localPointsEquiv G v).toMulEquiv.toMonoidHom) (principalSeries Q.ideal χ).toRepresentation :=
  .mk
    { toFun := fun f ↦ ⟨f.val ∘ localPointsEquiv G v,
        (comp_localPointsEquiv_mem_principalSeries_iff Q hQ h).2 f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f.val ∘ (localPointsEquiv G v).symm,
        (comp_localPointsEquiv_mem_principalSeries_iff Q hQ h).1 (by simp [Function.comp_assoc])⟩
      left_inv := fun f ↦ Subtype.ext (by simp [Function.comp_assoc])
      right_inv := fun f ↦ Subtype.ext (by simp [Function.comp_assoc]) }
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦
      (Representation.rightRegular_apply _ f.val _).trans (congrArg f.val (map_mul (localPointsEquiv G v) x g).symm)

/-- The equivalence `principalSeriesIdealEquiv` is the composition with `localPointsEquiv G v`. -/
@[simp]
theorem coe_principalSeriesIdealEquiv_apply (f : Q.normalizedInduction (Representation.ofLinearCharacter ψ)) :
    (principalSeriesIdealEquiv Q hQ h f : Points G v.Completion → ℂ) = f.val ∘ localPointsEquiv G v :=
  rfl

/-- **The principal series of a smooth character.** Let `Q` be a parabolic subgroup of `G` over `F_v`, given by a
cocharacter, such that the group `M(F_v)` is commutative, for example a Borel subgroup with a torus `M`. Then
`principalSeries Q.ideal χ` is, for every smooth character `χ` of `Q(F_v)`, the normalized parabolic induction of the
restriction of `χ` to `M(F_v)`. In particular this holds for the unramified characters `χ`
(`IsUnramifiedCharacter.isSmoothCharacter`). -/
noncomputable def principalSeriesIdealEquivOfIsSmoothCharacter
    (hQ : ∀ m m' : Points Q.levi v.Completion, Commute m m') (hχ : IsSmoothCharacter χ) :
    Representation.Equiv ((Q.normalizedInduction (Representation.ofLinearCharacter
      (χ.comp (closedSubgroupPointsOfLevi Q)))).toRepresentation.comp
        (localPointsEquiv G v).toMulEquiv.toMonoidHom) (principalSeries Q.ideal χ).toRepresentation :=
  principalSeriesIdealEquiv Q (Q.modularCharacter_levi_eq_one_of_commute hQ) fun b ↦
    (map_closedSubgroupPointsOfLevi_toLevi hχ b).symm

end OverCompletion

section OverField

/-- The modular characters of equal subgroups agree. -/
private theorem modularCharacter_mk_eq {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B P : Subgroup H} [LocallyCompactSpace B] [LocallyCompactSpace P] (h : B = P) {x : H} (hB : x ∈ B) (hP : x ∈ P) :
    modularCharacter (⟨x, hB⟩ : B) = modularCharacter (⟨x, hP⟩ : P) := by
  subst h
  rfl

variable (P : ParabolicSubgroup G) (hP : ∀ m : Points P.levi v.Completion, modularCharacter m = 1)
  {χ : closedSubgroupPoints G v (CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) P.ideal) →* ℂˣ}
  {ψ : Points P.levi v.Completion →* ℂˣ} (h : ∀ p : P.points v.Completion,
    χ ⟨p, (closedSubgroupPoints_baseChangeHopfIdeal_ideal P).ge p.2⟩ = ψ (P.toLeviGroup v.Completion p))

include hP h in
/-- The comparison `principalSeriesBaseChangeIdealEquiv` in terms of functions: the two representations consist of the
same functions on `G(F_v)`. -/
theorem mem_principalSeries_baseChangeHopfIdeal_ideal_iff {f : Points G v.Completion → ℂ} :
    f ∈ principalSeries (CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) P.ideal) χ ↔
      f ∈ P.normalizedInduction (Representation.ofLinearCharacter ψ) := by
  have e := closedSubgroupPoints_baseChangeHopfIdeal_ideal (v := v) P
  refine mem_principalSeries_iff.trans <|
    Iff.trans (and_congr_right fun _ ↦ ?_) ParabolicSubgroup.mem_normalizedInduction_iff.symm
  refine (MulEquiv.subgroupCongr e).toEquiv.forall_congr fun {b} ↦ forall_congr' fun g ↦ ?_
  refine Eq.congr rfl ?_
  have h₁ : χ b = ψ (P.toLeviGroup v.Completion (MulEquiv.subgroupCongr e b)) := h (MulEquiv.subgroupCongr e b)
  have h₂ : modularCharacter b = P.modulus v.Completion (MulEquiv.subgroupCongr e b) := by
    rw [P.modulus_eq_modularCharacter hP]
    exact modularCharacter_mk_eq e b.2 (e.le b.2)
  rw [h₁, h₂, smul_eq_mul, Representation.ofLinearCharacter_apply, mul_assoc]
  rfl

/-- **Comparison with the principal series, over `F`.** Let `P` be a parabolic subgroup of `G` over `F`, given by a
cocharacter, such that the group `M(F_v)` is unimodular, for example a Borel subgroup with a torus `M`. Let `χ` be the
inflation to `P(F_v)` of a character `ψ` of `M(F_v)`. Then the principal series for the base change of the ideal of `P`
and for `χ` is the normalized parabolic induction of `ψ`. The equivalence is the identity on functions. -/
noncomputable def principalSeriesBaseChangeIdealEquiv :
    (P.normalizedInduction (Representation.ofLinearCharacter ψ)).toRepresentation.Equiv
      (principalSeries (CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) P.ideal) χ).toRepresentation :=
  .mk (LinearEquiv.ofEq _ _ <| Submodule.ext fun _ ↦
      (mem_principalSeries_baseChangeHopfIdeal_ideal_iff P hP h).symm)
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦ Representation.rightRegular_apply g f.val x

/-- The equivalence `principalSeriesBaseChangeIdealEquiv` is the identity on functions. -/
@[simp]
theorem coe_principalSeriesBaseChangeIdealEquiv_apply
    (f : P.normalizedInduction (Representation.ofLinearCharacter ψ)) :
    (principalSeriesBaseChangeIdealEquiv P hP h f : Points G v.Completion → ℂ) = f :=
  rfl

end OverField

/-! ### The induction of a principal series -/

namespace ParabolicSubgroup

variable (P : ParabolicSubgroup G)

/-- **The normalized induction of a principal series is a principal series.** Let `P` be a parabolic subgroup of `G`
over `F` with Levi quotient `M`. Let `B'` be a closed subgroup of `M` over `F_v`, for example a Borel subgroup, and let
`B` be a closed subgroup of `G` over `F_v` such that `B(F_v)` is the preimage of `B'(F_v)` in `P(F_v)`. The
representation `principalSeries B' χ'` is a space of functions on `M(F_v)`, so its normalized induction is isomorphic to
a space of functions on `G(F_v)`, by `inducedFunctionsEquiv`. This space is `principalSeries B χ`, where `χ` is the
inflation of `χ'` to `B(F_v)`. If `χ'` is unramified, then so is `χ`, by `IsUnramifiedCharacter.comp` and
`continuous_preimageProjection`. If `B'` is a parabolic subgroup `R` that is given by a cocharacter, then one can take
`P.localPreimage R` for `B`, by `mem_closedSubgroupPoints_localPreimage_iff`. -/
theorem inducedFunctions_principalSeries {B' : HopfIdeal v.Completion (localGroup P.levi v).obj}
    {B : HopfIdeal v.Completion (localGroup G v).obj}
    (h : ∀ g, g ∈ closedSubgroupPoints G v B ↔ ∃ hg : g ∈ P.points v.Completion,
      P.toLeviGroup v.Completion ⟨g, hg⟩ ∈ closedSubgroupPoints P.levi v B')
    (χ' : closedSubgroupPoints P.levi v B' →* ℂˣ) :
    P.inducedFunctions (principalSeries B' χ') = principalSeries B (χ'.comp (preimageProjection h)) := by
  let π := preimageProjection h
  -- the factors in the transformation rules under `B(F_v)`, `P(F_v)` and `B'(F_v)`
  have key (b : closedSubgroupPoints G v B) : (Real.sqrt (modularCharacter b) : ℂ) * χ' (π b) =
      Real.sqrt (P.modulus v.Completion ⟨b, ((h b).1 b.2).1⟩) *
        (Real.sqrt (modularCharacter (π b)) * χ' (π b)) := by
    rw [P.modularCharacter_preimage h, NNReal.coe_mul, Real.sqrt_mul NNReal.zero_le_coe, Complex.ofReal_mul, mul_assoc]
  ext φ
  refine ⟨fun hφ ↦ mem_principalSeries_iff.2 ⟨(mem_inducedFunctions_iff.1 hφ).1, fun b g ↦ ?_⟩, fun hφ ↦ ?_⟩
  · -- `φ` is the function `g ↦ (f g) 1` for a vector `f` of the induced representation
    obtain ⟨f, hf⟩ := (P.inducedFunctionsEquiv (principalSeries B' χ')).surjective ⟨φ, hφ⟩
    have hf' (x : Points G v.Completion) : φ x = (f.val x).val 1 :=
      (congrFun (congrArg Subtype.val hf) x).symm.trans (coe_inducedFunctionsEquiv_apply f x)
    have h₁ := apply_mul_of_mem_normalizedInduction f.2 ⟨b, ((h b).1 b.2).1⟩ g
    have h₂ := (mem_principalSeries_iff.1 (f.val g).2).2 (π b) 1
    rw [hf', hf', MonoidHom.comp_apply, key, mul_assoc, ← h₂, h₁, mul_one]
    exact congrArg (_ * ·) (evalOne_toRepresentation_apply (π b : Points P.levi v.Completion) (f.val g))
  · obtain ⟨⟨U, hU⟩, hb⟩ := mem_principalSeries_iff.1 hφ
    simp only [MonoidHom.comp_apply] at hb
    refine mem_inducedFunctions_iff.2 ⟨⟨U, hU⟩, fun n hn g ↦ ?_, fun g ↦
      mem_principalSeries_iff.2 ⟨?_, fun b' m ↦ ?_⟩⟩
    · -- on `N(F_v)` all factors are trivial
      let n' : closedSubgroupPoints G v B := ⟨n, unipotentPoints_le_preimage h hn⟩
      have hn' : π n' = 1 := Subtype.ext (P.toLeviGroup_eq_one_iff.2 hn)
      refine (hb n' g).trans ?_
      rw [key, hn', P.modulus_eq_one_of_mem_unipotentPoints hn]
      simp
    · -- translation by `u` near `1` changes neither `δ_P(m)` nor `φ (m * g)`
      let c : Points P.levi v.Completion →* Points G v.Completion :=
        (MulAut.conj g⁻¹).toMonoidHom.comp ((P.points v.Completion).subtype.comp (P.ofLeviGroup v.Completion))
      have hc : Continuous c := (IsTopologicalGroup.continuous_conj g⁻¹).comp
        (continuous_subtypeVal.comp (P.continuous_ofLeviGroup v.Completion))
      refine ⟨U.comap c hc ⊓ ⟨(P.leviModulus v.Completion).ker,
        (P.isOpen_ker_modulus v.Completion).preimage (P.continuous_ofLeviGroup v.Completion)⟩, fun u hu m ↦ ?_⟩
      have h₁ : P.leviModulus v.Completion u = 1 := hu.2
      rw [leviFunction_apply, leviFunction_apply, map_mul, h₁, mul_one,
        ← hU _ hu.1 (P.ofLeviGroup v.Completion m * g)]
      congr 2
      simp [c, mul_assoc]
    · -- the element `b'` of `B'(F_v)` is the image of an element of `B(F_v)`
      have h₀ : (Real.sqrt (P.leviModulus v.Completion b') : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (P.modulus_pos _))
      have h₁ : φ (P.ofLeviGroup v.Completion b' * (P.ofLeviGroup v.Completion m * g)) =
          Real.sqrt (P.leviModulus v.Completion b') * (Real.sqrt (modularCharacter b') * χ' b') *
            φ (P.ofLeviGroup v.Completion m * g) :=
        (hb (preimageSection h b') _).trans (by rw [key, preimageProjection_preimageSection]; rfl)
      rw [leviFunction_apply, leviFunction_apply, map_mul, map_mul, Subgroup.coe_mul,
        mul_assoc (P.ofLeviGroup v.Completion b' : Points G v.Completion), h₁, NNReal.coe_mul,
        Real.sqrt_mul NNReal.zero_le_coe, Complex.ofReal_mul]
      field_simp

end ParabolicSubgroup

end Functoriality
