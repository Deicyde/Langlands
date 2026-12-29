/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.AdeleTopology
public import Functoriality.Group.HaarModulus
public import Functoriality.Group.ParabolicAdele
public import Functoriality.Group.ParabolicLevi
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PointTopology.Separation
import Functoriality.Group.UnipotentCompact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Instances.NNReal

/-!
# The modulus character of a parabolic subgroup

Let `G` be an affine algebraic group over a field `F` and `P` a parabolic subgroup, given by a cocharacter, with the
groups `N` and `M`. Let `A` be a locally compact Hausdorff topological `F`-algebra, for example the completion `F_v` at
a place or the ring of adeles. The **modulus character** `P.modulus A : P(A) → ℝ≥0` maps `p` to the factor by which the
conjugation `n ↦ p * n * p⁻¹` scales Haar measure on `N(A)` (`measure_image_conjUnipotentPoints`). If `A` is a
nonarchimedean local field and `G` is smooth, this is the number `|det (Ad p | Lie N)|`. That description is proved in
the file `Functoriality.Group.ModulusDeterminant` and is not used here.

* `modulus_congr`: it depends only on the topological groups `N(A) ⊆ P(A) ⊆ G(A)`.
* `continuous_modulus`: it is continuous. If `A` is totally disconnected, its kernel is open (`isOpen_ker_modulus`),
  and it is a ratio of indices of compact open subgroups (`modulus_eq_conjModulus`).
* `modulus_eq_one_of_mem_unipotentPoints`: it is trivial on `N(A)`, so it comes from a character of `M(A)`
  (`leviModulus`). This holds whenever `0` is a limit of units of `A`. Then `n` is contracted to `1` by the values of
  the cocharacter, and conjugation does not change the value of a character (`map_eq_one_of_mem_unipotentPoints`).
* `modulus_rational`: for `A = 𝔸` it is trivial on `P(F)`. This is the product formula: conjugation by `γ ∈ P(F)`
  preserves the discrete subgroup `N(F)` of `N(𝔸)`, which has a compact quotient. The file
  `Functoriality.Group.ModulusAdele` shows that the modulus character of `P(𝔸)` is the product of the local ones.
* `modularCharacter_eq_modulus_mul`: the modular character of the group `P(A)` is the modulus character times the
  modular character of `M(A)`. So the two agree if `M(A)` is unimodular, for example commutative. The same formula holds
  for the preimage in `P(A)` of any closed subgroup of `M(A)` (`modularCharacter_preimage`).

About the last point: Mathlib's modular character `Δ` of a group `H` satisfies `μ (X * h⁻¹) = Δ(h) * μ X` for a left
Haar measure `μ`. As `μ` is left invariant, `Δ(h)` is the factor by which `x ↦ h * x * h⁻¹` scales `μ`, so there is no
inverse in the formula. In a part of the literature the modular character is the inverse of `Δ`.

Normalized induction uses the positive square root of the modulus character, with values in `ℂˣ`. This is
`P.sqrtModulus A`.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure TauCeti Topology WithConv
open scoped ENNReal NNReal PlaceCompletionExtension RestrictedProduct TauCeti.PointTopology

namespace Functoriality.ParabolicSubgroup

section

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)
variable {A : Type} [CommRing A] [Algebra F A]

variable (A) in
/-- `P(A)` normalizes `N(A)`. -/
theorem points_le_normalizer_unipotentPoints :
    P.points A ≤ Subgroup.normalizer (P.unipotentPoints A : Set (Points G A)) :=
  Subgroup.le_normalizer_of_normal_subgroupOf (P.unipotentPoints_le_points A)

variable [TopologicalSpace A] [IsTopologicalRing A]

/-! ### Contraction by the cocharacter -/

/-- The projection `P(A) → M(A)` is the limit of the conjugations by `λ(t)`, for units `t → 0`. -/
theorem tendsto_conj_toLevi (p : P.points A) :
    Tendsto (fun t : Aˣ ↦ Cocharacter.pointsHom A P.cocharacter t * p * (Cocharacter.pointsHom A P.cocharacter t)⁻¹)
      (comap Units.val (𝓝 0)) (𝓝 (P.toLevi A p : Points G A)) := by
  -- the conjugate is the value at `t` of a family of points that is defined and continuous on all of `A`
  let E (a : A) : Points G A :=
    toConv (((Polynomial.aeval a).restrictScalars F).comp (Cocharacter.extend A P.cocharacter p).ofConv)
  have hE : Continuous E := PointTopology.continuous_withConv_iff.2 fun h ↦
    ((Cocharacter.extend A P.cocharacter p).ofConv h).continuous_aeval
  have h₀ : E 0 = P.toLevi A p := by
    rw [toLevi, Cocharacter.coe_limitToLevi_apply, Cocharacter.limit_apply, Cocharacter.evalZeroPoint_apply]
  rw [← h₀]
  exact (hE.tendsto 0).comp tendsto_comap |>.congr fun t ↦ Cocharacter.toConv_aeval_unit_comp_extend p t

/-- A continuous character of `P(A)` is trivial on `N(A)`, if `0` is a limit of units of `A`. -/
theorem map_eq_one_of_mem_unipotentPoints [h₀ : (𝓝[{a : A | IsUnit a}] 0).NeBot] {X : Type*} [CommMonoid X]
    [TopologicalSpace X] [T2Space X] {χ : P.points A →* X} (hχ : Continuous χ) {n : P.points A}
    (hn : (n : Points G A) ∈ P.unipotentPoints A) : χ n = 1 := by
  have : (comap (Units.val : Aˣ → A) (𝓝 0)).NeBot := comap_neBot_iff.2 fun t ht ↦ by
    obtain ⟨_, ha, u, rfl⟩ := h₀.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds ht) self_mem_nhdsWithin)
    exact ⟨u, ha⟩
  let l (t : Aˣ) : P.points A :=
    ⟨Cocharacter.pointsHom A P.cocharacter t, P.leviPoints_le_points A (Cocharacter.pointsHom_mem_levi t)⟩
  have h : Tendsto (fun t ↦ l t * n * (l t)⁻¹) (comap Units.val (𝓝 0)) (𝓝 1) := by
    refine tendsto_subtype_rng.2 ?_
    have h₁ := P.tendsto_conj_toLevi n
    rwa [P.toLevi_eq_one_iff.2 hn] at h₁
  -- the value at the conjugate does not depend on `t`
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ ?_) (map_one χ ▸ (hχ.tendsto 1).comp h)
  rw [Function.comp_apply, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- A continuous character of `P(A)` is the inflation of its restriction to `M(A)`, if `0` is a limit of units
of `A`. -/
theorem map_ofLeviGroup_toLeviGroup [(𝓝[{a : A | IsUnit a}] 0).NeBot] {X : Type*} [CommMonoid X]
    [TopologicalSpace X] [T2Space X] {χ : P.points A →* X} (hχ : Continuous χ) (p : P.points A) :
    χ (P.ofLeviGroup A (P.toLeviGroup A p)) = χ p := by
  have h : P.toLeviGroup A ((P.ofLeviGroup A (P.toLeviGroup A p))⁻¹ * p) = 1 := by
    rw [map_mul, map_inv, toLeviGroup_ofLeviGroup, inv_mul_cancel]
  have h₁ := P.map_eq_one_of_mem_unipotentPoints hχ (P.toLeviGroup_eq_one_iff.1 h)
  rw [← mul_one (χ (P.ofLeviGroup A _)), ← h₁, ← map_mul, mul_inv_cancel_left]

/-- A smooth character of `P(A)` is the inflation of its restriction to `M(A)`, if `0` is a limit of units of `A`. -/
theorem _root_.TauCeti.IsSmoothCharacter.map_ofLeviGroup_toLeviGroup [(𝓝[{a : A | IsUnit a}] 0).NeBot]
    {P : ParabolicSubgroup G} {R : Type*} [CommMonoid R] {χ : P.points A →* Rˣ} (hχ : IsSmoothCharacter χ)
    (p : P.points A) : χ (P.ofLeviGroup A (P.toLeviGroup A p)) = χ p :=
  letI : TopologicalSpace Rˣ := ⊥
  haveI : DiscreteTopology Rˣ := ⟨rfl⟩
  P.map_ofLeviGroup_toLeviGroup (isSmoothCharacter_iff_isLocallyConstant.1 hχ).continuous p

/-! ### The modulus character -/

variable (A) in
/-- Conjugation of `N(A)` by the elements of `P(A)`. -/
noncomputable def conjUnipotentPoints : P.points A →* ContinuousAut (P.unipotentPoints A) :=
  (P.unipotentPoints A).normalizerConjHom.comp (Subgroup.inclusion (P.points_le_normalizer_unipotentPoints A))

/-- The automorphism `conjUnipotentPoints` of `p` is `n ↦ p * n * p⁻¹`. -/
@[simp]
theorem coe_conjUnipotentPoints_apply (p : P.points A) (n : P.unipotentPoints A) :
    (P.conjUnipotentPoints A p n : Points G A) = p * n * (p : Points G A)⁻¹ := by
  simp [conjUnipotentPoints]

variable (A) in
/-- The action of `P(A)` on `N(A)` by conjugation is continuous. -/
theorem continuous_conjUnipotentPoints :
    Continuous fun x : P.points A × P.unipotentPoints A ↦ P.conjUnipotentPoints A x.1 x.2 := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_conjUnipotentPoints_apply]
  fun_prop

/-- Conjugation is compatible with homomorphisms of algebras. -/
theorem conjUnipotentPoints_mapPoints {B : Type} [CommRing B] [Algebra F B] (φ : B →ₐ[F] A) (p : P.points B)
    (n : P.unipotentPoints B) : P.conjUnipotentPoints A (P.mapPoints φ p) (P.mapUnipotentPoints φ n) =
      P.mapUnipotentPoints φ ⟨p * n * (p : Points G B)⁻¹, P.conj_mem_unipotentPoints p.2 n.2⟩ :=
  Subtype.ext <| by
    simp only [coe_conjUnipotentPoints_apply, coe_mapPoints_apply, coe_mapUnipotentPoints_apply, map_mul, map_inv]

variable [LocallyCompactSpace A] [T1Space A]

variable (A) in
/-- The **modulus character** `δ_P` of `P(A)`: the factor by which `n ↦ p * n * p⁻¹` scales Haar measure on `N(A)`. -/
noncomputable def modulus : P.points A →* ℝ≥0 :=
  (haarModulus (P.unipotentPoints A)).comp (P.conjUnipotentPoints A)

/-- The modulus character in terms of the Haar factor of an automorphism of `N(A)`. -/
theorem modulus_apply (p : P.points A) :
    P.modulus A p = haarModulus (P.unipotentPoints A) (P.conjUnipotentPoints A p) :=
  rfl

/-- The values of the modulus character are positive. -/
theorem modulus_pos (p : P.points A) : 0 < P.modulus A p :=
  haarModulus_pos _

/-- The defining property of the modulus character: `μ (p * X * p⁻¹) = δ_P(p) * μ X` for a Haar measure `μ` on
`N(A)`. -/
theorem measure_image_conjUnipotentPoints [MeasurableSpace (P.unipotentPoints A)] [BorelSpace (P.unipotentPoints A)]
    (μ : Measure (P.unipotentPoints A)) [μ.IsHaarMeasure] [μ.Regular] (p : P.points A)
    (X : Set (P.unipotentPoints A)) : μ (P.conjUnipotentPoints A p '' X) = P.modulus A p * μ X := by
  rw [measure_image_eq_mulEquivHaarChar_mul, modulus_apply, haarModulus_apply]

/-- **The modulus character depends only on the topological groups `N(A) ⊆ P(A) ⊆ G(A)`.** Let `P'` be a parabolic
subgroup of an algebraic group `G'` over another field, and let `e` be an isomorphism from `G(A)` to the topological
group `G'(A')` that identifies `N(A)` with `N'(A')`. Then the modulus characters have the same value at elements of
`P(A)` and `P'(A')` that correspond to each other. -/
theorem modulus_congr {F' : Type} [Field F'] {G' : FiniteTypeCommHopfAlgCat.{0, 0} F'} {P' : ParabolicSubgroup G'}
    {A' : Type} [CommRing A'] [Algebra F' A'] [TopologicalSpace A'] [IsTopologicalRing A'] [LocallyCompactSpace A']
    [T1Space A'] {P : ParabolicSubgroup G} (e : Points G A ≃ₜ* Points G' A')
    (hN : ∀ x, x ∈ P.unipotentPoints A ↔ e x ∈ P'.unipotentPoints A') {p : P.points A} {p' : P'.points A'}
    (h : (p' : Points G' A') = e p) : P'.modulus A' p' = P.modulus A p := by
  refine haarModulus_congr (.mk' (e.toHomeomorph.subtype hN) fun n n' ↦ Subtype.ext (map_mul e (n : Points G A) n'))
    fun n ↦ Subtype.ext ?_
  have h₁ : e (P.conjUnipotentPoints A p n) = e p * e n * (e p)⁻¹ := by simp
  rw [coe_conjUnipotentPoints_apply, h]
  exact h₁.symm

variable (A) in
/-- The modulus character is continuous. -/
theorem continuous_modulus : Continuous (P.modulus A) :=
  continuous_haarModulus_comp (P.continuous_conjUnipotentPoints A)

/-- The modulus character is trivial on compact subgroups of `P(A)`. -/
theorem modulus_eq_one_of_isCompact {K : Subgroup (P.points A)} (hK : IsCompact (K : Set (P.points A)))
    {p : P.points A} (hp : p ∈ K) : P.modulus A p = 1 :=
  (P.modulus A).eq_one_of_mem_of_isCompact (P.continuous_modulus A) hK hp

/-- The modulus character is trivial on `N(A)`. -/
theorem modulus_eq_one_of_mem_unipotentPoints [(𝓝[{a : A | IsUnit a}] 0).NeBot] {n : P.points A}
    (hn : (n : Points G A) ∈ P.unipotentPoints A) : P.modulus A n = 1 :=
  P.map_eq_one_of_mem_unipotentPoints (P.continuous_modulus A) hn

variable (A) in
/-- The modulus character `δ_P` as a character of `M(A)`. -/
noncomputable def leviModulus : Points P.levi A →* ℝ≥0 :=
  (P.modulus A).comp (P.ofLeviGroup A)

/-- The character `leviModulus` is the restriction of the modulus character to `M(A)`. -/
theorem leviModulus_apply (m : Points P.levi A) : P.leviModulus A m = P.modulus A (P.ofLeviGroup A m) :=
  rfl

variable (A) in
/-- The modulus character is continuous as a character of `M(A)`. -/
theorem continuous_leviModulus : Continuous (P.leviModulus A) :=
  (P.continuous_modulus A).comp (P.continuous_ofLeviGroup A)

/-- The modulus character of `P(A)` is the character `leviModulus` of `M(A)`, composed with the projection. -/
@[simp]
theorem leviModulus_toLeviGroup [(𝓝[{a : A | IsUnit a}] 0).NeBot] (p : P.points A) :
    P.leviModulus A (P.toLeviGroup A p) = P.modulus A p :=
  P.map_ofLeviGroup_toLeviGroup (P.continuous_modulus A) p

/-! ### The square root -/

variable (A) in
/-- The positive square root of the modulus character, `δ_P ^ (1 / 2)`, with values in `ℂˣ`. -/
noncomputable def sqrtModulus : P.points A →* ℂˣ :=
  (((Complex.ofRealHom : ℝ →* ℂ).comp (NNReal.toRealHom : ℝ≥0 →* ℝ)).comp
    ((NNReal.sqrtHom : ℝ≥0 →* ℝ≥0).comp (P.modulus A))).toHomUnits

/-- The values of `sqrtModulus` are the positive square roots of the values of the modulus character. -/
@[simp]
theorem coe_sqrtModulus_apply (p : P.points A) : (P.sqrtModulus A p : ℂ) = Real.sqrt (P.modulus A p) :=
  congrArg Complex.ofReal (Real.coe_sqrt (x := P.modulus A p))

/-- The modulus character and its square root have the same kernel. -/
theorem sqrtModulus_eq_one_iff {p : P.points A} : P.sqrtModulus A p = 1 ↔ P.modulus A p = 1 := by
  rw [Units.ext_iff, coe_sqrtModulus_apply, Units.val_one, Complex.ofReal_eq_one, Real.sqrt_eq_one, NNReal.coe_eq_one]

/-- The square root of the modulus character is trivial on `N(A)`. -/
theorem sqrtModulus_eq_one_of_mem_unipotentPoints [(𝓝[{a : A | IsUnit a}] 0).NeBot] {n : P.points A}
    (hn : (n : Points G A) ∈ P.unipotentPoints A) : P.sqrtModulus A n = 1 :=
  P.sqrtModulus_eq_one_iff.2 (P.modulus_eq_one_of_mem_unipotentPoints hn)

variable (A) in
/-- The square root of the modulus character as a character of `M(A)`. -/
noncomputable def leviSqrtModulus : Points P.levi A →* ℂˣ :=
  (P.sqrtModulus A).comp (P.ofLeviGroup A)

/-- The values of `leviSqrtModulus` are the positive square roots of the values of `leviModulus`. -/
theorem coe_leviSqrtModulus_apply (m : Points P.levi A) :
    (P.leviSqrtModulus A m : ℂ) = Real.sqrt (P.leviModulus A m) :=
  P.coe_sqrtModulus_apply _

/-- The character `sqrtModulus` of `P(A)` is the character `leviSqrtModulus` of `M(A)`, composed with the
projection. -/
@[simp]
theorem leviSqrtModulus_toLeviGroup [(𝓝[{a : A | IsUnit a}] 0).NeBot] (p : P.points A) :
    P.leviSqrtModulus A (P.toLeviGroup A p) = P.sqrtModulus A p :=
  Units.ext <| by rw [coe_leviSqrtModulus_apply, leviModulus_toLeviGroup, coe_sqrtModulus_apply]

/-! ### Totally disconnected algebras -/

section TotallyDisconnected

variable [TotallyDisconnectedSpace A]

/-- If `A` is totally disconnected, the modulus character is TauCeti's modulus for conjugation by an element of the
normalizer of `N(A)`: the ratio of the indices of a compact open subgroup of `N(A)` and its conjugate. -/
theorem modulus_eq_conjModulus (p : P.points A) :
    P.modulus A p = ((P.unipotentPoints A).conjModulus
      (Subgroup.inclusion (P.points_le_normalizer_unipotentPoints A) p) : ℝ≥0) := by
  rw [modulus_apply, haarModulus_eq_modulus, Subgroup.conjModulus_apply, conjUnipotentPoints, MonoidHom.comp_apply,
    Subgroup.normalizerConjHom_apply]

variable (A) in
/-- If `A` is totally disconnected, the kernel of the modulus character is open. -/
theorem isOpen_ker_modulus : IsOpen ((P.modulus A).ker : Set (P.points A)) := by
  have h : Continuous (Subgroup.inclusion (P.points_le_normalizer_unipotentPoints A)) :=
    continuous_subtypeVal.subtype_mk _
  convert (P.unipotentPoints A).isOpen_ker_conjModulus.preimage h
  ext p
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, modulus_eq_conjModulus, Set.mem_preimage]
  exact_mod_cast Iff.rfl

variable (A) in
/-- If `A` is totally disconnected, the square root of the modulus character is smooth. -/
theorem isSmoothCharacter_sqrtModulus : IsSmoothCharacter (P.sqrtModulus A) := by
  rw [isSmoothCharacter_iff, show (P.sqrtModulus A).ker = (P.modulus A).ker from
    Subgroup.ext fun _ ↦ P.sqrtModulus_eq_one_iff]
  exact P.isOpen_ker_modulus A

variable (A) in
/-- If `A` is totally disconnected, the square root of the modulus character is a smooth character of `M(A)`. -/
theorem isSmoothCharacter_leviSqrtModulus : IsSmoothCharacter (P.leviSqrtModulus A) :=
  (P.isSmoothCharacter_sqrtModulus A).comp (P.continuous_ofLeviGroup A)

/-- **The modular character of a preimage.** Let `S` be a subgroup of `M(A)`, and let `T` be the group of the elements
of `P(A)` with image in `S`. Let both be locally compact, which means that they are closed. Then the modular character
of `T` is the modulus character of `P` times the modular character of `S`. -/
theorem modularCharacter_preimage {S : Subgroup (Points P.levi A)} {T : Subgroup (Points G A)} [LocallyCompactSpace S]
    [LocallyCompactSpace T] (h : ∀ g, g ∈ T ↔ ∃ hg : g ∈ P.points A, P.toLeviGroup A ⟨g, hg⟩ ∈ S) (t : T) :
    modularCharacter t = P.modulus A ⟨t, ((h t).1 t.2).1⟩ * modularCharacter (preimageProjection h t) := by
  rw [← haarModulus_conj, ← haarModulus_conj]
  exact haarModulus_eq_mul_of_range_eq_ker (isClosedEmbedding_inclusion_unipotentPoints_preimage h)
    (continuous_preimageProjection h) (isOpenQuotientMap_preimageProjection h).isOpenMap
    (range_inclusion_unipotentPoints_preimage h) (fun n ↦ Subtype.ext (by simp)) fun x ↦ by simp

/-- **The modular character of `P(A)`** is the modulus character of `P` times the modular character of `M(A)`. -/
theorem modularCharacter_eq_modulus_mul (p : P.points A) :
    modularCharacter p = P.modulus A p * modularCharacter (P.toLeviGroup A p) := by
  rw [← haarModulus_conj, ← haarModulus_conj]
  exact haarModulus_eq_mul_of_range_eq_ker (P.isClosedEmbedding_inclusion_unipotentPoints A)
    (P.continuous_toLeviGroup A) (P.isOpenQuotientMap_toLeviGroup A).isOpenMap
    (by
      ext x
      rw [P.range_inclusion_unipotentPoints A, MonoidHom.mem_ker, MonoidHom.mem_ker, P.toLeviGroup_eq_one_iff,
        P.toLevi_eq_one_iff])
    (fun n ↦ Subtype.ext (by simp)) fun x ↦ by simp

omit [TotallyDisconnectedSpace A] in
/-- If `M(A)` is commutative, for example if `P` is a Borel subgroup and `M` is a torus, then it is unimodular. -/
theorem modularCharacter_levi_eq_one_of_commute (h : ∀ m m' : Points P.levi A, Commute m m') (m : Points P.levi A) :
    modularCharacter m = 1 :=
  modularCharacter_eq_one_of_mem_center (Subgroup.mem_center_iff.2 fun m' ↦ h m' m)

/-- If `M(A)` is unimodular, the modulus character of `P` is the modular character of the group `P(A)`. -/
theorem modulus_eq_modularCharacter (h : ∀ m : Points P.levi A, modularCharacter m = 1) (p : P.points A) :
    P.modulus A p = modularCharacter p := by
  rw [modularCharacter_eq_modulus_mul, h, mul_one]

end TotallyDisconnected

end

/-! ### The product formula -/

section Adele

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-- **The product formula for the modulus character**: it is trivial on `P(F)`. -/
theorem modulus_rational (γ : P.points F) :
    P.modulus (Adele k F) (P.mapPoints (Algebra.ofId F (Adele k F)) γ) = 1 := by
  let ι := P.mapUnipotentPoints (Algebra.ofId F (Adele k F))
  have : DiscreteTopology ι.range := isDiscrete_iff_discreteTopology.1 (P.isDiscrete_range_mapUnipotentPoints k)
  have : SecondCountableTopology (Points G (Adele k F)) := PointTopology.instSecondCountableTopologyWithConv
  have : SecondCountableTopology (P.unipotentPoints (Adele k F)) := IsEmbedding.subtypeVal.secondCountableTopology
  have : ContinuousConstSMul ι.range (P.unipotentPoints (Adele k F)) := ⟨fun _ ↦ continuous_const_mul _⟩
  -- `N(F) \ N(𝔸)` is compact
  have : CompactSpace (MulAction.orbitRel.Quotient ι.range (P.unipotentPoints (Adele k F))) := by
    obtain ⟨C, hC, -, h⟩ := P.exists_isCompact_isOpen_subgroup_forall_exists_mul_mem k
    exact MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact.2
      ⟨C, hC, fun n ↦ (h n).elim fun γ hγ ↦ ⟨⟨ι γ, γ, rfl⟩, hγ⟩⟩
  -- conjugation by `γ` preserves `N(F)`
  have h (γ : P.points F) : ι.range.map (P.conjUnipotentPoints (Adele k F)
      (P.mapPoints (Algebra.ofId F (Adele k F)) γ)).toMulEquiv.toMonoidHom ≤ ι.range := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨_, (P.conjUnipotentPoints_mapPoints (Algebra.ofId F (Adele k F)) γ n).symm⟩
  refine haarModulus_eq_one_of_map_eq ι.range ((h γ).antisymm fun n hn ↦ ?_)
  refine ⟨_, h γ⁻¹ ⟨n, hn, rfl⟩, Subtype.ext ?_⟩
  simp

/-- The modulus character of `M(𝔸)` is trivial on `M(F)`. -/
theorem leviModulus_rational (m : Points P.levi F) : P.leviModulus (Adele k F) (Points.rational k P.levi m) = 1 := by
  rw [leviModulus_apply, ofLeviGroup_rational, modulus_rational]

/-- The square root of the modulus character is trivial on `P(F)`. -/
theorem sqrtModulus_rational (γ : P.points F) :
    P.sqrtModulus (Adele k F) (P.mapPoints (Algebra.ofId F (Adele k F)) γ) = 1 :=
  P.sqrtModulus_eq_one_iff.2 (P.modulus_rational k γ)

end Adele

end Functoriality.ParabolicSubgroup
