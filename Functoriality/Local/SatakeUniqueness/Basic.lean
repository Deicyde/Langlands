/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Minor
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth

/-!
# The coefficients of the Satake transform

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, let `𝒢` be a smooth model over `𝒪` of an affine
algebraic group `G` over `F`, and let `K = 𝒢(𝒪)` be the group of integral points. Let `T` be a maximal split torus of
`𝒢`, with the group `Y₀ = T.CocharacterGroup` of cocharacters and the set `T.weights` of weights. This file has the
definitions for the Satake isomorphism (`Functoriality.Local.SatakeIsomorphism`) and for the proof that the Satake
parameter of an unramified representation is unique up to conjugation (`Functoriality.Local.SatakeUniqueness.Main`).

* `T.IsDominant ψ μ`: the cocharacter `μ` is nonnegative on all weights that are positive on `ψ`. For a regular `ψ` this
  means that `μ` lies in the closed chamber of `ψ`.
* `T.weylGroup`: the relative Weyl group. It consists of the automorphisms of `Y₀` that are induced by the conjugation
  of cocharacters with elements of `K`.
* `T.modulus u ψ μ`: the value of the modulus character of `P(ψ)` at `μ(u)`.
* `cosetCount K N g t`: the number of the cosets `x K ⊆ K g K` with a representative `x ∈ t N`.
* `T.satakeCoefficient u ψ g μ`: the coefficient at `μ` of the Satake transform of the double coset `K g K` with respect
  to the Borel subgroup `P(ψ)`.

The file also has a few general facts about the cocharacters of the torus that are used in several steps of the proof:
the additivity of the sum `T.weightSum ψ` of the weights that are positive on `ψ`, the first wall on a half-line
(`MaximalSplitTorus.exists_first_wall`), and the fact that the component in `Z(ψ)` of an integral point of `P(ψ)` is
integral (`mem_integralPoints_of_mul_mem`).

## Conventions

* The groups `Y₀` and `T.CharacterGroup` are written multiplicatively, as in `Functoriality.Local.ReductiveModel.Basic`.
  So the opposite of `μ` is `μ⁻¹`, and `ψ ^ a * μ` is the sum of `a ψ` and `μ`.
* `U(ψ)` contains the root spaces of the weights that are positive on `ψ`. The conjugation with `μ(ϖ)`, for a
  uniformizer `ϖ` and a dominant `μ`, contracts `U(ψ)(F)`. So `T.modulus ϖ ψ μ`, the absolute value of the determinant
  of the adjoint action of `μ(ϖ)` on the Lie algebra of `U(ψ)`, is at most `1`. This is the modulus character in the
  definition of the principal series, `MeasureTheory.Measure.modularCharacter`.
* The cosets `x K` with `x ∈ μ(ϖ) U(ψ)(F)` belong to the convention that the functions `f` in the principal series of a
  character `χ` satisfy `f (b g) = δ(b) ^ (1/2) * χ(b) * f(g)`. As a consequence, among the cocharacters `μ` with a
  nonzero coefficient for the double coset of `lam(ϖ)`, it is the **antidominant** one for which the number of cosets is
  `1`. For example, let `G = GL₂` with `ψ = (1, 0)`, so that `U(ψ)` is the group of upper triangular unipotent matrices,
  and let `q` be the number of elements of the residue field. The double coset of `diag(ϖ, 1)` has `q` cosets for
  `μ = (1, 0)` and one coset for `μ = (0, 1)`. The modulus is `q⁻¹` and `q`, and both coefficients are `q ^ (1/2)`.

TauCeti has the Weyl group of a diagonalizable subgroup as a group of automorphisms of its *characters*
(`BialgHom.weylGroup`). In the statements here the group acts on the *cocharacters*, and the elements of `K` that induce
its automorphisms are important. So `T.weylGroup` is defined by them.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open DiagonalizableGroup (pairing)

namespace Functoriality

/-! ### Cosets in a double coset -/

/-- Let `K` and `N` be subgroups of a group `M`. The number of the left cosets of `K` that are contained in the double
coset `K g K` and have a representative in `t N`. -/
noncomputable def cosetCount {M : Type*} [Group M] (K N : Subgroup M) (g t : M) : ℕ :=
  (((↑) : M → M ⧸ K) '' (DoubleCoset.doubleCoset g K K ∩ {x | t⁻¹ * x ∈ N})).ncard

/-- A double coset of a compact open subgroup consists of finitely many left cosets. -/
theorem finite_image_doubleCoset {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {K : Subgroup M}
    (hK : IsCompact (K : Set M)) (hK' : IsOpen (K : Set M)) (g : M) :
    (((↑) : M → M ⧸ K) '' DoubleCoset.doubleCoset g K K).Finite := by
  have := QuotientGroup.discreteTopology hK'
  exact (((hK.mul isCompact_singleton).mul hK).image QuotientGroup.continuous_mk).finite_of_discrete

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}

/-- Let `m` be a point of `Z(ψ)` and let `n` be a point of `U(ψ)` over `F`. If the product `m * n` is an integral point,
then so is `m`, because it is the limit of the product. -/
theorem mem_integralPoints_of_mul_mem {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]} {m n : WithConv (H →ₐ[F] F)}
    (hm : m ∈ Cocharacter.levi F (genericCocharacter 𝒢 ψ)) (hn : n ∈ Cocharacter.unipotent F (genericCocharacter 𝒢 ψ))
    (h : m * n ∈ 𝒢.integralPoints) : m ∈ 𝒢.integralPoints := by
  have hm' := Cocharacter.levi_le_parabolic hm
  obtain ⟨hn', hlim⟩ := Cocharacter.mem_unipotent_iff.mp hn
  have h₁ : Cocharacter.limit F (genericCocharacter 𝒢 ψ) ⟨m * n, mul_mem hm' hn'⟩ = m := by
    rw [← MulMemClass.mk_mul_mk _ _ _ hm' hn', map_mul, Cocharacter.limit_of_mem_levi hm, hlim, mul_one]
  exact h₁ ▸ limit_mem_integralPoints h (mul_mem hm' hn')

namespace MaximalSplitTorus

variable (T : MaximalSplitTorus 𝒢)

/-! ### Cocharacters of the split torus -/

variable {T} in
/-- The values of the inverse of a cocharacter are the inverses of the values. -/
theorem pointsHom_generic_inv {B : Type} [CommRing B] [Algebra F B] (μ : T.CocharacterGroup) (u : Bˣ) :
    Cocharacter.pointsHom B (T.generic μ⁻¹) u = (Cocharacter.pointsHom B (T.generic μ) u)⁻¹ := by
  rw [generic_inv, Cocharacter.pointsHom_oppositeCocharacter, map_inv]

/-- The set of the weights that are positive on `ψ` is finite. -/
theorem finite_setOf_pairing_pos (ψ : T.CocharacterGroup) : {χ ∈ T.weights | 0 < pairing χ ψ}.Finite :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap).subset (Set.sep_subset _ _)

/-- The sum of the weights that are positive on `ψ` is additive. -/
theorem weightSum_mul (ψ μ μ' : T.CocharacterGroup) :
    T.weightSum ψ (μ * μ') = T.weightSum ψ μ + T.weightSum ψ μ' := by
  simp only [weightSum, DiagonalizableGroup.pairing_mul_right, mul_add]
  exact finsum_mem_add_distrib (T.finite_setOf_pairing_pos ψ)

/-- The sum of the weights that are positive on `ψ` at the inverse of a cocharacter. -/
theorem weightSum_inv (ψ μ : T.CocharacterGroup) : T.weightSum ψ μ⁻¹ = -T.weightSum ψ μ := by
  simp only [weightSum, DiagonalizableGroup.pairing_inv_right, mul_neg]
  exact finsum_mem_neg_distrib _ (T.finite_setOf_pairing_pos ψ)

variable {T} in
/-- **The first wall on a half-line.** Let `E` be a finite nonempty set of characters that have opposite signs on `ψ`
and on `μ`. Then for some positive integers `a` and `b` the cocharacter `lam`, the sum of `a ψ` and `b μ`, vanishes on
an element of `E`, and no element of `E` has opposite signs on `ψ` and on `lam`. In the proof `lam` is a multiple of the
first point of the half-line from `ψ` in the direction of `μ` on which an element of `E` vanishes. -/
theorem exists_first_wall {ψ μ : T.CocharacterGroup} {E : Set T.CharacterGroup} (hE : E.Finite) (hE' : E.Nonempty)
    (h : ∀ χ ∈ E, 0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ) :
    ∃ lam : T.CocharacterGroup, ∃ a > (0 : ℤ), ∃ b > (0 : ℤ),
      (∀ χ, pairing χ lam = a * pairing χ ψ + b * pairing χ μ) ∧ (∃ χ ∈ E, pairing χ lam = 0) ∧
        ∀ χ ∈ E, 0 ≤ pairing χ ψ * pairing χ lam := by
  obtain ⟨χ₀, hχ₀, hmin⟩ := Set.exists_min_image E (fun χ ↦ (|pairing χ ψ| : ℚ) / |pairing χ μ|) hE hE'
  have hψ {χ} (hχ : χ ∈ E) : 0 < |pairing χ ψ| := abs_pos.mpr (by have := h χ hχ; omega)
  have hμ {χ} (hχ : χ ∈ E) : 0 < |pairing χ μ| := abs_pos.mpr (by have := h χ hχ; omega)
  have hlam (χ : T.CharacterGroup) : pairing χ (ψ ^ |pairing χ₀ μ| * μ ^ |pairing χ₀ ψ|) =
      |pairing χ₀ μ| * pairing χ ψ + |pairing χ₀ ψ| * pairing χ μ := by
    simp only [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
  refine ⟨_, _, hμ hχ₀, _, hψ hχ₀, hlam, ⟨χ₀, hχ₀, ?_⟩, fun χ hχ ↦ ?_⟩
  · rw [hlam]
    rcases h χ₀ hχ₀ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_pos h₁, abs_of_neg h₂]
      ring
    · rw [abs_of_neg h₁, abs_of_pos h₂]
      ring
  · -- `χ` does not vanish before `χ₀`
    have h₁ := hmin χ hχ
    rw [div_le_div_iff₀ (by exact_mod_cast hμ hχ₀) (by exact_mod_cast hμ hχ)] at h₁
    replace h₁ : |pairing χ₀ ψ| * |pairing χ μ| ≤ |pairing χ ψ| * |pairing χ₀ μ| := by exact_mod_cast h₁
    rw [hlam]
    rcases h χ hχ with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
    · rw [abs_of_pos h₂, abs_of_neg h₃] at h₁
      exact mul_nonneg h₂.le (by linarith)
    · rw [abs_of_neg h₂, abs_of_pos h₃] at h₁
      exact mul_nonneg_of_nonpos_of_nonpos h₂.le (by linarith)

/-! ### Dominant cocharacters and the relative Weyl group -/

/-- The cocharacter `μ` is **dominant** for `ψ` if its pairings with the weights that are positive on `ψ` are
nonnegative. If `ψ` is regular, this means that `μ` lies in the closed chamber of `ψ`. -/
def IsDominant (ψ μ : T.CocharacterGroup) : Prop :=
  ∀ χ ∈ T.weights, 0 < pairing χ ψ → 0 ≤ pairing χ μ

/-- The **relative Weyl group**: the automorphisms `w` of the group of cocharacters of the split torus that are induced
by the conjugation with an integral point `n` of the group, `n μ n⁻¹ = w μ`. -/
def weylGroup : Subgroup (MulAut T.CocharacterGroup) where
  carrier := {w | ∃ n ∈ 𝒢.integralPoints, ∀ μ : T.CocharacterGroup,
    (T.generic μ).conjCocharacter n = T.generic (w μ)}
  mul_mem' := by
    rintro w w' ⟨n, hn, h⟩ ⟨n', hn', h'⟩
    exact ⟨n * n', mul_mem hn hn', fun μ ↦ by
      rw [MulAut.mul_apply, ← h, ← h', BialgHom.conjCocharacter_conjCocharacter]⟩
  one_mem' := ⟨1, one_mem _, fun μ ↦ BialgHom.conjCocharacter_one _⟩
  inv_mem' := by
    rintro w ⟨n, hn, h⟩
    refine ⟨n⁻¹, inv_mem hn, fun μ ↦ ?_⟩
    have h' := h (w⁻¹ μ)
    rw [MulAut.apply_inv_self] at h'
    rw [← h', BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one]

/-- An automorphism of the group of cocharacters belongs to the relative Weyl group if and only if it is induced by the
conjugation with an integral point. -/
theorem mem_weylGroup_iff {w : MulAut T.CocharacterGroup} : w ∈ T.weylGroup ↔
    ∃ n ∈ 𝒢.integralPoints, ∀ μ : T.CocharacterGroup, (T.generic μ).conjCocharacter n = T.generic (w μ) :=
  Iff.rfl

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable {T} in
/-- If `μ` is dominant for a regular cocharacter `ψ`, then `P(ψ)` is contained in `P(μ)`. The inclusion is stated for
the ideals that define these subgroups. -/
theorem IsDominant.parabolicDefiningHopfIdeal_le (h𝒢 : 𝒢.IsReductive) {ψ μ : T.CocharacterGroup}
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hμ : T.IsDominant ψ μ) :
    Cocharacter.parabolicDefiningHopfIdeal (T.generic μ) ≤ Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ) := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap,
    BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff, T.nontrivialAdjointWeights_genericMap]
  exact fun χ hχ h ↦ hμ χ hχ (h.lt_of_ne' ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ))

/-! ### The Satake transform -/

/-- The **modulus character** of `P(ψ)` at the point `μ(u)` of the split torus: the absolute value of the determinant
of the adjoint action of `μ(u)` on the Lie algebra of `U(ψ)`. -/
noncomputable def modulus (u : Fˣ) (ψ μ : T.CocharacterGroup) : ℝ :=
  ((normalizedAbsoluteValue F u : ℚ≥0) : ℝ) ^ T.weightSum ψ μ

/-- The values of the modulus character are positive. -/
theorem modulus_pos (u : Fˣ) (ψ μ : T.CocharacterGroup) : 0 < T.modulus u ψ μ :=
  zpow_pos (NNRat.cast_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr u.ne_zero))) _

/-- The modulus character is multiplicative. -/
theorem modulus_mul (u : Fˣ) (ψ μ μ' : T.CocharacterGroup) :
    T.modulus u ψ (μ * μ') = T.modulus u ψ μ * T.modulus u ψ μ' := by
  rw [modulus, weightSum_mul, zpow_add₀ (NNRat.cast_ne_zero.mpr ((map_ne_zero _).mpr u.ne_zero)), modulus, modulus]

/-- The modulus character has the value `1` at `1`. -/
theorem modulus_one (u : Fˣ) (ψ : T.CocharacterGroup) : T.modulus u ψ 1 = 1 := by
  simpa [(T.modulus_pos u ψ 1).ne'] using T.modulus_mul u ψ 1 1

/-- The **coefficient of the Satake transform** of the double coset `K g K` at the cocharacter `μ`, for the group
`K` of integral points and the Borel subgroup `P(ψ)`, where `u` is a uniformizer:
`δ(μ(u)) ^ (1 / 2)` times the number of the cosets `x K` in `K g K` with `x ∈ μ(u) U(ψ)(F)`. -/
noncomputable def satakeCoefficient (u : Fˣ) (ψ : T.CocharacterGroup) (g : WithConv (H →ₐ[F] F))
    (μ : T.CocharacterGroup) : ℝ :=
  Real.sqrt (T.modulus u ψ μ) * cosetCount 𝒢.integralPoints (Cocharacter.unipotent F (T.generic ψ)) g
    (Cocharacter.pointsHom F (T.generic μ) u)

end MaximalSplitTorus

end Functoriality
