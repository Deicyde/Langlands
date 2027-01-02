/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import Functoriality.Automorphic.NormCharacter
public import Functoriality.Automorphic.ParabolicInduction
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Group.PiLex
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite

/-!
# Eisenstein series over a global function field and their rational continuation

Let `G` be an affine algebraic group over a global function field `F/k`, and let `P` be a parabolic subgroup of `G`
with unipotent subgroup `N` and Levi quotient `M = P.levi`.

## Eisenstein series

For a function `φ : G(𝔸) → ℂ` that is left invariant under `P(F)` — for instance, a function in
`P.inducedFunctions σ` where `σ` consists of cusp forms on `M(𝔸)` — the **Eisenstein series** of `φ` along `P`
is the sum over the right cosets `P(F) \ G(F)`:

  `E(g, φ) = ∑_{γ ∈ P(F) \ G(F)} φ(γ g)`.

As in `Functoriality.Automorphic.ConstantTerm`, Mathlib's quotient `Points G F ⧸ P.points F` is the space of left
cosets `γ P(F)`, so `γ.out⁻¹` runs over representatives of `P(F) \ G(F)`. The series is defined unconditionally via
`tsum` (`ParabolicSubgroup.eisensteinSeries`), paired with the convergence predicate
`ParabolicSubgroup.EisensteinSeriesSummable`. For left `P(F)`-invariant `φ` it is left `G(F)`-invariant
(`eisensteinSeries_rational_mul`), commutes with right translation (`eisensteinSeries_rightTranslation`), preserves
smoothness (`eisensteinSeries_mem_smoothVectors`), and reduces to `φ` when `P = ⊤` (`eisensteinSeries_top`).

## Torus of unramified twists and algebraic families of sections

Over a global function field, the norm characters `normCharacters k M` of `M(𝔸)` are precisely the characters
factoring through the degree lattice `Λ_M = (Points.degree k M).range`, a finitely generated torsion-free abelian
group. Its complex group algebra `unramifiedTwistRing k M = MonoidAlgebra ℂ Λ_M` is a commutative domain
(`isDomain_unramifiedTwistRing`), isomorphic to a Laurent polynomial ring `ℂ[t₁±¹, …, tᵣ±¹]`, whose complex
points `unramifiedTwistRing k M →ₐ[ℂ] ℂ` correspond to `normCharacters k M` (`normCharacterOfAlgHom`).

To avoid choosing a maximal compact subgroup and an Iwasawa decomposition in the definition, we model the
algebraic family of induced sections directly as the `R_M`-submodule `P.inducedFamily k σ` of functions
`Φ : G(𝔸) → R_M` that are smooth, left `N(𝔸)`-invariant, and whose normalized Levi restriction
`m ↦ δ_P(m) ^ (-1 / 2) • [deg m]⁻¹ * Φ(m g)` has finite support in `Λ_M` (uniformly in `m`) with every
coefficient function in `σ`. Evaluating `Φ` at a complex point `z : R_M →ₐ[ℂ] ℂ` yields a section
`evalSection z Φ : G(𝔸) → ℂ` (`evalSection`). When `σ` consists of left `M(F)`-invariant functions, every
`Φ ∈ P.inducedFamily k σ` is already left `P(F)`-invariant (`apply_rational_mul_of_mem_inducedFamily`).

## Rational continuation

For connected reductive `G` and an irreducible cuspidal subrepresentation `σ ≤ cuspForms k M`, the theorem
`ParabolicSubgroup.existsUnique_eisensteinContinuation` states the rational continuation theorem of
Bernstein–Lapid (2022) and Morris (1982): the Eisenstein series extends uniquely from a Zariski-dense region of
convergence `Ω` to an `R_M`-linear, `G(𝔸)`-equivariant map into `G(𝔸) → FractionRing R_M` whose values are left
`G(F)`-invariant and admit a single nonzero common denominator `d ∈ R_M` at every compact open level `K`. The
algebraic uniqueness principle in Bernstein–Lapid's proof is proved in
`Functoriality.existsUnique_linearMap_of_specializations`.

## References

* J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, 2022, arXiv:1911.02342,
  Theorem 2.3, Theorem 3.2, and §9.
* L. E. Morris, *Eisenstein series for reductive groups over global function fields I. The cusp form case*,
  Canad. J. Math. 34 (1982), 91–168.
-/

@[expose] public section

open TauCeti Topology
open scoped NNReal PlaceCompletionExtension Pointwise RestrictedProduct TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-! ### The Eisenstein series of a function on `G(𝔸)` -/

namespace ParabolicSubgroup

variable (k) in
/-- The **Eisenstein series** of a function `φ : G(𝔸) → ℂ` along a parabolic subgroup `P`: the sum
`E(g, φ) = ∑_{γ ∈ P(F) \ G(F)} φ(γ g)`. Here `γ : Points G F ⧸ P.points F` runs over the left cosets
`γ P(F)`, so `γ.out⁻¹` runs over representatives of the right cosets `P(F) \ G(F)`. The value is meaningful
when the series converges (`EisensteinSeriesSummable`) and `φ` is left invariant under `P(F)`. -/
noncomputable def eisensteinSeries (P : ParabolicSubgroup G) (φ : Points G (Adele k F) → ℂ)
    (g : Points G (Adele k F)) : ℂ :=
  ∑' γ : Points G F ⧸ P.points F, φ (Points.rational k G γ.out⁻¹ * g)

variable (k) in
/-- Convergence of the Eisenstein series `P.eisensteinSeries k φ g`: the terms over `P(F) \ G(F)` are unconditionally
summable. -/
def EisensteinSeriesSummable (P : ParabolicSubgroup G) (φ : Points G (Adele k F) → ℂ)
    (g : Points G (Adele k F)) : Prop :=
  Summable fun γ : Points G F ⧸ P.points F ↦ φ (Points.rational k G γ.out⁻¹ * g)

/-- The value of the Eisenstein series at `g`. -/
theorem eisensteinSeries_apply (P : ParabolicSubgroup G) (φ : Points G (Adele k F) → ℂ)
    (g : Points G (Adele k F)) :
    P.eisensteinSeries k φ g = ∑' γ : Points G F ⧸ P.points F, φ (Points.rational k G γ.out⁻¹ * g) :=
  rfl

/-- If `φ` is left `P(F)`-invariant, then `φ(γ⁻¹ g)` depends only on the left coset `γ P(F)`. -/
theorem apply_rational_inv_mul_eq_of_mk_eq {P : ParabolicSubgroup G} {φ : Points G (Adele k F) → ℂ}
    (hφ : ∀ p ∈ P.points F, ∀ x, φ (Points.rational k G p * x) = φ x) {γ₁ γ₂ : Points G F}
    (hγ : (γ₁ : Points G F ⧸ P.points F) = (γ₂ : Points G F ⧸ P.points F)) (g : Points G (Adele k F)) :
    φ (Points.rational k G γ₁⁻¹ * g) = φ (Points.rational k G γ₂⁻¹ * g) := by
  have hp : γ₁⁻¹ * γ₂ ∈ P.points F := QuotientGroup.eq.1 hγ
  have hmul : γ₁⁻¹ = (γ₁⁻¹ * γ₂) * γ₂⁻¹ := by group
  rw [hmul, map_mul, mul_assoc, hφ _ hp]

/-- **Left `G(F)`-invariance of Eisenstein series.** If `φ` is left invariant under `P(F)`, then its Eisenstein series
along `P` is left invariant under `G(F)`. -/
theorem eisensteinSeries_rational_mul {P : ParabolicSubgroup G} {φ : Points G (Adele k F) → ℂ}
    (hφ : ∀ p ∈ P.points F, ∀ x, φ (Points.rational k G p * x) = φ x) (δ : Points G F)
    (g : Points G (Adele k F)) :
    P.eisensteinSeries k φ (Points.rational k G δ * g) = P.eisensteinSeries k φ g := by
  rw [eisensteinSeries_apply, eisensteinSeries_apply]
  refine (tsum_congr fun q ↦ ?_).trans ((MulAction.toPerm δ⁻¹).tsum_eq
    fun q : Points G F ⧸ P.points F ↦ φ (Points.rational k G q.out⁻¹ * g))
  rw [← mul_assoc, ← map_mul]
  have hmk :
      ((δ⁻¹ * q.out : Points G F) : Points G F ⧸ P.points F) = ((δ⁻¹ • q).out : Points G F ⧸ P.points F) := by
    change δ⁻¹ • (q.out : Points G F ⧸ P.points F) = ((δ⁻¹ • q).out : Points G F ⧸ P.points F)
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
  simpa [mul_inv_rev, inv_inv] using apply_rational_inv_mul_eq_of_mk_eq hφ hmk g

/-- **Equivariance under right translation.** The Eisenstein series commutes with right translation by `G(𝔸)`. -/
theorem eisensteinSeries_rightTranslation (P : ParabolicSubgroup G) (φ : Points G (Adele k F) → ℂ)
    (h : Points G (Adele k F)) :
    P.eisensteinSeries k (rightTranslation _ h φ) = rightTranslation _ h (P.eisensteinSeries k φ) :=
  funext fun g ↦ tsum_congr fun _ ↦ congrArg φ (mul_assoc _ g h)

/-- The Eisenstein series of the zero function is zero. -/
@[simp]
theorem eisensteinSeries_zero (P : ParabolicSubgroup G) :
    P.eisensteinSeries k (0 : Points G (Adele k F) → ℂ) = 0 :=
  funext fun _ ↦ tsum_zero

/-- The Eisenstein series is homogeneous in the section. -/
theorem eisensteinSeries_smul (P : ParabolicSubgroup G) (c : ℂ) (φ : Points G (Adele k F) → ℂ) :
    P.eisensteinSeries k (c • φ) = c • P.eisensteinSeries k φ :=
  funext fun _ ↦ tsum_mul_left

/-- The Eisenstein series is additive where both series converge. -/
theorem eisensteinSeries_add {P : ParabolicSubgroup G} {φ ψ : Points G (Adele k F) → ℂ} {g : Points G (Adele k F)}
    (hφ : P.EisensteinSeriesSummable k φ g) (hψ : P.EisensteinSeriesSummable k ψ g) :
    P.eisensteinSeries k (φ + ψ) g = P.eisensteinSeries k φ g + P.eisensteinSeries k ψ g :=
  hφ.tsum_add hψ

/-- The Eisenstein series of a smooth function is smooth. -/
theorem eisensteinSeries_mem_smoothVectors {P : ParabolicSubgroup G} {φ : Points G (Adele k F) → ℂ}
    (hφ : φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors) :
    P.eisensteinSeries k φ ∈ (rightTranslation (Points G (Adele k F))).smoothVectors := by
  obtain ⟨U, hU⟩ := mem_smoothVectors_rightTranslation_iff.1 hφ
  refine mem_smoothVectors_rightTranslation_iff.2 ⟨U, fun u hu g ↦ ?_⟩
  rw [← rightTranslation_apply u g (P.eisensteinSeries k φ), ← eisensteinSeries_rightTranslation]
  exact congrFun (congrArg (P.eisensteinSeries k) (funext (hU u hu))) g

/-- For `P = G` (`P = ⊤`), the Eisenstein series is always summable (a single term). -/
theorem eisensteinSeriesSummable_top (φ : Points G (Adele k F) → ℂ) (g : Points G (Adele k F)) :
    (⊤ : ParabolicSubgroup G).EisensteinSeriesSummable k φ g := by
  have : Subsingleton (Points G F ⧸ (⊤ : ParabolicSubgroup G).points F) := by
    rw [points_top]
    exact QuotientGroup.subsingleton_quotient_top
  let q₀ : Points G F ⧸ (⊤ : ParabolicSubgroup G).points F := (1 : Points G F)
  exact (hasSum_single q₀ fun q hq ↦ (hq (Subsingleton.elim q q₀)).elim).summable

/-- **Trivial parabolic case `P = G`.** If `φ` is left `G(F)`-invariant, then the Eisenstein series along `⊤` is `φ`
itself. -/
theorem eisensteinSeries_top {φ : Points G (Adele k F) → ℂ}
    (hφ : ∀ (γ : Points G F) (x : Points G (Adele k F)), φ (Points.rational k G γ * x) = φ x) :
    (⊤ : ParabolicSubgroup G).eisensteinSeries k φ = φ := by
  have : Subsingleton (Points G F ⧸ (⊤ : ParabolicSubgroup G).points F) := by
    rw [points_top]
    exact QuotientGroup.subsingleton_quotient_top
  let q₀ : Points G F ⧸ (⊤ : ParabolicSubgroup G).points F := (1 : Points G F)
  funext g
  rw [eisensteinSeries_apply, tsum_eq_single q₀ fun q hq ↦ (hq (Subsingleton.elim q q₀)).elim]
  exact hφ _ g

end ParabolicSubgroup

/-! ### The torus of unramified twists -/

variable (k G) in
/-- The **coordinate ring of the complex torus of unramified twists** of `G(𝔸)`: the complex group algebra
`ℂ[Λ_G]` of the degree lattice `Λ_G = (Points.degree k G).range`. It is isomorphic to a Laurent polynomial ring
`ℂ[t₁±¹, …, tᵣ±¹]` whose complex points are the norm characters `normCharacters k G`. -/
abbrev unramifiedTwistRing : Type :=
  MonoidAlgebra ℂ (Points.degree k G).range

/-- The coordinate ring of the torus of unramified twists is a domain. -/
instance isDomain_unramifiedTwistRing : IsDomain (unramifiedTwistRing k G) := by
  obtain ⟨s, hs, hfin⟩ := (Group.fg_iff (G := GroupLike F G.obj)).1 inferInstance
  have : Fintype s := hfin.fintype
  -- Embed `(Points.degree k G).range` into `Multiplicative (Lex (Fin (Fintype.card s) → ℤ))`
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let ι : (Points.degree k G).range →* Multiplicative (Lex (Fin (Fintype.card s) → ℤ)) :=
    { toFun := fun d ↦ Multiplicative.ofAdd (toLex fun i ↦ Multiplicative.toAdd (d.1 (e i).1))
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext i
        rfl
      map_mul' := fun d₁ d₂ ↦ by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext i
        simp only [toAdd_ofAdd, ofLex_toLex, Subgroup.coe_mul, mul_apply, toAdd_mul]
        rfl }
  have hι : Function.Injective ι := by
    intro d₁ d₂ h
    apply Subtype.ext
    refine MonoidHom.eq_of_eqOn_dense hs fun χ hχ ↦ ?_
    have h' : Multiplicative.toAdd (d₁.1 χ) = Multiplicative.toAdd (d₂.1 χ) := by
      simpa [ι] using congrFun (congrArg (fun x ↦ ofLex (Multiplicative.toAdd x)) h) (e.symm ⟨χ, hχ⟩)
    exact Multiplicative.toAdd.injective h'
  have hinj : Function.Injective (MonoidAlgebra.mapDomainRingHom ℂ ι) :=
    MonoidAlgebra.mapDomain_injective hι
  exact hinj.isDomain

variable (k G) in
/-- A complex point `z : unramifiedTwistRing k G →ₐ[ℂ] ℂ` of the torus of unramified twists defines a
character of `G(𝔸)` by `g ↦ z([degree(g)])`. -/
noncomputable def normCharacterOfAlgHom (z : unramifiedTwistRing k G →ₐ[ℂ] ℂ) :
    Points G (Adele k F) →* ℂˣ :=
  let u : (Points.degree k G).range →* (unramifiedTwistRing k G)ˣ :=
    { toFun := fun d ↦
        { val := MonoidAlgebra.single d (1 : ℂ)
          inv := MonoidAlgebra.single d⁻¹ (1 : ℂ)
          val_inv := by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
          inv_val := by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] }
      map_one' := Units.ext (by rfl)
      map_mul' := fun d₁ d₂ ↦ Units.ext (by simp [MonoidAlgebra.single_mul_single]) }
  ((Units.map z.toMonoidHom).comp u).comp (Points.degree k G).rangeRestrict

/-- The value of `normCharacterOfAlgHom` at `g` is `z([degree(g)])`. -/
@[simp]
theorem coe_normCharacterOfAlgHom_apply (z : unramifiedTwistRing k G →ₐ[ℂ] ℂ) (g : Points G (Adele k F)) :
    (normCharacterOfAlgHom k G z g : ℂ) =
      z (MonoidAlgebra.single (⟨Points.degree k G g, g, rfl⟩ : (Points.degree k G).range) (1 : ℂ)) :=
  rfl

/-- Every complex point of `unramifiedTwistRing k G` yields a norm character of `G(𝔸)`. -/
theorem normCharacterOfAlgHom_mem_normCharacters (z : unramifiedTwistRing k G →ₐ[ℂ] ℂ) :
    normCharacterOfAlgHom k G z ∈ normCharacters k G := by
  rw [mem_normCharacters_iff_ker_degree_le]
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  apply Units.ext
  rw [coe_normCharacterOfAlgHom_apply, Units.val_one]
  have h1 : (⟨Points.degree k G g, g, rfl⟩ : (Points.degree k G).range) = 1 := Subtype.ext hg
  rw [h1]
  exact map_one z

/-! ### Algebraic families of induced sections -/

namespace ParabolicSubgroup

variable (k) in
/-- For a function `Φ : G(𝔸) → R_M` and `g ∈ G(𝔸)`, the normalized and degree-shifted Levi restriction
`m ↦ δ_P(m) ^ (-1 / 2) • [deg m]⁻¹ * Φ(m g)`. -/
noncomputable def leviFamily (P : ParabolicSubgroup G) (g : Points G (Adele k F))
    (Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi) (m : Points P.levi (Adele k F)) :
    unramifiedTwistRing k P.levi :=
  (Real.sqrt (P.leviModulus (Adele k F) m) : ℂ)⁻¹ •
    (MonoidAlgebra.single ((Points.degree k P.levi).rangeRestrict m)⁻¹ (1 : ℂ) *
      Φ (P.ofLeviGroup (Adele k F) m * g))

/-- `leviFamily` is additive in `Φ`. -/
theorem leviFamily_add (P : ParabolicSubgroup G) (g : Points G (Adele k F))
    (Φ Ψ : Points G (Adele k F) → unramifiedTwistRing k P.levi) (m : Points P.levi (Adele k F)) :
    P.leviFamily k g (Φ + Ψ) m = P.leviFamily k g Φ m + P.leviFamily k g Ψ m := by
  simp [leviFamily, mul_add, smul_add]

/-- `leviFamily` is `R_M`-linear in `Φ`. -/
theorem leviFamily_smul (P : ParabolicSubgroup G) (g : Points G (Adele k F)) (r : unramifiedTwistRing k P.levi)
    (Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi) (m : Points P.levi (Adele k F)) :
    P.leviFamily k g (r • Φ) m = r * P.leviFamily k g Φ m := by
  simp only [leviFamily, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  rw [← mul_assoc, mul_comm (MonoidAlgebra.single _ _) r, mul_assoc]

/-- `leviFamily` at `m = 1` recovers `Φ g`. -/
@[simp]
theorem leviFamily_one (P : ParabolicSubgroup G) (g : Points G (Adele k F))
    (Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi) :
    P.leviFamily k g Φ 1 = Φ g := by
  simp [leviFamily, ← MonoidAlgebra.one_def]

variable (k) in
/-- **Algebraic family of induced sections** `I_P(σ)` over `R_M = unramifiedTwistRing k P.levi`.

For a subrepresentation `σ` of functions on `M(𝔸)`, this is the `R_M`-submodule of functions
`Φ : G(𝔸) → R_M` that are right invariant under an open subgroup of `G(𝔸)`, left invariant under `N(𝔸)`,
and such that for every `g ∈ G(𝔸)`, the normalized degree-shifted Levi restriction
`m ↦ P.leviFamily k g Φ m` has support contained in a finite subset of `Λ_M` independent of `m`, with every
coefficient function `m ↦ (P.leviFamily k g Φ m).coeff μ` lying in `σ`. -/
noncomputable def inducedFamily (P : ParabolicSubgroup G)
    (σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))) :
    Submodule (unramifiedTwistRing k P.levi) (Points G (Adele k F) → unramifiedTwistRing k P.levi) where
  carrier := {Φ |
    (∃ U : OpenSubgroup (Points G (Adele k F)), ∀ u ∈ U, ∀ g, Φ (g * u) = Φ g) ∧
    (∀ n ∈ P.unipotentPoints (Adele k F), ∀ g, Φ (n * g) = Φ g) ∧
    ∀ g, (∃ S : Finset (Points.degree k P.levi).range, ∀ m, (P.leviFamily k g Φ m).coeff.support ⊆ S) ∧
      ∀ μ, (fun m ↦ (P.leviFamily k g Φ m).coeff μ) ∈ σ}
  zero_mem' := by
    refine ⟨⟨⊤, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl, fun g ↦ ⟨⟨∅, fun m ↦ ?_⟩, fun μ ↦ ?_⟩⟩
    · simp [leviFamily]
    · have h0 : (fun m ↦ (P.leviFamily k g 0 m).coeff μ) = 0 := by ext m; simp [leviFamily]
      rw [h0]
      exact σ.toSubmodule.zero_mem
  add_mem' := by
    rintro Φ Ψ ⟨⟨U₁, hU₁⟩, hN₁, hL₁⟩ ⟨⟨U₂, hU₂⟩, hN₂, hL₂⟩
    refine ⟨⟨U₁ ⊓ U₂, fun u hu g ↦ by simp [hU₁ u hu.1, hU₂ u hu.2]⟩,
      fun n hn g ↦ by simp [hN₁ n hn, hN₂ n hn], fun g ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨S₁, hS₁⟩ := (hL₁ g).1
      obtain ⟨S₂, hS₂⟩ := (hL₂ g).1
      classical
      refine ⟨S₁ ∪ S₂, fun m x hx ↦ ?_⟩
      rw [leviFamily_add, MonoidAlgebra.coeff_add] at hx
      exact Finset.mem_union.2
        ((Finset.mem_union.1 (Finsupp.support_add hx)).imp (fun h ↦ hS₁ m h) (fun h ↦ hS₂ m h))
    · intro μ
      have hfun : (fun m ↦ (P.leviFamily k g (Φ + Ψ) m).coeff μ) =
          (fun m ↦ (P.leviFamily k g Φ m).coeff μ) + (fun m ↦ (P.leviFamily k g Ψ m).coeff μ) := by
        ext m
        simp [leviFamily_add]
      rw [hfun]
      exact σ.toSubmodule.add_mem ((hL₁ g).2 μ) ((hL₂ g).2 μ)
  smul_mem' := by
    rintro r Φ ⟨⟨U, hU⟩, hN, hL⟩
    refine ⟨⟨U, fun u hu g ↦ by simp [hU u hu]⟩, fun n hn g ↦ by simp [hN n hn], fun g ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨S, hS⟩ := (hL g).1
      classical
      refine ⟨r.coeff.support * S, fun m x hx ↦ ?_⟩
      rw [leviFamily_smul] at hx
      have hmul := MonoidAlgebra.support_coeff_mul_subset r (P.leviFamily k g Φ m) hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hmul
      exact Finset.mem_mul.2 ⟨a, ha, b, hS m hb, rfl⟩
    · intro μ
      classical
      have hfun : (fun m ↦ (P.leviFamily k g (r • Φ) m).coeff μ) =
          ∑ a ∈ r.coeff.support, r.coeff a • (fun m ↦ (P.leviFamily k g Φ m).coeff (a⁻¹ * μ)) := by
        ext m
        rw [leviFamily_smul, Finset.sum_apply, MonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, Finsupp.sum_eq_single (a⁻¹ * μ)]
        · simp
        · intro b _ hb
          have hne : a * b ≠ μ := fun h ↦ hb (eq_inv_mul_of_mul_eq h)
          simp [hne]
        · intro _
          simp
      rw [hfun]
      exact σ.toSubmodule.sum_mem fun a _ ↦ σ.toSubmodule.smul_mem (r.coeff a) ((hL g).2 (a⁻¹ * μ))

/-- The space `inducedFamily` is stable under right translation by `G(𝔸)`. -/
theorem rightTranslation_mem_inducedFamily {P : ParabolicSubgroup G}
    {σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))}
    {Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi} (hΦ : Φ ∈ P.inducedFamily k σ)
    (h : Points G (Adele k F)) : (fun g ↦ Φ (g * h)) ∈ P.inducedFamily k σ := by
  obtain ⟨⟨U, hU⟩, hN, hL⟩ := hΦ
  let conjHom : Points G (Adele k F) →* Points G (Adele k F) := (MulAut.conj h⁻¹).toMonoidHom
  have hcont : Continuous conjHom := by
    change Continuous fun x : Points G (Adele k F) ↦ h⁻¹ * x * h⁻¹⁻¹
    fun_prop
  refine ⟨⟨U.comap conjHom hcont, fun u hu g ↦ ?_⟩, fun n hn g ↦ ?_, fun g ↦ ?_⟩
  · have hu' : h⁻¹ * u * h ∈ U := by simpa [conjHom] using hu
    have hmul : g * u * h = (g * h) * (h⁻¹ * u * h) := by group
    dsimp only
    rw [hmul, hU _ hu']
  · dsimp only
    rw [mul_assoc, hN n hn]
  · have hlev (m) : P.leviFamily k g (fun x ↦ Φ (x * h)) m = P.leviFamily k (g * h) Φ m := by
      simp [leviFamily, mul_assoc]
    simpa only [hlev] using hL (g * h)

/-- **Left `P(F)`-invariance of algebraic induced sections.** If the functions in `σ` are left invariant under `M(F)`,
then every section `Φ ∈ P.inducedFamily k σ` is left invariant under `P(F)`. -/
theorem apply_rational_mul_of_mem_inducedFamily {P : ParabolicSubgroup G}
    {σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))}
    (hσ : ∀ f ∈ σ, ∀ (γ : Points P.levi F) (m : Points P.levi (Adele k F)),
      f (Points.rational k P.levi γ * m) = f m)
    {Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi} (hΦ : Φ ∈ P.inducedFamily k σ)
    {γ : Points G F} (hγ : γ ∈ P.points F) (g : Points G (Adele k F)) :
    Φ (Points.rational k G γ * g) = Φ g := by
  let p : P.points (Adele k F) := P.mapPoints (Algebra.ofId F (Adele k F)) ⟨γ, hγ⟩
  let mF : Points P.levi F := P.toLeviGroup F ⟨γ, hγ⟩
  let mA : Points P.levi (Adele k F) := Points.rational k P.levi mF
  have hmA : P.toLeviGroup (Adele k F) p = mA := P.toLeviGroup_rational ⟨γ, hγ⟩
  let nP : P.points (Adele k F) := p * (P.ofLeviGroup (Adele k F) mA)⁻¹
  have hn : (nP : Points G (Adele k F)) ∈ P.unipotentPoints (Adele k F) := by
    refine P.toLeviGroup_eq_one_iff.1 ?_
    simp [nP, hmA]
  have hsplit : Points.rational k G γ * g = (nP : Points G (Adele k F)) * (P.ofLeviGroup (Adele k F) mA * g) := by
    simp [nP, p, P.coe_mapPoints_rational, mul_assoc]
  rw [hsplit, hΦ.2.1 nP hn]
  have hmod : P.leviModulus (Adele k F) mA = 1 := by
    rw [P.leviModulus_apply mA, P.ofLeviGroup_rational, P.modulus_rational k]
  have hdeg : (Points.degree k P.levi).rangeRestrict mA = 1 :=
    Subtype.ext (Points.degree_rational mF)
  have hlev : P.leviFamily k g Φ mA = Φ (P.ofLeviGroup (Adele k F) mA * g) := by
    simp [leviFamily, hmod, hdeg, ← MonoidAlgebra.one_def]
  rw [← hlev, ← P.leviFamily_one g Φ]
  apply MonoidAlgebra.ext
  ext μ
  simpa [mA] using hσ _ ((hΦ.2.2 g).2 μ) mF 1

/-- Specialization of an `R_M`-valued section `Φ : G(𝔸) → R_M` at a complex point `z : R_M →ₐ[ℂ] ℂ` of the
torus of unramified twists. -/
def evalSection {P : ParabolicSubgroup G} (z : unramifiedTwistRing k P.levi →ₐ[ℂ] ℂ)
    (Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi) (g : Points G (Adele k F)) : ℂ :=
  z (Φ g)

/-- The value of `evalSection` at `g`. -/
@[simp]
theorem evalSection_apply {P : ParabolicSubgroup G} (z : unramifiedTwistRing k P.levi →ₐ[ℂ] ℂ)
    (Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi) (g : Points G (Adele k F)) :
    evalSection z Φ g = z (Φ g) :=
  rfl

/-- If `σ` consists of left `M(F)`-invariant functions, then every specialization `evalSection z Φ` of
`Φ ∈ P.inducedFamily k σ` is left `P(F)`-invariant. -/
theorem evalSection_rational_mul_of_mem_inducedFamily {P : ParabolicSubgroup G}
    {σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))}
    (hσ : ∀ f ∈ σ, ∀ (γ : Points P.levi F) (m : Points P.levi (Adele k F)),
      f (Points.rational k P.levi γ * m) = f m)
    (z : unramifiedTwistRing k P.levi →ₐ[ℂ] ℂ)
    {Φ : Points G (Adele k F) → unramifiedTwistRing k P.levi} (hΦ : Φ ∈ P.inducedFamily k σ)
    {γ : Points G F} (hγ : γ ∈ P.points F) (g : Points G (Adele k F)) :
    evalSection z Φ (Points.rational k G γ * g) = evalSection z Φ g :=
  congrArg z (apply_rational_mul_of_mem_inducedFamily hσ hΦ hγ g)

/-! ### Rational continuation of Eisenstein series -/

/-- **Standard result.** Rational continuation of Eisenstein series over a global function field.

Let `G` be a connected reductive group over a global function field `F/k`, let `P` be a parabolic subgroup of `G` with
Levi quotient `M = P.levi`, and let `σ` be an irreducible cuspidal subrepresentation of `cuspForms k M`. Let
`R_M = unramifiedTwistRing k M` be the coordinate ring of the complex torus of unramified twists of `M(𝔸)`, and
`FractionRing R_M` its field of rational functions.

Then there exist a Zariski-dense subset `Ω` of complex points of the torus of unramified twists and a unique
`R_M`-linear map `E` from the algebraic family `P.inducedFamily k σ` to `G(𝔸) → FractionRing R_M` such that:

1. `E Φ` is left `G(F)`-invariant for every `Φ ∈ P.inducedFamily k σ`;
2. `E` is equivariant for right translation by `G(𝔸)`;
3. for every `z ∈ Ω`, `Φ ∈ P.inducedFamily k σ`, and `g ∈ G(𝔸)`, the Eisenstein series
   `P.eisensteinSeries k (evalSection z Φ) g` converges absolutely, and `E Φ g` is regular at `z` with value
   `P.eisensteinSeries k (evalSection z Φ) g`;
4. for every compact open subgroup `K` of `G(𝔸)`, there is a nonzero common denominator `d ∈ R_M` clearing the
   poles of `E Φ g` simultaneously for all `K`-invariant `Φ ∈ P.inducedFamily k σ` and all `g ∈ G(𝔸)`.

*References.*
* J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, 2022, arXiv:1911.02342,
  Theorem 2.3, Theorem 3.2, and §9.
* L. E. Morris, *Eisenstein series for reductive groups over global function fields I. The cusp form case*,
  Canad. J. Math. 34 (1982), 91–168, Part I §§4–5 and Part II §§1, 3.

Not proved in Mathlib or TauCeti (searched Mathlib and TauCeti for Eisenstein series and rational continuation of
parabolically induced automorphic forms). The algebraic uniqueness step in Bernstein–Lapid is proved in
`Functoriality.existsUnique_linearMap_of_specializations`. -/
theorem existsUnique_eisensteinContinuation (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G)
    {σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))} (hσ : σ ≤ cuspForms k P.levi)
    (hσ_irr : σ.toRepresentation.IsIrreducible) :
    ∃ Ω : Set (unramifiedTwistRing k P.levi →ₐ[ℂ] ℂ),
      (∀ a : unramifiedTwistRing k P.levi, (∀ z ∈ Ω, z a = 0) → a = 0) ∧
      ∃! E : P.inducedFamily k σ →ₗ[unramifiedTwistRing k P.levi]
          (Points G (Adele k F) → FractionRing (unramifiedTwistRing k P.levi)),
        (∀ Φ (γ : Points G F) (g : Points G (Adele k F)),
          E Φ (Points.rational k G γ * g) = E Φ g) ∧
        (∀ Φ (h g : Points G (Adele k F)),
          E ⟨fun x ↦ Φ.1 (x * h), rightTranslation_mem_inducedFamily Φ.2 h⟩ g = E Φ (g * h)) ∧
        (∀ z ∈ Ω, ∀ Φ (g : Points G (Adele k F)),
          P.EisensteinSeriesSummable k (evalSection z Φ.1) g ∧
          ∃ s y : unramifiedTwistRing k P.levi, z s ≠ 0 ∧
            algebraMap (unramifiedTwistRing k P.levi) _ y = s • E Φ g ∧
            z y = z s * P.eisensteinSeries k (evalSection z Φ.1) g) ∧
        (∀ K : OpenSubgroup (Points G (Adele k F)), IsCompact (K : Set (Points G (Adele k F))) →
          ∃ d : unramifiedTwistRing k P.levi, d ≠ 0 ∧
            ∀ Φ : P.inducedFamily k σ, (∀ u ∈ K, ∀ g, Φ.1 (g * u) = Φ.1 g) →
              ∀ g : Points G (Adele k F),
                ∃ y : unramifiedTwistRing k P.levi,
                  algebraMap (unramifiedTwistRing k P.levi) _ y = d • E Φ g) := by
  sorry

end ParabolicSubgroup

end Functoriality
