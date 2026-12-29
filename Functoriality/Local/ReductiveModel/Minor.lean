/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import Functoriality.Local.ReductiveModel.MinorDeterminant
import Functoriality.Local.ReductiveModel.MinorFaithful

/-!
# Minors of the adjoint representation of a reductive model

Let `𝒢` be a smooth model over the valuation ring `𝒪[F]` of a local field and let `ψ` be a cocharacter of `𝒢`. A *minor*
for `ψ` is a function `f` on `𝒢` over `𝒪[F]` with `f 1 = 1` that is multiplicative for translations by `P(ψ)` from the
right and by the opposite group `P(-ψ)` from the left:

`f (g * p) = f g * f p` for `p ∈ P(ψ)`, and `f (p * g) = f p * f g` for `p ∈ P(-ψ)`.

So `f` is a character on `P(ψ)` and on `P(-ψ)`, it is `1` on `U(ψ)` and on `U(-ψ)`, and on the big cell
`f (n * p) = f p` for `n ∈ U(-ψ)` and `p ∈ P(ψ)`. The example is the adjoint minor `adjointMinor ψ`, the determinant of
the block of `Ad g` on the sum `𝔲` of the weight spaces of the Lie algebra with positive `ψ`-weight, that is, of the map
`𝔲 → 𝔤 → 𝔲` given by `Ad g`. It is defined over `𝒪[F]`, because the Lie algebra of the model is a free module that is
the sum of its weight spaces.

* `IsMinor 𝒢 ψ f`: the function `f` is a minor for `ψ`.
* `IsFaithfulMinor 𝒢 ψ f`: on no geometric fibre an element of `U(-ψ)` other than `1` fixes `f` by right translation,
  nor an element of `U(ψ)` by left translation. This does not follow from `IsMinor`: the function `1` is a minor for
  every `ψ`, and it is faithful only if `U(ψ)` and `U(-ψ)` have no other points than `1` on the geometric fibres.
* `isMinor_adjointMinor`: the adjoint minor of any cocharacter `ψ` is a minor for `ψ`.
* `IsRegularCocharacter.isFaithfulMinor_adjointMinor`: for a regular cocharacter of a reductive model it is faithful.
* `MaximalSplitTorus.weightSum T ψ y`: the sum of the pairings of `y` with the weights that are positive on `ψ`, counted
  with the ranks of the weight spaces. For a regular `ψ` this is the pairing of `y` with the sum of the positive roots.
* `MaximalSplitTorus.ofConv_pointsHom_adjointMinor`: for cocharacters `ψ` and `y` of the split torus the value of the
  adjoint minor of `ψ` at `y(u)` is `u ^ T.weightSum ψ y`.

The adjoint minor is constructed in `Functoriality.Local.ReductiveModel.MinorDeterminant`, and
`Functoriality.Local.ReductiveModel.MinorFaithful` has the proof that it is faithful for a regular `ψ`.

A faithful minor detects integral points: `Functoriality.Local.ReductiveModel.MinorIntegral` shows that a point `n` of
`U(-ψ)` over the fraction field of a valuation ring is integral if the function `x ↦ f (x * n)` is integral.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  (𝒢 : IntegralModel.SmoothModel 𝒪[F] F H) (ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]) (f : 𝒢.coord)

/-- A function `f` on the model is a **minor** for the cocharacter `ψ` if `f 1 = 1` and if it is multiplicative for
right translations by `P(ψ)` and for left translations by the opposite group `P(-ψ)`, on points with values in every
`𝒪[F]`-algebra. -/
structure IsMinor : Prop where
  /-- The value of `f` at the identity is `1`. -/
  counit_eq_one : Coalgebra.counit (R := 𝒪[F]) f = 1
  /-- `f (g * p) = f g * f p` for `p ∈ P(ψ)`. -/
  apply_mul : ∀ (B : Type) [CommRing B] [Algebra 𝒪[F] B] (g : WithConv (𝒢.coord →ₐ[𝒪[F]] B)),
    ∀ p ∈ Cocharacter.parabolic B ψ, (g * p).ofConv f = g.ofConv f * p.ofConv f
  /-- `f (p * g) = f p * f g` for `p ∈ P(-ψ)`. -/
  mul_apply : ∀ (B : Type) [CommRing B] [Algebra 𝒪[F] B], ∀ p ∈ Cocharacter.parabolic B ψ.oppositeCocharacter,
    ∀ g : WithConv (𝒢.coord →ₐ[𝒪[F]] B), (p * g).ofConv f = p.ofConv f * g.ofConv f

/-- A function `f` on the model is **faithful** for the cocharacter `ψ` if on every geometric fibre only the identity of
`U(-ψ)` fixes `f` by right translation, and only the identity of `U(ψ)` fixes `f` by left translation. -/
structure IsFaithfulMinor : Prop where
  /-- If `f (g * n) = f g` for all `g`, with `n ∈ U(-ψ)`, then `n = 1`. -/
  eq_one_of_apply_mul_eq : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪[F] k],
    ∀ n ∈ Cocharacter.unipotent k ψ.oppositeCocharacter,
      (∀ g : WithConv (𝒢.coord →ₐ[𝒪[F]] k), (g * n).ofConv f = g.ofConv f) → n = 1
  /-- If `f (u * g) = f g` for all `g`, with `u ∈ U(ψ)`, then `u = 1`. -/
  eq_one_of_mul_apply_eq : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪[F] k],
    ∀ u ∈ Cocharacter.unipotent k ψ,
      (∀ g : WithConv (𝒢.coord →ₐ[𝒪[F]] k), (u * g).ofConv f = g.ofConv f) → u = 1

namespace IsMinor

variable {𝒢 ψ f} (hf : IsMinor 𝒢 ψ f) {B : Type} [CommRing B] [Algebra 𝒪[F] B] {u : WithConv (𝒢.coord →ₐ[𝒪[F]] B)}
include hf

/-- A minor is `1` at the identity. -/
theorem apply_one : (1 : WithConv (𝒢.coord →ₐ[𝒪[F]] B)).ofConv f = 1 :=
  (AlgHom.convOne_apply f).trans ((congrArg (algebraMap 𝒪[F] B) hf.counit_eq_one).trans (map_one _))

/-- A minor is invariant under conjugation in `P(ψ)`. -/
theorem apply_mul_mul_inv {p g : WithConv (𝒢.coord →ₐ[𝒪[F]] B)} (hp : p ∈ Cocharacter.parabolic B ψ)
    (hg : g ∈ Cocharacter.parabolic B ψ) : (p * g * p⁻¹).ofConv f = g.ofConv f := by
  have hp' := (Cocharacter.parabolic B ψ).inv_mem hp
  have h := hf.apply_mul B p _ hp'
  rw [mul_inv_cancel, hf.apply_one] at h
  rw [hf.apply_mul B _ _ hp', hf.apply_mul B _ _ hg, mul_right_comm, ← h, one_mul]

/-- A minor is invariant under conjugation in `P(-ψ)`. -/
theorem apply_mul_mul_inv_of_mem_oppositeCocharacter {p g : WithConv (𝒢.coord →ₐ[𝒪[F]] B)}
    (hp : p ∈ Cocharacter.parabolic B ψ.oppositeCocharacter) (hg : g ∈ Cocharacter.parabolic B ψ.oppositeCocharacter) :
    (p * g * p⁻¹).ofConv f = g.ofConv f := by
  have h := hf.mul_apply B p hp p⁻¹
  rw [mul_inv_cancel, hf.apply_one] at h
  rw [hf.mul_apply B _ (mul_mem hp hg), hf.mul_apply B _ hp, mul_right_comm, ← h, one_mul]

/-- A minor is `1` on `U(ψ)`. -/
theorem apply_eq_one_of_mem_unipotent (hu : u ∈ Cocharacter.unipotent B ψ) : u.ofConv f = 1 := by
  have h₁ : Cocharacter.genericPoint B ψ ∈ Cocharacter.parabolic (LaurentPolynomial B) ψ :=
    Cocharacter.levi_le_parabolic (Cocharacter.genericPoint_mem_levi (A := B) (l := ψ))
  have h₂ : Cocharacter.constPoint B u ∈ Cocharacter.parabolic (LaurentPolynomial B) ψ :=
    Cocharacter.unipotent_le_parabolic (Cocharacter.constPoint_mem_unipotent hu)
  have h₃ : (Cocharacter.conjugate B ψ u).ofConv f = LaurentPolynomial.C (u.ofConv f) := by
    rw [Cocharacter.conjugate_apply]
    exact (hf.apply_mul_mul_inv h₁ h₂).trans (Cocharacter.constPoint_ofConv_apply B u f)
  exact (apply_eq_counit_of_mem_unipotent hu h₃).trans
    ((congrArg (algebraMap 𝒪[F] B) hf.counit_eq_one).trans (map_one _))

/-- A minor is `1` on `U(-ψ)`. -/
theorem apply_eq_one_of_mem_unipotent_oppositeCocharacter
    (hu : u ∈ Cocharacter.unipotent B ψ.oppositeCocharacter) : u.ofConv f = 1 := by
  have h₁ : Cocharacter.genericPoint B ψ.oppositeCocharacter ∈
      Cocharacter.parabolic (LaurentPolynomial B) ψ.oppositeCocharacter :=
    Cocharacter.levi_le_parabolic (Cocharacter.genericPoint_mem_levi (A := B) (l := ψ.oppositeCocharacter))
  have h₂ : Cocharacter.constPoint B u ∈ Cocharacter.parabolic (LaurentPolynomial B) ψ.oppositeCocharacter :=
    Cocharacter.unipotent_le_parabolic (Cocharacter.constPoint_mem_unipotent hu)
  have h₃ : (Cocharacter.conjugate B ψ.oppositeCocharacter u).ofConv f = LaurentPolynomial.C (u.ofConv f) := by
    rw [Cocharacter.conjugate_apply]
    exact (hf.apply_mul_mul_inv_of_mem_oppositeCocharacter h₁ h₂).trans (Cocharacter.constPoint_ofConv_apply B u f)
  exact (apply_eq_counit_of_mem_unipotent hu h₃).trans
    ((congrArg (algebraMap 𝒪[F] B) hf.counit_eq_one).trans (map_one _))

end IsMinor

variable {𝒢}

/-- The sum of the pairings of `y` with the weights of the split torus that have a positive pairing with `ψ`, counted
with the ranks of the weight spaces of the Lie algebra. -/
noncomputable def MaximalSplitTorus.weightSum (T : MaximalSplitTorus 𝒢) (ψ y : T.CocharacterGroup) : ℤ :=
  ∑ᶠ χ ∈ {χ ∈ T.weights | 0 < DiagonalizableGroup.pairing χ ψ},
    Module.finrank 𝒪[F] (Derivation.adjointWeightSpace T.coordinateMap χ) * DiagonalizableGroup.pairing χ y

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The adjoint minor of a cocharacter `ψ` is a minor for `ψ`.** -/
theorem isMinor_adjointMinor (ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]) : IsMinor 𝒢 ψ (adjointMinor ψ) where
  counit_eq_one := counit_adjointMinor ψ
  apply_mul _ _ _ g _ hp := ofConv_mul_adjointMinor ψ hp g
  mul_apply _ _ _ _ hp g := ofConv_mul_adjointMinor_of_mem_opposite ψ hp g

/-- **The adjoint minor of a regular cocharacter of a reductive model is faithful.** -/
theorem IsRegularCocharacter.isFaithfulMinor_adjointMinor {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}
    (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) : IsFaithfulMinor 𝒢 ψ (adjointMinor ψ) where
  eq_one_of_apply_mul_eq _ _ _ _ _ hn h := hψ.eq_one_of_apply_mul_adjointMinor_eq h𝒢 hn h
  eq_one_of_mul_apply_eq _ _ _ _ _ hu h := hψ.eq_one_of_mul_apply_adjointMinor_eq h𝒢 hu h

/-- **The values of the adjoint minor on the split torus.** For cocharacters `ψ` and `y` of the split torus the adjoint
minor of `ψ` has the value `u ^ T.weightSum ψ y` at the point `y(u)`. -/
theorem MaximalSplitTorus.ofConv_pointsHom_adjointMinor (T : MaximalSplitTorus 𝒢) (ψ y : T.CocharacterGroup) {B : Type}
    [CommRing B] [Algebra 𝒪[F] B] (u : Bˣ) :
    (Cocharacter.pointsHom B (T.cocharacter y) u).ofConv (adjointMinor (T.cocharacter ψ)) =
      ((u ^ T.weightSum ψ y : Bˣ) : B) :=
  Functoriality.ofConv_pointsHom_adjointMinor T.coordinateMap ψ y u

end Functoriality
