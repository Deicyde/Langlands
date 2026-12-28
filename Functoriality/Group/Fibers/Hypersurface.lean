/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.RingTheory.Localization.FinitePresentation

/-!
# Varieties are birational to hypersurfaces

Over an algebraically closed field `K` every integral affine variety is birational to a hypersurface in affine space. We
need only one half of this: a dominant map from an open subset of a hypersurface.
-/

@[expose] public section

namespace Functoriality

universe u

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin in
/-- A finitely generated extension of a perfect field `K` is the function field of a hypersurface: it is isomorphic to
the fraction field of `K[x₁, …, xₙ] / P` for an irreducible polynomial `P`. Compare R. Hartshorne, *Algebraic geometry*,
Proposition I.4.9. -/
theorem exists_algEquiv_fractionRing_quotient_irreducible (K E : Type*) [Field K] [PerfectField K] [Field E]
    [Algebra K E] [Algebra.EssFiniteType K E] :
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) K), Irreducible P ∧
      Nonempty (E ≃ₐ[K] FractionRing (MvPolynomial (Fin n) K ⧸ Ideal.span {P})) := by
  -- for a separating transcendence basis `s`, `E` is finite separable over the fraction field `F` of `R = K[s]`
  obtain ⟨s, ⟨hs, -⟩, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K E
  rw [show (s : Set E) = Set.range ((↑) : s → E) from Subtype.range_coe.symm] at hsep
  let R := Algebra.adjoin K (Set.range ((↑) : s → E))
  let F := IntermediateField.adjoin K (Set.range ((↑) : s → E))
  have : IsIntegrallyClosed R := .of_equiv hs.aevalEquiv.toRingEquiv
  have : Algebra.EssFiniteType F E := .of_comp K F E
  have : FiniteDimensional F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- it has a primitive element `θ` that is integral over `R`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  obtain ⟨c, hc, hθ⟩ := ((IsFractionRing.isAlgebraic_iff R F E).mpr (.of_finite F α)).exists_integral_multiple
  have hFθ : F⟮c • α⟯ = ⊤ := by
    rw [Algebra.smul_def, mul_comm, IsScalarTower.algebraMap_apply R F E,
      IntermediateField.adjoin_simple_mul_algebraMap _ _ (by simpa using hc), hα]
  generalize c • α = θ at hθ hFθ
  -- so `E` is the fraction field of `R[θ]`, which is the quotient of `R[y]` by the minimal polynomial of `θ`
  have := TauCeti.IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top (A := R) hFθ
  let Φ : Polynomial R ≃ₐ[K] MvPolynomial (Fin _) K :=
    hs.mvPolynomialOptionEquivPolynomialAdjoin.symm.trans (MvPolynomial.renameEquiv K (Fintype.equivFin _))
  let e : Algebra.adjoin R {θ} ≃ₐ[K] MvPolynomial (Fin _) K ⧸ Ideal.span {Φ (minpoly R θ)} :=
    ((minpoly.equivAdjoin hθ).symm.restrictScalars K).trans
      (Ideal.quotientEquivAlg (Ideal.span {minpoly R θ}) _ Φ (by simp [Ideal.map_span]))
  exact ⟨_, _, (MulEquiv.irreducible_iff Φ).mpr (minpoly.irreducible hθ), ⟨IsFractionRing.algEquivOfAlgEquiv e⟩⟩

/-- Let `A` be a domain of finite type over an algebraically closed field `K`. There are an irreducible polynomial `P`
over `K`, a polynomial `h` that `P` does not divide, and an injective map of `K`-algebras from `A` to
`(K[x₁, …, xₙ] / P)[1/h]`. So `Spec A` receives a dominant map from an open subset of a hypersurface. -/
theorem exists_injective_algHom_away_quotient_irreducible (K : Type u) [Field K] [IsAlgClosed K] (A : Type u)
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ (n : ℕ) (P h : MvPolynomial (Fin n) K), Irreducible P ∧ ¬ P ∣ h ∧
      ∃ f : A →ₐ[K] Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) h), Function.Injective f := by
  -- `A` embeds into its fraction field, which is the fraction field of some `D = K[x₁, …, xₙ] / P`
  have : Algebra.EssFiniteType K (FractionRing A) := .comp K A _
  obtain ⟨n, P, hP, ⟨e⟩⟩ := exists_algEquiv_fractionRing_quotient_irreducible K (FractionRing A)
  let D := MvPolynomial (Fin n) K ⧸ Ideal.span {P}
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hP.not_isUnit)
  let φ : A →ₐ[K] FractionRing D := e.toAlgHom.comp (IsScalarTower.toAlgHom K A _)
  have hφ : Function.Injective φ.toRingHom := e.injective.comp (IsFractionRing.injective A _)
  -- since `A` is finitely presented over `K`, this embedding factors through `D[1/h]` for some `h`
  obtain ⟨⟨d, hd⟩, f, hfK, hf⟩ := (algebraMap K A).exists_factorization_localizationAway
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
    (nonZeroDivisors D) (algebraMap K D) φ.toRingHom (φ.comp_algebraMap.trans (IsScalarTower.algebraMap_eq K D _))
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [← hf, RingHom.coe_comp] at hφ
  exact ⟨n, P, h, hP, mt (Ideal.Quotient.eq_zero_iff_dvd P h).mpr (nonZeroDivisors.ne_zero hd),
    { f with commutes' := RingHom.congr_fun hfK }, hφ.of_comp⟩

end Functoriality
