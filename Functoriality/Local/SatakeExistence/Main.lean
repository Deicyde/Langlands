/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.Satake
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Torus
import Functoriality.Local.SatakeExistence.Character
import Functoriality.Local.SatakeExistence.Parameter
import Functoriality.Local.SatakeExistence.Survival
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField

/-!
# Existence of the Satake parameter

Let `G` be a connected reductive group over a global function field and let `v` be a place. An irreducible smooth
representation `σ` of `G(F_v)` with a nonzero vector `w` fixed by a hyperspecial subgroup has a Satake parameter in the
sense of `IsSatakeParameter`: `σ` is a subquotient of the normalized induction of an unramified character `χ` of a Borel
subgroup over `F_v`, and a point of the dual torus gives the values of `χ` at the images of a uniformizer under the
dominant cocharacters. This file puts the steps of the proof together.

## Outline of the proof

All files are in `Functoriality`, and we write `ReductiveModel` for `Local.ReductiveModel` and `SatakeExistence` for
`Local.SatakeExistence`. Let `𝒪` be the ring of integers of `F_v`, let `κ` be its residue field, and let `ϖ` be a
uniformizer.

**1. A reductive model and its split torus.** The hyperspecial subgroup is the group `K = 𝒢(𝒪)` of the integral points
of a reductive model `𝒢` over `𝒪` (`IsHyperspecial.exists_smoothModel`). A cocharacter `ψ` of `𝒢` over `𝒪` has the
subgroups `P(ψ) = Z(ψ) U(ψ)`. It is called regular if its centralizer `Z(ψ)` is a maximal torus on all geometric fibres
(`ReductiveModel.Basic`), and then `P(ψ)` is a Borel subgroup (`ReductiveModel.Regular`). We need a split torus `S` of
`𝒢` over `𝒪` with regular cocharacters `ψ` such that `Z(ψ)(F_v) = X_*(S)(ϖ) · (Z(ψ)(F_v) ∩ K)`.

* Over the finite field `κ` there is a Borel subgroup that contains a maximal torus over `κ`, by Lang's theorem
  (`Group.MaximalTorus.FiniteField`). The sum of the Frobenius orbit of a suitable cocharacter of this torus is a
  regular cocharacter over `κ` (`Group.MaximalTorus.RegularCocharacter`, with `Group.MaximalTorus.Coordinates`).
* It lifts to a cocharacter `ψ` of `𝒢` over `𝒪`, because homomorphisms from diagonalizable groups to smooth groups lift
  (`Group.DiagonalizableLift.Infinitesimal`, `Group.DiagonalizableLift`, `Group.LiftCocharacter`).
* The group `Z(ψ)` is a torus over `𝒪` that splits over the completion of the maximal unramified extension, and `S` is
  its split part (`ReductiveModel.TorusSplit`, `ReductiveModel.Torus`).

The inclusions between the groups `P(ψ)`, `U(ψ)` and `Z(ψ)` for the cocharacters `ψ` of `S` can be read off from the
weights of `S` on the Lie algebra (`Group.MaximalTorus.Cocharacter`, `Group.DynamicWeights`,
`Group.CocharacterBaseChange`, `ReductiveModel.Weights`).

**2. The Iwasawa and the Cartan decomposition.** For a regular `ψ` we have `G(F_v) = K · P(ψ)(F_v)`. The proof does not
use the quotient `𝒢 / P(ψ)`, but a function `f` on `𝒢`, the determinant of a block of the matrix of `Ad g`. It is
multiplicative for translations by `P(ψ)` and by the opposite group (`ReductiveModel.MinorDeterminant`,
`ReductiveModel.Minor`). An element of `U(-ψ)` is determined by the translate of `f` by this element
(`ReductiveModel.MinorFaithful`), and it is integral if the translate is integral (`ReductiveModel.MinorIntegral`). This
gives the decomposition over the completion of the maximal unramified extension (`ReductiveModel.IwasawaUnramified`).
Lang's theorem for `P(ψ)` over `κ` gives it over `F_v`, also for the centralizers `Z(λ)` of the cocharacters `λ` of `S`
in place of `G` (`ReductiveModel.Iwasawa`). Let `h g` be the maximum of `|f (k g)|` for `k ∈ K`. This function is
constant on the sets `K t U(ψ)(F_v)` with `t ∈ Z(ψ)(F_v)`, and on `t u K` it has a larger value if `u ∈ U(ψ)(F_v)` is
not integral (`ReductiveModel.LeadingTerm`). This gives the Cartan decomposition `G(F_v) = K · X_*(S)(ϖ) · K`, also for
the groups `Z(λ)` (`ReductiveModel.Cartan`).

**3. The fixed vector survives in a Jacquet module.** For some regular `ψ` the vector `w` has a nonzero image in the
coinvariants of `U(ψ)(F_v)`. This is clear if all cocharacters of `S` are central, because then `U(ψ) = 1`. Otherwise
suppose that the image of `w` in the coinvariants of `U(y)(F_v)` is zero for all noncentral cocharacters `y` of `S`.
Then the matrix coefficients of `w` for linear forms fixed by `K` have compact support modulo the centre. The function
`h` has a maximum on this support, and at this maximum the average of the matrix coefficient over a compact subgroup of
`U(ψ)(F_v)` cannot vanish, a contradiction (`SatakeExistence.JacquetNonzero`). So the image of `w` is not zero for some
noncentral `y`, and the same argument for `Z(y)` in place of `G` leads, step by step, to a regular `ψ`
(`SatakeExistence.Survival`).

**4. The principal series.** By the Iwasawa decomposition the image of `w` generates the coinvariants of `U(ψ)(F_v)` as
a module over the group algebra of `X_*(S)`. This is a finitely generated commutative algebra over `ℂ`, so by the
Nullstellensatz the coinvariants have a quotient of dimension `1` (`Lemmas.CyclicRepresentation`,
`Lemmas.Coinvariants`). Hence `σ` embeds into the normalized induction of a character `χ` of `P(ψ)(F_v)`
(`SatakeExistence.Character`). The character is unramified, because the projection from `P(ψ)(F_v)` to `Z(ψ)(F_v)` maps
compact subgroups to integral points (`ReductiveModel.Compact`).

**5. The point of the dual torus.** Let `l` be a dominant cocharacter over `F_v` that is conjugate over the algebraic
closure to a dominant element `y` of the cocharacter lattice `Y`. Then the projection of `l(ϖ)` to `Z(ψ)` is the value
at `y` of a homomorphism on `Y` that does not depend on `l` (`Group.MaximalTorus.DominantLimit`, with
`Group.MaximalTorus.Coordinates`). So the values `χ (l(ϖ))` are given by a homomorphism from a subgroup of `Y` to `ℂˣ`.
It extends to `Y`, because `ℂˣ` is divisible, and this is the point of the dual torus (`SatakeExistence.Parameter`).

The theorems on Borel subgroups and on the centralizers of split maximal tori over an algebraically closed field that
these steps use are in `Group.RootSpaces.Borel` and `Group.RootSpaces.Centralizer`.

## Remarks

* The group `G` need not be assumed to be unramified at `v`: this follows from the existence of a hyperspecial subgroup.
* The definition of a hyperspecial subgroup uses the ring of integers of the place `v.completionPlace`, and the theory
  of local fields uses the ring `𝒪[v.Completion]`. These are the same subring of `F_v`, and
  `exists_smoothModel_of_ringEquiv` carries models from one to the other.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

/-- A reductive model over a discrete valuation ring gives a reductive model with the same integral points over every
isomorphic subring of the fraction field. -/
private theorem exists_smoothModel_of_ringEquiv {O O' K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsLocalRing O'] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra O' K] [IsFractionRing O' K]
    (e : O ≃+* O') (he : ∀ x, algebraMap O' K (e x) = algebraMap O K x) {H : FiniteTypeCommHopfAlgCat.{0, 0} K}
    {𝒢 : IntegralModel.SmoothModel O K H} (h𝒢 : 𝒢.IsReductive) :
    ∃ 𝒢' : IntegralModel.SmoothModel O' K H, 𝒢'.IsReductive ∧ 𝒢'.integralPoints = 𝒢.integralPoints := by
  let _ : Algebra O O' := e.toRingHom.toAlgebra
  have : IsScalarTower O O' K := .of_algebraMap_eq fun x ↦ (he x).symm
  have := 𝒢.smooth
  let 𝒢' : IntegralModel.SmoothModel O' K H :=
    ⟨FiniteTypeCommHopfAlgCat.baseChange (K := O') 𝒢.coord, inferInstanceAs (Algebra.Smooth O' (O' ⊗[O] 𝒢.coord)),
      FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := O') O K 𝒢.coord ≪≫ 𝒢.genericFiberIso⟩
  refine ⟨𝒢', IntegralModel.SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver
    (h𝒢.reductiveCommHopfAlgPropertyOver.baseChange O'), ?_⟩
  -- both rings have the same image in `K`
  have hrange : (algebraMap O' K).range = (algebraMap O K).range := by
    ext x
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rw [← he, e.apply_symm_apply]; exact hy⟩, fun ⟨y, hy⟩ ↦ ⟨e y, (he y).trans hy⟩⟩
  have hiso (s : O') (a : 𝒢.coord) : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.hom (1 ⊗ₜ (s ⊗ₜ a)) =
      algebraMap O' K s • FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ a) := by
    have h₁ : FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.hom (1 ⊗ₜ (s ⊗ₜ a)) =
        FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (FiniteTypeCommHopfAlgCat.toBialgHom
          (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := O') O K 𝒢.coord).hom (1 ⊗ₜ (s ⊗ₜ a))) := rfl
    rw [h₁, FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, Algebra.smul_def, mul_one]
  ext g
  rw [𝒢'.mem_integralPoints_iff, 𝒢.mem_integralPoints_iff, hrange]
  refine ⟨fun h a ↦ ?_, fun h (a : O' ⊗[O] 𝒢.coord) ↦ ?_⟩
  · have := h ((1 : O') ⊗ₜ[O] a)
    rwa [hiso, map_one, one_smul] at this
  · induction a using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact add_mem hx hy
    | tmul s a =>
      rw [hiso, map_smul, smul_eq_mul]
      exact mul_mem (hrange ▸ ⟨s, rfl⟩) (h a)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}

/-- A hyperspecial subgroup of `G(F_v)` is the group of integral points of a reductive model over `𝒪[F_v]`. -/
theorem IsHyperspecial.exists_smoothModel {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) :
    ∃ 𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v),
      𝒢.IsReductive ∧ ∀ g, localPointsEquiv G v g ∈ 𝒢.integralPoints ↔ g ∈ K := by
  obtain ⟨𝒢, h𝒢, h⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hK
  obtain ⟨𝒢', h𝒢', h'⟩ := exists_smoothModel_of_ringEquiv v.integerCompletionEquiv.symm
    (fun x ↦ v.coe_integerCompletionEquiv_symm x) h𝒢
  refine ⟨𝒢', h𝒢', fun g ↦ ?_⟩
  rw [h', h]
  exact Subgroup.mem_map_iff_mem (localPointsEquiv G v).injective

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {W : Type} [AddCommGroup W]
  [Module ℂ W] {σ : Representation ℂ (Points G v.Completion) W}

/-- **Existence of the Satake parameter.** An irreducible smooth representation of `G(F_v)` with a nonzero vector fixed
by a hyperspecial subgroup has a Satake parameter. -/
theorem exists_isSatakeParameter_of_isHyperspecial (Gd : DualGroup D) (Φ : GeometricFrobenius v)
    (hσ : σ.IsIrreducible) (hs : σ.IsSmooth)
    (h : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ x, IsSatakeParameter Gd Φ σ x := by
  obtain ⟨K, hK, w, hw0, hw⟩ := h
  -- a reductive model and its split torus
  obtain ⟨𝒢, h𝒢, hKG⟩ := hK.exists_smoothModel
  obtain ⟨T⟩ := nonempty_maximalSplitTorus h𝒢
  -- the fixed vector survives in the coinvariants of `U(ψ)`, for a regular cocharacter `ψ`
  let ρ : Representation ℂ (WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion)) W :=
    σ.comp (localPointsEquiv G v).symm.toMulEquiv.toMonoidHom
  have hρ : ρ.IsSmooth := Representation.IsSmooth.comp (localPointsEquiv G v).symm.continuous
  obtain ⟨ψ, hψ, hwψ⟩ := exists_isRegularCocharacter_coinvariantsMk_ne_zero h𝒢 T ρ hρ (fun g hg ↦ hw _ ((hKG _).mp
    ((congrArg (· ∈ 𝒢.integralPoints) ((localPointsEquiv G v).apply_symm_apply g)).mpr hg))) hw0
  -- so `σ` embeds into the principal series of an unramified character of the Borel subgroup `P(ψ)`
  obtain ⟨χ, hχ, S, ⟨e⟩⟩ := exists_isUnramifiedCharacter_equiv_subrepresentation h𝒢 hψ hσ hs
    (fun g hg ↦ hw g ((hKG g).mp hg)) hwψ
  -- which gives a point of the dual torus
  have hB := hψ.isBorelOver h𝒢
  obtain ⟨τ, hτ⟩ := exists_forall_apply_eq_of_isUnramifiedCharacter D Φ.embedding hB hψ.isMaximalTorus_generic hχ
  exact ⟨SemidirectProduct.inl (Gd.torusPoint τ) * SemidirectProduct.inr Φ.element, ⟨K, hK, w, hw0, hw⟩, _, χ, τ, hB,
    hχ, ⟨S, e.symm.toIntertwiningMap, e.symm.surjective⟩, ⟨1, by simp⟩, hτ⟩

end Functoriality
