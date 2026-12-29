/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
public import Functoriality.Examples.GeneralLinearPinnedForm
public import Functoriality.Local.ChangeOfBorel
public import Functoriality.Local.UnramifiedCharacter
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import Functoriality.Examples.GeneralLinearHyperspecial
import Functoriality.Examples.GeneralLinearModulus
import Functoriality.Examples.GeneralLinearSatake
import Functoriality.Lemmas.MinusculeCosets
import Functoriality.Local.Hyperspecial
import Functoriality.Local.ParabolicInduction
import Functoriality.Local.SatakeClass
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Hecke operators on the principal series of `GL_n`

Let `F_v` be the completion of a global function field at a place `v`, with a uniformizer `ϖ` and `q` elements in the
residue field. The operator of the double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, for the group
`GL_n(𝒪_v)` acts on the vectors of a representation of `GL_n(F_v)` that are fixed by `GL_n(𝒪_v)`. This file computes the
operator on the constituents of the principal series. It is a second test of the normalizations.

* `IsConstituentOfPrincipalSeries.doubleCosetOperator_apply_generalLinear`: on a constituent of the principal series of
  characters `χ₁, …, χₙ` of `F_vˣ` the operator is multiplication by `√q ^ (j (n - j)) e_j(χ₁(ϖ), …, χₙ(ϖ))`, for the
  `j`-th elementary symmetric function `e_j`. For `GL₂` and `j = 1` this is `q ^ (1/2) (χ₁(ϖ) + χ₂(ϖ))`
  (`IsConstituentOfPrincipalSeries.doubleCosetOperator_apply_generalLinear_two`).
* `IsSatakeParameter.doubleCosetOperator_apply_generalLinear`: if `diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of the
  representation, the operator is multiplication by `√q ^ (j (n - j)) e_j(x₁, …, xₙ)`.
* `IsSatakeParameter.glnHeckePolynomial_eq_prod_X_sub_C`: so the numbers `√q ^ (n - 1) xᵢ` are the roots, with
  multiplicities, of the Hecke polynomial `∑ⱼ (-1) ^ j q ^ (j (j - 1) / 2) λⱼ X ^ (n - j)`, where `λⱼ` is the eigenvalue
  of the `j`-th operator on a nonzero vector that is fixed by `GL_n(𝒪_v)`. For `n = 2` the polynomial is
  `X ^ 2 - λ₁ X + q λ₂`.
* `IsSatakeParameter.exists_conj_generalLinear`: so the Satake parameter of a representation of `GL_n(F_v)` is unique up
  to conjugation by the dual group, because the Hecke polynomial determines the `xᵢ` up to a permutation. This is the
  open goal `IsSatakeParameter.exists_conj` for `GL_n`. A representation with a Satake parameter has a nonzero vector
  that is fixed by some hyperspecial subgroup, and so it has one that is fixed by `GL_n(𝒪_v)`, because all hyperspecial
  subgroups are conjugate (`Functoriality.Examples.GeneralLinearHyperspecial`).

The existence of the parameter for an irreducible smooth representation is proved in
`Functoriality.Examples.GeneralLinearSpherical`.

## The proof

By the Iwasawa decomposition `GL_n(F_v) = B(F_v) GL_n(𝒪_v)` a function in the principal series that is fixed by
`GL_n(𝒪_v)` is determined by its value at `1`. The value of its image under the operator is a sum over the upper
triangular representatives of `Functoriality.Lemmas.MinusculeCosets`. For each set `I` of `j` rows there are
`q ^ #{(a, b) | a < b, a ∈ I, b ∉ I}` of them, and together with the square root of the modulus character this gives the
same power of `√q` for all sets `I`. A vector of a constituent that is fixed by `GL_n(𝒪_v)` is the image of a function
that is fixed by `GL_n(𝒪_v)`, by averaging.
-/

@[expose] public section

open TauCeti CategoryTheory IsLocalRing
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

/-- The element `diag(ϖ, …, ϖ, 1, …, 1)` of `GL_n(F_v)`, with `j` entries `ϖ` (for `j ≤ n`). -/
noncomputable def generalLinearHeckeElement (n : ℕ) (ϖ : v.Completionˣ) (j : ℕ) :
    Points (generalLinear F n) v.Completion :=
  (generalLinearPoints F n v.Completion).symm (HeckeRing.GLn.minusculeDiag ϖ n j)

/-- **Iwasawa decomposition**: every element of `GL_n(F_v)` is the product of an element of `B(F_v)` and an integral
point. -/
theorem exists_eq_mul_generalLinearIntegralPoints (g : Points (generalLinear F n) v.Completion) :
    ∃ b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v), ∃ u ∈ generalLinearIntegralPoints n v,
      g = b * u := by
  obtain ⟨u, hu⟩ := v.completionPlace.integers.isValuationPair_toSubring.exists_mul_blockTriangular id
    (generalLinearPoints F n v.Completion g).val
  let u' := (generalLinearPoints F n v.Completion).symm
    (Matrix.GeneralLinearGroup.map (algebraMap v.completionPlace.integers v.Completion) u)
  have hu' : u' ∈ generalLinearIntegralPoints n v :=
    ⟨u, ((generalLinearPoints F n v.Completion).apply_symm_apply _).symm⟩
  refine ⟨⟨g * u', mem_closedSubgroupPoints_generalLinearBorel_iff.mpr (UpperTriangularGroup.mem_iff.mpr ?_)⟩, u'⁻¹,
    inv_mem hu', (mul_inv_cancel_right g u').symm⟩
  rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
  exact hu

/-- The powers of `√q` that belong to a set `I` of rows: the number of the cosets for `I` and the square root of the
modulus character together give the exponent `j (n - j)`, for the number `j` of elements of `I`. -/
private theorem two_mul_card_inversionPlace_add_sum (I : Finset (Fin n)) :
    2 * (Fintype.card (InversionPlace I) : ℤ) + ∑ i ∈ I, (2 * (i : ℤ) + 1 - n) = I.card * (n - I.card) := by
  have h : (Fintype.card (InversionPlace I) : ℤ) + (I.card.choose 2 : ℕ) = ∑ i ∈ I, ((n : ℤ) - 1 - i) := by
    refine (congrArg (Nat.cast (R := ℤ)) (card_inversionPlace_add_choose I)).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  have h₁ : 2 * ((I.card.choose 2 : ℕ) : ℤ) = I.card * (I.card - 1) := by
    obtain hI | hI := I.card.eq_zero_or_pos
    · simp [hI]
    · rw [← Nat.cast_pred hI]
      exact_mod_cast Nat.two_mul_choose_two I.card
  have h₂ : ∑ i ∈ I, (2 * (i : ℤ) + 1 - n) + 2 * ∑ i ∈ I, ((n : ℤ) - 1 - i) = I.card * (n - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun i _ ↦ show _ = (n : ℤ) - 1 by ring, Finset.sum_const, nsmul_eq_mul]
  linear_combination 2 * h - h₁ + h₂

/-- The diagonal of the representatives. -/
private theorem generalLinearBorelDiagonal_minusculeRepresentative (ϖ : v.Completionˣ) {I : Finset (Fin n)}
    (x : InversionPlace I → v.Completion) :
    generalLinearBorelDiagonal n v ((generalLinearBorelPoints n v).symm (minusculeRepresentative ϖ I x)) =
      fun i ↦ if i ∈ I then ϖ else 1 :=
  (congrArg UpperTriangularGroup.diag ((generalLinearBorelPoints n v).apply_symm_apply _)).trans
    (diag_minusculeRepresentative _ _)

/-- The upper triangular representatives of the cosets in the double coset of `generalLinearHeckeElement n ϖ j`. -/
private theorem isCosetSystem_generalLinearHeckeElement [Finite (ResidueField v.completionPlace.integers)]
    {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1)
    {s : ResidueField v.completionPlace.integers → v.completionPlace.integers}
    (hs : ∀ x, residue v.completionPlace.integers (s x) = x) {j : ℕ} (hj : j ≤ n) :
    (generalLinearIntegralPoints n v).IsCosetSystem (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j)
      fun c : MinusculeIndex n j (ResidueField v.completionPlace.integers) ↦
        ((generalLinearBorelPoints n v).symm (minusculeRepresentative ϖ c.1.1
          (algebraMap v.completionPlace.integers v.Completion ∘ s ∘ c.2)) :
            Points (generalLinear F n) v.Completion) := by
  let e := (generalLinearPoints F n v.Completion).toMulEquiv
  let ϖ' : v.completionPlace.integers :=
    ⟨ϖ, v.completionPlace.mem_integers_iff_ord_nonneg.mpr (hϖ ▸ zero_le_one)⟩
  have h := isCosetSystem_minusculeRepresentative (K := v.Completion) (ϖ := ϖ') (π := ϖ) (n := n)
    (v.completionPlace.irreducible_of_isUniformizer ((v.completionPlace.isUniformizer_iff_ord_eq_one).2 hϖ)) rfl hs hj
  refine h.map_of_retraction (a := e.symm.toMonoidHom) (r := e.toMonoidHom) (L := generalLinearIntegralPoints n v)
    e.apply_symm_apply (fun x hx ↦ ?_) le_rfl fun x hx ↦ ?_
  · have hx' : e (e.symm x) ∈ HeckeRing.GLn.integralGL v.completionPlace.integers v.Completion (Fin n) := by
      rwa [e.apply_symm_apply]
    exact hx'
  · rw [e.map_eq_one_iff.mp (Subgroup.mem_inf.mp hx).1, mul_one, inv_mul_cancel]
    exact one_mem _

variable [IsGlobalFunctionField k F]

/-- The values on `B(F_v)` of a function in the principal series of `χ₁, …, χₙ`. The first factor is the square root of
the modulus character. -/
private theorem apply_coe_of_mem_principalSeries {χ : Fin n → v.Completionˣ →* ℂˣ}
    {f : Points (generalLinear F n) v.Completion → ℂ}
    (hf : f ∈ principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter χ))
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    f b = (∏ i : Fin n, unramifiedCharacter v.Completion (sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n))
      (generalLinearBorelDiagonal n v b i) * χ i (generalLinearBorelDiagonal n v b i) : ℂˣ) * f 1 := by
  have h := hf.2 b 1
  rwa [mul_one, sqrt_modularCharacter_generalLinearBorel, ← Units.val_mul, generalLinearBorelCharacter_apply,
    generalLinearBorelCharacter_apply, ← Finset.prod_mul_distrib] at h

/-- A function in a principal series that is fixed by the integral points is determined by its value at `1`. -/
private theorem eq_of_mem_principalSeries_of_apply_one_eq {χ : Fin n → v.Completionˣ →* ℂˣ}
    {f f' : Points (generalLinear F n) v.Completion → ℂ}
    (hf : f ∈ principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter χ))
    (hf' : f' ∈ principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter χ))
    (hK : ∀ u ∈ generalLinearIntegralPoints n v, rightTranslation _ u f = f)
    (hK' : ∀ u ∈ generalLinearIntegralPoints n v, rightTranslation _ u f' = f') (h : f 1 = f' 1) : f = f' := by
  funext g
  obtain ⟨b, u, hu, rfl⟩ := exists_eq_mul_generalLinearIntegralPoints g
  have h₁ := congrFun (hK u hu) b
  have h₂ := congrFun (hK' u hu) b
  rw [rightTranslation_apply] at h₁ h₂
  rw [h₁, h₂, apply_coe_of_mem_principalSeries hf, apply_coe_of_mem_principalSeries hf', h]

/-- The Hecke operators on the functions in a principal series: the operator of the double coset of
`diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, multiplies a function in the principal series of `χ₁, …, χₙ` that is
fixed by the integral points by `√q ^ (j (n - j))` times the `j`-th elementary symmetric function of
`χ₁(ϖ), …, χₙ(ϖ)`. -/
private theorem doubleCosetOperator_apply_of_mem_principalSeries {χ : Fin n → v.Completionˣ →* ℂˣ}
    {f : Points (generalLinear F n) v.Completion → ℂ}
    (hf : f ∈ principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter χ))
    (hK : ∀ u ∈ generalLinearIntegralPoints n v, rightTranslation _ u f = f) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) {j : ℕ} (hj : j ≤ n) :
    (rightTranslation _).doubleCosetOperator (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j) f =
      ((sqrtResidueCard v : ℂ) ^ (j * (n - j)) * (Finset.univ.val.map fun i ↦ (χ i ϖ : ℂ)).esymm j) • f := by
  have : Finite (ResidueField v.completionPlace.integers) :=
    .of_equiv _ v.residueFieldEquivCompletion.toEquiv
  have := Fintype.ofFinite (ResidueField v.completionPlace.integers)
  have hq : (Fintype.card (ResidueField v.completionPlace.integers) : ℂ) = (sqrtResidueCard v : ℂ) ^ 2 := by
    rw [sqrtResidueCard_sq, ← Nat.card_eq_fintype_card, Nat.card_congr v.residueFieldEquivCompletion.toEquiv]
  have hK' := Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mpr hK
  have h := (rightTranslation _).doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_generalLinearHeckeElement hϖ (Function.surjInv_eq residue_surjective) hj) hK'
  rw [finsum_eq_sum_of_fintype] at h
  refine eq_of_mem_principalSeries_of_apply_one_eq (χ := χ) ?_ ?_ ?_ ?_ ?_
  · rw [h]
    exact Submodule.sum_mem _ fun c _ ↦ (principalSeries _ _).apply_mem_toSubmodule _ hf
  · exact Submodule.smul_mem _ _ hf
  · exact Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mp
      ((rightTranslation _).doubleCosetOperator_apply_mem_weightSpace _ hK')
  · exact fun u hu ↦ by rw [map_smul, hK u hu]
  · -- the values at `1` of the translates by the representatives
    have h₁ (c : MinusculeIndex n j (ResidueField v.completionPlace.integers)) :
        rightTranslation _ ((generalLinearBorelPoints n v).symm (minusculeRepresentative ϖ c.1.1
          (algebraMap v.completionPlace.integers v.Completion ∘ Function.surjInv residue_surjective ∘ c.2)) :
            Points (generalLinear F n) v.Completion) f 1 =
          ((∏ i ∈ c.1.1, sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n) * χ i ϖ : ℂˣ) : ℂ) * f 1 := by
      rw [rightTranslation_apply, one_mul, apply_coe_of_mem_principalSeries hf,
        generalLinearBorelDiagonal_minusculeRepresentative, ← Finset.univ_inter c.1.1, ← Finset.prod_ite_mem]
      refine congrArg (fun z : ℂˣ ↦ (z : ℂ) * f 1) (Finset.prod_congr rfl fun i _ ↦ ?_)
      by_cases hi : i ∈ c.1.1 <;> simp [hi, unramifiedCharacter_completion_apply, hϖ, -unramifiedCharacter_apply]
    rw [h, Finset.sum_apply, Finset.sum_congr rfl fun c _ ↦ h₁ c, sum_minusculeIndex fun I : Finset (Fin n) ↦
      ((∏ i ∈ I, sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n) * χ i ϖ : ℂˣ) : ℂ) * f 1, Pi.smul_apply, smul_eq_mul,
      Finset.esymm_map_val, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    -- the powers of `√q`
    have h₂ : sqrtResidueCard v ^ (2 * Fintype.card (InversionPlace I)) *
        ∏ i ∈ I, sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n) = sqrtResidueCard v ^ (j * (n - j)) := by
      have h₃ := two_mul_card_inversionPlace_add_sum I
      rw [(Finset.mem_powersetCard.mp hI).2] at h₃
      rw [Finset.prod_zpow_eq_zpow_sum, ← zpow_natCast, ← zpow_add, ← zpow_natCast, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hj, Nat.cast_ofNat, h₃]
    rw [nsmul_eq_mul, Nat.cast_pow, hq, ← pow_mul, Finset.prod_mul_distrib, Units.val_mul, ← mul_assoc, ← mul_assoc,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, h₂, Units.val_pow_eq_pow_val, Units.coe_prod]

variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points (generalLinear F n) v.Completion) W}

/-- **The Hecke eigenvalues of a constituent of a principal series.** Let `σ` be a constituent of the principal series
of the characters `χ₁, …, χₙ` of `F_vˣ`, and let `w` be a vector of `σ` that is fixed by the integral points. The
operator of the double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, multiplies `w` by `√q ^ (j (n - j))`
times the `j`-th elementary symmetric function of `χ₁(ϖ), …, χₙ(ϖ)`. -/
theorem IsConstituentOfPrincipalSeries.doubleCosetOperator_apply_generalLinear {χ : Fin n → v.Completionˣ →* ℂˣ}
    (hσ : IsConstituentOfPrincipalSeries (generalLinearBorelCharacter χ) σ) {w : W}
    (hw : ∀ u ∈ generalLinearIntegralPoints n v, σ u w = w) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) {j : ℕ} (hj : j ≤ n) :
    σ.doubleCosetOperator (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j) w =
      ((sqrtResidueCard v : ℂ) ^ (j * (n - j)) * (Finset.univ.val.map fun i ↦ (χ i ϖ : ℂ)).esymm j) • w := by
  obtain ⟨S, φ, hφ⟩ := hσ
  have : CompactSpace (generalLinearIntegralPoints n v) :=
    isCompact_iff_compactSpace.mp isHyperspecial_generalLinearIntegralPoints.isCompact
  -- the vector `w` is the image of a fixed function, by averaging
  have := isSmooth_principalSeries (generalLinearBorel n v) (generalLinearBorelCharacter χ)
  have hU : HasUnitProOrder ℂ (generalLinearIntegralPoints n v) := hasUnitProOrder_of_algebra ℚ
  have hφ' := Representation.IntertwiningMap.invariantsMap_surjective (V := S.toSubmodule) hU
    (φ.res (generalLinearIntegralPoints n v).subtype) (by rwa [Representation.IntertwiningMap.coe_res])
  obtain ⟨⟨s, hs⟩, hsw⟩ := hφ' ⟨w, fun u ↦ hw u u.2⟩
  replace hsw : φ s = w := by simpa using congrArg Subtype.val hsw
  -- so the claim follows from the claim for functions
  have h := doubleCosetOperator_apply_of_mem_principalSeries s.1.2 (fun u hu ↦
    congrArg (fun f : S.toSubmodule ↦ f.1.1) (hs ⟨u, hu⟩)) hϖ hj
  have h' : S.toRepresentation.doubleCosetOperator (generalLinearIntegralPoints n v)
      (generalLinearHeckeElement n ϖ j) s =
        ((sqrtResidueCard v : ℂ) ^ (j * (n - j)) * (Finset.univ.val.map fun i ↦ (χ i ϖ : ℂ)).esymm j) • s := by
    refine Subtype.ext (Subtype.ext (Eq.trans ?_ h))
    exact Representation.doubleCosetOperator_apply_map ((Submodule.subtype _).comp (Submodule.subtype _))
      (fun _ _ _ ↦ rfl) s
  rw [← hsw, ← map_smul, ← h']
  exact (Representation.doubleCosetOperator_apply_map φ.toLinearMap
    (fun g _ x ↦ Representation.IntertwiningMap.isIntertwining _ _ φ g x) s).symm

/-- **The Hecke eigenvalue for `GL₂`**: on the vectors of a constituent of the principal series of `χ₁` and `χ₂` that
are fixed by the integral points, the operator of the double coset of `diag(ϖ, 1)` is multiplication by
`q ^ (1/2) (χ₁(ϖ) + χ₂(ϖ))`. -/
theorem IsConstituentOfPrincipalSeries.doubleCosetOperator_apply_generalLinear_two
    {σ : Representation ℂ (Points (generalLinear F 2) v.Completion) W} {χ : Fin 2 → v.Completionˣ →* ℂˣ}
    (hσ : IsConstituentOfPrincipalSeries (generalLinearBorelCharacter χ) σ) {w : W}
    (hw : ∀ u ∈ generalLinearIntegralPoints 2 v, σ u w = w) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    σ.doubleCosetOperator (generalLinearIntegralPoints 2 v) (generalLinearHeckeElement 2 ϖ 1) w =
      ((Real.sqrt (Nat.card v.ResidueField) : ℂ) * (χ 0 ϖ + χ 1 ϖ)) • w := by
  rw [hσ.doubleCosetOperator_apply_generalLinear hw hϖ one_le_two, val_sqrtResidueCard, Finset.esymm_map_val]
  simp [Finset.powersetCard_one, Fin.sum_univ_two]

variable {Φ : GeometricFrobenius v}

/-- The Hecke eigenvalues in terms of the Satake parameter: if `diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of `σ`, then
the operator of the double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, multiplies the vectors of `σ` that
are fixed by the integral points by `√q ^ (j (n - j))` times the `j`-th elementary symmetric function of `x₁, …, xₙ`. -/
theorem IsSatakeParameter.doubleCosetOperator_apply_generalLinear {x : Fin n → ℂˣ}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element)) {w : W}
    (hw : ∀ u ∈ generalLinearIntegralPoints n v, σ u w = w) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) {j : ℕ} (hj : j ≤ n) :
    σ.doubleCosetOperator (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j) w =
      ((sqrtResidueCard v : ℂ) ^ (j * (n - j)) * (Finset.univ.val.map fun i ↦ (x i : ℂ)).esymm j) • w := by
  obtain ⟨s, hs⟩ := hx.exists_isConstituentOfPrincipalSeries_generalLinear
  rw [hs.doubleCosetOperator_apply_generalLinear hw hϖ hj]
  simp only [MonoidHom.coe_ofClass, unramifiedCharacter_completion_apply, hϖ, zpow_one]
  rw [show (fun i ↦ (x (s i) : ℂ)) = (fun i ↦ (x i : ℂ)) ∘ s from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **The Hecke polynomial in terms of the Satake parameter.** Let `diag(x₁, …, xₙ) ⋊ Φ` be a Satake parameter of `σ`,
and let `w ≠ 0` be a vector that is fixed by the integral points. Let `T j` be the eigenvalue on `w` of the operator of
the double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, for `j = 0, …, n`. Then the Hecke polynomial
`∑ⱼ (-1) ^ j q ^ (j (j - 1) / 2) (T j) X ^ (n - j)` is the product of the factors `X - √q ^ (n - 1) xᵢ`. -/
theorem IsSatakeParameter.glnHeckePolynomial_eq_prod_X_sub_C {x : Fin n → ℂˣ}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element)) {w : W}
    (hw₀ : w ≠ 0) (hw : ∀ u ∈ generalLinearIntegralPoints n v, σ u w = w) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) {T : Fin (n + 1) → ℂ}
    (hT : ∀ j : Fin (n + 1),
      σ.doubleCosetOperator (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j) w = T j • w) :
    glnHeckePolynomial n (Nat.card v.ResidueField : ℂ) T =
      ∏ i, (Polynomial.X - Polynomial.C ((sqrtResidueCard v : ℂ) ^ (n - 1) * x i)) := by
  rw [← sqrtResidueCard_sq, glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm (sqrtResidueCard v).isUnit]
  exact fun j ↦ smul_left_injective ℂ hw₀
    ((hT j).symm.trans (hx.doubleCosetOperator_apply_generalLinear hw hϖ j.is_le))

/-- **Uniqueness of the Satake parameter in the diagonal torus.** If `diag(x₁, …, xₙ) ⋊ Φ` and `diag(y₁, …, yₙ) ⋊ Φ` are
Satake parameters of a representation of `GL_n(F_v)`, then the `yᵢ` are a permutation of the `xᵢ`. -/
theorem IsSatakeParameter.exists_perm_generalLinear {x y : Fin n → ℂˣ}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element))
    (hy : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter y Φ.element)) :
    ∃ s : Equiv.Perm (Fin n), y = x ∘ s := by
  obtain ⟨w, hw₀, hw⟩ := exists_forall_mem_generalLinearIntegralPoints_apply_eq hx.exists_fixed
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have hT (j : Fin (n + 1)) := hx.doubleCosetOperator_apply_generalLinear hw (ϖ := .mk0 a ha) hϖ j.is_le
  -- both parameters give the roots of the Hecke polynomial of `w`
  obtain ⟨s, hs⟩ := Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C
    ((hx.glnHeckePolynomial_eq_prod_X_sub_C hw₀ hw hϖ hT).symm.trans
      (hy.glnHeckePolynomial_eq_prod_X_sub_C hw₀ hw hϖ hT))
  exact ⟨s, funext fun i ↦ Units.ext (mul_left_cancel₀ (pow_ne_zero (n - 1) (sqrtResidueCard v).ne_zero) (hs i))⟩

/-- **Uniqueness of the Satake parameter for `GL_n`**: two Satake parameters of a representation of `GL_n(F_v)` are
conjugate under the dual group. This is the statement of `IsSatakeParameter.exists_conj` for `GL_n`. The representation
need not be irreducible here. -/
theorem IsSatakeParameter.exists_conj_generalLinear {x y : (generalLinearDualGroup F n).LGroup k}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ x)
    (hy : IsSatakeParameter (generalLinearDualGroup F n) Φ σ y) : ∃ g : (generalLinearDualGroup F n).Points,
      y = SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹ := by
  obtain ⟨x', g, rfl⟩ := hx.exists_eq_conj_generalLinearParameter
  obtain ⟨y', h, rfl⟩ := hy.exists_eq_conj_generalLinearParameter
  have hx' := hx.conj g⁻¹
  have hy' := hy.conj h⁻¹
  simp only [map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, inv_inv] at hx' hy'
  obtain ⟨u, hu⟩ := (exists_generalLinearParameter_eq_conj_iff (w := Φ.element)).mpr (hx'.exists_perm_generalLinear hy')
  refine ⟨h * u * g⁻¹, ?_⟩
  rw [hu]
  simp only [map_mul, map_inv]
  group

end Functoriality
