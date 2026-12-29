/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
import Functoriality.Chebotarev.ZetaFunction
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Zeta.DivisorClass
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The L-series of a character of the divisor class group

Let `F` be a function field over a finite field `k` with `q` elements, let `g` be its genus, and let `χ` be a character
of the group of divisor classes of `F`, with values in a commutative ring `R`. The L-series of `χ` is the power series
`L(χ) = ∑ χ(D) X ^ deg D` over the effective divisors `D`. For the trivial character it is the zeta series of `F`.
Everything here happens in rings of power series, so there is no convergence of complex series to discuss.

## Main definitions

* `divisorClassLSeries hF χ`: the L-series of `χ`, an element of `R⟦X⟧`.

## Main results

* `hasProd_divisorClassLSeries`: the Euler product, over the places of `F`.
* `divisorClassLSeries_eq_rescale`: a twist of `χ` by a character `c ↦ z ^ deg c` replaces `X` by `z X`. So the L-series
  of the characters that are trivial on the classes of degree zero come from the zeta series
  (`divisorClassLSeries_one`).
* `zetaSeries_eq_mul_divisorClassLSeries`: let `M` be a separable quadratic extension of `F` that is unramified at all
  places, and let `χ` have the value `1` at the places that split in `M` and the value `-1` at the inert places. Then
  the zeta series of `M` is the product of the zeta series of `F` and `L(χ)`.
* `pow_mul_coeff_divisorClassLSeries`, `coeff_divisorClassLSeries_eq_mul_coeff_inv`: **the functional equation**. If `χ`
  is not trivial on the classes of degree zero, then the coefficients satisfy
  `aₙ(χ) = χ(W) q ^ (n + 1 - g) a_{2g - 2 - n}(χ⁻¹)`, where `W` is the canonical class. The first form has no
  denominators and holds in every domain `R`, the second one is for fields in which `q` is not zero.
* `exists_polynomial_eq_divisorClassLSeries`: for such a `χ` with values in a domain in which `q` is not zero, the
  L-series is a polynomial of degree `2g - 2`, and its leading coefficient is `χ(W) q ^ (g - 1)`.
* `exists_polynomial_eq_mul_zetaSeries`: the numerator `(1 - X) (1 - q X) Z` of the zeta series `Z` is a polynomial of
  degree `2g` with the leading coefficient `q ^ g`.
* `apply_canonicalClass_eq_one_of_zetaSeries_eq`: let the values of `χ` be `1` and `-1`, and let `χ` be not trivial on
  the classes of degree zero. If the zeta series of `F` times `L(χ)` is the zeta series of a function field with the
  same constants, then `χ(W) = 1`. The reason is that the numerators of both zeta series have positive leading
  coefficients, so the leading coefficient of `L(χ)` is positive, too.

The functional equation comes from the Riemann–Roch theorem, which is `dimClass_eq_degreeClass_add` for divisor
classes: the class `c` contains `(q ^ ℓ(c) - 1) / (q - 1)` effective divisors, and the values of `χ` on the classes of a
fixed degree add up to zero, so that only the powers `q ^ ℓ(c)` contribute.

## References

* M. Rosen, *Number Theory in Function Fields*, Chapter 5, for the zeta function.
-/

@[expose] public section

open TauCeti AlgebraicGeometry PowerSeries

namespace Functoriality

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {R : Type*} [CommRing R]

/-- The **L-series** of a character `χ` of the group of divisor classes of a function field over a finite field: the
power series `∑ χ(D) X ^ deg D` over the effective divisors `D`. -/
noncomputable def divisorClassLSeries (hF : IsFunctionField k F) (χ : AddChar (Place.orderSystem hF).ClassGroup R) :
    R⟦X⟧ :=
  .mk fun n ↦ ∑ᶠ D ∈ {D : Divisor k F | 0 ≤ D ∧ D.degree = n}, χ ((Place.orderSystem hF).divisorClass D)

variable {hF : IsFunctionField k F} {χ : AddChar (Place.orderSystem hF).ClassGroup R}

/-- The coefficients of the L-series are sums over the effective divisors of a fixed degree. -/
theorem coeff_divisorClassLSeries (χ : AddChar (Place.orderSystem hF).ClassGroup R) (n : ℕ) :
    coeff n (divisorClassLSeries hF χ) =
      ∑ᶠ D ∈ {D : Divisor k F | 0 ≤ D ∧ D.degree = n}, χ ((Place.orderSystem hF).divisorClass D) :=
  coeff_mk _ _

/-- The zero divisor is the only effective divisor of degree zero, so the constant coefficient of an L-series is `1`. -/
@[simp]
theorem constantCoeff_divisorClassLSeries (hF : IsFunctionField k F)
    (χ : AddChar (Place.orderSystem hF).ClassGroup R) : constantCoeff (divisorClassLSeries hF χ) = 1 := by
  have h : {D : Divisor k F | 0 ≤ D ∧ D.degree = (0 : ℕ)} = {0} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
    exact ⟨fun h ↦ (Divisor.degree_eq_zero_iff hF h.1).1 h.2, by rintro rfl; simp⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divisorClassLSeries, h, finsum_mem_singleton, map_zero,
    AddChar.map_zero_eq_one]

/-- The L-series of the trivial character is the zeta series. -/
theorem divisorClassLSeries_one (hF : IsFunctionField k F) :
    divisorClassLSeries hF (1 : AddChar _ R) = PowerSeries.map (Int.castRingHom R) (zetaSeries k F) := by
  ext n
  rw [coeff_divisorClassLSeries, coeff_map, coeff_zetaSeries, effectiveDivisorCount_def]
  simp only [one_apply, Set.finsum_mem_const, nsmul_eq_mul, mul_one, eq_intCast, Int.cast_natCast]

section Finite

variable [Finite k]

/-- A function field over a finite field has only finitely many effective divisors of a fixed degree. -/
private theorem finite_setOf_nonneg_degree_eq (hF : IsFunctionField k F) (n : ℕ) :
    {D : Divisor k F | 0 ≤ D ∧ D.degree = n}.Finite :=
  (Divisor.finite_setOf_nonneg_degree_le hF n).subset fun _ hD ↦ ⟨hD.1, hD.2.le⟩

/-- **Twists**: if two characters differ by `c ↦ z ^ deg c`, then their L-series differ by the substitution of `z X`
for `X`. -/
theorem divisorClassLSeries_eq_rescale {χ' : AddChar (Place.orderSystem hF).ClassGroup R} (z : Rˣ)
    (h : ∀ c, χ' c = χ c * (z ^ Divisor.degreeClass hF c : Rˣ)) :
    divisorClassLSeries hF χ' = rescale (z : R) (divisorClassLSeries hF χ) := by
  ext n
  rw [coeff_rescale, coeff_divisorClassLSeries, coeff_divisorClassLSeries,
    mul_finsum_mem' _ _ (finite_setOf_nonneg_degree_eq hF n)]
  exact finsum_mem_congr rfl fun D hD ↦ by
    rw [h, Divisor.degreeClass_divisorClass, hD.2, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]

/-! ### The Euler product -/

omit [Finite k] in
open Finset in
/-- The effective divisors of degree `n` are given by multiplicities at the places of degree at most `n`. -/
private theorem setOf_nonneg_degree_eq_image {n : ℕ} {s : Finset (Place k F)}
    (hs : ∀ P : Place k F, P.degree ≤ n → P ∈ s) (m : Place k F → ℕ+) (hm : ∀ P, (m P : ℕ) = P.degree) :
    {D : Divisor k F | 0 ≤ D ∧ D.degree = n} =
      WeilDivisor.ofFinsupp '' (s.weightedFinsuppAntidiag m n : Set (Place k F →₀ ℕ)) := by
  have hdeg {l : Place k F →₀ ℕ} (hl : l.support ⊆ s) :
      Divisor.degree (WeilDivisor.ofFinsupp l) = ((∑ P ∈ s, (m P : ℕ) * l P : ℕ) : ℤ) := by
    rw [Divisor.degree_eq_weightedDegree, WeilDivisor.weightedDegree_ofFinsupp,
      sum_subset hl fun P _ hP ↦ by simp [Finsupp.notMem_support_iff.1 hP]]
    push_cast
    exact sum_congr rfl fun _ _ ↦ by rw [hm, mul_comm]
  ext D
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, mem_weightedFinsuppAntidiag]
  constructor
  · rintro ⟨hD, hn⟩
    have hl : WeilDivisor.ofFinsupp (D.mapRange Int.toNat Int.toNat_zero) = D :=
      WeilDivisor.ofFinsupp_mapRange_toNat_of_nonneg hD
    have hsupp : (D.mapRange Int.toNat Int.toNat_zero).support ⊆ s := fun P hP ↦ by
      have hP' : D.coeff P ≠ 0 := by
        rwa [← WeilDivisor.support_ofFinsupp, hl, WeilDivisor.mem_support_iff] at hP
      exact hs P (by exact_mod_cast hn ▸ Divisor.degree_le_degree_of_coeff_ne_zero hD hP')
    refine ⟨_, ⟨hsupp, ?_⟩, hl⟩
    have h := hdeg hsupp
    rw [hl, hn] at h
    exact_mod_cast h.symm
  · rintro ⟨l, ⟨hsupp, hsum⟩, rfl⟩
    exact ⟨WeilDivisor.ofFinsupp_nonneg l, by rw [hdeg hsupp, hsum]⟩

open scoped PowerSeries.WithPiTopology in
/-- **The Euler product**: the L-series of `χ` is the product of the power series `(1 - χ(P) X ^ deg P)⁻¹` over all
places `P`. -/
theorem hasProd_divisorClassLSeries [TopologicalSpace R] (hF : IsFunctionField k F)
    (χ : AddChar (Place.orderSystem hF).ClassGroup R) :
    HasProd (fun P : Place k F ↦
      invOfUnit (1 - C (χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P))) * X ^ P.degree) 1)
      (divisorClassLSeries hF χ) := by
  have hd (P : Place k F) : P.degree ≠ 0 := Nat.one_le_iff_ne_zero.1 (P.one_le_degree_of_isFunctionField hF)
  let m (P : Place k F) : ℕ+ := ⟨P.degree, Nat.pos_of_ne_zero (hd P)⟩
  have hfin (n : ℕ) : {P : Place k F | (m P : ℕ) ≤ n}.Finite := Place.finite_setOf_degree_le hF n
  let a (P : Place k F) : R := χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P))
  convert hasProd_expand hfin (f := fun P ↦ mk fun n ↦ a P ^ n) fun P ↦ by simp using 1
  · -- the factors are geometric series in `X ^ deg P`
    funext P
    exact (left_inv_eq_right_inv (expand_mk_pow_mul_one_sub_C_mul_X_pow_eq_one _ (hd P) (a P))
      (mul_invOfUnit _ _ (by simp [hd P]))).symm
  · -- the coefficient of the product is a sum over the multiplicities of the effective divisors of degree `n`
    ext n
    rw [coeff_mk, coeff_prod_expand, coeff_divisorClassLSeries,
      setOf_nonneg_degree_eq_image (s := (hfin n).toFinset) (fun P hP ↦ by simpa [m] using hP) m fun P ↦ rfl,
      finsum_mem_image WeilDivisor.ofFinsupp_injective.injOn, finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := (Finset.mem_weightedFinsuppAntidiag.1 hl).1
    simp only [coeff_mk]
    rw [WeilDivisor.ofFinsupp_eq_sum, map_sum, AddChar.map_sum_eq_prod,
      ← Finset.prod_subset hl' fun P _ hP ↦ by simp [Finsupp.notMem_support_iff.1 hP]]
    exact Finset.prod_congr rfl fun P _ ↦ by rw [map_zsmul, natCast_zsmul, AddChar.map_nsmul_eq_pow]

/-! ### Quadratic extensions -/

section QuadraticExtension

/-- The identity `(1 - X ^ 2d)⁻¹ = (1 - X ^ d)⁻¹ (1 + X ^ d)⁻¹`. -/
private theorem invOfUnit_one_sub_X_pow_mul_two {d : ℕ} (hd : d ≠ 0) :
    invOfUnit (1 - C (1 : ℤ) * X ^ (d * 2)) 1 =
      invOfUnit (1 - C (1 : ℤ) * X ^ d) 1 * invOfUnit (1 - C (-1 : ℤ) * X ^ d) 1 := by
  have h (a : ℤ) {d : ℕ} (hd : d ≠ 0) : (1 - C a * X ^ d) * invOfUnit (1 - C a * X ^ d) 1 = 1 :=
    mul_invOfUnit _ _ (by simp [hd])
  have h1 := h 1 hd
  have h2 := h (-1) hd
  refine left_inv_eq_right_inv ((mul_comm _ _).trans (h 1 (mul_ne_zero hd two_ne_zero))) ?_
  rw [map_neg, map_one] at h2
  rw [map_one] at h1
  rw [map_one, map_neg, map_one, pow_mul]
  linear_combination ((1 - -1 * X ^ d) * invOfUnit (1 - -1 * X ^ d) (1 : ℤˣ)) * h1 + h2

variable {M : Type*} [Field M] [Algebra k M] [Algebra F M] [IsScalarTower k F M] [FiniteDimensional F M]
  [Algebra.IsSeparable F M]

open Place in
omit [Finite k] in
/-- Let `v` be a place that is unramified in a quadratic extension. The product of the Euler factors of the zeta series
over the places above `v` is `(1 - X ^ d)⁻¹ (1 - ε X ^ d)⁻¹`, where `d` is the degree of `v`. Here `ε = 1` if `v`
splits, and `ε = -1` if `v` is inert. -/
private theorem prod_invOfUnit_eq (hF : IsFunctionField k F) (hM : Module.finrank F M = 2) {v : Place k F} {ε : ℤ}
    {s : Finset (Place k M)} (hs : ∀ P, P ∈ s ↔ P.restrict k F = v) (he : ∀ P ∈ s, ramificationIdx F P = 1)
    (hf : (ε = 1 ∧ ∀ P ∈ s, relativeDegree k F P = 1) ∨ (ε = -1 ∧ ∀ P ∈ s, relativeDegree k F P = 2)) :
    ∏ P ∈ s, invOfUnit (1 - C (1 : ℤ) * X ^ P.degree) 1 =
      invOfUnit (1 - C (1 : ℤ) * X ^ v.degree) 1 * invOfUnit (1 - C ε * X ^ v.degree) 1 := by
  have hv : v.degree ≠ 0 := Nat.one_le_iff_ne_zero.1 (v.one_le_degree_of_isFunctionField hF)
  have hsum := sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F v hs
  have hdeg (P) (hP : P ∈ s) : P.degree = v.degree * relativeDegree k F P := by
    rw [degree_eq_degree_restrict_mul_relativeDegree k F P, (hs P).1 hP]
  obtain ⟨rfl, hf⟩ | ⟨rfl, hf⟩ := hf
  · -- there are two places of the same degree
    rw [Finset.sum_congr rfl fun P hP ↦ by rw [he P hP, hf P hP], Finset.sum_const, hM] at hsum
    rw [Finset.prod_congr rfl fun P hP ↦ by rw [hdeg P hP, hf P hP, mul_one], Finset.prod_const,
      show s.card = 2 by simpa using hsum, sq]
  · -- there is one place of the double degree
    rw [Finset.sum_congr rfl fun P hP ↦ by rw [he P hP, hf P hP], Finset.sum_const, hM] at hsum
    rw [Finset.prod_congr rfl fun P hP ↦ by rw [hdeg P hP, hf P hP], Finset.prod_const,
      show s.card = 1 by simpa using hsum, pow_one, invOfUnit_one_sub_X_pow_mul_two hv]

open scoped PowerSeries.WithPiTopology in
/-- The Euler product of the zeta series, as the case of the trivial character. -/
private theorem hasProd_invOfUnit_zetaSeries {E : Type*} [Field E] [Algebra k E] (hE : IsFunctionField k E) :
    HasProd (fun P : Place k E ↦ invOfUnit (1 - C (1 : ℤ) * X ^ P.degree) 1) (zetaSeries k E) := by
  simpa [divisorClassLSeries_one] using hasProd_divisorClassLSeries hE (1 : AddChar _ ℤ)

open Place in
open scoped PowerSeries.WithPiTopology in
/-- **The zeta series of a quadratic extension**: let `M / F` be a separable quadratic extension that is unramified at
all places, and let `χ` be a character of the group of divisor classes of `F` that has the value `1` at the places that
split in `M` and the value `-1` at the inert places. Then the zeta series of `M` is the product of the zeta series of
`F` and the L-series of `χ`. -/
theorem zetaSeries_eq_mul_divisorClassLSeries (hM : Module.finrank F M = 2)
    {χ : AddChar (Place.orderSystem hF).ClassGroup ℤ} (he : ∀ P : Place k M, ramificationIdx F P = 1)
    (hf : ∀ P : Place k M, relativeDegree k F P =
      if χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint (P.restrict k F))) = 1 then 1 else 2) :
    zetaSeries k M = zetaSeries k F * divisorClassLSeries hF χ := by
  let E (ε : ℤ) (d : ℕ) : ℤ⟦X⟧ := invOfUnit (1 - C ε * X ^ d) 1
  let a (v : Place k F) : ℤ := χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint v))
  -- the product over the places above `v`
  have hv (v : Place k F) : HasProd (fun P : {P : Place k M // P.restrict k F = v} ↦ E 1 P.1.degree)
      (E 1 v.degree * E (a v) v.degree) := by
    have hfin := Place.finite_setOf_restrict_eq (k' := k) (F' := M) k F v
    have hs (P : Place k M) : P ∈ hfin.toFinset ↔ P.restrict k F = v := by simp
    have h := prod_invOfUnit_eq (ε := a v) hF hM hs (fun P _ ↦ he P) <| by
      by_cases h1 : a v = 1
      · exact .inl ⟨h1, fun P hP ↦ by rw [hf, (hs P).1 hP]; exact ite_eq_left h1⟩
      · exact .inr ⟨(Int.isUnit_iff.1 (AddChar.val_isUnit χ _)).resolve_left h1,
          fun P hP ↦ by rw [hf, (hs P).1 hP]; exact ite_eq_right h1⟩
    exact h ▸ (Equiv.subtypeEquivRight hs).hasProd_iff.1 (hfin.toFinset.hasProd fun P ↦ E 1 P.degree)
  -- the product over the places of `M` is a product over the places of `F`
  have h1 := (Equiv.sigmaFiberEquiv fun P : Place k M ↦ P.restrict k F).hasProd_iff.2
    (hasProd_invOfUnit_zetaSeries (hF.finite_extension (E := M)))
  have h2 := h1.sigma hv
  exact h2.unique ((hasProd_invOfUnit_zetaSeries hF).mul (hasProd_divisorClassLSeries hF χ))

end QuadraticExtension

/-! ### Sums over divisor classes -/

/-- A function field over a finite field has only finitely many divisor classes of a fixed degree. -/
private theorem finite_degreeClass_fiber (hF : IsFunctionField k F) (n : ℤ) :
    (⇑(Divisor.degreeClass hF) ⁻¹' {n}).Finite :=
  Divisor.finite_preimage_degreeClass_singleton hF (Divisor.finite_ker_degreeClass hF) n

omit [Finite k] in
/-- The number of effective divisors in a divisor class. -/
private noncomputable def effectiveCount (hF : IsFunctionField k F) (c : (Place.orderSystem hF).ClassGroup) : ℕ :=
  {E : Divisor k F | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c}.ncard

/-- The coefficients of the L-series as sums over divisor classes. -/
private theorem coeff_divisorClassLSeries_eq_finsum (χ : AddChar (Place.orderSystem hF).ClassGroup R) (n : ℕ) :
    coeff n (divisorClassLSeries hF χ) =
      ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}, effectiveCount hF c * χ c := by
  rw [coeff_divisorClassLSeries, ← finsum_mem_fiberwise_of_mapsTo (g := (Place.orderSystem hF).divisorClass)
    (t := ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}) (fun D hD ↦ by simpa using hD.2)
    ((finite_setOf_nonneg_degree_eq hF n).inter_of_left _)]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  have h : {D : Divisor k F | 0 ≤ D ∧ D.degree = n} ∩ ⇑(Place.orderSystem hF).divisorClass ⁻¹' {c} =
      {E : Divisor k F | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c} := by
    ext D
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, ?_⟩
    rintro ⟨h0, rfl⟩
    exact ⟨⟨h0, by simpa using hc⟩, rfl⟩
  rw [h, effectiveCount, ← nsmul_eq_mul, ← Set.finsum_mem_const]
  exact finsum_mem_congr rfl fun D hD ↦ by rw [hD.2]

/-- The number `q - 1` is not zero. -/
private theorem natCard_sub_one_ne_zero (k : Type*) [Field k] [Finite k] : (Nat.card k : ℤ) - 1 ≠ 0 := by
  have : 1 < Nat.card k := Finite.one_lt_card
  omega

/-- The number of effective divisors in the class `c` is `(q ^ ℓ(c) - 1) / (q - 1)`. -/
private theorem sub_one_mul_effectiveCount (hex : IsIntegrallyClosedIn k F) (c : (Place.orderSystem hF).ClassGroup) :
    ((Nat.card k : ℤ) - 1) * effectiveCount hF c = Nat.card k ^ Divisor.dimClass hF c - 1 := by
  have h := Divisor.natCard_pow_dimClass_sub_one hF c
  rw [natCard_algebraicClosure_eq_of_isIntegrallyClosedIn hex] at h
  have h1 : 1 ≤ Nat.card k := Nat.card_pos
  have h2 : 1 ≤ Nat.card k ^ Divisor.dimClass hF c := Nat.one_le_pow _ _ h1
  zify [h1, h2] at h
  exact h.symm

omit [Finite k] in
/-- Orthogonality: the values of a character that is not trivial in degree zero add up to zero on the classes of a fixed
degree. -/
private theorem finsum_mul_apply_eq_zero [IsDomain R] (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) (n : ℤ)
    (r : R) : ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {n}, r * χ c = 0 := by
  obtain ⟨t, ht, hχt⟩ := hχ
  -- the translation by `t` permutes these classes
  have h : ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {n}, χ c =
      ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {n}, χ (t + c) :=
    (finsum_mem_eq_of_bijOn (t + ·) (Set.BijOn.mk (fun c hc ↦ by simpa [ht] using hc) (add_right_injective t).injOn
      fun c hc ↦ ⟨-t + c, by simpa [ht] using hc, by simp⟩) fun _ _ ↦ rfl).symm
  have h' : (χ t - 1) * ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {n}, χ c = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, mul_finsum_mem]
    simpa only [AddChar.map_add_eq_mul] using h.symm
  rw [← mul_finsum_mem, (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hχt), mul_zero]

/-! ### The functional equation -/

omit [Finite k] in
/-- **The Riemann–Roch theorem** for divisor classes. -/
theorem dimClass_eq_degreeClass_add (hex : IsIntegrallyClosedIn k F) (c : (Place.orderSystem hF).ClassGroup) :
    (Divisor.dimClass hF c : ℤ) =
      Divisor.degreeClass hF c + 1 - genus k F + Divisor.dimClass hF (canonicalClass hF hex - c) := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  obtain ⟨W, hW⟩ := (Place.orderSystem hF).divisorClass_surjective (canonicalClass hF hex)
  have h := Divisor.isRiemannRochDivisor_iff.1 (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex hW) D
  rw [← hW, ← map_sub, Divisor.dimClass_divisorClass, Divisor.dimClass_divisorClass, Divisor.degreeClass_divisorClass,
    h]

/-- **The functional equation of the L-series**, without denominators: if `χ` is not trivial on the classes of degree
zero, then for `m + n = 2g - 2` the coefficients satisfy `q ^ (g - 1) aₙ(χ) = χ(W) q ^ n aₘ(χ⁻¹)`, where `W` is the
canonical class. -/
theorem pow_mul_coeff_divisorClassLSeries [IsDomain R] (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) {m n : ℕ} (h : m + n + 2 = 2 * genus k F) :
    (Nat.card k : R) ^ (genus k F - 1) * coeff n (divisorClassLSeries hF χ) =
      χ (canonicalClass hF hex) * (Nat.card k : R) ^ n * coeff m (divisorClassLSeries hF χ⁻¹) := by
  set q := Nat.card k
  set g := genus k F
  set W := canonicalClass hF hex
  -- the numbers of effective divisors in a class `c` of degree `n` and in `W - c` are related by Riemann–Roch
  obtain ⟨e, he⟩ : ∃ e : ℤ, ∀ c, Divisor.degreeClass hF c = n →
      (q : ℤ) ^ (g - 1) * effectiveCount hF c = q ^ n * effectiveCount hF (W - c) + e := by
    refine ⟨(q ^ n - q ^ (g - 1)) / (q - 1), fun c hc ↦ ?_⟩
    rw [← sub_eq_iff_eq_add']
    refine Int.eq_ediv_of_mul_eq_right (natCard_sub_one_ne_zero k) ?_
    have h1 := sub_one_mul_effectiveCount hex c
    have h2 := sub_one_mul_effectiveCount hex (W - c)
    have h3 : (Divisor.dimClass hF c : ℤ) = Divisor.degreeClass hF c + 1 - g + Divisor.dimClass hF (W - c) :=
      dimClass_eq_degreeClass_add hex c
    have h4 : g - 1 + Divisor.dimClass hF c = n + Divisor.dimClass hF (W - c) := by omega
    have h5 : (q : ℤ) ^ (g - 1) * q ^ Divisor.dimClass hF c = q ^ n * q ^ Divisor.dimClass hF (W - c) := by
      rw [← pow_add, h4, pow_add]
    linear_combination (q : ℤ) ^ (g - 1) * h1 - (q : ℤ) ^ n * h2 + h5
  -- the classes of degree `m` are the classes `W - c`, where `c` has the degree `n`
  have hm : coeff m (divisorClassLSeries hF χ⁻¹) =
      ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}, effectiveCount hF (W - c) * χ (c - W) := by
    rw [coeff_divisorClassLSeries_eq_finsum]
    have hW : Divisor.degreeClass hF W = 2 * g - 2 := degreeClass_canonicalClass hF hex
    refine (finsum_mem_eq_of_bijOn (W - ·) (Set.BijOn.mk (fun c hc ↦ ?_) (sub_right_injective).injOn
      fun c hc ↦ ⟨W - c, ?_, by simp⟩) fun c _ ↦ by simp).symm
    all_goals
      simp only [Set.mem_preimage, Set.mem_singleton_iff, map_sub] at hc ⊢
      omega
  have hsub (c) : χ W * χ (c - W) = χ c := by rw [← AddChar.map_add_eq_mul, add_sub_cancel]
  calc (q : R) ^ (g - 1) * coeff n (divisorClassLSeries hF χ)
      = ∑ᶠ c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)},
          (χ W * (q : R) ^ n * (effectiveCount hF (W - c) * χ (c - W)) + e * χ c) := by
        rw [coeff_divisorClassLSeries_eq_finsum, mul_finsum_mem]
        refine finsum_mem_congr rfl fun c hc ↦ ?_
        have := congrArg (Int.cast : ℤ → R) (he c hc)
        push_cast at this
        linear_combination χ c * this - (q : R) ^ n * effectiveCount hF (W - c) * hsub c
    _ = χ W * (q : R) ^ n * coeff m (divisorClassLSeries hF χ⁻¹) := by
        rw [finsum_mem_add_distrib (finite_degreeClass_fiber hF n), finsum_mul_apply_eq_zero hχ, add_zero, hm,
          mul_finsum_mem]

/-- **The functional equation of the L-series** over a field in which `q` is not zero: if `χ` is not trivial on the
classes of degree zero, then for `m + n = 2g - 2` the coefficients satisfy `aₙ(χ) = χ(W) q ^ (n + 1 - g) aₘ(χ⁻¹)`, where
`W` is the canonical class. -/
theorem coeff_divisorClassLSeries_eq_mul_coeff_inv {K : Type*} [Field K]
    {χ : AddChar (Place.orderSystem hF).ClassGroup K} (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) (hq : (Nat.card k : K) ≠ 0) {m n : ℕ}
    (h : m + n + 2 = 2 * genus k F) :
    coeff n (divisorClassLSeries hF χ) = χ (canonicalClass hF hex) * (Nat.card k : K) ^ ((n : ℤ) + 1 - genus k F) *
      coeff m (divisorClassLSeries hF χ⁻¹) := by
  have hg : ((n : ℤ) + 1 - genus k F) = n - (genus k F - 1 : ℕ) := by omega
  rw [hg, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
  have := pow_mul_coeff_divisorClassLSeries hex hχ h
  field_simp
  linear_combination this

/-! ### The L-series is a polynomial -/

/-- If `χ` is not trivial on the classes of degree zero, then the coefficients of its L-series in degrees larger than
`2g - 2` are zero. -/
theorem coeff_divisorClassLSeries_eq_zero [IsDomain R] (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) {n : ℕ} (h : 2 * genus k F < n + 2) :
    coeff n (divisorClassLSeries hF χ) = 0 := by
  -- all classes of degree `n` have the dimension `n + 1 - g`, so they contain the same number of effective divisors
  have hdim (c) (hc : c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}) :
      Divisor.dimClass hF c = n + 1 - genus k F := by
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [Set.mem_preimage, Set.mem_singleton_iff, Divisor.degreeClass_divisorClass] at hc
    have := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex (D := D) (by omega)
    rw [Divisor.dimClass_divisorClass]
    omega
  obtain ⟨e, he⟩ : ((Nat.card k : ℤ) - 1) ∣ Nat.card k ^ (n + 1 - genus k F) - 1 := sub_one_dvd_pow_sub_one _ _
  rw [coeff_divisorClassLSeries_eq_finsum, ← finsum_mul_apply_eq_zero hχ n (e : R)]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  have hc' : (effectiveCount hF c : ℤ) = e := mul_left_cancel₀ (natCard_sub_one_ne_zero k) <| by
    rw [sub_one_mul_effectiveCount hex, hdim c hc, he]
  rw [← hc', Int.cast_natCast]

omit [Finite k] in
/-- The dimension of the canonical class is the genus. -/
theorem dimClass_canonicalClass (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    Divisor.dimClass hF (canonicalClass hF hex) = genus k F := by
  obtain ⟨ω, hmem, hω⟩ := (Submodule.ne_bot_iff _).1 (weilDifferentialSpace_ne_bot hF)
  rw [← divisorClass_weilDifferentialDivisor hF hex hmem hω, Divisor.dimClass_divisorClass, dim_weilDifferentialDivisor]

open Classical in
/-- All classes of degree `2g - 2` except the canonical class contain the same number `e` of effective divisors, and the
canonical class contains `e + q ^ (g - 1)` of them. -/
private theorem exists_forall_effectiveCount_eq (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 0 < genus k F) : ∃ e : ℤ, ((Nat.card k : ℤ) - 1) * e = Nat.card k ^ (genus k F - 1) - 1 ∧
      ∀ c, Divisor.degreeClass hF c = 2 * genus k F - 2 → (effectiveCount hF c : ℤ) =
        e + if c = canonicalClass hF hex then (Nat.card k : ℤ) ^ (genus k F - 1) else 0 := by
  obtain ⟨e, he⟩ : ((Nat.card k : ℤ) - 1) ∣ Nat.card k ^ (genus k F - 1) - 1 := sub_one_dvd_pow_sub_one _ _
  refine ⟨e, he.symm, fun c hc ↦ mul_left_cancel₀ (natCard_sub_one_ne_zero k) ?_⟩
  rw [sub_one_mul_effectiveCount hex, mul_add, ← he]
  split_ifs with h
  · obtain ⟨g, hg'⟩ := Nat.exists_eq_add_of_lt hg
    rw [h, dimClass_canonicalClass, hg', zero_add, Nat.add_sub_cancel]
    ring
  · -- the dimension of the other classes is `g - 1`
    have hdim : Divisor.dimClass hF c = genus k F - 1 := by
      have h1 := dimClass_eq_degreeClass_add hex c
      obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
      rw [divisorClass_eq_canonicalClass_iff hF hex, not_and, ← Divisor.degreeClass_divisorClass hF,
        ← Divisor.dimClass_divisorClass hF] at h
      have := h hc
      omega
    rw [hdim]
    ring

/-- If `χ` is not trivial on the classes of degree zero, then the coefficient of its L-series in degree `2g - 2` is
`χ(W) q ^ (g - 1)`, where `W` is the canonical class. -/
theorem coeff_divisorClassLSeries_eq_apply_canonicalClass [IsDomain R] (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) {n : ℕ} (h : n + 2 = 2 * genus k F) :
    coeff n (divisorClassLSeries hF χ) = χ (canonicalClass hF hex) * (Nat.card k : R) ^ (genus k F - 1) := by
  classical
  obtain ⟨e, -, he⟩ := exists_forall_effectiveCount_eq hF hex (by omega)
  have hN (c) (hc : c ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}) : (effectiveCount hF c : R) * χ c =
      e * χ c + if c = canonicalClass hF hex then χ c * (Nat.card k : R) ^ (genus k F - 1) else 0 := by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hc
    have := congrArg (Int.cast : ℤ → R) (he c (by omega))
    push_cast at this
    rw [this]
    split_ifs <;> ring
  have hW : canonicalClass hF hex ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, degreeClass_canonicalClass]
    omega
  rw [coeff_divisorClassLSeries_eq_finsum, finsum_mem_congr rfl hN,
    finsum_mem_add_distrib (finite_degreeClass_fiber hF n), finsum_mul_apply_eq_zero hχ, zero_add,
    finsum_eq_single _ (canonicalClass hF hex) fun c hc ↦ by simp [hc]]
  simp [hW]

/-- Let the coefficient `c` of a power series in degree `n` be not zero, and let the coefficients in larger degrees be
zero. Then the power series is a polynomial of degree `n` with the leading coefficient `c`. -/
private theorem exists_polynomial_eq_of_coeff_eq_zero {f : R⟦X⟧} {n : ℕ} {c : R} (hn : coeff n f = c) (hc : c ≠ 0)
    (h : ∀ m, n < m → coeff m f = 0) :
    ∃ P : Polynomial R, (P : R⟦X⟧) = f ∧ P.natDegree = n ∧ P.leadingCoeff = c := by
  have hP : (trunc (n + 1) f).coeff n = c := by rw [coeff_trunc, ite_eq_left n.lt_succ_self, hn]
  have hd : (trunc (n + 1) f).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Nat.lt_succ_iff.1 (natDegree_trunc_lt f n)) (hP ▸ hc)
  exact ⟨_, coe_trunc_eq_self_of_coeff_eq_zero h, hd, by rw [Polynomial.leadingCoeff, hd, hP]⟩

/-- If there is a character that is not trivial on the classes of degree zero, then the genus is positive: otherwise all
coefficients of the L-series are zero. -/
private theorem genus_pos_of_exists_apply_ne_one [IsDomain R] (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) : 0 < genus k F := by
  by_contra! h
  have h0 := coeff_divisorClassLSeries_eq_zero hex hχ (n := 0) (by omega)
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_divisorClassLSeries] at h0
  exact one_ne_zero h0

/-- **The L-series is a polynomial** if `χ` is not trivial on the classes of degree zero and `q` is not zero in `R`: its
degree is `2g - 2`, and its leading coefficient is `χ(W) q ^ (g - 1)`, where `W` is the canonical class. The genus `g`
is positive in this case. -/
theorem exists_polynomial_eq_divisorClassLSeries [IsDomain R] (hex : IsIntegrallyClosedIn k F)
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) (hq : (Nat.card k : R) ≠ 0) :
    ∃ P : Polynomial R, (P : R⟦X⟧) = divisorClassLSeries hF χ ∧ P.natDegree + 2 = 2 * genus k F ∧
      P.leadingCoeff = χ (canonicalClass hF hex) * (Nat.card k : R) ^ (genus k F - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = 2 * genus k F :=
    ⟨2 * genus k F - 2, by have := genus_pos_of_exists_apply_ne_one hex hχ; omega⟩
  obtain ⟨P, hP, hd, hl⟩ := exists_polynomial_eq_of_coeff_eq_zero
    (coeff_divisorClassLSeries_eq_apply_canonicalClass hex hχ hn)
    (mul_ne_zero (AddChar.val_isUnit χ _).ne_zero (pow_ne_zero _ hq))
    fun m hm ↦ coeff_divisorClassLSeries_eq_zero hex hχ (by omega)
  exact ⟨P, hP, by rw [hd, hn], hl⟩

end Finite

/-! ### The numerator of the zeta series -/

section Zeta

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The number of divisor classes of degree `n` is the class number, because there is a divisor of degree one. -/
private theorem ncard_degreeClass_fiber (n : ℕ) :
    (⇑(Divisor.degreeClass (IsGlobalFunctionField.isFunctionField k F)) ⁻¹' {(n : ℤ)}).ncard =
      Divisor.classNumber (IsGlobalFunctionField.isFunctionField k F) := by
  obtain ⟨D, hD⟩ := exists_divisor_degree_eq_one k F
  rw [← Nat.card_coe_set_eq]
  exact Divisor.natCard_preimage_degreeClass_singleton _ (D := n • D) (by simp [hD])

/-- The number `Aₙ` of effective divisors of degree `n ≥ 2g - 1` satisfies `(q - 1) Aₙ = h (q ^ (n + 1 - g) - 1)`,
where `h` is the class number. -/
private theorem sub_one_mul_effectiveDivisorCount {n : ℕ} (hn : 2 * genus k F ≤ n + 1) :
    ((Nat.card k : ℤ) - 1) * effectiveDivisorCount k F n =
      Divisor.classNumber (IsGlobalFunctionField.isFunctionField k F) * (Nat.card k ^ (n + 1 - genus k F) - 1) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have h := natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
    (IsGlobalFunctionField.isFunctionField k F) (IsGlobalFunctionField.isIntegrallyClosedIn k F) (n := n) (by omega)
  rw [Nat.card_coe_set_eq, ncard_degreeClass_fiber] at h
  have h1 : 1 ≤ Nat.card k := Nat.card_pos
  have h2 : 1 ≤ Nat.card k ^ (n + 1 - genus k F) := Nat.one_le_pow _ _ h1
  zify [h1, h2] at h
  exact h

/-- In degree `n = 2g - 2` the number of effective divisors is larger by `q ^ (g - 1)` than the formula for larger
degrees says. -/
private theorem sub_one_mul_effectiveDivisorCount_of_add_two_eq {n : ℕ} (hn : n + 2 = 2 * genus k F) :
    ((Nat.card k : ℤ) - 1) * effectiveDivisorCount k F n =
      Divisor.classNumber (IsGlobalFunctionField.isFunctionField k F) * (Nat.card k ^ (genus k F - 1) - 1) +
        (Nat.card k - 1) * Nat.card k ^ (genus k F - 1) := by
  classical
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hex := IsGlobalFunctionField.isIntegrallyClosedIn k F
  obtain ⟨e, he', he⟩ := exists_forall_effectiveCount_eq hF hex (by omega)
  have hW : canonicalClass hF hex ∈ ⇑(Divisor.degreeClass hF) ⁻¹' {(n : ℤ)} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, degreeClass_canonicalClass]
    omega
  have h : (effectiveDivisorCount k F n : ℤ) = Divisor.classNumber hF * e + Nat.card k ^ (genus k F - 1) := by
    have h1 := congrArg (coeff n) (divisorClassLSeries_one (R := ℤ) hF)
    rw [coeff_map, coeff_zetaSeries, eq_intCast, Int.cast_id] at h1
    rw [← h1, coeff_divisorClassLSeries_eq_finsum,
      finsum_mem_congr rfl fun c hc ↦ by
        rw [one_apply, mul_one, he c (by rw [Set.mem_preimage, Set.mem_singleton_iff] at hc; omega)],
      finsum_mem_add_distrib (finite_degreeClass_fiber hF n), Set.finsum_mem_const, ncard_degreeClass_fiber,
      nsmul_eq_mul, finsum_eq_single _ (canonicalClass hF hex) fun c hc ↦ by simp [hc]]
    simp [hW]
  rw [h]
  linear_combination (Divisor.classNumber hF : ℤ) * he'

omit [IsGlobalFunctionField k F] in
/-- The coefficients of `(1 - X) (1 - q X) Z` in terms of the numbers of effective divisors. -/
private theorem coeff_add_two_mul_zetaSeries (n : ℕ) :
    coeff (n + 2) ((1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F) =
      (effectiveDivisorCount k F (n + 2) - (Nat.card k + 1) * effectiveDivisorCount k F (n + 1) +
        Nat.card k * effectiveDivisorCount k F n : ℤ) := by
  have h : (1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F =
      zetaSeries k F - C (Nat.card k + 1 : ℤ) * (X * zetaSeries k F) +
        C (Nat.card k : ℤ) * (X * (X * zetaSeries k F)) := by
    rw [map_add, map_one]
    ring
  rw [h, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_zetaSeries, coeff_zetaSeries, coeff_zetaSeries]

/-- The coefficients of `(1 - X) (1 - q X) Z` in degrees larger than `2g` are zero. -/
private theorem coeff_mul_zetaSeries_eq_zero {n : ℕ} (hn : 2 * genus k F < n) :
    coeff n ((1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F) = 0 := by
  have : Finite k := IsGlobalFunctionField.finite F
  refine mul_left_cancel₀ (natCard_sub_one_ne_zero k) ?_
  obtain - | - | n := n
  · omega
  · -- the case `n = 1` and `g = 0`
    have hg : genus k F = 0 := by omega
    have h0 := sub_one_mul_effectiveDivisorCount k F (n := 0) (by omega)
    have h1 := sub_one_mul_effectiveDivisorCount k F (n := 1) (by omega)
    have h : (1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F =
        zetaSeries k F - X * (C (Nat.card k + 1 : ℤ) * zetaSeries k F - C (Nat.card k : ℤ) * (X * zetaSeries k F)) := by
      rw [map_add, map_one]
      ring
    rw [h, map_sub, coeff_succ_X_mul, map_sub, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_zetaSeries,
      coeff_zetaSeries]
    rw [hg] at h0 h1
    linear_combination h1 - (Nat.card k + 1 : ℤ) * h0
  · have h0 := sub_one_mul_effectiveDivisorCount k F (n := n) (by omega)
    have h1 := sub_one_mul_effectiveDivisorCount k F (n := n + 1) (by omega)
    have h2 := sub_one_mul_effectiveDivisorCount k F (n := n + 2) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n + 1 = genus k F + m := Nat.exists_eq_add_of_le (by omega)
    rw [show n + 1 - genus k F = m by omega] at h0
    rw [show n + 1 + 1 - genus k F = m + 1 by omega] at h1
    rw [show n + 2 + 1 - genus k F = m + 2 by omega] at h2
    rw [coeff_add_two_mul_zetaSeries]
    linear_combination h2 - (Nat.card k + 1 : ℤ) * h1 + (Nat.card k : ℤ) * h0

/-- The coefficient of `(1 - X) (1 - q X) Z` in degree `2g` is `q ^ g`. -/
private theorem coeff_two_mul_genus_mul_zetaSeries :
    coeff (2 * genus k F) ((1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F) =
      (Nat.card k ^ genus k F : ℤ) := by
  have : Finite k := IsGlobalFunctionField.finite F
  refine mul_left_cancel₀ (natCard_sub_one_ne_zero k) ?_
  obtain hg | hg := (genus k F).eq_zero_or_pos
  · rw [hg, mul_zero, pow_zero, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_zetaSeries (IsGlobalFunctionField.isFunctionField k F)]
    simp
  · obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt hg
    have h0 := sub_one_mul_effectiveDivisorCount_of_add_two_eq k F (n := 2 * g) (by omega)
    have h1 := sub_one_mul_effectiveDivisorCount k F (n := 2 * g + 1) (by omega)
    have h2 := sub_one_mul_effectiveDivisorCount k F (n := 2 * g + 2) (by omega)
    rw [show genus k F - 1 = g by omega] at h0
    rw [show 2 * g + 1 + 1 - genus k F = g + 1 by omega] at h1
    rw [show 2 * g + 2 + 1 - genus k F = g + 2 by omega] at h2
    rw [show 2 * genus k F = 2 * g + 2 by omega, coeff_add_two_mul_zetaSeries, show genus k F = g + 1 by omega]
    linear_combination h2 - (Nat.card k + 1 : ℤ) * h1 + (Nat.card k : ℤ) * h0

/-- **The numerator of the zeta series**: the product of the zeta series and `(1 - X) (1 - q X)` is a polynomial of
degree `2g`, and its leading coefficient is `q ^ g`. -/
theorem exists_polynomial_eq_mul_zetaSeries : ∃ P : Polynomial ℤ,
    (P : ℤ⟦X⟧) = (1 - X) * (1 - C (Nat.card k : ℤ) * X) * zetaSeries k F ∧
      P.natDegree = 2 * genus k F ∧ P.leadingCoeff = Nat.card k ^ genus k F :=
  have : Finite k := IsGlobalFunctionField.finite F
  exists_polynomial_eq_of_coeff_eq_zero (coeff_two_mul_genus_mul_zetaSeries k F)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')) fun _ ↦ coeff_mul_zetaSeries_eq_zero k F

variable {k F}

/-- **The sign of the functional equation**: let `χ` be a character with the values `1` and `-1` that is not trivial on
the classes of degree zero. If the zeta series of `F` times the L-series of `χ` is the zeta series of a function field
`M` with the same constants, then `χ` has the value `1` at the canonical class. -/
theorem apply_canonicalClass_eq_one_of_zetaSeries_eq {M : Type} [Field M] [Algebra k M] [IsGlobalFunctionField k M]
    {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F} {χ : AddChar (Place.orderSystem hF).ClassGroup ℤ}
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1)
    (h : zetaSeries k M = zetaSeries k F * divisorClassLSeries hF χ) : χ (canonicalClass hF hex) = 1 := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hq : 0 < (Nat.card k : ℤ) := by exact_mod_cast Nat.card_pos
  obtain ⟨P, hP, -, hPl⟩ := exists_polynomial_eq_mul_zetaSeries k F
  obtain ⟨Q, hQ, -, hQl⟩ := exists_polynomial_eq_mul_zetaSeries k M
  obtain ⟨L, hL, -, hLl⟩ := exists_polynomial_eq_divisorClassLSeries hex hχ hq.ne'
  have hQP : Q = P * L := Polynomial.coe_injective ℤ (by rw [Polynomial.coe_mul, hP, hQ, hL, h]; ring)
  -- the leading coefficients of `P` and `Q` are positive
  have hlead := congrArg Polynomial.leadingCoeff hQP
  rw [Polynomial.leadingCoeff_mul, hPl, hQl, hLl, mul_left_comm] at hlead
  have hpos : 0 < χ (canonicalClass hF hex) :=
    pos_of_mul_pos_left (hlead ▸ pow_pos hq _) (by positivity)
  exact (Int.isUnit_iff.1 (AddChar.val_isUnit χ _)).resolve_right (by omega)

end Zeta

end Functoriality
