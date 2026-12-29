/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.ThetaCharacteristic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import Functoriality.Chebotarev.Dense
import Functoriality.Chebotarev.ZetaFunction
import Functoriality.ClassField.KummerExistence
import Functoriality.ClassField.ReciprocityMap
import Functoriality.FunctionField.LSeries
import Functoriality.Weil.FiniteExtension
import Functoriality.Weil.Inertia
import Functoriality.Weil.Topology
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.FieldTheory.Separable.SimpleRoot

/-!
# The canonical class is divisible by two

Let `F` be a global function field with the field of constants `k`, and let `W` be its canonical class, the class of the
divisors of the nonzero differentials. This file proves that `W = 2c` for some divisor class `c`. In other words, `F`
has a theta characteristic.

## Main results

* `exists_isThetaCharacteristic`: **every global function field has a theta characteristic**. The instance
  `Nonempty (ThetaCharacteristic hF hex)` says the same, so the theta characteristics are a torsor under the 2-torsion
  of the group of divisor classes.
* `exists_idele_two_mul_ord_eq`: the adelic form. There are an idele `a` and a nonzero differential `ω` with
  `2 ord_v(a_v) = ord_v(ω)` for all places `v`.
* `exists_quadraticExtension_of_addChar`: let the number of constants be odd, and let `χ` be a character of the group of
  divisor classes with the values `1` and `-1` that is not trivial on the classes of degree zero. Then `χ` belongs to a
  quadratic extension of `F` with the same constants that is unramified at all places: a place `v` splits if
  `χ(v) = 1`, and it is inert if `χ(v) = -1`.
* `apply_canonicalClass_eq_one`: every character `χ` of the group of divisor classes with `χ ^ 2 = 1` has the value `1`
  at `W`. For a `χ` that is not trivial on the classes of degree zero, `χ(W)` is the sign in the functional equation of
  the L-series of `χ`.

## The proof

If `k` has characteristic two, then half of the divisor of `dx` is a theta characteristic, for every separating element
`x` (`ThetaCharacteristic.canonical`). So let the number `q` of constants be odd.

The group of divisor classes modulo its doubles is a vector space over the field with two elements. So it is enough to
show `χ(W) = 1` for all characters `χ` with the values `1` and `-1`. If `χ` is trivial on the classes of degree zero,
then this holds because the degree `2g - 2` of `W` is even and there is a divisor of degree one. Otherwise `χ` belongs
to a quadratic extension `M` of `F` as above. Then the zeta series of `M` is the product of the zeta series of `F` and
the L-series of `χ` (`zetaSeries_eq_mul_divisorClassLSeries`), and a comparison of the leading coefficients of the
numerators shows that `χ(W)` is positive (`apply_canonicalClass_eq_one_of_zetaSeries_eq`).

The extension `M` comes from class field theory. The character `χ` gives a character of the ideles that is trivial on
`Fˣ` and on the unit ideles. By the existence theorem for the exponent two, which divides `q - 1`, it belongs to the
Kummer character of some `a ∈ Fˣ` (`exists_ideleCharacter_kummerCharacter_eq`), and `M = F(√a)`. The inertia groups
act trivially on `M`, because the character is trivial on the units at all places. The value of the Kummer character at
a Frobenius element at `v` is `χ(v)`. The field `M` has no new constants, because otherwise `χ` would be a function of
the degree.

## References

* A. Weil, *Basic Number Theory*, Springer 1967, Chapter XIII, for class field theory. The theorem that the canonical
  class is divisible by two is on page 291 (Section 12, Theorem 13).
* M. F. Atiyah, *Riemann surfaces and spin structures*, Ann. Sci. École Norm. Sup. (4) 4 (1971), 47–62. Remark 2 on
  page 61 has another proof for odd `q`: the Frobenius automorphism fixes a theta characteristic over the algebraic
  closure of `k`.
-/

@[expose] public section

open TauCeti AlgebraicGeometry
open scoped IntermediateField PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {hF : IsFunctionField k F}
  {hex : IsIntegrallyClosedIn k F}

/-! ### From the divisor classes to the ideles -/

/-- The continuous character of the ideles that belongs to a character `χ` of the group of divisor classes: its value at
an idele `x` is the value of `χ` at the class of the divisor of `x`. -/
private noncomputable def divisorClassIdeleCharacter (χ : AddChar (Place.orderSystem hF).ClassGroup ℂ) :
    Idele k F →ₜ* ℂˣ :=
  let ψ : Idele k F →* ℂˣ := MonoidHom.toHomUnits
    { toFun x := χ ((Place.orderSystem hF).divisorClass (IdeleGroup.divisor (Idele.equivIdeleGroup k F x)))
      map_one' := by rw [map_one, IdeleGroup.divisor_one, map_zero, AddChar.map_zero_eq_one]
      map_mul' x y := by rw [map_mul, IdeleGroup.divisor_mul, map_add, AddChar.map_add_eq_mul] }
  -- the kernel is open, because it contains the unit ideles
  ⟨ψ, ψ.continuous_of_isOpen_ker <| Subgroup.isOpen_mono (H₁ := Idele.unitIdeles k F) (fun x hx ↦ by
    have h : IdeleGroup.divisor (Idele.equivIdeleGroup k F x) = 0 := IdeleGroup.divisor_eq_zero_iff.2 hx
    refine Units.ext
      (?_ : χ ((Place.orderSystem hF).divisorClass (IdeleGroup.divisor (Idele.equivIdeleGroup k F x))) = 1)
    rw [h, map_zero, AddChar.map_zero_eq_one]) (Idele.isOpen_unitIdeles k F)⟩

/-- The values of the character of the ideles that belongs to `χ`. -/
private theorem coe_divisorClassIdeleCharacter (χ : AddChar (Place.orderSystem hF).ClassGroup ℂ) (x : Idele k F) :
    (divisorClassIdeleCharacter χ x : ℂ) =
      χ ((Place.orderSystem hF).divisorClass (IdeleGroup.divisor (Idele.equivIdeleGroup k F x))) := rfl

/-- The character of the ideles that belongs to `χ` is trivial on `Fˣ`, because principal divisors have the class
zero. -/
private theorem divisorClassIdeleCharacter_rational (χ : AddChar (Place.orderSystem hF).ClassGroup ℂ) (a : Fˣ) :
    divisorClassIdeleCharacter χ (Idele.rational k a) = 1 := by
  refine Units.ext ?_
  rw [coe_divisorClassIdeleCharacter, Idele.equivIdeleGroup_rational, IdeleGroup.divisor_unitEmbedding,
    (Divisor.divisorClass_eq_zero_iff hF).2 ⟨a, rfl⟩, AddChar.map_zero_eq_one, Units.val_one]

/-- The components of the character of the ideles that belongs to `χ`. -/
private theorem coe_divisorClassIdeleCharacter_ofLocal (χ : AddChar (Place.orderSystem hF).ClassGroup ℂ)
    {v : Place k F} (x : v.Completionˣ) : (divisorClassIdeleCharacter χ (Idele.ofLocal v x) : ℂ) =
      χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint v)) ^ v.completionPlace.ord (x : v.Completion) := by
  have h : IdeleGroup.divisor (Idele.equivIdeleGroup k F (Idele.ofLocal v x)) =
      v.completionPlace.ord (x : v.Completion) • WeilDivisor.ofPoint v := by
    refine WeilDivisor.ext fun u ↦ ?_
    rw [IdeleGroup.coeff_divisor, Idele.equivIdeleGroup_apply, WeilDivisor.coeff_zsmul]
    obtain rfl | hu := eq_or_ne u v
    · rw [Idele.toLocal_ofLocal_same, WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [Idele.toLocal_ofLocal_of_ne hu, WeilDivisor.coeff_ofPoint_of_ne hu, mul_zero, Units.val_one, Place.ord_one]
  rw [coe_divisorClassIdeleCharacter, h, map_zsmul, AddChar.map_zsmul_eq_zpow]

/-- A character of the Weil group that belongs to a character of the group of divisor classes is trivial on inertia. -/
private theorem apply_eq_one_of_isInertiaElement {c : WeilGroup k F →ₜ* ℂˣ}
    {χ : AddChar (Place.orderSystem hF).ClassGroup ℂ} (hc : ideleCharacter c = divisorClassIdeleCharacter χ)
    {v : Place k F} {w : WeilGroup k F} (hw : IsInertiaElement v w) : c w = 1 :=
  forall_ideleCharacterAt_eq_one_iff.1 (fun x hx ↦ Units.ext <| by
    rw [← ideleCharacter_ofLocal, hc, coe_divisorClassIdeleCharacter_ofLocal, hx, zpow_zero, Units.val_one]) w hw

/-- A character of the Weil group that belongs to a character `χ` of the group of divisor classes has the value `χ(v)`
at the geometric Frobenius elements at `v`. -/
private theorem coe_apply_geometricFrobenius {c : WeilGroup k F →ₜ* ℂˣ}
    {χ : AddChar (Place.orderSystem hF).ClassGroup ℂ} (hc : ideleCharacter c = divisorClassIdeleCharacter χ)
    {v : Place k F} (Φ : GeometricFrobenius v) :
    (c Φ.element : ℂ) = χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint v)) := by
  obtain ⟨t, ht0, ht⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have h := coe_divisorClassIdeleCharacter_ofLocal χ (Units.mk0 t ht0)
  rwa [← hc, ideleCharacter_ofLocal, ideleCharacterAt_eq_zpow (fun _ ↦ apply_eq_one_of_isInertiaElement hc) Φ,
    Units.val_mk0, ht, zpow_one, zpow_one] at h

/-- If the character of the ideles that belongs to a character `c` of the Weil group is not trivial on the ideles of
degree zero, then `c` is not trivial on the elements of degree zero. -/
private theorem exists_degree_eq_one_apply_ne_one {c : WeilGroup k F →ₜ* ℂˣ} {x : Idele k F}
    (hx : Idele.degree x = 1) (hc : ideleCharacter c x ≠ 1) : ∃ w, WeilGroup.degree k F w = 1 ∧ c w ≠ 1 := by
  by_contra! h
  -- the character `c` is a power of the degree
  obtain ⟨w₁, hw₁⟩ := WeilGroup.surjective_degree k F (.ofAdd 1)
  have hc' : c = WeilGroup.degreeCharacter k F (c w₁) := ContinuousMonoidHom.ext fun w ↦ by
    have := h (w₁ ^ (-(WeilGroup.degree k F w).toAdd) * w) (by
      rw [map_mul, map_zpow, hw₁, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg, ofAdd_toAdd, inv_mul_cancel])
    rw [map_mul, map_zpow, zpow_neg, inv_mul_eq_one] at this
    rw [WeilGroup.degreeCharacter_apply, this]
  rw [hc', ideleCharacter_degreeCharacter, hx, toAdd_one, neg_zero, zpow_zero] at hc
  exact hc rfl

/-- The elements of degree zero of the Weil group fix the constants. -/
private theorem smul_eq_of_degree_eq_one {w : WeilGroup k F} (hw : WeilGroup.degree k F w = 1)
    {x : AlgebraicClosure F} (hx : IsAlgebraic k x) : WeilGroup.toGalois k F w • x = x := by
  have h := WeilGroup.constantAction_toGalois w
  rw [hw, toAdd_one, zpow_zero] at h
  rw [← coe_constantAction (WeilGroup.toGalois k F w) ⟨x, mem_algebraicClosure_iff.2 hx⟩, h, AlgEquiv.one_apply]

/-! ### The quadratic extension -/

/-- An automorphism acts trivially on `F(α)` if and only if it fixes `α`. -/
private theorem restrictNormalHom_adjoin_simple_eq_one_iff {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {α : Ω}
    [Normal F F⟮α⟯] {σ : Gal(Ω/F)} : AlgEquiv.restrictNormalHom F⟮α⟯ σ = 1 ↔ σ α = α := by
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff]
  exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (S := {α}) σ).trans (by simp)

/-- If `a` is not a square and `2` is not zero, then `F(√a)` is a Galois extension of degree two. -/
private theorem isGalois_adjoin_of_sq_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {a : F} {α : Ω}
    (hα : α ^ 2 = algebraMap F Ω a) (ha : ∀ b : F, b ^ 2 ≠ a) (h2 : (2 : F) ≠ 0) :
    IsGalois F F⟮α⟯ ∧ Module.finrank F F⟮α⟯ = 2 := by
  have hint : IsIntegral F α := .of_pow two_pos (hα ▸ isIntegral_algebraMap)
  have hmin : minpoly F α = Polynomial.X ^ 2 - Polynomial.C a :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime Nat.prime_two ha) (by simp [hα])
      (Polynomial.monic_X_pow_sub_C a two_ne_zero)).symm
  have hrank : Module.finrank F F⟮α⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]
  have : Algebra.IsQuadraticExtension F F⟮α⟯ := ⟨hrank⟩
  have : Algebra.IsSeparable F F⟮α⟯ := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F Ω).2
    (isSeparable_of_pow_eq_algebraMap (n := 2) (by exact_mod_cast h2) hα)
  exact ⟨inferInstance, hrank⟩

/-- Let `F(α)` be an extension of prime degree. If some element of degree zero of the Weil group moves `α`, then `F(α)`
has the same constants as `F`. -/
private theorem isGlobalFunctionField_adjoin_simple {α : AlgebraicClosure F} (hα : (Module.finrank F F⟮α⟯).Prime)
    {w : WeilGroup k F} (hw : WeilGroup.degree k F w = 1) (hwα : WeilGroup.toGalois k F w • α ≠ α) :
    IsGlobalFunctionField k F⟮α⟯ := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  have : FiniteDimensional F F⟮α⟯ := .of_finrank_pos hα.pos
  refine ⟨IsGlobalFunctionField.finite F, hF.finite_extension,
    isIntegrallyClosedIn_iff_forall_isAlgebraic.2 fun x hx ↦ ?_⟩
  -- a constant `x` of `F(α)` lies in `F`, or it generates `F(α)`
  have := IntermediateField.isSimpleOrder_of_finrank_prime F F⟮α⟯ hα
  obtain h | h := eq_bot_or_eq_top F⟮x⟯
  · obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.adjoin_simple_eq_bot_iff.1 h)
    obtain ⟨z, rfl⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.1 (IsGlobalFunctionField.isIntegrallyClosedIn k F) y
      ((isAlgebraic_algebraMap_iff (algebraMap F F⟮α⟯).injective).1 hx)
    exact ⟨z, IsScalarTower.algebraMap_apply k F F⟮α⟯ z⟩
  · -- in the second case `w` fixes `α`, because it fixes `x`
    refine absurd ?_ hwα
    have hαx : α ∈ F⟮(x : AlgebraicClosure F)⟯ := by
      rw [← IntermediateField.lift_adjoin_simple, h]
      exact (IntermediateField.mem_lift ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩).2 IntermediateField.mem_top
    let σ : Gal(AlgebraicClosure F/F) := WeilGroup.toGalois k F w
    exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (S := {(x : AlgebraicClosure F)}) σ).2
      (by rintro _ rfl; exact smul_eq_of_degree_eq_one hw hx.algebraMap) α hαx

variable {χ : AddChar (Place.orderSystem hF).ClassGroup ℤ}

/-- **The existence theorem** for the exponent two: a character of the group of divisor classes with the values `1` and
`-1` belongs to a Kummer character. -/
private theorem exists_ideleCharacter_kummerCharacter_eq_divisorClassIdeleCharacter (hq : 2 ∣ Nat.card k - 1)
    (χ : AddChar (Place.orderSystem hF).ClassGroup ℤ) : ∃ a : Fˣ, ideleCharacter (kummerCharacter k F hq a) =
      divisorClassIdeleCharacter ((Int.castRingHom ℂ : ℤ →* ℂ).compAddChar χ) := by
  refine exists_ideleCharacter_kummerCharacter_eq _ (divisorClassIdeleCharacter_rational _) ?_
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  change ((χ _ : ℤ) : ℂ) ^ 2 = 1
  exact_mod_cast Int.isUnit_sq (AddChar.val_isUnit χ _)

/-- **Quadratic characters of the group of divisor classes**: let the number of constants be odd, and let `χ` be a
character of the group of divisor classes with the values `1` and `-1` that is not trivial on the classes of degree
zero. Then there is a quadratic extension of `F` with the same constants that is unramified at all places, and in which
a place `v` splits if `χ(v) = 1` and is inert if `χ(v) = -1`. -/
theorem exists_quadraticExtension_of_addChar (hq : Odd (Nat.card k))
    (hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1) :
    ∃ M : IntermediateField F (AlgebraicClosure F), IsGlobalFunctionField k M ∧ IsGalois F M ∧
      Module.finrank F M = 2 ∧ ∀ P : Place k M, P.ramificationIdx F = 1 ∧ P.relativeDegree k F =
        if χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint (P.restrict k F))) = 1 then 1 else 2 := by
  have : Finite k := IsGlobalFunctionField.finite F
  -- the character of the Weil group is the Kummer character of some `a`
  obtain ⟨m, hm⟩ := hq
  obtain ⟨a, ha⟩ := exists_ideleCharacter_kummerCharacter_eq_divisorClassIdeleCharacter
    (show 2 ∣ Nat.card k - 1 from ⟨m, by omega⟩) χ
  set c := kummerCharacter k F (n := 2) _ a
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) two_pos
  have hfix (w) : c w = 1 ↔ WeilGroup.toGalois k F w • α = α := kummerCharacter_apply_eq_one_iff _ hα
  -- it is not trivial in degree zero, and in particular `a` is not a square
  obtain ⟨w, hw, hwc⟩ : ∃ w, WeilGroup.degree k F w = 1 ∧ c w ≠ 1 := by
    obtain ⟨t, ht, hχt⟩ := hχ
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective t
    obtain ⟨x, rfl⟩ := IdeleGroup.divisor_surjective D
    obtain ⟨x, rfl⟩ := (Idele.equivIdeleGroup k F).surjective x
    refine exists_degree_eq_one_apply_ne_one (x := x) ?_ fun h ↦ hχt ?_
    · rw [Divisor.degreeClass_divisorClass] at ht
      exact (IdeleGroup.degree_apply _).trans (congrArg Multiplicative.ofAdd ht)
    · have := congrArg Units.val (ha ▸ h)
      rw [coe_divisorClassIdeleCharacter, Units.val_one] at this
      exact Int.cast_eq_one.1 this
  have ha2 (b : F) : b ^ 2 ≠ a := fun hb ↦ by
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hb]; simp)
    have h : c = 1 := (kummerCharacter_eq_one_iff _).2 ⟨Units.mk0 b hb0, Units.ext hb⟩
    exact hwc (by rw [h]; rfl)
  have h2 : (2 : F) ≠ 0 := fun h ↦ by
    have := Fintype.ofFinite k
    have h0 : ((Nat.card k : ℕ) : F) = 0 := by
      rw [Nat.card_eq_fintype_card, ← map_natCast (algebraMap k F), Nat.cast_card_eq_zero, map_zero]
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h, zero_mul, zero_add, Nat.cast_one] at h0
    exact one_ne_zero h0
  -- so `F(α)` is a quadratic extension with the same constants
  obtain ⟨hgal, hrank⟩ := isGalois_adjoin_of_sq_eq hα ha2 h2
  have : IsGlobalFunctionField k F⟮α⟯ :=
    isGlobalFunctionField_adjoin_simple (hrank ▸ Nat.prime_two) hw (mt (hfix w).2 hwc)
  have : FiniteDimensional F F⟮α⟯ := .of_finrank_pos (hrank ▸ two_pos)
  -- all places are unramified, because `c` is trivial on inertia
  have he (P : Place k F⟮α⟯) : P.ramificationIdx F = 1 := by
    refine ((isUnramified_iff_forall_isInertiaElement (P.restrict k F) F⟮α⟯).2 fun u hu ↦ ?_).ramificationIdx_eq_one rfl
    let σ : Gal(AlgebraicClosure F/F) := WeilGroup.toGalois k F u
    refine (IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (S := {α}) σ).2 ?_
    rintro _ rfl
    exact (hfix u).1 (apply_eq_one_of_isInertiaElement ha hu)
  refine ⟨F⟮α⟯, ‹_›, hgal, hrank, fun P ↦ ⟨he P, ?_⟩⟩
  -- the relative degree is the order of the Frobenius element, which is trivial exactly if `χ` has the value `1`
  obtain ⟨Φ⟩ := nonempty_geometricFrobenius (P.restrict k F)
  obtain ⟨Q, hQ, hσ⟩ := Φ.exists_isArithFrobeniusAt F⟮α⟯
  have hΦ : c Φ.element = 1 ↔ χ ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint (P.restrict k F))) = 1 := by
    rw [← Units.val_eq_one, coe_apply_geometricFrobenius ha]
    exact Int.cast_eq_one
  have hres : AlgEquiv.restrictNormalHom F⟮α⟯ (WeilGroup.toGalois k F Φ.element) = 1 ↔ c Φ.element = 1 :=
    restrictNormalHom_adjoin_simple_eq_one_iff.trans (hfix _).symm
  rw [Place.relativeDegree_eq_of_restrict_eq hQ.symm, ← hσ.orderOf_eq hF (he Q), orderOf_inv]
  split_ifs with h
  · exact orderOf_eq_one_iff.2 (hres.2 (hΦ.2 h))
  · refine orderOf_eq_prime ?_ fun h' ↦ h (hΦ.1 (hres.1 h'))
    rw [← hrank, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'

/-! ### Theta characteristics -/

/-- Let the number of constants be odd. Then every character of the group of divisor classes with the values `1` and
`-1` has the value `1` at the canonical class. -/
private theorem apply_canonicalClass_eq_one_of_odd (hq : Odd (Nat.card k)) (hex : IsIntegrallyClosedIn k F)
    (χ : AddChar (Place.orderSystem hF).ClassGroup ℤ) : χ (canonicalClass hF hex) = 1 := by
  have : Finite k := IsGlobalFunctionField.finite F
  by_cases hχ : ∃ c, Divisor.degreeClass hF c = 0 ∧ χ c ≠ 1
  · obtain ⟨M, _, _, hM, h⟩ := exists_quadraticExtension_of_addChar hq hχ
    have : FiniteDimensional F M := .of_finrank_pos (hM ▸ two_pos)
    exact apply_canonicalClass_eq_one_of_zetaSeries_eq hχ
      (zetaSeries_eq_mul_divisorClassLSeries hM (fun P ↦ (h P).1) fun P ↦ (h P).2)
  · -- if `χ` is trivial in degree zero, we use that the degree `2g - 2` of the canonical class is even
    push Not at hχ
    obtain ⟨D, hD⟩ := exists_divisor_degree_eq_one k F
    set E := ((genus k F : ℤ) - 1) • (Place.orderSystem hF).divisorClass D
    have h := hχ (canonicalClass hF hex - 2 • E) (by
      rw [map_sub, degreeClass_canonicalClass, map_nsmul, map_zsmul, Divisor.degreeClass_divisorClass, hD]
      simp
      ring)
    rw [← sub_add_cancel (canonicalClass hF hex) (2 • E), AddChar.map_add_eq_mul, h, one_mul, AddChar.map_nsmul_eq_pow]
    exact Int.isUnit_sq (AddChar.val_isUnit χ E)

/-- An element of a commutative group is a double if all characters with the values `1` and `-1` have the value `1` at
it. -/
private theorem exists_two_nsmul_eq_of_forall_addChar {A : Type*} [AddCommGroup A] {a : A}
    (h : ∀ χ : AddChar A ℤ, χ a = 1) : ∃ b, 2 • b = a := by
  -- the quotient by the doubles is a vector space over the field with two elements
  let H : AddSubgroup A := (nsmulAddMonoidHom 2).range
  let _ : Module (ZMod 2) (A ⧸ H) := QuotientAddGroup.zmodModule fun x ↦ ⟨x, rfl⟩
  suffices (a : A ⧸ H) = 0 from (QuotientAddGroup.eq_zero_iff a).1 this
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 fun f ↦ ?_
  -- a linear form `f` gives the character `x ↦ (-1) ^ f(x)`
  have hf : (-1 : ℤ) ^ (f (a : A ⧸ H)).val = 1 :=
    h ((AddChar.zmodChar 2 (ζ := (-1 : ℤ)) (by norm_num)).compAddMonoidHom
      (f.toAddMonoidHom.comp (QuotientAddGroup.mk' H)))
  generalize f (a : A ⧸ H) = y at hf
  revert y
  decide

variable (hF hex) in
/-- **Every global function field has a theta characteristic**: the canonical class is the double of a divisor
class. -/
theorem exists_isThetaCharacteristic : ∃ c, IsThetaCharacteristic hF hex c := by
  have : Finite k := IsGlobalFunctionField.finite F
  obtain hq | hq := (Nat.card k).even_or_odd
  · -- in characteristic two there is the canonical theta characteristic
    have := Fintype.ofFinite k
    have : CharP k 2 := ringChar.of_eq <| FiniteField.even_card_iff_char_two.2 <| by
      rwa [← Nat.card_eq_fintype_card, ← Nat.even_iff]
    exact nonempty_thetaCharacteristic_iff.1 inferInstance
  · exact exists_two_nsmul_eq_of_forall_addChar (apply_canonicalClass_eq_one_of_odd hq hex)

/-- Every global function field has a theta characteristic, so the theta characteristics are a torsor under the
2-torsion of the group of divisor classes. -/
instance : Nonempty (ThetaCharacteristic hF hex) :=
  nonempty_thetaCharacteristic_iff.2 (exists_isThetaCharacteristic hF hex)

variable (hF hex) in
/-- **The adelic form**: for every global function field there are an idele `a` and a nonzero differential `ω` with
`2 ord_v(a_v) = ord_v(ω)` for all places `v`. -/
theorem exists_idele_two_mul_ord_eq :
    ∃ (a : Idele k F) (ω : Module.Dual k (repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0),
      ∀ v, 2 * v.completionPlace.ord (Idele.toLocal v a : v.Completion) = weilDifferentialOrder hF hex hmem hω v := by
  obtain ⟨c, hc⟩ := exists_isThetaCharacteristic hF hex
  obtain ⟨a, ω, hmem, hω, -, h⟩ := hc.exists_idele
  exact ⟨a, ω, hmem, hω, h⟩

/-- **The sign of quadratic characters**: a character of the group of divisor classes whose square is trivial has the
value `1` at the canonical class. -/
theorem apply_canonicalClass_eq_one {R : Type*} [CommMonoid R] {χ : AddChar (Place.orderSystem hF).ClassGroup R}
    (hχ : χ ^ 2 = 1) (hex : IsIntegrallyClosedIn k F) : χ (canonicalClass hF hex) = 1 := by
  obtain ⟨c, hc⟩ := exists_isThetaCharacteristic hF hex
  rw [← hc, AddChar.map_nsmul_eq_pow, ← pow_apply, hχ, one_apply]

end Functoriality
