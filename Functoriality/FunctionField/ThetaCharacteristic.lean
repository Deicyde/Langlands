/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Frobenius

/-!
# Theta characteristics

Let `F` be a function field in one variable over `k`, and let `k` be algebraically closed in `F`. A **theta
characteristic** of `F` is a divisor class `c` such that `2c` is the canonical class, the class of the divisor `(ω)` of
a nonzero differential `ω`. The divisor classes of `F` are the isomorphism classes of line bundles on the regular
projective curve with function field `F`. So, for a perfect field `k`, a theta characteristic is the class of a line
bundle whose square is isomorphic to the bundle of differentials. In TauCeti this comparison is
`TauCeti.AlgebraicGeometry.twoChartModel.picardEquivClassGroup`, and
`TauCeti.AlgebraicGeometry.twoChartModel.picardEquivClassGroup_relativeDifferentials` says that it maps the class of the
bundle of differentials to the canonical class.

## Main definitions

* `IsThetaCharacteristic hF hex c`: the divisor class `c` is a theta characteristic.
* `ThetaCharacteristic hF hex`: the type of theta characteristics. The 2-torsion of the group of divisor classes acts on
  it by addition, and as soon as there is a theta characteristic it is a torsor under this group.
* `ThetaCharacteristic.canonical hF hex`: the canonical theta characteristic of a function field over a perfect field of
  characteristic two.
* `ThetaCharacteristic.constantExtension h`: the map from the theta characteristics of `F` to those of `F' = F k'`, for
  a separable algebraic extension `k'` of the constants.

## Main results

* `IsThetaCharacteristic.degreeClass_eq`: the degree is `g - 1`, where `g` is the genus.
* `isThetaCharacteristic_divisorClass_iff`: the class of a divisor `D` is a theta characteristic if and only if
  `2D = (ω)` for a nonzero differential `ω`. So there is a theta characteristic if and only if there is a nonzero
  differential whose order is even at every place (`exists_isThetaCharacteristic_iff_exists_forall_even`).
* `isThetaCharacteristic_divisorClass_divisor_iff` is the adelic form: the class of an idele `a` is a theta
  characteristic if and only if there is a nonzero differential `ω` with `2 ord_v(a_v) = ord_v(ω)` for all places `v`.
  Every theta characteristic is given by an idele (`IsThetaCharacteristic.exists_idele`).
* `even_coeff_differentialDivisor`: over a perfect field of characteristic two the differential `dx` has even order at
  every place, for every `x` with `dx ≠ 0`.
* `ThetaCharacteristic.divisorClass_canonical`: half of the divisor of `dx` lies in the canonical theta characteristic,
  for every such `x`. So this class does not depend on `x`.
* `ThetaCharacteristic.divisorClass_canonical_eq_iff`: the divisors in the canonical theta characteristic are exactly
  the halves of the divisors of the differentials `dx`.
* `isThetaCharacteristic_conormClassGroup_iff`: a divisor class of `F` is a theta characteristic if and only if its
  conorm to `F' = F k'` is one, for a separable algebraic extension `k'` of the constants. The conorm of the canonical
  theta characteristic is the canonical one (`ThetaCharacteristic.constantExtension_canonical`).

## Characteristic two

Over a perfect field `k` of characteristic two the squares are a subfield `F²` of `F` that contains `k`, and `F` has the
degree two over it. An element `x` is separating (that is, transcendental over `k` with a separable extension
`F / k(x)`, or equivalently `dx ≠ 0`) if and only if it does not lie in `F²`. Then every `y` in `F` has the form
`y = a² + b² x`, so `dy = b² dx`. This gives both results. For a place with uniformizer `t` it shows
`ord(dx) = 2 ord(b) + ord(dt)`, where `dx = b² dt`, and `dt` has the order zero. For two separating elements `x` and `y`
it shows that the divisors of `dx` and `dy` differ by the double of a principal divisor.

## Choices

* Everything is stated for a function field with proofs of the two properties `hF : IsFunctionField k F` and
  `hex : IsIntegrallyClosedIn k F` that the canonical class of TauCeti needs. For a global function field these are
  `IsGlobalFunctionField.isFunctionField k F` and `IsGlobalFunctionField.isIntegrallyClosedIn k F`.
* The differentials are Weil differentials, as in the definition of the canonical class in TauCeti. For a separating
  element `x` the differential `dx` is `TauCeti.weilDifferentialOfSeparating`. If there is such an element, then TauCeti
  identifies the Weil differentials with the Kähler differentials of `F` over `k`.
* An extension of the constants is a function field `F'` over `k'` with `constantCompositum F k' F' = ⊤`, as in TauCeti.
  It may be infinite, so that `k'` can be a separable closure of `k`. The conorm of TauCeti has the instance argument
  that only finitely many places of `F'` lie over a place of `F`. For extensions of the constants this always holds, by
  `TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top`.

That every global function field has a theta characteristic is proved in `Functoriality.ClassField.CanonicalClass`. For
an odd number of constants the proof uses class field theory.

In the paper of Jihao Liu (preprint 2612.0205) a line bundle whose square is the bundle of differentials is used in
Theorems 4.6 (page 42), 4.9 (page 50), 6.2 (page 102) and 8.2 (page 180), among others. Theorems 4.11 (page 61), 5.6
(page 90), 6.6 (page 123) and 6.9 (page 135) use a differential that has even order at every place.

## References

* M. F. Atiyah, *Riemann surfaces and spin structures*, Ann. Sci. École Norm. Sup. (4) 4 (1971), 47–62.
* D. Mumford, *Theta characteristics of an algebraic curve*, Ann. Sci. École Norm. Sup. (4) 4 (1971), 181–192. Page 191
  has the canonical theta characteristic in characteristic two.
* B. Poonen, E. Rains, *Self cup products and the theta characteristic torsor*, Math. Res. Lett. 18 (2011), 1305–1318,
  arXiv:1104.2105, Remark 3.10, for perfect fields of characteristic two.
-/

@[expose] public section

open TauCeti AlgebraicGeometry
open scoped IntermediateField PlaceCompletionExtension

namespace Functoriality

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Half of a divisor -/

/-- Half of a divisor: the coefficients are divided by two and rounded down. It is used only for divisors with even
coefficients, where `2 • halfDivisor D = D` (`two_nsmul_halfDivisor`). -/
noncomputable def halfDivisor (D : Divisor k F) : Divisor k F := D.mapRange (· / 2) (Int.zero_ediv 2)

/-- The coefficients of half of a divisor. -/
@[simp]
theorem coeff_halfDivisor (D : Divisor k F) (P : Place k F) : (halfDivisor D).coeff P = D.coeff P / 2 := rfl

/-- If the coefficients of `D` are even, then the double of half of `D` is `D`. -/
theorem two_nsmul_halfDivisor {D : Divisor k F} (h : ∀ P, Even (D.coeff P)) : 2 • halfDivisor D = D :=
  WeilDivisor.ext fun P ↦ by
    rw [WeilDivisor.coeff_nsmul, coeff_halfDivisor]
    exact Int.mul_ediv_cancel' (h P).two_dvd

/-- Half of the double of a divisor is the divisor. -/
@[simp]
theorem halfDivisor_two_nsmul (D : Divisor k F) : halfDivisor (2 • D) = D :=
  WeilDivisor.ext fun P ↦ by simp

/-- A divisor is the double of a divisor if and only if its coefficients are even. -/
private theorem exists_two_nsmul_eq_iff {D : Divisor k F} : (∃ E : Divisor k F, 2 • E = D) ↔ ∀ P, Even (D.coeff P) := by
  refine ⟨?_, fun h ↦ ⟨_, two_nsmul_halfDivisor h⟩⟩
  rintro ⟨E, rfl⟩ P
  simp

/-! ### Theta characteristics as divisor classes -/

/-- A **theta characteristic** of `F` is a divisor class whose double is the canonical class. -/
def IsThetaCharacteristic (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (c : (Place.orderSystem hF).ClassGroup) : Prop :=
  2 • c = canonicalClass hF hex

/-- The type of theta characteristics of `F`. -/
def ThetaCharacteristic (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) : Type _ :=
  {c : (Place.orderSystem hF).ClassGroup // IsThetaCharacteristic hF hex c}

variable {hF : IsFunctionField k F} {hex : IsIntegrallyClosedIn k F} {c : (Place.orderSystem hF).ClassGroup}

/-- A theta characteristic has the degree `g - 1`, where `g` is the genus. -/
theorem IsThetaCharacteristic.degreeClass_eq (hc : IsThetaCharacteristic hF hex c) :
    Divisor.degreeClass hF c = genus k F - 1 := by
  have h := congrArg (Divisor.degreeClass hF) hc
  rw [map_nsmul, degreeClass_canonicalClass, nsmul_eq_mul] at h
  push_cast at h
  omega

namespace ThetaCharacteristic

/-- The divisor class of a theta characteristic. -/
def divisorClass (c : ThetaCharacteristic hF hex) : (Place.orderSystem hF).ClassGroup := c.1

/-- The divisor class of a theta characteristic is a theta characteristic. -/
theorem isThetaCharacteristic (c : ThetaCharacteristic hF hex) : IsThetaCharacteristic hF hex c.divisorClass := c.2

/-- A theta characteristic is determined by its divisor class. -/
@[ext]
theorem ext {c c' : ThetaCharacteristic hF hex} (h : c.divisorClass = c'.divisorClass) : c = c' := Subtype.ext h

/-- The 2-torsion of the group of divisor classes acts on the theta characteristics by addition. -/
noncomputable instance : AddAction (AddSubgroup.torsionBy (Place.orderSystem hF).ClassGroup 2)
    (ThetaCharacteristic hF hex) where
  vadd t c := ⟨t + c.divisorClass, by
    rw [IsThetaCharacteristic, nsmul_add, AddSubgroup.torsionBy.nsmul_iff.1 t.2, zero_add, c.isThetaCharacteristic]⟩
  zero_vadd _ := Subtype.ext (zero_add _)
  add_vadd _ _ _ := Subtype.ext (add_assoc _ _ _)

/-- The action of the 2-torsion is the addition of divisor classes. -/
@[simp]
theorem divisorClass_vadd (t : AddSubgroup.torsionBy (Place.orderSystem hF).ClassGroup 2)
    (c : ThetaCharacteristic hF hex) : (t +ᵥ c).divisorClass = t + c.divisorClass := rfl

/-- **The theta characteristics are a torsor** under the 2-torsion of the group of divisor classes, as soon as there is
one. -/
noncomputable instance [Nonempty (ThetaCharacteristic hF hex)] :
    AddTorsor (AddSubgroup.torsionBy (Place.orderSystem hF).ClassGroup 2) (ThetaCharacteristic hF hex) where
  vsub c c' := ⟨c.divisorClass - c'.divisorClass, AddSubgroup.torsionBy.nsmul_iff.2 (by
    rw [nsmul_sub, c.isThetaCharacteristic, c'.isThetaCharacteristic, sub_self])⟩
  vsub_vadd' _ _ := Subtype.ext (sub_add_cancel _ _)
  vadd_vsub' _ _ := Subtype.ext (add_sub_cancel_right _ _)

/-- The difference of two theta characteristics is the difference of the divisor classes. -/
@[simp]
theorem coe_vsub [Nonempty (ThetaCharacteristic hF hex)] (c c' : ThetaCharacteristic hF hex) :
    ((c -ᵥ c' : AddSubgroup.torsionBy (Place.orderSystem hF).ClassGroup 2) : (Place.orderSystem hF).ClassGroup) =
      c.divisorClass - c'.divisorClass := rfl

/-- If there is a theta characteristic, then there are as many as elements of order one or two in the group of divisor
classes. -/
theorem natCard_eq [Nonempty (ThetaCharacteristic hF hex)] : Nat.card (ThetaCharacteristic hF hex) =
    Nat.card (AddSubgroup.torsionBy (Place.orderSystem hF).ClassGroup 2) :=
  (Nat.card_congr (Equiv.vaddConst (Classical.arbitrary (ThetaCharacteristic hF hex)))).symm

end ThetaCharacteristic

/-- There is a theta characteristic if and only if some divisor class is one. -/
theorem nonempty_thetaCharacteristic_iff :
    Nonempty (ThetaCharacteristic hF hex) ↔ ∃ c, IsThetaCharacteristic hF hex c :=
  nonempty_subtype

/-! ### Theta characteristics as divisors -/

/-- **The form for divisors**: the class of a divisor `D` is a theta characteristic if and only if `2D` is the divisor
of a nonzero differential. -/
theorem isThetaCharacteristic_divisorClass_iff {D : Divisor k F} :
    IsThetaCharacteristic hF hex ((Place.orderSystem hF).divisorClass D) ↔
      ∃ (ω : Module.Dual k (repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0),
        2 • D = weilDifferentialDivisor hF hex hmem hω := by
  rw [IsThetaCharacteristic, ← map_nsmul]
  constructor
  · intro h
    obtain ⟨ω, hmem, hω, hD⟩ := exists_isGreatest_of_divisorClass_eq_canonicalClass hF hex h
    exact ⟨ω, hmem, hω, hD.unique (isGreatest_weilDifferentialDivisor hF hex hmem hω)⟩
  · rintro ⟨ω, hmem, hω, hD⟩
    rw [hD, divisorClass_weilDifferentialDivisor]

/-- There is a theta characteristic if and only if there is a nonzero differential whose order is even at every
place. -/
theorem exists_isThetaCharacteristic_iff_exists_forall_even :
    (∃ c, IsThetaCharacteristic hF hex c) ↔
      ∃ (ω : Module.Dual k (repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0),
        ∀ P, Even (weilDifferentialOrder hF hex hmem hω P) := by
  simp_rw [(Place.orderSystem hF).divisorClass_surjective.exists, isThetaCharacteristic_divisorClass_iff,
    ← coeff_weilDifferentialDivisor, ← exists_two_nsmul_eq_iff]
  grind

/-! ### Theta characteristics as ideles -/

section Idele

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {hF : IsFunctionField k F}
  {hex : IsIntegrallyClosedIn k F} {c : (Place.orderSystem hF).ClassGroup}

/-- **The adelic form**: the class of the divisor of an idele `a` is a theta characteristic if and only if there is a
nonzero differential `ω` with `2 ord_v(a_v) = ord_v(ω)` for all places `v`. -/
theorem isThetaCharacteristic_divisorClass_divisor_iff (a : Idele k F) :
    IsThetaCharacteristic hF hex
        ((Place.orderSystem hF).divisorClass (IdeleGroup.divisor (Idele.equivIdeleGroup k F a))) ↔
      ∃ (ω : Module.Dual k (repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0),
        ∀ v, 2 * v.completionPlace.ord (Idele.toLocal v a : v.Completion) =
          weilDifferentialOrder hF hex hmem hω v := by
  simp_rw [isThetaCharacteristic_divisorClass_iff, ← coeff_weilDifferentialDivisor, WeilDivisor.ext_iff,
    WeilDivisor.coeff_nsmul, IdeleGroup.coeff_divisor, Idele.equivIdeleGroup_apply, Nat.cast_ofNat]

/-- Every theta characteristic is the class of the divisor of an idele `a` with `2 ord_v(a_v) = ord_v(ω)` for all places
`v`, where `ω` is a nonzero differential. -/
theorem IsThetaCharacteristic.exists_idele (hc : IsThetaCharacteristic hF hex c) :
    ∃ (a : Idele k F) (ω : Module.Dual k (repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0),
      (Place.orderSystem hF).divisorClass (IdeleGroup.divisor (Idele.equivIdeleGroup k F a)) = c ∧
        ∀ v, 2 * v.completionPlace.ord (Idele.toLocal v a : v.Completion) =
          weilDifferentialOrder hF hex hmem hω v := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  obtain ⟨a, rfl⟩ := IdeleGroup.divisor_surjective D
  obtain ⟨a, rfl⟩ := (Idele.equivIdeleGroup k F).surjective a
  obtain ⟨ω, hmem, hω, h⟩ := (isThetaCharacteristic_divisorClass_divisor_iff a).1 hc
  exact ⟨a, ω, hmem, hω, rfl, h⟩

end Idele

/-! ### The divisor of the differential of a function -/

/-- The divisor of the differential `dx`, for a separating element `x`. -/
noncomputable abbrev differentialDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] : Divisor k F :=
  weilDifferentialDivisor hF hex (weilDifferentialOfSeparating hF hx).2 (coe_weilDifferentialOfSeparating_ne_zero hF hx)

variable (hF hex) in
/-- The divisor of `dy` is the sum of the divisor of the function `dy/dx` and the divisor of `dx`. -/
theorem coeff_differentialDivisor_eq_ord_add {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] (P : Place k F) :
    (differentialDivisor hF hex hy).coeff P =
      P.ord (derivativeOfSeparating hx y) + (differentialDivisor hF hex hx).coeff P := by
  rw [P.ord_derivativeOfSeparating_eq_sub hF hex hx hy, coeff_weilDifferentialDivisor, coeff_weilDifferentialDivisor,
    sub_add_cancel]

/-! ### The canonical theta characteristic in characteristic two -/

section CharTwo

/-- Over a perfect field of characteristic two every function is `a² + b² x`, for a function `x` that is not a
square. -/
private theorem exists_eq_sq_add_sq_mul [PerfectField k] [CharP F 2] (hF : IsFunctionField k F) {x : F}
    (hx : x ∉ (frobenius F 2).fieldRange) (y : F) : ∃ a b : F, y = a ^ 2 + b ^ 2 * x := by
  -- the elements `1` and `x` are linearly independent over the field of squares
  have hli : LinearIndependent (frobenius F 2).fieldRange ![1, x] :=
    (LinearIndependent.pair_iff' one_ne_zero).2 fun s hs ↦ hx (hs ▸ by simp [Subfield.smul_def])
  -- so they are a basis, because the degree is two
  have hy : y ∈ Submodule.span (frobenius F 2).fieldRange (Set.range ![1, x]) :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hF.finrank_fieldRange_frobenius 2]) ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hy
  obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, h⟩ := hy
  exact ⟨a, b, by simpa [Subfield.smul_def, frobenius_def] using h.symm⟩

variable [PerfectField k] [CharP k 2]

/-- Over a perfect field of characteristic two the derivative of a function with respect to a separating element is a
square. -/
theorem exists_derivativeOfSeparating_eq_sq (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x)
    [h : Algebra.IsSeparable k⟮x⟯ F] (y : F) : ∃ b : F, derivativeOfSeparating hx y = b ^ 2 := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_sq_add_sq_mul hF ((hF.isSeparable_adjoin_iff_notMem_fieldRange_frobenius 2 x).1 h) y
  exact ⟨b, by simp [Derivation.leibniz_pow, two_smul, CharTwo.add_self_eq_zero]⟩

variable (hF hex) in
/-- **Over a perfect field of characteristic two the differential `dx` has even order at every place**, for every
separating element `x`. -/
theorem even_coeff_differentialDivisor {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (P : Place k F) : Even ((differentialDivisor hF hex hx).coeff P) := by
  -- let `t` be a uniformizer; then `dx = b² dt`, and `dt` has the order zero
  obtain ⟨t, -, htP⟩ := P.exists_ne_zero_ord_eq 1
  obtain ⟨ht, _⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF htP
  have := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨b, hb⟩ := exists_derivativeOfSeparating_eq_sq hF ht x
  rw [coeff_differentialDivisor_eq_ord_add hF hex ht hx, hb, Place.ord_pow, coeff_weilDifferentialDivisor,
    weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex ht htP, add_zero]
  simp

variable (hF hex) in
/-- Over a perfect field of characteristic two the class of half of the divisor of `dx` is a theta characteristic, for
every separating element `x`. -/
theorem isThetaCharacteristic_halfDivisor_differentialDivisor {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] : IsThetaCharacteristic hF hex
      ((Place.orderSystem hF).divisorClass (halfDivisor (differentialDivisor hF hex hx))) :=
  isThetaCharacteristic_divisorClass_iff.2
    ⟨_, _, _, two_nsmul_halfDivisor (even_coeff_differentialDivisor hF hex hx)⟩

variable (hF hex) in
/-- **The canonical theta characteristic** of a function field over a perfect field of characteristic two: the class of
half of the divisor of `dx`, where `x` is a separating element. It does not depend on the choice of `x`
(`ThetaCharacteristic.divisorClass_canonical`). -/
noncomputable def ThetaCharacteristic.canonical : ThetaCharacteristic hF hex :=
  have h := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec
  letI := h.2
  ⟨_, isThetaCharacteristic_halfDivisor_differentialDivisor hF hex h.1⟩

/-- Over a perfect field of characteristic two there is a theta characteristic. -/
instance : Nonempty (ThetaCharacteristic hF hex) := ⟨.canonical hF hex⟩

/-- Halves of the divisors of `dx` and `dy` are linearly equivalent, because `dy = b² dx`. -/
private theorem divisorClass_halfDivisor_eq {x y : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] :
    (Place.orderSystem hF).divisorClass (halfDivisor (differentialDivisor hF hex hy)) =
      (Place.orderSystem hF).divisorClass (halfDivisor (differentialDivisor hF hex hx)) := by
  obtain ⟨b, hb⟩ := exists_derivativeOfSeparating_eq_sq hF hx y
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact derivativeOfSeparating_ne_zero hx (y := y) (by simpa using hb)
  refine (Place.orderSystem hF).divisorClass_eq_iff.2 ((Divisor.linearlyEquivalent_iff hF).2 ⟨.mk0 b hb0, ?_⟩)
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, coeff_halfDivisor, coeff_halfDivisor,
    coeff_differentialDivisor_eq_ord_add hF hex hx hy, hb, Place.ord_pow, Units.val_mk0]
  have := even_coeff_differentialDivisor hF hex hx P
  push_cast
  grind

namespace ThetaCharacteristic

/-- **The canonical theta characteristic is the class of half of the divisor of `dx`, for every separating element
`x`.** So this class does not depend on `x`. -/
theorem divisorClass_canonical {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    (canonical hF hex).divisorClass =
      (Place.orderSystem hF).divisorClass (halfDivisor (differentialDivisor hF hex hx)) :=
  have h := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec
  have := h.2
  divisorClass_halfDivisor_eq hx h.1

/-- **The divisors in the canonical theta characteristic** are the halves of the divisors of the differentials of
functions: a divisor `D` lies in this class if and only if `2D` is the divisor of `dy` for a separating element `y`. -/
theorem divisorClass_canonical_eq_iff {D : Divisor k F} :
    (canonical hF hex).divisorClass = (Place.orderSystem hF).divisorClass D ↔
      ∃ (y : F) (hy : Transcendental k y) (_ : Algebra.IsSeparable k⟮y⟯ F), 2 • D = differentialDivisor hF hex hy := by
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    rw [divisorClass_canonical hx, eq_comm] at h
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).1 ((Place.orderSystem hF).divisorClass_eq_iff.1 h)
    -- if `D` is half of the divisor of `dx` plus the divisor of `z`, then `2D` is the divisor of `d(z² x) = z² dx`
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : derivativeOfSeparating hx ((z : F) ^ 2 * x) = (z : F) ^ 2 := by
      simp [Derivation.leibniz_pow, two_smul, CharTwo.add_self_eq_zero]
    obtain ⟨hy, _⟩ := hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius 2
      (x := (z : F) ^ 2 * x) (by
        rintro ⟨w, hw⟩
        have : derivativeOfSeparating hx (w ^ 2) = 0 := by
          simp [Derivation.leibniz_pow, two_smul, CharTwo.add_self_eq_zero]
        rw [← frobenius_def, hw, hd] at this
        exact pow_ne_zero 2 z.ne_zero this)
    refine ⟨_, hy, ‹_›, WeilDivisor.ext fun P ↦ ?_⟩
    have hP := congrArg (·.coeff P) hz
    have := even_coeff_differentialDivisor hF hex hx P
    rw [coeff_differentialDivisor_eq_ord_add hF hex hx hy, hd, Place.ord_pow, WeilDivisor.coeff_nsmul]
    simp only [Divisor.coeff_principal, WeilDivisor.coeff_sub, coeff_halfDivisor] at hP
    push_cast
    grind
  · rintro ⟨y, hy, _, h⟩
    rw [divisorClass_canonical hy, ← h, halfDivisor_two_nsmul]

end ThetaCharacteristic

end CharTwo

/-! ### Extension of the constants -/

section ConstantExtension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F'] [Algebra.IsSeparable k k']
  [∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]

/-- Let `F' = F k'` for a separable algebraic extension `k'` of the constants. A divisor class of `F` is a theta
characteristic if and only if its conorm to `F'` is a theta characteristic. -/
theorem isThetaCharacteristic_conormClassGroup_iff (h : constantCompositum F k' F' = ⊤) :
    IsThetaCharacteristic (hF.of_constantCompositum_eq_top h) (hex.of_constantCompositum_eq_top h)
      (Divisor.conormClassGroup k' F' hF (hF.of_constantCompositum_eq_top h) c) ↔ IsThetaCharacteristic hF hex c := by
  rw [IsThetaCharacteristic, IsThetaCharacteristic,
    ← conormClassGroup_canonicalClass_of_constantCompositum_eq_top hF hex h, ← map_nsmul,
    (conormClassGroup_injective_of_constantCompositum_eq_top hF hex h).eq_iff]

/-- The conorm of the divisor of `dx` along a separable algebraic extension of a perfect field of constants is the
divisor of `dx`, where `x` is seen as an element of the larger field. -/
theorem conorm_differentialDivisor [PerfectField k] (h : constantCompositum F k' F' = ⊤) {x : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F'] :
    Divisor.conorm k' F' (differentialDivisor hF hex hx) =
      differentialDivisor (hF.of_constantCompositum_eq_top h) (hex.of_constantCompositum_eq_top h) hx' := by
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField (K := k)
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  refine WeilDivisor.ext fun P' ↦ ?_
  have he := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h P'
  -- a uniformizer `t` at the place of `F` below `P'` is a uniformizer at `P'` too
  obtain ⟨t, -, htP⟩ := (P'.restrict k F).exists_ne_zero_ord_eq 1
  have htP' : P'.ord (algebraMap F F' t) = 1 := by
    rw [Place.ord_algebraMap_restrict k F, he, htP, Nat.cast_one, one_mul]
  obtain ⟨ht, _⟩ := (P'.restrict k F).transcendental_and_isSeparable_adjoin_of_ord_eq_one hF htP
  obtain ⟨ht', _⟩ := P'.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF' htP'
  have := (P'.restrict k F).isSeparable_residueField_of_perfectField hF
  have := P'.isSeparable_residueField_of_perfectField hF'
  -- so both coefficients are the order of `dx/dt`
  rw [Divisor.coeff_conorm, he, coeff_differentialDivisor_eq_ord_add hF hex ht hx,
    coeff_differentialDivisor_eq_ord_add hF' (hex.of_constantCompositum_eq_top h) ht' hx',
    derivativeOfSeparating_algebraMap ht ht', Place.ord_algebraMap_restrict k F, he, coeff_weilDifferentialDivisor,
    coeff_weilDifferentialDivisor, weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex ht htP,
    weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF' _ ht' htP']
  ring

namespace ThetaCharacteristic

/-- **Extension of the constants**: the conorm maps the theta characteristics of `F` to theta characteristics of
`F' = F k'`, for a separable algebraic extension `k'` of the constants. -/
noncomputable def constantExtension (h : constantCompositum F k' F' = ⊤) (c : ThetaCharacteristic hF hex) :
    ThetaCharacteristic (hF.of_constantCompositum_eq_top h) (hex.of_constantCompositum_eq_top h) :=
  ⟨Divisor.conormClassGroup k' F' hF (hF.of_constantCompositum_eq_top h) c.divisorClass,
    (isThetaCharacteristic_conormClassGroup_iff h).2 c.isThetaCharacteristic⟩

/-- The divisor class of the extension of a theta characteristic is the conorm of its divisor class. -/
@[simp]
theorem divisorClass_constantExtension (h : constantCompositum F k' F' = ⊤) (c : ThetaCharacteristic hF hex) :
    (c.constantExtension h).divisorClass =
      Divisor.conormClassGroup k' F' hF (hF.of_constantCompositum_eq_top h) c.divisorClass := rfl

/-- Different theta characteristics of `F` stay different after an extension of the constants. -/
theorem constantExtension_injective (h : constantCompositum F k' F' = ⊤) :
    Function.Injective (constantExtension h : ThetaCharacteristic hF hex → _) := fun _ _ hc ↦
  ext (conormClassGroup_injective_of_constantCompositum_eq_top hF hex h (congrArg divisorClass hc))

/-- **The canonical theta characteristic is compatible with extensions of the constants.** -/
theorem constantExtension_canonical [PerfectField k] [CharP k 2] [PerfectField k'] [CharP k' 2]
    (h : constantCompositum F k' F' = ⊤) : (canonical hF hex).constantExtension h =
      canonical (hF.of_constantCompositum_eq_top h) (hex.of_constantCompositum_eq_top h) := by
  -- a separating element `x` of `F` is a separating element of `F'`
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have hx' : Transcendental k' (algebraMap F F' x) :=
    ((transcendental_algebraMap_iff (algebraMap F F').injective).2 hx).extendScalars k'
  have := isSeparable_adjoin_image_of_constantCompositum_eq_top (k := k) (S := {x}) h
  rw [Set.image_singleton] at this
  -- the conorm of half of the divisor of `dx` is half of the conorm
  have hhalf : halfDivisor (differentialDivisor (hF.of_constantCompositum_eq_top h)
      (hex.of_constantCompositum_eq_top h) hx') =
        Divisor.conorm k' F' (halfDivisor (differentialDivisor hF hex hx)) := by
    rw [← conorm_differentialDivisor h hx hx', ← halfDivisor_two_nsmul (Divisor.conorm k' F' (halfDivisor _)),
      ← map_nsmul, two_nsmul_halfDivisor (even_coeff_differentialDivisor hF hex hx)]
  refine ext ?_
  rw [divisorClass_constantExtension, divisorClass_canonical hx, divisorClass_canonical hx',
    Divisor.conormClassGroup_divisorClass, hhalf]

end ThetaCharacteristic

end ConstantExtension

end Functoriality
