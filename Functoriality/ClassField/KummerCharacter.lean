/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.FieldTheory.Kummer.Exponent
import Functoriality.Weil.Topology
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.NumberTheory.LocalField.Units.Decomposition

/-!
# Kummer characters of the Weil group

Let `F` be a global function field with `q` constants and let `n` divide `q - 1`, so that `F` contains the `n`-th roots
of unity. To `a ∈ Fˣ` belongs the character `w ↦ w(α) / α` of the Weil group, where `α ^ n = a`. Its values are `n`-th
roots of unity of `F`, which we embed in `ℂˣ`.

* `kummerCharacter k F hn`: the homomorphism from `Fˣ` to the group of characters of the Weil group.
* `exists_kummerCharacter_apply_eq`, `kummerCharacter_apply_eq_one_iff`: the values of these characters, and their
  kernels.
* `kummerCharacter_pow`, `kummerCharacter_eq_one_iff`: the `n`-th power of the character of `a` is trivial, and the
  character of `a` itself is trivial exactly if `a` is an `n`-th power.
* `ideleCharacterAt_kummerCharacter_of_ord_eq_zero`: the character of `a` is unramified at the places where `a` is a
  unit, because `n` is prime to the characteristic.
* `ideleCharacterAt_kummerCharacter_of_pow_eq`: its component at `v` is trivial if `a` is an `n`-th power in `F_v`,
  because then the decomposition group fixes `α`.

*The choice in the definition.* No embedding of the `n`-th roots of unity of `F` in `ℂˣ` is distinguished. We choose a
primitive `n`-th root of unity `ζ ∈ F` and send `ζ ^ j` to `exp(2πi j / n)`. Another choice of `ζ` replaces all
characters by their `s`-th powers, for one number `s` that is prime to `n`. The properties above do not depend on the
choice.
-/

@[expose] public section

open TauCeti ClassFieldTheory ValuativeRel
open scoped PlaceCompletionExtension

namespace Functoriality

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

include F in
/-- A divisor of `q - 1` is not zero. -/
private theorem neZero_of_dvd_natCard_sub_one {n : ℕ} (hn : n ∣ Nat.card k - 1) : NeZero n := by
  have : Finite k := IsGlobalFunctionField.finite F
  have := Finite.one_lt_card (α := k)
  exact ⟨by rintro rfl; omega⟩

/-- For every divisor `n` of `q - 1`, the field `F` contains a primitive `n`-th root of unity, because `kˣ` is a cyclic
group of the order `q - 1`. -/
private theorem exists_isPrimitiveRoot_units {n : ℕ} (hn : n ∣ Nat.card k - 1) : ∃ ζ : Fˣ, IsPrimitiveRoot ζ n := by
  have : Finite k := IsGlobalFunctionField.finite F
  have := neZero_of_dvd_natCard_sub_one k F hn
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_natCard_sub_one hn
  have hζ' := hζ.map_of_injective (algebraMap k F).injective
  exact ⟨(hζ'.isUnit (NeZero.ne n)).unit, IsPrimitiveRoot.coe_units_iff.1 hζ'⟩

/-- **The Kummer characters** of the Weil group, for a divisor `n` of `q - 1`: to `a ∈ Fˣ` belongs the character
`w ↦ w(α) / α` with `α ^ n = a`, composed with an embedding of the `n`-th roots of unity of `F` in `ℂˣ`. The definition
depends on the choice of this embedding: it sends some primitive root `ζ` to `exp(2πi / n)`. The properties of the
characters in this file do not depend on it. -/
noncomputable def kummerCharacter {n : ℕ} (hn : n ∣ Nat.card k - 1) : Fˣ →* (WeilGroup k F →ₜ* ℂˣ) :=
  have : NeZero n := by exact neZero_of_dvd_natCard_sub_one k F hn
  have hζ : ∃ ζ : Fˣ, IsPrimitiveRoot ζ n := by exact exists_isPrimitiveRoot_units k F hn
  have hE (a : F) (_ : IsUnit a) : ∃ α, α ^ n = algebraMap F (AlgebraicClosure F) a :=
    IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos n)
  -- the pairing `(σ, a) ↦ j` with `σ(α) = ζ ^ j * α`
  let κ : Additive (Field.absoluteGaloisGroup F) →+ Additive Fˣ →+ ZMod n :=
    hζ.choose_spec.kummerExponent (E := AlgebraicClosure F) hE
  { toFun a :=
      { toFun w := Circle.toUnits.compAddChar ZMod.toCircle (κ (.ofMul (WeilGroup.toGalois k F w)) (.ofMul a))
        map_one' := by simp [-Circle.toUnits_apply]
        map_mul' w w' := by simp [AddChar.map_add_eq_mul, -Circle.toUnits_apply]
        continuous_toFun := (((hζ.choose_spec.isLocallyConstant_kummerExponent (L := F) hE (.ofMul a)).comp
          _).comp_continuous (WeilGroup.continuous_toGalois k F)).continuous }
    map_one' := by ext; simp
    map_mul' a b := by ext; simp [AddChar.map_add_eq_mul] }

variable {k F}

variable {n : ℕ} (hn : n ∣ Nat.card k - 1)

/-- **The values of the Kummer characters**: for some embedding `e` of the `n`-th roots of unity of `F` in `ℂˣ`, the
character of `a` has the value `e(w(α) / α)` at `w`, for all `a ∈ Fˣ` and all `α` with `α ^ n = a`. -/
theorem exists_kummerCharacter_apply_eq : ∃ e : rootsOfUnity n F →* ℂˣ, Function.Injective e ∧
    ∀ (a : Fˣ) (α : AlgebraicClosure F), α ^ n = algebraMap F _ a → ∀ w, ∃ ζ : rootsOfUnity n F,
      WeilGroup.toGalois k F w • α = algebraMap F _ (ζ : Fˣ) * α ∧ kummerCharacter k F hn a w = e ζ := by
  have := neZero_of_dvd_natCard_sub_one k F hn
  have hζ := (exists_isPrimitiveRoot_units k F hn).choose_spec
  refine ⟨(Circle.toUnits.compAddChar ZMod.toCircle).toMonoidHom.comp
    (AddMonoidHom.toMultiplicativeRight hζ.zmodEquivRootsOfUnity.symm.toAddMonoidHom), ?_, fun a α hα w ↦ ?_⟩
  · have h : Function.Injective Circle.toUnits := fun x y h ↦ Circle.ext (congrArg Units.val h)
    exact h.comp (ZMod.injective_toCircle.comp (hζ.zmodEquivRootsOfUnity.symm.injective.comp Additive.ofMul.injective))
  · obtain ⟨j, hj⟩ := ZMod.intCast_surjective (hζ.kummerExponent (E := AlgebraicClosure F)
      (fun a _ ↦ IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos n)) (.ofMul (WeilGroup.toGalois k F w)) (.ofMul a))
    refine ⟨(hζ.zmodEquivRootsOfUnity j).toMul, ?_, ?_⟩
    · have h := (hζ.kummerExponent_eq_iff _ hα).1 hj.symm
      rw [hζ.rootHom_intCast] at h
      rwa [hζ.coe_zmodEquivRootsOfUnity_apply_intCast]
    · exact congrArg (fun j ↦ Circle.toUnits (ZMod.toCircle j))
        (hj.symm.trans (hζ.zmodEquivRootsOfUnity.symm_apply_apply _).symm)

/-- The Kummer character of `a` is trivial at `w` exactly if `w` fixes an `n`-th root `α` of `a`. -/
theorem kummerCharacter_apply_eq_one_iff {a : Fˣ} {α : AlgebraicClosure F} (hα : α ^ n = algebraMap F _ a)
    {w : WeilGroup k F} : kummerCharacter k F hn a w = 1 ↔ WeilGroup.toGalois k F w • α = α := by
  have := neZero_of_dvd_natCard_sub_one k F hn
  obtain ⟨e, he, h⟩ := exists_kummerCharacter_apply_eq (F := F) hn
  obtain ⟨ζ, hζ, hw⟩ := h a α hα w
  have hα0 : α ≠ 0 := ne_zero_pow (NeZero.ne n) (by simp [hα])
  rw [hw, hζ, map_eq_one_iff e he, mul_eq_right₀ hα0]
  simp

/-- The `n`-th power of a Kummer character is trivial. -/
theorem kummerCharacter_pow (a : Fˣ) : kummerCharacter k F hn a ^ n = 1 := by
  -- it is the character of `a ^ n`, and the Weil group fixes `a`
  rw [← map_pow]
  exact ContinuousMonoidHom.ext fun w ↦ (kummerCharacter_apply_eq_one_iff hn (α := algebraMap F _ a) (by simp)).2
    (AlgEquiv.commutes (WeilGroup.toGalois k F w : Gal(AlgebraicClosure F/F)) _)

/-- The Kummer character of `a` is trivial exactly if `a` is an `n`-th power. -/
theorem kummerCharacter_eq_one_iff {a : Fˣ} : kummerCharacter k F hn a = 1 ↔ ∃ b, b ^ n = a := by
  have := neZero_of_dvd_natCard_sub_one k F hn
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ by rw [← hb, map_pow, kummerCharacter_pow]⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (NeZero.pos n)
  -- the Galois group fixes `α`, and `α` is separable, because `n` is not zero in `F`
  have hfix (σ : Field.absoluteGaloisGroup F) : σ • α = α := WeilGroup.smul_eq_of_forall_toGalois_smul_eq
    (fun w ↦ (kummerCharacter_apply_eq_one_iff hn hα).1 (DFunLike.congr_fun h w)) σ
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units k F hn
  have hn' : (n : F) ≠ 0 := (IsPrimitiveRoot.coe_units_iff.2 hζ).neZero'.out
  obtain ⟨b, rfl⟩ := mem_range_algebraMap_of_isSeparable_of_fixed (isSeparable_of_pow_eq_algebraMap hn' hα) hfix
  have hb : b ^ n = a := (algebraMap F (AlgebraicClosure F)).injective ((map_pow _ _ _).trans hα)
  exact ⟨Units.mk0 b (ne_zero_pow (NeZero.ne n) (by simp [hb])), Units.ext (by simpa using hb)⟩

/-- The Kummer character of `a` is unramified at the places where the order of `a` is zero. -/
theorem ideleCharacterAt_kummerCharacter_of_ord_eq_zero {a : Fˣ} {v : Place k F} (ha : v.ord (a : F) = 0)
    {x : v.Completionˣ} (hx : v.completionPlace.ord (x : v.Completion) = 0) :
    ideleCharacterAt v (kummerCharacter k F hn a) x = 1 := by
  have := neZero_of_dvd_natCard_sub_one k F hn
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (NeZero.pos n)
  refine forall_ideleCharacterAt_eq_one_iff.2 (fun w ⟨i, w', hw', hi⟩ ↦ ?_) x hx
  have hσ : weilToAbsolute v.Completion w' ∈ inertiaSubgroup v.Completion := by
    simpa using (ker_weilDegree (K := v.Completion)).le (MonoidHom.mem_ker.2 hw')
  refine (kummerCharacter_apply_eq_one_iff hn hα).2 (i.injective ((hi α).trans ?_))
  -- `i α` is an `n`-th root of a unit, and `n` is prime to the residue characteristic
  have hq : n ∣ Nat.card 𝓀[v.Completion] ^ 1 - 1 := by
    rw [pow_one, v.natCard_valuativeResidueField]
    exact hn.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have hp : ¬ ringChar 𝓀[v.Completion] ∣ n := IsLocalRing.isUnit_natCast_iff_not_dvd.1 <|
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hq) (isUnit_natCast_natCard_pow_sub_one v.Completion one_ne_zero)
  have hu : Units.map (algebraMap F v.Completion : F →* v.Completion) a ∈ unitFiltration v.Completion 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker, v.normalizedValuation_completion, ofAdd_eq_one]
    simpa using ha
  have hiα : i α ^ n = algebraMap v.Completion (AlgebraicClosure v.Completion) (algebraMap F v.Completion a) := by
    rw [← map_pow, hα]
    exact i.commutes _
  exact mem_inertiaSubgroup_iff.1 hσ _ (mem_maximalUnramifiedExtension_of_pow_eq hp hu hiα)

/-- The Kummer character of `a` is trivial at the places where `a` is an `n`-th power in the completion. -/
theorem ideleCharacterAt_kummerCharacter_of_pow_eq {a : Fˣ} {v : Place k F} {b : v.Completionˣ}
    (hb : b ^ n = Units.map (algebraMap F v.Completion : F →* v.Completion) a) (x : v.Completionˣ) :
    ideleCharacterAt v (kummerCharacter k F hn a) x = 1 := by
  have : Finite k := IsGlobalFunctionField.finite F
  have := neZero_of_dvd_natCard_sub_one k F hn
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (NeZero.pos n)
  let i : PlaceEmbedding v := IsAlgClosed.lift
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  rw [ideleCharacterAt_apply _ i hw, inv_eq_one, kummerCharacter_apply_eq_one_iff hn hα, toGalois_weilRestriction]
  -- `i α` and `b` differ by an `n`-th root of unity, so `i α` lies in the completion
  have : HasEnoughRootsOfUnity k n := hasEnoughRootsOfUnity_of_dvd_natCard_sub_one hn
  have : HasEnoughRootsOfUnity v.Completion n := .of_injective (algebraMap k v.Completion).injective
  have hiα : i α ^ n = algebraMap v.Completion (AlgebraicClosure v.Completion) b ^ n := by
    rw [← map_pow, hα, ← map_pow, ← Units.val_pow_eq_pow_val, hb]
    exact i.commutes _
  obtain ⟨z, hz⟩ := exists_eq_algebraMap_mul_of_pow_eq (K := v.Completion) hiα
  refine i.injective ((apply_decompositionHom_smul i _ α).trans ?_)
  change weilToAbsolute v.Completion w • i α = i α
  rw [hz, ← map_mul]
  exact AlgEquiv.commutes _ _

end Functoriality
