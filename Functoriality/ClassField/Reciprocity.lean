/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.LocalSymbol
import Functoriality.ClassField.ConstantSplitting
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Artin reciprocity for global function fields

Let `F` be a global function field, `χ` a character of its absolute Galois group with values in `ℚ/ℤ` and an open
kernel, and `a ∈ Fˣ`. For every place `v` let `χ_v(a)` be the value of `χ` at the Artin symbol of `a` in `F_v`. Then
`χ_v(a) = 0` for almost all `v`, and `∑_v χ_v(a) = 0`. This is the reciprocity law of Artin.

*Proof.* The value `χ_v(a)` is the invariant of the Brauer class `a ∪ δχ` at `v`. This class is split by finitely many
constants (`exists_finite_brBaseChange_cupClass_eq_zero`), by Tsen's theorem. So it is equal to `b ∪ δψ` for a constant
character `ψ` of a level `m` and an element `b ∈ Fˣ`, and its invariant at `v` is `ord_v(b) * deg(v) / m`. The sum of
these invariants vanishes, because the divisor of `b` has degree zero.

* `hasFiniteSupport_apply_artinMap`, `finsum_apply_artinMap_eq_zero`: the theorem.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The values of a character at the Artin symbols of `a ∈ Fˣ` are the values `ord_v(b) * deg(v) / m`, for some `m ≥ 1`
and some `b ∈ Fˣ`. -/
theorem exists_forall_apply_artinMap_eq (χ : GaloisCharacter F)
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F)))) (a : Fˣ) :
    ∃ (m : ℕ) (b : Fˣ), m ≠ 0 ∧ ∀ (v : Place k F) (τ : SeparableClosure F →ₐ[F] SeparableClosure v.Completion)
      (σ : Field.absoluteGaloisGroup v.Completion),
        (σ : Field.absoluteGaloisGroupAbelianization v.Completion) =
          artinMap v.Completion (Units.map (algebraMap F v.Completion) a) →
        χ (.ofMul (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv v.Completion σ))) =
          (((v.ord (b : F) * v.degree : ℤ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨S, hS, hS', h⟩ := exists_finite_brBaseChange_cupClass_eq_zero (k := k) χ hχ a
  obtain ⟨m, ψ, hψ, b, hm, hb⟩ := exists_isConstantCharacter_cupClass_eq hS hS' h
  refine ⟨m, b, hm, fun v τ σ hσ ↦ ?_⟩
  obtain ⟨σ', hσ'⟩ := QuotientGroup.mk_surjective (artinMap v.Completion (Units.map (algebraMap F v.Completion) b))
  rw [← invMap_brBaseChange_cupClass τ χ hχ a hσ, ← hb, invMap_brBaseChange_cupClass τ ψ hψ.isOpen_ker b hσ',
    hψ.apply_of_mk_eq_artinMap τ _ hσ', Units.coe_map, MonoidHom.coe_ofClass, Place.algebraMap_completion,
    Place.ord_completionEmbedding]

variable (χ : GaloisCharacter F) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F)))) (a : Fˣ)
  (τ : ∀ v : Place k F, SeparableClosure F →ₐ[F] SeparableClosure v.Completion)
  {σ : ∀ v : Place k F, Field.absoluteGaloisGroup v.Completion}
  (hσ : ∀ v, (σ v : Field.absoluteGaloisGroupAbelianization v.Completion) =
    artinMap v.Completion (Units.map (algebraMap F v.Completion) a))

include hχ hσ in
/-- The value of a character at the Artin symbol of `a ∈ Fˣ` vanishes at almost all places. -/
theorem hasFiniteSupport_apply_artinMap : (fun v ↦ χ (.ofMul (absoluteGaloisGroupMap (τ v)
    (absoluteGaloisGroupRestrictEquiv v.Completion (σ v))))).HasFiniteSupport := by
  obtain ⟨m, b, hm, h⟩ := exists_forall_apply_artinMap_eq (k := k) χ hχ a
  refine (Place.finite_setOf_ord_ne_zero (IsGlobalFunctionField.isFunctionField k F) (b : F)).subset fun v hv hb ↦ hv ?_
  exact (h v (τ v) (σ v) (hσ v)).trans (by rw [hb, zero_mul, Int.cast_zero, zero_div, AddCircle.coe_zero])

include hχ hσ in
/-- **Artin reciprocity** for a global function field `F`: the values of a character of the absolute Galois group at the
local Artin symbols of an element `a ∈ Fˣ` add up to zero. -/
theorem finsum_apply_artinMap_eq_zero :
    ∑ᶠ v, χ (.ofMul (absoluteGaloisGroupMap (τ v) (absoluteGaloisGroupRestrictEquiv v.Completion (σ v)))) = 0 := by
  obtain ⟨m, b, hm, h⟩ := exists_forall_apply_artinMap_eq (k := k) χ hχ a
  have hF := IsGlobalFunctionField.isFunctionField k F
  -- the homomorphism `n ↦ n / m`
  let f : ℤ →+ AddCircle (1 : ℚ) :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulRight (m⁻¹ : ℚ)).comp (Int.castAddHom ℚ))
  have hf (n : ℤ) : f n = ((n / m : ℚ) : AddCircle (1 : ℚ)) := by
    rw [div_eq_mul_inv]
    rfl
  have hfin : (fun v : Place k F ↦ v.ord (b : F) * (v.degree : ℤ)).HasFiniteSupport :=
    (Place.finite_setOf_ord_ne_zero hF (b : F)).subset fun v hv hb ↦ hv (by simp [hb])
  rw [finsum_congr fun v ↦ (h v (τ v) (σ v) (hσ v)).trans (hf _).symm, ← f.map_finsum hfin,
    Divisor.finsum_ord_mul_degree hF, map_zero]

end Functoriality
