/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.ConstantCharacter
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import Functoriality.Weil.LocalRestriction
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified

/-!
# Characters of the global Galois group at local Artin symbols

Let `F` be a global function field and `v` a place. An embedding `τ` of the separable closure of `F` in the one of `F_v`
restricts automorphisms of the latter to the former. Let `χ` be a character of the absolute Galois group of `F`.

* `invMap_brBaseChange_cupClass`: the invariant of the class `a ∪ δχ` at `v` is the value of `χ` at the Artin symbol of
  `a` in the completion `F_v`.
* `IsConstantCharacter.apply_of_mk_eq_artinMap`: the constant character of level `m` has the value
  `ord_v(b) * deg(v) / m` at the Artin symbol of `b ∈ F_vˣ`. The Artin symbol of `b` acts on the maximal unramified
  extension of `F_v` as the power `ord_v(b)` of the arithmetic Frobenius `x ↦ x ^ (q ^ deg v)`. The constants lie in
  this extension, so this determines the action on them (`smul_eq_pow_of_isAlgebraic`).
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}
  (τ : SeparableClosure F →ₐ[F] SeparableClosure v.Completion)

/-- The invariant of `a ∪ δχ` at a place is the value of `χ` at the local Artin symbol of `a`. -/
theorem invMap_brBaseChange_cupClass (χ : GaloisCharacter F)
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F)))) (a : Fˣ) {σ : Field.absoluteGaloisGroup v.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion (Units.map (algebraMap F v.Completion) a)) :
    invMap v.Completion (brBaseChange F v.Completion (cupClass χ hχ a)) =
      χ (.ofMul (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv v.Completion σ))) := by
  rw [brBaseChange_cupClass τ, invMap_cupClass _ _ _ hσ, GaloisCharacter.restrict_apply]

/-- The constant character of level `m` has the value `n * deg(v) / m` at an automorphism that acts on the maximal
unramified extension of `F_v` as the power `n ≥ 0` of the arithmetic Frobenius. -/
private theorem IsConstantCharacter.apply_of_restrictMaximalUnramifiedHom_eq {m : ℕ} {ψ : GaloisCharacter F}
    (hψ : IsConstantCharacter k m ψ) {g : Field.absoluteGaloisGroup v.Completion} {n : ℕ}
    (hg : restrictMaximalUnramifiedHom v.Completion g =
      maximalUnramifiedFrobenius v.Completion (AlgebraicClosure v.Completion) ^ n) :
    ψ (.ofMul (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv v.Completion g))) =
      (((n * v.degree : ℤ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  let φ : SeparableClosure F →ₐ[k] AlgebraicClosure v.Completion :=
    ((separableClosure v.Completion (AlgebraicClosure v.Completion)).val.restrictScalars k).comp (τ.restrictScalars k)
  refine (hψ.apply_eq _ (v.degree * n) fun x hx ↦ φ.injective ?_).trans (by push_cast; rw [mul_comm])
  rw [map_pow]
  exact (congrArg Subtype.val (absoluteGaloisGroupMap_commutes τ _ x)).trans
    ((coe_absoluteGaloisGroupRestrictEquiv_apply _ g _).trans (smul_eq_pow_of_isAlgebraic hg (hx.algHom φ)))

/-- **The constant character of level `m` at the local Artin symbol** of `b ∈ F_vˣ` has the value
`ord_v(b) * deg(v) / m`. -/
theorem IsConstantCharacter.apply_of_mk_eq_artinMap {m : ℕ} {ψ : GaloisCharacter F} (hψ : IsConstantCharacter k m ψ)
    (b : v.Completionˣ) {σ : Field.absoluteGaloisGroup v.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization v.Completion) = artinMap v.Completion b) :
    ψ (.ofMul (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv v.Completion σ))) =
      (((v.completionPlace.ord (b : v.Completion) * v.degree : ℤ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  -- `σ` acts on the maximal unramified extension as the power `ord_v(b)` of the Frobenius
  have h : restrictMaximalUnramifiedHom v.Completion σ = maximalUnramifiedFrobenius v.Completion
      (AlgebraicClosure v.Completion) ^ v.completionPlace.ord (b : v.Completion) := by
    rw [← unramifiedCoordinate_mk_eq_gen_zpow_iff, hσ, unramifiedCoordinate_artinMap,
      Place.normalizedValuation_completion, zHat.ofInt_ofAdd]
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (v.completionPlace.ord (b : v.Completion))
  · rw [hn] at h ⊢
    exact hψ.apply_of_restrictMaximalUnramifiedHom_eq τ (h.trans (zpow_natCast _ _))
  · -- a negative power: consider `σ⁻¹`
    rw [hn, zpow_neg, zpow_natCast, ← inv_eq_iff_eq_inv, ← map_inv] at h
    have h' := hψ.apply_of_restrictMaximalUnramifiedHom_eq τ h
    rw [map_inv, map_inv, ofMul_inv, map_neg, neg_eq_iff_eq_neg] at h'
    rw [h', hn, ← AddCircle.coe_neg, ← neg_div, neg_mul, Int.cast_neg]

end Functoriality
