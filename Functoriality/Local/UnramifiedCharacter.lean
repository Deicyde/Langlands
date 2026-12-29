/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Character

/-!
# Unramified characters of the multiplicative group of a completion

Let `F_v` be the completion of a global function field `F` at a place `v`, and let `q` be the number of elements of the
residue field. In the project a character of a topological group is unramified if it is trivial on every compact
subgroup (`IsUnramifiedCharacter`). This file compares this notion for the group `F_vˣ` with the characters
`x ↦ a ^ ord(x)`, which are `TauCeti.unramifiedCharacter v.Completion a`.

* `isUnramifiedCharacter_units_iff`: a character of `F_vˣ` is unramified exactly if it is trivial on the elements of
  order zero.
* `isUnramifiedCharacter_unramifiedCharacter`: the character `x ↦ a ^ ord(x)` is unramified.
* `IsUnramifiedCharacter.eq_unramifiedCharacter`: every unramified character `χ` of `F_vˣ` is of this form, where `a` is
  the value of `χ` at any uniformizer.

The absolute value of `F_v` is `x ↦ q ^ (-ord(x))` (`normalizedAbsoluteValue_completion`). Its square root occurs in the
normalized principal series, so the number `√q` occurs in Satake parameters. Here it is the element `sqrtResidueCard v`
of `ℂˣ`, which stands for the positive square root.
-/

@[expose] public section

open TauCeti
open scoped NNRat PlaceCompletionExtension

namespace Functoriality

/-- The product of two unramified characters is unramified. -/
theorem IsUnramifiedCharacter.mul {A : Type} [Group A] [TopologicalSpace A] {χ χ' : A →* ℂˣ}
    (hχ : IsUnramifiedCharacter χ) (hχ' : IsUnramifiedCharacter χ') : IsUnramifiedCharacter (χ * χ') :=
  fun K hK b hb ↦ by rw [mul_apply, hχ K hK b hb, hχ' K hK b hb, mul_one]

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}

/-- The character `unramifiedCharacter v.Completion a` maps `u` to `a ^ ord(u)`. -/
theorem unramifiedCharacter_completion_apply {A : Type*} [Group A] [TopologicalSpace A] (a : A) (u : v.Completionˣ) :
    unramifiedCharacter v.Completion a u = a ^ v.completionPlace.ord (u : v.Completion) := by
  rw [unramifiedCharacter_apply, Place.normalizedValuation_completion, toAdd_ofAdd]

/-- The elements of order zero form the first group `U(F_v, 0)` of the unit filtration. -/
private theorem mem_unitFiltration_zero_iff_ord_eq_zero {u : v.Completionˣ} :
    u ∈ unitFiltration v.Completion 0 ↔ v.completionPlace.ord (u : v.Completion) = 0 := by
  rw [← ker_normalizedValuation, MonoidHom.mem_ker, Place.normalizedValuation_completion, ofAdd_eq_one]

/-- A compact subgroup of `F_vˣ` consists of elements of order zero. -/
private theorem ord_eq_zero_of_mem_of_isCompact {K : Subgroup v.Completionˣ} (hK : IsCompact (K : Set v.Completionˣ))
    {u : v.Completionˣ} (hu : u ∈ K) : v.completionPlace.ord (u : v.Completion) = 0 := by
  -- the orders of the elements of `K` form a finite subset of `ℤ`, which contains all multiples of `ord(u)`
  have h : IsOfFinOrder (normalizedValuation v.Completion u) := finite_powers.mp <|
    (hK.image (continuous_normalizedValuation v.Completion)).finite_of_discrete.subset fun _ ⟨m, hm⟩ ↦
      ⟨u ^ m, K.pow_mem hu m, (map_pow _ u m).trans hm⟩
  rwa [isOfFinOrder_iff_eq_one, Place.normalizedValuation_completion, ofAdd_eq_one] at h

/-- A character of `F_vˣ` is **unramified** exactly if it is trivial on the elements of order zero. -/
theorem isUnramifiedCharacter_units_iff {χ : v.Completionˣ →* ℂˣ} :
    IsUnramifiedCharacter χ ↔ ∀ u : v.Completionˣ, v.completionPlace.ord (u : v.Completion) = 0 → χ u = 1 :=
  ⟨fun h u hu ↦ h _ (isCompact_unitFiltration 0) u (mem_unitFiltration_zero_iff_ord_eq_zero.mpr hu),
    fun h _ hK u hu ↦ h u (ord_eq_zero_of_mem_of_isCompact hK hu)⟩

/-- The character `u ↦ a ^ ord(u)` of `F_vˣ` is unramified. -/
theorem isUnramifiedCharacter_unramifiedCharacter (a : ℂˣ) :
    IsUnramifiedCharacter (unramifiedCharacter v.Completion a : v.Completionˣ →* ℂˣ) :=
  isUnramifiedCharacter_units_iff.mpr fun u hu ↦
    (unramifiedCharacter_completion_apply a u).trans (by rw [hu, zpow_zero])

/-- **An unramified character `χ` of `F_vˣ` is determined by its value at a uniformizer `ϖ`**: it maps `u` to
`χ(ϖ) ^ ord(u)`. -/
theorem IsUnramifiedCharacter.eq_unramifiedCharacter {χ : v.Completionˣ →* ℂˣ} (hχ : IsUnramifiedCharacter χ)
    {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    χ = unramifiedCharacter v.Completion (χ ϖ) :=
  MonoidHom.ext <| apply_eq_unramifiedCharacter_of_isUniformizer
    (fun u hu ↦ hχ _ (isCompact_unitFiltration 0) u ((mem_unitFiltration_zero u).mpr hu))
    ((isUniformizer_def ϖ).mpr (by rw [Place.normalizedValuation_completion, hϖ]))

/-! ### The absolute value -/

/-- The absolute value of `F_v` is `|x| = q ^ (-ord(x))`, for the number `q` of elements of the residue field. -/
theorem normalizedAbsoluteValue_completion (x : v.Completionˣ) :
    normalizedAbsoluteValue v.Completion (x : v.Completion) =
      (Nat.card v.ResidueField : ℚ≥0) ^ (-v.completionPlace.ord (x : v.Completion)) := by
  rw [normalizedAbsoluteValue_coe, Place.normalizedValuation_completion, toAdd_ofAdd,
    Nat.card_congr v.valuativeResidueFieldEquiv.toEquiv]

/-- The positive square root of the number `q` of elements of the residue field at `v`, as a nonzero complex number. -/
noncomputable def sqrtResidueCard (v : Place k F) : ℂˣ :=
  .mk0 (Real.sqrt (Nat.card v.ResidueField) : ℂ) (by
    have : Finite v.ResidueField := inferInstance
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos)))

/-- The value of `sqrtResidueCard v` as a complex number. -/
@[simp]
theorem val_sqrtResidueCard : (sqrtResidueCard v : ℂ) = Real.sqrt (Nat.card v.ResidueField) :=
  rfl

/-- The square of `sqrtResidueCard v` is the number of elements of the residue field. -/
theorem sqrtResidueCard_sq : (sqrtResidueCard v : ℂ) ^ 2 = Nat.card v.ResidueField := by
  rw [val_sqrtResidueCard, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

end Functoriality
