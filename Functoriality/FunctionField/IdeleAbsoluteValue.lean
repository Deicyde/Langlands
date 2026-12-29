/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Mathlib.Topology.UniformSpace.Real
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import Functoriality.Chebotarev.ZetaFunction
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The absolute value of an idele

Let `q` be the number of elements of the field of constants `k` of the global function field `F`. The **absolute value**
of an idele `x` is `|x| = q ^ (- deg x)`, where `deg x` is the degree of `x` (`Idele.degree`). This is a homomorphism
`Idele.absoluteValue` from the ideles to the positive real numbers. In terms of the components `x_v` it is
`|x| = ∏ |x_v|_v`, where `|·|_v` is the normalized absolute value of `F_v` (`Idele.coe_absoluteValue_eq_finprod`).

* The degree and the absolute value are trivial on `Fˣ`, by the product formula (`Idele.degree_rational`,
  `Idele.absoluteValue_rational`).
* They are locally constant (`Idele.isOpen_ker_degree`, `Idele.continuous_absoluteValue`).
* The degree takes all integral values, by a theorem of F. K. Schmidt (`Idele.degree_surjective`). So the values of the
  absolute value are the integral powers of `q`.

The number `|x|` is also called the norm of `x`. This word is avoided here, because there is also the norm of ideles for
a finite extension `F' / F`, which is an idele of `F`.
-/

@[expose] public section

open Filter TauCeti Topology ValuativeRel
open scoped NNReal RestrictedProduct PlaceCompletionExtension

namespace Functoriality.Idele

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### The degree -/

variable (k F) in
/-- The ideles of degree zero are an open subgroup. -/
theorem isOpen_ker_degree : IsOpen ((degree (k := k) (F := F)).ker : Set (Idele k F)) := by
  have hO : IsOpen {a : Adele k F | ∀ v : Place k F, a v ∈ v.completionPlace.integers} :=
    RestrictedProduct.isOpen_forall_mem fun v ↦ v.isOpen_completionPlace_integers
  -- an idele has the degree zero if its components and their inverses are integral
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (inter_mem
    ((hO.preimage Units.continuous_val).mem_nhds fun v ↦ one_mem _)
    ((hO.preimage Units.continuous_coe_inv).mem_nhds (by simp))) fun x hx ↦ ?_)
  have h (v : Place k F) : v.completionPlace.ord (toLocal v x : v.Completion) = 0 := by
    have h₁ : 0 ≤ v.completionPlace.ord (toLocal v x : v.Completion) :=
      v.completionPlace.mem_integers_iff_ord_nonneg.1 (hx.1 v)
    have h₂ : 0 ≤ v.completionPlace.ord (toLocal v x⁻¹ : v.Completion) :=
      v.completionPlace.mem_integers_iff_ord_nonneg.1 (hx.2 v)
    rw [map_inv, Units.val_inv_eq_inv_val, Place.ord_inv, neg_nonneg] at h₂
    exact h₂.antisymm h₁
  exact Multiplicative.toAdd.injective (by simp [degree_eq_finsum, h])

/-- The degree of an idele is locally constant. -/
@[fun_prop]
theorem continuous_degree : Continuous (degree (k := k) (F := F)) :=
  (MonoidHom.continuous_iff_isOpen_ker _).2 (isOpen_ker_degree k F)

/-- **F. K. Schmidt's theorem**: the degree of the ideles takes all integral values. -/
theorem degree_surjective : Function.Surjective (degree (k := k) (F := F)) := by
  obtain ⟨D, hD⟩ := exists_divisor_degree_eq_one k F
  obtain ⟨x, hx⟩ := IdeleGroup.divisor_surjective D
  have h : degree ((equivIdeleGroup k F).symm x) = .ofAdd 1 := by simp [degree, hx, hD]
  exact fun n ↦ ⟨(equivIdeleGroup k F).symm x ^ n.toAdd, by simp [h, ← ofAdd_zsmul]⟩

/-! ### The absolute value -/

/-- The **absolute value** of an idele: `|x| = q ^ (- deg x)`, where `q` is the number of elements of `k`. -/
noncomputable def absoluteValue : Idele k F →* ℝ≥0ˣ :=
  (zpowersHom ℝ≥0ˣ (Units.mk0 (Nat.card k : ℝ≥0) <| by
    have := IsGlobalFunctionField.finite (k := k) F
    exact_mod_cast Nat.card_pos.ne')⁻¹).comp degree

/-- The absolute value of an idele in terms of its degree. -/
theorem coe_absoluteValue (x : Idele k F) :
    (absoluteValue x : ℝ≥0) = (Nat.card k : ℝ≥0) ^ (-(degree x).toAdd) := by
  simp [absoluteValue]

/-- **The absolute value of an idele in terms of its components**: `|x| = ∏ |x_v|_v`, where `|·|_v` is the normalized
absolute value of `F_v`. Almost all factors are equal to `1`. -/
theorem coe_absoluteValue_eq_finprod (x : Idele k F) :
    (absoluteValue x : ℝ≥0) = ∏ᶠ v : Place k F, (normalizedAbsoluteValue v.Completion (toLocal v x) : ℝ≥0) := by
  have := IsGlobalFunctionField.finite (k := k) F
  let s := (eventually_cofinite.1 (eventually_ord_toLocal_eq_zero x)).toFinset
  have hs (v : Place k F) (hv : v ∉ s) : v.completionPlace.ord (toLocal v x : v.Completion) = 0 := by simpa [s] using hv
  -- the homomorphism `n ↦ q ^ (-n)` turns the sum in the formula for the degree into a product
  have h : degree x = ∏ v ∈ s, .ofAdd (v.completionPlace.ord (toLocal v x : v.Completion) * v.degree) := by
    rw [← ofAdd_sum, ← finsum_eq_sum_of_support_subset _ fun v hv ↦ by_contra fun hvs ↦ hv (by simp [hs v hvs]),
      ← degree_eq_finsum, ofAdd_toAdd]
  rw [finprod_eq_prod_of_mulSupport_subset (s := s) _ fun v hv ↦ by_contra fun hvs ↦ hv <| by
    simp [v.normalizedValuation_completion, hs v hvs], absoluteValue, MonoidHom.comp_apply, h, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have := v.finiteDimensional_residueField (IsGlobalFunctionField.isFunctionField k F)
  simp [v.natCard_valuativeResidueField, v.normalizedValuation_completion, ← zpow_mul, ← zpow_natCast, mul_comm]

/-- The ideles of absolute value one are the ideles of degree zero. -/
theorem absoluteValue_eq_one_iff {x : Idele k F} : absoluteValue x = 1 ↔ degree x = 1 := by
  have := IsGlobalFunctionField.finite (k := k) F
  have hq : (Nat.card k : ℝ≥0) ≠ 1 := by exact_mod_cast (Finite.one_lt_card (α := k)).ne'
  rw [← Units.val_eq_one, coe_absoluteValue, zpow_eq_one_iff_right₀ zero_le hq, neg_eq_zero, toAdd_eq_zero]

/-- **The product formula**: the elements of `Fˣ` have absolute value one. -/
@[simp]
theorem absoluteValue_rational (a : Fˣ) : absoluteValue (rational k a) = 1 :=
  absoluteValue_eq_one_iff.2 (degree_rational a)

/-- The absolute value of an idele is locally constant. -/
@[fun_prop]
theorem continuous_absoluteValue : Continuous (absoluteValue (k := k) (F := F)) := by
  change Continuous (zpowersHom ℝ≥0ˣ _ ∘ degree)
  exact continuous_of_discreteTopology.comp continuous_degree

end Functoriality.Idele
