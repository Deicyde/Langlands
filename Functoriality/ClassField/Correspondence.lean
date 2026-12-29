/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
import Functoriality.Chebotarev.Dense

/-!
# The characters of the Weil group embed in the characters of the ideles

Let `F` be a global function field. The homomorphism `ideleCharacter` from the continuous characters of the Weil group
of `F` to the continuous characters of the ideles is injective (`ideleCharacter_injective`). The characters in its image
are trivial on `Fˣ` (`ideleCharacter_rational`). By class field theory all continuous characters of the ideles that are
trivial on `Fˣ` lie in the image; this existence theorem is not proved here.

*Proof of the injectivity.* Let `c` be a character of the Weil group whose character of the ideles is trivial. Then `c`
is trivial at the geometric Frobenius elements of almost all places. The degree of such an element is not zero, so `c`
extends to a continuous character of the absolute Galois group (`WeilGroup.exists_apply_toGalois_eq_of_apply_eq_one`).
The geometric Frobenius elements are dense there by Chebotarev's theorem, so this character is trivial.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- **A character of the Weil group is determined by its character of the ideles.** -/
theorem ideleCharacter_injective :
    Function.Injective (ideleCharacter : (WeilGroup k F →ₜ* ℂˣ) →* (Idele k F →ₜ* ℂˣ)) := by
  refine (injective_iff_map_eq_one _).2 fun c hc ↦ ?_
  -- `c` is trivial at the geometric Frobenius elements outside of a finite set `T` of places
  let T : Set (Place k F) := {v | ¬ ∀ w, IsInertiaElement v w → c w = 1}
  have hT : T.Finite := eventually_cofinite.1 (WeilGroup.eventually_apply_isInertiaElement_eq_one c)
  have hΦ (v) (hv : v ∉ T) (Φ : GeometricFrobenius v) : c Φ.element = 1 := by
    obtain ⟨ϖ, hϖ, h⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    have := ideleCharacterAt_eq_zpow (not_not.1 hv) Φ (.mk0 ϖ hϖ)
    rwa [← ideleCharacter_ofLocal, hc, Units.val_mk0, h, zpow_one, eq_comm] at this
  -- there is such an element, so `c` is the restriction of a character `f` of the Galois group
  obtain ⟨_, v, hv, Φ, -⟩ := (dense_setOf_toGalois_geometricFrobenius hT).nonempty
  obtain ⟨f, hf⟩ := WeilGroup.exists_apply_toGalois_eq_of_apply_eq_one Φ.degree_element_ne_one (hΦ v hv Φ)
  -- by Chebotarev's theorem `f` is trivial
  have hf' : (f : Field.absoluteGaloisGroup F → ℂˣ) = 1 :=
    eq_of_forall_geometricFrobenius hT (map_continuous f) continuous_one fun v hv Φ ↦ (hf _).trans (hΦ v hv Φ)
  exact ContinuousMonoidHom.ext fun w ↦ (hf w).symm.trans (congrFun hf' _)

end Functoriality
