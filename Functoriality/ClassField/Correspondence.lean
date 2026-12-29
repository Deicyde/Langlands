/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
import Functoriality.Chebotarev.Dense
import Functoriality.Weil.Character
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel
import TauCeti.Topology.Algebra.RestrictedProduct.Units

/-!
# From characters of the Weil group to characters of the ideles

Let `F` be a global function field. The map `ideleCharacter` from the continuous characters of the Weil group of `F` to
the characters of the ideles is an injective homomorphism (`ideleCharacter_mul`, `ideleCharacter_injective`). By class
field theory its image consists of all characters of `𝔸ˣ / Fˣ` with an open kernel; this existence theorem is not proved
here.

A character of the ideles with an open kernel is determined by its local components (`ideleMonoidHom_ext`), because
every idele is a limit of finite products of its components.

*Proof of the injectivity.* Two characters `c` and `c'` of the Weil group with the same character of the ideles agree at
the geometric Frobenius elements of almost all places. The degree of such an element is not zero, so `c / c'` extends to
a continuous character of the absolute Galois group (`WeilGroup.exists_comp_toGalois_eq_of_apply_eq_one`). The geometric
Frobenius elements are dense there by Chebotarev's theorem, so this character is trivial.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- A character of the ideles with an open kernel is determined by its values at the ideles that are concentrated at one
place. -/
theorem ideleMonoidHom_ext {χ χ' : (Adele k F)ˣ →* ℂˣ} (hχ : IsOpen (χ.ker : Set (Adele k F)ˣ))
    (hχ' : IsOpen (χ'.ker : Set (Adele k F)ˣ))
    (h : ∀ (v : Place k F) (x : (Adele k F)ˣ), (∀ u ≠ v, Adele.eval u (x : Adele k F) = 1) → χ x = χ' x) :
    χ = χ' := by
  classical
  let e := ContinuousMulEquiv.restrictedProductUnits fun v : Place k F ↦ v.isOpen_completionPlace_integers
  -- the subgroup on which `χ` and `χ'` agree is open, so it is closed
  have hN : IsClosed (χ.eqLocus χ' : Set (Adele k F)ˣ) := Subgroup.isClosed_of_isOpen _ <|
    Subgroup.isOpen_mono (H₁ := χ.ker ⊓ χ'.ker) (fun x hx ↦ hx.1.trans hx.2.symm) (hχ.inter hχ')
  -- it contains the components of every idele `x`, so it contains `x`
  refine MonoidHom.ext fun x ↦ ?_
  have hx : e x ∈ (χ.eqLocus χ').comap e.symm.toMulEquiv.toMonoidHom :=
    Subgroup.mem_of_forall_mulSingle_mem _ (hN.preimage e.symm.continuous) fun v ↦ h v _ fun u hu ↦ by simp [e, hu]
  simpa using hx

/-- For every place `v` there is an idele that is a uniformizer at `v` and `1` at the other places. -/
private theorem exists_idele_ord_eq_one (v : Place k F) : ∃ x : (Adele k F)ˣ,
    (∀ u ≠ v, Adele.eval u (x : Adele k F) = 1) ∧ v.completionPlace.ord (Adele.eval v (x : Adele k F)) = 1 := by
  classical
  let e := ContinuousMulEquiv.restrictedProductUnits fun v : Place k F ↦ v.isOpen_completionPlace_integers
  obtain ⟨ϖ, hϖ, h⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  exact ⟨e.symm (RestrictedProduct.mulSingle _ v (.mk0 ϖ hϖ)), fun u hu ↦ by simp [e, hu], by simpa [e] using h⟩

/-- The degree of a geometric Frobenius element is not zero. -/
private theorem GeometricFrobenius.degree_element_ne_one {v : Place k F} (Φ : GeometricFrobenius v) :
    WeilGroup.degree k F Φ.element ≠ 1 := by
  have hv := v.one_le_degree_of_isFunctionField (IsGlobalFunctionField.isFunctionField k F)
  rw [← isWeilRestriction_iff.1 Φ.isWeilRestriction, degree_weilRestriction, Φ.weilDegree_localElement, ← ofAdd_nsmul,
    Ne, ofAdd_eq_one, smul_eq_zero, not_or]
  omega

variable {c c' : WeilGroup k F →* ℂˣ} (hc : Continuous c) (hc' : Continuous c')

/-- The character of the ideles that belongs to a product of characters of the Weil group is the product. -/
theorem ideleCharacter_mul :
    ideleCharacter (c * c') (hc.mul hc') = ideleCharacter c hc * ideleCharacter c' hc' := by
  refine ideleMonoidHom_ext (isOpen_ker_ideleCharacter _) ?_ fun v x hx ↦ ?_
  · exact Subgroup.isOpen_mono (MonoidHom.ker_inf_ker_le_ker_mul _ _)
      ((isOpen_ker_ideleCharacter hc).inter (isOpen_ker_ideleCharacter hc'))
  -- compare the local components at `v`
  · let i : PlaceEmbedding v := IsAlgClosed.lift
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective
      (ClassFieldTheory.weilArtinMap v.Completion (Units.map (Adele.eval v : Adele k F →* v.Completion) x))
    rw [mul_apply, ideleCharacter_eq_of_forall_ne _ hx i hw, ideleCharacter_eq_of_forall_ne _ hx i hw,
      ideleCharacter_eq_of_forall_ne _ hx i hw, mul_apply, mul_inv]

/-- **A character of the Weil group is determined by its character of the ideles.** -/
theorem ideleCharacter_injective (h : ideleCharacter c hc = ideleCharacter c' hc') : c = c' := by
  let T : Set (Place k F) := {v | ¬ ∀ w, IsInertiaElement v w → c w = 1} ∪ {v | ¬ ∀ w, IsInertiaElement v w → c' w = 1}
  have hT : T.Finite := (WeilGroup.finite_setOf_ramified hc).union (WeilGroup.finite_setOf_ramified hc')
  -- the characters agree at the geometric Frobenius elements outside of `T`
  have hΦ (v) (hv : v ∉ T) (Φ : GeometricFrobenius v) : (c / c') Φ.element = 1 := by
    obtain ⟨x, hx, hxv⟩ := exists_idele_ord_eq_one v
    simp only [T, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hv
    exact div_eq_one.2 <| (ideleCharacter_eq_apply_geometricFrobenius hc hv.1 hx hxv Φ).symm.trans <|
      h ▸ ideleCharacter_eq_apply_geometricFrobenius hc' hv.2 hx hxv Φ
  -- there is such an element, so `c / c'` is the restriction of a character `f` of the Galois group
  obtain ⟨_, v, hv, Φ, -⟩ := (dense_setOf_toGalois_geometricFrobenius hT).nonempty
  obtain ⟨f, hf, hfc⟩ := WeilGroup.exists_comp_toGalois_eq_of_apply_eq_one (c := c / c') (hc.div' hc')
    Φ.degree_element_ne_one (hΦ v hv Φ)
  -- by Chebotarev's theorem `f` is trivial
  have hf' : (f : Field.absoluteGaloisGroup F → ℂˣ) = 1 :=
    eq_of_forall_geometricFrobenius hT (f.continuous_of_isOpen_ker hf) continuous_one fun v hv Φ ↦
      (DFunLike.congr_fun hfc Φ.element).trans (hΦ v hv Φ)
  rw [← div_eq_one, ← hfc]
  exact MonoidHom.ext fun w ↦ congrFun hf' _

end Functoriality
