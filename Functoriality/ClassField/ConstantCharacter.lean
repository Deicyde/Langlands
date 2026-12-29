/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.CupClass
public import Functoriality.Weil.Global
import Functoriality.Weil.Character
import Functoriality.Weil.Density
import Functoriality.Weil.Frobenius
import TauCeti.Algebra.AddCircle
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# The characters of the constants

Let `F` be a global function field with field of constants `k = 𝔽_q`. For every `m ≥ 1` the extension of `F` by the
constants with `q ^ m` elements is cyclic of degree `m`. The **constant character** `ψ` of level `m` is the character of
its Galois group with the value `1 / m` at the Frobenius `x ↦ x ^ q` of the constants. So `ψ(w) = deg(w) / m` for the
elements `w` of the Weil group, with the arithmetic normalization of the degree. We use this as the definition.

* `IsConstantCharacter k m ψ`: the character `ψ` of the absolute Galois group is the constant character of level `m`.
* `exists_isConstantCharacter`, `IsConstantCharacter.unique`: there is exactly one constant character of every level
  `m ≥ 1`. The Weil group is dense in the Galois group, and the homomorphism `w ↦ deg(w) / m` has finitely many values,
  so it extends to the Galois group.
* `exists_isConstantCharacter_cupClass_eq`: a Brauer class of `F` that is split by finitely many constants has the form
  `b ∪ δψ` for a constant character `ψ` and an element `b ∈ Fˣ`. For some `m` the constants lie in the field with
  `q ^ m` elements, so the class is split by the extension that belongs to the constant character of level `m`.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory

namespace Functoriality

/-- The character `ψ` of the absolute Galois group of `F` is the **constant character** of level `m`: its kernel is
open, and it has the value `deg(w) / m` at every element `w` of the Weil group. The level is meant to be positive. For
`m = 0` the quotient is zero by convention, and `ψ` is the trivial character. -/
structure IsConstantCharacter (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    (m : ℕ) (ψ : GaloisCharacter F) : Prop where
  /-- The kernel is open. -/
  isOpen_ker : IsOpen (ψ.ker : Set (Additive (AbsoluteGaloisGroup F)))
  /-- The value at an element of the Weil group. -/
  apply_toGalois (w : WeilGroup k F) : ψ (.ofMul (absoluteGaloisGroupRestrictEquiv F (WeilGroup.toGalois k F w))) =
    (((WeilGroup.degree k F w).toAdd / m : ℚ) : AddCircle (1 : ℚ))

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {m : ℕ} {ψ ψ' : GaloisCharacter F}

/-- For every `m ≥ 1` there is a constant character of level `m`. -/
theorem exists_isConstantCharacter (hm : m ≠ 0) : ∃ ψ : GaloisCharacter F, IsConstantCharacter k m ψ := by
  have : NeZero m := ⟨hm⟩
  -- the degree modulo `m` extends to a homomorphism `f` on the Galois group
  let r : Multiplicative ℤ →* Multiplicative (ZMod m) := (Int.castAddHom (ZMod m)).toMultiplicative
  obtain ⟨f, hf, h⟩ := WeilGroup.exists_apply_toGalois_eq (r.comp (WeilGroup.degree k F))
    ((isOpen_discrete (r.ker : Set (Multiplicative ℤ))).preimage (WeilGroup.continuous_degree k F))
  let e := absoluteGaloisGroupRestrictEquiv F
  let ψ : GaloisCharacter F :=
    (ZMod.toRatAddCircle m).comp (MonoidHom.toAdditiveLeft (f.comp e.symm.toMulEquiv.toMonoidHom))
  refine ⟨ψ, ?_, fun w ↦ ?_⟩
  · refine AddSubgroup.isOpen_mono (H₁ := (f.ker.comap e.symm.toMulEquiv.toMonoidHom).toAddSubgroup) (fun σ hσ ↦ ?_)
      (hf.preimage (e.symm.continuous.comp continuous_toMul))
    exact (congrArg (ZMod.toRatAddCircle m) (congrArg Multiplicative.toAdd hσ)).trans (map_zero _)
  · refine (congrArg (ZMod.toRatAddCircle m) (?_ : _ = ((WeilGroup.degree k F w).toAdd : ZMod m))).trans
      (ZMod.toRatAddCircle_intCast m _)
    exact congrArg Multiplicative.toAdd ((congrArg f (e.symm_apply_apply _)).trans (h w))

variable (k F) in
/-- The Weil group is dense in the Galois group of the separable closure. -/
private theorem denseRange_restrict_toGalois :
    DenseRange fun w : WeilGroup k F ↦ absoluteGaloisGroupRestrictEquiv F (WeilGroup.toGalois k F w) :=
  (absoluteGaloisGroupRestrictEquiv F).surjective.denseRange.comp WeilGroup.denseRange_toGalois
    (absoluteGaloisGroupRestrictEquiv F).continuous

/-- A constant character is determined by its level, because the Weil group is dense in the Galois group. -/
theorem IsConstantCharacter.unique (h : IsConstantCharacter k m ψ) (h' : IsConstantCharacter k m ψ') : ψ = ψ' := by
  -- the characters agree on a closed subgroup, because their kernels are open
  have hN : IsClosed (ψ.eqLocus ψ' : Set (Additive (AbsoluteGaloisGroup F))) :=
    AddSubgroup.isClosed_of_isOpen _ <| AddSubgroup.isOpen_mono (H₁ := ψ.ker ⊓ ψ'.ker)
      (fun σ hσ ↦ hσ.1.trans hσ.2.symm) (h.isOpen_ker.inter h'.isOpen_ker)
  exact AddMonoidHom.ext fun σ ↦ (denseRange_restrict_toGalois k F).induction_on
    (p := fun σ ↦ ψ (.ofMul σ) = ψ' (.ofMul σ)) σ.toMul (hN.preimage continuous_ofMul)
      fun w ↦ (h.apply_toGalois w).trans (h'.apply_toGalois w).symm

/-- The constants with `q ^ m` elements lie in the extension of `F` that belongs to the constant character of
level `m`. -/
private theorem IsConstantCharacter.mem_field (hψ : IsConstantCharacter k m ψ) (hm : m ≠ 0) {y : SeparableClosure F}
    (hk : IsAlgebraic k y) (hy : y ^ Nat.card k ^ m = y) : y ∈ ψ.field := by
  -- it is enough that `y` is fixed by the elements `w` of the Weil group with `ψ(w) = 0`, by density
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun σ ↦
    (denseRange_restrict_toGalois k F).induction_on (p := fun σ ↦ ψ (.ofMul σ) = 0 → σ y = y) σ
      (isClosed_imp (hψ.isOpen_ker.preimage continuous_ofMul)
        (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral y))) fun w hw ↦ ?_
  -- the degree of such an element is a multiple of `m`, so it acts on the constants as a power of `x ↦ x ^ (q ^ m)`
  obtain ⟨n, hn⟩ : (m : ℤ) ∣ (WeilGroup.degree k F w).toAdd := by
    rwa [hψ.apply_toGalois, AddCircle.coe_intCast_div_natCast_eq_zero_iff hm] at hw
  obtain ⟨x, hx⟩ : ∃ x : algebraicClosure k (AlgebraicClosure F), (x : AlgebraicClosure F) = y :=
    ⟨⟨y, mem_algebraicClosure_iff.2 <|
      hk.algHom ((separableClosure F (AlgebraicClosure F)).val.restrictScalars k)⟩, rfl⟩
  have hxm : constantFrobenius k F ^ m ∈ MulAction.stabilizer Gal(algebraicClosure k (AlgebraicClosure F)/k) x :=
    (constantFrobenius_pow_apply m x).trans (Subtype.ext (by rw [SubmonoidClass.coe_pow, hx]; exact_mod_cast hy))
  have h : constantAction k F (WeilGroup.toGalois k F w) x = x := by
    rw [WeilGroup.constantAction_toGalois, hn, zpow_mul, zpow_natCast]
    exact zpow_mem hxm n
  have h' : (constantAction k F (WeilGroup.toGalois k F w) x : AlgebraicClosure F) = WeilGroup.toGalois k F w • y :=
    (AlgEquiv.restrictNormal_commutes _ _ x).trans (congrArg _ hx)
  exact Subtype.ext ((coe_absoluteGaloisGroupRestrictEquiv_apply F _ y).trans
    (h'.symm.trans ((congrArg Subtype.val h).trans hx)))

/-- **Brauer classes that are split by constants**: a Brauer class of `F` that vanishes over an extension by finitely
many constants has the form `b ∪ δψ` for a constant character `ψ`. -/
theorem exists_isConstantCharacter_cupClass_eq {S : Set (SeparableClosure F)} (hS : S.Finite)
    (hS' : ∀ x ∈ S, IsAlgebraic k x) {x : Br F} (hx : brBaseChange F (IntermediateField.adjoin F S) x = 0) :
    ∃ (m : ℕ) (ψ : GaloisCharacter F) (hψ : IsConstantCharacter k m ψ) (b : Fˣ),
      m ≠ 0 ∧ cupClass ψ hψ.isOpen_ker b = x := by
  have : Finite k := IsGlobalFunctionField.finite F
  -- the elements of `S` satisfy `y ^ q ^ m = y` for some `m ≥ 1`
  obtain ⟨m, hm, h⟩ := TauCeti.FiniteField.exists_ne_zero_forall_pow_natCard_pow_eq_self (K := k) (s := hS.toFinset)
    fun y hy ↦ hS' y (hS.mem_toFinset.1 hy)
  obtain ⟨ψ, hψ⟩ := exists_isConstantCharacter (k := k) (F := F) hm
  have hSψ : IntermediateField.adjoin F S ≤ ψ.field := IntermediateField.adjoin_le_iff.2 fun y hy ↦
    hψ.mem_field hm (hS' y hy) (h y (hS.mem_toFinset.2 hy))
  obtain ⟨b, hb⟩ := (exists_cupClass_eq_iff ψ hψ.isOpen_ker).2
    (brBaseChange_eq_zero_of_algHom (IntermediateField.inclusion hSψ) hx)
  exact ⟨m, ψ, hψ, b, hm, hb⟩

end Functoriality
