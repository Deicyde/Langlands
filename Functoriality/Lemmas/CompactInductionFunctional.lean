/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RelativeModulus
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Smooth.Dual.CompactInduction

/-!
# An invariant functional on compact induction

Let `A` be a locally profinite group, for example the group of points of an algebraic group over a nonarchimedean local
field, and let `C` be a closed subgroup of `A`, with the modular characters `δ_A` and `δ_C`. Consider the smooth
functions `f` on `A` with compact support modulo `C` that satisfy `f(b a) = δ_C(b) / δ_A(b) * f(a)` for `b ∈ C`. The
group `A` acts on them by right translation, and there is a functional on them that is invariant and not zero
(`exists_surjective_intertwiningMap_compactInduction_trivial`). Classically it is written as an integral over the
quotient of `A` by `C`, although in general the quotient has no invariant measure.

The functional comes from the theorem of TauCeti that the smooth dual of a compactly induced representation is an
induced representation: here the constant functions belong to the second one, and they are invariant. TauCeti defines
modular characters with values in any ring, by means of the volumes of compact open subgroups. The two lemmas
`coe_rightTranslationCharacter_eq_modularCharacter` and `coe_relativeModulus_eq_modularCharacter` compare them with the
modular character of Mathlib.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Representation TauCeti TauCeti.HaarMeasureWithValues TopologicalSpace
open MulOpposite (op)
open scoped NNReal Pointwise

namespace Functoriality

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] {U : OpenSubgroup A}

/-- The character of right translation of TauCeti, with complex values, is the inverse of the modular character. -/
theorem coe_rightTranslationCharacter_eq_modularCharacter [T2Space A] (hU : IsCompact (U : Set A))
    (h : HasUnitProOrder ℂ U) (a : A) :
    (rightTranslationCharacter ℂ hU h a : ℂ) = (((modularCharacter a)⁻¹ : ℝ≥0) : ℂ) := by
  borelize A
  let μ : Measure A := haar
  let S : CompactOpens A := U.toCompactOpens hU
  -- both sides describe the volume of the set `U * a`
  have h₁ : ((op a • S : CompactOpens A) : Set A) = (· * a⁻¹) ⁻¹' (S : Set A) := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  have h₂ : μ.real ((op a • S : CompactOpens A) : Set A) = modularCharacter a⁻¹ * μ.real (S : Set A) := by
    rw [h₁, measureReal_def, measure_preimage_mul_right_eq_modularCharacter_mul_of_regular, ENNReal.toReal_mul]
    rfl
  have h₃ := apply_op_smul hU h a (ofMeasureRCLike ℂ μ) S
  rw [ofMeasureRCLike_apply, ofMeasureRCLike_apply, h₂, map_inv] at h₃
  have h₄ : μ.real (S : Set A) ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(S.isOpen.measure_pos μ ⟨1, by simp [S]⟩).ne', S.isCompact.measure_ne_top⟩
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 h₄) (h₃.symm.trans (Complex.ofReal_mul _ _))

variable [TotallyDisconnectedSpace A] {C : Subgroup A} [LocallyCompactSpace C]

/-- The relative modulus of a closed subgroup `C` of `A`, with complex values, is the quotient `δ_C / δ_A` of the
modular characters. -/
theorem coe_relativeModulus_eq_modularCharacter (hU : IsCompact (U : Set A)) (h : HasUnitProOrder ℂ U)
    (hC : IsClosed (C : Set A)) (b : C) :
    (relativeModulus ℂ hU h hC b : ℂ) = ((modularCharacter b / modularCharacter (b : A) : ℝ≥0) : ℂ) := by
  rw [relativeModulus_apply, Units.val_mul, Units.val_inv_eq_inv_val, coe_rightTranslationCharacter_eq_modularCharacter,
    coe_rightTranslationCharacter_eq_modularCharacter]
  push_cast
  rw [inv_inv, mul_comm, div_eq_mul_inv]

/-- **An invariant functional on compact induction.** Let `C` be a closed subgroup of a locally profinite group `A`, and
let `c = δ_C / δ_A` be the quotient of the modular characters. There is a functional on the smooth functions `f` on `A`
with `f(b a) = c(b) f(a)` for `b ∈ C` and with compact support modulo `C` that is invariant under the right translations
by `A` and is not zero. -/
theorem exists_surjective_intertwiningMap_compactInduction_trivial (hC : IsClosed (C : Set A)) {c : C →* ℂˣ}
    (hc : ∀ b, (c b : ℂ) = ((modularCharacter b / modularCharacter (b : A) : ℝ≥0) : ℂ)) :
    ∃ l : (ofLinearCharacter c).compactInduction.toRepresentation.IntertwiningMap (trivial ℂ A ℂ),
      Function.Surjective l := by
  obtain ⟨U⟩ : Nonempty (CompactOpenSubgroup A) := inferInstance
  have hU : IsCompact (U.toOpenSubgroup : Set A) := U.isCompact
  have : CompactSpace U.toOpenSubgroup := isCompact_iff_compactSpace.1 hU
  have hA : HasUnitProOrder ℂ U.toOpenSubgroup := hasUnitProOrder_of_algebra ℂ
  have hc' : relativeModulus ℂ hU hA hC = c :=
    MonoidHom.ext fun b ↦ Units.ext (by rw [coe_relativeModulus_eq_modularCharacter, hc])
  have : (ofLinearCharacter c).IsSmooth :=
    isSmooth_ofLinearCharacter_iff.2 (hc' ▸ isSmoothCharacter_relativeModulus hU hA hC)
  -- the smooth dual of the compact induction is an induced representation `τ`
  let e := smoothDualCompactInductionEquiv (ofLinearCharacter c) hU hA hC
  let τ := Representation.coind C.subtype (charTwist (relativeModulus ℂ hU hA hC) (ofLinearCharacter c).smoothDual)
  -- the character `c` cancels in `τ`, so the constant functions belong to `τ`
  let i : (ofLinearCharacter c).dual.smoothVectors.toSubmodule :=
    ⟨LinearMap.id, by rw [smoothVectors_dual_eq_top]; trivial⟩
  let φ : (charTwist (relativeModulus ℂ hU hA hC) (ofLinearCharacter c).smoothDual).coindV C.subtype :=
    ⟨fun _ ↦ i, fun b a ↦ Subtype.ext <| LinearMap.ext fun z ↦ by
      rw [charTwist_apply_apply, hc']
      change z = (c b : ℂ) * (((ofLinearCharacter c).smoothDual b i : Module.Dual ℂ ℂ) z)
      rw [smoothDual_apply_coe]
      change z = (c b : ℂ) * ofLinearCharacter c b⁻¹ z
      rw [ofLinearCharacter_apply, map_inv, Units.mul_inv_cancel_left]⟩
  have hφ : φ ∈ τ.smoothVectors :=
    mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⊤, fun a _ ↦ mem_stabilizer.2 (Subtype.ext rfl)⟩
  -- they are invariant and not zero, so the same is true for the functional `l` that belongs to `φ`
  let ψ : τ.smoothVectors.toSubmodule := ⟨φ, hφ⟩
  let l := e.symm ψ
  have hl (a : A) : (ofLinearCharacter c).compactInduction.toRepresentation.smoothDual a l = l :=
    (IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap a ψ).symm.trans <|
      congrArg e.symm (Subtype.ext (Subtype.ext rfl))
  have hl₀ : (l : Module.Dual ℂ (ofLinearCharacter c).compactInduction.toSubmodule) ≠ 0 := fun h ↦ by
    have h₁ : ψ = 0 := e.symm.injective ((Subtype.ext h : l = 0).trans (map_zero e.symm).symm)
    have h₂ : i = 0 := congrFun (congrArg (fun x ↦ x.val.val) h₁) 1
    exact one_ne_zero (LinearMap.congr_fun (congrArg Subtype.val h₂) (1 : ℂ))
  exact ⟨⟨l.val, fun a ↦ LinearMap.ext (mem_stabilizer_smoothDual_iff.1 (mem_stabilizer.2 (hl a)))⟩,
    LinearMap.surjective hl₀⟩

end Functoriality
