/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global

/-!
# Existence of geometric Frobenius elements

The local Weil group at a place `v` has an element of degree `-1`. Its restriction to the algebraic closure of `F` is a
geometric Frobenius element, because it acts on the algebraic closure of the constants as a power of their Frobenius.
-/

@[expose] public section

open TauCeti ValuativeRel
open scoped PlaceCompletionExtension IntermediateField

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The residue field of the completion at a place has `q ^ d` elements for some `d`, where `q = |k|`. -/
theorem exists_natCard_residueField (v : Place k F) : ∃ d : ℕ, Nat.card 𝓀[v.Completion] = Nat.card k ^ d := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hint (c : k) : (algebraMap F v.Completion).comp (algebraMap k F) c ∈ 𝒪[v.Completion] := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero]
      exact zero_mem _
    · have hn : orderOf (Units.mk0 c hc) ≠ 0 := (orderOf_pos _).ne'
      have h : c ^ orderOf (Units.mk0 c hc) = 1 := congrArg Units.val (pow_orderOf_eq_one (Units.mk0 c hc))
      have hv : valuation v.Completion ((algebraMap F v.Completion).comp (algebraMap k F) c) ^
          orderOf (Units.mk0 c hc) = 1 := by rw [← map_pow, ← map_pow, h, map_one, map_one]
      exact (pow_le_one_iff hn).1 hv.le
  let _ : Algebra k 𝓀[v.Completion] := RingHom.toAlgebra <| (IsLocalRing.residue 𝒪[v.Completion]).comp <|
    ((algebraMap F v.Completion).comp (algebraMap k F)).codRestrict 𝒪[v.Completion] hint
  exact ⟨_, Module.natCard_eq_pow_finrank (K := k)⟩

/-- An element of an algebraic extension of a finite field with `q` elements is a root of `X ^ (q ^ r) - X` for some
`r ≠ 0`. -/
theorem exists_pow_natCard_pow_eq {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L] {x : L}
    (hx : IsAlgebraic k x) : ∃ r : ℕ, r ≠ 0 ∧ x ^ Nat.card k ^ r = x := by
  have : FiniteDimensional k k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Finite k⟮x⟯ := Module.finite_of_finite k
  have : Fintype k⟮x⟯ := Fintype.ofFinite _
  refine ⟨Module.finrank k k⟮x⟯, Module.finrank_pos.ne', ?_⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  exact congrArg Subtype.val (FiniteField.pow_card (IntermediateField.AdjoinSimple.gen k x))

/-- An algebraic element over the constants is a root of `X ^ (q ^ r) - X` for some `r ≠ 0`, where `q` is the order of
the residue field at a given place. -/
theorem exists_pow_natCard_residueField_pow_eq (v : Place k F) (x : algebraicClosure k (AlgebraicClosure F)) :
    ∃ r : ℕ, r ≠ 0 ∧ (x : AlgebraicClosure F) ^ Nat.card 𝓀[v.Completion] ^ r = x := by
  have : Finite k := IsGlobalFunctionField.finite F
  obtain ⟨d, hd⟩ := exists_natCard_residueField v
  obtain ⟨r, hr, hx⟩ := exists_pow_natCard_pow_eq (mem_algebraicClosure_iff.1 x.2)
  have h (e : ℕ) : (x : AlgebraicClosure F) ^ (Nat.card k ^ r) ^ e = x := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, hx]
  exact ⟨r, hr, by rw [hd, ← pow_mul, mul_comm, pow_mul, h d]⟩

theorem constantFrobenius_apply (x : algebraicClosure k (AlgebraicClosure F)) :
    constantFrobenius k F x = x ^ Nat.card k := by
  have : Finite k := IsGlobalFunctionField.finite F
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic k _) x

theorem constantFrobenius_pow_apply (d : ℕ) (x : algebraicClosure k (AlgebraicClosure F)) :
    (constantFrobenius k F ^ d) x = x ^ Nat.card k ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', AlgEquiv.mul_apply, ih, constantFrobenius_apply, pow_succ, pow_mul]

/-- Every place has a geometric Frobenius element.

*Proof idea.* Choose an embedding `F̄ → F̄_v` and an element of degree `-1` of the local Weil group
(`TauCeti.ClassFieldTheory.surjective_weilDegree`). Its restriction to `F̄` acts on the algebraic closure of the
constants as the power `-deg v` of the arithmetic Frobenius, because this closure embeds in the maximal unramified
extension of `F_v`, and the residue field at `v` has degree `deg v` over the constants. So the restriction belongs to
the Weil group of `F`. -/
theorem nonempty_geometricFrobenius (v : Place k F) : Nonempty (GeometricFrobenius v) := by
  let i : PlaceEmbedding v := IsAlgClosed.lift
  obtain ⟨w, hw⟩ := ClassFieldTheory.surjective_weilDegree v.Completion (.ofAdd 1)
  have hσ := ClassFieldTheory.weilDegree_eq_ofAdd_one_iff.1 hw
  obtain ⟨d, hd⟩ := exists_natCard_residueField v
  -- the restriction `τ` to `F̄` of the arithmetic Frobenius element `w`
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  let σ : Gal(AlgebraicClosure v.Completion/v.Completion) := ClassFieldTheory.weilToAbsolute v.Completion w
  let τ : Gal(AlgebraicClosure F/F) := (σ.restrictScalars F).restrictNormal (AlgebraicClosure F)
  have hτ (x : AlgebraicClosure F) : i (τ x) = σ (i x) :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) (AlgebraicClosure F) x
  -- it acts on the constants as the `d`-th power of the Frobenius of `k`
  have hτk : constantAction k F τ = constantFrobenius k F ^ d := by
    ext x
    rw [constantFrobenius_pow_apply]
    refine i.injective ?_
    change i (constantAction k F τ x : AlgebraicClosure F) = i ((x : AlgebraicClosure F) ^ Nat.card k ^ d)
    have h : ((constantAction k F τ x : algebraicClosure k (AlgebraicClosure F)) : AlgebraicClosure F) = τ x :=
      AlgEquiv.restrictNormal_commutes _ _ x
    obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v x
    rw [h, hτ, isArithFrobeniusLift_iff.1 hσ (i x) r hr (by rw [← map_pow, hx]), hd, map_pow]
  refine ⟨⟨i, w⁻¹, by rw [map_inv, hw]; rfl, ⟨(τ⁻¹, .ofAdd (-d)), ?_⟩, fun x ↦ ?_⟩⟩
  · change constantAction k F τ⁻¹ = constantFrobenius k F ^ (-(d : ℤ))
    exact (map_inv (constantAction k F) τ).trans
      ((congrArg Inv.inv hτk).trans (by rw [zpow_neg, zpow_natCast]))
  · change i (τ⁻¹ x) = _
    rw [map_inv, eq_inv_smul_iff]
    change σ (i (τ⁻¹ x)) = i x
    rw [← hτ]
    exact congrArg i (τ.apply_symm_apply x)

end Functoriality
