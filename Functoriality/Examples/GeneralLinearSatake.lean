/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
public import Functoriality.Examples.GeneralLinearDual
public import Functoriality.Local.ChangeOfBorel
public import Functoriality.Local.UnramifiedCharacter
import Functoriality.Examples.GeneralLinearBorelConjugacy
import Functoriality.Examples.GeneralLinearCocharacters
import Functoriality.Local.SatakeClass

/-!
# Satake parameters of representations of `GL_n`

Let `F_v` be the completion of a global function field at a place `v`, and let `Φ` be a geometric Frobenius element at
`v`. This file describes the Satake parameters of a representation `σ` of `GL_n(F_v)`, in the sense of
`IsSatakeParameter`, for the dual group `generalLinearDualGroup F n`.

Let `χ₁, …, χₙ` be characters of `F_vˣ`. A constituent of their normalized principal series is a quotient of a
subrepresentation of the normalized induction of the character `(χ₁, …, χₙ)` of the group of upper triangular matrices.
In the statements this is `IsConstituentOfPrincipalSeries (generalLinearBorelCharacter χ) σ`.

* `IsConstituentOfPrincipalSeries.isSatakeParameter_generalLinear`: if `σ` is such a constituent, the `χᵢ` are
  unramified and `σ` has a nonzero vector fixed by a hyperspecial subgroup, then `diag(χ₁(ϖ), …, χₙ(ϖ)) ⋊ Φ` is a Satake
  parameter of `σ`, for every uniformizer `ϖ`.
* `IsSatakeParameter.exists_isConstituentOfPrincipalSeries_generalLinear`: conversely, if `diag(x₁, …, xₙ) ⋊ Φ` is a
  Satake parameter of `σ`, then `σ` is a constituent of the principal series of the unramified characters with the
  values `xᵢ` at the uniformizers, for a suitable order of the entries.
* `isSatakeParameter_generalLinearParameter_iff` puts both directions together.
* `IsSatakeParameter.generalLinearParameter_comp_perm`: the entries `xᵢ` of a Satake parameter can be permuted, by
  conjugation with a permutation matrix.
* `IsSatakeParameter.exists_eq_conj_generalLinearParameter`: every Satake parameter is conjugate to one of the form
  `diag(x₁, …, xₙ) ⋊ Φ`.

So the parameter has the values `χᵢ(ϖ)` themselves as entries, not their inverses, if `Φ` is a *geometric* Frobenius
element and the principal series consists of functions `f` with `f (b * g) = δ(b) ^ (1/2) * χ(b) * f g`.

The converse is stated for a suitable order of the entries, because the definition of `IsSatakeParameter` is invariant
under conjugation by the dual group, and so under permutations of the entries. It is true that the principal series for
all orders have the same irreducible constituents, but this is not proved here.

The definition of `IsSatakeParameter` allows every Borel subgroup over `F_v`. In the converse it can be replaced by the
group of upper triangular matrices, because all Borel subgroups of `GL_n` over `F_v` are conjugate
(`exists_eq_conjugate_generalLinearBorel`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

section SatakeParameters

variable [IsGlobalFunctionField k F] {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (Points (generalLinear F n) v.Completion) W} {Φ : GeometricFrobenius v}

/-- The character `y ↦ x₁ ^ y₁ ⋯ xₙ ^ yₙ` of the lattice `ℤⁿ`. -/
private noncomputable def latticeCharacter (x : Fin n → ℂˣ) : Multiplicative (ULift.{0} (Fin n) → ℤ) →* ℂˣ where
  toFun y := ∏ i, x i ^ y.toAdd (ULift.up i)
  map_one' := by simp
  map_mul' y y' := by simp [zpow_add, Finset.prod_mul_distrib]

/-- The values of the character `latticeCharacter x`. -/
private theorem latticeCharacter_apply (x : Fin n → ℂˣ) (y : ULift.{0} (Fin n) → ℤ) :
    latticeCharacter x (Multiplicative.ofAdd y) = ∏ i, x i ^ y (ULift.up i) :=
  rfl

/-- The value of the character `latticeCharacter x` at the standard basis. -/
private theorem latticeCharacter_single (x : Fin n → ℂˣ) (i : Fin n) :
    latticeCharacter x (Multiplicative.ofAdd (Pi.single (ULift.up i) 1)) = x i := by
  rw [latticeCharacter_apply, Finset.prod_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by
    rw [Pi.single_eq_of_ne (fun h ↦ hj (congrArg ULift.down h)), zpow_zero], Pi.single_eq_same, zpow_one]

/-- **From characters to Satake parameters**: let the representation `σ` of `GL_n(F_v)` be a constituent of the
principal series of unramified characters `χ₁, …, χₙ` with a nonzero vector fixed by a hyperspecial subgroup. Then
`diag(χ₁(ϖ), …, χₙ(ϖ)) ⋊ Φ` is a Satake parameter of `σ`, for every uniformizer `ϖ`. -/
theorem IsConstituentOfPrincipalSeries.isSatakeParameter_generalLinear {χ : Fin n → v.Completionˣ →* ℂˣ}
    (hσ : IsConstituentOfPrincipalSeries (generalLinearBorelCharacter χ) σ) (hχ : ∀ i, IsUnramifiedCharacter (χ i))
    (hK : ∃ K : Subgroup (Points (generalLinear F n) v.Completion), IsHyperspecial (generalLinear F n) v K ∧
      ∃ w ≠ 0, ∀ g ∈ K, σ g w = w)
    {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter (fun i ↦ χ i ϖ) Φ.element) := by
  refine ⟨hK, generalLinearBorel n v, generalLinearBorelCharacter χ, latticeCharacter fun i ↦ χ i ϖ,
    isBorelOver_generalLinearBorel, isUnramifiedCharacter_generalLinearBorelCharacter_iff.mpr hχ, hσ, ⟨1, ?_⟩,
    fun l y hl hy hly ϖ' b hϖ' hb ↦ ?_⟩
  · simp only [generalLinearDualGroup_inl_torusPoint_mul_inr, latticeCharacter_single, map_one, one_mul, inv_one,
      mul_one]
  · rw [generalLinearBorelCharacter_apply, hl.generalLinearBorelDiagonal_eq hly hy hb, latticeCharacter_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h (u : v.Completionˣ) : χ i u = χ i ϖ ^ v.completionPlace.ord (u : v.Completion) :=
      (DFunLike.congr_fun ((hχ i).eq_unramifiedCharacter hϖ) u).trans (unramifiedCharacter_completion_apply _ u)
    rw [map_zpow, h ϖ', hϖ', zpow_one]

/-- **From Satake parameters to characters**: if `diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of `σ`, then, for a
suitable order of the entries, `σ` is a constituent of the principal series of the unramified characters with the values
`xᵢ` at the uniformizers. -/
theorem IsSatakeParameter.exists_isConstituentOfPrincipalSeries_generalLinear {x : Fin n → ℂˣ}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element)) :
    ∃ s : Equiv.Perm (Fin n), IsConstituentOfPrincipalSeries
      (generalLinearBorelCharacter fun i ↦ unramifiedCharacter v.Completion (x (s i))) σ := by
  obtain ⟨χ, τ, hχ, hσ, ⟨g, hg⟩, hτ⟩ := hx.exists_principalSeries_of_forall_conjugate (generalLinearBorel n v)
    fun _ ↦ exists_eq_conjugate_generalLinearBorel
  obtain ⟨χ, hχ', rfl⟩ := hχ.exists_eq_generalLinearBorelCharacter
  rw [generalLinearDualGroup_inl_torusPoint_mul_inr] at hg
  obtain ⟨s, hs⟩ := exists_generalLinearParameter_eq_conj_iff.mp ⟨g, hg⟩
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  let ϖ : v.Completionˣ := .mk0 a ha
  -- the relation for the cocharacters `y` with `y₁ ≥ ⋯ ≥ yₙ`
  have h₁ (y : Fin n → ℤ) (hy : Antitone y) : latticeCharacter (fun i ↦ χ i ϖ) (Multiplicative.ofAdd fun j ↦ y j.down) =
      τ (Multiplicative.ofAdd fun j ↦ y j.down) := by
    refine Eq.trans ?_ (hτ (generalLinearCocharacter v y) (fun j ↦ y j.down)
      (isDominant_generalLinearCocharacter_iff.mpr hy) (isDominantCoweight_generalLinear_iff.mpr hy)
      (isConjugateTo_generalLinearCocharacter_iff.mpr ⟨1, fun _ ↦ rfl⟩) ϖ _ hϖ (generalLinearCocharacter_eval y ϖ).symm)
    rw [generalLinearBorelCharacter_apply, generalLinearBorelDiagonal_torus, latticeCharacter_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (map_zpow (χ i) ϖ (y i)).symm
  -- the vectors of the standard basis are differences of such cocharacters
  have h₂ (i : Fin n) : χ i ϖ = τ (Multiplicative.ofAdd (Pi.single (ULift.up i) 1)) := by
    have hy : Multiplicative.ofAdd (Pi.single (ULift.up i) (1 : ℤ)) = Multiplicative.ofAdd (fun j : ULift.{0} (Fin n) ↦
        if j.down ≤ i then (1 : ℤ) else 0) / Multiplicative.ofAdd fun j ↦ if j.down < i then (1 : ℤ) else 0 := by
      rw [← ofAdd_sub]
      congr 1
      funext ⟨j⟩
      obtain hj | rfl | hj := lt_trichotomy j i
      · simp [hj, hj.le, hj.ne]
      · simp
      · simp [hj.not_ge, hj.not_gt, hj.ne']
    have h (p : Fin n → Prop) [DecidablePred p] (hp : ∀ a b, a ≤ b → p b → p a) :
        Antitone fun j ↦ if p j then (1 : ℤ) else 0 := by
      intro a b hab
      by_cases hb : p b
      · simp [hb, hp a b hab hb]
      · simp only [hb, ite_false]
        split_ifs <;> simp
    rw [← latticeCharacter_single (fun i ↦ χ i ϖ) i, hy, map_div, map_div,
      h₁ (fun j ↦ if j ≤ i then 1 else 0) (h (· ≤ i) fun _ _ ↦ le_trans),
      h₁ (fun j ↦ if j < i then 1 else 0) (h (· < i) fun _ _ ↦ lt_of_le_of_lt)]
  have h₃ : (fun i ↦ (unramifiedCharacter v.Completion (x (s.symm i)) : v.Completionˣ →* ℂˣ)) = χ := funext fun i ↦ by
    rw [hs, Function.comp_apply, s.apply_symm_apply, ← h₂, ← (hχ' i).eq_unramifiedCharacter hϖ]
  exact ⟨s.symm, h₃ ▸ hσ⟩

/-- If `diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of `σ`, then the entries can be permuted. -/
theorem IsSatakeParameter.generalLinearParameter_comp_perm {x : Fin n → ℂˣ}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element))
    (s : Equiv.Perm (Fin n)) :
    IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter (x ∘ s) Φ.element) := by
  obtain ⟨g, hg⟩ := (exists_generalLinearParameter_eq_conj_iff (x := x) (w := Φ.element)).mpr ⟨s, rfl⟩
  exact hg ▸ hx.conj g

/-- **The Satake parameters of a representation of `GL_n(F_v)`** in the group of diagonal matrices:
`diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of `σ` exactly if `σ` has a nonzero vector fixed by a hyperspecial subgroup
and, for a suitable order of the entries, is a constituent of the principal series of the unramified characters with the
values `xᵢ` at the uniformizers. -/
theorem isSatakeParameter_generalLinearParameter_iff {x : Fin n → ℂˣ} :
    IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element) ↔
      (∃ K : Subgroup (Points (generalLinear F n) v.Completion), IsHyperspecial (generalLinear F n) v K ∧
        ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) ∧
      ∃ s : Equiv.Perm (Fin n), IsConstituentOfPrincipalSeries
        (generalLinearBorelCharacter fun i ↦ unramifiedCharacter v.Completion (x (s i))) σ := by
  refine ⟨fun hx ↦ ⟨hx.exists_fixed, hx.exists_isConstituentOfPrincipalSeries_generalLinear⟩, fun ⟨hK, s, hσ⟩ ↦ ?_⟩
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have h := (hσ.isSatakeParameter_generalLinear (Φ := Φ) (fun i ↦ isUnramifiedCharacter_unramifiedCharacter _) hK
    (ϖ := .mk0 a ha) hϖ).generalLinearParameter_comp_perm s.symm
  convert h using 2
  funext i
  rw [Function.comp_apply, MonoidHom.coe_ofClass, unramifiedCharacter_completion_apply, Units.val_mk0, hϖ, zpow_one,
    s.apply_symm_apply]

/-- Every Satake parameter of a representation of `GL_n(F_v)` is conjugate to one of the form `diag(x₁, …, xₙ) ⋊ Φ`. -/
theorem IsSatakeParameter.exists_eq_conj_generalLinearParameter {x : (generalLinearDualGroup F n).LGroup k}
    (hx : IsSatakeParameter (generalLinearDualGroup F n) Φ σ x) :
    ∃ (y : Fin n → ℂˣ) (g : (generalLinearDualGroup F n).Points),
      x = inl g * generalLinearParameter y Φ.element * (inl g)⁻¹ := by
  obtain ⟨-, -, -, τ, -, -, -, ⟨g, hg⟩, -⟩ := hx
  exact ⟨_, g, by rw [hg, generalLinearDualGroup_inl_torusPoint_mul_inr]⟩

end SatakeParameters

end Functoriality
