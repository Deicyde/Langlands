/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Functoriality.Weil.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# The characters of the Weil group form a `p`-divisible group

Let `F` be a global function field of characteristic `p`. Every continuous character of the Weil group of `F` with
values in `ℂˣ` is a `p`-th power, because the second cohomology group of the absolute Galois group with coefficients in
`ℤ/p` vanishes.

* `exists_pow_eq_absoluteGaloisGroup_of_charP`: the statement for the absolute Galois group `G` of any field of
  characteristic `p`. The `p`-th power map of `ℂˣ` is surjective with a kernel isomorphic to `ℤ/p`, so the obstruction
  to a `p`-th root of a character of `G` lies in `H²(G, ℤ/p)`.
* `WeilGroup.exists_pow_eq_of_charP`: the statement for the Weil group. Every character of the Weil group is the product
  of a power of the degree and the restriction of a character of the absolute Galois group.
-/

@[expose] public section

open TauCeti TauCeti.ContCohomology

namespace Functoriality

/-- The group `ℂˣ`, written additively, with the discrete topology. -/
private def DiscreteUnits : Type := Additive ℂˣ
private noncomputable instance : AddCommGroup DiscreteUnits := inferInstanceAs (AddCommGroup (Additive ℂˣ))
private instance : TopologicalSpace DiscreteUnits := ⊥
private instance : DiscreteTopology DiscreteUnits := ⟨rfl⟩

/-- **In characteristic `p` every continuous character of the absolute Galois group with values in `ℂˣ` is a `p`-th
power.** -/
theorem exists_pow_eq_absoluteGaloisGroup_of_charP (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (f : Field.absoluteGaloisGroup K →ₜ* ℂˣ) : ∃ g : Field.absoluteGaloisGroup K →ₜ* ℂˣ, g ^ p = f := by
  let G := Field.absoluteGaloisGroup K
  have : NonarchimedeanGroup G := krullTopology.instNonarchimedeanGroup
  -- the trivial actions of `G` on `ℂˣ` and on `ℤ/p`
  let _ : DistribMulAction G DiscreteUnits :=
    { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl, smul_zero _ := rfl, smul_add _ _ _ := rfl }
  have hC (g : G) (x : DiscreteUnits) : g • x = x := rfl
  have : ContinuousSMul G DiscreteUnits := ⟨continuous_snd⟩
  let _ := trivialZModAction p G
  have hZ (g : G) (x : ZMod p) : g • x = x := rfl
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have := subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP p K
  have : Subsingleton (H2 G (ZMod p)) := (cohomFpAddEquivH2 p G hZ).symm.toEquiv.subsingleton
  -- the exact sequence `0 → ℤ/p → ℂˣ → ℂˣ → 0`
  have hz := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  let ζ : ℂˣ := .mk0 _ (hz.ne_zero (NeZero.ne p))
  have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_units_iff.1 hz
  let S : DiscreteShortExact G (ZMod p) DiscreteUnits DiscreteUnits :=
    { incl := (Subgroup.zpowers ζ).subtype.toAdditive.comp hζ.zmodEquivZPowers.toAddMonoidHom
      proj := nsmulAddMonoidHom p
      incl_equivariant _ _ := rfl
      proj_equivariant _ _ := rfl
      incl_injective := Subtype.val_injective.comp hζ.zmodEquivZPowers.injective
      proj_surjective := IsRootableBy.surjective_pow ℂˣ ℕ (NeZero.ne p)
      exact c := by
        refine Iff.trans (b := (Additive.toMul c : ℂˣ) ∈ Subgroup.zpowers ζ) ?_ ?_
        · rw [hζ.zpowers_eq, mem_rootsOfUnity]; rfl
        · exact ⟨fun h ↦ ⟨hζ.zmodEquivZPowers.symm (.ofMul ⟨_, h⟩),
            congrArg Subtype.val (hζ.zmodEquivZPowers.apply_symm_apply (.ofMul ⟨_, h⟩))⟩,
            fun ⟨a, ha⟩ ↦ ha ▸ (hζ.zmodEquivZPowers a).toMul.2⟩ }
  -- the character `f` is continuous for the discrete topology on `ℂˣ`, so it gives a class in `H¹(G, ℂˣ)`
  let f' : G →* Multiplicative DiscreteUnits := (f : G →* ℂˣ)
  have hf : Continuous f' := f'.continuous_of_isOpen_ker (f.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ))
  -- this class is a multiple of `p`, because `H²(G, ℤ/p) = 0`
  obtain ⟨y, hy⟩ : (H1EquivOfSmulEqSelf hC).symm (.ofMul ⟨f', hf⟩) ∈
      (explicitCoeff1 G DiscreteUnits S.projDistribMulActionHom continuous_of_discreteTopology).range := by
    rw [S.explicitLongExact_H1C]
    exact Subsingleton.elim _ _
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  let g : G →ₜ* Multiplicative DiscreteUnits := (Z1EquivOfSmulEqSelf hC c).toMul
  have h (σ : G) : g σ ^ p = f' σ := by
    have := congrArg (fun z ↦ (H1EquivOfSmulEqSelf hC z).toMul σ) hy
    simp only [AddEquiv.apply_symm_apply] at this
    rw [explicitCoeff1_mk, H1EquivOfSmulEqSelf_mk hC, Z1EquivOfSmulEqSelf_apply, cocyclesMap1_apply] at this
    rw [Z1EquivOfSmulEqSelf_apply]
    exact (congrArg Multiplicative.ofAdd (S.projDistribMulActionHom_apply _).symm).trans this
  let g' : G →* ℂˣ := (g : G →* Multiplicative DiscreteUnits)
  have hg' : IsOpen (g'.ker : Set G) :=
    (isOpen_discrete ({1} : Set (Multiplicative DiscreteUnits))).preimage g.continuous_toFun
  exact ⟨⟨g', g'.continuous_of_isOpen_ker hg'⟩, ContinuousMonoidHom.ext fun σ ↦ (pow_apply _ p σ).trans (h σ)⟩

/-- **In characteristic `p` every continuous character of the Weil group is a `p`-th power.** -/
theorem WeilGroup.exists_pow_eq_of_charP {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (c : WeilGroup k F →ₜ* ℂˣ) : ∃ d : WeilGroup k F →ₜ* ℂˣ, d ^ p = c := by
  obtain ⟨z, f, h⟩ := exists_eq_zpow_degree_mul c
  obtain ⟨g, rfl⟩ := exists_pow_eq_absoluteGaloisGroup_of_charP p F f
  obtain ⟨y, rfl⟩ := IsRootableBy.surjective_pow ℂˣ ℕ (NeZero.ne p) z
  refine ⟨degreeCharacter k F y * g.comp ⟨toGalois k F, continuous_toGalois k F⟩, ContinuousMonoidHom.ext fun w ↦ ?_⟩
  simp [h, mul_zpow, ← zpow_natCast, zpow_comm _ (p : ℤ)]

end Functoriality
