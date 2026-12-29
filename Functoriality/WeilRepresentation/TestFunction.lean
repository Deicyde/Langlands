/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Test functions and weighted substitutions

The space `TestFunction X` of a topological space `X` consists of the locally constant functions `X → ℂ` with compact
support. It is TauCeti's `LocallyConstant.compactlySupported`, and the value of a test function `Φ` at `u` is `Φ.1 u`.

The operators in a Schrödinger model, and two of the three kinds of operators that define the Weil representation, have
the form `Φ ↦ (u ↦ m u * Φ (e u))` with a locally constant function `m` and a homeomorphism `e`. This is
`TestFunction.weightedComp m hm e`. If `m` and `e` depend continuously on a parameter `y`, and the operator is the
identity for `y = y₀`, then a given test function is fixed by the operators for all `y` near `y₀`
(`TestFunction.eventually_forall_mul_apply_eq`). This is the reason why the representations are smooth.
-/

@[expose] public section

open Filter LocallyConstant Topology

namespace Functoriality

/-- The space `S(X)` of complex-valued locally constant functions with compact support on `X`. -/
abbrev TestFunction (X : Type*) [TopologicalSpace X] : Type _ := compactlySupported ℂ X ℂ

namespace TestFunction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The operator `Φ ↦ (u ↦ m u * Φ (e u))` on test functions, for a locally constant function `m` and a homeomorphism
`e`. -/
noncomputable def weightedComp (m : X → ℂ) (hm : IsLocallyConstant m) (e : X ≃ₜ X) :
    Module.End ℂ (TestFunction X) where
  toFun Φ := ⟨⟨fun u ↦ m u * Φ.1 (e u), hm.mul (Φ.1.isLocallyConstant.comp_continuous e.continuous)⟩,
    mem_compactlySupported.2 ((mem_compactlySupported.1 Φ.2).comp_homeomorph e).mul_left⟩
  map_add' _ _ := compactlySupported.ext fun _ ↦ mul_add ..
  map_smul' _ _ := compactlySupported.ext fun _ ↦ mul_left_comm ..

/-- The values of a weighted substitution. -/
@[simp]
theorem weightedComp_apply (m : X → ℂ) (hm : IsLocallyConstant m) (e : X ≃ₜ X) (Φ : TestFunction X) (u : X) :
    (weightedComp m hm e Φ).1 u = m u * Φ.1 (e u) := rfl

/-- A test function is fixed by all weighted substitutions near the identity. In detail, let `y ↦ (m y, e y)` be a
family of locally constant functions `m y` and of bijections `e y` of `X`, such that `m` is locally constant and `e` and
its inverse are continuous in both variables together. If `m y₀ = 1` and `e y₀` is the identity, then for all `y` near
`y₀` one has `m y x * Φ (e y x) = Φ x` for all `x`. -/
theorem eventually_forall_mul_apply_eq (Φ : TestFunction X) {m : Y × X → ℂ} (hm : IsLocallyConstant m)
    {e e' : Y × X → X} (he : Continuous e) (he' : Continuous e') (hee' : ∀ y x, e' (y, e (y, x)) = x) {y₀ : Y}
    (hm₀ : ∀ x, m (y₀, x) = 1) (he₀ : ∀ x, e (y₀, x) = x) (he'₀ : ∀ x, e' (y₀, x) = x) :
    ∀ᶠ y in 𝓝 y₀, ∀ x, m (y, x) * Φ.1 (e (y, x)) = Φ.1 x := by
  have hK : IsCompact (tsupport Φ.1) := (mem_compactlySupported.1 Φ.2).isCompact
  -- on the support both sides are locally constant in both variables
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ tsupport Φ.1, m (y, x) * Φ.1 (e (y, x)) = Φ.1 x := by
    refine hK.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have h : IsLocallyConstant fun p : Y × X ↦ (m p * Φ.1 (e p), Φ.1 p.2) :=
      (hm.mul (Φ.1.isLocallyConstant.comp_continuous he)).prodMk (Φ.1.isLocallyConstant.comp_continuous continuous_snd)
    filter_upwards [h.eventually_eq (y₀, x)] with p hp
    rw [Prod.ext_iff] at hp
    simp only [hm₀, he₀, one_mul] at hp
    exact hp.1.trans hp.2.symm
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ tsupport Φ.1, Φ.1 (e' (y, x)) = Φ.1 x := by
    refine hK.eventually_forall_of_forall_eventually fun x _ ↦ ?_
    have h : IsLocallyConstant fun p : Y × X ↦ (Φ.1 (e' p), Φ.1 p.2) :=
      (Φ.1.isLocallyConstant.comp_continuous he').prodMk (Φ.1.isLocallyConstant.comp_continuous continuous_snd)
    filter_upwards [h.eventually_eq (y₀, x)] with p hp
    rw [Prod.ext_iff] at hp
    simp only [he'₀] at hp
    exact hp.1.trans hp.2.symm
  filter_upwards [h1, h2] with y hy1 hy2 x
  by_cases hx : x ∈ tsupport Φ.1
  · exact hy1 x hx
  -- off the support the point `e y x` is not in the support either
  · have hx0 : Φ.1 x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hex : e (y, x) ∈ tsupport Φ.1
    · have := hy2 _ hex
      rw [hee', hx0] at this
      rw [← this, mul_zero, hx0]
    · rw [image_eq_zero_of_notMem_tsupport hex, mul_zero, hx0]

end TestFunction

end Functoriality
