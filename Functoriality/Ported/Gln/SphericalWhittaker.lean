/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the anonymous author of constantterm/gln. The original file has no copyright line.
-/
module

public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset

/-!
# A spherical Whittaker function does not vanish at `1`

Let `K` and `N` be subgroups of a group `G`, and let `κ` be a function on `G`. We consider functions `W` on `G` with
`W (u * g * k) = κ u * W g` for `u ∈ N` and `k ∈ K`. If `W` is an eigenfunction of all Hecke operators of `K` and
`W ≠ 0`, then `W 1 ≠ 0`.

The case to have in mind is an unramified group over a local field: `K` is a hyperspecial subgroup, `N` consists of the
points of the unipotent radical of a Borel subgroup, `κ` is a generic character of `N` that is compatible with `K`, and
`W` is the Whittaker function of a vector fixed by `K`. All that we need of the group is a family of elements `t μ`,
some of the indices `μ` being *dominant*, and a natural number `h μ` for every index, such that

* `G` is the union of the sets `N (t μ) K`. This is the Iwasawa decomposition.
* If `μ` is not dominant, then `κ u ≠ 1` for some `u ∈ N` in `(t μ) K (t μ)⁻¹`. So `W (t μ) = 0`.
* If `K (t μ)` meets `N (t ν) K` for dominant `μ` and `ν`, then `h ν < h μ`, or `ν = μ` and `κ u = 1` for the elements
  `u ∈ N` that occur. So the Hecke operators are triangular.

For an unramified group, `t μ` is the value of the cocharacter `μ` at a uniformizer. The conditions are hypotheses of
the theorems; this file proves them for no group. They connect `κ` and `K`: for a generic character that is not
compatible with `K`, the second or the third condition fails, and `W 1` can be `0`.

This file is ported from [constantterm/gln](https://github.com/constantterm/gln), commit
`9924a353b78b2920c20fdf585ae0e302d6206451`, theorem `sph_ind` of the file
`Functoriality/SmallRank/PadicGroups/GelfandKazhdan/BesselSupport.lean`. It has been changed: the original is about a
compact subgroup of a topological group and averages over it with a Haar measure, and here the averages are finite sums,
written with the Hecke operators of TauCeti. The values are in an integral domain of characteristic zero instead of `ℂ`.
The second theorem and all comments are new.

## Main results

* `eq_zero_of_heckeOp_rightRegular_apply_one`: if the images of `W` under the Hecke operators vanish at `1`, then
  `W = 0`.
* `apply_one_ne_zero_of_heckeOp_rightRegular`: an eigenfunction `W ≠ 0` of the Hecke operators has `W 1 ≠ 0`.
-/

public section

open DoubleCoset Subgroup.HeckeFunctionAlgebra TauCeti

namespace Functoriality

variable {G A Λ : Type*} [Group G] [CommRing A] [IsDomain A] [CharZero A] {K N : Subgroup G}
  [FiniteStabilizerOrbits G (G ⧸ K)] {κ W : G → A} {t : Λ → G} {dom : Λ → Prop} {h : Λ → ℕ}

/-- **A function on `N \ G / K` with a character `κ` of `N` is zero if its images under all Hecke operators vanish at
`1`.** The elements `t μ` represent the double cosets, and the hypotheses `hdom` and `htri` say that the function
vanishes at `t μ` if `μ` is not dominant, and that the Hecke operators are triangular. See the introduction to this
file. -/
theorem eq_zero_of_heckeOp_rightRegular_apply_one (hG : ∀ g, ∃ u ∈ N, ∃ μ, ∃ k ∈ K, g = u * t μ * k)
    (hdom : ∀ μ, ¬ dom μ → ∃ k ∈ K, t μ * k * (t μ)⁻¹ ∈ N ∧ κ (t μ * k * (t μ)⁻¹) ≠ 1)
    (htri : ∀ μ ν, dom μ → dom ν → ∀ u ∈ N, ∀ k ∈ K, ∀ k' ∈ K, k * t μ = u * t ν * k' → ν = μ ∧ κ u = 1 ∨ h ν < h μ)
    (hN : ∀ u ∈ N, ∀ g, W (u * g) = κ u * W g) (hK : ∀ k ∈ K, ∀ g, W (g * k) = W g)
    (hW : ∀ f : K.HeckeFunctionAlgebra A, (Representation.rightRegular A G A).heckeOp K f W 1 = 0) : W = 0 := by
  classical
  have h₀ (μ) (hμ : ¬ dom μ) : W (t μ) = 0 := by
    obtain ⟨k, hk, hkN, hκ⟩ := hdom μ hμ
    have h₁ := hN _ hkN (t μ)
    rw [inv_mul_cancel_right, hK k hk] at h₁
    by_contra h₂
    exact hκ (mul_right_cancel₀ h₂ (h₁.symm.trans (one_mul _).symm))
  -- by induction on `h μ`, the function vanishes at `t μ`
  have key (n : ℕ) : ∀ μ, h μ = n → W (t μ) = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro μ rfl
      by_contra hμ
      have hμd : dom μ := not_not.mp fun h₁ ↦ hμ (h₀ μ h₁)
      -- the values of `W` on `K (t μ) K` are `W (t μ)` or `0`
      have hval (g) (hg : g ∈ doubleCoset (t μ) K K) : W g = 0 ∨ W g = W (t μ) := by
        obtain ⟨k, hk, k₁, hk₁, rfl⟩ := mem_doubleCoset.mp hg
        rw [hK k₁ hk₁]
        obtain ⟨u, hu, ν, k', hk', h₁⟩ := hG (k * t μ)
        rw [h₁, hK k' hk', hN u hu]
        by_cases hν : W (t ν) = 0
        · exact .inl (by rw [hν, mul_zero])
        · obtain ⟨rfl, h₂⟩ := (htri μ ν hμd (not_not.mp fun h₂ ↦ hν (h₀ ν h₂)) u hu k hk k' hk' h₁).resolve_right
            fun h₂ ↦ hν (ih _ h₂ ν rfl)
          exact .inr (by rw [h₂, one_mul])
      -- so the Hecke operator of this double coset gives a positive multiple of `W (t μ)`
      let f := indicatorDoubleCoset K A (t μ)
      let S := f.isHeckeFunction.finite_support.toFinset
      have hS (q) (hq : q ∈ S) : q.out ∈ doubleCoset (t μ) K K := by
        refine support_indicatorDoubleCoset_subset K A (t μ) (Function.mem_support.mpr ?_)
        exact (Set.Finite.mem_toFinset _).mp hq
      have hsum : ∑ q ∈ S, W q.out = 0 := by
        have h₁ := hW f
        rw [Representation.heckeOp_def, finsum_eq_sum_of_support_subset (s := S) _ fun q hq ↦
          (Set.Finite.mem_toFinset _).mpr (left_ne_zero_of_smul hq), Finset.sum_apply] at h₁
        rw [← h₁]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Pi.smul_apply, Representation.rightRegular_apply, one_mul, coe_indicatorDoubleCoset,
          Set.indicator_of_mem (hS q hq), Pi.one_apply, one_smul]
      have hsum' : ∑ q ∈ S, W q.out = (S.filter fun q ↦ W q.out ≠ 0).card • W (t μ) := by
        rw [← Finset.sum_filter_ne_zero, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun q hq ↦ (hval _ (hS q (Finset.mem_filter.mp hq).1)).resolve_left
          (Finset.mem_filter.mp hq).2
      have hmem : (t μ : G ⧸ K) ∈ S.filter fun q ↦ W q.out ≠ 0 := by
        obtain ⟨⟨k, hk⟩, h₁⟩ := QuotientGroup.mk_out_eq_mul K (t μ)
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, by rwa [h₁, hK k hk]⟩
        change f _ ≠ 0
        rw [apply_out, coe_indicatorDoubleCoset, Set.indicator_of_mem (mem_doubleCoset_self K K _), Pi.one_apply]
        exact one_ne_zero
      rw [hsum', smul_eq_zero] at hsum
      exact hsum.elim (Finset.card_ne_zero_of_mem hmem) hμ
  funext g
  obtain ⟨u, hu, μ, k, hk, rfl⟩ := hG g
  rw [hK k hk, hN u hu, key _ μ rfl, mul_zero, Pi.zero_apply]

/-- **A spherical Whittaker function does not vanish at `1`.** Let `W ≠ 0` be a function on `N \ G / K` with a character
`κ` of `N`, and suppose that `W` is an eigenfunction of all Hecke operators of `K`. If the conditions of
`eq_zero_of_heckeOp_rightRegular_apply_one` hold, then `W 1 ≠ 0`. -/
theorem apply_one_ne_zero_of_heckeOp_rightRegular (hG : ∀ g, ∃ u ∈ N, ∃ μ, ∃ k ∈ K, g = u * t μ * k)
    (hdom : ∀ μ, ¬ dom μ → ∃ k ∈ K, t μ * k * (t μ)⁻¹ ∈ N ∧ κ (t μ * k * (t μ)⁻¹) ≠ 1)
    (htri : ∀ μ ν, dom μ → dom ν → ∀ u ∈ N, ∀ k ∈ K, ∀ k' ∈ K, k * t μ = u * t ν * k' → ν = μ ∧ κ u = 1 ∨ h ν < h μ)
    (hN : ∀ u ∈ N, ∀ g, W (u * g) = κ u * W g) (hK : ∀ k ∈ K, ∀ g, W (g * k) = W g)
    (hW : ∀ f : K.HeckeFunctionAlgebra A, ∃ c : A, (Representation.rightRegular A G A).heckeOp K f W = c • W)
    (hW₀ : W ≠ 0) : W 1 ≠ 0 := by
  refine fun h₁ ↦ hW₀ (eq_zero_of_heckeOp_rightRegular_apply_one hG hdom htri hN hK fun f ↦ ?_)
  obtain ⟨c, hc⟩ := hW f
  rw [hc, Pi.smul_apply, h₁, smul_zero]

end Functoriality
