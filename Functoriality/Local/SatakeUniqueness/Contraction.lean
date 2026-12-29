/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.Index
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Sums over cosets and contractions

This file contains the part of the proof that the Satake transform does not depend on the chamber that takes place in an
abstract group `G` with a subgroup `K`. In `Functoriality.Local.SatakeUniqueness.Wall` it is applied to the group of
points of a reductive group over a local field and to the group `K` of integral points.

* `finsum_quotient_inv_map_mul`: let `θ` be an endomorphism of a group `N` that contracts `N` to a subgroup `N₀`. Then
  the substitution of `(θ n)⁻¹ * n` for `n` does not change a sum over `N ⧸ N₀`.
* `cosetSum_conj`: the case of the conjugation with an element `s` of `G` that contracts a subgroup `N` to `N ∩ K`. The
  sum of a function over the elements `s⁻¹ n` is the sum over the conjugates `n⁻¹ s⁻¹ n`.
* `cosetSum_eq_cosetSum`: if a group `M` has decompositions `M = A N (M ∩ K)` and `M = A N' (M ∩ K)`, then the sums of
  an invariant function on `M` over `N / (N ∩ K)` and over `N' / (N' ∩ K)` are equal.
* `cosetCount_eq_cosetSum`: for a semidirect product `P = N U` the number `cosetCount K P g t` is the sum over
  `N / (N ∩ K)` of the numbers `cosetCount K U g (t n)`.
* `cosetCount_mul_mul_inv` and `cosetCount_eq_ncard`: the behaviour of `cosetCount` under conjugation with elements of
  `K`, and a description with cosets in the subgroup.

## The proof for contractions

For a unipotent group one usually shows that `n ↦ (θ n)⁻¹ * n` is a bijection that preserves Haar measure. Here we do
not need coordinates or measures. The function under the sum has finite support, so that `N` can be replaced by the
preimage `N₁` of `N₀` under some power of `θ`. The group `N₁` has a normal subgroup `V ⊆ N₀` of finite index that is
stable under `θ`, and some power of `θ` maps `N₁` to `V`. Therefore the only fixed point of `θ` in the finite group
`N₁ ⧸ V` is the unit element, so that the map `q ↦ (θ q)⁻¹ * q` of this finite group is injective, and also bijective.
This shows the claim for the sums over `N₁ ⧸ V`, which are the sums over `N₁ ⧸ N₀` multiplied by the index of `V` in
`N₀`.

## Choices

The functions in these sums are functions on the whole group `G`, and `cosetSum K N f` evaluates them at the
representatives that `Quotient.out` chooses. So the definition needs no proof that `f` is invariant, and the invariance
is an assumption of the lemmas. The sums are `finsum`s with real values. All sums that are used have finite support.
-/

@[expose] public section

open Filter

namespace Functoriality

/-! ### Contracting homomorphisms -/

section Contracting

variable {N : Type*} [Group N] {N₀ : Subgroup N}

/-- Let `θ` be an endomorphism of a finite group with a trivial power. Then the map `q ↦ (θ q)⁻¹ * q` is bijective. -/
private theorem bijective_inv_map_mul [Finite N] (θ : N →* N) {j : ℕ} (hθ : ∀ q, θ^[j] q = 1) :
    Function.Bijective fun q ↦ (θ q)⁻¹ * q := by
  -- the only fixed point of `θ` is the unit element
  have h : MonoidHom.FixedPointFree θ := fun q hq ↦ by rw [← hθ q, Function.iterate_fixed hq]
  have h₁ : (fun q ↦ (θ q)⁻¹ * q) = Equiv.inv N ∘ MonoidHom.commutatorMap θ ∘ Equiv.inv N := by
    ext q
    simp
  rw [h₁]
  exact (Equiv.inv N).bijective.comp
    ((Finite.injective_iff_bijective.mp h.commutatorMap_injective).comp (Equiv.inv N).bijective)

/-- The sums of a function on `N ⧸ N₀` over `N ⧸ V` and over `N ⧸ N₀`, for a subgroup `V` of `N₀`, differ by the factor
`[N₀ : V]`. -/
private theorem finsum_quotientMapOfLE {V : Subgroup N} [V.FiniteIndex] (h : V ≤ N₀) (f : N ⧸ N₀ → ℝ) :
    ∑ᶠ q : N ⧸ V, f (Subgroup.quotientMapOfLE h q) = V.relIndex N₀ * ∑ᶠ q, f q := by
  have : N₀.FiniteIndex := Subgroup.finiteIndex_of_le h
  have : Fintype (N ⧸ V) := Fintype.ofFinite _
  have : Fintype (N ⧸ N₀) := Fintype.ofFinite _
  have : Fintype (N₀ ⧸ V.subgroupOf N₀) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← (Subgroup.quotientEquivProdOfLE h).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h₁ (b : N₀ ⧸ V.subgroupOf N₀) :
      Subgroup.quotientMapOfLE h ((Subgroup.quotientEquivProdOfLE h).symm (a, b)) = a :=
    congrArg Prod.fst ((Subgroup.quotientEquivProdOfLE h).apply_symm_apply (a, b))
  simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index,
    Nat.card_eq_fintype_card]

/-- The case of a subgroup `N₀` of finite index, if a power of `θ` maps the whole group into the normal core of `N₀`. -/
private theorem finsum_quotient_inv_map_mul_of_finiteIndex [N₀.FiniteIndex] (θ : N →* N) {j : ℕ}
    (hθ : ∀ n, θ^[j] n ∈ N₀.normalCore) {f f' : N ⧸ N₀ → ℝ} (h : ∀ n : N, f' n = f ↑((θ n)⁻¹ * n)) :
    ∑ᶠ q, f' q = ∑ᶠ q, f q := by
  -- `V` is the largest subgroup of the normal core that is stable under `θ`
  let θ' : Monoid.End N := θ
  let V : Subgroup N := ⨅ i : ℕ, N₀.normalCore.comap (θ' ^ i)
  have hV {n : N} : n ∈ V ↔ ∀ i, θ^[i] n ∈ N₀.normalCore := by
    simp only [V, Subgroup.mem_iInf]
    exact Iff.rfl
  have : V.Normal := Subgroup.normal_iInf_normal fun i ↦ inferInstance
  have hVj (n : N) : θ^[j] n ∈ V := hV.mpr fun i ↦ by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hθ _
  have hVN : V ≤ N₀ := fun n hn ↦ N₀.normalCore_le (hV.mp hn 0)
  have hVθ : V ≤ V.comap θ := fun n hn ↦ hV.mpr fun i ↦ by
    rw [← Function.iterate_succ_apply]
    exact hV.mp hn (i + 1)
  -- it has finite index, because only finitely many of the conditions matter
  have : V.FiniteIndex := by
    have h₁ : (⨅ i : Fin j, N₀.normalCore.comap (θ' ^ (i : ℕ))).FiniteIndex :=
      Subgroup.finiteIndex_iInf fun i ↦ inferInstance
    refine Subgroup.finiteIndex_of_le (H := ⨅ i : Fin j, N₀.normalCore.comap (θ' ^ (i : ℕ))) fun n hn ↦ ?_
    refine hV.mpr fun i ↦ ?_
    rcases lt_or_ge i j with hi | hi
    · exact (Subgroup.mem_iInf.mp hn ⟨i, hi⟩ :)
    · rw [← Nat.add_sub_cancel' hi, Function.iterate_add_apply]
      exact hθ _
  -- on the finite group `N ⧸ V` the map `q ↦ (θ q)⁻¹ * q` is a bijection
  have h₁ := bijective_inv_map_mul (QuotientGroup.map V V θ hVθ) (j := j) fun q ↦ by
    induction q using QuotientGroup.induction_on with | H n => ?_
    have h₂ : Function.Semiconj ((↑) : N → N ⧸ V) θ (QuotientGroup.map V V θ hVθ) := fun _ ↦ rfl
    rw [← h₂.iterate_right j n]
    exact (QuotientGroup.eq_one_iff _).mpr (hVj n)
  have h₂ : (V.relIndex N₀ : ℝ) ≠ 0 := by
    have : V.IsFiniteRelIndex N₀ := Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  refine mul_left_cancel₀ h₂ ?_
  rw [← finsum_quotientMapOfLE hVN, ← finsum_quotientMapOfLE hVN]
  refine finsum_eq_of_bijective _ h₁ fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H n => exact h n

/-- **Sums over cosets and contractions.** Let `θ` be an endomorphism of a group `N` that contracts `N` to the subgroup
`N₀`: it maps `N₀` to itself, and all high powers of it map a given element of `N` into `N₀` and `N₀` into a given
conjugate of `N₀`. Let `N₀` have finite index in its preimages under the powers of `θ`. Then the sum of a function `f`
with finite support over the cosets `n N₀` does not change if `f` is replaced by `n ↦ f ((θ n)⁻¹ * n)`, provided that
this is a function on the cosets. -/
theorem finsum_quotient_inv_map_mul (θ : Monoid.End N) (hθ : ∀ n ∈ N₀, θ n ∈ N₀)
    (hθ' : ∀ n, ∀ᶠ j in atTop, θ^[j] n ∈ N₀)
    (hconj : ∀ n, ∀ᶠ j in atTop, ∀ b ∈ N₀, n⁻¹ * θ^[j] b * n ∈ N₀)
    (hindex : ∀ j : ℕ, N₀.IsFiniteRelIndex (N₀.comap (θ ^ j))) {f f' : N ⧸ N₀ → ℝ}
    (hf : f.support.Finite) (h : ∀ n : N, f' n = f ↑((θ n)⁻¹ * n)) : ∑ᶠ q, f' q = ∑ᶠ q, f q := by
  -- a subgroup `N₁` that contains the support of `f`
  obtain ⟨j, hj⟩ := ((eventually_all_finite hf).mpr fun q _ ↦ hθ' q.out).exists
  let N₁ : Subgroup N := N₀.comap (θ ^ j)
  have hN₁ {n : N} : n ∈ N₁ ↔ θ^[j] n ∈ N₀ := Iff.rfl
  have hN₀₁ : N₀ ≤ N₁ := fun n hn ↦ hN₁.mpr (Set.MapsTo.iterate hθ j hn)
  have hθN₁ {n : N} (hn : n ∈ N₁) : θ n ∈ N₁ := hN₁.mpr <| by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hθ _ (hN₁.mp hn)
  have hfN₁ {n : N} (hn : f n ≠ 0) : n ∈ N₁ := by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul N₀ n
    have h₁ := hN₁.mpr (hj n hn)
    rw [hb] at h₁
    exact (Subgroup.mul_mem_cancel_right _ (hN₀₁ b.2)).mp h₁
  -- it also contains the support of `f'`
  have hfN₁' {n : N} (hn : f' n ≠ 0) : n ∈ N₁ := by
    have h₁ : (θ n)⁻¹ * n ∈ N₁ := hfN₁ (h n ▸ hn)
    have h₂ (i : ℕ) : (θ^[i] n)⁻¹ * n ∈ N₁ := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        convert mul_mem (hθN₁ ih) h₁ using 1
        rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    obtain ⟨i, hi⟩ := (hθ' n).exists
    exact (Subgroup.mul_mem_cancel_left _ (inv_mem (hN₀₁ hi))).mp (h₂ i)
  -- so both sums are sums over the finite set `N₁ ⧸ N₀`
  let ι : N₁ ⧸ N₀.subgroupOf N₁ → N ⧸ N₀ := Quotient.map' (fun n : N₁ ↦ (n : N)) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab
  have hι : Function.Injective ι := fun q r hqr ↦ by
    induction q using QuotientGroup.induction_on with | H n => ?_
    induction r using QuotientGroup.induction_on with | H m => ?_
    have h₁ : (n : N)⁻¹ * m ∈ N₀ := QuotientGroup.eq.mp (show ((n : N) : N ⧸ N₀) = (m : N) from hqr)
    exact QuotientGroup.eq.mpr h₁
  have hsum (g : N ⧸ N₀ → ℝ) (hg : ∀ n : N, g n ≠ 0 → n ∈ N₁) : ∑ᶠ q, g q = ∑ᶠ q, g (ι q) := by
    rw [← finsum_mem_range (f := g) hι, ← finsum_mem_univ]
    refine finsum_mem_inter_support_eq' _ _ _ fun q hq ↦ ?_
    induction q using QuotientGroup.induction_on with | H n => ?_
    exact iff_of_true trivial ⟨((⟨n, hg n hq⟩ : N₁) : N₁ ⧸ N₀.subgroupOf N₁), rfl⟩
  rw [hsum f fun _ ↦ hfN₁, hsum f' fun _ ↦ hfN₁']
  -- a power of `θ` maps `N₁` into the normal core of `N₀` in `N₁`
  have := hindex j
  have : (N₀.subgroupOf N₁).FiniteIndex := inferInstanceAs (N₀.subgroupOf (N₀.comap (θ ^ j))).FiniteIndex
  let θ₁ : N₁ →* N₁ := ((θ : N →* N).comp N₁.subtype).codRestrict N₁ fun n ↦ hθN₁ n.2
  have hθ₁ (i : ℕ) (n : N₁) : (θ₁^[i] n : N) = θ^[i] n :=
    (show Function.Semiconj ((↑) : N₁ → N) θ₁ θ from fun _ ↦ rfl).iterate_right i n
  obtain ⟨i, hi⟩ := (eventually_all.mpr fun q : N₁ ⧸ N₀.subgroupOf N₁ ↦ hconj (q.out : N₁)).exists
  refine finsum_quotient_inv_map_mul_of_finiteIndex θ₁ (j := i + j) (fun n b ↦ ?_) fun n ↦ h n
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (N₀.subgroupOf N₁) b⁻¹
  have h₁ := hi (b⁻¹ : N₁) _ (hN₁.mp n.2)
  rw [hc] at h₁
  have h₂ : ((c : N₁) : N) ∈ N₀ := c.2
  have h₃ := mul_mem (mul_mem h₂ h₁) (inv_mem h₂)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, hθ₁, Function.iterate_add_apply]
  convert h₃ using 1
  push_cast
  group

end Contracting

/-! ### Counting cosets in a double coset -/

section CosetCount

variable {G : Type*} [Group G] {K N : Subgroup G}

/-- The number of the cosets `x K` in the double coset `K g K` with a representative in `t N` does not change if `t` is
replaced by `k t k'⁻¹` and `N` by its conjugate `N' = k' N k'⁻¹`, for elements `k` and `k'` of `K`. -/
theorem cosetCount_mul_mul_inv {N' : Subgroup G} {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K)
    (hN : ∀ x, k' * x * k'⁻¹ ∈ N' ↔ x ∈ N) (g t : G) :
    cosetCount K N' g (k * t * k'⁻¹) = cosetCount K N g t := by
  refine (congrArg Set.ncard ?_).trans (Set.ncard_image_of_injective _ (MulAction.injective (β := G ⧸ K) k))
  ext q
  constructor
  · rintro ⟨x, ⟨hx, hxN⟩, rfl⟩
    refine ⟨_, ⟨k⁻¹ * x * k', ⟨DoubleCoset.mul_mul_mem_doubleCoset (inv_mem hk) hx hk', ?_⟩, rfl⟩, ?_⟩
    · rw [Set.mem_ofPred_eq] at hxN ⊢
      rw [← hN]
      convert hxN using 1
      group
    · change ((k * (k⁻¹ * x * k') : G) : G ⧸ K) = x
      rw [mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ hk']
  · rintro ⟨_, ⟨x, ⟨hx, hxN⟩, rfl⟩, rfl⟩
    refine ⟨k * x * k'⁻¹, ⟨DoubleCoset.mul_mul_mem_doubleCoset hk hx (inv_mem hk'), ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq] at hxN ⊢
      convert (hN _).mpr hxN using 1
      group
    · rw [QuotientGroup.mk_mul_of_mem _ (inv_mem hk')]
      rfl

/-- The elements `v` of `N` such that `t v` lies in the double coset `K g K` form a union of cosets of `N ∩ K`. -/
theorem preimage_image_subgroup_doubleCoset (g t : G) :
    ((↑) : N → N ⧸ K.subgroupOf N) ⁻¹' (((↑) : N → N ⧸ K.subgroupOf N) ''
      {v | t * v ∈ DoubleCoset.doubleCoset g K K}) = {v : N | t * v ∈ DoubleCoset.doubleCoset g K K} := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro v ⟨w, hw, h⟩
  have h₁ : w⁻¹ * v ∈ K.subgroupOf N := QuotientGroup.eq.mp h
  have h₂ : (w : G)⁻¹ * v ∈ K := h₁
  rw [Set.mem_ofPred_eq]
  convert DoubleCoset.mul_mem_doubleCoset_of_mem_right hw h₂ using 1
  group

/-- The map `v ↦ t v` identifies cosets of `N ∩ K` in `N` with the cosets in the double coset `K g K` that have a
representative in `t N`. -/
private theorem exists_injective_image_eq (g t : G) : ∃ e : N ⧸ K.subgroupOf N → G ⧸ K, Function.Injective e ∧
    e '' (((↑) : N → N ⧸ K.subgroupOf N) '' {v | t * v ∈ DoubleCoset.doubleCoset g K K}) =
      ((↑) : G → G ⧸ K) '' (DoubleCoset.doubleCoset g K K ∩ {x | t⁻¹ * x ∈ N}) := by
  refine ⟨Quotient.map' (fun v : N ↦ t * v) fun a b hab ↦ ?_, fun q r hqr ↦ ?_, ?_⟩
  · rw [QuotientGroup.leftRel_apply] at hab ⊢
    convert (show (a : G)⁻¹ * b ∈ K from hab) using 1
    group
  · induction q using QuotientGroup.induction_on with | H a => ?_
    induction r using QuotientGroup.induction_on with | H b => ?_
    have h₁ : (t * a)⁻¹ * (t * b) ∈ K := QuotientGroup.eq.mp (show ((t * a : G) : G ⧸ K) = (t * b : G) from hqr)
    have h₂ : (a : G)⁻¹ * b ∈ K := by
      convert h₁ using 1
      group
    exact QuotientGroup.eq.mpr h₂
  · rw [Set.image_image]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨t * v, ⟨hv, ?_⟩, rfl⟩
      rw [Set.mem_ofPred_eq, inv_mul_cancel_left]
      exact v.2
    · rintro ⟨x, ⟨hx, hxN⟩, rfl⟩
      refine ⟨⟨t⁻¹ * x, hxN⟩, ?_, ?_⟩
      · rwa [Set.mem_ofPred_eq, mul_inv_cancel_left]
      · change ((t * (t⁻¹ * x) : G) : G ⧸ K) = x
        rw [mul_inv_cancel_left]

/-- The number of the cosets in the double coset `K g K` with a representative in `t N`, as a number of cosets of
`N ∩ K` in `N`. -/
theorem cosetCount_eq_ncard (g t : G) : cosetCount K N g t =
    (((↑) : N → N ⧸ K.subgroupOf N) '' {v | t * v ∈ DoubleCoset.doubleCoset g K K}).ncard := by
  obtain ⟨e, he, h⟩ := exists_injective_image_eq (K := K) (N := N) g t
  rw [cosetCount, ← h, Set.ncard_image_of_injective _ he]

/-- The set of cosets in `cosetCount_eq_ncard` is finite if the double coset has finitely many cosets. -/
theorem finite_image_subgroup_doubleCoset {g : G}
    (hg : (((↑) : G → G ⧸ K) '' DoubleCoset.doubleCoset g K K).Finite) (t : G) :
    (((↑) : N → N ⧸ K.subgroupOf N) '' {v | t * v ∈ DoubleCoset.doubleCoset g K K}).Finite := by
  obtain ⟨e, he, h⟩ := exists_injective_image_eq (K := K) (N := N) g t
  refine Set.Finite.of_finite_image ?_ he.injOn
  rw [h]
  exact hg.subset (Set.image_mono Set.inter_subset_left)

end CosetCount

/-! ### Sums over the cosets in a subgroup -/

section CosetSum

variable {G : Type*} [Group G] {K N : Subgroup G}

/-- The sum of `f n` over representatives `n` of the cosets `n (N ∩ K)` in a subgroup `N`. It does not depend on the
representatives if `f` is invariant under right translation with `N ∩ K`. -/
noncomputable def cosetSum (K N : Subgroup G) (f : G → ℝ) : ℝ :=
  ∑ᶠ q : N ⧸ K.subgroupOf N, f (q.out : N)

/-- The representative of a coset of `N ∩ K` that `cosetSum` uses differs from a given one by an element of `N ∩ K`. -/
private theorem exists_coe_out_eq_mul (n : N) :
    ∃ k ∈ K, k ∈ N ∧ (((n : N ⧸ K.subgroupOf N).out : N) : G) = n * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf N) n
  exact ⟨(k : N), k.2, (k : N).2, by rw [hk, Subgroup.coe_mul]⟩

/-- **Contraction and conjugation.** Let the conjugation with `s` contract the subgroup `N` to `N ∩ K`, where `K` is a
subgroup that is commensurable with its conjugates. Let `f` be a function that is invariant under `N ∩ K` on both sides
on the set `s⁻¹ N`, and consider the sum of `f` over the elements `s⁻¹ n`, for the cosets `n (N ∩ K)` in `N`. If this
sum has finite support, then it is equal to the sum of `f` over the conjugates `n⁻¹ s⁻¹ n`. -/
theorem cosetSum_conj {s : G} (hK : ∀ g : G, K.IsFiniteRelIndex (K.comap (MulAut.conj g).toMonoidHom))
    (hN : ∀ n ∈ N, s * n * s⁻¹ ∈ N) (hs : ∀ n ∈ N, n ∈ K → s * n * s⁻¹ ∈ K)
    (hs₁ : ∀ n ∈ N, ∀ᶠ j : ℕ in atTop, s ^ j * n * (s ^ j)⁻¹ ∈ K)
    (hs₂ : ∀ n ∈ N, ∀ᶠ j : ℕ in atTop, ∀ b ∈ N, b ∈ K → n⁻¹ * (s ^ j * b * (s ^ j)⁻¹) * n ∈ K) {f : G → ℝ}
    (hf : ∀ n ∈ N, ∀ k ∈ N, k ∈ K → f (s⁻¹ * n * k) = f (s⁻¹ * n))
    (hf' : ∀ n ∈ N, ∀ k ∈ N, k ∈ K → f (k * (s⁻¹ * n)) = f (s⁻¹ * n))
    (hfin : (Function.support fun q : N ⧸ K.subgroupOf N ↦ f (s⁻¹ * (q.out : N))).Finite) :
    cosetSum K N (fun n ↦ f (n⁻¹ * s⁻¹ * n)) = cosetSum K N fun n ↦ f (s⁻¹ * n) := by
  let θ : Monoid.End N := ((MulAut.conj s).toMonoidHom.comp N.subtype).codRestrict N fun n ↦ hN n n.2
  have hθ (j : ℕ) (n : N) : (θ^[j] n : G) = s ^ j * n * (s ^ j)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change s * (θ^[j] n : G) * s⁻¹ = _
      rw [ih, pow_succ']
      group
  refine finsum_quotient_inv_map_mul θ (fun n hn ↦ hs n n.2 hn) (fun n ↦ ?_) (fun n ↦ ?_) (fun j ↦ ?_) hfin
    fun n ↦ ?_
  · filter_upwards [hs₁ n n.2] with j hj
    rwa [Subgroup.mem_subgroupOf, hθ]
  · filter_upwards [hs₂ n n.2] with j hj b hb
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, hθ]
    exact hj b b.2 hb
  · have h₁ : (K.subgroupOf N).comap (θ ^ j) = (K.comap (MulAut.conj (s ^ j)).toMonoidHom).comap N.subtype := by
      ext n
      change (θ^[j] n : G) ∈ K ↔ s ^ j * n * (s ^ j)⁻¹ ∈ K
      rw [hθ]
    rw [h₁]
    exact (hK (s ^ j)).comap N.subtype
  · obtain ⟨k, hk, hkN, h₁⟩ := exists_coe_out_eq_mul (K := K) n
    obtain ⟨k', hk', hkN', h₂⟩ := exists_coe_out_eq_mul (K := K) ((θ n)⁻¹ * n)
    have h₃ : (((θ n)⁻¹ * n : N) : G) = (s * n * s⁻¹)⁻¹ * n := rfl
    have h₄ : ((n : G) * k)⁻¹ * s⁻¹ * (n * k) = k⁻¹ * (s⁻¹ * (((θ n)⁻¹ * n : N) * k)) := by
      rw [h₃]
      group
    dsimp only
    rw [h₁, h₂, h₄, hf' _ (mul_mem (SetLike.coe_mem _) hkN) _ (inv_mem hkN) (inv_mem hk), ← mul_assoc, ← mul_assoc,
      hf _ (SetLike.coe_mem _) _ hkN hk, hf _ (SetLike.coe_mem _) _ hkN' hk']

/-- Let every element of a subgroup `M` have the form `a * n * k` with `a ∈ A`, `n ∈ N` and `k ∈ K`, with a unique `a`,
and let `A` normalize `N`. Then the sum over the cosets in `N` of a function that is invariant under `A` and `M ∩ K` is
a sum over the double cosets of these groups in `M`. -/
private theorem cosetSum_eq_finsum_doubleCoset {A M : Subgroup G} (hA : A ≤ M) (hN : N ≤ M)
    (hM : ∀ m ∈ M, ∃ a ∈ A, ∃ n ∈ N, ∃ k ∈ K, m = a * n * k) (hAN : ∀ a ∈ A, ∀ n ∈ N, a⁻¹ * n * a ∈ N)
    (hK : ∀ a ∈ A, ∀ n ∈ N, a * n ∈ K → a = 1) {f : G → ℝ}
    (hf : ∀ a ∈ A, ∀ m ∈ M, ∀ k ∈ K, k ∈ M → f (a * m * k) = f m) :
    cosetSum K N f = ∑ᶠ x ∈ DoubleCoset.mk A (K ⊓ M) '' M, f x.out := by
  rw [cosetSum, ← finsum_mem_univ]
  refine finsum_mem_eq_of_bijOn (fun q ↦ DoubleCoset.mk A (K ⊓ M) (q.out : N)) ⟨?_, ?_, ?_⟩ fun q _ ↦ ?_
  · exact fun q _ ↦ ⟨_, hN q.out.2, rfl⟩
  · intro q _ r _ h
    obtain ⟨a, ha, k, hk, h₁⟩ := DoubleCoset.eq.mp h
    -- the element of `A` is trivial
    have h₂ : a * (a⁻¹ * ((r.out : N) : G)⁻¹ * a * (q.out : N)) = k⁻¹ := by
      rw [h₁]
      group
    have h₃ := hK a ha _ (mul_mem (hAN a ha _ (inv_mem r.out.2)) q.out.2) (h₂ ▸ K.inv_mem hk.1)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq]
    change ((q.out : N) : G)⁻¹ * (r.out : N) ∈ K
    rw [h₁, h₃, one_mul, inv_mul_cancel_left]
    exact hk.1
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, n, hn, k, hk, rfl⟩ := hM m hm
    obtain ⟨k', hk', hkN', h₁⟩ := exists_coe_out_eq_mul (K := K) ⟨n, hn⟩
    have hkM : k ∈ M := (Subgroup.mul_mem_cancel_left _ (mul_mem (hA ha) (hN hn))).mp hm
    refine ⟨((⟨n, hn⟩ : N) : N ⧸ K.subgroupOf N), trivial, ?_⟩
    dsimp only
    rw [h₁]
    refine DoubleCoset.eq.mpr ⟨a, ha, k'⁻¹ * k, ⟨K.mul_mem (K.inv_mem hk') hk, M.mul_mem (M.inv_mem (hN hkN')) hkM⟩, ?_⟩
    group
  · obtain ⟨a, ha, k, hk, h⟩ := DoubleCoset.mk_out_eq_mul A (K ⊓ M) ((q.out : N) : G)
    rw [h, hf a ha _ (hN q.out.2) k hk.1 hk.2]

/-- **Iwasawa decompositions with two unipotent groups.** Let `M` have two decompositions `M = A N (M ∩ K)` and
`M = A N' (M ∩ K)`, where the component in `A` is unique and `A` normalizes `N` and `N'`. Then a function on `M` that is
invariant under `A` on the left and under `M ∩ K` on the right has the same sum over the cosets in `N` and over the
cosets in `N'`. -/
theorem cosetSum_eq_cosetSum {A M N' : Subgroup G} (hA : A ≤ M) (hN : N ≤ M) (hN' : N' ≤ M)
    (hM : ∀ m ∈ M, ∃ a ∈ A, ∃ n ∈ N, ∃ k ∈ K, m = a * n * k)
    (hM' : ∀ m ∈ M, ∃ a ∈ A, ∃ n ∈ N', ∃ k ∈ K, m = a * n * k)
    (hAN : ∀ a ∈ A, ∀ n ∈ N, a⁻¹ * n * a ∈ N) (hAN' : ∀ a ∈ A, ∀ n ∈ N', a⁻¹ * n * a ∈ N')
    (hK : ∀ a ∈ A, ∀ n ∈ N, a * n ∈ K → a = 1) (hK' : ∀ a ∈ A, ∀ n ∈ N', a * n ∈ K → a = 1) {f : G → ℝ}
    (hf : ∀ a ∈ A, ∀ m ∈ M, ∀ k ∈ K, k ∈ M → f (a * m * k) = f m) : cosetSum K N f = cosetSum K N' f := by
  rw [cosetSum_eq_finsum_doubleCoset hA hN hM hAN hK hf, cosetSum_eq_finsum_doubleCoset hA hN' hM' hAN' hK' hf]

/-- The number of elements of a finite set that is a disjoint union is the sum of the numbers of elements. -/
private theorem ncard_iUnion_eq_finsum {ι α : Type*} {S : ι → Set α} (hS : (⋃ i, S i).Finite)
    (hd : Pairwise (Function.onFun Disjoint S)) :
    (Function.support fun i ↦ ((S i).ncard : ℝ)).Finite ∧ ((⋃ i, S i).ncard : ℝ) = ∑ᶠ i, ((S i).ncard : ℝ) := by
  obtain ⟨hS', hI⟩ := (Set.finite_iUnion_iff hd).mp hS
  have h₁ : (Function.support fun i ↦ ((S i).ncard : ℝ)) ⊆ {i | (S i).Nonempty} := fun i hi ↦
    Set.nonempty_of_ncard_ne_zero (Nat.cast_ne_zero.mp hi)
  have h₂ : ⋃ i, S i = ⋃ i ∈ {i | (S i).Nonempty}, S i := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, ⟨x, hi⟩, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  refine ⟨hI.subset h₁, ?_⟩
  rw [h₂, hI.ncard_biUnion (fun i _ ↦ hS' i) fun i _ j _ hij ↦ hd hij, Nat.cast_finsum_mem hI, finsum_mem_def,
    Set.indicator_eq_self.mpr h₁]

/-- **Counting cosets in steps.** Let `P = N U`, where `N` normalizes `U`, and let the component in `N` of an element of
`P ∩ K` lie in `K`. Let the double coset `K g K` consist of finitely many cosets `x K`. Then the number of these cosets
with a representative `x ∈ t P` is the sum over the cosets `n (N ∩ K)` in `N` of the numbers of the cosets with a
representative in `t n U`. This is a sum with finite support. -/
theorem cosetCount_eq_cosetSum {P U : Subgroup G} (hN : N ≤ P) (hU : U ≤ P) (hP : ∀ p ∈ P, ∃ n ∈ N, n⁻¹ * p ∈ U)
    (hNU : ∀ n ∈ N, ∀ v ∈ U, n * v * n⁻¹ ∈ U) (hK : ∀ n ∈ N, ∀ v ∈ U, n * v ∈ K → n ∈ K) {g : G}
    (hg : (((↑) : G → G ⧸ K) '' DoubleCoset.doubleCoset g K K).Finite) (t : G) :
    (Function.support fun q : N ⧸ K.subgroupOf N ↦ (cosetCount K U g (t * (q.out : N)) : ℝ)).Finite ∧
      (cosetCount K P g t : ℝ) = cosetSum K N fun n ↦ (cosetCount K U g (t * n) : ℝ) := by
  let S (q : N ⧸ K.subgroupOf N) : Set (G ⧸ K) :=
    ((↑) : G → G ⧸ K) '' (DoubleCoset.doubleCoset g K K ∩ {x | (t * (q.out : N))⁻¹ * x ∈ U})
  have hS : ((↑) : G → G ⧸ K) '' (DoubleCoset.doubleCoset g K K ∩ {x | t⁻¹ * x ∈ P}) = ⋃ q, S q := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun q ↦ ?_)
    · rintro _ ⟨x, ⟨hx, hxP⟩, rfl⟩
      obtain ⟨n, hn, hv⟩ := hP _ hxP
      obtain ⟨k, hk, hkN, h⟩ := exists_coe_out_eq_mul (K := K) ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨((⟨n, hn⟩ : N) : N ⧸ K.subgroupOf N), x * k, ⟨?_, ?_⟩,
        QuotientGroup.mk_mul_of_mem x hk⟩
      · exact DoubleCoset.mul_mem_doubleCoset_of_mem_right hx hk
      · rw [Set.mem_ofPred_eq, h]
        convert hNU _ (N.inv_mem hkN) _ hv using 1
        group
    · rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [Set.mem_ofPred_eq] at hxU ⊢
      convert P.mul_mem (hN (q.out : N).2) (hU hxU) using 1
      group
  have hd : Pairwise (Function.onFun Disjoint S) := by
    refine fun q r hqr ↦ Set.disjoint_left.mpr ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ ⟨y, ⟨-, hy⟩, hxy⟩
    refine hqr ?_
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, eq_comm, QuotientGroup.eq]
    change ((r.out : N) : G)⁻¹ * (q.out : N) ∈ K
    rw [Set.mem_ofPred_eq] at hx hy
    generalize hn : ((r.out : N) : G)⁻¹ * (q.out : N) = n
    have hnN : n ∈ N := hn ▸ N.mul_mem (N.inv_mem r.out.2) q.out.2
    refine hK n hnN _ (U.mul_mem (hNU _ (N.inv_mem hnN) _ (U.inv_mem hy)) hx) ?_
    convert QuotientGroup.eq.mp hxy using 1
    rw [← hn]
    group
  have hfin : (⋃ q, S q).Finite := hS ▸ hg.subset (Set.image_mono Set.inter_subset_left)
  obtain ⟨h₁, h₂⟩ := ncard_iUnion_eq_finsum hfin hd
  exact ⟨h₁, by rw [cosetCount, hS, h₂]; rfl⟩

end CosetSum

end Functoriality
