/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.IdeleTopology
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
import TauCeti.FieldTheory.Finite.RootsOfUnity
import TauCeti.FieldTheory.FunctionField.Divisor.SClassGroup
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Unit
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.GroupTheory.Index.NSmul
import TauCeti.GroupTheory.Index.Pi

/-!
# `S`-units and subgroups of finite index of the ideles

Let `F` be a global function field and `S` a finite set of places.

* `sUnits S`: the elements of `Fˣ` whose order is zero at all places outside `S`.
* `Idele.rational_mem_box_iff`: the elements of `Fˣ` in the group `Idele.box S E` are `S`-units. This is the group of
  the ideles whose components lie in the group `E v` at the places `v ∈ S` and are units at the other places.
* `Idele.exists_finset_rational_sup_box_eq_top`: if `S` is large enough, then every idele is the product of an element
  of `Fˣ` and an idele that is a unit outside `S`. This follows from the finiteness of the group of divisor classes
  modulo the class of a place.
* `Idele.index_rational_sup_box_mul`: the index of `Fˣ * box S E` in the group of ideles.
* `fg_sUnits`, `finrank_sUnits`: the group of `S`-units is finitely generated of rank `|S| - 1`. TauCeti proves this for
  the units of the ring of the functions that have no poles outside `S`; `unitsHolomorphyRingEquivSUnits` is the
  isomorphism of the two groups.
* `relIndex_map_powMonoidHom_sUnits`: the index of the `n`-th powers in the group of `S`-units.

*Proof of the index formula.* Let `I` be the group of ideles, `I_S` the subgroup of the ideles that are units outside
`S`, and `U_S = Fˣ ∩ I_S` the group of `S`-units. If `I = Fˣ I_S`, then `[I : Fˣ E] = [I_S : U_S E]` for every subgroup
`E` of `I_S`, and so `[I : Fˣ E] [U_S : U_S ∩ E] = [I_S : E]`. If `E` is the group `box S E`, then it is the inverse
image of the product of the groups `E v` under the projection from `I_S` to the product of the groups `F_vˣ` for
`v ∈ S`. This projection is surjective, so `[I_S : E]` is the product of the indices of the groups `E v`.
-/

@[expose] public section

open TauCeti AlgebraicGeometry
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The group of **`S`-units**: the elements of `Fˣ` whose order is zero at all places outside `S`. -/
def sUnits (S : Finset (Place k F)) : Subgroup Fˣ where
  carrier := {a | ∀ v ∉ S, v.ord (a : F) = 0}
  one_mem' v _ := v.ord_one
  mul_mem' ha hb v hv := Place.ord_mul_eq_zero (ha v hv) (hb v hv)
  inv_mem' ha v hv := Place.ord_inv_eq_zero (ha v hv)

/-- An element of `Fˣ` is an `S`-unit exactly if its order is zero at all places outside `S`. -/
theorem mem_sUnits_iff {S : Finset (Place k F)} {a : Fˣ} : a ∈ sUnits S ↔ ∀ v ∉ S, v.ord (a : F) = 0 := Iff.rfl

/-- For `n ≠ 0`, the `n`-th power of an element `a` of `Fˣ` is an `S`-unit exactly if `a` is an `S`-unit. -/
theorem pow_mem_sUnits_iff {S : Finset (Place k F)} {a : Fˣ} {n : ℕ} (hn : n ≠ 0) : a ^ n ∈ sUnits S ↔ a ∈ sUnits S :=
  forall₂_congr fun v _ ↦ by simp [Place.ord_pow, hn]

/-- For `n ≠ 0`, the `S`-units that are `n`-th powers in `Fˣ` are the `n`-th powers of the `S`-units. -/
theorem range_powMonoidHom_inf_sUnits (S : Finset (Place k F)) {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom n : Fˣ →* Fˣ).range ⊓ sUnits S = (sUnits S).map (powMonoidHom n) := by
  ext a
  constructor
  · rintro ⟨⟨b, rfl⟩, ha⟩
    exact ⟨b, (pow_mem_sUnits_iff hn).1 ha, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, (pow_mem_sUnits_iff hn).2 hb⟩

/-- Let `A`, `B` and `E ≤ B` be subgroups of a commutative group `G` with `G = A B`. Then the index of `A E` in `G`,
times the index of `A ∩ E` in `A ∩ B`, is the index of `E` in `B`. An infinite index has the value zero. -/
private theorem index_sup_mul_relIndex_inf {G : Type*} [CommGroup G] {A B E : Subgroup G} (h : A ⊔ B = ⊤)
    (hE : E ≤ B) : (A ⊔ E).index * E.relIndex (A ⊓ B) = E.relIndex B := by
  have h₁ : (A ⊔ E).relIndex B = (A ⊔ E).index := by
    rw [← Subgroup.relIndex_sup_right, ← Subgroup.relIndex_top_right,
      eq_top_iff.2 (h.ge.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))]
  have h₂ : E.relIndex ((E ⊔ A) ⊓ B) = E.relIndex (A ⊓ B) := by
    rw [sup_inf_assoc_of_le A hE, Subgroup.relIndex_sup_left]
  rw [← h₁, ← h₂, mul_comm, sup_comm, Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.2 le_sup_right]

variable [IsGlobalFunctionField k F]

namespace Idele

/-- The elements of `Fˣ` in `box S E` are the `S`-units that lie in `E v` for all `v ∈ S`. -/
theorem rational_mem_box_iff {S : Finset (Place k F)} {E : ∀ v : Place k F, Subgroup v.Completionˣ} {a : Fˣ} :
    rational k a ∈ box S E ↔
      (∀ v ∈ S, Units.map (algebraMap F v.Completion : F →* v.Completion) a ∈ E v) ∧ a ∈ sUnits S := by
  simp only [mem_box_iff, mem_sUnits_iff, ord_toLocal_rational]
  simp only [toLocal_rational]

variable (k F) in
/-- Every finite set of places lies in a finite nonempty set `S` such that every idele is the product of an element of
`Fˣ` and an idele that is a unit outside `S`: the places of `S` generate the group of divisor classes. -/
theorem exists_finset_rational_sup_box_eq_top (T : Finset (Place k F)) : ∃ S : Finset (Place k F),
    T ⊆ S ∧ S.Nonempty ∧ (rational k : Fˣ →* Idele k F).range ⊔ box S (fun _ ↦ ⊤) = ⊤ := by
  classical
  have hF := IsGlobalFunctionField.isFunctionField k F
  have : Finite k := IsGlobalFunctionField.finite F
  -- the divisor classes modulo the class of one place `P` are the classes of finitely many divisors `D c`
  obtain ⟨P⟩ := Place.nonempty hF
  have : Finite (Divisor.SClassGroup hF {P}) := Divisor.finite_sClassGroup hF (Set.singleton_nonempty P)
  have := Fintype.ofFinite (Divisor.SClassGroup hF {P})
  choose D hD using (Divisor.SClassGroup.mk_surjective hF {P}).comp (Place.orderSystem hF).divisorClass_surjective
  let S := T ∪ insert P (Finset.univ.biUnion fun c ↦ (D c).support)
  refine ⟨S, Finset.subset_union_left, ⟨P, by simp [S]⟩, eq_top_iff.2 fun x _ ↦ ?_⟩
  -- so the divisor `E` of `x` is the sum of some `D c`, a multiple of `P` and a principal divisor
  let E := IdeleGroup.divisor (equivIdeleGroup k F x)
  let c := Divisor.SClassGroup.mk hF {P} ((Place.orderSystem hF).divisorClass E)
  have h : (Place.orderSystem hF).divisorClass (E - D c) ∈ AddSubgroup.closure
      ((fun Q ↦ (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint Q)) '' {P}) := by
    rw [← Divisor.SClassGroup.mk_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
    exact (hD c).symm
  rw [Set.image_singleton, AddSubgroup.mem_closure_singleton] at h
  obtain ⟨n, hn⟩ := h
  rw [← map_zsmul, ← sub_eq_zero, ← map_sub, Divisor.divisorClass_eq_zero_iff hF] at hn
  obtain ⟨a, ha⟩ := hn
  suffices h : rational k a * x ∈ box S fun _ ↦ ⊤ by
    simpa using Subgroup.mul_mem_sup (show rational k a⁻¹ ∈ (rational k : Fˣ →* Idele k F).range from ⟨_, rfl⟩) h
  refine ⟨fun _ _ ↦ trivial, fun v hv ↦ ?_⟩
  simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists,
    WeilDivisor.mem_support_iff, not_not] at hv
  have h := congrArg (WeilDivisor.coeff · v) ha
  simp only [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, E, IdeleGroup.coeff_divisor,
    WeilDivisor.coeff_ofPoint_of_ne hv.2.1, hv.2.2 c, equivIdeleGroup_apply] at h
  rw [map_mul, Units.val_mul, Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _), ord_toLocal_rational, h]
  ring

/-- The index of `box S E` in the group of the ideles that are units outside `S`. -/
private theorem relIndex_box_top (S : Finset (Place k F)) (E : ∀ v : Place k F, Subgroup v.Completionˣ) :
    (box S E).relIndex (box S fun _ ↦ ⊤) = ∏ v ∈ S, (E v).index := by
  classical
  -- the projection to the components at the places of `S`
  let f : Idele k F →* ∀ v : S, v.1.Completionˣ := .pi fun v ↦ (toLocal v.1 : Idele k F →* v.1.Completionˣ)
  have hf : (box S fun _ ↦ ⊤).map f = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ⟨∏ v, ofLocal v.1 (y v), ⟨fun _ _ ↦ trivial, fun v hv ↦ ?_⟩, funext fun v ↦ ?_⟩
    · rw [map_prod, Finset.prod_eq_one fun u _ ↦ toLocal_ofLocal_of_ne (ne_of_mem_of_not_mem u.2 hv).symm _]
      exact v.completionPlace.ord_one
    · change toLocal v.1 (∏ u, ofLocal u.1 (y u)) = y v
      rw [map_prod, Finset.prod_eq_single v (fun u _ hu ↦ toLocal_ofLocal_of_ne (Subtype.coe_ne_coe.2 hu.symm) _)
        (by simp), toLocal_ofLocal_same]
  have h : box S E = (Subgroup.pi Set.univ fun v : S ↦ E v).comap f ⊓ box S fun _ ↦ ⊤ := by
    ext x
    simp [mem_box_iff, Subgroup.mem_pi, f]
  rw [h, Subgroup.inf_relIndex_right, Subgroup.relIndex_comap, hf, Subgroup.relIndex_top_right,
    subgroup_index_pi_univ, Finset.prod_coe_sort S fun v ↦ (E v).index]

/-- **The index formula**: if every idele is the product of an element of `Fˣ` and an idele that is a unit outside `S`,
then the index of `Fˣ * box S E` in the ideles, times the index of the `S`-units that lie in `E v` for all `v ∈ S` in
the group of all `S`-units, is the product of the indices of the groups `E v` in `F_vˣ`. -/
theorem index_rational_sup_box_mul {S : Finset (Place k F)}
    (hS : (rational k : Fˣ →* Idele k F).range ⊔ box S (fun _ ↦ ⊤) = ⊤)
    (E : ∀ v : Place k F, Subgroup v.Completionˣ) :
    ((rational k : Fˣ →* Idele k F).range ⊔ box S E).index *
      (⨅ v ∈ S, (E v).comap (Units.map (algebraMap F v.Completion : F →* v.Completion))).relIndex (sUnits S) =
        ∏ v ∈ S, (E v).index := by
  have hE : box S E ≤ box S fun _ ↦ ⊤ := fun x hx ↦ ⟨fun _ _ ↦ trivial, hx.2⟩
  -- the elements of `Fˣ` that are units outside `S` are the `S`-units
  have h₁ : (rational k : Fˣ →* Idele k F).range ⊓ box S (fun _ ↦ ⊤) = (sUnits S).map (rational k) := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, (rational_mem_box_iff.1 ha).2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, rational_mem_box_iff.2 ⟨fun _ _ ↦ trivial, ha⟩⟩
  have h₂ : (box S E).comap (rational k) =
      (⨅ v ∈ S, (E v).comap (Units.map (algebraMap F v.Completion : F →* v.Completion))) ⊓ sUnits S := by
    ext a
    simp [rational_mem_box_iff, Subgroup.mem_iInf]
  rw [← relIndex_box_top, ← index_sup_mul_relIndex_inf hS hE, h₁, ← Subgroup.relIndex_comap, h₂,
    Subgroup.inf_relIndex_right]

end Idele

/-! ### The group of `S`-units -/

/-- The `S`-units are the units of the ring of the functions that have no poles outside `S`. -/
noncomputable def unitsHolomorphyRingEquivSUnits (S : Finset (Place k F)) :
    (holomorphyRing (S : Set (Place k F))ᶜ)ˣ ≃* sUnits S :=
  (MonoidHom.ofInjective (Units.map_injective
    (f := ((holomorphyRing (S : Set (Place k F))ᶜ).val : holomorphyRing (S : Set (Place k F))ᶜ →* F))
      Subtype.val_injective)).trans <|
    .subgroupCongr <| Subgroup.ext fun _ ↦ by exact mem_range_unitsMap_holomorphyRing_iff

/-- The group of `S`-units is finitely generated. -/
theorem fg_sUnits (S : Finset (Place k F)) : Group.FG (sUnits S) :=
  have : Finite k := IsGlobalFunctionField.finite F
  have := Group.fg_iff_monoid_fg.2 <|
    fg_units_holomorphyRing_compl (IsGlobalFunctionField.isFunctionField k F) S.finite_toSet
  Group.fg_of_surjective (f := (unitsHolomorphyRingEquivSUnits S).toMonoidHom)
    (unitsHolomorphyRingEquivSUnits S).surjective

/-- **Dirichlet's theorem on `S`-units**: the rank of the group of `S`-units is `|S| - 1`. -/
theorem finrank_sUnits (S : Finset (Place k F)) : Module.finrank ℤ (Additive (sUnits S)) = S.card - 1 := by
  have : Finite k := IsGlobalFunctionField.finite F
  rw [← (MulEquiv.toAdditive (unitsHolomorphyRingEquivSUnits S)).toIntLinearEquiv.finrank_eq,
    finrank_units_holomorphyRing_compl (IsGlobalFunctionField.isFunctionField k F), Set.ncard_coe_finset]

/-- The index of the `n`-th powers in the group of `S`-units. The factor `n ^ (|S| - 1)` comes from the rank, and the
other factor from the `n`-th roots of unity, which are `S`-units. -/
theorem relIndex_map_powMonoidHom_sUnits (S : Finset (Place k F)) {n : ℕ} (hn : n ≠ 0) :
    ((sUnits S).map (powMonoidHom n)).relIndex (sUnits S) = n ^ (S.card - 1) * Nat.card (rootsOfUnity n F) := by
  have := fg_sUnits S
  have h : rootsOfUnity n F ≤ sUnits S := fun ζ hζ v _ ↦ by
    have := congrArg (fun a : Fˣ ↦ v.ord (a : F)) ((mem_rootsOfUnity n ζ).1 hζ)
    simpa [Place.ord_pow, hn] using this
  have h' : (powMonoidHom n : Fˣ →* Fˣ).ker = rootsOfUnity n F := rfl
  rw [Subgroup.relIndex, Subgroup.subgroupOf_map_powMonoidHom_eq_range, Subgroup.index_range_powMonoidHom_of_fg,
    finrank_sUnits, ← Subgroup.subgroupOf_ker_powMonoidHom, h',
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

/-- If `n` divides `q - 1`, then every field that contains a field with `q` elements has `n` different `n`-th roots of
unity. -/
theorem natCard_rootsOfUnity_of_dvd {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {n : ℕ}
    (hn : n ∣ Nat.card k - 1) : Nat.card (rootsOfUnity n K) = n := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_natCard_sub_one hn
  have : NeZero n := ⟨ne_zero_of_dvd_ne_zero (Nat.card_units k ▸ Nat.card_pos.ne') hn⟩
  exact (hζ.map_of_injective (algebraMap k K).injective).card_rootsOfUnity

/-- If `n` divides `|k| - 1`, then the `n`-th powers in the group of `S`-units have the index `n ^ |S|`: the rank of
this group is `|S| - 1`, and it contains `n` different `n`-th roots of unity. -/
theorem relIndex_map_powMonoidHom_sUnits_of_dvd {S : Finset (Place k F)} (hS : S.Nonempty) {n : ℕ}
    (hn : n ∣ Nat.card k - 1) : ((sUnits S).map (powMonoidHom n)).relIndex (sUnits S) = n ^ S.card := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hn₀ : n ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.card_units k ▸ Nat.card_pos.ne') hn
  rw [relIndex_map_powMonoidHom_sUnits S hn₀, natCard_rootsOfUnity_of_dvd hn, pow_sub_one_mul hS.card_ne_zero]

/-- The `p`-th powers in the group of `S`-units have the index `p ^ (|S| - 1)`, where `p` is the characteristic. -/
theorem relIndex_map_powMonoidHom_sUnits_of_charP (S : Finset (Place k F)) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ((sUnits S).map (powMonoidHom p)).relIndex (sUnits S) = p ^ (S.card - 1) := by
  -- there is only one `p`-th root of unity
  have h : rootsOfUnity p F = ⊥ := by
    ext ζ
    simpa using mem_rootsOfUnity_prime_pow_mul_iff (p := p) (k := 1) (m := 1) (ζ := ζ)
  rw [relIndex_map_powMonoidHom_sUnits S (Fact.out : p.Prime).ne_zero, h, Subgroup.card_bot, mul_one]

end Functoriality
