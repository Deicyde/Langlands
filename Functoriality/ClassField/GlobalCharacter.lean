/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
import Functoriality.ClassField.Existence
import Functoriality.FunctionField.IdeleTopology
import Functoriality.Ramification
import Functoriality.Weil.Abelianization
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# Characters of the Weil group with given local components

Let `F` be a global function field with the field of constants `k`. Let `S` be a finite set of places, and for every
`v ∈ S` let `χ_v` be a continuous character of `F_vˣ`. This file constructs continuous characters `c` of the Weil group
of `F` whose components `ideleCharacterAt v c` at the places `v ∈ S` are given by the characters `χ_v`. It uses the
existence theorem of class field theory (`exists_ideleCharacter_eq`). For the restrictions to the Weil groups and to the
inertia groups of the fields `F_v` see `Functoriality/ClassField/InertiaCharacter.lean`.

* `exists_ideleCharacterAt_eq_of_prod_eq_one`, `exists_isOfFinOrder_ideleCharacterAt_eq_of_prod_eq_one`: let the product
  of the characters `χ_v` be trivial on `kˣ`. Then some `c` is trivial on inertia at all places outside `S`, and its
  component at every `v ∈ S` agrees with `χ_v` on the units of the ring of integers. The component at one place `u ∈ S`
  can be equal to `χ_u`, or `c` can have finite order. The condition on `kˣ` is necessary
  (`prod_ideleCharacterAt_constant_eq_one`).
* `exists_ideleCharacterAt_eq`, `exists_isOfFinOrder_ideleCharacterAt_eq`: the same without the condition on `kˣ`. Then
  `c` can be ramified at one more place `u ∉ S`, but only tamely: its component is trivial on the principal units. The
  place `u` is arbitrary. There is always such a place, because there are infinitely many places. This is an instance.
* `surjective_ideleCharacterAt`: every continuous character of `F_vˣ` is the component at `v` of some `c`.
* `injective_weilArtinMap_completion`: so the local Artin map of `F_v` is injective. It is an isomorphism of topological
  groups from `F_vˣ` to the abelianized Weil group of `F_v` (`completionWeilArtinEquiv`).

*Proof.* Let `u` be a place, and let `U` be the group of ideles whose components at all other places are units of the
rings of integers. It is open, and `U ∩ Fˣ = kˣ` by the product formula. So a character of the ideles that is trivial on
`kˣ` agrees on `U` with a character that is trivial on `Fˣ`, because the group `ℂˣ` is divisible
(`exists_ideleCharacter_eq_of_forall_ord_eq_zero`). This gives the characters `c` if the product of the characters `χ_v`
is trivial on `kˣ`. In general we add a character at one more place: the only constant that is a principal unit is `1`,
so every character of `kˣ` extends to a continuous character of `F_uˣ` that is trivial on the principal units. For
characters of finite order we change `c` by a power of the degree, which is trivial on inertia at all places
(`WeilGroup.exists_isOfFinOrder_forall_apply_eq`).
-/

@[expose] public section

open TauCeti ClassFieldTheory
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### Extension from the ideles that are units outside one place -/

/-- Let `ψ` be a continuous character of the ideles that is trivial on the constants `kˣ`, and let `u` be a place. Then
some continuous character `c` of the Weil group has the following property: `ideleCharacter c` agrees with `ψ` on all
ideles whose components at the places `v ≠ u` are units of the rings of integers. -/
theorem exists_ideleCharacter_eq_of_forall_ord_eq_zero {ψ : Idele k F →ₜ* ℂˣ}
    (hψ : ∀ a : kˣ, ψ (Idele.rational k (Units.map (algebraMap k F : k →* F) a)) = 1) (u : Place k F) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, ∀ x : Idele k F,
      (∀ v ≠ u, v.completionPlace.ord (Idele.toLocal v x : v.Completion) = 0) → ideleCharacter c x = ψ x := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  -- the group `U` of these ideles is open
  let U : Subgroup (Idele k F) := Idele.box {u} fun _ ↦ ⊤
  have hUo : IsOpen (U : Set (Idele k F)) := Idele.isOpen_box fun _ _ ↦ isOpen_univ
  have hU {x : Idele k F} : x ∈ U ↔ ∀ v ≠ u, v.completionPlace.ord (Idele.toLocal v x : v.Completion) = 0 := by
    simp [U, Idele.mem_box_iff]
  -- an element of `Fˣ` that lies in `U` is a constant, by the product formula
  have h : (Idele.rational k : Fˣ →* Idele k F).range ⊓ U ≤ (ψ : Idele k F →* ℂˣ).ker := by
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    have ha' (v : Place k F) (hv : v ≠ u) : v.ord (a : F) = 0 := Idele.ord_toLocal_rational v a ▸ hU.1 ha v hv
    have ha₀ : Idele.rational k a ∈ Idele.unitIdeles k F := Idele.mem_unitIdeles_iff.2 fun v ↦ by
      rw [Idele.ord_toLocal_rational]
      obtain rfl | hv := eq_or_ne v u
      exacts [Place.ord_eq_zero_of_forall_ne_ord_eq_zero hF ha', ha' v hv]
    obtain ⟨b, rfl⟩ := Idele.rational_mem_unitIdeles_iff.1 ha₀
    exact hψ b
  -- so some character `θ` is trivial on `Fˣ` and agrees with `ψ` on `U`
  obtain ⟨θ, hθ, hθU⟩ := (ψ : Idele k F →* ℂˣ).exists_le_ker_and_eqOn_of_inf_le_ker h
  have hθc : Continuous θ := θ.continuous_of_isOpen_ker <| Subgroup.isOpen_mono (H₁ := (ψ : Idele k F →* ℂˣ).ker ⊓ U)
    (fun x hx ↦ (hθU hx.2).trans hx.1) ((ψ.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)).inter hUo)
  obtain ⟨c, hc⟩ := exists_ideleCharacter_eq (χ := ⟨θ, hθc⟩) fun a ↦ hθ ⟨a, rfl⟩
  exact ⟨c, fun x hx ↦ hc ▸ hθU (hU.2 hx)⟩

/-! ### Given local components -/

/-- The component at `v` of the idele of a constant. -/
private theorem toLocal_rational_constant (v : Place k F) (a : kˣ) :
    Idele.toLocal v (Idele.rational k (Units.map (algebraMap k F : k →* F) a)) =
      Units.map (algebraMap k v.Completion : k →* v.Completion) a :=
  Units.ext <| by simp [Idele.toLocal_rational, ← IsScalarTower.algebraMap_apply k F v.Completion]

/-- **The condition on the constants**: if a character `c` of the Weil group is trivial on inertia at all places outside
a finite set `S`, then the product of its components at the places of `S` is trivial on `kˣ`. -/
theorem prod_ideleCharacterAt_constant_eq_one {S : Finset (Place k F)} {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v ∉ S, ∀ w, IsInertiaElement v w → c w = 1) (a : kˣ) :
    ∏ v ∈ S, ideleCharacterAt v c (Units.map (algebraMap k v.Completion : k →* v.Completion) a) = 1 := by
  have h := ideleCharacter_rational c (Units.map (algebraMap k F : k →* F) a)
  simp only [ideleCharacter_apply, toLocal_rational_constant] at h
  rwa [finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_] at h
  by_contra hvS
  exact hv (forall_ideleCharacterAt_eq_one_iff.2 (hc v hvS) _ (v.completionPlace.ord_algebraMap _))

/-- **Characters of the Weil group with given local components**. Let `χ_v`, for `v` in a finite set `S` of places, be
continuous characters of `F_vˣ` whose product is trivial on the constants `kˣ`, and let `u ∈ S`. Then there is a
continuous character `c` of the Weil group such that
* the component of `c` at `u` is `χ_u`,
* the component of `c` at every `v ∈ S` agrees with `χ_v` on the units of the ring of integers,
* `c` is trivial on inertia at all places outside `S`. -/
theorem exists_ideleCharacterAt_eq_of_prod_eq_one {S : Finset (Place k F)}
    {χ : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ}
    (hχ : ∀ a : kˣ, ∏ v ∈ S, χ v (Units.map (algebraMap k v.Completion : k →* v.Completion) a) = 1)
    {u : Place k F} (hu : u ∈ S) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, ideleCharacterAt u c = χ u ∧
      (∀ v ∈ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
        ideleCharacterAt v c x = χ v x) ∧
      ∀ v ∉ S, ∀ w, IsInertiaElement v w → c w = 1 := by
  classical
  -- the product of the characters as a character of the ideles
  let ψ : Idele k F →ₜ* ℂˣ := ∏ v ∈ S, (χ v).comp (Idele.toLocal v)
  have hψ (x : Idele k F) : ψ x = ∏ v ∈ S, χ v (Idele.toLocal v x) := by simp [ψ]
  obtain ⟨c, hc⟩ := exists_ideleCharacter_eq_of_forall_ord_eq_zero (ψ := ψ)
    (fun a ↦ by simp only [hψ, toLocal_rational_constant, hχ]) u
  have key {v : Place k F} {x : v.Completionˣ} (hx : v ≠ u → v.completionPlace.ord (x : v.Completion) = 0) :
      ideleCharacterAt v c x = ψ (Idele.ofLocal v x) := by
    rw [← ideleCharacter_ofLocal]
    refine hc _ fun v' hv' ↦ ?_
    obtain rfl | h := eq_or_ne v' v
    · rw [Idele.toLocal_ofLocal_same, hx hv']
    · rw [Idele.toLocal_ofLocal_of_ne h, Units.val_one, Place.ord_one]
  have hS {v : Place k F} (hv : v ∈ S) (x : v.Completionˣ) : ψ (Idele.ofLocal v x) = χ v x := by
    rw [hψ, Finset.prod_eq_single_of_mem v hv fun v' _ h ↦ by rw [Idele.toLocal_ofLocal_of_ne h, map_one],
      Idele.toLocal_ofLocal_same]
  refine ⟨c, ContinuousMonoidHom.ext fun x ↦ (key fun h ↦ (h rfl).elim).trans (hS hu x),
    fun v hv x hx ↦ (key fun _ ↦ hx).trans (hS hv x), fun v hv ↦ forall_ideleCharacterAt_eq_one_iff.1 fun x hx ↦ ?_⟩
  rw [key fun _ ↦ hx, hψ]
  exact Finset.prod_eq_one fun v' hv' ↦ by
    rw [Idele.toLocal_ofLocal_of_ne (ne_of_mem_of_not_mem hv' hv), map_one]

/-- If two characters of the Weil group agree on the elements of degree zero, then their components agree on the units
of the rings of integers. -/
private theorem ideleCharacterAt_eq_of_forall_apply_eq {c c' : WeilGroup k F →ₜ* ℂˣ}
    (h : ∀ w, WeilGroup.degree k F w = 1 → c' w = c w) {v : Place k F} {x : v.Completionˣ}
    (hx : v.completionPlace.ord (x : v.Completion) = 0) : ideleCharacterAt v c' x = ideleCharacterAt v c x := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  rw [ideleCharacterAt_apply c' IsAlgClosed.lift hw, ideleCharacterAt_apply c IsAlgClosed.lift hw, h _ ?_]
  rw [degree_weilRestriction_of_mk_eq_weilArtinMap _ hw, hx, zero_mul, ofAdd_zero]

/-- **Characters of finite order with given local components**. Let `χ_v`, for `v` in a finite set `S` of places, be
continuous characters of `F_vˣ` whose product is trivial on the constants `kˣ`. Then there is a continuous character `c`
of the Weil group of finite order such that
* the component of `c` at every `v ∈ S` agrees with `χ_v` on the units of the ring of integers,
* `c` is trivial on inertia at all places outside `S`. -/
theorem exists_isOfFinOrder_ideleCharacterAt_eq_of_prod_eq_one {S : Finset (Place k F)}
    {χ : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ}
    (hχ : ∀ a : kˣ, ∏ v ∈ S, χ v (Units.map (algebraMap k v.Completion : k →* v.Completion) a) = 1) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ v ∈ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
        ideleCharacterAt v c x = χ v x) ∧
      ∀ v ∉ S, ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain rfl | ⟨u, hu⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, .one, by simp, fun _ _ _ _ ↦ rfl⟩
  · obtain ⟨c, -, hS, hc⟩ := exists_ideleCharacterAt_eq_of_prod_eq_one hχ hu
    obtain ⟨c', hc', h⟩ := WeilGroup.exists_isOfFinOrder_forall_apply_eq c
    exact ⟨c', hc', fun v hv x hx ↦ (ideleCharacterAt_eq_of_forall_apply_eq h hx).trans (hS v hv x hx),
      fun v hv w hw ↦ (h w hw.degree_eq_one).trans (hc v hv w hw)⟩

/-! ### One more place -/

/-- A global function field has infinitely many places. -/
instance : Infinite (Place k F) := Place.infinite (IsGlobalFunctionField.isFunctionField k F)

/-- Every character of the constants `kˣ` extends to a continuous character of `F_uˣ` that is trivial on the principal
units. -/
private theorem exists_unitFiltration_one_le_ker (u : Place k F) (φ : kˣ →* ℂˣ) :
    ∃ χ : u.Completionˣ →ₜ* ℂˣ, unitFiltration u.Completion 1 ≤ χ.ker ∧
      ∀ a : kˣ, χ (Units.map (algebraMap k u.Completion : k →* u.Completion) a) = φ a := by
  let j : kˣ →* u.Completionˣ := Units.map (algebraMap k u.Completion : k →* u.Completion)
  have hj : Function.Injective j := Units.map_injective (algebraMap k u.Completion).injective
  obtain ⟨ψ, hψ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy hj φ
  have hψj : unitFiltration u.Completion 1 ⊓ j.range ≤ ψ.ker := by
    rintro _ ⟨hx, a, rfl⟩
    -- a constant `a ≠ 1` is not a principal unit, because the constant `a - 1` has the order zero
    obtain rfl : a = 1 := by
      by_contra ha
      have h₀ : (a : k) - 1 ≠ 0 := sub_ne_zero.2 (Units.val_eq_one.not.2 ha)
      have h₁ : algebraMap k u.Completion (a - 1) ≠ 0 := (map_ne_zero _).2 h₀
      have h := (mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one one_ne_zero
        ((map_ne_one_iff j hj).2 ha)).1 hx
      have h₂ : ((j a : u.Completionˣ) : u.Completion) - 1 = (Units.mk0 _ h₁ : u.Completionˣ) := by simp [j]
      rw [h₂, normalizedValuationWithZero_coe, Place.normalizedValuation_completion, Units.val_mk0,
        Place.ord_algebraMap] at h
      simp at h
    simp
  obtain ⟨θ, hθ, hθU⟩ := ψ.exists_le_ker_and_eqOn_of_inf_le_ker hψj
  exact ⟨⟨θ, θ.continuous_of_isOpen_ker (Subgroup.isOpen_mono hθ (isOpen_unitFiltration 1))⟩, hθ,
    fun a ↦ (hθU ⟨a, rfl⟩).trans (DFunLike.congr_fun hψ a)⟩

/-- A suitable character at one more place `u` makes the product of the given characters trivial on the constants. -/
private theorem exists_prod_cons_eq_one {S : Finset (Place k F)} (χ : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ)
    {u : Place k F} (hu : u ∉ S) :
    ∃ χ' : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ, (∀ v ∈ S, χ' v = χ v) ∧ unitFiltration u.Completion 1 ≤ (χ' u).ker ∧
      ∀ a : kˣ, ∏ v ∈ S.cons u hu, χ' v (Units.map (algebraMap k v.Completion : k →* v.Completion) a) = 1 := by
  classical
  obtain ⟨χu, hχu, h⟩ := exists_unitFiltration_one_le_ker u
    (∏ v ∈ S, (χ v : v.Completionˣ →* ℂˣ).comp (Units.map (algebraMap k v.Completion : k →* v.Completion)))⁻¹
  have hS (v : Place k F) (hv : v ∈ S) : Function.update χ u χu v = χ v :=
    Function.update_of_ne (ne_of_mem_of_not_mem hv hu) _ _
  refine ⟨Function.update χ u χu, hS, by rwa [Function.update_self], fun a ↦ ?_⟩
  have h' : ∏ v ∈ S, Function.update χ u χu v (Units.map (algebraMap k v.Completion : k →* v.Completion) a) =
      ∏ v ∈ S, χ v (Units.map (algebraMap k v.Completion : k →* v.Completion) a) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hS v hv]
  rw [Finset.prod_cons, Function.update_self, h, h']
  simp

/-- If the component of `c` at `u` agrees on the units of the ring of integers with a character that is trivial on the
principal units, then the exponent of its conductor is at most `1`. -/
private theorem characterConductorExp_ideleCharacterAt_le_one {u : Place k F} {c : WeilGroup k F →ₜ* ℂˣ}
    {χ : u.Completionˣ →ₜ* ℂˣ}
    (h : ∀ x : u.Completionˣ, u.completionPlace.ord (x : u.Completion) = 0 → ideleCharacterAt u c x = χ x)
    (hχ : unitFiltration u.Completion 1 ≤ χ.ker) : characterConductorExp u.Completion (ideleCharacterAt u c) ≤ 1 := by
  refine (characterConductorExp_le_iff _ _).2 fun x hx ↦ (h x ?_).trans (hχ hx)
  rw [← ofAdd_eq_one, ← Place.normalizedValuation_completion, ← MonoidHom.mem_ker, ker_normalizedValuation]
  exact unitFiltration_antitone (Nat.zero_le 1) hx

/-- **Characters of the Weil group with given local components**, without a condition on the given characters. Let
`χ_v`, for `v` in a finite set `S` of places, be continuous characters of `F_vˣ`, let `v₀ ∈ S`, and let `u ∉ S` be one
more place. Then there is a continuous character `c` of the Weil group such that
* the component of `c` at `v₀` is `χ_{v₀}`,
* the component of `c` at every `v ∈ S` agrees with `χ_v` on the units of the ring of integers,
* the component of `c` at `u` is trivial on the principal units,
* `c` is trivial on inertia at all other places. -/
theorem exists_ideleCharacterAt_eq {S : Finset (Place k F)} (χ : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ)
    {v₀ u : Place k F} (hv₀ : v₀ ∈ S) (hu : u ∉ S) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, ideleCharacterAt v₀ c = χ v₀ ∧
      (∀ v ∈ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
        ideleCharacterAt v c x = χ v x) ∧
      characterConductorExp u.Completion (ideleCharacterAt u c) ≤ 1 ∧
      ∀ v ∉ S, v ≠ u → ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain ⟨χ', hS, hχu, h⟩ := exists_prod_cons_eq_one χ hu
  obtain ⟨c, h₀, hc, hunr⟩ := exists_ideleCharacterAt_eq_of_prod_eq_one h (Finset.mem_cons_of_mem hv₀)
  exact ⟨c, h₀.trans (hS v₀ hv₀), fun v hv x hx ↦ (hc v (Finset.mem_cons_of_mem hv) x hx).trans (by rw [hS v hv]),
    characterConductorExp_ideleCharacterAt_le_one (hc u (Finset.mem_cons_self u S)) hχu,
    fun v hv hvu ↦ hunr v (by simp [hv, hvu])⟩

/-- **Characters of finite order with given local components**, without a condition on the given characters. Let `χ_v`,
for `v` in a finite set `S` of places, be continuous characters of `F_vˣ`, and let `u ∉ S` be one more place. Then there
is a continuous character `c` of the Weil group of finite order such that
* the component of `c` at every `v ∈ S` agrees with `χ_v` on the units of the ring of integers,
* the component of `c` at `u` is trivial on the principal units,
* `c` is trivial on inertia at all other places. -/
theorem exists_isOfFinOrder_ideleCharacterAt_eq {S : Finset (Place k F)}
    (χ : ∀ v : Place k F, v.Completionˣ →ₜ* ℂˣ) {u : Place k F} (hu : u ∉ S) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ v ∈ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
        ideleCharacterAt v c x = χ v x) ∧
      characterConductorExp u.Completion (ideleCharacterAt u c) ≤ 1 ∧
      ∀ v ∉ S, v ≠ u → ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain ⟨χ', hS, hχu, h⟩ := exists_prod_cons_eq_one χ hu
  obtain ⟨c, hord, hc, hunr⟩ := exists_isOfFinOrder_ideleCharacterAt_eq_of_prod_eq_one h
  exact ⟨c, hord, fun v hv x hx ↦ (hc v (Finset.mem_cons_of_mem hv) x hx).trans (by rw [hS v hv]),
    characterConductorExp_ideleCharacterAt_le_one (hc u (Finset.mem_cons_self u S)) hχu,
    fun v hv hvu ↦ hunr v (by simp [hv, hvu])⟩

/-- **Every continuous character of `F_vˣ` is the component at `v` of a continuous character of the Weil group of
`F`.** -/
theorem surjective_ideleCharacterAt (v : Place k F) : Function.Surjective (ideleCharacterAt v) := by
  classical
  intro χ
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset {v}
  obtain ⟨c, hc, -⟩ := exists_ideleCharacterAt_eq (Function.update (fun _ ↦ 1) v χ) (Finset.mem_singleton_self v) hu
  exact ⟨c, hc.trans (Function.update_self ..)⟩

/-- **The local Artin map of `F_v` is injective**, as a map from `F_vˣ` to the abelianized Weil group of `F_v`. In fact
the characters of `F_vˣ` separate the points, and every character comes from the Weil group. -/
theorem injective_weilArtinMap_completion (v : Place k F) : Function.Injective (weilArtinMap v.Completion) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  by_contra hne
  obtain ⟨χ, -, hχ⟩ := exists_continuousMonoidHom_apply_ne_one (N := (⊥ : Subgroup v.Completionˣ)) (g := x)
    (by simp) (commutator_eq_bot _).le hne
  obtain ⟨c, rfl⟩ := surjective_ideleCharacterAt v χ
  exact hχ (by rw [ideleCharacterAt_apply c IsAlgClosed.lift (w := 1) hx.symm, map_one, map_one, inv_one])

/-- **The reciprocity isomorphism of local class field theory** for the completion `F_v` of a global function field: the
local Artin map `weilArtinMap` is an isomorphism of topological groups from `F_vˣ` to the abelianized Weil group of
`F_v`. It has the arithmetic normalization: a uniformizer goes to an arithmetic Frobenius element. -/
noncomputable def completionWeilArtinEquiv (v : Place k F) :
    v.Completionˣ ≃ₜ* TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion) :=
  .mk' ((Equiv.ofBijective _ ⟨injective_weilArtinMap_completion v, surjective_weilArtinMap v.Completion⟩)
    |>.toHomeomorphOfContinuousOpen (continuous_weilArtinMap v.Completion) (isOpenMap_weilArtinMap v.Completion))
    (map_mul (weilArtinMap v.Completion))

/-- The isomorphism of local class field theory is the local Artin map. -/
@[simp]
theorem completionWeilArtinEquiv_apply (v : Place k F) (x : v.Completionˣ) :
    completionWeilArtinEquiv v x = weilArtinMap v.Completion x := rfl

end Functoriality
