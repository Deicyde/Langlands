/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.Operators
public import Mathlib.GroupTheory.OrderOfElement
import Functoriality.WeilRepresentation.IntegerRing
import Functoriality.WeilRepresentation.LocalTopology
import Functoriality.WeilRepresentation.NormCharacter
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.PontryaginDual.Profinite
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import TauCeti.Topology.Separation.TypeTags

/-!
# Existence of the characters of a Weil representation

The Weil representation of the quasi-split unitary group depends on a nontrivial continuous additive character `ψ` of
`K` and on a continuous unitary character `Υ` of `Lˣ` whose restriction to `Kˣ` is the quadratic character `η` of `L/K`.
This file proves that there are such characters (`WeilDatum.instNonempty`), and that for every `ψ` the character `Υ` can
be chosen of finite order (`WeilDatum.exists_ψ_eq_and_isOfFinOrder`).

The character `ψ` exists because the continuous characters of a Hausdorff nonarchimedean abelian group separate its
elements. For the character `Υ` there are two cases. If `L` is not a field, then `η` is trivial, and the trivial
character is an example.

If `L` is a field, then the proof has two steps. The character `η` is trivial on the intersection of `Kˣ` with some open
subgroup `V` of `Lˣ`. The circle is a divisible group, so `η` extends to a character of `Lˣ` that is trivial on `V`.
Every extension `Υ` of `η` with open kernel has finite order: the elements of norm one form a compact group, so some
power `Υ ^ n` with `n > 0` is trivial on it. Now `x / bar x` has norm one, and `Υ(x)² = Υ(x / bar x) η(Nm x)`, which is
`Υ(x / bar x)`. Hence `Υ ^ (2 * n) = 1`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 168–173).
-/

@[expose] public section

open TauCeti Topology ValuativeRel

namespace Functoriality

/-- A nonarchimedean local field has a nontrivial continuous additive character with values in the circle. -/
theorem exists_continuous_addChar_ne_one (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ∃ ψ : AddChar K Circle, Continuous ψ ∧ ψ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one_of_nonarchimedean (x := Multiplicative.ofAdd (1 : K)) (by simp)
  refine ⟨⟨fun x ↦ χ (.ofAdd x), by simp, fun x y ↦ by simp⟩, χ.continuous_toFun.comp continuous_ofAdd, fun h ↦ hχ ?_⟩
  exact DFunLike.congr_fun h 1

variable (K : Type) (L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L] [IsModuleTopology K L]

/-- The group of the signs `1` and `-1` embeds in the circle. -/
private theorem exists_monoidHom_circle_coe_eq : ∃ s : ℤˣ →* Circle, ∀ u : ℤˣ, (s u : ℂ) = (u : ℤ) := by
  refine ⟨⟨⟨fun u ↦ if u = 1 then 1 else -1, ite_eq_left rfl⟩, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;> simp
  · obtain rfl | rfl := Int.units_eq_one_or u <;> simp

/-- Every open subgroup of `Kˣ` contains the intersection of `Kˣ` with an open subgroup of `Lˣ`. -/
private theorem exists_isOpen_comap_le {U : Subgroup Kˣ} (hU : IsOpen (U : Set Kˣ)) :
    ∃ V : Subgroup Lˣ, IsOpen (V : Set Lˣ) ∧ V.comap (Units.map (algebraMap K L : K →* L)) ≤ U := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.nonarchimedeanGroup_units K L
  -- the projection `toBase` is a continuous left inverse of the embedding of `K`
  have h : IsEmbedding (algebraMap K L : K →* L) :=
    .of_leftInverse (IsQuadraticEtale.toBase_algebraMap K) (IsQuadraticEtale.continuous_toBase K L)
      (continuous_algebraMap K L)
  have h1 := hU.mem_nhds U.one_mem
  rw [h.units_map.isInducing.nhds_eq_comap, Filter.mem_comap, map_one] at h1
  obtain ⟨t, ht, htU⟩ := h1
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean t ht
  exact ⟨V, V.isOpen, fun a ha ↦ htU (hV ha)⟩

/-- Every unitary character of `Kˣ` with open kernel extends to a unitary character of `Lˣ` with open kernel. -/
private theorem exists_comp_eq_and_isOpen_ker {χ : Kˣ →* Circle} (hχ : IsOpen (χ.ker : Set Kˣ)) :
    ∃ Υ : Lˣ →* Circle, Υ.comp (Units.map (algebraMap K L : K →* L)) = χ ∧ IsOpen (Υ.ker : Set Lˣ) := by
  have := IsQuadraticEtale.isTopologicalRing K L
  obtain ⟨V, hV, hVχ⟩ := exists_isOpen_comap_le K L hχ
  -- extend `χ` along the map from `Kˣ` to the quotient of `Lˣ` by `V`
  obtain ⟨φ, hφ⟩ := (MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy (G := Lˣ ⧸ V)
    ((QuotientGroup.mk' V).comp (Units.map (algebraMap K L : K →* L))) χ).2
      (by rwa [← MonoidHom.comap_ker, QuotientGroup.ker_mk'])
  refine ⟨φ.comp (QuotientGroup.mk' V), hφ, Subgroup.isOpen_mono (fun x hx ↦ ?_) hV⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx, map_one]

/-- If `L` is a field, then the elements of norm one form a compact subgroup of `Lˣ`. -/
private theorem isCompact_ker_normUnits (hL : IsField L) :
    IsCompact ((Algebra.normUnits K : Lˣ →* Kˣ).ker : Set Lˣ) := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.continuousStar K L
  have := IsQuadraticEtale.t2Space K L
  have hnorm {x : L} : x * star x = 1 ↔ Algebra.norm K x = 1 := by
    rw [← IsQuadraticEtale.algebraMap_norm K, ← map_one (algebraMap K L),
      (IsQuadraticEtale.algebraMap_injective K L).eq_iff]
  -- the solutions of `x * star x = 1` form a closed subset of the ring of integers of `L`, which is compact
  have h : IsCompact {x : L | x * star x = 1} := by
    have hO := Submodule.IsFullLattice.isCompact (E := K) (Subalgebra.toSubmodule (IsQuadraticEtale.integerRing K L))
    refine hO.of_isClosed_subset (isClosed_eq (continuous_id.mul continuous_star) continuous_const) fun x hx ↦ ?_
    refine (IsQuadraticEtale.mem_integerRing_iff_norm_mem_integer hL).2 ?_
    rw [hnorm.1 hx]
    exact one_mem _
  -- the inverse of such an element is its conjugate, which depends continuously on it
  have := isCompact_iff_compactSpace.1 h
  let f : {x : L | x * star x = 1} → Lˣ := fun x ↦ ⟨x, star x, x.2, (mul_comm _ _).trans x.2⟩
  have hf : Continuous f :=
    Units.continuous_iff.2 ⟨continuous_subtypeVal, continuous_star.comp continuous_subtypeVal⟩
  convert isCompact_range hf
  ext u
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, Algebra.coe_normUnits, Units.val_one, ← hnorm]
  exact ⟨fun hu ↦ ⟨⟨u, hu⟩, Units.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

include K in
/-- If `L` is a field, then every unitary character of `Lˣ` with open kernel that is trivial on the norms `x * star x`
has finite order. -/
private theorem isOfFinOrder_of_forall_apply_mul_star_eq_one (hL : IsField L) {Υ : Lˣ →* Circle}
    (hΥ : IsOpen (Υ.ker : Set Lˣ)) (h : ∀ x, Υ (x * star x) = 1) : IsOfFinOrder Υ := by
  have := IsQuadraticEtale.isTopologicalRing K L
  -- the kernel of `Υ` has finite index in the compact group `U` of the elements of norm one
  let U : Subgroup Lˣ := (Algebra.normUnits K : Lˣ →* Kˣ).ker
  have : CompactSpace U := isCompact_iff_compactSpace.1 (isCompact_ker_normUnits K L hL)
  have : Finite (U ⧸ Υ.ker.subgroupOf U) := Subgroup.quotient_finite_of_isOpen _ (U.subgroupOf_isOpen _ hΥ)
  have hn : 0 < (Υ.ker.subgroupOf U).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine Υ.isOfFinOrder_iff_exists_pow_apply_eq_one.2 ⟨2 * (Υ.ker.subgroupOf U).index, by positivity, fun x ↦ ?_⟩
  -- `x ^ 2` is the product of the element `x / star x` of `U` and the norm of `x`
  have h1 : x * (star x)⁻¹ ∈ U := by
    have h2 : Algebra.normUnits K (star x) = Algebra.normUnits K x := Units.ext (by simp)
    rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]
  have h2 : x ^ 2 = x * (star x)⁻¹ * (x * star x) := by rw [mul_mul_mul_comm, inv_mul_cancel, mul_one, sq]
  rw [pow_mul, ← map_pow, h2, map_mul, h, mul_one, ← map_pow]
  exact (Υ.ker.subgroupOf U).pow_index_mem ⟨_, h1⟩

/-- **Extensions of the quadratic character.** There is a continuous unitary character `Υ` of `Lˣ` of finite order whose
restriction to `Kˣ` is the quadratic character `η` of `L/K`. -/
theorem IsQuadraticEtale.exists_isOfFinOrder_and_eq_normCharacter :
    ∃ Υ : Lˣ →ₜ* Circle, IsOfFinOrder Υ ∧
      ∀ a : Kˣ, (Υ (Units.map (algebraMap K L) a) : ℂ) = ((normCharacter K L a : ℤˣ) : ℤ) := by
  by_cases hL : IsField L
  · have := isTopologicalRing K L
    -- the character `η` with values in the circle has an open kernel
    obtain ⟨s, hs⟩ := exists_monoidHom_circle_coe_eq
    have hker : IsOpen ((s.comp (normCharacter K L)).ker : Set Kˣ) := by
      refine Subgroup.isOpen_mono (H₁ := (normCharacter K L).ker) (fun a ha ↦ ?_)
        ((isOpen_discrete {1}).preimage (continuous_normCharacter K L))
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.1 ha, map_one]
    -- hence it extends to a character `Υ` with open kernel, which is trivial on the norms from `L`
    obtain ⟨Υ, hΥ, hΥo⟩ := exists_comp_eq_and_isOpen_ker K L hker
    have hη (a : Kˣ) : Υ (Units.map (algebraMap K L : K →* L) a) = s (normCharacter K L a) := DFunLike.congr_fun hΥ a
    have hfin : IsOfFinOrder Υ := isOfFinOrder_of_forall_apply_mul_star_eq_one K L hL hΥo fun x ↦ by
      have h : x * star x = Units.map (algebraMap K L : K →* L) (Algebra.normUnits K x) := by
        ext
        simp [algebraMap_norm]
      rw [h, hη, normCharacter_normUnits, map_one]
    exact ⟨⟨Υ, Υ.continuous_of_isOpen_ker hΥo⟩, (ContinuousMonoidHom.isOfFinOrder_coe _).1 hfin,
      fun a ↦ (congrArg _ (hη a)).trans (hs _)⟩
  · exact ⟨1, .one, fun a ↦ by simp [normCharacter_eq_one_of_not_isField K L hL]⟩

variable {K} in
/-- For every nontrivial continuous additive character `ψ` of `K` there are data `(ψ, Υ)` for a Weil representation in
which `Υ` has finite order. -/
theorem WeilDatum.exists_ψ_eq_and_isOfFinOrder {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ W : WeilDatum K L, W.ψ = ψ ∧ IsOfFinOrder W.Υ := by
  obtain ⟨Υ, hΥ, h⟩ := IsQuadraticEtale.exists_isOfFinOrder_and_eq_normCharacter K L
  exact ⟨⟨ψ, hψ, h1, Υ, h⟩, rfl, hΥ⟩

/-- There are characters `ψ` and `Υ` as in the definition of `WeilDatum`. -/
instance WeilDatum.instNonempty : Nonempty (WeilDatum K L) := by
  obtain ⟨ψ, hψ, h1⟩ := exists_continuous_addChar_ne_one K
  obtain ⟨W, -⟩ := WeilDatum.exists_ψ_eq_and_isOfFinOrder L hψ h1
  exact ⟨W⟩

end Functoriality
