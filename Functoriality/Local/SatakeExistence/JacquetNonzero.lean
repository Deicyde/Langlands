/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.LeadingTerm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# A fixed vector with a nonzero image in coinvariants

Let `M` be the group of points over a local field of a reductive group that is not a torus, `K` a hyperspecial subgroup,
`T` the group of points of the centralizer of a maximal split torus, and `Y` its group of cocharacters. This file
proves, for abstract topological groups with the properties that matter, that a nonzero vector `v` of a smooth
representation of `M` that is fixed by `K` has a nonzero image in the coinvariants of the group `U y` for some
noncentral `y : Y` (`exists_coinvariantsMk_ne_zero`). The properties are the Iwasawa and the Cartan decomposition, the
existence of a `LeadingTerm`, and the behaviour of the groups `U y` under conjugation with the values of cocharacters.

## The proof

Suppose that `v` dies in the coinvariants of `U y` for all noncentral `y`. Let `ξ` be a linear form fixed by `K` with
`ξ v ≠ 0`, and `ω m = ξ (ρ m v)`. By Jacquet's lemma `ω (t (n • y + z)) = 0` for noncentral `y`, large `n`, and all `z`
that are nonnegative on the weights that are positive on `y`. By Gordan's lemma the cocharacters on which the weights
have given signs are a finitely generated monoid. So the support of `ω` is finite modulo `K` and the centre. Hence the
function `h` of the leading term has a maximum on the support of `ω`, at a point `k * t * u`. By the property of the
leading term `u ∈ K` and `ω (t * n) = 0` for all `n ∈ U` outside `K`. So the average of `ω (t * n)` over a large compact
subgroup of `U` is a nonzero multiple of `ω t ≠ 0`. But this average vanishes, because `v` dies in the coinvariants.
-/

@[expose] public section

namespace Functoriality

variable {M : Type*} [Group M] [TopologicalSpace M] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Let every compact subset of `U` lie in a compact subgroup of `U`. Then a vector that dies in the coinvariants of `U`
dies in the coinvariants of some compact subgroup of `U`. -/
private theorem exists_isCompact_mem_coinvariantsKer {U : Subgroup M}
    (hU : ∀ C ⊆ (U : Set M), IsCompact C → ∃ N ≤ U, C ⊆ N ∧ IsCompact (N : Set M)) (ρ : Representation ℂ M V) {v : V}
    (h : v ∈ Representation.Coinvariants.ker (ρ.comp U.subtype)) :
    ∃ N ≤ U, IsCompact (N : Set M) ∧ v ∈ Representation.Coinvariants.ker (ρ.comp N.subtype) := by
  let 𝒩 := {N : Subgroup M // N ≤ U ∧ IsCompact (N : Set M)}
  have hsup : U = ⨆ N : 𝒩, N.1 := le_antisymm (fun u hu ↦ by
    obtain ⟨N, hNU, hN, hc⟩ := hU {u} (Set.singleton_subset_iff.mpr hu) isCompact_singleton
    exact Subgroup.mem_iSup_of_mem (⟨N, hNU, hc⟩ : 𝒩) (hN rfl)) (iSup_le fun N ↦ N.2.1)
  have hdir : Directed (· ≤ ·) fun N : 𝒩 ↦ Representation.Coinvariants.ker (ρ.comp N.1.subtype) := fun N N' ↦ by
    obtain ⟨N₂, hNU, hN, hc⟩ := hU (N.1 ∪ N'.1) (Set.union_subset N.2.1 N'.2.1) (N.2.2.union N'.2.2)
    exact ⟨⟨N₂, hNU, hc⟩,
      Representation.coinvariantsKer_comp_le (ρ.comp N₂.subtype) (Subgroup.inclusion fun _ h ↦ hN (.inl h)),
      Representation.coinvariantsKer_comp_le (ρ.comp N₂.subtype) (Subgroup.inclusion fun _ h ↦ hN (.inr h))⟩
  have : Nonempty 𝒩 := ⟨⊥, bot_le, by simp⟩
  rw [ρ.coinvariantsKer_comp_subtype_eq_iSup hsup, Submodule.mem_iSup_of_directed _ hdir] at h
  obtain ⟨N, hN⟩ := h
  exact ⟨N.1, N.2.1, N.2.2, hN⟩

/-- The average over a compact subgroup `N` kills a vector `v` that dies in the coinvariants of `N`: the translates of
`v` by representatives of the cosets of a subgroup that fixes `v` have the sum zero. -/
private theorem exists_sum_eq_zero [IsTopologicalGroup M] {N : Subgroup M} (hN : IsCompact (N : Set M))
    (ρ : Representation ℂ M V) (hρ : ρ.IsSmooth) {v : V}
    (h : v ∈ Representation.Coinvariants.ker (ρ.comp N.subtype)) :
    ∃ (J : Subgroup N) (_ : Fintype (N ⧸ J)), (∀ n ∈ J, ρ (n : M) v = v) ∧ ∑ q : N ⧸ J, ρ (q.out : N) v = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let J : Subgroup N := Representation.stabilizer (ρ.comp N.subtype) v
  have hJ : IsOpen (J : Set N) := Representation.IsSmooth.isOpen_stabilizer v
  have : Finite (N ⧸ J) := J.quotient_finite_of_isOpen hJ
  let _ : Fintype (N ⧸ J) := Fintype.ofFinite _
  refine ⟨J, inferInstance, fun n hn ↦ Representation.mem_stabilizer.mp hn, ?_⟩
  have h₁ := Representation.relNorm_apply_eq_zero_of_mem_coinvariantsKer (ρ.comp N.subtype)
    (TauCeti.hasUnitProOrder_of_algebra ℂ) hJ le_rfl h
  rwa [Representation.relNorm_apply] at h₁

/-- A nonzero vector `v` that is fixed by `K` has a nonzero image in the coinvariants of `U`, if the matrix coefficients
of `v` against the linear forms fixed by `K` are supported in finitely many double cosets of `K` up to the centre. -/
private theorem eq_zero_of_mem_coinvariantsKer [IsTopologicalGroup M] {K T U : Subgroup M} (L : LeadingTerm K T U)
    (hK : IsCompact (K : Set M)) (hKo : IsOpen (K : Set M)) (hKTU : ∀ m, ∃ k ∈ K, ∃ t : T, ∃ u ∈ U, m = k * t * u)
    (hU : ∀ C ⊆ (U : Set M), IsCompact C → ∃ N ≤ U, C ⊆ N ∧ IsCompact (N : Set M))
    (ρ : Representation ℂ M V) (hρ : ρ.IsSmooth) {v : V} (hv : ∀ k ∈ K, ρ k v = v)
    (hfin : ∀ ξ : Module.Dual ℂ V, (∀ k ∈ K, ∀ x, ξ (ρ k x) = ξ x) → ∃ S : Set M, S.Finite ∧
      ∀ m, ξ (ρ m v) ≠ 0 → ∃ k ∈ K, ∃ s ∈ S, ∃ k' ∈ K, ∃ z : T, (z : M) ∈ Subgroup.center M ∧
        (∀ t : T, L.χ (t * z) = L.χ t) ∧ m = k * s * k' * z)
    (h0 : v ∈ Representation.Coinvariants.ker (ρ.comp U.subtype)) : v = 0 := by
  classical
  by_contra hv0
  -- a linear form `ξ` that is fixed by `K` and does not vanish at `v`
  obtain ⟨ξ, hξv, hξ⟩ : ∃ ξ : Module.Dual ℂ V, ξ v ≠ 0 ∧ ∀ k ∈ K, ∀ x, ξ (ρ k x) = ξ x := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hKA : TauCeti.HasUnitProOrder ℂ K := TauCeti.hasUnitProOrder_of_algebra ℂ
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv0
    let ρK : Representation ℂ K V := ρ.comp K.subtype
    refine ⟨ξ ∘ₗ ρK.smoothAverage hKA, ?_, fun k hk x ↦ congrArg ξ (ρK.smoothAverage_apply_apply hKA ⟨k, hk⟩ x)⟩
    rwa [LinearMap.comp_apply, ρK.smoothAverage_apply_of_mem_invariants hKA fun k ↦ hv k k.2]
  let ω (m : M) : ℂ := ξ (ρ m v)
  have hωl (k : M) (hk : k ∈ K) (m : M) : ω (k * m) = ω m := by
    simp only [ω, map_mul, mul_apply_eq_comp, hξ k hk]
  have hωr (k : M) (hk : k ∈ K) (m : M) : ω (m * k) = ω m := by
    simp only [ω, map_mul, mul_apply_eq_comp, hv k hk]
  -- the function `h` is invariant under the central elements of `T` in question
  have hhz (z : T) (hz : (z : M) ∈ Subgroup.center M) (hz' : ∀ t : T, L.χ (t * z) = L.χ t) (m : M) :
      L.h (m * z) = L.h m := by
    obtain ⟨k₁, hk₁, t, u, hu, rfl⟩ := hKTU m
    rw [L.apply_mul k₁ hk₁ t u hu, ← hz' t, ← L.apply_mul k₁ hk₁ (t * z) u hu]
    congr 1
    rw [Subgroup.coe_mul, mul_assoc, Subgroup.mem_center_iff.mp hz u]
    simp only [mul_assoc]
  -- so it takes finitely many values on the support of `ω`
  have hval : (L.h '' {m | ω m ≠ 0}).Finite := by
    obtain ⟨S, hS, hsupp⟩ := hfin ξ hξ
    refine (hS.biUnion fun s _ ↦ L.finite_image_mul hKTU hK hKo s).subset ?_
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨k, hk, s, hsS, k', hk', z, hz, hz', rfl⟩ := hsupp m hm
    refine Set.mem_biUnion hsS ⟨k', hk', ?_⟩
    simp only [hhz z hz hz', mul_assoc k, L.h_mul_left hKTU hk]
  -- a point of the support where `h` is maximal
  obtain ⟨_, ⟨m₀, hm₀, rfl⟩, hmax⟩ := Set.exists_max_image _ id hval ⟨_, 1, by simpa [ω] using hξv, rfl⟩
  have hmax' (m : M) (hm : ω m ≠ 0) : L.h m ≤ L.h m₀ := hmax _ ⟨m, hm, rfl⟩
  obtain ⟨k, hk, t, u, hu, hm⟩ := hKTU m₀
  have hht : L.h m₀ = L.χ t := by rw [hm, L.apply_mul k hk t u hu]
  -- if `t * n` is in the support, then `n` lies in `K`
  have hkey (n : M) (hn : n ∈ U) (h : ω (t * n) ≠ 0) : n ∈ K :=
    L.mem_of_forall_le t n hn fun k' hk' ↦ hht ▸ hmax' _ (by rwa [hωr k' hk'])
  have hωt : ω t ≠ 0 := by
    have h1 : ω (t * u) ≠ 0 := by
      have h2 : ω m₀ ≠ 0 := hm₀
      rwa [hm, mul_assoc, hωl k hk] at h2
    rwa [hωr u (hkey u hu h1)] at h1
  -- the average of `v` over a large compact subgroup `N` of `U` vanishes
  obtain ⟨N, hNU, hN, hvN⟩ := exists_isCompact_mem_coinvariantsKer hU ρ h0
  obtain ⟨J, _, hJ, hsum⟩ := exists_sum_eq_zero hN ρ hρ hvN
  have h1 := congrArg (fun x ↦ ξ (ρ t x)) hsum
  simp only [map_sum, map_zero] at h1
  have h2 (q : N ⧸ J) : ξ (ρ t (ρ (q.out : N) v)) = if ω (t * (q.out : N)) ≠ 0 then ω t else 0 := by
    have h3 : ξ (ρ t (ρ (q.out : N) v)) = ω (t * (q.out : N)) := by simp only [ω, map_mul, mul_apply_eq_comp]
    rw [h3]
    split_ifs with h
    · exact hωr _ (hkey _ (hNU q.out.2) h) _
    · exact not_not.mp h
  simp only [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const] at h1
  -- but the class of `1` contributes, so the average is a nonzero multiple of `ω t`
  rcases smul_eq_zero.mp h1 with h4 | h4
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h4
    refine h4 (Finset.mem_univ ((1 : N) : N ⧸ J)) ?_
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J 1
    have : ω (t * ((((1 : N) : N ⧸ J).out : N) : M)) = ω t := by
      rw [hj, one_mul]
      simp only [ω, map_mul, mul_apply_eq_comp, hJ _ j.2]
    rwa [this]
  · exact hωt h4

section Support

variable [IsTopologicalGroup M] {K : Subgroup M} {Y : Type*} [AddCommGroup Y] (t : Multiplicative Y →* M)
  (R : Finset (Y →+ ℤ)) (U : Y → Subgroup M)
  (hcontract : ∀ y, ∀ N ≤ U y, IsCompact (N : Set M) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u ∈ N, t (.ofAdd (n • y)) * u * (t (.ofAdd (n • y)))⁻¹ ∈ K)
  (hstable : ∀ y z, (∀ β ∈ R, 0 < β y → 0 ≤ β z) → ∀ u ∈ U y, u ∈ K → t (.ofAdd z) * u * (t (.ofAdd z))⁻¹ ∈ K)
  (hnorm : ∀ y z, ∀ u ∈ U y, t (.ofAdd z) * u * (t (.ofAdd z))⁻¹ ∈ U y)
  (hU : ∀ y, ∀ C ⊆ (U y : Set M), IsCompact C → ∃ N ≤ U y, C ⊆ N ∧ IsCompact (N : Set M))
  (ρ : Representation ℂ M V) (hρ : ρ.IsSmooth) {v : V} (ξ : Module.Dual ℂ V)
  (hξ : ∀ k ∈ K, ∀ x, ξ (ρ k x) = ξ x)
include hcontract hstable hnorm hU hρ hξ

/-- **Jacquet's lemma.** If `v` dies in the coinvariants of `U y`, then its matrix coefficients against linear forms
fixed by `K` vanish at `t (n • y + z)` for all large `n` and all `z` that are nonnegative on the weights that are
positive on `y`. -/
private theorem exists_forall_apply_eq_zero {y : Y}
    (hvan : v ∈ Representation.Coinvariants.ker (ρ.comp (U y).subtype)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z, (∀ β ∈ R, 0 < β y → 0 ≤ β z) → ξ (ρ (t (.ofAdd (n • y + z))) v) = 0 := by
  obtain ⟨N, hNU, hN, hvN⟩ := exists_isCompact_mem_coinvariantsKer (hU y) ρ hvan
  obtain ⟨J, _, -, hsum⟩ := exists_sum_eq_zero hN ρ hρ hvN
  obtain ⟨n₀, hn₀⟩ := hcontract y N hNU hN
  refine ⟨n₀, fun n hn z hz ↦ ?_⟩
  have h1 := congrArg (fun x ↦ ξ (ρ (t (.ofAdd (n • y + z))) x)) hsum
  simp only [map_sum, map_zero] at h1
  have h2 (q : N ⧸ J) : ξ (ρ (t (.ofAdd (n • y + z))) (ρ (q.out : N) v)) = ξ (ρ (t (.ofAdd (n • y + z))) v) := by
    have hu : t (.ofAdd (n • y + z)) * (q.out : N) * (t (.ofAdd (n • y + z)))⁻¹ ∈ K := by
      have h3 := hstable y z hz _ (hnorm y (n • y) _ (hNU q.out.2)) (hn₀ n hn _ q.out.2)
      have h4 : t (.ofAdd (n • y + z)) = t (.ofAdd z) * t (.ofAdd (n • y)) := by rw [add_comm, ofAdd_add, map_mul]
      rw [h4]
      simpa [mul_assoc] using h3
    rw [← hξ _ hu (ρ (t (.ofAdd (n • y + z))) v), ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp [mul_assoc]
  simp only [h2, Finset.sum_const, Finset.card_univ] at h1
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h1
  exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- If `v` dies in the coinvariants of `U y` for every `y` with a nonzero weight, then the matrix coefficients of `v`
against linear forms fixed by `K` have finite support modulo `K` and the cocharacters without nonzero weights. -/
private theorem exists_finite_support [AddMonoid.FG Y]
    (hCartan : ∀ m, ∃ k ∈ K, ∃ y, ∃ k' ∈ K, m = k * t (.ofAdd y) * k')
    (hvan : ∀ y, (∃ β ∈ R, β y ≠ 0) → v ∈ Representation.Coinvariants.ker (ρ.comp (U y).subtype))
    (hv : ∀ k ∈ K, ρ k v = v) :
    ∃ S : Set Y, S.Finite ∧ ∀ m, ξ (ρ m v) ≠ 0 → ∃ k ∈ K, ∃ s ∈ S, ∃ z, (∀ β ∈ R, β z = 0) ∧ ∃ k' ∈ K,
      m = k * t (.ofAdd (s + z)) * k' := by
  classical
  have hkill (y : Y) (hy : ∃ β ∈ R, β y ≠ 0) :=
    exists_forall_apply_eq_zero t R U hcontract hstable hnorm hU ρ hρ ξ hξ (hvan y hy)
  -- the finitely generated monoid of the cocharacters with given signs
  have hcone (ε : Set (Y →+ ℤ)) : ∃ S : Set Y, S.Finite ∧ ∀ y, (∀ β ∈ R, β ∈ ε → 0 ≤ β y) →
      (∀ β ∈ R, β ∉ ε → β y ≤ 0) → ξ (ρ (t (.ofAdd y)) v) ≠ 0 → ∃ s ∈ S, ∃ z, (∀ β ∈ R, β z = 0) ∧ y = s + z := by
    let f (β : R) : Y →+ ℤ := if (β : Y →+ ℤ) ∈ ε then β else -β
    have hf (y : Y) : y ∈ (⨅ β, (AddSubmonoid.nonneg ℤ).comap (f β) : AddSubmonoid Y) ↔
        (∀ β ∈ R, β ∈ ε → 0 ≤ β y) ∧ ∀ β ∈ R, β ∉ ε → β y ≤ 0 := by
      simp only [AddSubmonoid.mem_iInf, AddSubmonoid.mem_comap, AddSubmonoid.mem_nonneg]
      refine ⟨fun h ↦ ⟨fun β hβ hε ↦ ?_, fun β hβ hε ↦ ?_⟩, fun h β ↦ ?_⟩
      · simpa [f, hε] using h ⟨β, hβ⟩
      · simpa [f, hε] using h ⟨β, hβ⟩
      · by_cases hε : (β : Y →+ ℤ) ∈ ε
        · simpa [f, hε] using h.1 β β.2 hε
        · simpa [f, hε] using h.2 β β.2 hε
    obtain ⟨g₀, hg, hgfin⟩ := (AddSubmonoid.fg_iff _).mp (AddSubmonoid.fg_iInf_comap_nonneg f)
    obtain ⟨g, rfl⟩ := hgfin.exists_finset_coe
    have hgC (r : Y) (hr : r ∈ g) : (∀ β ∈ R, β ∈ ε → 0 ≤ β r) ∧ ∀ β ∈ R, β ∉ ε → β r ≤ 0 :=
      (hf r).mp (hg ▸ AddSubmonoid.subset_closure hr)
    choose! n₀ hn₀ using hkill
    let N : ℕ := g.sup n₀
    refine ⟨Set.range fun a : g → Fin (N + 1) ↦ ∑ r : g, (a r : ℕ) • (r : Y), Set.finite_range _, fun y h1 h2 hy ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := AddSubmonoid.mem_closure_finset.mp (hg ▸ (hf y).mpr ⟨h1, h2⟩)
    -- the coefficients of the noncentral generators are bounded on the support
    have ha (r : Y) (hr : r ∈ g) (hr' : ∃ β ∈ R, β r ≠ 0) : a r < N + 1 := by
      by_contra hlt
      have hn : n₀ r ≤ a r := (Finset.le_sup hr).trans (by omega)
      refine hy ?_
      rw [← Finset.add_sum_erase g _ hr]
      refine hn₀ r hr' (a r) hn _ fun β hβ hpos ↦ ?_
      have hε : β ∈ ε := by
        by_contra hε
        exact absurd ((hgC r hr).2 β hβ hε) (not_le.mpr hpos)
      rw [map_sum]
      refine Finset.sum_nonneg fun r' hr'' ↦ ?_
      rw [map_nsmul]
      exact nsmul_nonneg ((hgC r' (Finset.mem_of_mem_erase hr'')).1 β hβ hε) _
    let b (r : Y) : ℕ := if ∃ β ∈ R, β r ≠ 0 then a r else 0
    have hb (r : Y) (hr : r ∈ g) : b r < N + 1 := by
      by_cases h : ∃ β ∈ R, β r ≠ 0
      · simpa only [b, ite_eq_left h] using ha r hr h
      · simp only [b, ite_eq_right h, Nat.succ_pos]
    refine ⟨∑ r ∈ g, b r • r, ⟨fun r ↦ ⟨b r, hb r r.2⟩, Finset.sum_coe_sort g fun r ↦ b r • r⟩,
      ∑ r ∈ g, (if ∃ β ∈ R, β r ≠ 0 then 0 else a r) • r, fun β hβ ↦ ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h
      · simp
      · push Not at h
        rw [map_nsmul, h β hβ, smul_zero]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : ∃ β ∈ R, β r ≠ 0
      · simp only [b, ite_eq_left h, zero_smul, add_zero]
      · simp only [b, ite_eq_right h, zero_smul, zero_add]
  choose! S hS hSy using hcone
  refine ⟨⋃ ε ∈ R.powerset, S ε, R.powerset.finite_toSet.biUnion fun ε _ ↦ hS ε, fun m hm ↦ ?_⟩
  obtain ⟨k, hk, y, k', hk', rfl⟩ := hCartan m
  have hy : ξ (ρ (t (.ofAdd y)) v) ≠ 0 := by
    rwa [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hv k' hk', hξ k hk] at hm
  obtain ⟨s, hs, z, hz, rfl⟩ := hSy (R.filter fun β ↦ 0 ≤ β y : Finset _) y
    (fun β _ h ↦ (Finset.mem_filter.mp h).2) (fun β hβ h ↦ by
      have : ¬ 0 ≤ β y := fun h' ↦ h (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hβ, h'⟩))
      omega) hy
  exact ⟨k, hk, s, Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))) hs, z, hz,
    k', hk', rfl⟩

end Support

/-- **A nonzero image in coinvariants.** Let `v ≠ 0` be a vector fixed by `K` in a smooth representation of `M`. Then
`v` has a nonzero image in the coinvariants of `U y` for some `y` that is not central.

In the application `M` is the group of points of a reductive group that is not a torus, `Y` is the group of cocharacters
of its maximal split torus with the values `t y` at a uniformizer, `R` is the set of the weights of this torus on the
Lie algebra, restricted to `Y`, and `U y` is the unipotent group on which `t y` contracts. The cocharacter `ψ` is
regular: `T` is its centralizer, and `T` and `U ψ` have an Iwasawa decomposition `hKTU` and a leading term `L`. -/
theorem exists_coinvariantsMk_ne_zero [IsTopologicalGroup M] {K T : Subgroup M} (hK : IsCompact (K : Set M))
    (hKo : IsOpen (K : Set M)) {Y : Type*} [AddCommGroup Y] [AddMonoid.FG Y] (t : Multiplicative Y →* M)
    (ht : ∀ y, t y ∈ T) (R : Finset (Y →+ ℤ)) (U : Y → Subgroup M) {ψ : Y} (hψ : ∃ β ∈ R, β ψ ≠ 0)
    (L : LeadingTerm K T (U ψ)) (hKTU : ∀ m, ∃ k ∈ K, ∃ t : T, ∃ u ∈ U ψ, m = k * t * u)
    (hcentral : ∀ z, (∀ β ∈ R, β z = 0) → t (.ofAdd z) ∈ Subgroup.center M ∧
      ∀ s : T, L.χ (s * ⟨t (.ofAdd z), ht _⟩) = L.χ s)
    (hCartan : ∀ m, ∃ k ∈ K, ∃ y, ∃ k' ∈ K, m = k * t (.ofAdd y) * k')
    (hcontract : ∀ y, ∀ N ≤ U y, IsCompact (N : Set M) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u ∈ N, t (.ofAdd (n • y)) * u * (t (.ofAdd (n • y)))⁻¹ ∈ K)
    (hstable : ∀ y z, (∀ β ∈ R, 0 < β y → 0 ≤ β z) → ∀ u ∈ U y, u ∈ K → t (.ofAdd z) * u * (t (.ofAdd z))⁻¹ ∈ K)
    (hnorm : ∀ y z, ∀ u ∈ U y, t (.ofAdd z) * u * (t (.ofAdd z))⁻¹ ∈ U y)
    (hU : ∀ y, ∀ C ⊆ (U y : Set M), IsCompact C → ∃ N ≤ U y, C ⊆ N ∧ IsCompact (N : Set M))
    (ρ : Representation ℂ M V) (hρ : ρ.IsSmooth) {v : V} (hv : ∀ k ∈ K, ρ k v = v) (hv0 : v ≠ 0) :
    ∃ y, (∃ β ∈ R, β y ≠ 0) ∧ Representation.Coinvariants.mk (ρ.comp (U y).subtype) v ≠ 0 := by
  by_contra! hvan
  simp only [Representation.Coinvariants.mk_eq_zero] at hvan
  refine hv0 (eq_zero_of_mem_coinvariantsKer L hK hKo hKTU (hU ψ) ρ hρ hv (fun ξ hξ ↦ ?_) (hvan ψ hψ))
  obtain ⟨S, hS, h⟩ := exists_finite_support t R U hcontract hstable hnorm hU ρ hρ ξ hξ hCartan hvan hv
  refine ⟨(fun s ↦ t (.ofAdd s)) '' S, hS.image _, fun m hm ↦ ?_⟩
  obtain ⟨k, hk, s, hs, z, hz, k', hk', rfl⟩ := h m hm
  refine ⟨k, hk, _, ⟨s, hs, rfl⟩, k', hk', ⟨t (.ofAdd z), ht _⟩, (hcentral z hz).1, (hcentral z hz).2, ?_⟩
  have := Subgroup.mem_center_iff.mp (hcentral z hz).1 k'
  simp only [ofAdd_add, map_mul, mul_assoc, this]

end Functoriality
