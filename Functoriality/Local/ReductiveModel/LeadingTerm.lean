/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Leading terms, and the Cartan decomposition from the Iwasawa decomposition

Let `M` be a group with subgroups `K`, `T` and `U` such that `M = K T U`. The example is the group of points of a
reductive group over a local field, with a hyperspecial subgroup `K`, the centralizer `T` of a maximal split torus, and
the unipotent radical `U` of a Borel subgroup that contains `T`. This file has the part of the proof of the Cartan
decomposition `M = K T K` that is only about abstract groups. The application to reductive groups is in
`Functoriality.Local.ReductiveModel.Cartan`.

* `LeadingTerm K T U`: a function `h` on `M` with `h (k * t * u) = χ t` such that `h (t * u * k) ≤ χ t` for all `k ∈ K`
  only if `u ∈ K`.
* `LeadingTerm.ofMinor`: such a function comes from the absolute value `c` of a minor of the adjoint representation, as
  `h g = max_{k ∈ K} c (k * g)`.
* `LeadingTerm.exists_eq_mul_mul`: if `K` is compact and open and there is a leading term, then `M = K T K`.

## The proof

The function `h` is invariant under `K` from the left, and `K ∩ m⁻¹ K m` has finite index in `K` for every `m ∈ M`. So
`h` takes finitely many values on `m K`. Let `m * k₀ = k * t * u` be a point of `m K` where `h` is maximal. Then
`h (t * u * k') = h (m * k₀ * k') ≤ h (m * k₀) = χ t` for all `k' ∈ K`, so `u ∈ K`, and `m = k * t * (u * k₀⁻¹)`.
-/

@[expose] public section

namespace Functoriality

variable {M : Type*} [Group M]

/-- A **leading term** for the subgroups `K`, `T` and `U` of `M`: a function `h` on `M` that is constant on the sets
`K t U`, and with which one recognizes that an element `u` of `U` lies in `K`. The example is
`h g = max_{k ∈ K} |c (k * g)|` for a minor `c` of the adjoint representation, see `LeadingTerm.ofMinor`. -/
structure LeadingTerm (K T U : Subgroup M) where
  /-- The function on `M`. -/
  h : M → ℝ
  /-- The value of `h` on `K * t * U`. -/
  χ : T → ℝ
  /-- The function `h` has the value `χ t` on `K * t * U`. -/
  apply_mul : ∀ k ∈ K, ∀ t : T, ∀ u ∈ U, h (k * t * u) = χ t
  /-- If `h` is at most `χ t` on `t * u * K`, then `u ∈ K`. -/
  mem_of_forall_le : ∀ t : T, ∀ u ∈ U, (∀ k ∈ K, h (t * u * k) ≤ χ t) → u ∈ K

namespace LeadingTerm

variable {K T U : Subgroup M}

/-- **The leading term of a minor.** In the example `c g` is the absolute value of the determinant of the map
`Ad g : 𝔲 → 𝔪 / 𝔭⁻`, and `P'` is the parabolic subgroup opposite to `T U`, with the absolute value `χ'` of its
character. The hypotheses `hKTU` and `hPK` are the Iwasawa decompositions for `T U` and for `P'`, and `hint` says
that the factor `u` of an element `p * u` of the big cell is integral if `p * u` is integral and `c (p * u) = 1`. -/
noncomputable def ofMinor {P' : Subgroup M} (c : M → ℝ) (χ : T → ℝ) (χ' : P' → ℝ) (h0 : ∀ g, 0 ≤ c g)
    (h1 : c 1 = 1) (hK : ∀ k ∈ K, c k ≤ 1) (hχ : ∀ t, 0 < χ t)
    (hr : ∀ g, ∀ t : T, ∀ u ∈ U, c (g * t * u) = c g * χ t) (hl : ∀ (p : P') (g : M), c (p * g) = χ' p * c g)
    (hT : ∀ t : T, ∃ p : P', (p : M) = t ∧ χ' p = χ t)
    (hKTU : ∀ m, ∃ k ∈ K, ∃ t : T, ∃ u ∈ U, m = k * t * u) (hPK : ∀ m, ∃ p : P', ∃ k ∈ K, m = p * k)
    (hint : ∀ p : P', ∀ u ∈ U, (p : M) * u ∈ K → c (p * u) = 1 → u ∈ K) : LeadingTerm K T U :=
  have hb (m : M) : BddAbove (Set.range fun k : K ↦ c (k * m)) := by
    obtain ⟨k, hk, t, u, hu, rfl⟩ := hKTU m
    refine ⟨χ t, ?_⟩
    rintro _ ⟨k', rfl⟩
    have h : c (k' * (k * t * u)) = c (k' * k) * χ t := by rw [← hr _ t u hu]; simp only [mul_assoc]
    simp only [h]
    exact mul_le_of_le_one_left (hχ t).le (hK _ (mul_mem k'.2 hk))
  { h := fun g ↦ ⨆ k : K, c (k * g)
    χ := χ
    apply_mul := fun k hk t u hu ↦ by
      have h (k' : K) : c (k' * (k * t * u)) = c (k' * k) * χ t := by rw [← hr _ t u hu]; simp only [mul_assoc]
      refine le_antisymm (ciSup_le fun k' ↦ ?_) ?_
      · rw [h]
        exact mul_le_of_le_one_left (hχ t).le (hK _ (mul_mem k'.2 hk))
      · refine le_trans (le_of_eq ?_) (le_ciSup (hb _) ⟨k⁻¹, inv_mem hk⟩)
        rw [h]
        simp [h1]
    mem_of_forall_le := fun t u hu H ↦ by
      -- the values of `c` on `u * K` are at most `1`
      have hc (k : M) (hk : k ∈ K) : c (u * k) ≤ 1 := by
        have h2 := (le_ciSup (hb (t * u * k)) 1).trans (H k hk)
        obtain ⟨p, hp, hpt⟩ := hT t
        have h3 : c (((1 : K) : M) * (t * u * k)) = χ t * c (u * k) := by
          rw [← hpt, ← hl, hp]
          simp [mul_assoc]
        rw [h3] at h2
        exact (mul_le_iff_le_one_right (hχ t)).mp h2
      have hχ1 : χ 1 = 1 := by simpa [h1] using (hr 1 1 1 (one_mem U)).symm
      have hcu : c u = 1 := by simpa [h1, hχ1] using hr 1 1 u hu
      -- write `u = p * k`; then `c k = 1`, and `k = p⁻¹ * u` lies in the big cell
      obtain ⟨p, k, hk, hpk⟩ := hPK u
      have h2 : χ' p ≤ 1 := by
        have h3 := hc k⁻¹ (inv_mem hk)
        have h4 : u * k⁻¹ = p * 1 := by rw [hpk]; group
        rwa [h4, hl, h1, mul_one] at h3
      have h5 : χ' p * c k = 1 := by rw [← hl, ← hpk, hcu]
      have h6 : c k = 1 := by nlinarith [h0 k, hK k hk]
      have h7 : ((p⁻¹ : P') : M) * u = k := by rw [hpk, Subgroup.coe_inv, inv_mul_cancel_left]
      exact hint p⁻¹ u hu (h7 ▸ hk) (h7 ▸ h6) }

variable (L : LeadingTerm K T U) (hKTU : ∀ m, ∃ k ∈ K, ∃ t : T, ∃ u ∈ U, m = k * t * u)
include hKTU

/-- The function `h` is invariant under `K` from the left. -/
theorem h_mul_left {k : M} (hk : k ∈ K) (m : M) : L.h (k * m) = L.h m := by
  obtain ⟨k₁, hk₁, t, u, hu, rfl⟩ := hKTU m
  rw [L.apply_mul k₁ hk₁ t u hu, ← L.apply_mul (k * k₁) (mul_mem hk hk₁) t u hu]
  simp only [mul_assoc]

variable [TopologicalSpace M] [IsTopologicalGroup M] (hK : IsCompact (K : Set M)) (hKo : IsOpen (K : Set M))
include hK hKo

/-- The function `h` takes finitely many values on `m * K`. -/
theorem finite_image_mul (m : M) : ((fun k ↦ L.h (m * k)) '' (K : Set M)).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let J : Subgroup K := (K.comap (MulAut.conj m).toMonoidHom).subgroupOf K
  have hJ : IsOpen (J : Set K) :=
    (hKo.preimage (f := fun x : M ↦ m * x * m⁻¹) (by fun_prop)).preimage continuous_subtypeVal
  have : Finite (K ⧸ J) := J.quotient_finite_of_isOpen hJ
  refine (Set.finite_range fun q : K ⧸ J ↦ L.h (m * ((q.out : K) : M)⁻¹)).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (⟨k, hk⟩⁻¹ : K)
  refine ⟨((⟨k, hk⟩⁻¹ : K) : K ⧸ J), ?_⟩
  have hj' : m * ((j : K) : M) * m⁻¹ ∈ K := j.2
  have : m * (((((⟨k, hk⟩⁻¹ : K) : K ⧸ J).out : K) : M))⁻¹ = (m * ((j : K) : M) * m⁻¹)⁻¹ * (m * k) := by
    rw [hj]
    simp [mul_assoc]
  simp only [this]
  exact L.h_mul_left hKTU (inv_mem hj') _

include L in
/-- **Cartan decomposition** from a leading term and the Iwasawa decomposition: `M = K T K`. -/
theorem exists_eq_mul_mul (m : M) : ∃ k ∈ K, ∃ t : T, ∃ k' ∈ K, m = k * t * k' := by
  obtain ⟨_, ⟨k₀, hk₀, rfl⟩, hmax⟩ :=
    Set.exists_max_image _ id (L.finite_image_mul hKTU hK hKo m) ⟨_, 1, one_mem K, rfl⟩
  obtain ⟨k, hk, t, u, hu, h⟩ := hKTU (m * k₀)
  have hu' : u ∈ K := L.mem_of_forall_le t u hu fun k' hk' ↦ by
    have h1 := hmax _ ⟨k₀ * k', mul_mem hk₀ hk', rfl⟩
    simp only [id, ← mul_assoc, h, L.apply_mul k hk t u hu] at h1
    rwa [mul_assoc k, mul_assoc k, L.h_mul_left hKTU hk] at h1
  exact ⟨k, hk, t, u * k₀⁻¹, mul_mem hu' (inv_mem hk₀), by rw [← mul_assoc, ← h]; group⟩

end LeadingTerm

end Functoriality
