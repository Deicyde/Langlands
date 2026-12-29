/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Chamber
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Reflections for the orbits of an automorphism on the simple roots

Let `σ` be an automorphism of a finite reduced crystallographic root pairing `P` that permutes the simple roots of a
base `b`. For a simple root `α i` let `β = P.orbitSum σ i` be the sum of the roots in its orbit under `σ`. The number
`⟨β, α i^∨⟩` is `1` or `2`, so there is a number `c` with `c * ⟨β, α i^∨⟩ = 2`. The map `x ↦ x - c ⟨x, α i^∨⟩ β` is a
reflection of the module of the elements that are fixed by `σ`.

* `exists_weylGroup_smul_eq_sub_orbitSum`: an element of the Weyl group acts on the fixed elements as this reflection.
* `sum_pairing_orbitIndices_eq`: the sum of the roots in the orbit and the sum of the coroots in the orbit lead to the
  same number `c`.
* `weylGroup_induction_of_mem_basedAut`: an induction principle for the elements of the Weyl group that map fixed
  elements to fixed elements. It says that on the fixed elements they are products of these reflections.

If the roots in each orbit are orthogonal, then this is part of the theorem on the fixed Weyl group in TauCeti
(`RootPairing.fixedWeylGroup_eq_closure_simpleOrbitWeyl`). Here an orbit can also consist of pairs of roots with the sum
a root, as for the outer automorphism of `SL₃`.

## The proof of the induction principle

Let `x₀` be the sum of the positive roots. It is fixed by `σ` and strictly dominant, so only the identity of the Weyl
group maps it to a dominant element. If `w` is not the identity, then there is a simple root `α i` with
`⟨w x₀, α i^∨⟩ < 0`, and the reflection for its orbit makes the value of `w x₀` at the sum of the positive coroots
larger. The Weyl group is finite, so this process ends.
-/

@[expose] public section

namespace Functoriality

open RootPairing TauCeti

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut}

/-- **The reflection for an orbit of roots.** Let `σ` be an automorphism of a finite crystallographic root pairing that
permutes the simple roots, and let `β` be the sum of the roots in the orbit of `α i`. There are a number `c` with
`c * ⟨β, α i^∨⟩ = 2` and an element of the Weyl group that maps every `x` with `σ • x = x` to `x - c ⟨x, α i^∨⟩ β`. -/
theorem exists_weylGroup_smul_eq_sub_orbitSum (hσ : σ ∈ b.basedAut) (i : ι) :
    ∃ (c : R) (r : P.weylGroup), c * P.coroot' i (P.orbitSum σ i) = 2 ∧
      ∀ x : M, σ • x = x → r • x = x - (c * P.coroot' i x) • P.orbitSum σ i := by
  have hσ' := Base.mem_basedAut_iff_forall_mem_support.1 hσ
  obtain h | h := coroot'_orbitSum_self_eq_one_or_two hσ' (i := i)
  · obtain ⟨r, -, hr⟩ := exists_weylGroup_commute_smul_eq_of_coroot'_orbitSum_self_eq_one hσ' h
    exact ⟨2, r, by rw [h, mul_one], hr⟩
  · refine ⟨1, P.orthogonalProd _ (pairwise_isOrthogonal_orbitIndices_of_coroot'_orbitSum_self_eq_two hσ' h),
      by rw [h, one_mul], fun x hx ↦ ?_⟩
    rw [one_mul]
    exact P.orthogonalProd_orbitIndices_smul_of_mem_fixedSubmodule σ _ hx

omit [P.IsCrystallographic] in
/-- For an orbit of roots under an automorphism `σ`, all rows and all columns of the matrix of the pairings
`⟨α m, α j^∨⟩` have the same sum. -/
theorem sum_pairing_orbitIndices_eq (σ : P.Aut) {i j l : ι} (hj : j ∈ P.orbitIndices σ i)
    (hl : l ∈ P.orbitIndices σ i) :
    ∑ m ∈ P.orbitIndices σ i, P.pairing m j = ∑ m ∈ P.orbitIndices σ i, P.pairing l m := by
  -- the sums of the columns are equal to each other, and so are the sums of the rows
  have hcol (j) (hj : j ∈ P.orbitIndices σ i) :
      ∑ m ∈ P.orbitIndices σ i, P.pairing m j = P.coroot' i (P.orbitSum σ i) := by
    rw [← coroot'_eq_of_mem_orbitIndices hj (P.orbitSum_mem_fixedSubmodule σ i), orbitSum_def, map_sum]
    rfl
  have hrow (l) (hl : l ∈ P.orbitIndices σ i) :
      ∑ m ∈ P.orbitIndices σ i, P.pairing l m = P.flip.coroot' i (P.flip.orbitSum (Equiv.autFlip P σ) i) := by
    rw [← coroot'_eq_of_mem_orbitIndices (P := P.flip) (σ := Equiv.autFlip P σ) (by rwa [orbitIndices_autFlip])
      (P.flip.orbitSum_mem_fixedSubmodule _ i), orbitSum_autFlip, map_sum]
    rfl
  have h := Finset.sum_comm (s := P.orbitIndices σ i) (t := P.orbitIndices σ i) (f := fun m j ↦ P.pairing m j)
  rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl hcol, Finset.sum_const, Finset.sum_const] at h
  rw [hcol j hj, hrow l hl]
  exact ((smul_right_injective R (P.card_orbitIndices_pos σ i).ne') h).symm

/-- **Induction for the Weyl group elements that preserve the fixed elements of an automorphism.** Let `σ` be an
automorphism of a finite reduced crystallographic root pairing that permutes the simple roots. Let `p` be a property of
elements of the Weyl group that holds for the identity, and that passes from `w` to `r * w` if `r` acts on the elements
fixed by `σ` as the reflection for the orbit of a simple root. Then `p` holds for every element of the Weyl group that
maps the elements fixed by `σ` to elements fixed by `σ`. -/
theorem weylGroup_induction_of_mem_basedAut [P.IsReduced] (hσ : σ ∈ b.basedAut) {p : P.weylGroup → Prop} (one : p 1)
    (mul : ∀ i ∈ b.support, ∀ (c : R) (r w : P.weylGroup), c * P.coroot' i (P.orbitSum σ i) = 2 →
      (∀ x : M, σ • x = x → r • x = x - (c * P.coroot' i x) • P.orbitSum σ i) →
      (∀ x : M, σ • x = x → σ • w • x = w • x) → p w → p (r * w))
    {w : P.weylGroup} (hw : ∀ x : M, σ • x = x → σ • w • x = w • x) : p w := by
  have hσ' := Base.mem_basedAut_iff_forall_mem_support.1 hσ
  have := P.flip_isReduced
  have := P.finite_weylGroup_of_base b
  have hx₀ : σ • twoWeylVector P b = twoWeylVector P b := Base.smul_twoWeylVector_of_mem_basedAut hσ
  -- the sum of the positive coroots is positive on the orbit sums
  have hy₀ (i : ι) (hi : i ∈ b.support) : 0 < P.toLinearMap (P.orbitSum σ i) (twoWeylVector P.flip b.flip) := by
    rw [orbitSum_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_pos (fun j hj ↦ ?_) (orbitIndices_nonempty P σ i)
    exact (mem_openDominantChamber P.flip b.flip _).1 (twoWeylVector_mem_openDominantChamber P.flip b.flip) j
      (b.orbitIndices_subset_support hσ' hi hj)
  by_contra hp
  -- a counterexample with the largest value of `w x₀` at the sum of the positive coroots
  obtain ⟨u, ⟨hu, hpu⟩, hmax⟩ := Set.exists_max_image
    {u : P.weylGroup | (∀ x : M, σ • x = x → σ • u • x = u • x) ∧ ¬ p u}
    (fun u ↦ P.toLinearMap (u • twoWeylVector P b) (twoWeylVector P.flip b.flip)) (Set.toFinite _) ⟨w, hw, hp⟩
  by_cases hdom : u • twoWeylVector P b ∈ dominantChamber P b
  · rw [eq_one_of_smul_mem_dominantChamber P b u (twoWeylVector_mem_openDominantChamber P b) hdom] at hpu
    exact hpu one
  · obtain ⟨i, hi, hneg⟩ : ∃ i ∈ b.support, P.coroot' i (u • twoWeylVector P b) < 0 := by
      simpa only [mem_dominantChamber, not_forall, not_le, exists_prop] using hdom
    obtain ⟨c, r, hc, hr⟩ := exists_weylGroup_smul_eq_sub_orbitSum hσ i
    have hO : σ • P.orbitSum σ i = P.orbitSum σ i := P.orbitSum_mem_fixedSubmodule σ i
    have hrfix (x : M) (hx : σ • x = x) : σ • r • x = r • x := by
      rw [hr x hx, smul_sub, smul_comm, hx, hO]
    -- on the fixed elements `r` is an involution
    have hrinv (x : M) (hx : σ • x = x) : r⁻¹ • x = r • x := by
      rw [inv_smul_eq_iff, hr _ (hrfix x hx), hr x hx, map_sub, map_smul, smul_eq_mul, mul_sub, mul_left_comm, hc]
      module
    have hu' (x : M) (hx : σ • x = x) : σ • (r⁻¹ * u) • x = (r⁻¹ * u) • x := by
      rw [mul_smul, hrinv _ (hu x hx), hrfix _ (hu x hx)]
    have hpu' : ¬ p (r⁻¹ * u) := fun h ↦ hpu (by
      simpa only [mul_inv_cancel_left] using mul i hi c r (r⁻¹ * u) hc hr hu' h)
    have hle := hmax (r⁻¹ * u) ⟨hu', hpu'⟩
    have hc₀ : 0 < c := by
      refine (mul_pos_iff_of_pos_right (zero_lt_coroot'_orbitSum_self (orbitSum_ne_zero (P := P) hσ' i))).1 ?_
      exact hc.symm ▸ two_pos
    simp only [mul_smul, hrinv _ (hu _ hx₀), hr _ (hu _ hx₀), map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at hle
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc₀ hneg) (hy₀ i hi)
    linarith

end Functoriality
