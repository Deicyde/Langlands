/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.Topology.Constructible.Basic

/-!
# Points in the image of a dominant morphism

This file has two general facts for the study of a morphism of affine varieties over an algebraically closed field `k`.

* The image of a dominant morphism of integral affine varieties contains all points of a nonempty open set, and we can
  take the preimages of these points in a given nonempty open set (`exists_ne_zero_forall_exists_comp_eq`). This is a
  form of Chevalley's theorem for `k`-points. The varieties are given by their coordinate rings, and the open sets by
  functions that do not vanish on them.
* A set of polynomials over a perfect field that is closed under partial derivatives and under taking roots, and that
  contains no nonzero constant, contains no nonzero polynomial (`eq_zero_of_mem_of_forall_pderiv_mem_of_pow`). We use
  this to show that a morphism to an affine space is dominant.

In characteristic zero, the second fact holds without the condition on roots
(`MvPolynomial.eq_zero_of_mem_of_forall_pderiv_mem` in TauCeti). In characteristic `p`, the partial derivatives of a
`p`-th power are zero, so derivatives alone are not enough. A polynomial over a perfect field whose partial derivatives
all vanish is a `p`-th power, and then we take the root.
-/

@[expose] public section

namespace Functoriality

/-- **Points in the image of a dominant morphism.** Let `f : R → S` be an injective homomorphism between integral
domains of finite type over an algebraically closed field `k`, and let `h` be a nonzero element of `S`. Then there is
a nonzero `b` in `R` such that every `k`-point of `R` at which `b` does not vanish lifts to a `k`-point of `S` at which
`h` does not vanish. -/
theorem exists_ne_zero_forall_exists_comp_eq {k R S : Type*} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S]
    (f : R →ₐ[k] S) (hf : Function.Injective f) {h : S} (hh : h ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∀ x : R →ₐ[k] k, x b ≠ 0 → ∃ y : S →ₐ[k] k, y.comp f = x ∧ y h ≠ 0 := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let g : R →ₐ[k] Localization.Away h := (IsScalarTower.toAlgHom k S _).comp f
  have hg : Function.Injective g := (IsLocalization.injective (Localization.Away h)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hh)).comp hf
  have : Algebra.FiniteType S (Localization.Away h) := IsLocalization.finiteType_of_monoid_fg (.powers h) _
  have : Algebra.FiniteType k (Localization.Away h) := .trans (S := S) inferInstance inferInstance
  -- The image of the open subset `h ≠ 0` is constructible and dense, so it contains a nonempty open set.
  have hfin : (g : R →+* Localization.Away h).FinitePresentation :=
    RingHom.FinitePresentation.of_finiteType.mp <| .of_comp_finiteType (f := algebraMap k R) <| by
      rw [AlgHom.comp_algebraMap]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hdense : Dense (Set.range (PrimeSpectrum.comap (g : R →+* Localization.Away h))) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr <| by
      rw [(RingHom.injective_iff_ker_eq_bot (g : R →+* Localization.Away h)).mp hg]
      exact bot_le
  obtain ⟨p, hp⟩ := ((PrimeSpectrum.isConstructible_range_comap hfin).dense_interior hdense).nonempty
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hpb, hb⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp isOpen_interior
  refine ⟨b, fun h0 ↦ hpb (h0 ▸ zero_mem _), fun x hx ↦ ?_⟩
  -- A point of this open set is the image of a point of the localization.
  have hxb : PrimeSpectrum.comap (x : R →+* k) ⊥ ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    exact hx
  by_contra! hy
  refine Set.disjoint_left.mp ((PrimeSpectrum.disjoint_range_comap_iff_forall_comp_ne x g).mpr fun φ ψ hφ ↦ ?_)
    ⟨⊥, rfl⟩ (interior_subset (hb hxb))
  have hunit : IsUnit (ψ (algebraMap S _ h)) := (IsLocalization.Away.algebraMap_isUnit h).map ψ
  refine hunit.ne_zero (hy (ψ.comp (IsScalarTower.toAlgHom k S _)) ?_)
  rw [AlgHom.comp_assoc, ← hφ, Subsingleton.elim φ (AlgHom.id k k), AlgHom.id_comp]

open MvPolynomial in
/-- **Sets of polynomials that are closed under derivatives.** Let `S` be a set of polynomials over a perfect field
that is closed under partial derivatives, contains `q` when it contains a power `q ^ n` with `n ≠ 0`, and contains no
nonzero constant. Then `S` contains no nonzero polynomial. -/
theorem eq_zero_of_mem_of_forall_pderiv_mem_of_pow {σ K : Type*} [Field K] [PerfectField K]
    {S : Set (MvPolynomial σ K)} (hS : ∀ q ∈ S, ∀ i, pderiv i q ∈ S) (hC : ∀ c, C c ∈ S → c = 0)
    (hpow : ∀ q, ∀ n ≠ 0, q ^ n ∈ S → q ∈ S) {q : MvPolynomial σ K} (hq : q ∈ S) : q = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    have : ExpChar K p := .prime hprime
    have : PerfectRing K p := PerfectField.toPerfectRing p
    induction hd : q.totalDegree using Nat.strong_induction_on generalizing q with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have h0 := totalDegree_eq_zero_iff_eq_C.mp hd
        have h1 := hC _ (h0 ▸ hq)
        rw [h0, h1, C_0]
      -- The partial derivatives have smaller degree, so they vanish, and `q` is a `p`-th power.
      have hder (i) : pderiv i q = 0 :=
        ih _ (by have := totalDegree_pderiv_le i q; omega) (hS q hq i) rfl
      obtain ⟨g, hg⟩ := q.mem_range_expand_of_forall_pderiv_eq_zero p hder
      replace hg : expand p g = q := hg
      let g' := g.map (frobeniusEquiv K p).symm.toRingHom
      have hgq : g' ^ p = q := by
        have h : (frobenius K p).comp (frobeniusEquiv K p).symm.toRingHom = RingHom.id K :=
          RingHom.ext (frobeniusEquiv K p).apply_symm_apply
        rw [← map_frobenius_expand, map_expand, map_map, h, map_id, hg]
      have hg' : g' = 0 := by
        refine ih _ ?_ (hpow g' p hprime.ne_zero (hgq ▸ hq)) rfl
        have hdeg : g.totalDegree * p = d := by rw [← hd, ← hg, totalDegree_expand]
        have hle : g'.totalDegree ≤ g.totalDegree :=
          totalDegree_le_of_support_subset (support_map_subset _ g)
        have := hprime.two_le
        nlinarith
      rw [← hgq, hg', zero_pow hprime.ne_zero]
  · have : CharZero K := CharP.charP_to_charZero K
    exact eq_zero_of_mem_of_forall_pderiv_mem hS hC hq

end Functoriality
