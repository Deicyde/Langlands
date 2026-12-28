/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Chebotarev.Density
public import Functoriality.Chebotarev.FrobeniusClass
public import Functoriality.FunctionField.Basic
import Functoriality.Chebotarev.Crossing
import Functoriality.Chebotarev.DegreeDistribution
import Functoriality.Chebotarev.FaithfulOnConstants
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.ClassEquation
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.Topology.Algebra.Order.LiminfLimsup

/-!
# Chebotarev's density theorem for global function fields

Let `M / F` be a finite Galois extension of a global function field, with Galois group `Γ`. For every conjugacy class
`C` of `Γ`, the places of `F` that are unramified in `M` and have the Frobenius class `C` have the Dirichlet density
`|C| / |Γ|`. The constants of `M` may be larger than those of `F`.

The proof follows Chebotarev: `FaithfulOnConstants.lean` gives the density of a class that acts faithfully on the
constants, and `Crossing.lean` reduces the theorem to such classes. It uses no bound for the zeros of zeta functions.

* `hasDirichletDensity_frobeniusPlaces`: the theorem.
* `infinite_frobeniusPlaces`: every conjugacy class is the Frobenius class of infinitely many places.

## References

* M. D. Fried, M. Jarden, *Field arithmetic*, Chapter 6
-/

@[expose] public section

open TauCeti Filter
open scoped Topology

namespace Functoriality

variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
  [FiniteDimensional F M] [IsGlobalFunctionField k F] [IsGalois F M]

/-- The numbers `t` close to `1 / q` from below satisfy `0 ≤ t < 1 / q`. There the sums over places converge. -/
private theorem eventually_nonneg_and_lt (k : Type) [Finite k] [Nonempty k] :
    ∀ᶠ t in 𝓝[<] (Nat.card k : ℝ)⁻¹, 0 ≤ t ∧ t < (Nat.card k : ℝ)⁻¹ :=
  mem_of_superset (Ioo_mem_nhdsLT (inv_pos.2 (mod_cast Nat.card_pos))) fun _ ht ↦ ⟨ht.1.le, ht.2⟩

/-- If `X` is a union of classes that are faithful on the constants, its Frobenius places have density `|X| / |Γ|`. -/
private theorem hasDirichletDensity_iUnion_frobeniusPlaces {X : Set (M ≃ₐ[F] M)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X)
    (h : ∀ σ ∈ X, ∀ i : ℕ, (∀ x : M, IsAlgebraic k x → (σ ^ i) x = x) → σ ^ i = 1) :
    HasDirichletDensity (⋃ C : {C : ConjClasses (M ≃ₐ[F] M) // C.carrier ⊆ X}, frobeniusPlaces k M C.1)
      (Nat.card X / Nat.card (M ≃ₐ[F] M)) := by
  classical
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  -- the class `C` of `σ` has density `1 / |Z(σ)| = |C| / |Γ|`, because `|C|` is the index of the centralizer `Z(σ)`
  have h₁ (C : ConjClasses (M ≃ₐ[F] M)) (hC : C.carrier ⊆ X) :
      HasDirichletDensity (frobeniusPlaces k M C) (Nat.card C.carrier / Nat.card (M ≃ₐ[F] M)) := by
    obtain ⟨σ, rfl⟩ := C.exists_rep
    rw [ConjClasses.card_carrier_mk, ← (Subgroup.centralizer {σ}).card_mul_index, Nat.cast_mul,
      div_mul_cancel_right₀ (mod_cast Subgroup.index_ne_zero_of_finite), ← one_div]
    exact hasStrongDirichletDensity_univ.hasDirichletDensity
      (hasStrongDirichletDensity_frobeniusPlaces_of_faithful hF (h σ (hC ConjClasses.mem_carrier_mk)))
  -- `X` is the disjoint union of the classes that it contains
  have h₂ : (Nat.card X : ℝ) = ∑ C : {C : ConjClasses (M ≃ₐ[F] M) // C.carrier ⊆ X}, (Nat.card C.1.carrier : ℝ) := by
    rw [← ConjClasses.sum_card_carrier_eq_card hX, Nat.cast_sum]
    exact Finset.sum_subtype _ (by simp) _
  rw [h₂, Finset.sum_div]
  refine Tendsto.congr' ?_ (tendsto_finsetSum Finset.univ fun C _ ↦ h₁ C.1 C.2)
  filter_upwards [eventually_nonneg_and_lt k] with t ⟨h0, ht⟩
  rw [placeSum_iUnion hF ((pairwise_disjoint_frobeniusPlaces hF).comp_of_injective Subtype.val_injective) h0 ht,
    Finset.sum_div]

/-- The lower bound: for `t` close to `1 / q`, the quotient in the definition of the density exceeds `b < |C| / |Γ|`. -/
private theorem eventually_lt_placeSum_div (C : ConjClasses (M ≃ₐ[F] M)) {b : ℝ}
    (hb : b < Nat.card C.carrier / Nat.card (M ≃ₐ[F] M)) :
    ∀ᶠ t in 𝓝[<] (Nat.card k : ℝ)⁻¹,
      b < placeSum (frobeniusPlaces k M C) t / placeSum (Set.univ : Set (Place k F)) t := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  set n := Nat.card (M ≃ₐ[F] M)
  have hn : 0 < n := Nat.card_pos
  -- cross `M` with an extension `K` of the constants of degree `n ^ r`
  obtain ⟨r, hr⟩ := exists_forall_card_not_dvd_orderOf_le hn.ne' (half_pos (sub_pos.2 hb))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, K, hK, hN⟩ := exists_crossedExtension k F M (pow_ne_zero r hn.ne')
  have : FiniteDimensional k K := .of_finrank_pos (hK ▸ pow_pos hn r)
  have : Finite K := Module.finite_of_finite k
  have : FiniteDimensional M N := .right F M N
  let f : (N ≃ₐ[F] N) →* (M ≃ₐ[F] M) := AlgEquiv.restrictNormalHom M
  let g : (N ≃ₐ[F] N) →* (K ≃ₐ[k] K) := IntermediateField.restrictRestrictAlgEquivMapHom k K F N
  have hf (τ : N ≃ₐ[F] N) (x : M) : algebraMap M N (f τ x) = τ (algebraMap M N x) := τ.restrictNormal_commutes M x
  have hg (τ : N ≃ₐ[F] N) (x : K) : (g τ x : N) = τ x :=
    IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply (F := k) τ x
  have hfg (τ : N ≃ₐ[F] N) (h₁ : f τ = 1) (h₂ : g τ = 1) : τ = 1 :=
    hN τ (fun x hx ↦ by simpa [h₂] using (hg τ ⟨x, hx⟩).symm) fun x ↦ by simpa [h₁] using (hf τ x).symm
  -- the set `X` of the good elements over `C` has more than `b * |Gal(N / F)|` elements
  let X : Set (N ≃ₐ[F] N) := {τ | f τ ∈ C.carrier ∧ n ∣ orderOf (g τ)}
  have hX : b < Nat.card X / Nat.card (N ≃ₐ[F] N) := by
    have := IsGlobalFunctionField.isIntegrallyClosedIn k F
    refine lt_of_lt_of_le ?_ (card_div_card_sub_le f g (AlgEquiv.restrictNormalHom_surjective N)
      restrictRestrictAlgEquivMapHom_surjective_of_isIntegrallyClosedIn C)
    linarith [hr (K ≃ₐ[k] K) (by rw [IsGalois.card_aut_eq_finrank, hK])]
  have hconj (σ) (hσ : σ ∈ X) (τ) (h : IsConj σ τ) : τ ∈ X := by
    obtain ⟨c, hc⟩ := g.map_isConj h
    exact ⟨(ConjClasses.mem_carrier_iff_of_isConj (f.map_isConj h)).1 hσ.1, hc.orderOf_eq _ ▸ hσ.2⟩
  have hfaith (τ) (hτ : τ ∈ X) (i : ℕ) (h : ∀ x : N, IsAlgebraic k x → (τ ^ i) x = x) : τ ^ i = 1 :=
    pow_eq_one_of_card_dvd_orderOf hfg hτ.2 <| AlgEquiv.ext fun x ↦ Subtype.ext <|
      (hg _ x).trans (h x (Algebra.IsAlgebraic.isAlgebraic x).algebraMap)
  -- the places with a Frobenius class in `X` have the Frobenius class `C` in `M`
  filter_upwards [(hasDirichletDensity_iUnion_frobeniusPlaces hconj hfaith).eventually (lt_mem_nhds hX),
    eventually_nonneg_and_lt k] with t hbt ⟨h0, ht⟩
  refine hbt.trans_le (div_le_div_of_nonneg_right (placeSum_mono hF (Set.iUnion_subset fun ⟨D, hD⟩ ↦ ?_) h0 ht)
    (placeSum_nonneg h0))
  obtain ⟨τ, rfl⟩ := D.exists_rep
  exact ConjClasses.mem_carrier_iff_mk_eq.1 (hD ConjClasses.mem_carrier_mk).1 ▸ frobeniusPlaces_mk_subset hF τ

/-- **Chebotarev's density theorem** for a finite Galois extension `M / F` of a global function field: the places of `F`
with Frobenius class `C` have Dirichlet density `|C| / |Gal(M / F)|`. -/
theorem hasDirichletDensity_frobeniusPlaces (C : ConjClasses (M ≃ₐ[F] M)) :
    HasDirichletDensity (frobeniusPlaces k M C) (Nat.card C.carrier / Nat.card (M ≃ₐ[F] M)) := by
  classical
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  have h : ∑ C : ConjClasses (M ≃ₐ[F] M), (Nat.card C.carrier / Nat.card (M ≃ₐ[F] M) : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, div_eq_one_iff_eq (mod_cast Nat.card_pos.ne'),
      ← Group.sum_card_conj_classes_eq_card, finsum_eq_sum_of_fintype]
    rfl
  -- the lower bounds for all classes add up to `1`, and the sum of the quotients is at most `1`
  refine tendsto_of_forall_eventually_lt_of_eventually_sum_lt (s := Finset.univ)
    (f := fun C t ↦ placeSum (frobeniusPlaces k M C) t / placeSum (Set.univ : Set (Place k F)) t)
    (c := fun C ↦ Nat.card C.carrier / Nat.card (M ≃ₐ[F] M)) (fun C _ b hb ↦ eventually_lt_placeSum_div C hb)
    (fun b hb ↦ ?_) (Finset.mem_univ C)
  filter_upwards [eventually_nonneg_and_lt k] with t ⟨h0, ht⟩
  rw [← Finset.sum_div, ← placeSum_iUnion hF (pairwise_disjoint_frobeniusPlaces hF) h0 ht]
  exact (div_le_one_of_le₀ (placeSum_mono hF (Set.subset_univ _) h0 ht) (placeSum_nonneg h0)).trans_lt (h ▸ hb)

/-- Every conjugacy class of the Galois group is the Frobenius class of infinitely many places. -/
theorem infinite_frobeniusPlaces (C : ConjClasses (M ≃ₐ[F] M)) : (frobeniusPlaces k M C).Infinite :=
  have : Finite k := IsGlobalFunctionField.finite F
  (hasDirichletDensity_frobeniusPlaces C).infinite hasStrongDirichletDensity_univ
    (C.card_carrier_div_card_ne_zero (mod_cast Nat.card_pos.ne'))

end Functoriality
