/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.GroupTheory.SurfaceGroup.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup

/-!
# The first cohomology of a surface group with coefficients in a small module

Let `Π` be the fundamental group of the closed orientable surface of genus `g`, that is
`TauCeti.SurfaceGroup.Orientable g 0`, the group with generators `a₁, b₁, …, a_g, b_g` and the one relation that the
product of the commutators of `a_i` and `b_i` is trivial. Let `V` be a finite-dimensional representation of `Π` over a
field, such that `V` has no nonzero invariants and no nonzero coinvariants. The main results are

* `finrank_cocycles₁_orientable_of_subsingleton_coinvariants`: `dim Z¹(Π, V) = (2g - 1) dim V`;
* `finrank_H1_orientable_of_subsingleton_coinvariants`: `dim H¹(Π, V) = (2g - 2) dim V`;
* `nonempty_H1_orientable_equiv_of_card_eq_three`: `H¹(Π, A) ≃ (ℤ/3)^(2g - 2)` if `A` has three elements and `Π` acts
  through a surjection to a group in which some element acts on `A` by inversion;
* `nonempty_H1_orientable_equiv_of_card_eq_four`: `H¹(Π, A) ≃ (ℤ/2)^(4g - 4)` if `A` is a vector space over `𝔽₂` with
  four elements and `Π` acts through a surjection to a group that permutes the three nonzero elements of `A`
  transitively.

These are used for Theorem 15.6, where `A` is the center of a simply connected group of type `E₆` or `D₄`, and a group
of diagram automorphisms of order two (for `E₆`), three or six (for `D₄`) acts on it. In degree one the cohomology of
the surface with coefficients in the local system defined by `A` is `H¹(Π, A)`, the group of crossed homomorphisms
modulo the principal ones.

*Proof.*
* A crossed homomorphism is given by its values at the `2g` generators, and these satisfy one linear condition with
  values in `V`. The range of this condition is the kernel of `V → V_Π`. This is a theorem of TauCeti, and it gives
  `dim Z¹(Π, V) + dim V = 2g dim V + dim V_Π`. The principal crossed homomorphisms form a space of dimension
  `dim V - dim V^Π`. So `dim H¹(Π, V) + 2 dim V = 2g dim V + dim V^Π + dim V_Π`.
* If an element `γ` has no nonzero fixed vector in `V`, then there are no invariants, and `γ - 1` is surjective, so
  there are no coinvariants. This applies to the inversion of a group of order three.
* If the nonzero vectors are permuted transitively and there are at least two of them, then a nonzero invariant vector
  would be the only nonzero vector. The kernel of `V → V_Π` contains a nonzero vector `ρ γ v - v` and is stable, so it
  contains all vectors.
-/

@[expose] public section

open CategoryTheory Module Representation groupCohomology TauCeti TauCeti.SurfaceGroup

namespace Functoriality

/-! ### Representations without invariants and coinvariants -/

section Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- If some element of the group has no nonzero fixed vector, then the representation has no nonzero invariants. -/
theorem invariants_eq_bot_of_forall_eq_zero {γ : G} (hγ : ∀ v, ρ γ v = v → v = 0) : ρ.invariants = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun v hv ↦ hγ v (hv γ)

/-- If some element of the group has no nonzero fixed vector in a finite-dimensional representation, then the
representation has no nonzero coinvariants. -/
theorem subsingleton_coinvariants_of_forall_eq_zero [FiniteDimensional k V] {γ : G}
    (hγ : ∀ v, ρ γ v = v → v = 0) : Subsingleton ρ.Coinvariants := by
  -- `ρ γ - 1` is injective, hence surjective.
  have hinj : Function.Injective (ρ γ - LinearMap.id : V →ₗ[k] V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv ↦ hγ v (sub_eq_zero.1 hv)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
  obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj v
  exact (Coinvariants.mk_eq_zero ρ).2 (Coinvariants.sub_mem_ker γ w)

/-- A vector space with at least three elements has two different nonzero vectors. -/
private theorem exists_ne_zero_ne_zero_ne (hV : 3 ≤ ENat.card V) : ∃ v w : V, v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  have : Nontrivial V := (ENat.one_lt_card_iff_nontrivial V).1 (lt_of_lt_of_le (by norm_num) hV)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw, hwv⟩ := ENat.exists_ne_ne_of_three_le hV 0 v
  exact ⟨v, w, hv, hw, hwv.symm⟩

/-- If the group permutes the nonzero vectors transitively and there are at least two of them, then the representation
has no nonzero invariants. -/
theorem invariants_eq_bot_of_transitive (hρ : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ γ, ρ γ v = w) (hV : 3 ≤ ENat.card V) :
    ρ.invariants = ⊥ := by
  obtain ⟨v, w, hv, hw, hvw⟩ := exists_ne_zero_ne_zero_ne hV
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ by_contra fun hx0 ↦ hvw ?_
  -- All nonzero vectors are equal to the invariant vector `x`.
  obtain ⟨γ, rfl⟩ := hρ x v hx0 hv
  obtain ⟨γ', rfl⟩ := hρ x w hx0 hw
  rw [hx γ, hx γ']

/-- If the group permutes the nonzero vectors transitively and there are at least two of them, then the representation
has no nonzero coinvariants. -/
theorem subsingleton_coinvariants_of_transitive (hρ : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ γ, ρ γ v = w)
    (hV : 3 ≤ ENat.card V) : Subsingleton ρ.Coinvariants := by
  obtain ⟨v, w, hv, hw, hvw⟩ := exists_ne_zero_ne_zero_ne hV
  obtain ⟨γ, rfl⟩ := hρ v w hv hw
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, rfl⟩ := Coinvariants.mk_surjective ρ x
  rcases eq_or_ne u 0 with rfl | hu
  · exact map_zero _
  -- The class of `u` is the class of `ρ γ v - v`, a vector in the same orbit.
  obtain ⟨γ', rfl⟩ := hρ (ρ γ v - v) u (sub_ne_zero.2 hvw.symm) hu
  rw [Coinvariants.mk_self_apply]
  exact (Coinvariants.mk_eq_zero ρ).2 (Coinvariants.sub_mem_ker γ v)

end Representation

/-! ### The dimension of the first cohomology -/

section Dimension

variable {k : Type} [Field k] {g : ℕ}

/-- The crossed homomorphisms from the fundamental group of the closed orientable surface of genus `g` to a
finite-dimensional representation `V` without nonzero coinvariants form a space of dimension `(2g - 1) dim V`. -/
theorem finrank_cocycles₁_orientable_of_subsingleton_coinvariants {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k (Orientable g 0) V) [Subsingleton ρ.Coinvariants] :
    finrank k (cocycles₁ (Rep.of ρ)) = (2 * g - 1) * finrank k V := by
  have h := finrank_cocycles₁_orientable_add_finrank ρ
  rw [finrank_zero_of_subsingleton (M := ρ.Coinvariants), add_zero] at h
  rw [Nat.sub_mul, one_mul, ← h, Nat.add_sub_cancel]

variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k (Orientable g 0) V)

/-- The first cohomology of the fundamental group of the closed orientable surface of genus `g` with coefficients in a
finite-dimensional representation `V` without nonzero invariants and coinvariants has dimension `(2g - 2) dim V`. -/
theorem finrank_H1_orientable_of_subsingleton_coinvariants (hρ : ρ.invariants = ⊥) [Subsingleton ρ.Coinvariants] :
    finrank k (H1 (Rep.of ρ)) = (2 * g - 2) * finrank k V := by
  have h := finrank_H1_orientable_add_two_mul_finrank ρ
  rw [finrank_zero_of_subsingleton (M := ρ.Coinvariants), hρ, finrank_bot, add_zero, add_zero] at h
  rw [Nat.sub_mul, ← h, Nat.add_sub_cancel]

/-- The first cohomology of the fundamental group of the closed orientable surface of genus `g` with coefficients in a
finite-dimensional representation `V` over a field `k` without nonzero invariants and coinvariants is isomorphic to
`k ^ ((2g - 2) dim V)`. -/
theorem nonempty_H1_orientable_equiv_of_subsingleton_coinvariants (hρ : ρ.invariants = ⊥)
    [Subsingleton ρ.Coinvariants] {n : ℕ} (hn : (2 * g - 2) * finrank k V = n) :
    Nonempty (H1 (Rep.of ρ) ≃ₗ[k] (Fin n → k)) := by
  have : Module.Finite k (H1 (Rep.of ρ)) := .of_surjective (H1π (Rep.of ρ)).hom (H1π_surjective _)
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [finrank_H1_orientable_of_subsingleton_coinvariants ρ hρ, hn, finrank_fin_fun]

end Dimension

/-! ### The two cases of Theorem 15.6 -/

section Cases

variable {g : ℕ} {Δ : Type*} [Group Δ] {A : Type} [AddCommGroup A] (δ : Orientable g 0 →* Δ)

/-- **Coefficients of order three.** Let `Δ` act on a group `A` of order three such that some element of `Δ` acts by
inversion, and let the fundamental group `Π` of the closed orientable surface of genus `g` act through a surjection
`δ : Π → Δ`. Then `H¹(Π, A)` is isomorphic to `(ℤ/3)^(2g - 2)`. -/
theorem nonempty_H1_orientable_equiv_of_card_eq_three [Module (ZMod 3) A] (hA : Nat.card A = 3)
    (hδ : Function.Surjective δ) (ρ : Representation (ZMod 3) Δ A) (hρ : ∃ s, ∀ a, ρ s a = -a) :
    Nonempty (H1 (Rep.of (ρ.comp δ)) ≃ₗ[ZMod 3] (Fin (2 * g - 2) → ZMod 3)) := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have hrank : finrank (ZMod 3) A = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := A)
    rw [hA, Nat.card_zmod] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) (h.symm.trans (pow_one 3).symm)
  -- An element acting by inversion has no nonzero fixed vector, because the order of `A` is odd.
  obtain ⟨s, hs⟩ := hρ
  obtain ⟨γ, rfl⟩ := hδ s
  have hγ (a : A) (ha : (ρ.comp δ) γ a = a) : a = 0 := by
    have h : (2 : ZMod 3) • a = 0 := by
      rw [two_smul, ← sub_neg_eq_add, sub_eq_zero]
      exact (ha.symm.trans (hs a))
    exact (smul_eq_zero.1 h).resolve_left (by decide)
  have := subsingleton_coinvariants_of_forall_eq_zero (ρ.comp δ) hγ
  exact nonempty_H1_orientable_equiv_of_subsingleton_coinvariants (ρ.comp δ)
    (invariants_eq_bot_of_forall_eq_zero (ρ.comp δ) hγ) (by rw [hrank, mul_one])

/-- **Coefficients of order four.** Let `Δ` act on a group `A` of order four and exponent two such that the three
nonzero elements of `A` are permuted transitively, and let the fundamental group `Π` of the closed orientable surface of
genus `g` act through a surjection `δ : Π → Δ`. Then `H¹(Π, A)` is isomorphic to `(ℤ/2)^(4g - 4)`. -/
theorem nonempty_H1_orientable_equiv_of_card_eq_four [Module (ZMod 2) A] (hA : Nat.card A = 4)
    (hδ : Function.Surjective δ) (ρ : Representation (ZMod 2) Δ A)
    (hρ : ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ s, ρ s a = b) :
    Nonempty (H1 (Rep.of (ρ.comp δ)) ≃ₗ[ZMod 2] (Fin (4 * g - 4) → ZMod 2)) := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have hrank : finrank (ZMod 2) A = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A)
    rw [hA, Nat.card_zmod] at h
    exact Nat.pow_right_injective le_rfl (h.symm.trans (by decide : 4 = 2 ^ 2))
  have hδρ (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ γ, (ρ.comp δ) γ a = b := by
    obtain ⟨s, hs⟩ := hρ a b ha hb
    obtain ⟨γ, rfl⟩ := hδ s
    exact ⟨γ, hs⟩
  have hA' : 3 ≤ ENat.card A := by
    rw [ENat.card_eq_coe_natCard, hA]
    norm_num
  have := subsingleton_coinvariants_of_transitive (ρ.comp δ) hδρ hA'
  exact nonempty_H1_orientable_equiv_of_subsingleton_coinvariants (ρ.comp δ)
    (invariants_eq_bot_of_transitive (ρ.comp δ) hδρ hA') (by rw [hrank]; omega)

end Cases

end Functoriality
