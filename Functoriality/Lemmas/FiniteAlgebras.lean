/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Finite algebras and their modules

Small statements about finite algebras that the proof uses to identify a module or a finite scheme by a count of
dimensions.
-/

@[expose] public section

open MvPolynomial

namespace Functoriality

/-! ### An algebra of rank 27 -/

/-- The ideal `(u (y² + c u²), y (y² + c u²) + u¹²)` of the polynomial ring in `u = X 0` and `y = X 1`. -/
noncomputable def ideal27 {A : Type*} [CommRing A] (c : A) : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span {X 0 * (X 1 ^ 2 + C c * X 0 ^ 2), X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12}

/-- Over any commutative ring the algebra `A[u, y] / (u (y² + c u²), y (y² + c u²) + u¹²)` is free of rank `27`, with
the basis `1, y, y²` and `uᵃ, uᵃ y` for `1 ≤ a ≤ 12`. Used for Theorem 21.10. -/
theorem exists_basis_ideal27 {A : Type*} [CommRing A] (c : A) :
    ∃ b : Module.Basis (Fin 3 ⊕ Fin 12 × Fin 2) A (MvPolynomial (Fin 2) A ⧸ ideal27 c),
      (∀ j, b (.inl j) = Ideal.Quotient.mk _ (X 1 ^ (j : ℕ))) ∧
        ∀ a j, b (.inr (a, j)) = Ideal.Quotient.mk _ (X 0 ^ ((a : ℕ) + 1) * X 1 ^ (j : ℕ)) := by
  sorry

/-- Over a field the algebra of rank `27` is local, so it is the coordinate ring of a point of length `27`. Used for
Theorem 31.6. -/
theorem isLocalRing_quotient_ideal27 {k : Type*} [Field k] (c : k) :
    IsLocalRing (MvPolynomial (Fin 2) k ⧸ ideal27 c) := by
  sorry

/-! ### Modules over an exterior algebra -/

/-- A nonzero left ideal of the exterior algebra of a finite-dimensional vector space contains the top power. -/
private theorem mem_of_mem_exteriorPower_finrank {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] {I : Ideal (ExteriorAlgebra K B)} (hI : I ≠ ⊥) {ω : ExteriorAlgebra K B}
    (hω : ω ∈ ⋀[K]^(Module.finrank K B) B) : ω ∈ I := by
  obtain ⟨a, haI, ha⟩ := I.ne_bot_iff.1 hI
  -- The exterior algebra has the basis `e`, where `e s` is the ordered product of the vectors `b i` with `i ∈ s`.
  let b := Module.finBasis K B
  let e := b.ExteriorAlgebra
  -- The top exterior power is spanned by `e univ`, so it suffices to find `e univ` in `I`.
  obtain ⟨r, rfl⟩ : ∃ r : K, r • e Finset.univ = ω :=
    ⟨∑ t, (b.exteriorPower _).repr ⟨ω, hω⟩ t, by
      simpa [Finset.sum_smul] using congrArg Subtype.val ((b.exteriorPower _).sum_repr ⟨ω, hω⟩)⟩
  refine I.smul_of_tower_mem r ?_
  -- Let `s` be minimal among the index sets with a nonzero coordinate of `a`.
  obtain ⟨s, hs⟩ := exists_minimal_of_wellFoundedLT (e.repr a · ≠ 0) (Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 ha))
  -- In `e sᶜ * a` only the term of `s` is left, because `e sᶜ * e t = 0` unless `t ⊆ s`.
  have hmul : e sᶜ * a = e.repr a s • (e sᶜ * e s) := by
    conv_lhs => rw [← e.sum_repr a, Finset.mul_sum]
    simp only [mul_smul_comm]
    exact Fintype.sum_eq_single s fun t hts ↦ smul_eq_zero.2 <| or_iff_not_imp_left.2 fun h0 ↦
      ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨sᶜ, rfl⟩ ⟨t, rfl⟩ fun h ↦
        hts (hs.eq_of_le h0 (disjoint_compl_left_iff.1 h))
  -- Up to a nonzero factor this element of `I` is `e univ`.
  have h := I.mul_mem_left (e sᶜ) haI
  rw [hmul, I.smul_mem_iff hs.prop, ExteriorAlgebra.basis_mul_of_disjoint b ⟨sᶜ, rfl⟩ ⟨s, rfl⟩ disjoint_compl_left] at h
  simpa using h

/-- Let `B` be a vector space of dimension `n`. A module of dimension at most `2ⁿ` over the exterior algebra of `B` on
which the top exterior power does not act as zero is free of rank one. Used for Theorem 9.12. -/
theorem nonempty_linearEquiv_exteriorAlgebra {K B J : Type*} [Field K] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] [AddCommGroup J] [Module K J] [FiniteDimensional K J] [Module (ExteriorAlgebra K B) J]
    [IsScalarTower K (ExteriorAlgebra K B) J] (hdim : Module.finrank K J ≤ 2 ^ Module.finrank K B)
    (htop : ∃ ω ∈ ⋀[K]^(Module.finrank K B) B, ∃ x : J, ω • x ≠ 0) :
    Nonempty (J ≃ₗ[ExteriorAlgebra K B] ExteriorAlgebra K B) := by
  obtain ⟨ω, hω, x, hx⟩ := htop
  let f := LinearMap.toSpanSingleton (ExteriorAlgebra K B) J x
  -- The kernel of `a ↦ a • x` is a left ideal that does not contain `ω`, so it is zero.
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.1 (by_contra fun h ↦ hx (LinearMap.mem_ker.1 (mem_of_mem_exteriorPower_finrank h hω)))
  -- The exterior algebra has dimension `2 ^ n`, so the map is surjective too.
  have hsurj : Function.Surjective (f.restrictScalars K) := by
    refine LinearMap.range_eq_top.1 (Submodule.eq_of_le_of_finrank_le le_top ?_)
    rwa [finrank_top, LinearMap.finrank_range_of_inj (f := f.restrictScalars K) hinj,
      TauCeti.ExteriorAlgebra.finrank_eq_two_pow]
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

/-! ### Binary forms -/

/-- Let `p` and `q` be nonzero binary forms of degrees `e` and `f` without a common factor, and let `M` and `H` be
binary forms of the same degrees. If `M q` and `H p` agree at more than `e + f` points of the projective line, then `(M,
H)` is a multiple of `(p, q)`. Used for Theorem 26.14. -/
theorem exists_smul_eq_of_eval_eq {K : Type*} [Field K] {e f : ℕ} {p q M H : MvPolynomial (Fin 2) K} (hp : p ≠ 0)
    (hq : q ≠ 0) (hpq : IsRelPrime p q) (hpe : p.IsHomogeneous e) (hqf : q.IsHomogeneous f) (hM : M.IsHomogeneous e)
    (hH : H.IsHomogeneous f) (S : Finset (Projectivization K (Fin 2 → K))) (hS : e + f < S.card)
    (h : ∀ x ∈ S, eval x.rep (M * q) = eval x.rep (H * p)) : ∃ c : K, M = c • p ∧ H = c • q := by
  sorry

end Functoriality
