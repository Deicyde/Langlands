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

/-- Let `B` be a vector space of dimension `n`. A module of dimension at most `2ⁿ` over the exterior algebra of `B` on
which the top exterior power does not act as zero is free of rank one. Used for Theorem 9.12. -/
theorem nonempty_linearEquiv_exteriorAlgebra {K B J : Type*} [Field K] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] [AddCommGroup J] [Module K J] [FiniteDimensional K J] [Module (ExteriorAlgebra K B) J]
    [IsScalarTower K (ExteriorAlgebra K B) J] (hdim : Module.finrank K J ≤ 2 ^ Module.finrank K B)
    (htop : ∃ ω ∈ ⋀[K]^(Module.finrank K B) B, ∃ x : J, ω • x ≠ 0) :
    Nonempty (J ≃ₗ[ExteriorAlgebra K B] ExteriorAlgebra K B) := by
  sorry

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
