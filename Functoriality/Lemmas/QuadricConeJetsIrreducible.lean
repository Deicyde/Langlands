/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.QuadricConeJets
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Jets of the quadric cone: irreducibility

Let `k` be an infinite field and let `m` be a natural number. The set `coneJets k m` consists of the triples `(T, B, C)`
of polynomials in `X` of degree less than `m` for which `T² + B C` is divisible by `X ^ m`. We show that this set is
irreducible of dimension `2 m`, and that the points for which `B` and `C` have nonzero constant coefficients are dense.

## Main statements

* `vanishingIdeal_coneJets`: the vanishing ideal of `coneJets k m` is the radical of the ideal of the equations. This
  holds over every infinite field, without the assumption that the field is algebraically closed.
* `isIrreducible_coneJets`: the set `coneJets k m` is irreducible in the Zariski topology.
* `closure_coneJets`: the solutions with nonzero constant coefficients of `B` and `C` are dense.
* `ringKrullDim_quotient_vanishingIdeal_coneJets`: the ring of polynomial functions on `coneJets k m` has dimension
  `2 m`.

## Proof

If the constant coefficient of `B` is nonzero, then `B` is invertible modulo `X ^ m`, and the solution has the form
`(β w, β, - β w²)` with `β = B` and `w = T / B`. So the solutions over extension fields of `k` with this property are
the values of a polynomial map on an affine space, and a polynomial `p` over `k` which vanishes at all solutions over
`k` with nonzero constant coefficients of `B` and `C` also vanishes at them. By symmetry the same is true for `C`. We
apply this to the generic points of the components of the scheme of the solutions, where the constant coefficients of
`B` and `C` are not both zero (`notMem_or_notMem_of_mem_minimalPrimes_coneJetsIdeal`). So `p` is contained in every
minimal prime ideal over the ideal of the equations.

These results are used for Theorem 39.14.
-/

@[expose] public section

open Polynomial (X ofFn)
open TauCeti Topology

namespace Functoriality

/-! ### The parametrization of an open subset -/

section Param

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Two polynomials are congruent modulo `X ^ m` if and only if their coefficients of degree less than `m` agree. -/
private theorem X_pow_dvd_sub_iff {p q : Polynomial R} : X ^ m ∣ p - q ↔ ∀ j : Fin m, p.coeff j = q.coeff j := by
  simp [Polynomial.X_pow_dvd_iff, sub_eq_zero, Fin.forall_iff]

/-- The coefficients of degree less than `m` of the polynomial `Polynomial.ofFn m v`. -/
private theorem coeff_ofFn [DecidableEq R] (v : Fin m → R) (j : Fin m) : (ofFn m v).coeff j = v j :=
  Polynomial.ofFn_coeff_eq_val_of_lt v j.2

open scoped Classical in
/-- The triple `(β w, β, - β w²)` for two polynomials `β` and `w`, with coefficients of degree less than `m`. -/
private noncomputable def param (β w : Fin m → R) (i : Fin 3 × Fin m) : R :=
  (![ofFn m β * ofFn m w, ofFn m β, -(ofFn m β * ofFn m w ^ 2)] i.1).coeff i.2

/-- The parametrization is compatible with ring homomorphisms. -/
private theorem comp_param (f : R →+* S) (β w : Fin m → R) : f ∘ param β w = param (f ∘ β) (f ∘ w) := by
  classical
  have h (v : Fin m → R) : (ofFn m v).map f = ofFn m (f ∘ v) := by
    simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.map_sum]
  ext ⟨r, j⟩
  simp only [Function.comp_apply, param, ← Polynomial.coeff_map]
  congr 1
  fin_cases r <;> simp [h]

/-- The second component of the parametrization. -/
private theorem param_one (β w : Fin m → R) (j : Fin m) : param β w (1, j) = β j := by
  classical exact coeff_ofFn β j

/-- The constant coefficient of the third component of the parametrization. -/
private theorem param_two_zero [NeZero m] (β w : Fin m → R) : param β w (2, 0) = -(β 0 * w 0 ^ 2) := by
  classical
  have h (v : Fin m → R) : (ofFn m v).coeff 0 = v 0 := coeff_ofFn v 0
  simp [param, Polynomial.coeff_zero_eq_eval_zero, ← h]

/-- The parametrization has values in the solutions of the equations. -/
private theorem X_pow_dvd_coneForm_param (β w : Fin m → R) : X ^ m ∣ coneForm (param β w) := by
  classical
  have h₀ : X ^ m ∣ ofFn m (fun j ↦ param β w (0, j)) - ofFn m β * ofFn m w :=
    X_pow_dvd_sub_iff.2 fun j ↦ by rw [coeff_ofFn]; simp [param]
  have h₂ : X ^ m ∣ ofFn m (fun j ↦ param β w (2, j)) - -(ofFn m β * ofFn m w ^ 2) :=
    X_pow_dvd_sub_iff.2 fun j ↦ by rw [coeff_ofFn]; simp [param]
  have : coneForm (param β w) = (ofFn m (fun j ↦ param β w (0, j)) - ofFn m β * ofFn m w) *
      (ofFn m (fun j ↦ param β w (0, j)) + ofFn m β * ofFn m w) +
        ofFn m β * (ofFn m (fun j ↦ param β w (2, j)) - -(ofFn m β * ofFn m w ^ 2)) := by
    simp only [coneForm, param_one]
    ring
  rw [this]
  exact dvd_add (h₀.mul_right _) (h₂.mul_left _)

/-- Over a field, every solution for which `B` has a nonzero constant coefficient is in the image of the
parametrization. -/
private theorem exists_param_eq {K : Type*} [Field K] [NeZero m] {x : Fin 3 × Fin m → K} (hx : X ^ m ∣ coneForm x)
    (h : x (1, 0) ≠ 0) : ∃ β w, param β w = x := by
  classical
  rw [coneForm] at hx
  set T := ofFn m fun j ↦ x (0, j)
  set B := ofFn m fun j ↦ x (1, j)
  set C := ofFn m fun j ↦ x (2, j)
  -- the polynomial `B` is invertible modulo `X ^ m`
  have hB : ¬ X ∣ B := by
    rw [Polynomial.X_dvd_iff]
    exact fun h₀ ↦ h ((coeff_ofFn (fun j ↦ x (1, j)) 0).symm.trans h₀)
  obtain ⟨v, u, huv⟩ := ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hB).pow_left (m := m)
  -- the quotient `w = T / B`
  let w : Fin m → K := fun j ↦ (u * T).coeff j
  obtain ⟨q, hq⟩ : X ^ m ∣ ofFn m w - u * T := X_pow_dvd_sub_iff.2 fun j ↦ coeff_ofFn w j
  obtain ⟨r, hr⟩ := hx
  have h₀ : B * ofFn m w - T = X ^ m * (B * q - v * T) := by linear_combination B * hq + T * huv
  have h₂ : -(B * ofFn m w ^ 2) - C =
      X ^ m * -(u * r + u * (B * q - v * T) * (B * ofFn m w + T) + v * (C + B * ofFn m w ^ 2)) := by
    linear_combination (C + B * ofFn m w ^ 2) * huv - u * hr - u * (B * ofFn m w + T) * h₀
  refine ⟨fun j ↦ x (1, j), w, funext fun ⟨i, j⟩ ↦ ?_⟩
  fin_cases i
  · exact (X_pow_dvd_sub_iff.1 ⟨_, h₀⟩ j).trans (coeff_ofFn _ j)
  · exact coeff_ofFn _ j
  · exact (X_pow_dvd_sub_iff.1 ⟨_, h₂⟩ j).trans (coeff_ofFn _ j)

end Param

/-! ### Vanishing of polynomials -/

section Vanishing

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {m : ℕ}

open MvPolynomial in
/-- The pullback of a polynomial under the parametrization. -/
private noncomputable def pullback : MvPolynomial (Fin 3 × Fin m) k →ₐ[k] MvPolynomial (Fin 2 × Fin m) k :=
  aeval (param (fun j ↦ X (0, j)) (fun j ↦ X (1, j)))

open MvPolynomial in
/-- The values of the pullback of a polynomial. -/
private theorem aeval_pullback (y : Fin 2 × Fin m → K) (p : MvPolynomial (Fin 3 × Fin m) k) :
    aeval y (pullback p) = aeval (param (fun j ↦ y (0, j)) (fun j ↦ y (1, j))) p := by
  have h : (fun i ↦ aeval y (param (fun j ↦ (X (0, j) : MvPolynomial (Fin 2 × Fin m) k)) (fun j ↦ X (1, j)) i)) =
      param (fun j ↦ y (0, j)) (fun j ↦ y (1, j)) := by
    refine (comp_param (aeval y : MvPolynomial (Fin 2 × Fin m) k →ₐ[k] K).toRingHom _ _).trans ?_
    congr 1 <;> ext j <;> simp
  rw [← h, pullback, comp_aeval_apply]

/-- If the pullback of a polynomial is zero, then the polynomial vanishes at all solutions over extension fields for
which `B` has a nonzero constant coefficient. -/
private theorem aeval_eq_zero_of_pullback_eq_zero [NeZero m] {p : MvPolynomial (Fin 3 × Fin m) k}
    (hp : pullback p = 0) {ξ : Fin 3 × Fin m → K} (hξ : X ^ m ∣ coneForm ξ) (h : ξ (1, 0) ≠ 0) :
    MvPolynomial.aeval ξ p = 0 := by
  obtain ⟨β, w, rfl⟩ := exists_param_eq hξ h
  have h₁ := aeval_pullback (fun i : Fin 2 × Fin m ↦ (![β i.2, w i.2] i.1)) p
  rw [hp, map_zero] at h₁
  exact h₁.symm

variable [Infinite k] [NeZero m] {p : MvPolynomial (Fin 3 × Fin m) k}

open MvPolynomial in
/-- Let `p` be a polynomial in the coordinates over an infinite field that vanishes at all solutions for which `B` and
`C` have nonzero constant coefficients. Then its pullback under the parametrization is zero. -/
private theorem pullback_eq_zero (hp : ∀ x ∈ coneJets k m, x (1, 0) ≠ 0 → x (2, 0) ≠ 0 → aeval x p = 0) :
    pullback p = 0 := by
  have h₀ : pullback p * (X (0, 0) * X (1, 0)) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_mul, map_mul, eval_X, eval_X, map_zero, ← aeval_eq_eval, aeval_pullback]
    by_cases hy : y (0, 0) * y (1, 0) = 0
    · rw [hy, mul_zero]
    · rw [mul_eq_zero, not_or] at hy
      rw [hp _ (X_pow_dvd_coneForm_param _ _), zero_mul]
      · rw [param_one]
        exact hy.1
      · rw [param_two_zero]
        exact neg_ne_zero.2 (mul_ne_zero hy.1 (pow_ne_zero 2 hy.2))
  exact (mul_eq_zero.1 h₀).resolve_right (mul_ne_zero (X_ne_zero _) (X_ne_zero _))

open MvPolynomial in
/-- Let `p` be a polynomial in the coordinates over an infinite field that vanishes at all solutions for which `B` and
`C` have nonzero constant coefficients. Then it also vanishes at all solutions over an extension field for which `B` or
`C` has a nonzero constant coefficient. -/
private theorem aeval_eq_zero (hp : ∀ x ∈ coneJets k m, x (1, 0) ≠ 0 → x (2, 0) ≠ 0 → aeval x p = 0)
    {ξ : Fin 3 × Fin m → K} (hξ : Polynomial.X ^ m ∣ coneForm ξ) (h : ξ (1, 0) ≠ 0 ∨ ξ (2, 0) ≠ 0) :
    aeval ξ p = 0 := by
  rcases h with h | h
  · exact aeval_eq_zero_of_pullback_eq_zero (pullback_eq_zero hp) hξ h
  · -- exchange `B` and `C`
    let σ (i : Fin 3 × Fin m) : Fin 3 × Fin m := (Equiv.swap 1 2 i.1, i.2)
    have hσ : (ξ ∘ σ) ∘ σ = ξ := by ext; simp [σ]
    rw [← hσ, ← aeval_rename]
    refine aeval_eq_zero_of_pullback_eq_zero (pullback_eq_zero fun x hx h₁ h₂ ↦ ?_) ((coneForm_swap ξ).symm ▸ hξ) h
    rw [aeval_rename]
    exact hp _ (show Polynomial.X ^ m ∣ _ from (coneForm_swap x).symm ▸ hx) h₂ h₁

/-- Let `p` be a polynomial in the coordinates over an infinite field that vanishes at all solutions for which `B` and
`C` have nonzero constant coefficients. Then a power of `p` is in the ideal of the equations. -/
private theorem mem_radical_coneJetsIdeal
    (hp : ∀ x ∈ coneJets k m, x (1, 0) ≠ 0 → x (2, 0) ≠ 0 → MvPolynomial.aeval x p = 0) :
    p ∈ (coneJetsIdeal k m).radical := by
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro Q hQ
  have := hQ.1.1
  -- the tautological solution over the field of fractions of the quotient by `Q`
  let L := FractionRing (MvPolynomial (Fin 3 × Fin m) k ⧸ Q)
  let f : MvPolynomial (Fin 3 × Fin m) k →ₐ[k] L :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin 3 × Fin m) k ⧸ Q) L).comp (Ideal.Quotient.mkₐ k Q)
  have hf (q : MvPolynomial (Fin 3 × Fin m) k) : f q = 0 ↔ q ∈ Q :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3 × Fin m) k ⧸ Q) L)).trans
      Ideal.Quotient.eq_zero_iff_mem
  rw [← hf, MvPolynomial.aeval_unique f]
  exact aeval_eq_zero hp ((coneJetsIdeal_le_ker_iff f.toRingHom).1 fun q hq ↦ (hf q).2 (hQ.1.2 hq))
    ((notMem_or_notMem_of_mem_minimalPrimes_coneJetsIdeal hQ).imp (hf _).not.2 (hf _).not.2)

end Vanishing

/-! ### The set of the solutions -/

section Jets

variable {k : Type*} [Field k] {m : ℕ}

/-- The set `coneJets k m` is closed in the Zariski topology. -/
theorem isClosed_coneJets : IsClosed[polynomialTopology _ k] (coneJets k m) := by
  rw [← zeroLocus_coneJetsIdeal]
  exact Set.isClosed_polynomialTopology_setOf_forall_eval_eq_zero _

/-- There is no condition for `m = 0`. -/
private theorem coneJets_zero : coneJets k 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ one_dvd _

variable [Infinite k]

/-- A polynomial that vanishes at all points of the affine space is zero. -/
private theorem vanishingIdeal_coneJets_zero : MvPolynomial.vanishingIdeal k (coneJets k 0) = ⊥ := by
  refine le_bot_iff.1 fun p hp ↦ ?_
  rw [coneJets_zero] at hp
  exact MvPolynomial.funext fun x ↦ (hp x trivial).trans (map_zero _).symm

/-- **The vanishing ideal of the jets of the quadric cone.** Over an infinite field, the polynomials that vanish on
`coneJets k m` are the polynomials with a power in the ideal `coneJetsIdeal k m` of the equations. -/
theorem vanishingIdeal_coneJets : MvPolynomial.vanishingIdeal k (coneJets k m) = (coneJetsIdeal k m).radical := by
  refine le_antisymm ?_ ?_
  · cases m with
    | zero => exact vanishingIdeal_coneJets_zero.trans_le bot_le
    | succ m => exact fun p hp ↦ mem_radical_coneJetsIdeal fun x hx _ _ ↦ hp x hx
  · rw [← zeroLocus_coneJetsIdeal]
    exact MvPolynomial.radical_le_vanishingIdeal_zeroLocus _

/-- The vanishing ideal of `coneJets k m` over an infinite field is a prime ideal. -/
theorem isPrime_vanishingIdeal_coneJets : (MvPolynomial.vanishingIdeal k (coneJets k m)).IsPrime := by
  cases m with
  | zero => exact vanishingIdeal_coneJets_zero (k := k) ▸ Ideal.isPrime_bot
  | succ m =>
    -- it is the kernel of the pullback under the parametrization
    have : MvPolynomial.vanishingIdeal k (coneJets k (m + 1)) = RingHom.ker (pullback (k := k)).toRingHom := by
      refine le_antisymm (fun p hp ↦ pullback_eq_zero fun x hx _ _ ↦ hp x hx) fun p hp ↦ ?_
      rw [vanishingIdeal_coneJets]
      exact mem_radical_coneJetsIdeal fun x hx h _ ↦ aeval_eq_zero_of_pullback_eq_zero hp hx h
    exact this ▸ RingHom.ker_isPrime _

/-- The solutions with nonzero constant coefficients of `B` and `C` are dense in the set of all solutions. -/
theorem closure_coneJets [NeZero m] :
    closure[polynomialTopology _ k] {x ∈ coneJets k m | x (1, 0) ≠ 0 ∧ x (2, 0) ≠ 0} = coneJets k m := by
  let := polynomialTopology (Fin 3 × Fin m) k
  refine (closure_minimal (Set.sep_subset _ _) isClosed_coneJets).antisymm ?_
  obtain ⟨S, hS⟩ := isClosed_polynomialTopology_iff.1
    (isClosed_closure (s := {x ∈ coneJets k m | x (1, 0) ≠ 0 ∧ x (2, 0) ≠ 0}))
  rw [hS]
  intro x hx p hp
  have h₁ : p ∈ (coneJetsIdeal k m).radical :=
    mem_radical_coneJetsIdeal fun y hy h₁ h₂ ↦ hS.subset (subset_closure ⟨hy, h₁, h₂⟩) p hp
  exact (vanishingIdeal_coneJets (k := k) (m := m)).symm.le h₁ x hx

/-- **Irreducibility of the jets of the quadric cone.** Over an infinite field, the set `coneJets k m` of the triples
`(T, B, C)` of polynomials of degree less than `m` with `T² + B C ≡ 0` modulo `X ^ m` is irreducible in the Zariski
topology. Used for Theorem 39.14. -/
theorem isIrreducible_coneJets : @IsIrreducible _ (polynomialTopology _ k) (coneJets k m) := by
  let := polynomialTopology (Fin 3 × Fin m) k
  let := polynomialTopology (Fin 2 × Fin m) k
  have := irreducibleSpace_polynomialTopology (σ := Fin 3 × Fin m) (R := k)
  have := irreducibleSpace_polynomialTopology (σ := Fin 2 × Fin m) (R := k)
  cases m with
  | zero => exact coneJets_zero (k := k) ▸ IrreducibleSpace.isIrreducible_univ _
  | succ m =>
    -- the set is the closure of the image of an open set under the parametrization
    let U : Set (Fin 2 × Fin (m + 1) → k) :=
      {y | MvPolynomial.eval y (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0)) ≠ 0}
    have hU : IsIrreducible U := ⟨⟨1, by simp [U]⟩, (PreirreducibleSpace.isPreirreducible_univ).open_subset
      (MvPolynomial.isOpen_polynomialTopology_eval_ne_zero _) (Set.subset_univ _)⟩
    let φ (y : Fin 2 × Fin (m + 1) → k) : Fin 3 × Fin (m + 1) → k := param (fun j ↦ y (0, j)) (fun j ↦ y (1, j))
    have hφ : Continuous φ := by
      refine continuous_polynomialTopology_of_polynomial φ fun i ↦ ⟨pullback (MvPolynomial.X i), fun y ↦ ?_⟩
      rw [← MvPolynomial.aeval_eq_eval, aeval_pullback, MvPolynomial.aeval_X]
    have h : φ '' U = {x ∈ coneJets k (m + 1) | x (1, 0) ≠ 0 ∧ x (2, 0) ≠ 0} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y (0, 0) ≠ 0 ∧ y (1, 0) ≠ 0 := by simpa [U] using hy
        exact ⟨X_pow_dvd_coneForm_param _ _, by simpa [φ, param_one] using hy'.1,
          by simpa [φ, param_two_zero] using hy'⟩
      · rintro ⟨hx, h₁, h₂⟩
        obtain ⟨β, w, rfl⟩ := exists_param_eq hx h₁
        rw [param_one] at h₁
        rw [param_two_zero] at h₂
        exact ⟨fun i ↦ ![β i.2, w i.2] i.1, by simp_all [U], rfl⟩
    rw [← closure_coneJets, ← h]
    exact (hU.image φ hφ.continuousOn).closure

/-- **Dimension of the set of jets of the quadric cone.** Over an infinite field, the ring of the polynomial functions
on the set `coneJets k m` has Krull dimension `2 m`. If `k` is algebraically closed, then this is the dimension of this
set as an algebraic variety. Used for Theorem 39.14. -/
theorem ringKrullDim_quotient_vanishingIdeal_coneJets :
    ringKrullDim (MvPolynomial (Fin 3 × Fin m) k ⧸ MvPolynomial.vanishingIdeal k (coneJets k m)) = (2 * m : ℕ) := by
  refine ringKrullDim_quotient_of_mem_minimalPrimes_coneJetsIdeal
    ⟨⟨isPrime_vanishingIdeal_coneJets, ?_⟩, fun Q hQ _ ↦ ?_⟩
  · exact Ideal.le_radical.trans vanishingIdeal_coneJets.ge
  · exact vanishingIdeal_coneJets.le.trans (hQ.1.radical_le_iff.2 hQ.2)

end Jets

end Functoriality
