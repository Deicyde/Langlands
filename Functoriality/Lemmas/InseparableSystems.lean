/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Derivation.BaseChange
public import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Critical points over the function field of a curve in characteristic two

Let `K` be a field of characteristic two with a derivation `d`, for example the function field of a curve with the
derivative with respect to a separating variable. A polynomial `P` over `K` describes a family of functions over the
curve. A point is critical if `P`, all partial derivatives of `P` and the polynomial `P^d` vanish there. Here `P^d`
arises from `P` by applying `d` to the coefficients (`coeffDerivation`).

Two such systems are solved here. The point may have coordinates in any extension field of `K`, and it turns out that
they lie in `K`.

* `critical_cubic_iff`: a polynomial in `x, y, w` with the leading part `δ (x w + y³ + ε r x² y)`, `δ ≠ 0`. The only
  fact about `K` that is needed is that every element with derivative `0` is a square.
* `critical_quadric_iff` and `critical_quadric_linear_iff`: polynomials with the leading part `g (y² + r x²)`. Here `K`
  has degree two over the field of its squares, and `r` has a nonzero derivative, so that `1, r` is a basis of `K` over
  the squares.

The function field `K` of a curve over a perfect field of characteristic two has degree two over the field of its
squares (`TauCeti.IsFunctionField.finrank_fieldRange_frobenius`). By `isSquare_of_derivation_eq_zero` every nonzero
derivation of such a field satisfies the hypothesis of the first system, too.

The systems are used for Theorems 24.6 and 26.2.
-/

@[expose] public section

open MvPolynomial

namespace Functoriality

/-! ### Derivations of the coefficients -/

section Coefficients

variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The derivation of the polynomial ring `A[X_i]` that applies a derivation `d` of `A` to every coefficient. For one
variable this is `mapCoeffsToPolynomial` in the file `RingTheory/Derivation/MapCoeffs.lean` of TauCeti. Newer versions
of that file also have the case of several variables, as `mapCoeffsToMvPolynomial`. -/
noncomputable def coeffDerivation (σ : Type*) (d : Derivation R A A) :
    Derivation R (MvPolynomial σ A) (MvPolynomial σ A) :=
  ((d.baseChange (MvPolynomial σ R)).restrictScalars R).conjAlgEquiv
    ((Algebra.TensorProduct.comm R (MvPolynomial σ R) A).trans ((algebraTensorAlgEquiv R A).restrictScalars R))

/-- The derivation `coeffDerivation σ d` applies `d` to the coefficient of a monomial. -/
theorem coeffDerivation_monomial (d : Derivation R A A) (m : σ →₀ ℕ) (a : A) :
    coeffDerivation σ d (monomial m a) = monomial m (d a) := by
  simp [coeffDerivation, smul_monomial]

/-- The coefficients of `coeffDerivation σ d p` are the values of `d` at the coefficients of `p`. -/
theorem coeff_coeffDerivation (d : Derivation R A A) (m : σ →₀ ℕ) (p : MvPolynomial σ A) :
    (coeffDerivation σ d p).coeff m = d (p.coeff m) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [coeffDerivation_monomial, coeff_monomial]
    split_ifs <;> simp

/-- The derivation `coeffDerivation σ d` extends `d`. -/
@[simp]
theorem coeffDerivation_C (d : Derivation R A A) (a : A) : coeffDerivation σ d (C a) = C (d a) :=
  coeffDerivation_monomial d 0 a

/-- The derivation `coeffDerivation σ d` vanishes on the variables. -/
@[simp]
theorem coeffDerivation_X (d : Derivation R A A) (i : σ) : coeffDerivation σ d (X i) = 0 := by
  rw [X, coeffDerivation_monomial, d.map_one_eq_zero, map_zero]

end Coefficients

variable {R K L : Type*} [CommRing R] [Field K] [CharP K 2] [Algebra R K] [Field L] [Algebra K L]

/-! ### Fields of degree two over their squares -/

/-- If a field `K` of characteristic two has degree two over the field of its squares and `r` is not a square, then
every element of `K` has the form `x² + r y²`. -/
theorem exists_eq_sq_add_mul_sq (h : Module.finrank (frobenius K 2).fieldRange K = 2) {r : K} (hr : ¬ IsSquare r)
    (a : K) : ∃ x y, a = x ^ 2 + r * y ^ 2 := by
  -- the elements `1` and `r` are linearly independent over the field of squares, so they form a basis
  have hli : LinearIndependent (frobenius K 2).fieldRange ![1, r] := by
    refine LinearIndependent.pair_iff.2 ?_
    rintro ⟨_, s, rfl⟩ ⟨_, t, rfl⟩ hst
    have hst : s ^ 2 + t ^ 2 * r = 0 := by simpa [Subfield.smul_def, frobenius_def] using hst
    have ht : t = 0 := by
      by_contra ht
      refine hr ⟨s / t, ?_⟩
      have : t ^ 2 * r = s ^ 2 := by rw [← CharTwo.add_eq_zero, add_comm, hst]
      field_simp
      linear_combination this
    subst ht
    simpa [Subtype.ext_iff, frobenius_def] using hst
  have ha : a ∈ Submodule.span (frobenius K 2).fieldRange (Set.range ![1, r]) := by
    rw [hli.span_eq_top_of_card_eq_finrank (by simp [h])]
    exact Submodule.mem_top
  rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at ha
  obtain ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩, rfl⟩ := ha
  exact ⟨x, y, by simp [Subfield.smul_def, frobenius_def, mul_comm]⟩

/-- In characteristic two the derivative of `x² + r y²` is `r' y²`. -/
private theorem map_sq_add_mul_sq (d : Derivation R K K) (r x y : K) : d (x ^ 2 + r * y ^ 2) = d r * y ^ 2 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (x ^ (2 - 1) * d x + r * (y ^ (2 - 1) * d y)) * h2

/-- If a field `K` of characteristic two has degree two over the field of its squares, then the elements on which a
nonzero derivation of `K` vanishes are squares. -/
theorem isSquare_of_derivation_eq_zero (h : Module.finrank (frobenius K 2).fieldRange K = 2) {d : Derivation R K K}
    (hd : d ≠ 0) {a : K} (ha : d a = 0) : IsSquare a := by
  by_contra hs
  refine hd (Derivation.ext fun c ↦ ?_)
  obtain ⟨x, y, rfl⟩ := exists_eq_sq_add_mul_sq h hs c
  rw [map_sq_add_mul_sq, ha, zero_mul, zero_apply]

/-! ### The two systems -/

/-- Let `K` be a field of characteristic two with a derivation `d` such that every element with derivative `0` is a
square. Let `P = f + b x + c y + g (y² + r x²) + δ (x w + y³ + ε r x² y)` with coefficients in `K` and `δ ≠ 0`. A point
`(x, y, w)` over an extension field `L` of `K` is a zero of `P`, of its three partial derivatives and of the polynomial
that arises by applying `d` to the coefficients, if and only if there is an element `Y` of `K` with `c / δ = Y²`,
`f = g Y²` and `(x, y, w) = (0, Y, b / δ)`.

So the system is solvable if and only if `c / δ` is a square `Y²` in `K` and `f = g Y²`, and then it has exactly one
solution, because `Y` is determined by `Y²`. Used for Theorems 24.6 and 26.2. -/
theorem critical_cubic_iff (d : Derivation R K K) (hd : ∀ a, d a = 0 → IsSquare a) {f b c g r δ ε : K} (hδ : δ ≠ 0)
    (v : Fin 3 → L) :
    let x : MvPolynomial (Fin 3) K := X 0
    let y : MvPolynomial (Fin 3) K := X 1
    let w : MvPolynomial (Fin 3) K := X 2
    let P := C f + C b * x + C c * y + C g * (y ^ 2 + C r * x ^ 2) + C δ * (x * w + y ^ 3 + C (ε * r) * x ^ 2 * y)
    aeval v P = 0 ∧ (∀ i, aeval v (pderiv i P) = 0) ∧ aeval v (coeffDerivation (Fin 3) d P) = 0 ↔
      ∃ Y : K, c / δ = Y ^ 2 ∧ f = g * Y ^ 2 ∧ v = ![0, algebraMap K L Y, algebraMap K L (b / δ)] := by
  intro x y w P
  obtain ⟨u, rfl⟩ : ∃ u, δ * u = c := ⟨c / δ, mul_div_cancel₀ c hδ⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = algebraMap K L := ⟨_, rfl⟩
  have hK : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2 : (2 : L) = 0 := by rw [← map_ofNat φ 2, hK, map_zero]
  have := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hδ' : φ δ ≠ 0 := (map_ne_zero _).2 hδ
  -- the values at the point `v`
  have e₀ : aeval v P = φ f + φ b * v 0 + φ δ * φ u * v 1 + φ g * (v 1 ^ 2 + φ r * v 0 ^ 2) +
      φ δ * (v 0 * v 2 + v 1 ^ 3 + φ ε * φ r * v 0 ^ 2 * v 1) := by simp [P, x, y, w, ← hφ]
  have e₁ : aeval v (pderiv 0 P) = φ b + φ δ * v 2 := by simp [P, x, y, w, ← hφ, h2]
  have e₂ : aeval v (pderiv 1 P) = φ δ * (φ u + v 1 ^ 2 + φ ε * φ r * v 0 ^ 2) := by
    simp only [P, x, y, w]
    simp [← hφ, h2]
    linear_combination φ δ * v 1 ^ 2 * h2
  have e₃ : aeval v (pderiv 2 P) = φ δ * v 0 := by simp [P, x, y, w, ← hφ]
  have e₄ : aeval v (coeffDerivation (Fin 3) d P) = φ (d f) + φ (d b) * v 0 + (φ (d δ) * φ u + φ δ * φ (d u)) * v 1 +
      φ (d g) * (v 1 ^ 2 + φ r * v 0 ^ 2) + φ g * φ (d r) * v 0 ^ 2 +
      φ (d δ) * (v 0 * v 2 + v 1 ^ 3 + φ ε * φ r * v 0 ^ 2 * v 1) +
      φ δ * (φ (d ε) * φ r + φ ε * φ (d r)) * v 0 ^ 2 * v 1 := by
    simp only [P, x, y, w]
    simp [← hφ]
    ring
  rw [mul_div_cancel_left₀ u hδ, Fin.forall_fin_succ, Fin.forall_fin_two, e₀, e₁, Fin.succ_zero_eq_one, e₂,
    Fin.succ_one_eq_two, e₃, e₄, ← hφ]
  clear e₀ e₁ e₂ e₃ e₄ P
  constructor
  · rintro ⟨h, ⟨hx, hy, hw⟩, h'⟩
    -- the partial derivatives give `x = 0` and `y² = u` with `u = c / δ`
    replace hw := (mul_eq_zero.1 hw).resolve_left hδ'
    replace hy : v 1 ^ 2 = φ u := by
      have := (mul_eq_zero.1 hy).resolve_left hδ'
      rw [hw] at this
      linear_combination this - φ u * h2
    rw [hw] at h h'
    -- the value gives `f = g u`
    have hf : f = g * u := by
      refine φ.injective ?_
      rw [map_mul]
      linear_combination h - (φ g + φ δ * v 1) * (hy + φ u * h2)
    subst hf
    -- the derivative of the coefficients gives `(g + δ y) u' = 0`
    have hd' : (φ g + φ δ * v 1) * φ (d u) = 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h'
      linear_combination h' - (φ (d g) + φ (d δ) * v 1) * (hy + φ u * h2)
    -- so `u` is the square of `g / δ`, or its derivative vanishes and it is a square, too
    obtain ⟨Y, rfl⟩ : ∃ Y, u = Y ^ 2 := by
      rcases mul_eq_zero.1 hd' with h₀ | h₀
      · refine ⟨g / δ, φ.injective ?_⟩
        rw [← hy, map_pow, CharTwo.sq_inj, map_div₀, eq_div_iff hδ']
        linear_combination h₀ - φ g * h2
      · obtain ⟨Y, hY⟩ := hd u ((map_eq_zero _).1 h₀)
        exact ⟨Y, hY.trans (sq Y).symm⟩
    refine ⟨Y, rfl, rfl, ?_⟩
    ext i
    fin_cases i
    · exact hw
    · exact CharTwo.sq_injective (hy.trans (map_pow _ _ _))
    · change v 2 = φ (b / δ)
      rw [map_div₀, eq_div_iff hδ']
      linear_combination hx - φ b * h2
  · rintro ⟨Y, rfl, rfl, rfl⟩
    have hY : d (Y ^ 2) = 0 := by rw [pow_two, Derivation.leibniz, smul_eq_mul, ← two_mul, hK, zero_mul]
    have hb : φ δ * φ (b / δ) = φ b := by rw [← map_mul, mul_div_cancel₀ b hδ]
    simp only [Matrix.cons_val, Derivation.leibniz, hY, map_add, map_mul, map_pow, smul_eq_mul, map_zero, hb]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · linear_combination (φ g * φ Y ^ 2 + φ δ * φ Y ^ 3) * h2
    · linear_combination φ b * h2
    · linear_combination φ δ * φ Y ^ 2 * h2
    · ring
    · linear_combination (φ (d g) * φ Y ^ 2 + φ (d δ) * φ Y ^ 3) * h2

omit [Algebra K L] in
/-- The equations of `critical_quadric_iff` in coordinates, for `f / g = b² + r a²`. -/
private theorem quadric_equations_iff (d : Derivation R K K) {g r a b : K} (hg : g ≠ 0) (hr : d r ≠ 0) (φ : K →+* L)
    (X Y : L) :
    φ (g * (b ^ 2 + r * a ^ 2)) + φ g * (Y ^ 2 + φ r * X ^ 2) = 0 ∧
      φ (d (g * (b ^ 2 + r * a ^ 2))) + φ (d g) * (Y ^ 2 + φ r * X ^ 2) + φ g * (φ (d r) * X ^ 2) = 0 ↔
      X = φ a ∧ Y = φ b := by
  have h2 : (2 : L) = 0 := by rw [← map_ofNat φ 2, CharTwo.two_eq_zero, map_zero]
  have := charP_of_injective_ringHom φ.injective 2
  have hg' : φ g ≠ 0 := (map_ne_zero _).2 hg
  have hr' : φ (d r) ≠ 0 := (map_ne_zero _).2 hr
  rw [Derivation.leibniz, map_sq_add_mul_sq]
  simp only [smul_eq_mul, map_add, map_mul, map_pow]
  constructor
  · rintro ⟨h₀, h₁⟩
    -- the value gives `Y² + r X² = f / g`, and then the derivative gives `X² = a²`
    have h₀' : Y ^ 2 + φ r * X ^ 2 = φ b ^ 2 + φ r * φ a ^ 2 := by
      refine mul_left_cancel₀ hg' ?_
      linear_combination h₀ - φ g * (φ b ^ 2 + φ r * φ a ^ 2) * h2
    have hX : X ^ 2 = φ a ^ 2 := by
      refine mul_left_cancel₀ (mul_ne_zero hg' hr') ?_
      linear_combination h₁ - φ (d g) * h₀' - (φ (d g) * (φ b ^ 2 + φ r * φ a ^ 2) + φ g * φ (d r) * φ a ^ 2) * h2
    exact ⟨CharTwo.sq_inj.1 hX, CharTwo.sq_inj.1 (by linear_combination h₀' - φ r * hX)⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination φ g * (φ b ^ 2 + φ r * φ a ^ 2) * h2
    · linear_combination (φ (d g) * (φ b ^ 2 + φ r * φ a ^ 2) + φ g * φ (d r) * φ a ^ 2) * h2

/-- The square roots of `(f / g)' / r'` and of `f / g + r (f / g)' / r'`. -/
private theorem exists_sqrt_quadric (h : Module.finrank (frobenius K 2).fieldRange K = 2) (d : Derivation R K K)
    {f g r : K} (hg : g ≠ 0) (hr : d r ≠ 0) : ∃ a b : K,
      a ^ 2 = d (f / g) / d r ∧ b ^ 2 = f / g + r * (d (f / g) / d r) ∧ f = g * (b ^ 2 + r * a ^ 2) := by
  have hsq : ¬ IsSquare r := by
    rintro ⟨s, rfl⟩
    exact hr (by simpa [sq] using map_sq_add_mul_sq d 0 s 0)
  obtain ⟨u, rfl⟩ : ∃ u, g * u = f := ⟨f / g, mul_div_cancel₀ f hg⟩
  -- write `f / g` as `b² + r a²`
  obtain ⟨b, a, rfl⟩ := exists_eq_sq_add_mul_sq h hsq u
  rw [mul_div_cancel_left₀ _ hg, map_sq_add_mul_sq, mul_div_cancel_left₀ _ hr]
  exact ⟨a, b, rfl, by linear_combination - r * a ^ 2 * CharTwo.two_eq_zero (R := K), rfl⟩

/-- Let `K` be a field of characteristic two that has degree two over the field of its squares, with a derivation `d`.
Let `Q = f + g (y² + r x²)` with `f, g, r` in `K`, `g ≠ 0` and `d r ≠ 0`. The elements `(f / g)' / r'` and
`f / g + r (f / g)' / r'` of `K` are squares, of `a` and of `b`. A point `(x, y)` over an extension field `L` of `K` is
a zero of `Q`, of its partial derivatives (which vanish identically) and of the polynomial that arises by applying `d`
to the coefficients, if and only if `(x, y) = (a, b)`. In particular the system has exactly one solution in `K²`.

Used for Theorems 24.6 and 26.2. -/
theorem critical_quadric_iff (h : Module.finrank (frobenius K 2).fieldRange K = 2) (d : Derivation R K K) {f g r : K}
    (hg : g ≠ 0) (hr : d r ≠ 0) :
    ∃ a b : K, a ^ 2 = d (f / g) / d r ∧ b ^ 2 = f / g + r * (d (f / g) / d r) ∧
      let x : MvPolynomial (Fin 2) K := X 0
      let y : MvPolynomial (Fin 2) K := X 1
      let Q := C f + C g * (y ^ 2 + C r * x ^ 2)
      ∀ v : Fin 2 → L, aeval v Q = 0 ∧ (∀ i, aeval v (pderiv i Q) = 0) ∧ aeval v (coeffDerivation (Fin 2) d Q) = 0 ↔
        v = ![algebraMap K L a, algebraMap K L b] := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_sqrt_quadric h d (f := f) hg hr
  refine ⟨a, b, ha, hb, ?_⟩
  intro x y Q v
  have h2 : (2 : MvPolynomial (Fin 2) K) = 0 := by rw [← map_ofNat C 2, CharTwo.two_eq_zero (R := K), map_zero]
  have e₁ (i) : pderiv i Q = 0 := by simp [Q, x, y, h2]
  have e₂ : coeffDerivation (Fin 2) d Q =
      C (d (g * (b ^ 2 + r * a ^ 2))) + C (d g) * (y ^ 2 + C r * x ^ 2) + C g * (C (d r) * x ^ 2) := by
    simp only [Q, x, y, map_add, Derivation.leibniz (coeffDerivation _ _), Derivation.leibniz_pow, coeffDerivation_C,
      coeffDerivation_X]
    simp
    ring
  have e : v = ![algebraMap K L a, algebraMap K L b] ↔ v 0 = algebraMap K L a ∧ v 1 = algebraMap K L b := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [e, ← quadric_equations_iff d hg hr]
  simp only [e₁, e₂, map_zero, implies_true, true_and]
  simp [Q, x, y]

/-- The system of `critical_quadric_iff` for `P = f + b₁ x + c₁ y + l w + g (y² + r x²)`, a polynomial in three
variables with additional linear terms. A critical point exists only if the coefficients `b₁, c₁, l` of the linear terms
vanish. Then the critical points are the points `(a, b, w)` with the same elements `a, b` of `K` as before and with `w`
arbitrary.

Used for Theorems 24.6 and 26.2. -/
theorem critical_quadric_linear_iff (h : Module.finrank (frobenius K 2).fieldRange K = 2) (d : Derivation R K K)
    {f g r : K} (hg : g ≠ 0) (hr : d r ≠ 0) :
    ∃ a b : K, a ^ 2 = d (f / g) / d r ∧ b ^ 2 = f / g + r * (d (f / g) / d r) ∧ ∀ (b₁ c₁ l : K) (v : Fin 3 → L),
      let x : MvPolynomial (Fin 3) K := X 0
      let y : MvPolynomial (Fin 3) K := X 1
      let w : MvPolynomial (Fin 3) K := X 2
      let P := C f + C b₁ * x + C c₁ * y + C l * w + C g * (y ^ 2 + C r * x ^ 2)
      aeval v P = 0 ∧ (∀ i, aeval v (pderiv i P) = 0) ∧ aeval v (coeffDerivation (Fin 3) d P) = 0 ↔
        (b₁ = 0 ∧ c₁ = 0 ∧ l = 0) ∧ v 0 = algebraMap K L a ∧ v 1 = algebraMap K L b := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_sqrt_quadric h d (f := f) hg hr
  refine ⟨a, b, ha, hb, fun b₁ c₁ l v ↦ ?_⟩
  intro x y w P
  have h2 : (2 : MvPolynomial (Fin 3) K) = 0 := by rw [← map_ofNat C 2, CharTwo.two_eq_zero (R := K), map_zero]
  -- the partial derivatives are the coefficients of the linear terms
  have e₁ : (∀ i, aeval v (pderiv i P) = 0) ↔ b₁ = 0 ∧ c₁ = 0 ∧ l = 0 := by
    simp [Fin.forall_fin_succ, P, x, y, w, h2]
  have e₂ : coeffDerivation (Fin 3) d P = C (d (g * (b ^ 2 + r * a ^ 2))) + C (d b₁) * x + C (d c₁) * y + C (d l) * w +
      C (d g) * (y ^ 2 + C r * x ^ 2) + C g * (C (d r) * x ^ 2) := by
    simp only [P, x, y, w, map_add, Derivation.leibniz (coeffDerivation _ _), Derivation.leibniz_pow, coeffDerivation_C,
      coeffDerivation_X]
    simp
    ring
  rw [e₁, e₂, ← quadric_equations_iff d hg hr, and_left_comm]
  refine and_congr_right ?_
  rintro ⟨rfl, rfl, rfl⟩
  simp [P, x, y, w]

end Functoriality
