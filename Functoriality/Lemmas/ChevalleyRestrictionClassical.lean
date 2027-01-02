/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Classical Weyl-invariant rings and full-degree Chevalley restriction for `B_n`, `C_n`, `D_n`

For every natural number `n` and field `K` of characteristic different from `2` (`(2 : K) ≠ 0`,
matching the condition `¬ p ∣ |W|` since `2` divides `|W|` across all nontrivial classical root
systems), this file establishes the polynomial structure of the classical Weyl-invariant algebras
for types `B_n`, `C_n`, and `D_n`, together with all-degree surjectivity of Chevalley restriction
for the split classical Lie algebras `sp_{2n}(K)` (type `C_n`) and `so_{2n+1}(K)` (type `B_n`)
(supporting Theorem 4.8 Piece `4.8b`):

* **Part 1 — Hyperoctahedral Weyl group `W(B_n) = W(C_n)` invariants (`WeylBC`,
  `WeylBCInvariants`, `esymmSq`, `weylBCFreePolyEquiv`)**:
  defines the signed-permutation group `WeylBC n = (Fin n → Bool) ⋊ Equiv.Perm (Fin n)` and its
  action `X i ↦ ± X (σ i)` on `MvPolynomial (Fin n) K`, proves that a polynomial is
  `WeylBC n`-invariant if and only if it is an `S_n`-symmetric polynomial in `X_0^2, …, X_{n-1}^2`,
  proves generation by the squared elementary symmetric polynomials `esymmSq n K k` (`1 ≤ k ≤ n`),
  and constructs the Chevalley–Shephard–Todd `K`-algebra isomorphism
  `weylBCFreePolyEquiv : MvPolynomial (Fin n) K ≃ₐ[K] WeylBCInvariants n K`.
* **Part 2 — Even-signed Weyl group `W(D_n)` invariants (`WeylD`, `WeylDInvariants`, `pfaffDiag`,
  `existsUnique_weylD_decomp`, `weylDFreePolyEquiv`)**:
  defines `WeylD n ≤ WeylBC n` as the kernel of the total sign character `∏_i (-1)^{ε_i}`, proves
  that every `WeylD n`-invariant polynomial `f` (`n ≥ 1`) decomposes uniquely as
  `f = f_+ + pfaffDiag n K * f_-` with `f_+, f_- ∈ WeylBCInvariants n K` where
  `pfaffDiag n K = ∏ i : Fin n, X i` satisfies `(pfaffDiag n K)^2 = esymmSq n K n`, proves algebra
  generation by `pfaffDiag n K` together with `esymmSq n K 1, …, esymmSq n K (n - 1)`, and
  constructs the free polynomial isomorphism
  `weylDFreePolyEquiv : MvPolynomial (Fin n) K ≃ₐ[K] WeylDInvariants n K`.
* **Part 3 — All-degree surjectivity of Chevalley restriction for `sp_{2n}(K)` (type `C_n`) and
  `so_{2n+1}(K)` (type `B_n`)**:
  defines `sp_{2n}(K)` (`J X + Xᵀ J = 0` on `Fin n ⊕ Fin n`) and `so_{2n+1}(K)`
  (`S_odd X + Xᵀ S_odd = 0` on `(Fin n ⊕ Fin n) ⊕ Unit`) together with their split adjoint groups
  `SpGroup n K` and `SOOddGroup n K`, realizes `WeylBC n` inside both `SpGroup n K` and
  `SOOddGroup n K`, proves that the even characteristic-polynomial coefficients restrict on the
  diagonal Cartan subalgebras to `(-1)^k * esymmSq n K k`, and constructs explicit `K`-algebra
  sections proving all-degree surjectivity onto `WeylBCInvariants n K` both on ambient matrix
  polynomials and on the intrinsic Lie algebra coordinate rings.
-/

@[expose] public section

open scoped Matrix

namespace Functoriality

/-! ### Part 1: Hyperoctahedral Weyl group `W(B_n) = W(C_n)` invariants -/

section HyperoctahedralWeyl

/-- Multiplicative sign `±1` in `ℤˣ` attached to a Boolean flag (`false ↦ 1`, `true ↦ -1`). -/
def boolUnitSign (b : Bool) : ℤˣ :=
  if b then -1 else 1

@[simp]
theorem boolUnitSign_false : boolUnitSign false = 1 :=
  rfl

@[simp]
theorem boolUnitSign_true : boolUnitSign true = -1 :=
  rfl

@[simp]
theorem boolUnitSign_bne (a b : Bool) :
    boolUnitSign (a != b) = boolUnitSign a * boolUnitSign b := by
  cases a <;> cases b <;> rfl

@[simp]
theorem boolUnitSign_mul_self (b : Bool) : boolUnitSign b * boolUnitSign b = 1 := by
  cases b <;> rfl

/-- Ring-valued sign `(±1 : R)` attached to `b : Bool`. -/
def boolRingSign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

@[simp]
theorem boolRingSign_false (R : Type*) [Ring R] : boolRingSign R false = 1 :=
  rfl

@[simp]
theorem boolRingSign_true (R : Type*) [Ring R] : boolRingSign R true = -1 :=
  rfl

theorem boolRingSign_eq_unitCast (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b = ((boolUnitSign b : ℤ) : R) := by
  cases b <;> simp [boolRingSign, boolUnitSign]

@[simp]
theorem boolRingSign_bne (R : Type*) [Ring R] (a b : Bool) :
    boolRingSign R (a != b) = boolRingSign R a * boolRingSign R b := by
  cases a <;> cases b <;> simp [boolRingSign]

@[simp]
theorem boolRingSign_mul_self (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b * boolRingSign R b = 1 := by
  cases b <;> simp [boolRingSign]

@[simp]
theorem boolRingSign_sq (R : Type*) [Ring R] (b : Bool) :
    boolRingSign R b ^ 2 = 1 := by
  rw [sq, boolRingSign_mul_self]

/-- The hyperoctahedral Weyl group `W(B_n) = W(C_n) = (Fin n → Bool) ⋊ Equiv.Perm (Fin n)` of
signed permutations of `Fin n`, parameterized so that `w` sends `X i ↦ (-1)^{w.sign i} X (w.perm i)`
and `(w₁ * w₂)` acts as `(weylBCAlgHom w₁).comp (weylBCAlgHom w₂)`. -/
@[ext]
structure WeylBC (n : ℕ) where
  /-- Coordinate sign flips (`false` for `+1`, `true` for `-1`). -/
  sign : Fin n → Bool
  /-- Coordinate permutation in `Equiv.Perm (Fin n)`. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

/-- Canonical bijection between `WeylBC n` and `(Fin n → Bool) × Equiv.Perm (Fin n)`. -/
def weylBCEquivProd (n : ℕ) : WeylBC n ≃ (Fin n → Bool) × Equiv.Perm (Fin n) where
  toFun w := (w.sign, w.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeWeylBC (n : ℕ) : Fintype (WeylBC n) :=
  Fintype.ofEquiv _ (weylBCEquivProd n).symm

instance instGroupWeylBC (n : ℕ) : Group (WeylBC n) where
  one := ⟨fun _ ↦ false, 1⟩
  mul u v := ⟨fun i ↦ (v.sign i != u.sign (v.perm i)), u.perm * v.perm⟩
  inv u := ⟨fun i ↦ u.sign (u.perm⁻¹ i), u.perm⁻¹⟩
  mul_assoc u v w := WeylBC.ext
    (funext fun i ↦ by
      change ((w.sign i != (v.sign (w.perm i) != u.sign (v.perm (w.perm i)))) : Bool) =
        ((w.sign i != v.sign (w.perm i)) != u.sign ((v.perm * w.perm) i))
      rw [Equiv.Perm.mul_apply, Bool.bne_assoc])
    (mul_assoc u.perm v.perm w.perm)
  one_mul u := WeylBC.ext
    (funext fun i ↦ by change (u.sign i != false) = u.sign i; simp)
    (one_mul u.perm)
  mul_one u := WeylBC.ext
    (funext fun i ↦ by change (false != u.sign i) = u.sign i; simp)
    (mul_one u.perm)
  inv_mul_cancel u := WeylBC.ext
    (funext fun i ↦ by change (u.sign i != u.sign (u.perm⁻¹ (u.perm i))) = false; simp)
    (inv_mul_cancel u.perm)

namespace WeylBC

@[simp]
theorem one_sign {n : ℕ} (i : Fin n) : (1 : WeylBC n).sign i = false :=
  rfl

@[simp]
theorem one_perm {n : ℕ} : (1 : WeylBC n).perm = 1 :=
  rfl

@[simp]
theorem mul_sign {n : ℕ} (u v : WeylBC n) (i : Fin n) :
    (u * v).sign i = (v.sign i != u.sign (v.perm i)) :=
  rfl

@[simp]
theorem mul_perm {n : ℕ} (u v : WeylBC n) : (u * v).perm = u.perm * v.perm :=
  rfl

@[simp]
theorem inv_sign {n : ℕ} (u : WeylBC n) (i : Fin n) :
    (u⁻¹).sign i = u.sign (u.perm⁻¹ i) :=
  rfl

@[simp]
theorem inv_perm {n : ℕ} (u : WeylBC n) : (u⁻¹).perm = u.perm⁻¹ :=
  rfl

/-- Cardinality of the hyperoctahedral Weyl group: `|W(B_n)| = |W(C_n)| = 2^n * n!`. -/
theorem card (n : ℕ) : Fintype.card (WeylBC n) = 2 ^ n * Nat.factorial n := by
  rw [Fintype.card_congr (weylBCEquivProd n), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]

/-- Group embedding of pure permutations `Equiv.Perm (Fin n) →* WeylBC n`. -/
def ofPerm {n : ℕ} : Equiv.Perm (Fin n) →* WeylBC n where
  toFun σ := ⟨fun _ ↦ false, σ⟩
  map_one' := rfl
  map_mul' _ _ := WeylBC.ext (funext fun _ ↦ rfl) rfl

/-- Pure coordinate sign-change element of `WeylBC n` attached to `ε : Fin n → Bool`. -/
def ofSign {n : ℕ} (ε : Fin n → Bool) : WeylBC n :=
  ⟨ε, 1⟩

/-- The reflection in `WeylBC n` negating coordinate `j` and fixing all other coordinates. -/
def signFlip {n : ℕ} (j : Fin n) : WeylBC n :=
  ⟨fun i ↦ decide (i = j), 1⟩

@[simp]
theorem signFlip_mul_self {n : ℕ} (j : Fin n) :
    signFlip j * signFlip j = (1 : WeylBC n) :=
  WeylBC.ext
    (funext fun i ↦ by change (decide (i = j) != decide (i = j)) = false; simp)
    (one_mul 1)

@[simp]
theorem signFlip_inv {n : ℕ} (j : Fin n) : (signFlip j)⁻¹ = signFlip j :=
  inv_eq_of_mul_eq_one_right (signFlip_mul_self j)

end WeylBC

/-- Signed-permutation `K`-algebra endomorphism of `MvPolynomial (Fin n) K` attached to
`w : WeylBC n`, sending `X i ↦ (-1)^{w.sign i} * X (w.perm i)`. -/
noncomputable def weylBCAlgHom {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦
    MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i)

@[simp]
theorem weylBCAlgHom_X {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) (i : Fin n) :
    weylBCAlgHom K w (MvPolynomial.X i) =
      MvPolynomial.C (boolRingSign K (w.sign i)) * MvPolynomial.X (w.perm i) := by
  simp [weylBCAlgHom]

@[simp]
theorem weylBCAlgHom_C {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) (r : K) :
    weylBCAlgHom K w (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

@[simp]
theorem weylBCAlgHom_one {n : ℕ} (K : Type*) [CommRing K] :
    weylBCAlgHom K (1 : WeylBC n) = AlgHom.id K (MvPolynomial (Fin n) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem weylBCAlgHom_mul {n : ℕ} (K : Type*) [CommRing K] (u v : WeylBC n) :
    weylBCAlgHom K (u * v) = (weylBCAlgHom K u).comp (weylBCAlgHom K v) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, weylBCAlgHom_X, map_mul, weylBCAlgHom_C, WeylBC.mul_sign,
    WeylBC.mul_perm, Equiv.Perm.mul_apply, boolRingSign_bne]
  ring

/-- The `K`-algebra automorphism of `MvPolynomial (Fin n) K` induced by `w : WeylBC n`. -/
noncomputable def weylBCAlgEquiv {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (weylBCAlgHom K w) (weylBCAlgHom K w⁻¹)
    (by rw [← weylBCAlgHom_mul, mul_inv_cancel, weylBCAlgHom_one])
    (by rw [← weylBCAlgHom_mul, inv_mul_cancel, weylBCAlgHom_one])

@[simp]
theorem weylBCAlgHom_ofPerm {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    weylBCAlgHom K (WeylBC.ofPerm σ) = MvPolynomial.rename σ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [WeylBC.ofPerm]

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(B_n)}` of `WeylBC n`-invariant polynomials. -/
noncomputable def WeylBCInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w : WeylBC n, weylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

theorem mem_weylBCInvariants {n : ℕ} {K : Type*} [CommRing K] {f : MvPolynomial (Fin n) K} :
    f ∈ WeylBCInvariants n K ↔ ∀ w : WeylBC n, weylBCAlgHom K w f = f :=
  Iff.rfl

/-- Substitution homomorphism `Y_i ↦ X_i^2` embedding polynomials in the squared variables into
`MvPolynomial (Fin n) K`. -/
noncomputable def sqSubAlgHom (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.X i ^ 2

@[simp]
theorem sqSubAlgHom_X {n : ℕ} {K : Type*} [CommSemiring K] (i : Fin n) :
    sqSubAlgHom n K (MvPolynomial.X i) = MvPolynomial.X i ^ 2 := by
  simp [sqSubAlgHom]

/-- Doubling an exponent multi-index `d : Fin n →₀ ℕ` coordinatewise (`i ↦ 2 * d i`). -/
noncomputable def doubleExponents {n : ℕ} (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapRange (2 * ·) (Nat.mul_zero 2)

@[simp]
theorem doubleExponents_apply {n : ℕ} (d : Fin n →₀ ℕ) (i : Fin n) :
    doubleExponents d i = 2 * d i :=
  rfl

theorem doubleExponents_injective (n : ℕ) :
    Function.Injective (doubleExponents (n := n)) := by
  intro d₁ d₂ h
  ext i
  have hi := congrArg (fun e : Fin n →₀ ℕ ↦ e i) h
  dsimp [doubleExponents] at hi
  omega

@[simp]
theorem doubleExponents_zero (n : ℕ) : doubleExponents (0 : Fin n →₀ ℕ) = 0 := by
  ext i; simp

theorem doubleExponents_add {n : ℕ} (d₁ d₂ : Fin n →₀ ℕ) :
    doubleExponents (d₁ + d₂) = doubleExponents d₁ + doubleExponents d₂ := by
  ext i; simp [Nat.mul_add]

@[simp]
theorem doubleExponents_single {n : ℕ} (i : Fin n) (k : ℕ) :
    doubleExponents (Finsupp.single i k) = Finsupp.single i (2 * k) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Finsupp.single_eq_of_ne hji]

/-- On a monomial `monomial d r`, `sqSubAlgHom n K` doubles every variable exponent. -/
theorem sqSubAlgHom_monomial {n : ℕ} {K : Type*} [CommSemiring K]
    (d : Fin n →₀ ℕ) (r : K) :
    sqSubAlgHom n K (MvPolynomial.monomial d r) = MvPolynomial.monomial (doubleExponents d) r := by
  induction d using Finsupp.induction₂ with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | add_single i k d _ _ ih =>
    have hmul : MvPolynomial.monomial (d + Finsupp.single i k) r =
        MvPolynomial.monomial d r * (MvPolynomial.X i) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, map_mul, ih, map_pow, sqSubAlgHom_X, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, doubleExponents_add, doubleExponents_single]

@[simp]
theorem coeff_doubleExponents_sqSubAlgHom {n : ℕ} {K : Type*} [CommSemiring K]
    (g : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
    (sqSubAlgHom n K g).coeff (doubleExponents d) = g.coeff d := by
  induction g using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [sqSubAlgHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [(doubleExponents_injective n).eq_iff]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq]

/-- `sqSubAlgHom n K` is injective over every commutative semiring `K`. -/
theorem sqSubAlgHom_injective (n : ℕ) (K : Type*) [CommSemiring K] :
    Function.Injective (sqSubAlgHom n K) := by
  intro g₁ g₂ h
  ext d
  rw [← coeff_doubleExponents_sqSubAlgHom g₁ d, ← coeff_doubleExponents_sqSubAlgHom g₂ d, h]

/-- `sqSubAlgHom n K` commutes with every coordinate permutation `MvPolynomial.rename σ`. -/
theorem rename_sqSubAlgHom {n : ℕ} {K : Type*} [CommSemiring K]
    (σ : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) K) :
    MvPolynomial.rename σ (sqSubAlgHom n K g) = sqSubAlgHom n K (MvPolynomial.rename σ g) := by
  change ((MvPolynomial.rename σ).comp (sqSubAlgHom n K)) g =
    ((sqSubAlgHom n K).comp (MvPolynomial.rename σ)) g
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- Action of `weylBCAlgHom K w` on `sqSubAlgHom n K g`: all sign flips square to `1`, leaving
only the coordinate permutation `w.perm`. -/
theorem weylBCAlgHom_sqSubAlgHom {n : ℕ} {K : Type*} [CommRing K]
    (w : WeylBC n) (g : MvPolynomial (Fin n) K) :
    weylBCAlgHom K w (sqSubAlgHom n K g) = sqSubAlgHom n K (MvPolynomial.rename w.perm g) := by
  change ((weylBCAlgHom K w).comp (sqSubAlgHom n K)) g =
    ((sqSubAlgHom n K).comp (MvPolynomial.rename w.perm)) g
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [mul_pow, ← MvPolynomial.C_pow]

/-- Action of `weylBCAlgHom K (signFlip j)` on an arbitrary monomial `monomial m r`. -/
theorem weylBCAlgHom_signFlip_monomial {n : ℕ} {K : Type*} [CommRing K]
    (j : Fin n) (m : Fin n →₀ ℕ) (r : K) :
    weylBCAlgHom K (WeylBC.signFlip j) (MvPolynomial.monomial m r) =
      MvPolynomial.monomial m ((-1 : K) ^ (m j) * r) := by
  rw [weylBCAlgHom, MvPolynomial.aeval_monomial]
  have hK : (m.prod fun i k ↦ boolRingSign K (decide (i = j)) ^ k) = (-1 : K) ^ (m j) := by
    rw [Finsupp.prod]
    by_cases hmj : j ∈ m.support
    · rw [Finset.prod_eq_single j]
      · simp [boolRingSign]
      · intro i _ hij
        simp [hij, boolRingSign]
      · intro hnot
        exact (hnot hmj).elim
    · have h0 : m j = 0 := Finsupp.notMem_support_iff.1 hmj
      rw [h0, pow_zero]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hmj (h ▸ hi)
      simp [hij, boolRingSign]
  have hprod :
      (m.prod fun i k ↦
        (MvPolynomial.C (boolRingSign K ((WeylBC.signFlip j).sign i)) *
          MvPolynomial.X ((WeylBC.signFlip j).perm i)) ^ k) =
        MvPolynomial.C ((-1 : K) ^ (m j)) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    simp only [WeylBC.signFlip, Equiv.Perm.coe_one, id_eq, mul_pow, ← MvPolynomial.C_pow]
    rw [Finsupp.prod_mul,
      ← map_finsuppProd (MvPolynomial.C : K →+* MvPolynomial (Fin n) K), hK]
  rw [MvPolynomial.algebraMap_eq, hprod, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm r,
    MvPolynomial.C_mul_monomial, mul_one]

/-- Coefficient extraction after applying `weylBCAlgHom K (signFlip j)`. -/
@[simp]
theorem coeff_weylBCAlgHom_signFlip {n : ℕ} {K : Type*} [CommRing K]
    (j : Fin n) (f : MvPolynomial (Fin n) K) (m : Fin n →₀ ℕ) :
    (weylBCAlgHom K (WeylBC.signFlip j) f).coeff m = (-1 : K) ^ (m j) * f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [weylBCAlgHom_signFlip_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hme
    · subst hme; rfl
    · simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq, mul_add]

/-- Halving an exponent multi-index `m : Fin n →₀ ℕ` coordinatewise (`i ↦ m i / 2`). -/
noncomputable def halfExponents {n : ℕ} (m : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  m.mapRange (· / 2) (Nat.zero_div 2)

theorem doubleExponents_halfExponents {n : ℕ} {m : Fin n →₀ ℕ}
    (heven : ∀ i : Fin n, Even (m i)) :
    doubleExponents (halfExponents m) = m := by
  ext i
  obtain ⟨k, hk⟩ := heven i
  change 2 * (m i / 2) = m i
  omega

/-- Over any field `K` with `(2 : K) ≠ 0`, a polynomial `f : MvPolynomial (Fin n) K` is fixed by
all coordinate sign reflections `signFlip j` if and only if `f` lies in the image of
`sqSubAlgHom n K`. -/
theorem mem_range_sqSubAlgHom_iff_forall_signFlip {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (f : MvPolynomial (Fin n) K) :
    (∃ g : MvPolynomial (Fin n) K, sqSubAlgHom n K g = f) ↔
      ∀ j : Fin n, weylBCAlgHom K (WeylBC.signFlip j) f = f := by
  refine ⟨?_, fun hflip ↦ ?_⟩
  · rintro ⟨g, rfl⟩ j
    rw [weylBCAlgHom_sqSubAlgHom]
    simp [WeylBC.signFlip]
  · classical
    have heven : ∀ m ∈ f.support, ∀ j : Fin n, Even (m j) := by
      intro m hm j
      rw [MvPolynomial.mem_support_iff] at hm
      have hcoeff : (weylBCAlgHom K (WeylBC.signFlip j) f).coeff m = f.coeff m :=
        congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff m) (hflip j)
      rw [coeff_weylBCAlgHom_signFlip] at hcoeff
      rcases Nat.even_or_odd (m j) with hev | hodd
      · exact hev
      · rw [hodd.neg_one_pow, neg_one_mul] at hcoeff
        have h2c : (2 : K) * f.coeff m = 0 := by
          calc (2 : K) * f.coeff m
            _ = f.coeff m + f.coeff m := two_mul _
            _ = -f.coeff m + f.coeff m := by nth_rw 1 [← hcoeff]
            _ = 0 := neg_add_cancel _
        exact (hm ((mul_eq_zero.1 h2c).resolve_left h2)).elim
    let g : MvPolynomial (Fin n) K :=
      ∑ m ∈ f.support, MvPolynomial.monomial (halfExponents m) (f.coeff m)
    refine ⟨g, ?_⟩
    dsimp only [g]
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sqSubAlgHom_monomial, doubleExponents_halfExponents (heven m hm)]

/-- **Characterization of `W(B_n) = W(C_n)`-invariants via symmetric polynomials in `X_i^2`.**
Over any field `K` with `(2 : K) ≠ 0`, `f ∈ WeylBCInvariants n K` if and only if `f = g(X_0^2, …)`
for some `S_n`-symmetric polynomial `g ∈ MvPolynomial.symmetricSubalgebra (Fin n) K`. -/
theorem mem_weylBCInvariants_iff_exists_symmetric_sq {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {f : MvPolynomial (Fin n) K} :
    f ∈ WeylBCInvariants n K ↔
      ∃ g ∈ MvPolynomial.symmetricSubalgebra (Fin n) K, sqSubAlgHom n K g = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := (mem_range_sqSubAlgHom_iff_forall_signFlip h2 f).2
      fun j ↦ hf (WeylBC.signFlip j)
    refine ⟨g, fun σ ↦ ?_, rfl⟩
    apply sqSubAlgHom_injective n K
    rw [← rename_sqSubAlgHom, ← weylBCAlgHom_ofPerm]
    exact hf (WeylBC.ofPerm σ)
  · rintro ⟨g, hg, rfl⟩ w
    rw [weylBCAlgHom_sqSubAlgHom, hg w.perm]

/-- The `k`-th squared elementary symmetric polynomial
`e_k(X_0^2, …, X_{n-1}^2) = sqSubAlgHom n K (esymm (Fin n) K k)`. -/
noncomputable def esymmSq (n : ℕ) (K : Type*) [CommSemiring K] (k : ℕ) : MvPolynomial (Fin n) K :=
  sqSubAlgHom n K (MvPolynomial.esymm (Fin n) K k)

theorem esymmSq_eq_sqSubAlgHom (n : ℕ) (K : Type*) [CommSemiring K] (k : ℕ) :
    esymmSq n K k = sqSubAlgHom n K (MvPolynomial.esymm (Fin n) K k) :=
  rfl

@[simp]
theorem esymmSq_zero (n : ℕ) (K : Type*) [CommSemiring K] : esymmSq n K 0 = 1 := by
  simp [esymmSq]

/-- Every `esymmSq n K k` is invariant under the full hyperoctahedral Weyl group `WeylBC n` over
every commutative ring `K`. -/
theorem esymmSq_mem_weylBCInvariants (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    esymmSq n K k ∈ WeylBCInvariants n K := by
  intro w
  rw [esymmSq_eq_sqSubAlgHom, weylBCAlgHom_sqSubAlgHom,
    (MvPolynomial.esymm_isSymmetric (Fin n) K k) w.perm]

/-- The `K`-algebra homomorphism `MvPolynomial (Fin n) K →ₐ[K] WeylBCInvariants n K` sending
`X i` to `esymmSq n K (i + 1)` (`1 ≤ i + 1 ≤ n`). -/
noncomputable def esymmSqAlgHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] WeylBCInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨esymmSq n K (i.1 + 1), esymmSq_mem_weylBCInvariants n K (i.1 + 1)⟩

theorem coe_esymmSqAlgHom_apply {n : ℕ} {K : Type*} [CommRing K] (p : MvPolynomial (Fin n) K) :
    (esymmSqAlgHom n K p : MvPolynomial (Fin n) K) =
      sqSubAlgHom n K ((MvPolynomial.esymmAlgHom (Fin n) K n p).1) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, hp, hq, ← map_add, ← Subalgebra.coe_add, ← map_add]
  | mul_X p i hp =>
    rw [map_mul, Subalgebra.coe_mul, hp, map_mul, Subalgebra.coe_mul, map_mul]
    congr 1
    simp [esymmSqAlgHom, MvPolynomial.esymmAlgHom, esymmSq_eq_sqSubAlgHom]

/-- `esymmSqAlgHom n K` is injective over every commutative ring `K`. -/
theorem esymmSqAlgHom_injective (n : ℕ) (K : Type*) [CommRing K] :
    Function.Injective (esymmSqAlgHom n K) := by
  intro p₁ p₂ h
  have hval : (esymmSqAlgHom n K p₁ : MvPolynomial (Fin n) K) =
      (esymmSqAlgHom n K p₂ : MvPolynomial (Fin n) K) := congrArg Subtype.val h
  rw [coe_esymmSqAlgHom_apply, coe_esymmSqAlgHom_apply] at hval
  have hesymm := Subtype.ext (sqSubAlgHom_injective n K hval)
  exact (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).injective hesymm

/-- Over any field `K` with `(2 : K) ≠ 0`, `esymmSqAlgHom n K` is surjective onto
`WeylBCInvariants n K`. -/
theorem esymmSqAlgHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (esymmSqAlgHom n K) := by
  intro f
  obtain ⟨g, hg, hgf⟩ := (mem_weylBCInvariants_iff_exists_symmetric_sq h2).1 f.2
  let p := (MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).symm ⟨g, hg⟩
  refine ⟨p, Subtype.ext ?_⟩
  rw [coe_esymmSqAlgHom_apply]
  have hp : (MvPolynomial.esymmAlgHom (Fin n) K n p).1 = g :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).apply_symm_apply ⟨g, hg⟩)
  rw [hp, hgf]

/-- **Chevalley–Shephard–Todd theorem for `W(B_n) = W(C_n)`.** Over any field `K` with
`(2 : K) ≠ 0`, `esymmSqAlgHom n K` is a `K`-algebra isomorphism between the free polynomial
algebra `MvPolynomial (Fin n) K` and `WeylBCInvariants n K`. -/
noncomputable def weylBCFreePolyEquiv (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] WeylBCInvariants n K :=
  AlgEquiv.ofBijective (esymmSqAlgHom n K)
    ⟨esymmSqAlgHom_injective n K, esymmSqAlgHom_surjective n h2⟩

/-- **Algebra generation of `W(B_n) = W(C_n)`-invariants.** Over any field `K` with `(2 : K) ≠ 0`,
`WeylBCInvariants n K` is equal to the `K`-subalgebra generated by
`esymmSq n K 1, …, esymmSq n K n`. -/
theorem weylBCInvariants_eq_adjoin_esymmSq (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylBCInvariants n K =
      Algebra.adjoin K {esymmSq n K k | k ∈ Set.Icc 1 n} := by
  have himg (q : MvPolynomial (Fin n) K) :
      (esymmSqAlgHom n K q : MvPolynomial (Fin n) K) ∈
        Algebra.adjoin K {esymmSq n K k | k ∈ Set.Icc 1 n} := by
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add p q ihp ihq =>
      rw [map_add, Subalgebra.coe_add]
      exact Subalgebra.add_mem _ ihp ihq
    | mul_X p i ihp =>
      rw [map_mul, Subalgebra.coe_mul]
      refine Subalgebra.mul_mem _ ihp (Algebra.subset_adjoin ?_)
      exact ⟨i.1 + 1, ⟨by omega, by omega⟩, by simp [esymmSqAlgHom]⟩
  refine le_antisymm (fun f hf ↦ ?_) (Algebra.adjoin_le ?_)
  · obtain ⟨p, hp⟩ := esymmSqAlgHom_surjective n h2 ⟨f, hf⟩
    have hp_val : (esymmSqAlgHom n K p : MvPolynomial (Fin n) K) = f := congrArg Subtype.val hp
    exact hp_val ▸ himg p
  · rintro _ ⟨k, -, rfl⟩
    exact esymmSq_mem_weylBCInvariants n K k

end HyperoctahedralWeyl

/-! ### Part 2: Even-signed Weyl group `W(D_n)` invariants and Pfaffian parity decomposition -/

section EvenSignedWeyl

/-- Total sign character `WeylBC n →* ℤˣ` sending `w` to `∏ i : Fin n, (-1)^{w.sign i}`. -/
def totalSignHom (n : ℕ) : WeylBC n →* ℤˣ where
  toFun w := ∏ i : Fin n, boolUnitSign (w.sign i)
  map_one' := by simp
  map_mul' u v := by
    simp only [WeylBC.mul_sign, boolUnitSign_bne, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp v.perm (fun i ↦ boolUnitSign (u.sign i)), mul_comm]

@[simp]
theorem totalSignHom_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    totalSignHom n (WeylBC.ofPerm σ) = 1 := by
  simp [totalSignHom, WeylBC.ofPerm]

@[simp]
theorem totalSignHom_signFlip {n : ℕ} (j : Fin n) :
    totalSignHom n (WeylBC.signFlip j) = -1 := by
  dsimp [totalSignHom, WeylBC.signFlip]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

theorem prod_boolRingSign_eq_totalSignHom {n : ℕ} (R : Type*) [CommRing R] (w : WeylBC n) :
    (∏ i : Fin n, boolRingSign R (w.sign i)) = ((totalSignHom n w : ℤ) : R) := by
  simp only [boolRingSign_eq_unitCast]
  rw [← Int.cast_prod]
  congr 1
  exact (map_prod (Units.coeHom ℤ) (fun i ↦ boolUnitSign (w.sign i)) Finset.univ).symm

/-- The even-signed Weyl subgroup `W(D_n) ≤ W(B_n)` consisting of signed permutations with an even
number of sign flips (`totalSignHom n w = 1`). -/
def WeylD (n : ℕ) : Subgroup (WeylBC n) :=
  (totalSignHom n).ker

theorem mem_weylD {n : ℕ} {w : WeylBC n} :
    w ∈ WeylD n ↔ totalSignHom n w = 1 :=
  MonoidHom.mem_ker

/-- The `K`-subalgebra `K[X_0, …, X_{n-1}]^{W(D_n)}` of `WeylD n`-invariant polynomials. -/
noncomputable def WeylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) where
  carrier := {f | ∀ w ∈ WeylD n, weylBCAlgHom K w f = f}
  mul_mem' {a b} ha hb w hw := by rw [map_mul, ha w hw, hb w hw]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb w hw := by rw [map_add, ha w hw, hb w hw]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

theorem weylBCInvariants_le_weylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    WeylBCInvariants n K ≤ WeylDInvariants n K :=
  fun _ hf w _ ↦ hf w

/-- The Cartan Pfaffian product `∏ i : Fin n, X i` in `MvPolynomial (Fin n) K`. -/
noncomputable def pfaffDiag (n : ℕ) (K : Type*) [CommSemiring K] : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, MvPolynomial.X i

/-- Top elementary symmetric polynomial `esymm (Fin n) K n` equals `pfaffDiag n K`. -/
theorem esymm_self_eq_pfaffDiag (n : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial.esymm (Fin n) K n = pfaffDiag n K := by
  rw [MvPolynomial.esymm_eq_sum_monomial]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simpa [Finset.mem_powersetCard] using (Finset.card_eq_iff_eq_univ (s := s))
  rw [hpow, Finset.sum_singleton, pfaffDiag]
  have hmon : ∀ t : Finset (Fin n),
      (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin n) K)) =
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : K) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rw [hmon Finset.univ]

/-- The square of `pfaffDiag n K` is the top squared elementary symmetric polynomial
`esymmSq n K n`. -/
theorem pfaffDiag_sq_eq_esymmSq (n : ℕ) (K : Type*) [CommSemiring K] :
    pfaffDiag n K ^ 2 = esymmSq n K n := by
  rw [esymmSq_eq_sqSubAlgHom, esymm_self_eq_pfaffDiag, pfaffDiag, map_prod]
  simp [Finset.prod_pow]

/-- Under `weylBCAlgHom K w`, `pfaffDiag n K` transforms by the sign character `totalSignHom n w`. -/
theorem weylBCAlgHom_pfaffDiag {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    weylBCAlgHom K w (pfaffDiag n K) =
      MvPolynomial.C ((totalSignHom n w : ℤ) : K) * pfaffDiag n K := by
  rw [pfaffDiag, map_prod]
  simp only [weylBCAlgHom_X, Finset.prod_mul_distrib, ← map_prod, prod_boolRingSign_eq_totalSignHom]
  rw [Equiv.prod_comp w.perm MvPolynomial.X]

/-- `pfaffDiag n K` is invariant under the even-signed Weyl group `WeylD n`. -/
theorem pfaffDiag_mem_weylDInvariants (n : ℕ) (K : Type*) [CommRing K] :
    pfaffDiag n K ∈ WeylDInvariants n K := by
  intro w hw
  rw [weylBCAlgHom_pfaffDiag, mem_weylD.1 hw]
  simp

/-- The all-ones exponent multi-index `u = ∑ i : Fin n, single i 1` of `pfaffDiag n K`. -/
noncomputable def allOnesExponents (n : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i 1

@[simp]
theorem allOnesExponents_apply {n : ℕ} (i : Fin n) : allOnesExponents n i = 1 := by
  simp [allOnesExponents, Finsupp.single_apply]

theorem pfaffDiag_eq_monomial (n : ℕ) (K : Type*) [CommSemiring K] :
    pfaffDiag n K = MvPolynomial.monomial (allOnesExponents n) 1 := by
  rw [← esymm_self_eq_pfaffDiag, MvPolynomial.esymm_eq_sum_monomial]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simpa [Finset.mem_powersetCard] using (Finset.card_eq_iff_eq_univ (s := s))
  rw [hpow, Finset.sum_singleton]
  rfl

@[simp]
theorem coeff_add_allOnes_mul_pfaffDiag {n : ℕ} {K : Type*} [CommSemiring K]
    (g : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) :
    (pfaffDiag n K * g).coeff (d + allOnesExponents n) = g.coeff d := by
  rw [pfaffDiag_eq_monomial]
  induction g using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [MvPolynomial.monomial_mul_monomial, one_mul, add_comm (allOnesExponents n) e,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [add_left_inj]
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, hp, hq]

/-- Multiplication by `pfaffDiag n K` is injective over every commutative semiring `K`. -/
theorem mul_pfaffDiag_injective (n : ℕ) (K : Type*) [CommSemiring K] :
    Function.Injective (fun g : MvPolynomial (Fin n) K ↦ pfaffDiag n K * g) := by
  intro g₁ g₂ h
  dsimp only at h
  ext d
  rw [← coeff_add_allOnes_mul_pfaffDiag g₁ d, ← coeff_add_allOnes_mul_pfaffDiag g₂ d, h]

/-- Over a field `K` with `(2 : K) ≠ 0`, any polynomial `g` skew-symmetric under every single
coordinate sign flip `signFlip j` (`j : Fin n`) is divisible by `pfaffDiag n K`. -/
theorem exists_mul_pfaffDiag_of_forall_signFlip_neg {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {g : MvPolynomial (Fin n) K}
    (hskew : ∀ j : Fin n, weylBCAlgHom K (WeylBC.signFlip j) g = -g) :
    ∃ q : MvPolynomial (Fin n) K, pfaffDiag n K * q = g := by
  classical
  have hpos : ∀ m ∈ g.support, allOnesExponents n ≤ m := by
    intro m hm j
    rw [allOnesExponents_apply]
    by_contra hlt
    have hmj : m j = 0 := by omega
    rw [MvPolynomial.mem_support_iff] at hm
    have hc : (weylBCAlgHom K (WeylBC.signFlip j) g).coeff m = (-g).coeff m :=
      congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff m) (hskew j)
    rw [coeff_weylBCAlgHom_signFlip, hmj, pow_zero, one_mul, AddMonoidAlgebra.coeff_neg,
      neg_apply] at hc
    have h2c : (2 : K) * g.coeff m = 0 := by
      calc (2 : K) * g.coeff m
        _ = g.coeff m + g.coeff m := two_mul _
        _ = g.coeff m + (-g.coeff m) := by nth_rw 2 [hc]
        _ = 0 := add_neg_cancel _
    exact hm ((mul_eq_zero.1 h2c).resolve_left h2)
  refine ⟨∑ m ∈ g.support,
    MvPolynomial.monomial (m - allOnesExponents n) (g.coeff m), ?_⟩
  rw [pfaffDiag_eq_monomial, Finset.mul_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hpos m hm)]

/-- **Unique `W(B_n)` parity decomposition of `W(D_n)`-invariants (`n ≥ 1`).**
Over any field `K` with `(2 : K) ≠ 0` and for `0 < n`, every `f ∈ WeylDInvariants n K` decomposes
uniquely as `f = f_+ + pfaffDiag n K * f_-` with `f_+, f_- ∈ WeylBCInvariants n K`. -/
theorem existsUnique_weylD_decomp {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (f : MvPolynomial (Fin n) K) (hf : f ∈ WeylDInvariants n K) :
    ∃! pq : WeylBCInvariants n K × WeylBCInvariants n K,
      f = pq.1.1 + pfaffDiag n K * pq.2.1 := by
  let s₀ : WeylBC n := WeylBC.signFlip ⟨0, hn⟩
  have hs₀_sign : totalSignHom n s₀ = -1 := totalSignHom_signFlip ⟨0, hn⟩
  have hs₀_invol (p : MvPolynomial (Fin n) K) :
      weylBCAlgHom K s₀ (weylBCAlgHom K s₀ p) = p := by
    rw [← AlgHom.comp_apply, ← weylBCAlgHom_mul, WeylBC.signFlip_mul_self, weylBCAlgHom_one,
      AlgHom.id_apply]
  have hw_act (w : WeylBC n) :
      (totalSignHom n w = 1 → weylBCAlgHom K w f = f ∧
        weylBCAlgHom K w (weylBCAlgHom K s₀ f) = weylBCAlgHom K s₀ f) ∧
      (totalSignHom n w = -1 → weylBCAlgHom K w f = weylBCAlgHom K s₀ f ∧
        weylBCAlgHom K w (weylBCAlgHom K s₀ f) = f) := by
    refine ⟨fun hw1 ↦ ⟨hf w hw1, ?_⟩, fun hwm1 ↦ ⟨?_, ?_⟩⟩
    · have hconj : s₀ * w * s₀ ∈ WeylD n := by
        rw [mem_weylD, map_mul, map_mul, hs₀_sign, hw1]
        decide
      have hfix := hf (s₀ * w * s₀) hconj
      rw [weylBCAlgHom_mul, weylBCAlgHom_mul, AlgHom.comp_apply, AlgHom.comp_apply] at hfix
      have := congrArg (weylBCAlgHom K s₀) hfix
      rwa [hs₀_invol] at this
    · have hsw : s₀ * w ∈ WeylD n := by
        rw [mem_weylD, map_mul, hs₀_sign, hwm1]
        decide
      have hfix := hf (s₀ * w) hsw
      rw [weylBCAlgHom_mul, AlgHom.comp_apply] at hfix
      have := congrArg (weylBCAlgHom K s₀) hfix
      rwa [hs₀_invol] at this
    · have hws : w * s₀ ∈ WeylD n := by
        rw [mem_weylD, map_mul, hwm1, hs₀_sign]
        decide
      have hfix := hf (w * s₀) hws
      rwa [weylBCAlgHom_mul, AlgHom.comp_apply] at hfix
  let fPlus : MvPolynomial (Fin n) K := MvPolynomial.C (2 : K)⁻¹ * (f + weylBCAlgHom K s₀ f)
  let gMinus : MvPolynomial (Fin n) K := MvPolynomial.C (2 : K)⁻¹ * (f - weylBCAlgHom K s₀ f)
  have hfPlus_mem : fPlus ∈ WeylBCInvariants n K := by
    intro w
    dsimp only [fPlus]
    rw [map_mul, weylBCAlgHom_C, map_add]
    rcases Int.units_eq_one_or (totalSignHom n w) with hw1 | hwm1
    · obtain ⟨h1, h2⟩ := (hw_act w).1 hw1
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := (hw_act w).2 hwm1
      rw [h1, h2, add_comm]
  have hgMinus_trans (w : WeylBC n) :
      weylBCAlgHom K w gMinus = MvPolynomial.C ((totalSignHom n w : ℤ) : K) * gMinus := by
    dsimp only [gMinus]
    rw [map_mul, weylBCAlgHom_C, map_sub]
    rcases Int.units_eq_one_or (totalSignHom n w) with hw1 | hwm1
    · obtain ⟨h1, h2⟩ := (hw_act w).1 hw1
      rw [hw1, h1, h2]
      simp
    · obtain ⟨h1, h2⟩ := (hw_act w).2 hwm1
      rw [hwm1, h1, h2]
      simp
      ring
  obtain ⟨fMinus, hfMinus_mul⟩ := exists_mul_pfaffDiag_of_forall_signFlip_neg h2
    (g := gMinus) fun j ↦ by
      rw [hgMinus_trans (WeylBC.signFlip j), totalSignHom_signFlip]
      simp
  have hfMinus_mem : fMinus ∈ WeylBCInvariants n K := by
    intro w
    apply mul_pfaffDiag_injective n K
    dsimp only
    have hsign_sq :
        (MvPolynomial.C ((totalSignHom n w : ℤ) : K) : MvPolynomial (Fin n) K) *
          MvPolynomial.C ((totalSignHom n w : ℤ) : K) = 1 := by
      rw [← MvPolynomial.C_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, map_one]
    have hprod :
        MvPolynomial.C ((totalSignHom n w : ℤ) : K) *
            (pfaffDiag n K * weylBCAlgHom K w fMinus) =
          MvPolynomial.C ((totalSignHom n w : ℤ) : K) * (pfaffDiag n K * fMinus) := by
      calc MvPolynomial.C ((totalSignHom n w : ℤ) : K) *
              (pfaffDiag n K * weylBCAlgHom K w fMinus)
        _ = weylBCAlgHom K w (pfaffDiag n K) * weylBCAlgHom K w fMinus := by
            rw [weylBCAlgHom_pfaffDiag, mul_assoc]
        _ = weylBCAlgHom K w (pfaffDiag n K * fMinus) := (map_mul _ _ _).symm
        _ = weylBCAlgHom K w gMinus := by rw [hfMinus_mul]
        _ = MvPolynomial.C ((totalSignHom n w : ℤ) : K) * (pfaffDiag n K * fMinus) := by
            rw [hgMinus_trans, hfMinus_mul]
    calc pfaffDiag n K * weylBCAlgHom K w fMinus
      _ = (MvPolynomial.C ((totalSignHom n w : ℤ) : K) *
            MvPolynomial.C ((totalSignHom n w : ℤ) : K)) *
            (pfaffDiag n K * weylBCAlgHom K w fMinus) := by rw [hsign_sq, one_mul]
      _ = MvPolynomial.C ((totalSignHom n w : ℤ) : K) *
            (MvPolynomial.C ((totalSignHom n w : ℤ) : K) * (pfaffDiag n K * fMinus)) := by
            rw [mul_assoc, hprod]
      _ = pfaffDiag n K * fMinus := by rw [← mul_assoc, hsign_sq, one_mul]
  have hsum : f = fPlus + pfaffDiag n K * fMinus := by
    rw [hfMinus_mul]
    dsimp only [fPlus, gMinus]
    calc f
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * f := by rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ * ((1 + 1) * f) := by
          rw [MvPolynomial.C_mul, map_ofNat, mul_assoc]
          norm_num
      _ = MvPolynomial.C (2 : K)⁻¹ * (f + weylBCAlgHom K s₀ f) +
            MvPolynomial.C (2 : K)⁻¹ * (f - weylBCAlgHom K s₀ f) := by ring
  refine ⟨(⟨fPlus, hfPlus_mem⟩, ⟨fMinus, hfMinus_mem⟩), hsum, ?_⟩
  rintro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ h1
  have hs₀_p₁ : weylBCAlgHom K s₀ p₁ = p₁ := hp₁ s₀
  have hs₀_q₁ : weylBCAlgHom K s₀ q₁ = q₁ := hq₁ s₀
  have hs₀_pf : weylBCAlgHom K s₀ (pfaffDiag n K) = -pfaffDiag n K := by
    rw [weylBCAlgHom_pfaffDiag, hs₀_sign]
    simp
  have hs₀_f : weylBCAlgHom K s₀ f = p₁ - pfaffDiag n K * q₁ := by
    rw [h1, map_add, map_mul, hs₀_p₁, hs₀_pf, hs₀_q₁]
    ring
  have hp_eq : p₁ = fPlus := by
    dsimp only [fPlus]
    rw [hs₀_f, h1]
    calc p₁
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * p₁ := by rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ *
            ((p₁ + pfaffDiag n K * q₁) + (p₁ - pfaffDiag n K * q₁)) := by
          rw [MvPolynomial.C_mul, map_ofNat]
          ring
  have hq_eq : q₁ = fMinus := by
    apply mul_pfaffDiag_injective n K
    dsimp only
    rw [hfMinus_mul]
    dsimp only [gMinus]
    rw [hs₀_f, h1]
    calc pfaffDiag n K * q₁
      _ = MvPolynomial.C ((2 : K)⁻¹ * 2) * (pfaffDiag n K * q₁) := by
          rw [inv_mul_cancel₀ h2, map_one, one_mul]
      _ = MvPolynomial.C (2 : K)⁻¹ *
            ((p₁ + pfaffDiag n K * q₁) - (p₁ - pfaffDiag n K * q₁)) := by
          rw [MvPolynomial.C_mul, map_ofNat]
          ring
  exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)

/-- **Algebra generation of `W(D_n)`-invariants.** Over any field `K` with `(2 : K) ≠ 0` and for
every `n : ℕ`, `WeylDInvariants n K` is generated as a `K`-algebra by `pfaffDiag n K` together with
`esymmSq n K 1, …, esymmSq n K (n - 1)`. -/
theorem weylDInvariants_eq_adjoin (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylDInvariants n K =
      Algebra.adjoin K
        (insert (pfaffDiag n K) {esymmSq n K k | k ∈ Set.Icc 1 (n - 1)}) := by
  let S : Set (MvPolynomial (Fin n) K) :=
    insert (pfaffDiag n K) {esymmSq n K k | k ∈ Set.Icc 1 (n - 1)}
  have hBC_le : WeylBCInvariants n K ≤ Algebra.adjoin K S := by
    rw [weylBCInvariants_eq_adjoin_esymmSq n h2]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, ⟨hk1, hkn⟩, rfl⟩
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact Algebra.subset_adjoin (Or.inr ⟨k, ⟨hk1, by omega⟩, rfl⟩)
    · rw [← pfaffDiag_sq_eq_esymmSq]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inl rfl)) 2
  refine le_antisymm (fun f hf ↦ ?_) (Algebra.adjoin_le ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hf_bc : f ∈ WeylBCInvariants 0 K := fun w ↦ hf w (by simp [mem_weylD, totalSignHom])
      exact hBC_le hf_bc
    · obtain ⟨⟨p, q⟩, hpq, -⟩ := existsUnique_weylD_decomp hn h2 f hf
      rw [hpq]
      exact Subalgebra.add_mem _ (hBC_le p.2)
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl rfl)) (hBC_le q.2))
  · rintro _ (rfl | ⟨k, -, rfl⟩)
    · exact pfaffDiag_mem_weylDInvariants n K
    · exact weylBCInvariants_le_weylDInvariants n K (esymmSq_mem_weylBCInvariants n K k)

/-- Generator map for `W(D_n)`: sends `i : Fin n` to `esymmSq n K (i + 1)` for `i + 1 < n` and to
`pfaffDiag n K` for the top index `i + 1 = n`. -/
noncomputable def weylDGenerator (n : ℕ) (K : Type*) [CommRing K] (i : Fin n) :
    WeylDInvariants n K :=
  if i.1 + 1 < n then
    ⟨esymmSq n K (i.1 + 1),
      weylBCInvariants_le_weylDInvariants n K (esymmSq_mem_weylBCInvariants n K (i.1 + 1))⟩
  else
    ⟨pfaffDiag n K, pfaffDiag_mem_weylDInvariants n K⟩

/-- Canonical `K`-algebra homomorphism `MvPolynomial (Fin n) K →ₐ[K] WeylDInvariants n K` sending
the first `n - 1` variables to `esymmSq n K 1, …, esymmSq n K (n - 1)` and the last variable to
`pfaffDiag n K`. -/
noncomputable def weylDGeneratorAlgHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] WeylDInvariants n K :=
  MvPolynomial.aeval (weylDGenerator n K)

/-- Squaring only the last coordinate `Fin.last m` of `MvPolynomial (Fin (m + 1)) K`. -/
private noncomputable def sqLastVarAlgHom (m : ℕ) (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval fun i : Fin (m + 1) ↦
    if i = Fin.last m then MvPolynomial.X i ^ 2 else MvPolynomial.X i

private theorem weylDGeneratorAlgHom_comp_sqLastVar (m : ℕ) (K : Type*) [CommRing K]
    (p : MvPolynomial (Fin (m + 1)) K) :
    (weylDGeneratorAlgHom (m + 1) K (sqLastVarAlgHom m K p) : MvPolynomial (Fin (m + 1)) K) =
      (esymmSqAlgHom (m + 1) K p : MvPolynomial (Fin (m + 1)) K) := by
  change (((WeylDInvariants (m + 1) K).val.comp (weylDGeneratorAlgHom (m + 1) K)).comp
    (sqLastVarAlgHom m K)) p =
    ((WeylBCInvariants (m + 1) K).val.comp (esymmSqAlgHom (m + 1) K)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = Fin.last m
  · subst hi
    simp [sqLastVarAlgHom, weylDGeneratorAlgHom, weylDGenerator, esymmSqAlgHom,
      pfaffDiag_sq_eq_esymmSq]
  · have hlt : i.1 + 1 < m + 1 := by
      have hne : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
      omega
    simp [sqLastVarAlgHom, weylDGeneratorAlgHom, weylDGenerator, esymmSqAlgHom, hi, hlt]

private theorem exists_sqLastVar_even_odd_decomp (m : ℕ) (K : Type*) [CommSemiring K]
    (P : MvPolynomial (Fin (m + 1)) K) :
    ∃ pEven pOdd : MvPolynomial (Fin (m + 1)) K,
      P = sqLastVarAlgHom m K pEven + MvPolynomial.X (Fin.last m) * sqLastVarAlgHom m K pOdd := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    let q : ℕ := d (Fin.last m) / 2
    let dHalf : Fin (m + 1) →₀ ℕ :=
      d - Finsupp.single (Fin.last m) (d (Fin.last m)) + Finsupp.single (Fin.last m) q
    have hmon_sq :
        sqLastVarAlgHom m K (MvPolynomial.monomial dHalf r) =
          MvPolynomial.monomial
            (d - Finsupp.single (Fin.last m) (d (Fin.last m)) +
              Finsupp.single (Fin.last m) (2 * q)) r := by
      dsimp only [dHalf]
      set d₀ := d - Finsupp.single (Fin.last m) (d (Fin.last m))
      have hd₀_last : d₀ (Fin.last m) = 0 := by simp [d₀]
      have hsplit : MvPolynomial.monomial (d₀ + Finsupp.single (Fin.last m) q) r =
          MvPolynomial.monomial d₀ r * MvPolynomial.X (Fin.last m) ^ q := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have hfix : sqLastVarAlgHom m K (MvPolynomial.monomial d₀ r) =
          MvPolynomial.monomial d₀ r := by
        rw [sqLastVarAlgHom, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
          MvPolynomial.algebraMap_eq]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ Fin.last m := by
          rintro rfl
          exact (Finsupp.mem_support_iff.1 hi) hd₀_last
        simp [hne]
      have hX : sqLastVarAlgHom m K (MvPolynomial.X (Fin.last m)) =
          MvPolynomial.X (Fin.last m) ^ 2 := by
        simp [sqLastVarAlgHom]
      rw [hsplit, map_mul, hfix, map_pow, hX, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rcases Nat.even_or_odd (d (Fin.last m)) with hev | hodd
    · refine ⟨MvPolynomial.monomial dHalf r, 0, ?_⟩
      rw [map_zero, mul_zero, add_zero, hmon_sq]
      congr 2
      ext i
      by_cases hi : i = Fin.last m
      · subst hi
        obtain ⟨k, hk⟩ := hev
        simp [q]
        omega
      · simp [hi]
    · refine ⟨0, MvPolynomial.monomial dHalf r, ?_⟩
      rw [map_zero, zero_add, hmon_sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      congr 2
      ext i
      by_cases hi : i = Fin.last m
      · subst hi
        obtain ⟨k, hk⟩ := hodd
        simp [q]
        omega
      · simp [hi]
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨e₁, o₁, h₁⟩ := ih₁
    obtain ⟨e₂, o₂, h₂⟩ := ih₂
    exact ⟨e₁ + e₂, o₁ + o₂, by rw [h₁, h₂, map_add, map_add]; ring⟩

/-- **Chevalley–Shephard–Todd free polynomial isomorphism for `W(D_n)`.**
Over any field `K` with `(2 : K) ≠ 0` and for every `n : ℕ`, `weylDGeneratorAlgHom n K` is a
`K`-algebra isomorphism `MvPolynomial (Fin n) K ≃ₐ[K] WeylDInvariants n K`. -/
noncomputable def weylDFreePolyEquiv (n : ℕ) (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] WeylDInvariants n K :=
  AlgEquiv.ofBijective (weylDGeneratorAlgHom n K) <| by
    cases n with
    | zero =>
      refine ⟨fun p₁ p₂ h ↦ ?_, fun f ↦ ?_⟩
      · obtain ⟨c₁, rfl⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective p₁
        obtain ⟨c₂, rfl⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective p₂
        have hc : (algebraMap K (WeylDInvariants 0 K)) c₁ =
            (algebraMap K (WeylDInvariants 0 K)) c₂ := by
          simpa [AlgEquiv.symm_apply_eq] using h
        have hc_eq : c₁ = c₂ := (FaithfulSMul.algebraMap_injective K (MvPolynomial (Fin 0) K))
          (congrArg Subtype.val hc)
        rw [hc_eq]
      · obtain ⟨c, hc⟩ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective f.1
        refine ⟨MvPolynomial.C c, Subtype.ext ?_⟩
        simpa [← MvPolynomial.algebraMap_eq] using hc
    | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hlast_img :
          (weylDGeneratorAlgHom (m + 1) K (MvPolynomial.X (Fin.last m)) :
            MvPolynomial (Fin (m + 1)) K) = pfaffDiag (m + 1) K := by
        simp [weylDGeneratorAlgHom, weylDGenerator]
      refine ⟨(injective_iff_map_eq_zero (weylDGeneratorAlgHom (m + 1) K)).2 fun P hP ↦ ?_,
        fun f ↦ ?_⟩
      · obtain ⟨pEven, pOdd, hP_eq⟩ := exists_sqLastVar_even_odd_decomp m K P
        have hval : (weylDGeneratorAlgHom (m + 1) K P : MvPolynomial (Fin (m + 1)) K) = 0 :=
          congrArg Subtype.val hP
        rw [hP_eq, map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hlast_img,
          weylDGeneratorAlgHom_comp_sqLastVar, weylDGeneratorAlgHom_comp_sqLastVar] at hval
        have huniq := (existsUnique_weylD_decomp hn h2 0 (WeylDInvariants (m + 1) K).zero_mem).unique
          (y₁ := (esymmSqAlgHom (m + 1) K pEven, esymmSqAlgHom (m + 1) K pOdd))
          (y₂ := (0, 0)) hval.symm (by simp)
        have hpEven0 : pEven = 0 := esymmSqAlgHom_injective (m + 1) K (Prod.mk.inj huniq).1
        have hpOdd0 : pOdd = 0 := esymmSqAlgHom_injective (m + 1) K (Prod.mk.inj huniq).2
        rw [hP_eq, hpEven0, hpOdd0, map_zero, mul_zero, add_zero]
      · obtain ⟨⟨fPlus, fMinus⟩, hdecomp, -⟩ := existsUnique_weylD_decomp hn h2 f.1 f.2
        obtain ⟨pEven, hpEven⟩ := esymmSqAlgHom_surjective (m + 1) h2 fPlus
        obtain ⟨pOdd, hpOdd⟩ := esymmSqAlgHom_surjective (m + 1) h2 fMinus
        refine ⟨sqLastVarAlgHom m K pEven +
            MvPolynomial.X (Fin.last m) * sqLastVarAlgHom m K pOdd, Subtype.ext ?_⟩
        rw [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hlast_img,
          weylDGeneratorAlgHom_comp_sqLastVar, weylDGeneratorAlgHom_comp_sqLastVar,
          hpEven, hpOdd, ← hdecomp]

end EvenSignedWeyl

/-! ### Part 3: All-degree Chevalley restriction surjectivity for `sp_{2n}(K)` and `so_{2n+1}(K)` -/

section ClassicalMatrixInfrastructure

private theorem matrix_map_mul_ringHom {α : Type*} [Fintype α] {R S F : Type*}
    [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M * N).map f = M.map f * N.map f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrix_map_add_ringHom {α : Type*} [Fintype α] {R S F : Type*}
    [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (M N : Matrix α α R) :
    (M + N).map f = M.map f + N.map f := by
  ext i j
  simp

private theorem matrix_map_transpose {α : Type*} {R S : Type*}
    (f : R → S) (M : Matrix α α R) :
    Mᵀ.map f = (M.map f)ᵀ := by
  ext i j
  rfl

/-- Generic `ι × ι` matrix of coordinate variables `X (i, j)` over `K`. -/
noncomputable def genericIdxMatrix (ι K : Type*) [CommSemiring K] :
    Matrix ι ι (MvPolynomial (ι × ι) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[simp]
theorem genericIdxMatrix_apply {ι K : Type*} [CommSemiring K] (i j : ι) :
    genericIdxMatrix ι K i j = MvPolynomial.X (i, j) :=
  rfl

/-- Evaluation of `p : MvPolynomial (ι × ι) K` at a matrix `A : Matrix ι ι K`. -/
noncomputable def evalIdxMatrix {ι K : Type*} [CommSemiring K] (A : Matrix ι ι K) :
    MvPolynomial (ι × ι) K →ₐ[K] K :=
  MvPolynomial.aeval fun ij : ι × ι ↦ A ij.1 ij.2

@[simp]
theorem map_evalIdxMatrix_genericIdxMatrix {ι K : Type*} [CommSemiring K] (A : Matrix ι ι K) :
    (genericIdxMatrix ι K).map (evalIdxMatrix A) = A := by
  ext i j
  simp [genericIdxMatrix, evalIdxMatrix]

/-- Pullback of polynomial functions on `Matrix ι ι K` along `GL ι K`-conjugation
`A ↦ g * A * g⁻¹`. -/
noncomputable def idxConjAlgHom {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (g : GL ι K) : MvPolynomial (ι × ι) K →ₐ[K] MvPolynomial (ι × ι) K :=
  let G : Matrix ι ι (MvPolynomial (ι × ι) K) := (g : Matrix ι ι K).map MvPolynomial.C
  let Ginv : Matrix ι ι (MvPolynomial (ι × ι) K) := (↑g⁻¹ : Matrix ι ι K).map MvPolynomial.C
  MvPolynomial.aeval fun ij : ι × ι ↦ (G * genericIdxMatrix ι K * Ginv) ij.1 ij.2

theorem map_idxConjAlgHom_genericIdxMatrix {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (g : GL ι K) :
    (genericIdxMatrix ι K).map (idxConjAlgHom g) =
      (g : Matrix ι ι K).map MvPolynomial.C * genericIdxMatrix ι K *
        ((↑g⁻¹ : Matrix ι ι K).map MvPolynomial.C) := by
  ext i j
  simp [genericIdxMatrix, idxConjAlgHom]

@[simp]
theorem evalIdxMatrix_idxConjAlgHom {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (g : GL ι K) (A : Matrix ι ι K) (p : MvPolynomial (ι × ι) K) :
    evalIdxMatrix A (idxConjAlgHom g p) =
      evalIdxMatrix ((g : Matrix ι ι K) * A * (↑g⁻¹ : Matrix ι ι K)) p := by
  change (evalIdxMatrix A).comp (idxConjAlgHom g) p = _
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp [idxConjAlgHom, evalIdxMatrix, Matrix.mul_apply]

/-- Characteristic polynomial of `genericIdxMatrix ι K` is fixed by `idxConjAlgHom g` for every
`g : GL ι K`. -/
theorem map_idxConjAlgHom_charpoly {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (g : GL ι K) :
    (genericIdxMatrix ι K).charpoly.map (idxConjAlgHom g).toRingHom =
      (genericIdxMatrix ι K).charpoly := by
  rw [← Matrix.charpoly_map]
  change ((genericIdxMatrix ι K).map (idxConjAlgHom g)).charpoly = _
  rw [map_idxConjAlgHom_genericIdxMatrix, Matrix.charpoly_mul_comm, ← mul_assoc]
  have hinv : ((↑g⁻¹ : Matrix ι ι K).map (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K)) *
      ((g : Matrix ι ι K).map MvPolynomial.C) = 1 := by
    rw [← matrix_map_mul_ringHom, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [hinv, one_mul]

/-- Ambient `H`-conjugation-invariant subalgebra of `MvPolynomial (ι × ι) K` for any subgroup
`H ≤ GL ι K`. -/
noncomputable def AmbientGroupInvariants {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*)
    [CommRing K] (H : Subgroup (GL ι K)) : Subalgebra K (MvPolynomial (ι × ι) K) where
  carrier := {p | ∀ g ∈ H, idxConjAlgHom g p = p}
  mul_mem' {a b} ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  one_mem' _ _ := map_one _
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' r _ _ := AlgHom.commutes _ r

/-- Every coefficient of `(genericIdxMatrix ι K).charpoly` is invariant under every subgroup
`H ≤ GL ι K`. -/
theorem charpoly_coeff_mem_ambientGroupInvariants {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [CommRing K] (H : Subgroup (GL ι K)) (m : ℕ) :
    (genericIdxMatrix ι K).charpoly.coeff m ∈ AmbientGroupInvariants K H := by
  intro g _
  simpa [Polynomial.coeff_map] using
    congrArg (fun q : Polynomial (MvPolynomial (ι × ι) K) ↦ q.coeff m)
      (map_idxConjAlgHom_charpoly g)

/-- Conjugating `Matrix.diagonal d` by `τ.permMatrix R` permutes diagonal entries to `d ∘ τ`. -/
theorem permMatrix_conj_diag_gen {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (τ : Equiv.Perm α) (d : α → R) :
    τ.permMatrix R * Matrix.diagonal d * (τ⁻¹).permMatrix R = Matrix.diagonal (d ∘ τ) := by
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (τ j)]
  · rw [Finset.sum_eq_single (τ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, τ.injective.ne hij]
    · intro k _ hk
      simp [hk.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · intro k _ hk
    have hne : τ.symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq τ).1 h)
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

theorem transpose_permMatrix_eq_inv {α R : Type*} [DecidableEq α] [Semiring R]
    (τ : Equiv.Perm α) : (τ.permMatrix R)ᵀ = (τ⁻¹).permMatrix R := by
  ext i j
  simp only [Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Equiv.Perm.coe_inv]
  have heq : (τ j = i) ↔ (τ.symm i = j) :=
    ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  simp [heq]

private theorem coeff_comp_X_sq_two_mul {R : Type*} [CommSemiring R]
    (q : Polynomial R) (m : ℕ) :
    (q.comp (Polynomial.X ^ 2)).coeff (2 * m) = q.coeff m := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂]
  | monomial d r =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul,
      ← pow_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmd : m = d
    · subst hmd; simp
    · have h2 : 2 * m ≠ 2 * d := by omega
      simp [hmd, h2]

/-- Characteristic polynomial of `Matrix.diagonal (Sum.elim x (-x))` equals
`(∏ i : Fin n, (X - C (x i ^ 2))).comp (X ^ 2)`. -/
theorem charpoly_diagonal_sum_elim_neg {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (Matrix.diagonal (Sum.elim x (-x))).charpoly =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i ^ 2))).comp (Polynomial.X ^ 2) := by
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  rw [← Finset.prod_mul_distrib]
  have hfac (i : Fin n) :
      (Polynomial.X - Polynomial.C (x i)) * (Polynomial.X - Polynomial.C (-x i)) =
        (Polynomial.X - Polynomial.C (x i ^ 2)).comp (Polynomial.X ^ 2) := by
    rw [map_neg, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_pow]
    ring
  simp_rw [hfac]
  suffices ∀ s : Finset (Fin n),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i ^ 2)).comp (Polynomial.X ^ 2)) =
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i ^ 2))).comp (Polynomial.X ^ 2) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Polynomial.mul_comp, ih]

/-- For every `k ≤ n`, the `(2 * n - 2 * k)`-th coefficient of
`(Matrix.diagonal (Sum.elim X (-X))).charpoly` in `MvPolynomial (Fin n) K` equals
`(-1)^k * esymmSq n K k`. -/
theorem charpoly_diagonal_sum_elim_neg_coeff_even {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    (Matrix.diagonal
        (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
          (-(MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))).charpoly.coeff
      (2 * n - 2 * k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * esymmSq n K k := by
  have h2sub : 2 * n - 2 * k = 2 * (n - k) := (Nat.mul_sub_left_distrib 2 n k).symm
  rw [charpoly_diagonal_sum_elim_neg, h2sub, coeff_comp_X_sq_two_mul]
  let P : Polynomial (MvPolynomial (Fin n) K) :=
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  have hmap :
      (∏ i : Fin n,
          (Polynomial.X - Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ 2))) =
        P.map (sqSubAlgHom n K).toRingHom := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hmap, Polynomial.coeff_map]
  let s : Multiset (MvPolynomial (Fin n) K) := Finset.univ.val.map MvPolynomial.X
  have hcard : s.card = n := by simp [s]
  have hprod : P = (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    simp [P, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  have hPcoeff : P.coeff (n - k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * MvPolynomial.esymm (Fin n) K k := by
    rw [hprod, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hk,
      MvPolynomial.esymm_eq_multiset_esymm]
  change sqSubAlgHom n K (P.coeff (n - k)) = _
  rw [hPcoeff, map_mul, map_pow, map_neg, map_one, ← esymmSq_eq_sqSubAlgHom]

end ClassicalMatrixInfrastructure

section SymplecticChevalley

/-- Index type `Fin n ⊕ Fin n` for the standard `2n`-dimensional split symplectic and even
orthogonal representations. -/
abbrev SympIdx (n : ℕ) : Type :=
  Fin n ⊕ Fin n

/-- Standard split symplectic form matrix `J = !![0, I_n; -I_n, 0]` on `Fin n ⊕ Fin n`. -/
def sympFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem sympFormMatrix_transpose (n : ℕ) (R : Type*) [Ring R] :
    (sympFormMatrix n R)ᵀ = -sympFormMatrix n R := by
  simp [sympFormMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

theorem sympFormMatrix_mul_self (n : ℕ) (R : Type*) [Ring R] :
    sympFormMatrix n R * sympFormMatrix n R = -1 := by
  simp [sympFormMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

theorem map_sympFormMatrix {n : ℕ} {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) :
    (sympFormMatrix n R).map f = sympFormMatrix n S := by
  ext (i | i) (j | j)
  · simp [sympFormMatrix]
  · simp [sympFormMatrix, Matrix.one_apply, apply_ite f]
  · simp [sympFormMatrix, Matrix.one_apply, apply_ite f]
  · simp [sympFormMatrix]

/-- Membership predicate for the split symplectic Lie algebra `sp_{2n}(R)`:
`J * X + Xᵀ * J = 0`. -/
def IsSymplecticLie (n : ℕ) (R : Type*) [Ring R] (X : Matrix (SympIdx n) (SympIdx n) R) : Prop :=
  sympFormMatrix n R * X + Xᵀ * sympFormMatrix n R = 0

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The split symplectic Lie algebra `sp_{2n}(K)` as a `LieSubalgebra` of
`Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K`. -/
def spLieSubalgebra (n : ℕ) (K : Type*) [CommRing K] :
    LieSubalgebra K (Matrix (SympIdx n) (SympIdx n) K) where
  carrier := {X | IsSymplecticLie n K X}
  add_mem' {X Y} hX hY := by
    change sympFormMatrix n K * (X + Y) + (X + Y)ᵀ * sympFormMatrix n K = 0
    rw [mul_add, Matrix.transpose_add, add_mul, add_add_add_comm, hX, hY, add_zero]
  zero_mem' := by simp [IsSymplecticLie]
  smul_mem' r {X} hX := by
    change sympFormMatrix n K * (r • X) + (r • X)ᵀ * sympFormMatrix n K = 0
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change sympFormMatrix n K * (X * Y - Y * X) + (X * Y - Y * X)ᵀ * sympFormMatrix n K = 0
    have hJX : sympFormMatrix n K * X = -Xᵀ * sympFormMatrix n K := by
      have := eq_neg_of_add_eq_zero_left hX
      simpa using this
    have hJY : sympFormMatrix n K * Y = -Yᵀ * sympFormMatrix n K := by
      have := eq_neg_of_add_eq_zero_left hY
      simpa using this
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, mul_sub, sub_mul,
      ← mul_assoc (sympFormMatrix n K) X Y, hJX, mul_assoc (-Xᵀ) (sympFormMatrix n K) Y, hJY,
      ← mul_assoc (sympFormMatrix n K) Y X, hJY, mul_assoc (-Yᵀ) (sympFormMatrix n K) X, hJX]
    simp [mul_assoc]

/-- Diagonal Cartan matrix `diag(x_0, …, x_{n-1}, -x_0, …, -x_{n-1})` in `sp_{2n}(R)`. -/
def spDiagCartan {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.diagonal (Sum.elim x (-x))

theorem spDiagCartan_isSymplecticLie {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    IsSymplecticLie n R (spDiagCartan x) := by
  have hdiag : spDiagCartan x = Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x) := by
    ext (i | i) (j | j) <;> simp [spDiagCartan, Matrix.diagonal_apply]
  rw [IsSymplecticLie, hdiag, sympFormMatrix, Matrix.fromBlocks_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_neg, Matrix.diagonal_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp

/-- The split symplectic group `Sp_{2n}(K) ≤ GL (Fin n ⊕ Fin n) K` preserving `sympFormMatrix n K`. -/
def SpGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (SympIdx n) K) where
  carrier := {g | (g : Matrix _ _ K)ᵀ * sympFormMatrix n K * (g : Matrix _ _ K) = sympFormMatrix n K}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    calc ((g * h : GL (SympIdx n) K) : Matrix _ _ K)ᵀ * sympFormMatrix n K *
            ((g * h : GL (SympIdx n) K) : Matrix _ _ K)
      _ = (h : Matrix _ _ K)ᵀ *
            ((g : Matrix _ _ K)ᵀ * sympFormMatrix n K * (g : Matrix _ _ K)) *
            (h : Matrix _ _ K) := by
          rw [Units.val_mul, Matrix.transpose_mul]
          simp only [mul_assoc]
      _ = sympFormMatrix n K := by rw [hg, hh]
  inv_mem' {g} hg := by
    let ginv : Matrix (SympIdx n) (SympIdx n) K := ((g⁻¹ : GL (SympIdx n) K) : Matrix _ _ K)
    have h1 : ginvᵀ * (g : Matrix _ _ K)ᵀ = 1 := by
      dsimp only [ginv]
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    have h2 : (g : Matrix _ _ K) * ginv = 1 := by
      dsimp only [ginv]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change ginvᵀ * sympFormMatrix n K * ginv = sympFormMatrix n K
    calc ginvᵀ * sympFormMatrix n K * ginv
      _ = ginvᵀ * ((g : Matrix _ _ K)ᵀ * sympFormMatrix n K * (g : Matrix _ _ K)) * ginv := by
          nth_rw 1 [← hg]
      _ = (ginvᵀ * (g : Matrix _ _ K)ᵀ) * sympFormMatrix n K * ((g : Matrix _ _ K) * ginv) := by
          simp only [mul_assoc]
      _ = sympFormMatrix n K := by rw [h1, h2, one_mul, mul_one]

/-- Block-diagonal permutation unit `fromBlocks (σ.permMatrix K) 0 0 (σ.permMatrix K)` in
`GL (Fin n ⊕ Fin n) K`. -/
def sympPermGL {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) : GL (SympIdx n) K where
  val := (Equiv.Perm.sumCongr σ σ).permMatrix K
  inv := ((Equiv.Perm.sumCongr σ σ)⁻¹).permMatrix K
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem sympPermGL_mem_spGroup {n : ℕ} (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin n)) :
    sympPermGL K σ ∈ SpGroup n K := by
  have hblk : ((Equiv.Perm.sumCongr σ σ).permMatrix K : Matrix (SympIdx n) (SympIdx n) K) =
      Matrix.fromBlocks (σ.permMatrix K) 0 0 (σ.permMatrix K) := by
    ext (i | i) (j | j) <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  change ((Equiv.Perm.sumCongr σ σ).permMatrix K)ᵀ * sympFormMatrix n K *
    (Equiv.Perm.sumCongr σ σ).permMatrix K = sympFormMatrix n K
  rw [hblk, sympFormMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [← Matrix.permMatrix_mul, Matrix.permMatrix_one]

/-- Symplectic coordinate sign-flip matrix realizing `ε : Fin n → Bool` inside `Sp_{2n}(K)`. -/
def sympSignMatrix {n : ℕ} (R : Type*) [Ring R] (ε : Fin n → Bool) :
    Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i ↦ if ε i then 0 else 1)
    (Matrix.diagonal fun i ↦ if ε i then -1 else 0)
    (Matrix.diagonal fun i ↦ if ε i then 1 else 0)
    (Matrix.diagonal fun i ↦ if ε i then 0 else 1)

private theorem fromBlocks_eq_of_eq {m l R : Type*}
    {A₁ A₂ : Matrix m m R} {B₁ B₂ : Matrix m l R}
    {C₁ C₂ : Matrix l m R} {D₁ D₂ : Matrix l l R}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  subst hA hB hC hD; rfl

theorem sympSignMatrix_transpose_mul_self {n : ℕ} (R : Type*) [CommRing R] (ε : Fin n → Bool) :
    (sympSignMatrix R ε)ᵀ * sympSignMatrix R ε = 1 := by
  rw [sympSignMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)

theorem sympSignMatrix_mul_transpose_self {n : ℕ} (R : Type*) [CommRing R] (ε : Fin n → Bool) :
    sympSignMatrix R ε * (sympSignMatrix R ε)ᵀ = 1 := by
  rw [sympSignMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)

/-- Unit in `GL (Fin n ⊕ Fin n) K` attached to `sympSignMatrix K ε`. -/
def sympSignGL {n : ℕ} (K : Type*) [CommRing K] (ε : Fin n → Bool) : GL (SympIdx n) K where
  val := sympSignMatrix K ε
  inv := (sympSignMatrix K ε)ᵀ
  val_inv := sympSignMatrix_mul_transpose_self K ε
  inv_val := sympSignMatrix_transpose_mul_self K ε

theorem sympSignGL_mem_spGroup {n : ℕ} (K : Type*) [CommRing K] (ε : Fin n → Bool) :
    sympSignGL K ε ∈ SpGroup n K := by
  change (sympSignMatrix K ε)ᵀ * sympFormMatrix n K * sympSignMatrix K ε = sympFormMatrix n K
  rw [sympSignMatrix, sympFormMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_transpose, mul_zero, mul_one, mul_neg, add_zero, zero_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [neg_mul, Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one, Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)

theorem sympSignMatrix_conj_spDiagCartan {n : ℕ} {R : Type*} [CommRing R]
    (ε : Fin n → Bool) (x : Fin n → R) :
    sympSignMatrix R ε * spDiagCartan x * (sympSignMatrix R ε)ᵀ =
      spDiagCartan (fun i ↦ boolRingSign R (ε i) * x i) := by
  have hdiag (y : Fin n → R) :
      spDiagCartan y = Matrix.fromBlocks (Matrix.diagonal y) 0 0 (Matrix.diagonal (-y)) := by
    ext (i | i) (j | j) <;> simp [spDiagCartan, Matrix.diagonal_apply]
  rw [hdiag x, hdiag (fun i ↦ boolRingSign R (ε i) * x i), sympSignMatrix,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_transpose, mul_zero, add_zero, zero_add]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_mul_diagonal]
  refine fromBlocks_eq_of_eq ?_ ?_ ?_ ?_
  · rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp [boolRingSign])
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext fun i ↦ by cases ε i <;> simp)
  · rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      simp only [Pi.neg_apply]; cases ε i <;> simp [boolRingSign])

/-- Realization of an arbitrary hyperoctahedral Weyl element `w : WeylBC n` inside `Sp_{2n}(K)`. -/
def weylBCToSp {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) : SpGroup n K :=
  ⟨sympSignGL K w.sign * sympPermGL K w.perm,
    (SpGroup n K).mul_mem (sympSignGL_mem_spGroup K w.sign) (sympPermGL_mem_spGroup K w.perm)⟩

theorem weylBCToSp_conj_spDiagCartan {n : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) (w : WeylBC n) (x : Fin n → R) :
    ((weylBCToSp K w : GL (SympIdx n) K) : Matrix _ _ K).map f * spDiagCartan x *
      ((↑(weylBCToSp K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K).map f) =
      spDiagCartan (fun i ↦ f (boolRingSign K (w.sign i)) * x (w.perm i)) := by
  have hmapSign : (sympSignMatrix K w.sign).map f = sympSignMatrix R w.sign := by
    ext (i | i) (j | j) <;> simp [sympSignMatrix, Matrix.diagonal_apply, apply_ite f]
  have hval : ((weylBCToSp K w : GL (SympIdx n) K) : Matrix _ _ K).map f =
      sympSignMatrix R w.sign * (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R := by
    change (sympSignMatrix K w.sign * (Equiv.Perm.sumCongr w.perm w.perm).permMatrix K).map f = _
    rw [matrix_map_mul_ringHom, hmapSign]
    congr 1
    ext r c
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  have hinv : (↑(weylBCToSp K w : GL (SympIdx n) K)⁻¹ : Matrix _ _ K).map f =
      ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R * (sympSignMatrix R w.sign)ᵀ := by
    change (((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix K *
      (sympSignMatrix K w.sign)ᵀ).map f = _
    rw [matrix_map_mul_ringHom, matrix_map_transpose, hmapSign]
    congr 1
    ext r c
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  have hperm_conj :
      (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R * spDiagCartan x *
        ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R =
        spDiagCartan (x ∘ w.perm) := by
    rw [spDiagCartan, permMatrix_conj_diag_gen, spDiagCartan]
    congr 1
    ext (i | i) <;> rfl
  have hf_sign (i : Fin n) : f (boolRingSign K (w.sign i)) = boolRingSign R (w.sign i) := by
    cases w.sign i <;> simp [boolRingSign]
  rw [hval, hinv]
  calc (sympSignMatrix R w.sign * (Equiv.Perm.sumCongr w.perm w.perm).permMatrix R) *
          spDiagCartan x *
          (((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R * (sympSignMatrix R w.sign)ᵀ)
    _ = sympSignMatrix R w.sign *
          ((Equiv.Perm.sumCongr w.perm w.perm).permMatrix R * spDiagCartan x *
            ((Equiv.Perm.sumCongr w.perm w.perm)⁻¹).permMatrix R) *
          (sympSignMatrix R w.sign)ᵀ := by simp only [mul_assoc]
    _ = sympSignMatrix R w.sign * spDiagCartan (x ∘ w.perm) * (sympSignMatrix R w.sign)ᵀ := by
        rw [hperm_conj]
    _ = spDiagCartan (fun i ↦ f (boolRingSign K (w.sign i)) * x (w.perm i)) := by
        rw [sympSignMatrix_conj_spDiagCartan]
        simp_rw [hf_sign, Function.comp_apply]

/-- Ambient Cartan restriction `MvPolynomial (SympIdx n × SympIdx n) K →ₐ[K] MvPolynomial (Fin n) K`
evaluating at the generic diagonal symplectic Cartan matrix `spDiagCartan X`. -/
noncomputable def spAmbientRestrict (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (SympIdx n × SympIdx n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun ij : SympIdx n × SympIdx n ↦
    spDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) ij.1 ij.2

@[simp]
theorem map_spAmbientRestrict_genericIdxMatrix (n : ℕ) (K : Type*) [CommRing K] :
    (genericIdxMatrix (SympIdx n) K).map (spAmbientRestrict n K) =
      spDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
  ext i j
  simp [genericIdxMatrix, spAmbientRestrict]

/-- Restricting `idxConjAlgHom (weylBCToSp K w) p` to the diagonal symplectic Cartan subalgebra
applies `weylBCAlgHom K w`. -/
theorem spAmbientRestrict_idxConjAlgHom_weylBCToSp {n : ℕ} {K : Type*} [CommRing K]
    (w : WeylBC n) (p : MvPolynomial (SympIdx n × SympIdx n) K) :
    spAmbientRestrict n K (idxConjAlgHom (weylBCToSp K w).1 p) =
      weylBCAlgHom K w (spAmbientRestrict n K p) := by
  change ((spAmbientRestrict n K).comp (idxConjAlgHom (weylBCToSp K w).1)) p =
    ((weylBCAlgHom K w).comp (spAmbientRestrict n K)) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  have hmapC (M : Matrix (SympIdx n) (SympIdx n) K) :
      (M.map (MvPolynomial.C : K →+* MvPolynomial (SympIdx n × SympIdx n) K)).map
        (spAmbientRestrict n K) =
        M.map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) := by
    ext r c; simp [spAmbientRestrict]
  have hmat := congrArg (Matrix.map · (spAmbientRestrict n K))
    (map_idxConjAlgHom_genericIdxMatrix (weylBCToSp K w).1)
  rw [matrix_map_mul_ringHom, matrix_map_mul_ringHom, hmapC, hmapC,
    map_spAmbientRestrict_genericIdxMatrix,
    weylBCToSp_conj_spDiagCartan (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) w
      MvPolynomial.X] at hmat
  have hentry := congrFun₂ hmat i j
  simp only [Matrix.map_apply, genericIdxMatrix_apply] at hentry
  rw [AlgHom.comp_apply, hentry, AlgHom.comp_apply, spAmbientRestrict, MvPolynomial.aeval_X]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [spDiagCartan, Matrix.diagonal_apply, apply_ite (weylBCAlgHom K w)]

/-- Ambient `Sp_{2n}(K)`-invariant polynomials on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K`. -/
noncomputable abbrev SpAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (SympIdx n × SympIdx n) K) :=
  AmbientGroupInvariants K (SpGroup n K)

/-- **Well-definedness of `sp_{2n}` Chevalley restriction into `W(C_n)`-invariants.** -/
theorem spAmbientRestrict_mem_weylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {p : MvPolynomial (SympIdx n × SympIdx n) K} (hp : p ∈ SpAmbientInvariants n K) :
    spAmbientRestrict n K p ∈ WeylBCInvariants n K := by
  intro w
  rw [← spAmbientRestrict_idxConjAlgHom_weylBCToSp w p, hp (weylBCToSp K w).1 (weylBCToSp K w).2]

/-- The `k`-th even characteristic-polynomial coefficient `(charpoly X).coeff (2 * n - 2 * k)`
on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K`. -/
noncomputable def spCharpolyCoeffEven (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    MvPolynomial (SympIdx n × SympIdx n) K :=
  (genericIdxMatrix (SympIdx n) K).charpoly.coeff (2 * n - 2 * k)

theorem spCharpolyCoeffEven_mem_spAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    spCharpolyCoeffEven n K k ∈ SpAmbientInvariants n K :=
  charpoly_coeff_mem_ambientGroupInvariants K (SpGroup n K) (2 * n - 2 * k)

/-- **Part 3 characteristic-polynomial identity for `sp_{2n}(K)`**: for every `k ≤ n`,
`spCharpolyCoeffEven n K k` restricts on the diagonal symplectic Cartan subalgebra to
`(-1)^k * esymmSq n K k`. -/
@[simp]
theorem spAmbientRestrict_spCharpolyCoeffEven {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    spAmbientRestrict n K (spCharpolyCoeffEven n K k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * esymmSq n K k := by
  have hchar :
      (genericIdxMatrix (SympIdx n) K).charpoly.map (spAmbientRestrict n K).toRingHom =
        (spDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (map_spAmbientRestrict_genericIdxMatrix n K)
  have hcoeff := congrArg
    (fun q : Polynomial (MvPolynomial (Fin n) K) ↦ q.coeff (2 * n - 2 * k)) hchar
  simp only [Polynomial.coeff_map] at hcoeff
  exact hcoeff.trans (charpoly_diagonal_sum_elim_neg_coeff_even hk)

/-- Defining linear relation polynomials `(J * X + Xᵀ * J)_{i, j}` cutting out `sp_{2n}(K)`. -/
noncomputable def spRelPoly (n : ℕ) (K : Type*) [CommRing K] (ij : SympIdx n × SympIdx n) :
    MvPolynomial (SympIdx n × SympIdx n) K :=
  (((sympFormMatrix n K).map
      (MvPolynomial.C : K →+* MvPolynomial (SympIdx n × SympIdx n) K)) *
      genericIdxMatrix (SympIdx n) K +
    (genericIdxMatrix (SympIdx n) K)ᵀ *
      ((sympFormMatrix n K).map
        (MvPolynomial.C : K →+* MvPolynomial (SympIdx n × SympIdx n) K))) ij.1 ij.2

/-- Defining ideal of `sp_{2n}(K)` inside `MvPolynomial (SympIdx n × SympIdx n) K`. -/
noncomputable def spDefiningIdeal (n : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (SympIdx n × SympIdx n) K) :=
  Ideal.span (Set.range (spRelPoly n K))

/-- Intrinsic affine coordinate ring `K[sp_{2n}]` of the split symplectic Lie algebra. -/
abbrev SpLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (SympIdx n × SympIdx n) K ⧸ spDefiningIdeal n K

/-- Pointwise evaluation of a polynomial function `f : SpLieCoordRing n K` at any matrix
`X ∈ sp_{2n}(K)`. -/
noncomputable def evalSpMatrix {n : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (SympIdx n) (SympIdx n) K) (hX : IsSymplecticLie n K X) :
    SpLieCoordRing n K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (spDefiningIdeal n K) (evalIdxMatrix X) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (evalIdxMatrix X).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        change evalIdxMatrix X (spRelPoly n K (i, j)) = 0
        have hmat :
            (((sympFormMatrix n K).map MvPolynomial.C) * genericIdxMatrix (SympIdx n) K +
              (genericIdxMatrix (SympIdx n) K)ᵀ * ((sympFormMatrix n K).map MvPolynomial.C)).map
            (evalIdxMatrix X) =
            sympFormMatrix n K * X + Xᵀ * sympFormMatrix n K := by
          rw [matrix_map_add_ringHom, matrix_map_mul_ringHom, matrix_map_mul_ringHom,
            matrix_map_transpose, map_evalIdxMatrix_genericIdxMatrix]
          congr 2 <;> (ext r c; simp [evalIdxMatrix])
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change evalIdxMatrix X _ = 0
        rw [spRelPoly, hij, hX, Matrix.zero_apply]) ha

/-- Conjugation by `g ∈ SpGroup n K` preserves `spDefiningIdeal n K`. -/
theorem idxConjAlgHom_mem_spDefiningIdeal {n : ℕ} {K : Type*} [CommRing K]
    {g : GL (SympIdx n) K} (hg : g ∈ SpGroup n K) (ij : SympIdx n × SympIdx n) :
    idxConjAlgHom g (spRelPoly n K ij) ∈ spDefiningIdeal n K := by
  let JC : Matrix (SympIdx n) (SympIdx n) (MvPolynomial (SympIdx n × SympIdx n) K) :=
    (sympFormMatrix n K).map MvPolynomial.C
  let G : Matrix (SympIdx n) (SympIdx n) (MvPolynomial (SympIdx n × SympIdx n) K) :=
    (g : Matrix _ _ K).map MvPolynomial.C
  let Ginv : Matrix (SympIdx n) (SympIdx n) (MvPolynomial (SympIdx n × SympIdx n) K) :=
    (↑g⁻¹ : Matrix _ _ K).map MvPolynomial.C
  let Rmat : Matrix (SympIdx n) (SympIdx n) (MvPolynomial (SympIdx n × SympIdx n) K) :=
    JC * genericIdxMatrix (SympIdx n) K + (genericIdxMatrix (SympIdx n) K)ᵀ * JC
  have hGtJG : Gᵀ * JC * G = JC := by
    dsimp only [G, JC]
    rw [← matrix_map_transpose, ← matrix_map_mul_ringHom, ← matrix_map_mul_ringHom, hg]
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matrix_map_mul_ringHom, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext r c
    simp [Matrix.one_apply, apply_ite MvPolynomial.C]
  have hJG : JC * G = Ginvᵀ * JC := by
    calc JC * G
      _ = (G * Ginv)ᵀ * (JC * G) := by rw [hGGinv, Matrix.transpose_one, one_mul]
      _ = Ginvᵀ * (Gᵀ * JC * G) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = Ginvᵀ * JC := by rw [hGtJG]
  have hGtJ : Gᵀ * JC = JC * Ginv := by
    calc Gᵀ * JC
      _ = Gᵀ * JC * (G * Ginv) := by rw [hGGinv, mul_one]
      _ = (Gᵀ * JC * G) * Ginv := by simp only [mul_assoc]
      _ = JC * Ginv := by rw [hGtJG]
  have hmapJC : JC.map (idxConjAlgHom g) = JC := by
    ext r c; simp [JC, idxConjAlgHom]
  have hmat : Rmat.map (idxConjAlgHom g) = Ginvᵀ * Rmat * Ginv := by
    dsimp only [Rmat]
    rw [matrix_map_add_ringHom, matrix_map_mul_ringHom, matrix_map_mul_ringHom,
      matrix_map_transpose, hmapJC, map_idxConjAlgHom_genericIdxMatrix]
    have ht : (G * genericIdxMatrix (SympIdx n) K * Ginv)ᵀ =
        Ginvᵀ * (genericIdxMatrix (SympIdx n) K)ᵀ * Gᵀ := by
      simp [Matrix.transpose_mul, mul_assoc]
    rw [ht]
    calc JC * (G * genericIdxMatrix (SympIdx n) K * Ginv) +
            Ginvᵀ * (genericIdxMatrix (SympIdx n) K)ᵀ * Gᵀ * JC
      _ = (JC * G) * genericIdxMatrix (SympIdx n) K * Ginv +
            Ginvᵀ * (genericIdxMatrix (SympIdx n) K)ᵀ * (Gᵀ * JC) := by simp only [mul_assoc]
      _ = Ginvᵀ * JC * genericIdxMatrix (SympIdx n) K * Ginv +
            Ginvᵀ * (genericIdxMatrix (SympIdx n) K)ᵀ * (JC * Ginv) := by rw [hJG, hGtJ]
      _ = Ginvᵀ * (JC * genericIdxMatrix (SympIdx n) K +
            (genericIdxMatrix (SympIdx n) K)ᵀ * JC) * Ginv := by
          simp only [mul_add, add_mul, mul_assoc]
  have hij := congrFun₂ hmat ij.1 ij.2
  simp only [Matrix.map_apply] at hij
  change idxConjAlgHom g (Rmat ij.1 ij.2) ∈ spDefiningIdeal n K
  rw [hij]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦ ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨(b, a), rfl⟩))

/-- `Sp_{2n}(K)`-conjugation action on the intrinsic coordinate ring `SpLieCoordRing n K`. -/
noncomputable def spLieConjAlgHom {n : ℕ} {K : Type*} [CommRing K] (g : SpGroup n K) :
    SpLieCoordRing n K →ₐ[K] SpLieCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (spDefiningIdeal n K)).comp (idxConjAlgHom g.1)
  Ideal.Quotient.liftₐ (spDefiningIdeal n K) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ ⟨ij, rfl⟩
        change Ideal.Quotient.mk (spDefiningIdeal n K) (idxConjAlgHom g.1 (spRelPoly n K ij)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (idxConjAlgHom_mem_spDefiningIdeal g.2 ij)) ha

@[simp]
theorem spLieConjAlgHom_mk {n : ℕ} {K : Type*} [CommRing K] (g : SpGroup n K)
    (p : MvPolynomial (SympIdx n × SympIdx n) K) :
    spLieConjAlgHom g (Ideal.Quotient.mk (spDefiningIdeal n K) p) =
      Ideal.Quotient.mk (spDefiningIdeal n K) (idxConjAlgHom g.1 p) :=
  rfl

/-- The `K`-subalgebra of `Sp_{2n}(K)`-invariant polynomial functions on `sp_{2n}(K)`. -/
noncomputable def SpLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SpLieCoordRing n K) where
  carrier := {f | ∀ g : SpGroup n K, spLieConjAlgHom g f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Intrinsic Cartan restriction `SpLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K` on `sp_{2n}(K)`. -/
noncomputable def spRestrict (n : ℕ) (K : Type*) [CommRing K] :
    SpLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ (spDefiningIdeal n K) (spAmbientRestrict n K) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (spAmbientRestrict n K).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hmat :
            (((sympFormMatrix n K).map MvPolynomial.C) * genericIdxMatrix (SympIdx n) K +
              (genericIdxMatrix (SympIdx n) K)ᵀ * ((sympFormMatrix n K).map MvPolynomial.C)).map
            (spAmbientRestrict n K) =
            sympFormMatrix n (MvPolynomial (Fin n) K) *
              spDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) +
            (spDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))ᵀ *
              sympFormMatrix n (MvPolynomial (Fin n) K) := by
          rw [matrix_map_add_ringHom, matrix_map_mul_ringHom, matrix_map_mul_ringHom,
            matrix_map_transpose, map_spAmbientRestrict_genericIdxMatrix]
          have hJ : ((sympFormMatrix n K).map MvPolynomial.C).map (spAmbientRestrict n K) =
              sympFormMatrix n (MvPolynomial (Fin n) K) := by
            rw [← map_sympFormMatrix (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)]
            ext r c; simp [spAmbientRestrict]
          rw [hJ]
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change spAmbientRestrict n K (spRelPoly n K (i, j)) = 0
        rw [spRelPoly, hij, spDiagCartan_isSymplecticLie, Matrix.zero_apply]) ha

@[simp]
theorem spRestrict_mk {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (SympIdx n × SympIdx n) K) :
    spRestrict n K (Ideal.Quotient.mk (spDefiningIdeal n K) p) = spAmbientRestrict n K p :=
  rfl

/-- Every `Sp_{2n}(K)`-invariant polynomial function on `sp_{2n}(K)` restricts into
`WeylBCInvariants n K`. -/
theorem spRestrict_mem_weylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {f : SpLieCoordRing n K} (hf : f ∈ SpLieInvariants n K) :
    spRestrict n K f ∈ WeylBCInvariants n K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  intro w
  have hcongr := congrArg (spRestrict n K) (hf (weylBCToSp K w))
  simpa [spAmbientRestrict_idxConjAlgHom_weylBCToSp] using hcongr

/-- Induced Chevalley restriction `K`-algebra homomorphism on ambient `Sp_{2n}(K)`-invariants. -/
noncomputable def spAmbientChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SpAmbientInvariants n K →ₐ[K] WeylBCInvariants n K :=
  ((spAmbientRestrict n K).comp (SpAmbientInvariants n K).val).codRestrict
    (WeylBCInvariants n K) fun p ↦ spAmbientRestrict_mem_weylBCInvariants p.2

/-- Induced Chevalley restriction `K`-algebra homomorphism on `SpLieInvariants n K`. -/
noncomputable def spChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SpLieInvariants n K →ₐ[K] WeylBCInvariants n K :=
  ((spRestrict n K).comp (SpLieInvariants n K).val).codRestrict
    (WeylBCInvariants n K) fun f ↦ spRestrict_mem_weylBCInvariants f.2

/-- Lift of the `n` free polynomial generators into `SpAmbientInvariants n K` via signed even
characteristic-polynomial coefficients `(-1)^(i + 1) * spCharpolyCoeffEven n K (i + 1)`. -/
noncomputable def spCharpolyLiftHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] SpAmbientInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨(-1 : MvPolynomial (SympIdx n × SympIdx n) K) ^ (i.1 + 1) *
        spCharpolyCoeffEven n K (i.1 + 1),
      (SpAmbientInvariants n K).mul_mem
        ((SpAmbientInvariants n K).pow_mem
          ((SpAmbientInvariants n K).neg_mem (SpAmbientInvariants n K).one_mem) _)
        (spCharpolyCoeffEven_mem_spAmbientInvariants n K (i.1 + 1))⟩

@[simp]
theorem coe_spAmbientChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : SpAmbientInvariants n K) :
    (spAmbientChevalleyRestrictHom n K p : MvPolynomial (Fin n) K) = spAmbientRestrict n K p.1 :=
  rfl

theorem spAmbientChevalleyRestrictHom_comp_spCharpolyLiftHom (n : ℕ) (K : Type*) [CommRing K] :
    (spAmbientChevalleyRestrictHom n K).comp (spCharpolyLiftHom n K) = esymmSqAlgHom n K := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, coe_spAmbientChevalleyRestrictHom_apply, spCharpolyLiftHom,
    esymmSqAlgHom, MvPolynomial.aeval_X]
  rw [map_mul, map_pow, map_neg, map_one,
    spAmbientRestrict_spCharpolyCoeffEven (Nat.succ_le_of_lt i.2), ← mul_assoc, ← mul_pow]
  simp

/-- Explicit `K`-algebra section `WeylBCInvariants n K →ₐ[K] SpAmbientInvariants n K` over any
field `K` with `(2 : K) ≠ 0`. -/
noncomputable def spAmbientChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylBCInvariants n K →ₐ[K] SpAmbientInvariants n K :=
  (spCharpolyLiftHom n K).comp (weylBCFreePolyEquiv n K h2).symm.toAlgHom

@[simp]
theorem spAmbientChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (spAmbientChevalleyRestrictHom n K).comp (spAmbientChevalleySection n h2) = AlgHom.id K _ := by
  rw [spAmbientChevalleySection, ← AlgHom.comp_assoc,
    spAmbientChevalleyRestrictHom_comp_spCharpolyLiftHom]
  apply AlgHom.ext
  intro q
  exact (weylBCFreePolyEquiv n K h2).apply_symm_apply q

/-- **All-degree surjectivity of ambient `sp_{2n}(K)` Chevalley restriction (Type `C_n`).** -/
theorem spAmbientChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (spAmbientChevalleyRestrictHom n K) := fun q ↦
  ⟨spAmbientChevalleySection n h2 q,
    AlgHom.congr_fun (spAmbientChevalleyRestrictHom_comp_section n h2) q⟩

/-- Quotient projection `SpAmbientInvariants n K →ₐ[K] SpLieInvariants n K`. -/
noncomputable def spAmbientToLieInvariantsHom (n : ℕ) (K : Type*) [CommRing K] :
    SpAmbientInvariants n K →ₐ[K] SpLieInvariants n K :=
  ((Ideal.Quotient.mkₐ K (spDefiningIdeal n K)).comp (SpAmbientInvariants n K).val).codRestrict
    (SpLieInvariants n K) fun p g ↦ by
      change spLieConjAlgHom g (Ideal.Quotient.mk (spDefiningIdeal n K) p.1) = _
      rw [spLieConjAlgHom_mk, p.2 g.1 g.2]
      rfl

/-- Explicit `K`-algebra section `WeylBCInvariants n K →ₐ[K] SpLieInvariants n K` on the intrinsic
coordinate ring `K[sp_{2n}]` when `(2 : K) ≠ 0`. -/
noncomputable def spChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylBCInvariants n K →ₐ[K] SpLieInvariants n K :=
  (spAmbientToLieInvariantsHom n K).comp (spAmbientChevalleySection n h2)

@[simp]
theorem spChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (spChevalleyRestrictHom n K).comp (spChevalleySection n h2) = AlgHom.id K _ := by
  have hcompat :
      (spChevalleyRestrictHom n K).comp (spAmbientToLieInvariantsHom n K) =
        spAmbientChevalleyRestrictHom n K := by
    ext p
    rfl
  rw [spChevalleySection, ← AlgHom.comp_assoc, hcompat,
    spAmbientChevalleyRestrictHom_comp_section n h2]

/-- **All-degree surjectivity of `sp_{2n}(K)` Chevalley restriction (Type `C_n`)** onto
`WeylBCInvariants n K` for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`. -/
theorem spChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (spChevalleyRestrictHom n K) := fun q ↦
  ⟨spChevalleySection n h2 q,
    AlgHom.congr_fun (spChevalleyRestrictHom_comp_section n h2) q⟩

end SymplecticChevalley

section OddOrthogonalChevalley

/-- Coordinate swap involution on `Fin n ⊕ Fin n` flipping `Sum.inl i ↔ Sum.inr i` precisely at
indices where `ε i = true`. -/
def signSwapPerm {n : ℕ} (ε : Fin n → Bool) : Equiv.Perm (SympIdx n) where
  toFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  invFun
    | Sum.inl i => if ε i then Sum.inr i else Sum.inl i
    | Sum.inr i => if ε i then Sum.inl i else Sum.inr i
  left_inv x := by
    cases x with
    | inl i => cases h : ε i <;> simp [h]
    | inr i => cases h : ε i <;> simp [h]
  right_inv x := by
    cases x with
    | inl i => cases h : ε i <;> simp [h]
    | inr i => cases h : ε i <;> simp [h]

@[simp]
theorem signSwapPerm_mul_self {n : ℕ} (ε : Fin n → Bool) :
    signSwapPerm ε * signSwapPerm ε = 1 := by
  ext (i | i) <;> cases h : ε i <;> simp [signSwapPerm, h]

@[simp]
theorem signSwapPerm_inv {n : ℕ} (ε : Fin n → Bool) :
    (signSwapPerm ε)⁻¹ = signSwapPerm ε :=
  inv_eq_of_mul_eq_one_right (signSwapPerm_mul_self ε)

theorem sign_signSwapPerm {n : ℕ} (ε : Fin n → Bool) :
    Equiv.Perm.sign (signSwapPerm ε) = ∏ i : Fin n, boolUnitSign (ε i) := by
  classical
  have hcut : ∀ s : Finset (Fin n),
      Equiv.Perm.sign (signSwapPerm fun i ↦ if i ∈ s then ε i else false) =
        ∏ i ∈ s, boolUnitSign (ε i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (signSwapPerm fun _ : Fin n ↦ false) = 1 := by ext (i | i) <;> rfl
      simp [h1]
    | insert a s has ih =>
      rw [Finset.prod_insert has]
      cases hεa : ε a with
      | false =>
        have heq : (fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
            fun i : Fin n ↦ if i ∈ s then ε i else false := by
          ext i
          by_cases hia : i = a
          · subst hia; simp [has, hεa]
          · simp [hia]
        rw [heq, ih, boolUnitSign_false, one_mul]
      | true =>
        have hfac : (signSwapPerm fun i : Fin n ↦ if i ∈ insert a s then ε i else false) =
            Equiv.swap (Sum.inl a) (Sum.inr a) *
              signSwapPerm (fun i : Fin n ↦ if i ∈ s then ε i else false) := by
          ext (i | i)
          · by_cases hia : i = a
            · subst hia
              simp [signSwapPerm, has, hεa, Equiv.swap_apply_left]
            · have h1 : (Sum.inl i : SympIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
              have h2 : (Sum.inl i : SympIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
              have h4 : (Sum.inr i : SympIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
              have h5 : (Sum.inr i : SympIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
              by_cases hc : i ∈ s ∧ ε i = true
              · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
              · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2]
          · by_cases hia : i = a
            · subst hia
              simp [signSwapPerm, has, hεa, Equiv.swap_apply_right]
            · have h1 : (Sum.inr i : SympIdx n) ≠ Sum.inl a := Sum.inr_ne_inl
              have h2 : (Sum.inr i : SympIdx n) ≠ Sum.inr a := fun h ↦ hia (Sum.inr.inj h)
              have h4 : (Sum.inl i : SympIdx n) ≠ Sum.inl a := fun h ↦ hia (Sum.inl.inj h)
              have h5 : (Sum.inl i : SympIdx n) ≠ Sum.inr a := Sum.inl_ne_inr
              by_cases hc : i ∈ s ∧ ε i = true
              · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h4 h5]
              · simp [signSwapPerm, hia, hc, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hfac, map_mul, Equiv.Perm.sign_swap Sum.inl_ne_inr, ih, boolUnitSign_true]
  simpa using hcut Finset.univ

/-- Signed-permutation realization of `w : WeylBC n` inside `Equiv.Perm (Fin n ⊕ Fin n)`. -/
def orthoEvenWeylPerm {n : ℕ} (w : WeylBC n) : Equiv.Perm (SympIdx n) :=
  Equiv.Perm.sumCongr w.perm w.perm * signSwapPerm w.sign

theorem sign_orthoEvenWeylPerm {n : ℕ} (w : WeylBC n) :
    Equiv.Perm.sign (orthoEvenWeylPerm w) = totalSignHom n w := by
  rw [orthoEvenWeylPerm, map_mul, Equiv.Perm.sign_sumCongr, Int.units_mul_self, one_mul,
    sign_signSwapPerm]
  rfl

/-- Split symmetric bilinear form matrix `S_even = !![0, I_n; I_n, 0]` on `Fin n ⊕ Fin n`. -/
def evenOrthoFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (SympIdx n) (SympIdx n) R :=
  Matrix.fromBlocks 0 1 1 0

theorem evenOrthoFormMatrix_eq_permMatrix (n : ℕ) (R : Type*) [Ring R] :
    evenOrthoFormMatrix n R = (signSwapPerm (fun _ : Fin n ↦ true)).permMatrix R := by
  ext (i | i) (j | j)
  · simp [evenOrthoFormMatrix, signSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · simp [evenOrthoFormMatrix, signSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Matrix.one_apply]
  · simp [evenOrthoFormMatrix, signSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Matrix.one_apply]
  · simp [evenOrthoFormMatrix, signSwapPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem evenOrthoFormMatrix_transpose (n : ℕ) (R : Type*) [Ring R] :
    (evenOrthoFormMatrix n R)ᵀ = evenOrthoFormMatrix n R := by
  simp [evenOrthoFormMatrix, Matrix.fromBlocks_transpose]

theorem evenOrthoFormMatrix_mul_self (n : ℕ) (R : Type*) [Ring R] :
    evenOrthoFormMatrix n R * evenOrthoFormMatrix n R = 1 := by
  simp [evenOrthoFormMatrix, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem orthoEvenWeylPerm_preserves_evenOrthoFormMatrix {n : ℕ} (R : Type*) [CommRing R]
    (w : WeylBC n) :
    ((orthoEvenWeylPerm w).permMatrix R)ᵀ * evenOrthoFormMatrix n R *
      (orthoEvenWeylPerm w).permMatrix R = evenOrthoFormMatrix n R := by
  have hcomm :
      orthoEvenWeylPerm w * (signSwapPerm (fun _ : Fin n ↦ true) * (orthoEvenWeylPerm w)⁻¹) =
        signSwapPerm (fun _ : Fin n ↦ true) := by
    have hc : orthoEvenWeylPerm w * signSwapPerm (fun _ : Fin n ↦ true) =
        signSwapPerm (fun _ : Fin n ↦ true) * orthoEvenWeylPerm w := by
      ext (i | i) <;> cases h : w.sign i <;> simp [orthoEvenWeylPerm, signSwapPerm, h]
    rw [← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [transpose_permMatrix_eq_inv, evenOrthoFormMatrix_eq_permMatrix, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul, hcomm]

theorem orthoEvenWeylPerm_conj_diag {n : ℕ} {R : Type*} [CommRing R]
    (w : WeylBC n) (x : Fin n → R) :
    (orthoEvenWeylPerm w).permMatrix R * Matrix.diagonal (Sum.elim x (-x)) *
      ((orthoEvenWeylPerm w)⁻¹).permMatrix R =
      Matrix.diagonal (Sum.elim (fun i ↦ boolRingSign R (w.sign i) * x (w.perm i))
        (-(fun i ↦ boolRingSign R (w.sign i) * x (w.perm i)))) := by
  rw [permMatrix_conj_diag_gen]
  congr 1
  ext (i | i) <;> cases h : w.sign i <;>
    simp [orthoEvenWeylPerm, signSwapPerm, h, boolRingSign]

/-- Index type `(Fin n ⊕ Fin n) ⊕ Unit` for the `(2n + 1)`-dimensional split odd orthogonal
representation `so_{2n+1}(K)`. -/
abbrev OddOrthoIdx (n : ℕ) : Type :=
  SympIdx n ⊕ Unit

/-- Split symmetric bilinear form matrix `S_odd = diag(S_even, 1)` on `(Fin n ⊕ Fin n) ⊕ Unit`. -/
def oddOrthoFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R :=
  Matrix.fromBlocks (evenOrthoFormMatrix n R) 0 0 1

theorem oddOrthoFormMatrix_transpose (n : ℕ) (R : Type*) [Ring R] :
    (oddOrthoFormMatrix n R)ᵀ = oddOrthoFormMatrix n R := by
  simp [oddOrthoFormMatrix, Matrix.fromBlocks_transpose, evenOrthoFormMatrix_transpose]

theorem oddOrthoFormMatrix_mul_self (n : ℕ) (R : Type*) [Ring R] :
    oddOrthoFormMatrix n R * oddOrthoFormMatrix n R = 1 := by
  simp [oddOrthoFormMatrix, Matrix.fromBlocks_multiply, evenOrthoFormMatrix_mul_self,
    ← Matrix.fromBlocks_one]

/-- Membership predicate for the split odd orthogonal Lie algebra `so_{2n+1}(R)`:
`S_odd * X + Xᵀ * S_odd = 0`. -/
def IsOddOrthoLie (n : ℕ) (R : Type*) [Ring R]
    (X : Matrix (OddOrthoIdx n) (OddOrthoIdx n) R) : Prop :=
  oddOrthoFormMatrix n R * X + Xᵀ * oddOrthoFormMatrix n R = 0

/-- Diagonal Cartan matrix `diag(x_0, …, x_{n-1}, -x_0, …, -x_{n-1}, 0)` in `so_{2n+1}(R)`. -/
def soOddDiagCartan {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    Matrix (OddOrthoIdx n) (OddOrthoIdx n) R :=
  Matrix.diagonal (Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0))

theorem soOddDiagCartan_isOddOrthoLie {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    IsOddOrthoLie n R (soOddDiagCartan x) := by
  have hblk : soOddDiagCartan x =
      Matrix.fromBlocks (Matrix.diagonal (Sum.elim x (-x))) 0 0 0 := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [soOddDiagCartan, Matrix.diagonal_apply]
  have heven : evenOrthoFormMatrix n R * Matrix.diagonal (Sum.elim x (-x)) +
      Matrix.diagonal (Sum.elim x (-x)) * evenOrthoFormMatrix n R = 0 := by
    have hd : Matrix.diagonal (Sum.elim x (-x)) =
        Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x) := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
    rw [hd, evenOrthoFormMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp
  rw [IsOddOrthoLie, hblk, oddOrthoFormMatrix, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [heven]

/-- The split special odd orthogonal group `SO_{2n+1}(K) ≤ GL ((Fin n ⊕ Fin n) ⊕ Unit) K`
preserving `oddOrthoFormMatrix n K` with determinant `1`. -/
def SOOddGroup (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GL (OddOrthoIdx n) K) where
  carrier := {g |
    (g : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)ᵀ * oddOrthoFormMatrix n K *
        (g : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) = oddOrthoFormMatrix n K ∧
      (g : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K).det = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨?_, by
      change ((g * h : GL (OddOrthoIdx n) K) : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K).det = 1
      rw [Units.val_mul, Matrix.det_mul, hg.2, hh.2, mul_one]⟩
    calc ((g * h : GL (OddOrthoIdx n) K) : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)ᵀ *
            oddOrthoFormMatrix n K *
            ((g * h : GL (OddOrthoIdx n) K) : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)
      _ = (h : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)ᵀ *
            ((g : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)ᵀ * oddOrthoFormMatrix n K *
              (g : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K)) *
            (h : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) := by
          rw [Units.val_mul, Matrix.transpose_mul]
          simp only [mul_assoc]
      _ = oddOrthoFormMatrix n K := by rw [hg.1, hh.1]
  inv_mem' {g} hg := by
    let gmat : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K := g
    let ginv : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K := ((g⁻¹ : GL (OddOrthoIdx n) K) : Matrix _ _ K)
    refine ⟨?_, ?_⟩
    · have h1 : ginvᵀ * gmatᵀ = 1 := by
        dsimp only [ginv, gmat]
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one]
      have h2 : gmat * ginv = 1 := by
        dsimp only [ginv, gmat]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      change ginvᵀ * oddOrthoFormMatrix n K * ginv = oddOrthoFormMatrix n K
      calc ginvᵀ * oddOrthoFormMatrix n K * ginv
        _ = ginvᵀ * (gmatᵀ * oddOrthoFormMatrix n K * gmat) * ginv := by
            nth_rw 1 [← hg.1]
        _ = (ginvᵀ * gmatᵀ) * oddOrthoFormMatrix n K * (gmat * ginv) := by
            simp only [mul_assoc]
        _ = oddOrthoFormMatrix n K := by rw [h1, h2, one_mul, mul_one]
    · have hdet_mul : gmat.det * ginv.det = 1 := by
        dsimp only [ginv, gmat]
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      rw [hg.2, one_mul] at hdet_mul
      exact hdet_mul

/-- Determinant-`1` realization of `w : WeylBC n` inside `SO_{2n+1}(K)`, placing
`totalSignHom n w` in the `1 × 1` `Unit` block to cancel the parity of `orthoEvenWeylPerm w`. -/
def weylBCToSOOdd {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) : SOOddGroup n K :=
  let s : K := ((totalSignHom n w : ℤ) : K)
  have hs2 : s * s = 1 := by
    dsimp only [s]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let U : Matrix Unit Unit K := Matrix.diagonal fun _ ↦ s
  have hU2 : U * U = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [U, hs2]
  let gGL : GL (OddOrthoIdx n) K :=
    { val := Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U
      inv := Matrix.fromBlocks (((orthoEvenWeylPerm w)⁻¹).permMatrix K) 0 0 U
      val_inv := by
        simp [Matrix.fromBlocks_multiply, ← Matrix.permMatrix_mul, hU2, ← Matrix.fromBlocks_one]
      inv_val := by
        simp [Matrix.fromBlocks_multiply, ← Matrix.permMatrix_mul, hU2, ← Matrix.fromBlocks_one] }
  ⟨gGL, by
    have hUt : Uᵀ = U := by simp [U]
    refine ⟨?_, ?_⟩
    · change (Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U)ᵀ *
        oddOrthoFormMatrix n K *
        Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U = oddOrthoFormMatrix n K
      rw [oddOrthoFormMatrix, Matrix.fromBlocks_transpose, hUt, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        add_zero, zero_add, orthoEvenWeylPerm_preserves_evenOrthoFormMatrix, hU2]
    · change (Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0 U).det = 1
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_permutation, sign_orthoEvenWeylPerm]
      have hUdet : U.det = s := by simp [U]
      rw [hUdet]
      exact hs2⟩

theorem coe_weylBCToSOOdd_val {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    ((weylBCToSOOdd K w : GL (OddOrthoIdx n) K) : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) =
      Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix K) 0 0
        (Matrix.diagonal fun _ ↦ ((totalSignHom n w : ℤ) : K)) :=
  rfl

theorem coe_weylBCToSOOdd_inv {n : ℕ} (K : Type*) [CommRing K] (w : WeylBC n) :
    ((((weylBCToSOOdd K w : GL (OddOrthoIdx n) K)⁻¹ : GL (OddOrthoIdx n) K)) :
        Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) =
      Matrix.fromBlocks (((orthoEvenWeylPerm w)⁻¹).permMatrix K) 0 0
        (Matrix.diagonal fun _ ↦ ((totalSignHom n w : ℤ) : K)) :=
  rfl

theorem weylBCToSOOdd_conj_soOddDiagCartan {n : ℕ} {K R : Type*} [CommRing K] [CommRing R]
    (f : K →+* R) (w : WeylBC n) (x : Fin n → R) :
    ((weylBCToSOOdd K w : GL (OddOrthoIdx n) K) : Matrix _ _ K).map f * soOddDiagCartan x *
      ((↑(weylBCToSOOdd K w : GL (OddOrthoIdx n) K)⁻¹ : Matrix _ _ K).map f) =
      soOddDiagCartan (fun i ↦ f (boolRingSign K (w.sign i)) * x (w.perm i)) := by
  let sR : R := ((totalSignHom n w : ℤ) : R)
  let UR : Matrix Unit Unit R := Matrix.diagonal fun _ ↦ sR
  have hval : ((weylBCToSOOdd K w : GL (OddOrthoIdx n) K) : Matrix _ _ K).map f =
      Matrix.fromBlocks ((orthoEvenWeylPerm w).permMatrix R) 0 0 UR := by
    rw [coe_weylBCToSOOdd_val]
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
      simp [UR, sR, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  have hinv : (↑(weylBCToSOOdd K w : GL (OddOrthoIdx n) K)⁻¹ : Matrix _ _ K).map f =
      Matrix.fromBlocks (((orthoEvenWeylPerm w)⁻¹).permMatrix R) 0 0 UR := by
    rw [coe_weylBCToSOOdd_inv]
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;>
      simp [UR, sR, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]
  have hblk (y : Fin n → R) :
      soOddDiagCartan y = Matrix.fromBlocks (Matrix.diagonal (Sum.elim y (-y))) 0 0 0 := by
    ext ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) <;> simp [soOddDiagCartan, Matrix.diagonal_apply]
  have hf_sign (i : Fin n) : f (boolRingSign K (w.sign i)) = boolRingSign R (w.sign i) := by
    cases w.sign i <;> simp [boolRingSign]
  rw [hval, hinv, hblk x, hblk (fun i ↦ f (boolRingSign K (w.sign i)) * x (w.perm i))]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    orthoEvenWeylPerm_conj_diag, hf_sign]

/-- Ambient Cartan restriction on `so_{2n+1}(K)` evaluating at `soOddDiagCartan X`. -/
noncomputable def soOddAmbientRestrict (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun ij : OddOrthoIdx n × OddOrthoIdx n ↦
    soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) ij.1 ij.2

@[simp]
theorem map_soOddAmbientRestrict_genericIdxMatrix (n : ℕ) (K : Type*) [CommRing K] :
    (genericIdxMatrix (OddOrthoIdx n) K).map (soOddAmbientRestrict n K) =
      soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) := by
  ext i j
  simp [genericIdxMatrix, soOddAmbientRestrict]

theorem soOddAmbientRestrict_idxConjAlgHom_weylBCToSOOdd {n : ℕ} {K : Type*} [CommRing K]
    (w : WeylBC n) (p : MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :
    soOddAmbientRestrict n K (idxConjAlgHom (weylBCToSOOdd K w).1 p) =
      weylBCAlgHom K w (soOddAmbientRestrict n K p) := by
  change ((soOddAmbientRestrict n K).comp (idxConjAlgHom (weylBCToSOOdd K w).1)) p =
    ((weylBCAlgHom K w).comp (soOddAmbientRestrict n K)) p
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  have hmapC (M : Matrix (OddOrthoIdx n) (OddOrthoIdx n) K) :
      (M.map (MvPolynomial.C : K →+* MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K)).map
        (soOddAmbientRestrict n K) =
        M.map (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) := by
    ext r c; simp [soOddAmbientRestrict]
  have hmat := congrArg (Matrix.map · (soOddAmbientRestrict n K))
    (map_idxConjAlgHom_genericIdxMatrix (weylBCToSOOdd K w).1)
  rw [matrix_map_mul_ringHom, matrix_map_mul_ringHom, hmapC, hmapC,
    map_soOddAmbientRestrict_genericIdxMatrix,
    weylBCToSOOdd_conj_soOddDiagCartan (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) w
      MvPolynomial.X] at hmat
  have hentry := congrFun₂ hmat i j
  simp only [Matrix.map_apply, genericIdxMatrix_apply] at hentry
  rw [AlgHom.comp_apply, hentry, AlgHom.comp_apply, soOddAmbientRestrict, MvPolynomial.aeval_X]
  rcases i with ((i | i) | ⟨⟩) <;> rcases j with ((j | j) | ⟨⟩) <;>
    simp [soOddDiagCartan, Matrix.diagonal_apply, apply_ite (weylBCAlgHom K w)]

/-- Ambient `SO_{2n+1}(K)`-invariant polynomials on `Matrix (OddOrthoIdx n) (OddOrthoIdx n) K`. -/
noncomputable abbrev SOOddAmbientInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
  AmbientGroupInvariants K (SOOddGroup n K)

/-- **Well-definedness of `so_{2n+1}` Chevalley restriction into `W(B_n)`-invariants.** -/
theorem soOddAmbientRestrict_mem_weylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {p : MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K} (hp : p ∈ SOOddAmbientInvariants n K) :
    soOddAmbientRestrict n K p ∈ WeylBCInvariants n K := by
  intro w
  rw [← soOddAmbientRestrict_idxConjAlgHom_weylBCToSOOdd w p,
    hp (weylBCToSOOdd K w).1 (weylBCToSOOdd K w).2]

/-- The `k`-th even characteristic-polynomial coefficient `(charpoly X).coeff (2 * n + 1 - 2 * k)`
on `so_{2n+1}(K)`. -/
noncomputable def soOddCharpolyCoeffEven (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K :=
  (genericIdxMatrix (OddOrthoIdx n) K).charpoly.coeff (2 * n + 1 - 2 * k)

theorem soOddCharpolyCoeffEven_mem_soOddAmbientInvariants (n : ℕ) (K : Type*) [CommRing K]
    (k : ℕ) :
    soOddCharpolyCoeffEven n K k ∈ SOOddAmbientInvariants n K :=
  charpoly_coeff_mem_ambientGroupInvariants K (SOOddGroup n K) (2 * n + 1 - 2 * k)

/-- **Part 3 characteristic-polynomial identity for `so_{2n+1}(K)`**: for every `k ≤ n`,
`soOddCharpolyCoeffEven n K k` restricts on the diagonal odd-orthogonal Cartan subalgebra to
`(-1)^k * esymmSq n K k`. -/
@[simp]
theorem soOddAmbientRestrict_soOddCharpolyCoeffEven {n : ℕ} {K : Type*} [CommRing K]
    {k : ℕ} (hk : k ≤ n) :
    soOddAmbientRestrict n K (soOddCharpolyCoeffEven n K k) =
      (-1 : MvPolynomial (Fin n) K) ^ k * esymmSq n K k := by
  have hchar :
      (genericIdxMatrix (OddOrthoIdx n) K).charpoly.map (soOddAmbientRestrict n K).toRingHom =
        (soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly := by
    rw [← Matrix.charpoly_map]
    exact congrArg Matrix.charpoly (map_soOddAmbientRestrict_genericIdxMatrix n K)
  have hcoeff := congrArg
    (fun q : Polynomial (MvPolynomial (Fin n) K) ↦ q.coeff (2 * n + 1 - 2 * k)) hchar
  simp only [Polynomial.coeff_map] at hcoeff
  have hodd_char :
      (soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).charpoly =
        (Matrix.diagonal
          (Sum.elim (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)
            (-(MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)))).charpoly * Polynomial.X := by
    rw [soOddDiagCartan, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal,
      Fintype.prod_sum_type]
    simp
  have hshift : 2 * n + 1 - 2 * k = (2 * n - 2 * k) + 1 := by omega
  exact hcoeff.trans (by
    rw [hodd_char, hshift, Polynomial.coeff_mul_X, charpoly_diagonal_sum_elim_neg_coeff_even hk])

/-- Defining linear relation polynomials `(S_odd * X + Xᵀ * S_odd)_{i, j}` cutting out
`so_{2n+1}(K)`. -/
noncomputable def soOddRelPoly (n : ℕ) (K : Type*) [CommRing K]
    (ij : OddOrthoIdx n × OddOrthoIdx n) :
    MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K :=
  (((oddOrthoFormMatrix n K).map
      (MvPolynomial.C : K →+* MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K)) *
      genericIdxMatrix (OddOrthoIdx n) K +
    (genericIdxMatrix (OddOrthoIdx n) K)ᵀ *
      ((oddOrthoFormMatrix n K).map
        (MvPolynomial.C : K →+* MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K)))
    ij.1 ij.2

/-- Defining ideal of `so_{2n+1}(K)` inside `MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K`. -/
noncomputable def soOddDefiningIdeal (n : ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
  Ideal.span (Set.range (soOddRelPoly n K))

/-- Intrinsic affine coordinate ring `K[so_{2n+1}]` of the split odd orthogonal Lie algebra. -/
abbrev SOOddLieCoordRing (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K ⧸ soOddDefiningIdeal n K

/-- Conjugation by `g ∈ SOOddGroup n K` preserves `soOddDefiningIdeal n K`. -/
theorem idxConjAlgHom_mem_soOddDefiningIdeal {n : ℕ} {K : Type*} [CommRing K]
    {g : GL (OddOrthoIdx n) K} (hg : g ∈ SOOddGroup n K) (ij : OddOrthoIdx n × OddOrthoIdx n) :
    idxConjAlgHom g (soOddRelPoly n K ij) ∈ soOddDefiningIdeal n K := by
  let SC : Matrix (OddOrthoIdx n) (OddOrthoIdx n)
      (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
    (oddOrthoFormMatrix n K).map MvPolynomial.C
  let G : Matrix (OddOrthoIdx n) (OddOrthoIdx n)
      (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
    (g : Matrix _ _ K).map MvPolynomial.C
  let Ginv : Matrix (OddOrthoIdx n) (OddOrthoIdx n)
      (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
    (↑g⁻¹ : Matrix _ _ K).map MvPolynomial.C
  let Rmat : Matrix (OddOrthoIdx n) (OddOrthoIdx n)
      (MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :=
    SC * genericIdxMatrix (OddOrthoIdx n) K + (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * SC
  have hGtSG : Gᵀ * SC * G = SC := by
    dsimp only [G, SC]
    rw [← matrix_map_transpose, ← matrix_map_mul_ringHom, ← matrix_map_mul_ringHom, hg.1]
  have hGGinv : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [← matrix_map_mul_ringHom, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext r c
    simp [Matrix.one_apply, apply_ite MvPolynomial.C]
  have hSG : SC * G = Ginvᵀ * SC := by
    calc SC * G
      _ = (G * Ginv)ᵀ * (SC * G) := by rw [hGGinv, Matrix.transpose_one, one_mul]
      _ = Ginvᵀ * (Gᵀ * SC * G) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = Ginvᵀ * SC := by rw [hGtSG]
  have hGtS : Gᵀ * SC = SC * Ginv := by
    calc Gᵀ * SC
      _ = Gᵀ * SC * (G * Ginv) := by rw [hGGinv, mul_one]
      _ = (Gᵀ * SC * G) * Ginv := by simp only [mul_assoc]
      _ = SC * Ginv := by rw [hGtSG]
  have hmapSC : SC.map (idxConjAlgHom g) = SC := by
    ext r c; simp [SC, idxConjAlgHom]
  have hmat : Rmat.map (idxConjAlgHom g) = Ginvᵀ * Rmat * Ginv := by
    dsimp only [Rmat]
    rw [matrix_map_add_ringHom, matrix_map_mul_ringHom, matrix_map_mul_ringHom,
      matrix_map_transpose, hmapSC, map_idxConjAlgHom_genericIdxMatrix]
    have ht : (G * genericIdxMatrix (OddOrthoIdx n) K * Ginv)ᵀ =
        Ginvᵀ * (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * Gᵀ := by
      simp [Matrix.transpose_mul, mul_assoc]
    rw [ht]
    calc SC * (G * genericIdxMatrix (OddOrthoIdx n) K * Ginv) +
            Ginvᵀ * (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * Gᵀ * SC
      _ = (SC * G) * genericIdxMatrix (OddOrthoIdx n) K * Ginv +
            Ginvᵀ * (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * (Gᵀ * SC) := by simp only [mul_assoc]
      _ = Ginvᵀ * SC * genericIdxMatrix (OddOrthoIdx n) K * Ginv +
            Ginvᵀ * (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * (SC * Ginv) := by rw [hSG, hGtS]
      _ = Ginvᵀ * (SC * genericIdxMatrix (OddOrthoIdx n) K +
            (genericIdxMatrix (OddOrthoIdx n) K)ᵀ * SC) * Ginv := by
          simp only [mul_add, add_mul, mul_assoc]
  have hij := congrFun₂ hmat ij.1 ij.2
  simp only [Matrix.map_apply] at hij
  change idxConjAlgHom g (Rmat ij.1 ij.2) ∈ soOddDefiningIdeal n K
  rw [hij]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦ ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨(b, a), rfl⟩))

/-- `SO_{2n+1}(K)`-conjugation action on `SOOddLieCoordRing n K`. -/
noncomputable def soOddLieConjAlgHom {n : ℕ} {K : Type*} [CommRing K] (g : SOOddGroup n K) :
    SOOddLieCoordRing n K →ₐ[K] SOOddLieCoordRing n K :=
  let φ := (Ideal.Quotient.mkₐ K (soOddDefiningIdeal n K)).comp (idxConjAlgHom g.1)
  Ideal.Quotient.liftₐ (soOddDefiningIdeal n K) φ fun a ha ↦
    (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2
      (by
        rintro _ ⟨ij, rfl⟩
        change Ideal.Quotient.mk (soOddDefiningIdeal n K)
          (idxConjAlgHom g.1 (soOddRelPoly n K ij)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (idxConjAlgHom_mem_soOddDefiningIdeal g.2 ij)) ha

@[simp]
theorem soOddLieConjAlgHom_mk {n : ℕ} {K : Type*} [CommRing K] (g : SOOddGroup n K)
    (p : MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :
    soOddLieConjAlgHom g (Ideal.Quotient.mk (soOddDefiningIdeal n K) p) =
      Ideal.Quotient.mk (soOddDefiningIdeal n K) (idxConjAlgHom g.1 p) :=
  rfl

/-- The `K`-subalgebra of `SO_{2n+1}(K)`-invariant polynomial functions on `so_{2n+1}(K)`. -/
noncomputable def SOOddLieInvariants (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (SOOddLieCoordRing n K) where
  carrier := {f | ∀ g : SOOddGroup n K, soOddLieConjAlgHom g f = f}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

/-- Intrinsic Cartan restriction `SOOddLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K` on
`so_{2n+1}(K)`. -/
noncomputable def soOddRestrict (n : ℕ) (K : Type*) [CommRing K] :
    SOOddLieCoordRing n K →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ (soOddDefiningIdeal n K) (soOddAmbientRestrict n K) fun a ha ↦
    (Ideal.span_le (I := RingHom.ker (soOddAmbientRestrict n K).toRingHom)).2
      (by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        have hS :
            ((oddOrthoFormMatrix n K).map MvPolynomial.C).map (soOddAmbientRestrict n K) =
              oddOrthoFormMatrix n (MvPolynomial (Fin n) K) := by
          ext ((a | a) | ⟨⟩) ((b | b) | ⟨⟩) <;>
            simp [oddOrthoFormMatrix, evenOrthoFormMatrix, soOddAmbientRestrict, Matrix.one_apply,
              apply_ite MvPolynomial.C]
        have hmat :
            (((oddOrthoFormMatrix n K).map MvPolynomial.C) * genericIdxMatrix (OddOrthoIdx n) K +
              (genericIdxMatrix (OddOrthoIdx n) K)ᵀ *
                ((oddOrthoFormMatrix n K).map MvPolynomial.C)).map
            (soOddAmbientRestrict n K) =
            oddOrthoFormMatrix n (MvPolynomial (Fin n) K) *
              soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) +
            (soOddDiagCartan (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))ᵀ *
              oddOrthoFormMatrix n (MvPolynomial (Fin n) K) := by
          rw [matrix_map_add_ringHom, matrix_map_mul_ringHom, matrix_map_mul_ringHom,
            matrix_map_transpose, map_soOddAmbientRestrict_genericIdxMatrix, hS]
        have hij := congrFun₂ hmat i j
        simp only [Matrix.map_apply] at hij
        change soOddAmbientRestrict n K (soOddRelPoly n K (i, j)) = 0
        rw [soOddRelPoly, hij, soOddDiagCartan_isOddOrthoLie, Matrix.zero_apply]) ha

@[simp]
theorem soOddRestrict_mk {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) :
    soOddRestrict n K (Ideal.Quotient.mk (soOddDefiningIdeal n K) p) =
      soOddAmbientRestrict n K p :=
  rfl

/-- Every `SO_{2n+1}(K)`-invariant polynomial function on `so_{2n+1}(K)` restricts into
`WeylBCInvariants n K`. -/
theorem soOddRestrict_mem_weylBCInvariants {n : ℕ} {K : Type*} [CommRing K]
    {f : SOOddLieCoordRing n K} (hf : f ∈ SOOddLieInvariants n K) :
    soOddRestrict n K f ∈ WeylBCInvariants n K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  intro w
  have hcongr := congrArg (soOddRestrict n K) (hf (weylBCToSOOdd K w))
  simpa [soOddAmbientRestrict_idxConjAlgHom_weylBCToSOOdd] using hcongr

/-- Induced Chevalley restriction `K`-algebra homomorphism on ambient `SO_{2n+1}(K)`-invariants. -/
noncomputable def soOddAmbientChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SOOddAmbientInvariants n K →ₐ[K] WeylBCInvariants n K :=
  ((soOddAmbientRestrict n K).comp (SOOddAmbientInvariants n K).val).codRestrict
    (WeylBCInvariants n K) fun p ↦ soOddAmbientRestrict_mem_weylBCInvariants p.2

/-- Induced Chevalley restriction `K`-algebra homomorphism on `SOOddLieInvariants n K`. -/
noncomputable def soOddChevalleyRestrictHom (n : ℕ) (K : Type*) [CommRing K] :
    SOOddLieInvariants n K →ₐ[K] WeylBCInvariants n K :=
  ((soOddRestrict n K).comp (SOOddLieInvariants n K).val).codRestrict
    (WeylBCInvariants n K) fun f ↦ soOddRestrict_mem_weylBCInvariants f.2

/-- Lift of the `n` free polynomial generators into `SOOddAmbientInvariants n K` via signed even
characteristic-polynomial coefficients `(-1)^(i + 1) * soOddCharpolyCoeffEven n K (i + 1)`. -/
noncomputable def soOddCharpolyLiftHom (n : ℕ) (K : Type*) [CommRing K] :
    MvPolynomial (Fin n) K →ₐ[K] SOOddAmbientInvariants n K :=
  MvPolynomial.aeval fun i : Fin n ↦
    ⟨(-1 : MvPolynomial (OddOrthoIdx n × OddOrthoIdx n) K) ^ (i.1 + 1) *
        soOddCharpolyCoeffEven n K (i.1 + 1),
      (SOOddAmbientInvariants n K).mul_mem
        ((SOOddAmbientInvariants n K).pow_mem
          ((SOOddAmbientInvariants n K).neg_mem (SOOddAmbientInvariants n K).one_mem) _)
        (soOddCharpolyCoeffEven_mem_soOddAmbientInvariants n K (i.1 + 1))⟩

@[simp]
theorem coe_soOddAmbientChevalleyRestrictHom_apply {n : ℕ} {K : Type*} [CommRing K]
    (p : SOOddAmbientInvariants n K) :
    (soOddAmbientChevalleyRestrictHom n K p : MvPolynomial (Fin n) K) =
      soOddAmbientRestrict n K p.1 :=
  rfl

theorem soOddAmbientChevalleyRestrictHom_comp_liftHom (n : ℕ) (K : Type*) [CommRing K] :
    (soOddAmbientChevalleyRestrictHom n K).comp (soOddCharpolyLiftHom n K) = esymmSqAlgHom n K := by
  apply MvPolynomial.algHom_ext
  intro i
  apply Subtype.ext
  simp only [AlgHom.comp_apply, coe_soOddAmbientChevalleyRestrictHom_apply, soOddCharpolyLiftHom,
    esymmSqAlgHom, MvPolynomial.aeval_X]
  rw [map_mul, map_pow, map_neg, map_one,
    soOddAmbientRestrict_soOddCharpolyCoeffEven (Nat.succ_le_of_lt i.2), ← mul_assoc, ← mul_pow]
  simp

/-- Explicit `K`-algebra section `WeylBCInvariants n K →ₐ[K] SOOddAmbientInvariants n K` when
`(2 : K) ≠ 0`. -/
noncomputable def soOddAmbientChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylBCInvariants n K →ₐ[K] SOOddAmbientInvariants n K :=
  (soOddCharpolyLiftHom n K).comp (weylBCFreePolyEquiv n K h2).symm.toAlgHom

@[simp]
theorem soOddAmbientChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (soOddAmbientChevalleyRestrictHom n K).comp (soOddAmbientChevalleySection n h2) =
      AlgHom.id K _ := by
  rw [soOddAmbientChevalleySection, ← AlgHom.comp_assoc,
    soOddAmbientChevalleyRestrictHom_comp_liftHom]
  apply AlgHom.ext
  intro q
  exact (weylBCFreePolyEquiv n K h2).apply_symm_apply q

/-- **All-degree surjectivity of ambient `so_{2n+1}(K)` Chevalley restriction (Type `B_n`).** -/
theorem soOddAmbientChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soOddAmbientChevalleyRestrictHom n K) := fun q ↦
  ⟨soOddAmbientChevalleySection n h2 q,
    AlgHom.congr_fun (soOddAmbientChevalleyRestrictHom_comp_section n h2) q⟩

/-- Quotient projection `SOOddAmbientInvariants n K →ₐ[K] SOOddLieInvariants n K`. -/
noncomputable def soOddAmbientToLieInvariantsHom (n : ℕ) (K : Type*) [CommRing K] :
    SOOddAmbientInvariants n K →ₐ[K] SOOddLieInvariants n K :=
  ((Ideal.Quotient.mkₐ K (soOddDefiningIdeal n K)).comp
    (SOOddAmbientInvariants n K).val).codRestrict
    (SOOddLieInvariants n K) fun p g ↦ by
      change soOddLieConjAlgHom g (Ideal.Quotient.mk (soOddDefiningIdeal n K) p.1) = _
      rw [soOddLieConjAlgHom_mk, p.2 g.1 g.2]
      rfl

/-- Explicit `K`-algebra section `WeylBCInvariants n K →ₐ[K] SOOddLieInvariants n K` on the
intrinsic coordinate ring `K[so_{2n+1}]` when `(2 : K) ≠ 0`. -/
noncomputable def soOddChevalleySection (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    WeylBCInvariants n K →ₐ[K] SOOddLieInvariants n K :=
  (soOddAmbientToLieInvariantsHom n K).comp (soOddAmbientChevalleySection n h2)

@[simp]
theorem soOddChevalleyRestrictHom_comp_section (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (soOddChevalleyRestrictHom n K).comp (soOddChevalleySection n h2) = AlgHom.id K _ := by
  have hcompat :
      (soOddChevalleyRestrictHom n K).comp (soOddAmbientToLieInvariantsHom n K) =
        soOddAmbientChevalleyRestrictHom n K := by
    ext p
    rfl
  rw [soOddChevalleySection, ← AlgHom.comp_assoc, hcompat,
    soOddAmbientChevalleyRestrictHom_comp_section n h2]

/-- **All-degree surjectivity of `so_{2n+1}(K)` Chevalley restriction (Type `B_n`)** onto
`WeylBCInvariants n K` for every `n : ℕ` and every field `K` with `(2 : K) ≠ 0`. -/
theorem soOddChevalleyRestrictHom_surjective (n : ℕ) {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Surjective (soOddChevalleyRestrictHom n K) := fun q ↦
  ⟨soOddChevalleySection n h2 q,
    AlgHom.congr_fun (soOddChevalleyRestrictHom_comp_section n h2) q⟩

end OddOrthogonalChevalley

end Functoriality
