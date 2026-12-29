/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Corepresentable
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Two
import TauCeti.RingTheory.MvPolynomial.Groebner.PurePower

/-!
# An infinitesimal group of order 128 in characteristic two

Let `A` be a commutative ring with `2 = 0`. The quadruples of elements of `A` form a group with the product

`(a, b, c, d) (x, y, z, w) = (a + x, b + y, c + z, d + w + a x⁴ + b y² + a² z)`.

It is a central extension of the additive group of the triples `(a, b, c)` by the additive group of `A`: the term
`a x⁴ + b y² + a² z` is additive in `(a, b, c)` and in `(x, y, z)`, because squares are additive. This group acts on the
quadruples `(c₂₄, c₂₀, c₁₈, c₃₀)` by

`(a, b, c, d) • (c₂₄, c₂₀, c₁₈, c₃₀) = (c₂₄ + a⁸, c₂₀ + b⁴, c₁₈ + c², c₃₀ + d² + a² c₂₄ + b² c₂₀ + a⁴ c₁₈)`.

The stabilizer of the point `0` is given by the equations `a⁸ = b⁴ = c² = d² = 0`. Now let `R` be a commutative ring
with `2 = 0`, for example a field of characteristic two, and let `A` vary over the commutative `R`-algebras. The
stabilizers are the groups of points of a group scheme over `R`, whose coordinate ring
`R[a, b, c, d] / (a⁸, b⁴, c², d²)` is free of rank `8 * 4 * 2 * 2 = 128` over `R`.

## Main definitions and results

* `SliceTranslation A`: the group of quadruples. `SliceTranslation.inv_mul_def` is the formula for `u⁻¹ v`.
* `ExceptionalSlice A`: the quadruples on which the group acts.
* `SliceTranslation.infinitesimal A`: the subgroup with the equations `a⁸ = b⁴ = c² = d² = 0`. It is the stabilizer of
  the point `0` by `SliceTranslation.stabilizer_zero`.
* `SliceTranslation.infinitesimalD₇ A` and `SliceTranslation.infinitesimalE₇ A`: two subgroups of
  `SliceTranslation.infinitesimal A`. The theorems `SliceTranslation.inv_mul_mem_infinitesimalD₇_iff` and
  `SliceTranslation.inv_mul_mem_infinitesimalE₇_iff` say when a quotient `u⁻¹ v` belongs to them.
* `SliceTranslation.coordinateHopfAlgebra R`: the coordinate ring as a commutative Hopf algebra. Its points with values
  in an `R`-algebra `A` are the group `SliceTranslation.infinitesimal A` (`SliceTranslation.pointsMulEquiv`).
* `SliceTranslation.finrank_coordinateHopfAlgebra`: the coordinate ring has the rank 128.

Used for Theorem 19.2, in type `E₈`.
-/

@[expose] public section

open CategoryTheory WithConv

namespace Functoriality

/-- A quadruple `(a, b, c, d)` of elements of `A`, as an element of the group with the product
`(a, b, c, d) (x, y, z, w) = (a + x, b + y, c + z, d + w + a x ^ 4 + b y ^ 2 + a ^ 2 z)`. This is a group if `2 = 0` in
the commutative ring `A`. -/
@[ext]
structure SliceTranslation (A : Type*) where
  /-- The first coordinate. -/
  a : A
  /-- The second coordinate. -/
  b : A
  /-- The third coordinate. -/
  c : A
  /-- The fourth coordinate. -/
  d : A

namespace SliceTranslation

section Group

/-- A ring of characteristic two satisfies `2 = 0`. -/
instance (A : Type*) [CommRing A] [CharP A 2] : Fact ((2 : A) = 0) := ⟨CharTwo.two_eq_zero⟩

variable {A : Type*} [CommRing A]

/-- The product `(a, b, c, d) (x, y, z, w) = (a + x, b + y, c + z, d + w + a x ^ 4 + b y ^ 2 + a ^ 2 z)`. -/
instance : Mul (SliceTranslation A) :=
  ⟨fun u v ↦ ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d + u.a * v.a ^ 4 + u.b * v.b ^ 2 + u.a ^ 2 * v.c⟩⟩

/-- The unit element `(0, 0, 0, 0)`. -/
instance : One (SliceTranslation A) := ⟨⟨0, 0, 0, 0⟩⟩

/-- The inverse `(a, b, c, d + a ^ 5 + b ^ 3 + a ^ 2 c)` of `(a, b, c, d)`. -/
instance : Inv (SliceTranslation A) := ⟨fun u ↦ ⟨u.a, u.b, u.c, u.d + u.a ^ 5 + u.b ^ 3 + u.a ^ 2 * u.c⟩⟩

/-- The product of two quadruples. -/
theorem mul_def (u v : SliceTranslation A) : u * v =
    ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d + u.a * v.a ^ 4 + u.b * v.b ^ 2 + u.a ^ 2 * v.c⟩ := rfl

/-- The unit element. -/
theorem one_def : (1 : SliceTranslation A) = ⟨0, 0, 0, 0⟩ := rfl

/-- The inverse of a quadruple. -/
theorem inv_def (u : SliceTranslation A) : u⁻¹ = ⟨u.a, u.b, u.c, u.d + u.a ^ 5 + u.b ^ 3 + u.a ^ 2 * u.c⟩ := rfl

variable [h2 : Fact ((2 : A) = 0)]

/-- The group of quadruples over a commutative ring with `2 = 0`. The assumption is made in this form because it holds
for all algebras over a field of characteristic two, also for the zero ring. -/
instance : Group (SliceTranslation A) :=
  Group.ofLeftAxioms
    (fun u v t ↦ by
      ext
      · exact add_assoc _ _ _
      · exact add_assoc _ _ _
      · exact add_assoc _ _ _
      · simp only [mul_def]
        linear_combination (u.a * v.a * t.c - u.a * (2 * v.a ^ 3 * t.a + 3 * v.a ^ 2 * t.a ^ 2 + 2 * v.a * t.a ^ 3) -
          u.b * v.b * t.b) * h2.out)
    (fun u ↦ by ext <;> simp [mul_def, one_def])
    (fun u ↦ by
      ext
      · simp only [mul_def, inv_def, one_def]
        linear_combination u.a * h2.out
      · simp only [mul_def, inv_def, one_def]
        linear_combination u.b * h2.out
      · simp only [mul_def, inv_def, one_def]
        linear_combination u.c * h2.out
      · simp only [mul_def, inv_def, one_def]
        linear_combination (u.d + u.a ^ 5 + u.b ^ 3 + u.a ^ 2 * u.c) * h2.out)

/-- The difference `u⁻¹ v` of two quadruples: if `v = (a + α, b + β, c + γ, d + δ)` and `u = (a, b, c, d)`, it is
`(α, β, γ, δ + a α ^ 4 + b β ^ 2 + a ^ 2 γ)`. -/
theorem inv_mul_def (u v : SliceTranslation A) : u⁻¹ * v =
    ⟨v.a - u.a, v.b - u.b, v.c - u.c, v.d - u.d + u.a * (v.a - u.a) ^ 4 + u.b * (v.b - u.b) ^ 2 +
      u.a ^ 2 * (v.c - u.c)⟩ := by
  refine inv_mul_eq_iff_eq_mul.mpr ?_
  ext <;> simp only [mul_def]
  · ring
  · ring
  · ring
  · linear_combination -(u.a * (v.a - u.a) ^ 4 + u.b * (v.b - u.b) ^ 2 + u.a ^ 2 * (v.c - u.c)) * h2.out

/-- A ring homomorphism induces a homomorphism between the groups of quadruples. -/
def map {B : Type*} [CommRing B] [Fact ((2 : B) = 0)] (f : A →+* B) : SliceTranslation A →* SliceTranslation B where
  toFun u := ⟨f u.a, f u.b, f u.c, f u.d⟩
  map_one' := by ext <;> simp [one_def]
  map_mul' u v := by ext <;> simp [mul_def]

/-- The image of a quadruple under the homomorphism `map f`. -/
theorem map_def {B : Type*} [CommRing B] [Fact ((2 : B) = 0)] (f : A →+* B) (u : SliceTranslation A) :
    map f u = ⟨f u.a, f u.b, f u.c, f u.d⟩ := rfl

end Group

end SliceTranslation

/-- A quadruple `(c₂₄, c₂₀, c₁₈, c₃₀)` of elements of `A`. The group `SliceTranslation A` acts on these quadruples: the
element `(a, b, c, d)` maps `(c₂₄, c₂₀, c₁₈, c₃₀)` to
`(c₂₄ + a⁸, c₂₀ + b⁴, c₁₈ + c², c₃₀ + d² + a² c₂₄ + b² c₂₀ + a⁴ c₁₈)`. In the application these are the coordinates of
a slice in the dual of the Lie algebra of type `E₈`, and the numbers are their weights. -/
@[ext]
structure ExceptionalSlice (A : Type*) where
  /-- The coordinate of weight 24. -/
  c₂₄ : A
  /-- The coordinate of weight 20. -/
  c₂₀ : A
  /-- The coordinate of weight 18. -/
  c₁₈ : A
  /-- The coordinate of weight 30. -/
  c₃₀ : A

namespace SliceTranslation

section Action

variable {A : Type*} [CommRing A] [h2 : Fact ((2 : A) = 0)]

/-- The point of the slice with all coordinates zero. -/
instance : Zero (ExceptionalSlice A) := ⟨⟨0, 0, 0, 0⟩⟩

/-- The element `(a, b, c, d)` maps the quadruple `(c₂₄, c₂₀, c₁₈, c₃₀)` to
`(c₂₄ + a⁸, c₂₀ + b⁴, c₁₈ + c², c₃₀ + d² + a² c₂₄ + b² c₂₀ + a⁴ c₁₈)`. -/
instance : SMul (SliceTranslation A) (ExceptionalSlice A) :=
  ⟨fun u C ↦ ⟨C.c₂₄ + u.a ^ 8, C.c₂₀ + u.b ^ 4, C.c₁₈ + u.c ^ 2,
    C.c₃₀ + u.d ^ 2 + u.a ^ 2 * C.c₂₄ + u.b ^ 2 * C.c₂₀ + u.a ^ 4 * C.c₁₈⟩⟩

omit h2 in
/-- The action of a quadruple on a point of the slice. -/
theorem smul_def (u : SliceTranslation A) (C : ExceptionalSlice A) : u • C =
    ⟨C.c₂₄ + u.a ^ 8, C.c₂₀ + u.b ^ 4, C.c₁₈ + u.c ^ 2,
      C.c₃₀ + u.d ^ 2 + u.a ^ 2 * C.c₂₄ + u.b ^ 2 * C.c₂₀ + u.a ^ 4 * C.c₁₈⟩ := rfl

omit h2 in
/-- The zero point of the slice. -/
theorem zero_def : (0 : ExceptionalSlice A) = ⟨0, 0, 0, 0⟩ := rfl

/-- Squares are additive if `2 = 0`. -/
private theorem add_sq (x y : A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination x * y * h2.out

/-- Fourth powers are additive if `2 = 0`. -/
private theorem add_pow_four (x y : A) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring, add_sq, add_sq]; ring

/-- The group of quadruples acts on the slice. -/
instance : MulAction (SliceTranslation A) (ExceptionalSlice A) where
  one_smul C := by ext <;> simp [smul_def, one_def]
  mul_smul u v C := by
    have h8 (x y : A) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
      rw [show (x + y) ^ 8 = ((x + y) ^ 4) ^ 2 by ring, add_pow_four, add_sq]; ring
    ext <;> simp only [smul_def, mul_def, add_sq, add_pow_four, h8] <;> ring

/-- The quadruples `(a, b, c, d)` with `a ^ 8 = b ^ 4 = c ^ 2 = d ^ 2 = 0`. They form a subgroup, the stabilizer of the
point zero of the slice. -/
def infinitesimal (A : Type*) [CommRing A] [Fact ((2 : A) = 0)] : Subgroup (SliceTranslation A) :=
  (MulAction.stabilizer (SliceTranslation A) (0 : ExceptionalSlice A)).copy
    {u | u.a ^ 8 = 0 ∧ u.b ^ 4 = 0 ∧ u.c ^ 2 = 0 ∧ u.d ^ 2 = 0} (by
      ext u
      simp [ExceptionalSlice.ext_iff, smul_def, zero_def])

/-- The equations of the subgroup `infinitesimal A`. -/
theorem mem_infinitesimal_iff {u : SliceTranslation A} :
    u ∈ infinitesimal A ↔ u.a ^ 8 = 0 ∧ u.b ^ 4 = 0 ∧ u.c ^ 2 = 0 ∧ u.d ^ 2 = 0 := .rfl

/-- The stabilizer of the point zero of the slice is given by the equations `a ^ 8 = b ^ 4 = c ^ 2 = d ^ 2 = 0`. -/
theorem stabilizer_zero : MulAction.stabilizer (SliceTranslation A) (0 : ExceptionalSlice A) = infinitesimal A :=
  (Subgroup.copy_eq _ _ _).symm

/-- The quadruples `(a, b, 0, 0)` with `a ^ 4 = b ^ 2 = 0`. They form a subgroup of `infinitesimal A`. In Theorem 19.2
it comes from the parabolic subgroup of `E₈` whose Levi subgroup has the type `D₇`. -/
def infinitesimalD₇ (A : Type*) [CommRing A] [Fact ((2 : A) = 0)] : Subgroup (SliceTranslation A) where
  carrier := {u | u.a ^ 4 = 0 ∧ u.b ^ 2 = 0 ∧ u.c = 0 ∧ u.d = 0}
  mul_mem' := by
    rintro u v ⟨h₁, h₂, h₃, h₄⟩ ⟨h₁', h₂', h₃', h₄'⟩
    exact ⟨by simp [mul_def, add_pow_four, *], by simp [mul_def, add_sq, *], by simp [mul_def, *], by
      simp [mul_def, *]⟩
  one_mem' := by simp [one_def]
  inv_mem' := by
    rintro u ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, by simp [inv_def, pow_succ u.a 4, pow_succ u.b 2, *]⟩

/-- The quadruples `(a, b, c, 0)` with `a ^ 2 = b ^ 2 = c ^ 2 = 0`. They form a subgroup of `infinitesimal A`. In
Theorem 19.2 it comes from the parabolic subgroup of `E₈` whose Levi subgroup has the type `E₇`. -/
def infinitesimalE₇ (A : Type*) [CommRing A] [Fact ((2 : A) = 0)] : Subgroup (SliceTranslation A) where
  carrier := {u | u.a ^ 2 = 0 ∧ u.b ^ 2 = 0 ∧ u.c ^ 2 = 0 ∧ u.d = 0}
  mul_mem' := by
    rintro u v ⟨h₁, h₂, h₃, h₄⟩ ⟨h₁', h₂', h₃', h₄'⟩
    have h : v.a ^ 4 = 0 := by rw [show v.a ^ 4 = (v.a ^ 2) ^ 2 by ring, h₁', zero_pow two_ne_zero]
    exact ⟨by simp [mul_def, add_sq, *], by simp [mul_def, add_sq, *], by simp [mul_def, add_sq, *], by
      simp [mul_def, *]⟩
  one_mem' := by simp [one_def]
  inv_mem' := by
    rintro u ⟨h₁, h₂, h₃, h₄⟩
    have h : u.a ^ 5 = 0 := by rw [show u.a ^ 5 = u.a ^ 2 * u.a ^ 3 by ring, h₁, zero_mul]
    exact ⟨h₁, h₂, h₃, by simp [inv_def, pow_succ u.b 2, *]⟩

/-- The square of a difference if `2 = 0`. -/
private theorem sub_sq_eq (x y : A) : (x - y) ^ 2 = x ^ 2 - y ^ 2 := by
  linear_combination y * (y - x) * h2.out

/-- The fourth power of a difference if `2 = 0`. -/
private theorem sub_pow_four_eq (x y : A) : (x - y) ^ 4 = x ^ 4 - y ^ 4 := by
  rw [show (x - y) ^ 4 = ((x - y) ^ 2) ^ 2 by ring, sub_sq_eq, sub_sq_eq]; ring

/-- The subgroup `infinitesimalD₇ A` is contained in `infinitesimal A`. -/
theorem infinitesimalD₇_le : infinitesimalD₇ A ≤ infinitesimal A := by
  rintro u ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨by rw [show u.a ^ 8 = (u.a ^ 4) ^ 2 by ring, h₁, zero_pow two_ne_zero], by
    rw [show u.b ^ 4 = (u.b ^ 2) ^ 2 by ring, h₂, zero_pow two_ne_zero], by rw [h₃, zero_pow two_ne_zero], by
    rw [h₄, zero_pow two_ne_zero]⟩

/-- The subgroup `infinitesimalE₇ A` is contained in `infinitesimal A`. -/
theorem infinitesimalE₇_le : infinitesimalE₇ A ≤ infinitesimal A := by
  rintro u ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨by rw [show u.a ^ 8 = (u.a ^ 2) ^ 4 by ring, h₁, zero_pow four_ne_zero], by
    rw [show u.b ^ 4 = (u.b ^ 2) ^ 2 by ring, h₂, zero_pow two_ne_zero], h₃, by rw [h₄, zero_pow two_ne_zero]⟩

/-- The quotient `u⁻¹ v` belongs to the subgroup `infinitesimalD₇ A` if and only if the quadruples `u` and `v` have the
same `a ^ 4`, `b ^ 2`, `c` and `d`. -/
theorem inv_mul_mem_infinitesimalD₇_iff {u v : SliceTranslation A} : u⁻¹ * v ∈ infinitesimalD₇ A ↔
    u.a ^ 4 = v.a ^ 4 ∧ u.b ^ 2 = v.b ^ 2 ∧ u.c = v.c ∧ u.d = v.d := by
  change (u⁻¹ * v).a ^ 4 = 0 ∧ (u⁻¹ * v).b ^ 2 = 0 ∧ (u⁻¹ * v).c = 0 ∧ (u⁻¹ * v).d = 0 ↔ _
  simp only [inv_mul_def, sub_sq_eq, sub_pow_four_eq]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩
  · exact ⟨by linear_combination -h₁, by linear_combination -h₂, by linear_combination -h₃, by
      linear_combination -h₄ + u.a * h₁ + u.b * h₂ + u.a ^ 2 * h₃⟩
  · exact ⟨by linear_combination -h₁, by linear_combination -h₂, by linear_combination -h₃, by
      linear_combination -h₄ - u.a * h₁ - u.b * h₂ - u.a ^ 2 * h₃⟩

/-- The quotient `u⁻¹ v` belongs to the subgroup `infinitesimalE₇ A` if and only if the quadruples `u` and `v` have the
same `a ^ 2`, `b ^ 2`, `c ^ 2` and `d + a ^ 2 c`. -/
theorem inv_mul_mem_infinitesimalE₇_iff {u v : SliceTranslation A} : u⁻¹ * v ∈ infinitesimalE₇ A ↔
    u.a ^ 2 = v.a ^ 2 ∧ u.b ^ 2 = v.b ^ 2 ∧ u.c ^ 2 = v.c ^ 2 ∧ u.d + u.a ^ 2 * u.c = v.d + v.a ^ 2 * v.c := by
  change (u⁻¹ * v).a ^ 2 = 0 ∧ (u⁻¹ * v).b ^ 2 = 0 ∧ (u⁻¹ * v).c ^ 2 = 0 ∧ (u⁻¹ * v).d = 0 ↔ _
  simp only [inv_mul_def, sub_sq_eq, sub_pow_four_eq]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩
  · exact ⟨by linear_combination -h₁, by linear_combination -h₂, by linear_combination -h₃, by
      linear_combination -h₄ + (u.a * (v.a ^ 2 + u.a ^ 2) - v.c) * h₁ + u.b * h₂⟩
  · exact ⟨by linear_combination -h₁, by linear_combination -h₂, by linear_combination -h₃, by
      linear_combination -h₄ - (u.a * (v.a ^ 2 + u.a ^ 2) - v.c) * h₁ - u.b * h₂⟩

end Action

section Scheme

universe u

variable (R : Type u) [CommRing R] [h2 : Fact ((2 : R) = 0)]

/-- An algebra over a commutative ring with `2 = 0` satisfies `2 = 0`. -/
instance (A : CommAlgCat.{u} R) : Fact ((2 : A) = 0) := ⟨TauCeti.two_eq_zero_of_algebra (R := R) h2.out⟩

/-- The functor that maps a commutative `R`-algebra `A` to the group of the quadruples `(a, b, c, d)` in `A` with
`a ^ 8 = b ^ 4 = c ^ 2 = d ^ 2 = 0`. -/
def functor : CommAlgCat.{u} R ⥤ GrpCat.{u} where
  obj A := GrpCat.of (infinitesimal A)
  map {A B} f := GrpCat.ofHom (((map f.hom.toRingHom).comp (infinitesimal A).subtype).codRestrict (infinitesimal B)
    fun u ↦ by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := u.2
      have h {x : A} {n : ℕ} (hx : x ^ n = 0) : f.hom x ^ n = 0 := by rw [← map_pow, hx, map_zero]
      exact ⟨h h₁, h h₂, h h₃, h h₄⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `R[a, b, c, d] / (a ^ 8, b ^ 4, c ^ 2, d ^ 2)`. The variables have the numbers `0`, `1`, `2`
and `3`. -/
abbrev CoordinateRing (R : Type u) [CommRing R] : Type u :=
  MvPolynomial (Fin 4) R ⧸ Ideal.span (Set.range fun i ↦ (.X i ^ ![8, 4, 2, 2] i : MvPolynomial (Fin 4) R))

omit h2 in
/-- The powers of the coordinates that are zero. -/
private theorem mk_X_pow (i : Fin 4) :
    (Ideal.Quotient.mk _ (.X i) : CoordinateRing R) ^ ![8, 4, 2, 2] i = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- An algebra homomorphism from the coordinate ring to `A` is a quadruple in `A` that satisfies the equations: the
values of the four coordinates. -/
noncomputable def homEquiv (A : Type*) [CommRing A] [Algebra R A] [Fact ((2 : A) = 0)] :
    (CoordinateRing R →ₐ[R] A) ≃ infinitesimal A where
  toFun f := ⟨⟨f (Ideal.Quotient.mk _ (.X 0)), f (Ideal.Quotient.mk _ (.X 1)), f (Ideal.Quotient.mk _ (.X 2)),
    f (Ideal.Quotient.mk _ (.X 3))⟩, by
      have h (i : Fin 4) : f (Ideal.Quotient.mk _ (.X i)) ^ ![8, 4, 2, 2] i = 0 := by
        rw [← map_pow, mk_X_pow, map_zero]
      exact ⟨h 0, h 1, h 2, h 3⟩⟩
  invFun u := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![u.1.a, u.1.b, u.1.c, u.1.d]) (by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := u.2
    have h : Ideal.span (Set.range fun i ↦ (.X i ^ ![8, 4, 2, 2] i : MvPolynomial (Fin 4) R)) ≤
        RingHom.ker (MvPolynomial.aeval (R := R) ![u.1.a, u.1.b, u.1.c, u.1.d]).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change MvPolynomial.aeval (R := R) ![u.1.a, u.1.b, u.1.c, u.1.d] (.X i ^ _) = 0
      rw [map_pow, MvPolynomial.aeval_X]
      fin_cases i
      exacts [h₁, h₂, h₃, h₄]
    exact fun p hp ↦ h hp)
  left_inv f := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    refine (MvPolynomial.aeval_X _ i).trans ?_
    fin_cases i <;> rfl
  right_inv u := Subtype.ext <| SliceTranslation.ext (MvPolynomial.aeval_X _ 0) (MvPolynomial.aeval_X _ 1)
    (MvPolynomial.aeval_X _ 2) (MvPolynomial.aeval_X _ 3)

/-- The coordinate ring corepresents the functor `functor R`. -/
noncomputable def corepresentableBy :
    (functor R ⋙ forget GrpCat.{u}).CorepresentableBy (CommAlgCat.of R (CoordinateRing R)) where
  homEquiv {A} := ConcreteCategory.homEquiv.trans (homEquiv R A)
  homEquiv_comp _ _ := rfl

/-- The coordinate ring `R[a, b, c, d] / (a ^ 8, b ^ 4, c ^ 2, d ^ 2)` as a commutative Hopf algebra over `R`. The group
structure on its points is the one of `SliceTranslation` (`pointsMulEquiv`). -/
noncomputable def coordinateHopfAlgebra : CommHopfAlgCat.{u} R :=
  (functor R).commHopfAlgCatOfCorepresentableBy (corepresentableBy R)

/-- The algebra that underlies the Hopf algebra `coordinateHopfAlgebra R` is the coordinate ring. -/
noncomputable def coordinateHopfAlgebraAlgEquiv : coordinateHopfAlgebra R ≃ₐ[R] CoordinateRing R :=
  (functor R).commHopfAlgCatOfCorepresentableByAlgEquiv (corepresentableBy R)

/-- The points of the Hopf algebra `coordinateHopfAlgebra R` with values in a commutative `R`-algebra `A` are the
quadruples in `A` that satisfy the equations, as a group. -/
noncomputable def pointsMulEquiv (A : CommAlgCat.{u} R) :
    WithConv (coordinateHopfAlgebra R →ₐ[R] A) ≃* infinitesimal A :=
  (functor R).commHopfAlgCatOfCorepresentableByPointsMulEquiv (corepresentableBy R) A

/-- The quadruple that belongs to a morphism from the coordinate ring to `A`. -/
private theorem coe_homEquiv {A : CommAlgCat.{u} R} (g : CommAlgCat.of R (CoordinateRing R) ⟶ A) :
    ((corepresentableBy R).homEquiv g : infinitesimal A).1 =
      ⟨g.hom (Ideal.Quotient.mk _ (.X 0)), g.hom (Ideal.Quotient.mk _ (.X 1)), g.hom (Ideal.Quotient.mk _ (.X 2)),
        g.hom (Ideal.Quotient.mk _ (.X 3))⟩ := rfl

/-- The quadruple of a point consists of the values of the four coordinates. -/
theorem coe_pointsMulEquiv (A : CommAlgCat.{u} R) (f : WithConv (coordinateHopfAlgebra R →ₐ[R] A)) :
    (pointsMulEquiv R A f).1 =
      ⟨f.ofConv ((coordinateHopfAlgebraAlgEquiv R).symm (Ideal.Quotient.mk _ (.X 0))),
        f.ofConv ((coordinateHopfAlgebraAlgEquiv R).symm (Ideal.Quotient.mk _ (.X 1))),
        f.ofConv ((coordinateHopfAlgebraAlgEquiv R).symm (Ideal.Quotient.mk _ (.X 2))),
        f.ofConv ((coordinateHopfAlgebraAlgEquiv R).symm (Ideal.Quotient.mk _ (.X 3)))⟩ := by
  have h := (functor R).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply (corepresentableBy R) A f
  exact (congrArg Subtype.val h).trans (coe_homEquiv R _)

/-- The identification of the points with the quadruples is natural in the algebra. -/
theorem map_pointsMulEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : WithConv (coordinateHopfAlgebra R →ₐ[R] A)) :
    (functor R).map φ (pointsMulEquiv R A f) = pointsMulEquiv R B (AlgHom.mapValue φ.hom f) :=
  (functor R).map_commHopfAlgCatOfCorepresentableByPointsMulEquiv (corepresentableBy R) φ f

/-- The Hopf algebra `coordinateHopfAlgebra R` is a free module over `R`. -/
instance : Module.Free R (coordinateHopfAlgebra R) :=
  .of_equiv (coordinateHopfAlgebraAlgEquiv R).symm.toLinearEquiv

/-- The Hopf algebra `coordinateHopfAlgebra R` is a finite module over `R`. -/
instance : Module.Finite R (coordinateHopfAlgebra R) :=
  .equiv (coordinateHopfAlgebraAlgEquiv R).symm.toLinearEquiv

/-- The group scheme has the order 128: its coordinate ring is a free module of rank `8 * 4 * 2 * 2 = 128`. -/
theorem finrank_coordinateHopfAlgebra [Nontrivial R] : Module.finrank R (coordinateHopfAlgebra R) = 128 := by
  rw [(coordinateHopfAlgebraAlgEquiv R).toLinearEquiv.finrank_eq, TauCeti.finrank_quotient_span_range_X_pow,
    Fin.prod_univ_four]
  rfl

end Scheme

end SliceTranslation

end Functoriality
