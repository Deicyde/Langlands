/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Corepresentable
public import TauCeti.Algebra.QuadraticAlgebra.Unitary
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# A smooth model of the norm-one torus of a quadratic algebra

Let `B = R[ω]` with `ω² = a + b ω` be a quadratic algebra over a commutative ring `R`, with the conjugation `star` and
the norm `N`. The element `δ = ω - star ω` has the square `b² + 4 a`, the discriminant. Let `κ` be an element of `R`.
For `v = x + y ω` the element `u = 1 + κ δ v` satisfies

`N u - 1 = κ δ² (y - κ N v)`.

So the equation `N u = 1` follows from the equation `y = κ N v`, in which the factor `κ δ²` is cancelled. The solutions
of this divided equation form a commutative group (`DividedNormOne`) for the multiplication of the elements `u`. The
equation defines a conic in the plane with the coordinates `x` and `y`. It is smooth over `R`, for every `κ` and also at
the primes where `ω` and `star ω` coincide or where `κ` vanishes. If `κ δ²` is invertible, the conic is the torus of the
elements of norm one, so it is a smooth model of this torus.

For a polynomial `z² - p z + q`, as in the paper, take `a = -q` and `b = p`. Then `N (x + y z) = x² + p x y + q y²`.

## Main results

* `DividedNormOne`: the solutions of the divided equation, with the structure of a commutative group.
* `DividedNormOne.toUnitary`: the homomorphism `v ↦ 1 + κ δ v` to the elements of norm one. It is injective if `κ δ²` is
  not a zero divisor (`DividedNormOne.toUnitary_injective`) and bijective if `κ δ²` is a unit
  (`DividedNormOne.toUnitary_bijective`).
* `DividedNormOne.coordinateHopfAlgebra`: the coordinate ring of the conic as a commutative Hopf algebra. Its points
  with values in an `R`-algebra `A` are the group `DividedNormOne` over `A` (`DividedNormOne.pointsMulEquiv`).
* `DividedNormOne.smoothOfRelativeDimension_coordinateRing`: the conic is smooth over `R` of relative dimension one.

Used for Theorem 26.6.
-/

@[expose] public section

open CategoryTheory QuadraticAlgebra WithConv

namespace Functoriality

/-- The solutions `v = x + y ω` of the equation `y = κ N v` in the quadratic algebra `R[ω]` with `ω² = a + b ω`. This is
the equation `N u = 1` for `u = 1 + κ (ω - star ω) v`, divided by `κ (b² + 4 a)`. -/
@[ext]
structure DividedNormOne {R : Type*} [CommRing R] (a b κ : R) where
  /-- The element `v = x + y ω` of the quadratic algebra. -/
  val : QuadraticAlgebra R a b
  /-- The equation `y = κ N v`. -/
  im_val : val.im = κ * val.norm

namespace DividedNormOne

section Group

variable {R : Type*} [CommRing R] {a b κ : R}

/-- The norm of `u = 1 + κ δ v`, where `δ = ω - star ω` has the square `δ² = b² + 4 a`: if `v = x + y ω`, then
`N u = 1 + κ δ² (y - κ N v)`. -/
theorem norm_one_add_smul (v : QuadraticAlgebra R a b) :
    (1 + κ • ((ω - star ω) * v)).norm = 1 + κ * discr a b * (v.im - κ * v.norm) := by
  simp [norm_def, discr_def]
  ring

/-- The defect `y - κ N v` of the divided equation for the product `(1 + κ δ v) (1 + κ δ w) = 1 + κ δ v'`, where
`v' = v + w + κ δ v w`. -/
private theorem im_sub_norm_mul (v w : QuadraticAlgebra R a b) :
    (v + w + κ • ((ω - star ω) * v * w)).im - κ * (v + w + κ • ((ω - star ω) * v * w)).norm =
      (v.im - κ * v.norm) + (w.im - κ * w.norm) + κ * discr a b * ((v.im - κ * v.norm) * (w.im - κ * w.norm)) := by
  simp [norm_def, discr_def]
  ring

/-- The product of `v` and `w` is `v + w + κ δ v w`, so that `1 + κ δ v` is multiplicative in `v`. -/
instance : Mul (DividedNormOne a b κ) where
  mul v w := ⟨v.val + w.val + κ • ((ω - star ω) * v.val * w.val), by
    have := im_sub_norm_mul (κ := κ) v.val w.val
    rw [v.im_val, w.im_val] at this
    linear_combination this⟩

/-- The unit element is `v = 0`. -/
instance : One (DividedNormOne a b κ) := ⟨⟨0, by simp⟩⟩

/-- The inverse of `v` is `-star v`. -/
instance : Inv (DividedNormOne a b κ) := ⟨fun v ↦ ⟨-star v.val, by simp [v.im_val]⟩⟩

/-- The element that belongs to the product of `v` and `w` is `v + w + κ δ v w` with `δ = ω - star ω`. -/
@[simp]
theorem val_mul (v w : DividedNormOne a b κ) :
    (v * w).val = v.val + w.val + κ • ((ω - star ω) * v.val * w.val) := rfl

/-- The element that belongs to the unit element is `0`. -/
@[simp]
theorem val_one : (1 : DividedNormOne a b κ).val = 0 := rfl

/-- The element that belongs to the inverse of `v` is `-star v`. -/
@[simp]
theorem val_inv (v : DividedNormOne a b κ) : v⁻¹.val = -star v.val := rfl

/-- The solutions of the divided equation form a commutative group. -/
instance : CommGroup (DividedNormOne a b κ) where
  mul_assoc u v w := by
    ext1
    simp only [val_mul, Algebra.smul_def]
    ring
  one_mul v := by
    ext1
    simp
  mul_one v := by
    ext1
    simp
  inv_mul_cancel v := by
    ext1
    have h₁ := sub_star v.val
    have h₂ := algebraMap_norm_eq_mul_star v.val
    rw [v.im_val] at h₁
    simp only [val_mul, val_inv, val_one, Algebra.smul_def, map_mul] at h₁ h₂ ⊢
    linear_combination h₁ + algebraMap R _ κ * (ω - star ω) * h₂
  mul_comm v w := by
    ext1
    simp only [val_mul, Algebra.smul_def]
    ring

/-- The homomorphism `v ↦ 1 + κ δ v` from the solutions of the divided equation to the elements of norm one. -/
def toUnitary : DividedNormOne a b κ →* unitary (QuadraticAlgebra R a b) where
  toFun v := ⟨1 + κ • ((ω - star ω) * v.val), norm_eq_one_iff_mem_unitary.1 (by
    rw [norm_one_add_smul, v.im_val, sub_self, mul_zero, add_zero])⟩
  map_one' := by simp
  map_mul' v w := by
    ext1
    simp only [val_mul, Submonoid.coe_mul, Algebra.smul_def]
    ring

/-- The element of norm one that belongs to `v` is `1 + κ δ v` with `δ = ω - star ω`. -/
@[simp]
theorem coe_toUnitary (v : DividedNormOne a b κ) :
    (toUnitary v : QuadraticAlgebra R a b) = 1 + κ • ((ω - star ω) * v.val) := rfl

/-- The square of `δ = ω - star ω` is the discriminant. -/
private theorem sub_star_mul_self (v : QuadraticAlgebra R a b) :
    (ω - star ω) * ((ω - star ω) * v) = discr a b • v := by
  ext <;> simp [discr_def] <;> ring

/-- If `κ δ²` is not a zero divisor, a solution `v` of the divided equation is determined by the element `1 + κ δ v` of
norm one. -/
theorem toUnitary_injective (h : κ * discr a b ∈ nonZeroDivisors R) :
    Function.Injective (toUnitary : DividedNormOne a b κ →* unitary (QuadraticAlgebra R a b)) := by
  intro v w hvw
  have h₁ : κ • ((ω - star ω) * v.val) = κ • ((ω - star ω) * w.val) := by
    simpa using congrArg (Subtype.val) hvw
  have h₂ : (κ * discr a b) • v.val = (κ * discr a b) • w.val := by
    rw [mul_smul, mul_smul, ← sub_star_mul_self, ← sub_star_mul_self, ← mul_smul_comm, h₁, mul_smul_comm]
  ext
  · exact (mul_cancel_left_mem_nonZeroDivisors h).1 (by simpa using congrArg re h₂)
  · exact (mul_cancel_left_mem_nonZeroDivisors h).1 (by simpa using congrArg im h₂)

/-- If `κ δ²` is a unit, the solutions of the divided equation are the elements of norm one, through `v ↦ 1 + κ δ v`. -/
theorem toUnitary_bijective (h : IsUnit (κ * discr a b)) :
    Function.Bijective (toUnitary : DividedNormOne a b κ →* unitary (QuadraticAlgebra R a b)) := by
  refine ⟨toUnitary_injective h.mem_nonZeroDivisors, fun u ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.exists_right_inv
  let v : QuadraticAlgebra R a b := c • ((ω - star ω) * (u.val - 1))
  have hv : 1 + κ • ((ω - star ω) * v) = u.val := by
    simp only [v, mul_smul_comm, sub_star_mul_self, smul_smul]
    rw [mul_comm c, ← mul_assoc, hc, one_smul, add_sub_cancel]
  have hu : (1 + κ • ((ω - star ω) * v)).norm = 1 := by rw [hv, norm_eq_one_iff_mem_unitary.2 u.2]
  rw [norm_one_add_smul, add_eq_left] at hu
  exact ⟨⟨v, sub_eq_zero.1 ((h.mul_right_eq_zero).1 hu)⟩, Subtype.ext hv⟩

/-- A ring homomorphism `f` with `f a = a'`, `f b = b'` and `f κ = κ'` maps the solutions of the divided equation over
`R` to the solutions over `S`. -/
def map {S : Type*} [CommRing S] {a' b' κ' : S} (f : R →+* S) (ha : f a = a') (hb : f b = b') (hκ : f κ = κ') :
    DividedNormOne a b κ →* DividedNormOne a' b' κ' where
  toFun v := ⟨⟨f v.val.re, f v.val.im⟩, by
    simpa [norm_def, ha, hb, hκ] using congrArg f v.im_val⟩
  map_one' := by ext <;> simp
  map_mul' v w := by ext <;> simp [ha, hb, hκ]

/-- The homomorphism `map f` applies `f` to the two coordinates `x` and `y` of `v = x + y ω`. -/
@[simp]
theorem val_map {S : Type*} [CommRing S] {a' b' κ' : S} (f : R →+* S) (ha : f a = a') (hb : f b = b') (hκ : f κ = κ')
    (v : DividedNormOne a b κ) : (map f ha hb hκ v).val = ⟨f v.val.re, f v.val.im⟩ := rfl

/-- The homomorphism to the elements of norm one is compatible with a change of the ring. -/
theorem toUnitary_map {S : Type*} [CommRing S] {a' b' κ' : S} (f : R →+* S) (ha : f a = a') (hb : f b = b')
    (hκ : f κ = κ') (v : DividedNormOne a b κ) : toUnitary (map f ha hb hκ v) = unitaryMap f ha hb (toUnitary v) := by
  ext <;> simp [ha, hb, hκ]

end Group

section Scheme

universe u

variable {R : Type u} [CommRing R] (a b κ : R)

/-- The functor that maps a commutative `R`-algebra `A` to the group of the solutions of the divided equation over
`A`. -/
def functor : CommAlgCat.{u} R ⥤ GrpCat.{u} where
  obj A := GrpCat.of (DividedNormOne (algebraMap R A a) (algebraMap R A b) (algebraMap R A κ))
  map f := GrpCat.ofHom (map f.hom.toRingHom (f.hom.commutes a) (f.hom.commutes b) (f.hom.commutes κ))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The equation `y = κ (x² + b x y - a y²)` of the conic. The variables `x` and `y` have the numbers `0` and `1`. -/
noncomputable def equation : MvPolynomial (Fin 2) R :=
  .X 1 - .C κ * (.X 0 ^ 2 + .C b * .X 0 * .X 1 - .C a * .X 1 ^ 2)

/-- The coordinate ring of the conic `y = κ (x² + b x y - a y²)`. -/
abbrev CoordinateRing : Type u := MvPolynomial (Fin 2) R ⧸ Ideal.span {equation a b κ}

variable {a b κ} in
/-- The value of the equation under an algebra homomorphism from the polynomial ring. -/
private theorem map_equation {A : Type*} [CommRing A] [Algebra R A] (φ : MvPolynomial (Fin 2) R →ₐ[R] A) :
    φ (equation a b κ) = φ (.X 1) - algebraMap R A κ *
      (⟨φ (.X 0), φ (.X 1)⟩ : QuadraticAlgebra A (algebraMap R A a) (algebraMap R A b)).norm := by
  have hC (r : R) : φ (.C r) = algebraMap R A r := φ.commutes r
  simp only [equation, map_sub, map_mul, map_add, map_pow, hC, norm_def]
  ring

/-- An algebra homomorphism from the coordinate ring to `A` is a solution of the divided equation over `A`: the values
of the two coordinates. -/
noncomputable def homEquiv (A : Type*) [CommRing A] [Algebra R A] : (CoordinateRing a b κ →ₐ[R] A) ≃
    DividedNormOne (algebraMap R A a) (algebraMap R A b) (algebraMap R A κ) where
  toFun f := ⟨⟨f (Ideal.Quotient.mk _ (.X 0)), f (Ideal.Quotient.mk _ (.X 1))⟩, by
    have h : f (Ideal.Quotient.mk _ (equation a b κ)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
    exact sub_eq_zero.1 ((map_equation (f.comp (Ideal.Quotient.mkₐ R _))).symm.trans h)⟩
  invFun v := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![v.val.re, v.val.im]) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    have h := sub_eq_zero.2 v.im_val
    rw [map_mul, map_equation, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact mul_eq_zero_of_right _ h)
  left_inv f := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    fin_cases i
    · exact MvPolynomial.aeval_X ![f (Ideal.Quotient.mk _ (.X 0)), f (Ideal.Quotient.mk _ (.X 1))] 0
    · exact MvPolynomial.aeval_X ![f (Ideal.Quotient.mk _ (.X 0)), f (Ideal.Quotient.mk _ (.X 1))] 1
  right_inv v := by
    ext
    · exact MvPolynomial.aeval_X ![v.val.re, v.val.im] 0
    · exact MvPolynomial.aeval_X ![v.val.re, v.val.im] 1

/-- The coordinate ring of the conic corepresents the functor `functor a b κ`. -/
noncomputable def corepresentableBy :
    (functor a b κ ⋙ forget GrpCat.{u}).CorepresentableBy (CommAlgCat.of R (CoordinateRing a b κ)) where
  homEquiv {A} := ConcreteCategory.homEquiv.trans (homEquiv a b κ A)
  homEquiv_comp _ _ := rfl

/-- The coordinate ring of the conic `y = κ (x² + b x y - a y²)`, as a commutative Hopf algebra over `R`. The group
structure on its points is the one of `DividedNormOne` (`pointsMulEquiv`). -/
noncomputable def coordinateHopfAlgebra : CommHopfAlgCat.{u} R :=
  (functor a b κ).commHopfAlgCatOfCorepresentableBy (corepresentableBy a b κ)

/-- The algebra that underlies the Hopf algebra `coordinateHopfAlgebra a b κ` is the coordinate ring of the conic. -/
noncomputable def coordinateHopfAlgebraAlgEquiv : coordinateHopfAlgebra a b κ ≃ₐ[R] CoordinateRing a b κ :=
  (functor a b κ).commHopfAlgCatOfCorepresentableByAlgEquiv (corepresentableBy a b κ)

/-- The points of the Hopf algebra `coordinateHopfAlgebra a b κ` with values in a commutative `R`-algebra `A` are the
solutions of the divided equation over `A`, as a group. -/
noncomputable def pointsMulEquiv (A : CommAlgCat.{u} R) : WithConv (coordinateHopfAlgebra a b κ →ₐ[R] A) ≃*
    DividedNormOne (algebraMap R A a) (algebraMap R A b) (algebraMap R A κ) :=
  (functor a b κ).commHopfAlgCatOfCorepresentableByPointsMulEquiv (corepresentableBy a b κ) A

/-- The solution that belongs to a morphism from the coordinate ring to `A`. -/
private theorem val_homEquiv {A : CommAlgCat.{u} R} (g : CommAlgCat.of R (CoordinateRing a b κ) ⟶ A) :
    ((corepresentableBy a b κ).homEquiv g : DividedNormOne _ _ _).val =
      ⟨g.hom (Ideal.Quotient.mk _ (.X 0)), g.hom (Ideal.Quotient.mk _ (.X 1))⟩ := rfl

/-- A point of the conic is given by the values of the two coordinates. -/
theorem val_pointsMulEquiv (A : CommAlgCat.{u} R) (f : WithConv (coordinateHopfAlgebra a b κ →ₐ[R] A)) :
    (pointsMulEquiv a b κ A f).val =
      ⟨f.ofConv ((coordinateHopfAlgebraAlgEquiv a b κ).symm (Ideal.Quotient.mk _ (.X 0))),
        f.ofConv ((coordinateHopfAlgebraAlgEquiv a b κ).symm (Ideal.Quotient.mk _ (.X 1)))⟩ := by
  have h := (functor a b κ).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply (corepresentableBy a b κ) A f
  exact (congrArg val h).trans (val_homEquiv a b κ _)

/-- The identification of the points with the solutions of the divided equation is natural in the algebra. -/
theorem map_pointsMulEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (f : WithConv (coordinateHopfAlgebra a b κ →ₐ[R] A)) :
    (functor a b κ).map φ (pointsMulEquiv a b κ A f) = pointsMulEquiv a b κ B (AlgHom.mapValue φ.hom f) :=
  (functor a b κ).map_commHopfAlgCatOfCorepresentableByPointsMulEquiv (corepresentableBy a b κ) φ f

/-- The equation of the conic and its two partial derivatives generate the unit ideal. In fact, if `F` is the equation
and `F_x`, `F_y` are the partial derivatives, then `F_y² - b F_x F_y - a F_x² = 1 + κ (b² + 4 a) F`: the left side is
the norm of `F_y - F_x ω = 1 + κ δ v`. -/
theorem span_equation_pderiv :
    Ideal.span (insert (equation a b κ) (Set.range fun i ↦ MvPolynomial.pderiv i (equation a b κ))) = ⊤ := by
  have h₀ : MvPolynomial.pderiv 0 (equation a b κ) = - .C κ * (2 * .X 0 + .C b * .X 1) := by
    simp [equation]
    ring
  have h₁ : MvPolynomial.pderiv 1 (equation a b κ) = 1 - .C κ * (.C b * .X 0 - 2 * .C a * .X 1) := by
    simp [equation]
    ring
  have h (i) : MvPolynomial.pderiv i (equation a b κ) ∈
      Ideal.span (insert (equation a b κ) (Set.range fun i ↦ MvPolynomial.pderiv i (equation a b κ))) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  rw [Ideal.eq_top_iff_one]
  have h' : (1 : MvPolynomial (Fin 2) R) = - .C (κ * (b ^ 2 + 4 * a)) * equation a b κ +
      (- .C b * MvPolynomial.pderiv 1 (equation a b κ) - .C a * MvPolynomial.pderiv 0 (equation a b κ)) *
        MvPolynomial.pderiv 0 (equation a b κ) +
      MvPolynomial.pderiv 1 (equation a b κ) * MvPolynomial.pderiv 1 (equation a b κ) := by
    rw [h₀, h₁]
    simp only [equation, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [h']
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (h 0))) (Ideal.mul_mem_left _ _ (h 1))

/-- The coordinate ring of the conic `y = κ (x² + b x y - a y²)` is, locally on its spectrum, standard smooth over `R`
of relative dimension one. -/
theorem locally_isStandardSmoothOfRelativeDimension_coordinateRing :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap R (CoordinateRing a b κ)) :=
  MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient _ (span_equation_pderiv a b κ)

/-- The conic `y = κ (x² + b x y - a y²)` is smooth over `R` of relative dimension one. -/
theorem smoothOfRelativeDimension_coordinateRing : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing a b κ)))) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.SmoothOfRelativeDimension 1)).2
    (locally_isStandardSmoothOfRelativeDimension_coordinateRing a b κ)

/-- The Hopf algebra `coordinateHopfAlgebra a b κ` is smooth over `R`. -/
instance : Algebra.Smooth R (coordinateHopfAlgebra a b κ) := by
  have : RingHom.Smooth (algebraMap R (CoordinateRing a b κ)) := by
    refine RingHom.smooth_iff_locally_isStandardSmooth.2 ?_
    exact RingHom.locally_of_locally (fun h ↦ h.isStandardSmooth)
      (locally_isStandardSmoothOfRelativeDimension_coordinateRing a b κ)
  have : Algebra.Smooth R (CoordinateRing a b κ) := RingHom.smooth_algebraMap.1 this
  exact .of_equiv (coordinateHopfAlgebraAlgEquiv a b κ).symm

end Scheme

end DividedNormOne

end Functoriality
