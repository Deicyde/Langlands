/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit

/-!
# The limit of a cocharacter along another cocharacter

Let `G = Spec H` be an affine group over a commutative ring `R`, and let `l` and `μ` be cocharacters of `G`.

* `BialgHom.pointsHom_self_conjCocharacter`: the values over `R` of the conjugate of `l` by a point `g` of `G` over `R`
  are the elements `g l(c) g⁻¹`.
* `exists_genericPoint_eq_limit`: if `μ` has values in `P(l)`, then the limit of `l(S) μ(T) l(S)⁻¹` for `S → 0` is a
  cocharacter `ν(T)` of `G`. It has values in the centralizer `Z(l)`.
* `exists_mem_unipotent_genericPoint_conjCocharacter_mem_levi`: if also `l` has values in `P(μ)`, then `μ` is conjugate
  to `ν` under a point of `U(μ)` over `R`. So a conjugate of `μ` commutes with `l`. For example, this applies to two
  cocharacters with the same group `P(l) = P(μ)`.

There is no assumption on `R` or `G`.

*Proof of the last statement.* The commutator `l(S) μ(T) l(S)⁻¹ μ(T)⁻¹` is a point of `G` over the ring of Laurent
polynomials in `S` and `T`. It has no negative powers of `S`, because the values of `μ` lie in `P(l)`. It has no
negative powers of `T`, because the values of `l` lie in `P(μ)`. Its value at `S = 0` is `ν(T) μ(T)⁻¹`, so this point
has no negative powers of `T`. By `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff` this is equivalent to
the conjugacy of `μ` and `ν` under `U(μ)`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv

/-- Over the base ring, the conjugate cocharacter sends a unit `c` to `g l(c) g⁻¹`. -/
theorem BialgHom.pointsHom_self_conjCocharacter {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R)) (c : Rˣ) :
    pointsHom R (l.conjCocharacter g) c = g * pointsHom R l c * g⁻¹ := by
  rw [pointsHom_conjCocharacter, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

namespace Functoriality

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] {l μ : H →ₐc[R] LaurentPolynomial R}

/-- The generic point of a cocharacter, with values in `R[T, T⁻¹]`, is its coordinate map. -/
private theorem genericPoint_ofConv_apply (l : H →ₐc[R] LaurentPolynomial R) (a : H) :
    (genericPoint R l).ofConv a = l a := by
  rw [genericPoint_ofConv, Algebra.ofId_self, AddMonoidAlgebra.mapAlgHom_id]
  rfl

/-- **The limit of a cocharacter.** Let the cocharacter `μ` have values in `P(l)`. Its limit along `l` is a
cocharacter. -/
theorem exists_genericPoint_eq_limit (h : genericPoint R μ ∈ parabolic (LaurentPolynomial R) l) :
    ∃ ν : H →ₐc[R] LaurentPolynomial R, genericPoint R ν = limit (LaurentPolynomial R) l ⟨genericPoint R μ, h⟩ := by
  -- the coordinate map of `μ` factors through the coordinate ring of `P(l)`
  have hker : (parabolicDefiningHopfIdeal l).toIdeal ≤
      RingHom.ker (_root_.CommHopfAlgCat.ofHom μ).hom.toAlgHom.toRingHom := fun a ha ↦ by
    have h' := h
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := CommAlgCat.of R (LaurentPolynomial R)),
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h'
    exact (genericPoint_ofConv_apply μ a).symm.trans (h' a ha)
  -- compose it with the coordinate map of the limit homomorphism `P(l) → G`
  refine ⟨(BialgHom.parabolicLimitCoordinateMap l ≫
    CommHopfAlgCat.liftQuotient _ (_root_.CommHopfAlgCat.ofHom μ) hker).hom, ofConv_injective (AlgHom.ext fun a ↦ ?_)⟩
  rw [genericPoint_ofConv_apply, limit_apply_eq_coeff_conjugate, coeff_conjugate, genericPoint_ofConv_apply,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.parabolicLimitCoordinateMap_apply]
  exact CommHopfAlgCat.liftQuotient_mk _ _ hker _

/-- The exchange of the two variables of a Laurent polynomial in `S` and `T` exchanges the exponents. -/
private theorem coeff_coeff_commAlgEquiv (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
    ((AddMonoidAlgebra.commAlgEquiv R f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n p =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    | single m r =>
      rw [AddMonoidAlgebra.commAlgEquiv_single_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp_all

/-- The exchange of the two variables maps the point `l(T)` to the point `l(S)`. -/
private theorem mapValue_commAlgEquiv_constPoint_genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    AlgHom.mapValue (AddMonoidAlgebra.commAlgEquiv R : LaurentPolynomial (LaurentPolynomial R) ≃ₐ[R] _).toAlgHom
      (constPoint (LaurentPolynomial R) (genericPoint R l)) = genericPoint (LaurentPolynomial R) l := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, constPoint_apply, ← AlgHom.mapValue_apply,
    mapValue_pointsHom, mapValue_pointsHom]
  refine congrArg _ (Units.ext ?_)
  simp only [Units.coe_map, LaurentPolynomial.genericUnit_val]
  exact AddMonoidAlgebra.commAlgEquiv_single_single (0 : ℤ) (1 : ℤ) (1 : R)

/-- The exchange of the two variables maps the point `l(S)` to the point `l(T)`. -/
private theorem mapValue_commAlgEquiv_genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    AlgHom.mapValue (AddMonoidAlgebra.commAlgEquiv R : LaurentPolynomial (LaurentPolynomial R) ≃ₐ[R] _).toAlgHom
      (genericPoint (LaurentPolynomial R) l) = constPoint (LaurentPolynomial R) (genericPoint R l) := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, constPoint_apply, ← AlgHom.mapValue_apply,
    mapValue_pointsHom, mapValue_pointsHom]
  refine congrArg _ (Units.ext ?_)
  simp only [Units.coe_map, LaurentPolynomial.genericUnit_val]
  exact AddMonoidAlgebra.commAlgEquiv_single_single (1 : ℤ) (0 : ℤ) (1 : R)

/-- Let `μ` have values in `P(l)` and `l` have values in `P(μ)`, and let `ν` be the limit of `μ` along `l`. Then the
point `ν(T) μ(T)⁻¹` has no negative powers of `T`. -/
private theorem coeff_limit_mul_inv_eq_zero (h₁ : genericPoint R μ ∈ parabolic (LaurentPolynomial R) l)
    (h₂ : genericPoint R l ∈ parabolic (LaurentPolynomial R) μ) (a : H) {n : ℤ} (hn : n < 0) :
    ((limit (LaurentPolynomial R) l ⟨genericPoint R μ, h₁⟩ * (genericPoint R μ)⁻¹).ofConv a).coeff n = 0 := by
  -- the commutator `l(S) μ(T) l(S)⁻¹ μ(T)⁻¹` extends to `S = 0` by a point `E`, and to `T = 0` by a point `E'`
  let E := extend _ l ⟨genericPoint R μ, h₁⟩ * constPolyPoint (LaurentPolynomial R) (genericPoint R μ)⁻¹
  let E' := constPolyPoint (LaurentPolynomial R) (genericPoint R l) * (extend _ μ ⟨genericPoint R l, h₂⟩)⁻¹
  have hE : evalZeroPoint _ E =
      limit (LaurentPolynomial R) l ⟨genericPoint R μ, h₁⟩ * (genericPoint R μ)⁻¹ := by
    rw [map_mul, evalZeroPoint_constPolyPoint, limit_apply]
  have hE' : AlgHom.mapValue (AddMonoidAlgebra.commAlgEquiv R).toAlgHom (ofPolyPoint _ E') = ofPolyPoint _ E := by
    simp only [E, E', map_mul, map_inv, ofPolyPoint_constPolyPoint, ofPolyPoint_extend, conjugate_apply,
      mapValue_commAlgEquiv_constPoint_genericPoint, mapValue_commAlgEquiv_genericPoint, mul_inv_rev, inv_inv,
      mul_assoc]
  -- so the coefficients of `E` at `S = 0` are coefficients of `E'`
  rw [← hE, ← coeff_zero_ofPolyPoint_ofConv_apply, ← hE', AlgHom.mapValue_apply]
  refine (coeff_coeff_commAlgEquiv _ _ _).trans ?_
  exact congrArg (fun f ↦ f.coeff 0) (exists_ofPolyPoint_eq_iff.mp ⟨E', rfl⟩ a n hn)

/-- **Two cocharacters with values in the parabolic subgroups of each other.** Let `μ` have values in `P(l)`, and let
`l` have values in `P(μ)`. Then a point `u` of `U(μ)` over `R` conjugates `μ` to a cocharacter with values in the
centralizer `Z(l)`. -/
theorem exists_mem_unipotent_genericPoint_conjCocharacter_mem_levi
    (h₁ : genericPoint R μ ∈ parabolic (LaurentPolynomial R) l)
    (h₂ : genericPoint R l ∈ parabolic (LaurentPolynomial R) μ) :
    ∃ u ∈ unipotent R μ, genericPoint R (μ.conjCocharacter u) ∈ levi (LaurentPolynomial R) l := by
  obtain ⟨ν, hν⟩ := exists_genericPoint_eq_limit h₁
  obtain ⟨u, ⟨hu, h⟩, -⟩ := (BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff μ ν).mpr fun a n hn ↦ by
    rw [hν]
    exact coeff_limit_mul_inv_eq_zero h₁ h₂ a hn
  exact ⟨u, hu, by rw [h, hν]; exact limit_mem_levi _⟩

end Functoriality
