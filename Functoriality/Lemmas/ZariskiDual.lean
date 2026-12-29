/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Module
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.Polynomial.Module.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus

/-!
# Zariski closed sets of linear forms

This file proves what is needed to show that a set of linear forms on a vector space `V` is open or closed. The topology
is the Zariski topology `TauCeti.modulePolynomialTopology k M` of a module `M`, here for `M = Module.Dual k V`. Its
closed sets are the zero sets of sets of polynomials in linear functions on `M`
(`TauCeti.isClosed_modulePolynomialTopology_iff`). It is not an instance, so statements name it, for example
`IsOpen[modulePolynomialTopology k (Module.Dual k V)] O`.

* `isClosed_setOf_lift_eq_zero`: the zero set of an element of the symmetric algebra `Sym V` is closed. Such an element
  `p` is a polynomial function on the linear forms, with the value `SymmetricAlgebra.lift A p` at `A`.
* `finite_setOf_eval_mem`, `exists_ne_zero_eval_mem`: a polynomial curve in a module that does not lie in a closed set
  `Z` meets `Z` only finitely often. So if an open set contains the value of the curve at `0`, then it contains a value
  at some `t ≠ 0`. This is the form in which a contraction of a linear form is used.
* `isClosed_setOf_exists_mem_cone`: the main theorem of elimination theory for linear conditions on a cone. Over an
  algebraically closed field, let `C` be a cone in a finite-dimensional space `M` that is given by homogeneous
  equations, and let `T` be a set of linear maps `M → V`. Then the linear forms `A` on `V` for which some `x ≠ 0` in
  `C` satisfies `A(f(x)) = 0` for all `f ∈ T` form a closed set. It follows from
  `exists_apply_ne_zero_of_forall_eval_eq_zero_imp`, which has polynomials of any degree instead of linear conditions.
-/

@[expose] public section

open TauCeti Topology

namespace Functoriality

section Elimination

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Elimination.** Let `F` be a family of homogeneous polynomials with coefficients in an algebra `R` over an
algebraically closed field `k`. If the specialization of `F` at a point `φ₀` of `R` has only the trivial common zero,
then some `r ∈ R` does not vanish at `φ₀`, but vanishes at all points `φ` at which the specialization of `F` has a
nontrivial common zero. -/
theorem exists_apply_ne_zero_of_forall_eval_eq_zero_imp {k R σ ι : Type*} [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Finite σ] (F : ι → MvPolynomial σ R) (hF : ∀ i, ∃ d, (F i).IsHomogeneous d) (φ₀ : R →ₐ[k] k)
    (h₀ : ∀ x : σ → k, (∀ i, eval x (map (φ₀ : R →+* k) (F i)) = 0) → x = 0) :
    ∃ r : R, φ₀ r ≠ 0 ∧ ∀ φ : R →ₐ[k] k,
      (∃ x : σ → k, x ≠ 0 ∧ ∀ i, eval x (map (φ : R →+* k) (F i)) = 0) → φ r = 0 := by
  classical
  have := Fintype.ofFinite σ
  let I (φ : R →ₐ[k] k) : Ideal (MvPolynomial σ k) := Ideal.span (Set.range fun i ↦ map (φ : R →+* k) (F i))
  have hI (φ : R →ₐ[k] k) : (I φ).IsHomogeneous (homogeneousSubmodule σ k) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := hF i
    exact ⟨d, hd.map _⟩
  have hempty : TauCeti.projectiveZeroLocus (I φ₀) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp ↦ p.rep_ne_zero (h₀ p.rep fun i ↦ ?_)
    refine TauCeti.mem_projectiveZeroLocus_iff.mp hp _ (Ideal.subset_span ⟨i, rfl⟩) p.rep ?_
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  -- By the Nullstellensatz the ideal at `φ₀` contains all monomials of some degree `N`.
  obtain ⟨N, hN⟩ := (TauCeti.projectiveZeroLocus_eq_empty_iff (hI φ₀)).mp hempty
  let D := (Finset.univ : Finset σ).finsuppAntidiag N
  -- Write these monomials as combinations of the given polynomials, and lift the coefficients to `R`.
  have hG (m : D) : ∃ G : MvPolynomial σ R,
      map (φ₀ : R →+* k) G = monomial m.1 1 ∧ ∀ φ : R →ₐ[k] k, map (φ : R →+* k) G ∈ I φ := by
    have hm : (monomial m.1 (1 : k)) ∈ idealOfVars σ k ^ N := by
      rw [monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, Finsupp.degree_eq_sum]
      exact (Finset.mem_finsuppAntidiag.mp m.2).1.ge
    obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp (hN hm)
    have hcomp (φ : R →ₐ[k] k) (a : MvPolynomial σ k) :
        map (φ : R →+* k) (map (algebraMap k R) a) = a := by
      rw [map_map, show (φ : R →+* k).comp (algebraMap k R) = RingHom.id k from φ.comp_algebraMap, map_id]
    refine ⟨c.sum fun i a ↦ map (algebraMap k R) a * F i, ?_, fun φ ↦ ?_⟩
    · rw [← hc, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hcomp]
    · rw [Finsupp.sum, map_sum]
      exact Ideal.sum_mem _ fun i _ ↦ by
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  choose G hG₀ hGI using hG
  -- The determinant of the matrix of coefficients in degree `N` is the element we look for.
  let M : Matrix D D R := .of fun m m' ↦ (G m).coeff m'.1
  refine ⟨M.det, ?_, ?_⟩
  · have h1 : M.map φ₀ = 1 := by
      ext m m'
      have := congrArg (fun p ↦ p.coeff m'.1) (hG₀ m)
      rw [Matrix.map_apply, Matrix.one_apply]
      refine (coeff_map _ _ _).symm.trans (this.trans ?_)
      rw [coeff_monomial]
      exact if_congr (Subtype.ext_iff.symm.trans eq_comm) rfl rfl
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, h1, Matrix.det_one]
    exact one_ne_zero
  · -- At a nontrivial common zero `x` the vector of the monomials of degree `N` in `x` is in the kernel of the matrix.
    rintro φ ⟨x, hx, h⟩
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun m ↦ ∏ i, x i ^ m.1 i, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      refine fun h0 ↦ pow_ne_zero N hj ?_
      have := congrFun h0 ⟨Finsupp.single j N, by simp [D, Finsupp.single_apply]⟩
      simpa [Finsupp.single_apply, Finset.prod_ite_eq] using this
    · ext m
      have hz : ∀ f ∈ I φ, eval x f = 0 := by
        intro f hf
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
          (fun a b _ hb ↦ by simp [hb]) hf
        rintro _ ⟨i, rfl⟩
        exact h i
      have := hz _ (homogeneousComponent_mem_of_mem (hI φ) (hGI m φ) N)
      rw [← aeval_eq_eval, (homogeneousComponent_isHomogeneous N _).aeval_eq_sum_finsuppAntidiag,
        ← Finset.sum_coe_sort] at this
      rw [Pi.zero_apply, ← this, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have h : m'.1.degree = N := by
        rw [Finsupp.degree_eq_sum]
        exact (Finset.mem_finsuppAntidiag.mp m'.2).1
      rw [coeff_homogeneousComponent, ite_eq_left h, coeff_map]
      rfl

end Elimination

section Closed

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The zero set of an element `p` of the symmetric algebra of `V`, as a polynomial function on the linear forms on `V`,
is Zariski closed. -/
theorem isClosed_setOf_lift_eq_zero (p : SymmetricAlgebra k V) :
    IsClosed[modulePolynomialTopology k (Module.Dual k V)] {A | SymmetricAlgebra.lift A p = 0} := by
  let b := Module.Basis.ofVectorSpace k V
  simpa only [b.lift_apply_eq_eval_equivMvPolynomial, Module.Dual.eval_apply] using
    isClosed_modulePolynomialTopology_eval_eq_zero (fun i ↦ Module.Dual.eval k V (b i))
      (SymmetricAlgebra.equivMvPolynomial b p)

end Closed

section Curve

variable {k M : Type*} [CommRing k] [IsDomain k] [AddCommGroup M] [Module k M]

/-- A polynomial curve in a module that does not lie in a Zariski closed set `Z` meets `Z` only finitely often. -/
theorem finite_setOf_eval_mem {Z : Set M} (hZ : IsClosed[modulePolynomialTopology k M] Z) (γ : PolynomialModule k M)
    {t₀ : k} (h₀ : PolynomialModule.eval t₀ γ ∉ Z) : {t : k | PolynomialModule.eval t γ ∈ Z}.Finite := by
  obtain ⟨S, rfl⟩ := isClosed_modulePolynomialTopology_iff.mp hZ
  simp only [Set.mem_ofPred_eq, not_forall] at h₀
  obtain ⟨p, hp, hp₀⟩ := h₀
  -- Along the curve, the polynomial function `p` is a polynomial `q` in the parameter.
  let q : Polynomial k :=
    MvPolynomial.aeval (fun φ ↦ PolynomialModule.equivPolynomial (PolynomialModule.map k φ γ)) p
  have hq (t : k) : q.eval t = MvPolynomial.eval (fun φ ↦ φ (PolynomialModule.eval t γ)) p := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    simp [← PolynomialModule.eval_map k _ γ t]
  have hq₀ : q ≠ 0 := fun h ↦ hp₀ (by rw [← hq, h, Polynomial.eval_zero])
  exact (Polynomial.finite_setOfPred_isRoot hq₀).subset fun t ht ↦ (hq t).trans (ht p hp)

/-- A line in a module that does not lie in a Zariski closed set `Z` meets `Z` only finitely often. -/
theorem finite_setOf_add_smul_mem {Z : Set M} (hZ : IsClosed[modulePolynomialTopology k M] Z) {x : M} (y : M)
    (hx : x ∉ Z) : {t : k | x + t • y ∈ Z}.Finite := by
  have h (t : k) : PolynomialModule.eval t (PolynomialModule.single k 0 x + PolynomialModule.single k 1 y) =
      x + t • y := by simp
  simpa only [h] using finite_setOf_eval_mem hZ
    (PolynomialModule.single k 0 x + PolynomialModule.single k 1 y) (t₀ := 0) (by simpa [h] using hx)

/-- **Contraction.** If a Zariski open set `O` contains the value at `0` of a polynomial curve, then it contains the
value at some `t ≠ 0`. -/
theorem exists_ne_zero_eval_mem [Infinite k] {O : Set M} (hO : IsOpen[modulePolynomialTopology k M] O)
    (γ : PolynomialModule k M) (h₀ : PolynomialModule.eval 0 γ ∈ O) :
    ∃ t : k, t ≠ 0 ∧ PolynomialModule.eval t γ ∈ O := by
  let := modulePolynomialTopology k M
  obtain ⟨t, ht⟩ := ((finite_setOf_eval_mem hO.isClosed_compl γ fun h ↦ h h₀).insert 0).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not] at ht
  exact ⟨t, ht⟩

end Curve

section Cone

variable {k M V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup M] [Module k M] [Module.Finite k M]
  [AddCommGroup V] [Module k V]

/-- **Elimination for linear conditions on a cone.** Let `S` be a set of homogeneous polynomial functions on a
finite-dimensional space `M` over an algebraically closed field, and let `T` be a set of linear maps `M → V`. Then the
linear forms `A` on `V` for which some common zero `x ≠ 0` of `S` satisfies `A(f(x)) = 0` for all `f ∈ T` form a Zariski
closed set. -/
theorem isClosed_setOf_exists_mem_cone (S : Set (SymmetricAlgebra k (Module.Dual k M)))
    (hS : ∀ P ∈ S, ∃ d, P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M) d)
    (T : Set (M →ₗ[k] V)) :
    IsClosed[modulePolynomialTopology k (Module.Dual k V)] {A | ∃ x : M, x ≠ 0 ∧
      (∀ P ∈ S, SymmetricAlgebra.lift (Module.Dual.eval k M x) P = 0) ∧ ∀ f ∈ T, A (f x) = 0} := by
  classical
  let b := Module.finBasis k M
  -- The conditions are homogeneous polynomials in the coordinates of `x` with coefficients in `Sym V`.
  let F : S ⊕ T → MvPolynomial (Fin (Module.finrank k M)) (SymmetricAlgebra k V) :=
    Sum.elim (fun P ↦ MvPolynomial.map (algebraMap k _) (SymmetricAlgebra.equivMvPolynomial b.dualBasis P.1))
      fun f ↦ ∑ i, MvPolynomial.C (SymmetricAlgebra.ι k V (f.1 (b i))) * MvPolynomial.X i
  have hF (i) : ∃ d, (F i).IsHomogeneous d := by
    rcases i with P | f
    · obtain ⟨d, hd⟩ := hS P.1 P.2
      exact ⟨d, ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k _ _ d _).mpr hd).map _⟩
    · exact ⟨1, MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ i)⟩
  have hFl (A : Module.Dual k V) (P : S) (x : M) : MvPolynomial.eval (b.equivFun x)
      (MvPolynomial.map (SymmetricAlgebra.lift A : SymmetricAlgebra k V →+* k) (F (.inl P))) =
        SymmetricAlgebra.lift (Module.Dual.eval k M x) P.1 := by
    have h : (SymmetricAlgebra.lift A : SymmetricAlgebra k V →+* k).comp (algebraMap k _) = RingHom.id k :=
      (SymmetricAlgebra.lift A).comp_algebraMap
    simp only [F, Sum.elim_inl]
    rw [b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis, MvPolynomial.map_map, h, MvPolynomial.map_id]
  have hFr (A : Module.Dual k V) (f : T) (x : M) : MvPolynomial.eval (b.equivFun x)
      (MvPolynomial.map (SymmetricAlgebra.lift A : SymmetricAlgebra k V →+* k) (F (.inr f))) = A (f.1 x) := by
    have h : A (f.1 x) = ∑ i, b.repr x i * A (f.1 (b i)) := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp [F, h, mul_comm]
  have key (A : Module.Dual k V) : (∃ x : M, x ≠ 0 ∧
      (∀ P ∈ S, SymmetricAlgebra.lift (Module.Dual.eval k M x) P = 0) ∧ ∀ f ∈ T, A (f x) = 0) ↔
      ∃ x : Fin (Module.finrank k M) → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x
        (MvPolynomial.map (SymmetricAlgebra.lift A : SymmetricAlgebra k V →+* k) (F i)) = 0 := by
    rw [← b.equivFun.toEquiv.exists_congr_right]
    refine exists_congr fun x ↦ ?_
    simp only [LinearEquiv.coe_toEquiv, ne_eq, EmbeddingLike.map_eq_zero_iff, Sum.forall, hFl, hFr, Subtype.forall]
  -- Every linear form outside the set is separated from it by a polynomial function.
  let := modulePolynomialTopology k (Module.Dual k V)
  refine isClosed_of_closure_subset fun A hA ↦ ?_
  by_contra hA'
  rw [Set.mem_ofPred_eq, key] at hA'
  push Not at hA'
  obtain ⟨r, hr, h⟩ := exists_apply_ne_zero_of_forall_eval_eq_zero_imp F hF (SymmetricAlgebra.lift A) fun x hx ↦ by
    by_contra hx0
    obtain ⟨i, hi⟩ := hA' x hx0
    exact hi (hx i)
  exact hr (closure_minimal (fun B hB ↦ h _ ((key B).mp hB)) (isClosed_setOf_lift_eq_zero r) hA)

end Cone

end Functoriality
