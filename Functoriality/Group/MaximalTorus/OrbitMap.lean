/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Functoriality.Group.MaximalTorus.Dominant
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Translates of a subspace of a representation

Let `V` be a finite-dimensional representation of an integral affine algebraic group `G` over an algebraically closed
field, and let `W` be a subspace of `V`. Suppose that for all `w` in a nonempty open subset of `W`, the space `V` is the
sum of `W` and of the tangent space `Lie(G) w` of the orbit of `w`. We show that the translates `g w` of these `w`
contain a nonempty open subset of `V` (`exists_ne_zero_forall_exists_basePointsRepresentation_eq`).

The condition says that the differential of the map `G × W → V`, `(g, w) ↦ g w` is surjective at the points `(1, w)`.

## The proof

Let `q` be a polynomial function on `V` that vanishes at all these translates, and let `v = g w` be one of them. The
derivative of `q` at `v` is zero in the direction of `g W`, because `q` vanishes at almost all points of the lines
through `v` in these directions. It is zero in the direction of `g Lie(G) w`, because `q` vanishes on the orbit. These
directions span `V`. So the partial derivatives of `q` vanish at all the translates too. The set of the polynomials that
vanish at all the translates is also closed under taking roots, and it contains no nonzero constant. So it contains only
`0`, by `eq_zero_of_mem_of_forall_pderiv_mem_of_pow`.

Hence the map `G × W → V` is dominant, and its image contains a nonempty open set by
`exists_ne_zero_forall_exists_comp_eq`. The proof works in every characteristic, and it needs no theorem about the
smoothness of morphisms.
-/

@[expose] public section

open MvPolynomial TauCeti

namespace Functoriality

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The values of the restriction of a polynomial to a line. -/
private theorem eval_aeval_line {ι K : Type*} [Field K] (s v : ι → K) (t : K) (p : MvPolynomial ι K) :
    (aeval (fun i ↦ Polynomial.C (s i) + Polynomial.C (v i) * Polynomial.X) p).eval t = eval (s + t • v) p := by
  have h : (Polynomial.aeval t).comp (aeval fun i ↦ Polynomial.C (s i) + Polynomial.C (v i) * Polynomial.X) =
      aeval (R := K) (s + t • v) := algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  simpa using DFunLike.congr_fun h p

/-- If a polynomial `q` vanishes at all but finitely many points of a line, then its derivative at a point of the line
in the direction of the line is zero. -/
private theorem sum_eval_pderiv_mul_eq_zero {ι K : Type*} [Field K] [Infinite K] [Fintype ι] {q : MvPolynomial ι K}
    {s v : ι → K} {h : Polynomial K} (hh : h ≠ 0) (hq : ∀ t : K, h.eval t ≠ 0 → eval (s + t • v) q = 0) :
    ∑ i, eval s (pderiv i q) * v i = 0 := by
  let f : ι → Polynomial K := fun i ↦ Polynomial.C (s i) + Polynomial.C (v i) * Polynomial.X
  have heval (t : K) (p : MvPolynomial ι K) : (aeval f p).eval t = eval (s + t • v) p := eval_aeval_line s v t p
  have hzero : aeval f q = 0 := by
    refine (mul_eq_zero.mp (Polynomial.funext fun t ↦ ?_ : aeval f q * h = 0)).resolve_right hh
    rw [Polynomial.eval_mul, heval, Polynomial.eval_zero, mul_eq_zero, or_iff_not_imp_right]
    exact hq t
  have hder := congrArg (Polynomial.eval 0) (Derivation.map_aeval_eq_sum Polynomial.derivative' f q)
  rw [hzero, map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at hder
  rw [hder]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, Polynomial.eval_mul, heval, zero_smul, add_zero]
  simp [f]

variable {K B V : Type*} [Field K] [CommRing B] [HopfAlgebra K B] [AddCommGroup V] [Module K V] [Comodule K B V]

/-- If a polynomial function `q` on a representation vanishes on the orbit of `s`, then its derivative at `s` in the
direction of the orbit is zero. The statement is for the translate of `s` by a point `g`. -/
private theorem sum_eval_pderiv_mul_differential_eq_zero {ι : Type*} [Fintype ι] [IsAlgClosed K]
    [Algebra.FiniteType K B] [IsReduced B] (b : Module.Basis ι K V) {q : MvPolynomial ι K} (g : WithConv (B →ₐ[K] K))
    {w : V} (hq : ∀ x : WithConv (B →ₐ[K] K),
      eval (fun i ↦ b.coord i (Comodule.basePointsRepresentation V g (Comodule.basePointsRepresentation V x w))) q = 0)
    (d : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    ∑ i, eval (fun i ↦ b.coord i (Comodule.basePointsRepresentation V g w)) (pderiv i q) *
      b.coord i (Comodule.basePointsRepresentation V g (Comodule.differential d w)) = 0 := by
  let φ (i : ι) : Module.Dual K V := (b.coord i).comp (Comodule.basePointsRepresentation V g)
  let c (i : ι) : B := Comodule.matrixCoefficient (φ i) w
  -- The function `x ↦ q (g x w)` on the group vanishes at all points, so it is zero.
  have heval (x : WithConv (B →ₐ[K] K)) (p : MvPolynomial ι K) :
      x.ofConv (aeval c p) = eval (fun i ↦ φ i (Comodule.basePointsRepresentation V x w)) p := by
    have h : x.ofConv.comp (aeval c) = aeval (R := K) fun i ↦ φ i (Comodule.basePointsRepresentation V x w) :=
      algHom_ext fun i ↦ by simp [c]
    simpa using DFunLike.congr_fun h p
  have hzero : aeval c q = 0 := eq_of_forall_algHom_apply_eq (k := K) (K := K) fun x ↦ by
    rw [map_zero, ← WithConv.ofConv_toConv x, heval]
    exact hq _
  have hder := congrArg (Bialgebra.CounitAlgebra.algEquivSelf K B K) (d.map_aeval_eq_sum c q)
  rw [hzero, map_zero, map_zero, map_sum] at hder
  rw [hder]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := heval 1 (pderiv i q)
  rw [map_one] at h1
  rw [Bialgebra.CounitAlgebra.algEquivSelf_smul, Algebra.algebraMap_self_apply]
  refine congrArg₂ (· * ·) ?_ (d.apply_matrixCoefficient (φ i) w).symm
  simpa [φ] using h1.symm

/-- **Translates of a subspace of a representation.** Let `K` be algebraically closed, let `G` be the affine group over
`K` whose Hopf algebra `B` is an integral domain of finite type, let `V` be a finite-dimensional representation of `G`,
and let `W` be a subspace of `V`. Let `h` be a nonzero polynomial function on `W` such that for all `w` in `W` with
`h w ≠ 0` the space `V` is the sum of `W` and of the tangent space of the orbit of `w`. Then there is a nonzero
polynomial function on `V` such that every vector at which it does not vanish is the translate `g w` of a `w` in `W`
with `h w ≠ 0`.

The functions are given by polynomials in the coordinates with respect to bases of `V` and `W`. -/
theorem exists_ne_zero_forall_exists_basePointsRepresentation_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [IsAlgClosed K]
    [Algebra.FiniteType K B] [IsDomain B] (b : Module.Basis ι K V) {W : Submodule K V} (c : Module.Basis κ K W)
    {h : MvPolynomial κ K} (hh : h ≠ 0)
    (hW : ∀ w : W, eval (c.repr w) h ≠ 0 → W ⊔ LinearMap.range
      ((Comodule.differential (R := K) (H := B) (M := V)).toLinearMap.flip w) = ⊤) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ v : V, eval (b.repr v) p ≠ 0 →
      ∃ (g : WithConv (B →ₐ[K] K)) (w : W), eval (c.repr w) h ≠ 0 ∧ Comodule.basePointsRepresentation V g w = v := by
  have : Module.Finite K V := .of_basis b
  -- The set of the translates `g w` with `h w ≠ 0`, in coordinates, is Zariski dense.
  have hdense {q : MvPolynomial ι K} (hq : ∀ (g : WithConv (B →ₐ[K] K)) (w : W), eval (c.repr w) h ≠ 0 →
      eval (b.repr (Comodule.basePointsRepresentation V g w)) q = 0) : q = 0 := by
    let S : Set (MvPolynomial ι K) := {q | ∀ (g : WithConv (B →ₐ[K] K)) (w : W), eval (c.repr w) h ≠ 0 →
      eval (b.repr (Comodule.basePointsRepresentation V g w)) q = 0}
    refine eq_zero_of_mem_of_forall_pderiv_mem_of_pow (S := S) (fun q hq i g w hw ↦ ?_) (fun a ha ↦ ?_)
      (fun q n hn hq g w hw ↦ ?_) hq
    · let D : Module.Dual K V :=
        ∑ i, eval (b.repr (Comodule.basePointsRepresentation V g w)) (pderiv i q) • b.coord i
      have hD : D ∘ₗ Comodule.basePointsRepresentation V g = 0 := by
        rw [← LinearMap.ker_eq_top, eq_top_iff, ← hW w hw, sup_le_iff]
        constructor
        · -- The derivative in the direction of a vector `u` of `W`: the polynomial vanishes on a line.
          intro u hu
          let f : Polynomial K := aeval (fun j ↦ Polynomial.C (c.repr w j) + Polynomial.C (c.repr ⟨u, hu⟩ j) *
            Polynomial.X) h
          have hf (t : K) : f.eval t = eval (c.repr (w + t • ⟨u, hu⟩)) h := by
            rw [eval_aeval_line, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul]
          have := sum_eval_pderiv_mul_eq_zero (q := q) (s := b.repr (Comodule.basePointsRepresentation V g w))
            (v := b.repr (Comodule.basePointsRepresentation V g u)) (h := f) (fun h0 ↦ hw ?_) fun t ht ↦ ?_
          · simpa [D] using this
          · simpa [h0] using (hf 0).symm
          · rw [hf] at ht
            simpa using hq g _ ht
        · rintro _ ⟨d, rfl⟩
          have := sum_eval_pderiv_mul_differential_eq_zero b (q := q) g (w := (w : V)) (fun x ↦ ?_) d
          · simpa [D] using this
          · simpa using hq (g * x) w hw
      have hsurj : D (b i) = 0 := by
        have := DFunLike.congr_fun hD (Comodule.basePointsRepresentation V g⁻¹ (b i))
        simpa using this
      classical
      simpa [D, Finsupp.single_apply] using hsurj
    · obtain ⟨x, hx⟩ : ∃ x : κ → K, eval x h ≠ 0 := by
        by_contra! h0
        exact hh (MvPolynomial.funext fun x ↦ by rw [h0 x, map_zero])
      have hx' : c.repr (c.equivFun.symm x) = x := c.equivFun.apply_symm_apply x
      simpa using ha 1 (c.equivFun.symm x) (by rwa [hx'])
    · exact pow_eq_zero_iff hn |>.mp (by simpa using hq g w hw)
  -- The map `(g, w) ↦ g w` on functions.
  let Θ : MvPolynomial ι K →ₐ[K] MvPolynomial κ B :=
    aeval fun i ↦ ∑ j, C (Comodule.matrixCoefficient (b.coord i) (c j : V)) * X j
  have hΘ (y : MvPolynomial κ B →ₐ[K] K) (q : MvPolynomial ι K) : y (Θ q) = eval (b.repr
      (Comodule.basePointsRepresentation V (.toConv (y.comp (IsScalarTower.toAlgHom K B _)))
        (c.equivFun.symm fun j ↦ y (X j) : W))) q := by
    have h : y.comp Θ = aeval (R := K) (b.repr
        (Comodule.basePointsRepresentation V (.toConv (y.comp (IsScalarTower.toAlgHom K B _)))
          (c.equivFun.symm fun j ↦ y (X j) : W))) := by
      refine algHom_ext fun i ↦ ?_
      have hy (x : B) : y (C x) = (y.comp (IsScalarTower.toAlgHom K B _)) x := rfl
      have hc (j : κ) := Comodule.apply_matrixCoefficient (.toConv (y.comp (IsScalarTower.toAlgHom K B _)))
        (b.coord i) (c j : V)
      rw [WithConv.ofConv_toConv] at hc
      simp only [Θ, AlgHom.comp_apply, aeval_X, map_sum, map_mul, hy, hc, Module.Basis.equivFun_symm_apply,
        AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
    simpa using DFunLike.congr_fun h q
  have hinj : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).mpr fun q hq ↦ hdense fun g w _ ↦ ?_
    have := hΘ (aevalTower g.ofConv (c.repr w)) q
    rw [hq, map_zero, aevalTower_comp_toAlgHom, WithConv.toConv_ofConv] at this
    simp only [aevalTower_X] at this
    rw [this]
    congr
    exact (c.equivFun.symm_apply_apply w).symm
  have : Algebra.FiniteType K (MvPolynomial κ B) := .trans (S := B) inferInstance inferInstance
  obtain ⟨p, hp, hlift⟩ := exists_ne_zero_forall_exists_comp_eq Θ hinj (h := map (algebraMap K B) h) (by
    rwa [Ne, map_eq_zero_iff _ (map_injective _ (algebraMap K B).injective)])
  refine ⟨p, hp, fun v hv ↦ ?_⟩
  obtain ⟨y, hy, hyh⟩ := hlift (aeval (b.repr v)) (by simpa using hv)
  refine ⟨.toConv (y.comp (IsScalarTower.toAlgHom K B _)), c.equivFun.symm fun j ↦ y (X j), ?_, ?_⟩
  · have h1 : y.comp (mapAlgHom (Algebra.ofId K B)) = aeval (R := K) fun j ↦ y (X j) :=
      algHom_ext fun j ↦ by simp
    have h2 : c.repr (c.equivFun.symm fun j ↦ y (X j)) = fun j ↦ y (X j) := c.equivFun.apply_symm_apply _
    have h3 : y (map (algebraMap K B) h) = eval (fun j ↦ y (X j)) h := by
      simpa using DFunLike.congr_fun h1 h
    rwa [h2, ← h3]
  · refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h1 := hΘ y (X i)
    have h2 := DFunLike.congr_fun hy (X i)
    rw [AlgHom.comp_apply, h1] at h2
    simpa using h2

end Functoriality
