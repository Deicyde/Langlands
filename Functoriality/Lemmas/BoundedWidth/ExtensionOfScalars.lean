/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.BaseChange
import Mathlib.RingTheory.Nullstellensatz

/-!
# Extension of scalars for equivariant maps between tensor powers

Let `k` be a field that contains an algebraically closed field `K`. This file extends the scalars of a linear map
`(Kⁿ)^{⊗ d} → (Kⁿ)^{⊗ e}` from `K` to `k` (`tensorMapBaseChange`) and proves that the result is compatible with
composition, with the action of the symmetric groups, and with orthogonal groups: a map that commutes with the
isometries of the split symmetric form over `K` gives a map that commutes with the isometries over `k`
(`tensorMapBaseChange_comp_tensorPowerRep`).

The last statement is not formal, because the group of the isometries over `k` is much larger than the one over `K`. The
condition on an isometry `g` is that certain polynomials over `K` in the entries of `g` vanish. By Hilbert's
Nullstellensatz they vanish at all points over `k` if they vanish at all points over `K`
(`aeval_eq_zero_of_forall_aeval_eq_zero`).

In `Functoriality.Lemmas.BoundedWidth.SchurFunctor` this is used with an algebraic closure `K` of the rational numbers,
to transfer a statement about Weyl modules, which is available for fields in the lowest universe, to all algebraically
closed fields of characteristic zero.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix Module MvPolynomial TauCeti
open TauCeti.AntidiagonalSpecialOrthogonal
open scoped TensorProduct

namespace Functoriality

/-! ### Points over larger fields -/

/-- **Points over larger fields.** Let `K` be an algebraically closed field and `k` a field that contains `K`. Let `p`
and `q i` be polynomials over `K` in finitely many variables. If `p` vanishes at all common zeros of the `q i` with
coordinates in `K`, then it vanishes at all common zeros of the `q i` with coordinates in `k`. This is a consequence of
Hilbert's Nullstellensatz: some power of `p` lies in the ideal that the `q i` generate. -/
theorem aeval_eq_zero_of_forall_aeval_eq_zero {K k σ ι : Type*} [Field K] [IsAlgClosed K] [Field k] [Algebra K k]
    [Finite σ] {p : MvPolynomial σ K} {q : ι → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, aeval x (q i) = 0) → aeval x p = 0) {x : σ → k} (hx : ∀ i, aeval x (q i) = 0) :
    aeval x p = 0 := by
  have hp : p ∈ (Ideal.span (Set.range q)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span]
    exact fun y hy ↦ h y fun i ↦ hy _ ⟨i, rfl⟩
  obtain ⟨m, hm⟩ := hp
  have h1 : Ideal.span (Set.range q) ≤ RingHom.ker (aeval (R := K) x).toRingHom :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hx)
  exact eq_zero_of_pow_eq_zero ((map_pow (aeval x) p m).symm.trans (h1 hm))

/-! ### Maps between tensor powers -/

section Tensor

variable (K k : Type*) [Field K] [Field k] [Algebra K k] {n d e : ℕ}

/-- The extension of scalars from `K` to `k` of a linear map `(Kⁿ)^{⊗ d} → (Kⁿ)^{⊗ e}`, as a map between the tensor
powers of `kⁿ`. -/
noncomputable def tensorMapBaseChange :
    ((⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) →+ (⨂[k]^d (Fin n → k)) →ₗ[k] ⨂[k]^e (Fin n → k) where
  toFun f := (tensorPowerBaseChange K k n e).toLinearMap ∘ₗ f.baseChange k ∘ₗ
    (tensorPowerBaseChange K k n d).symm.toLinearMap
  map_zero' := by rw [LinearMap.baseChange_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  map_add' f g := by rw [LinearMap.baseChange_add, LinearMap.add_comp, LinearMap.comp_add]

variable {K}

/-- Extension of scalars commutes with the composition of maps. -/
theorem tensorMapBaseChange_comp {l : ℕ} (g : (⨂[K]^e (Fin n → K)) →ₗ[K] ⨂[K]^l (Fin n → K))
    (f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) :
    tensorMapBaseChange K k (g ∘ₗ f) = tensorMapBaseChange K k g ∘ₗ tensorMapBaseChange K k f := by
  refine LinearMap.ext fun x ↦ ?_
  simp [tensorMapBaseChange, LinearMap.baseChange_comp]

/-- The coordinates of the value of an extended map at an element of the standard basis. -/
private theorem repr_tensorMapBaseChange_basis (f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) (I : Fin d → Fin n)
    (J : Fin e → Fin n) :
    (tensorPowerBasis k n e).repr (tensorMapBaseChange K k f (tensorPowerBasis k n d I)) J =
      algebraMap K k ((tensorPowerBasis K n e).repr (f (tensorPowerBasis K n d I)) J) := by
  change (tensorPowerBasis k n e).repr (tensorPowerBaseChange K k n e (f.baseChange k
    ((tensorPowerBaseChange K k n d).symm (tensorPowerBasis k n d I)))) J = _
  rw [tensorPowerBaseChange_symm_basis, LinearMap.baseChange_tmul, tensorPowerBasis_repr_tensorPowerBaseChange_tmul,
    mul_one]

/-- The extension of scalars of the action of an element of the group algebra of the symmetric group. -/
theorem tensorMapBaseChange_permTensorAction (a : MonoidAlgebra K (Equiv.Perm (Fin d))) :
    tensorMapBaseChange K k ((permTensorAction K n d).asAlgebraHom a) =
      (permTensorAction k n d).asAlgebraHom (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K k) a) := by
  have h := tensorPowerEndBaseChange_one_tmul_permTensorActionAlgHom K k n d a
  rw [permTensorActionAlgHom_def, permTensorActionAlgHom_def] at h
  rw [← h]
  refine LinearMap.ext fun x ↦ ?_
  rw [tensorPowerEndBaseChange_tmul_apply, one_smul]
  rfl

/-- The extension of scalars of the action of a Young symmetrizer is the action of the Young symmetrizer. -/
theorem tensorMapBaseChange_youngSymmetrizer [CharZero K] [CharZero k] (μ : d.Partition) :
    tensorMapBaseChange K k ((permTensorAction K n d).asAlgebraHom (μ.youngSymmetrizer K)) =
      (permTensorAction k n d).asAlgebraHom (μ.youngSymmetrizer k) := by
  rw [tensorMapBaseChange_permTensorAction]
  congr 1
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun σ ↦ ?_)
  rw [MonoidAlgebra.coeff_mapAlgHom, Nat.Partition.youngSymmetrizer_def, Nat.Partition.youngSymmetrizer_def,
    MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_domCongr, YoungTableau.youngSymmetrizerOver_coeff,
    YoungTableau.youngSymmetrizerOver_coeff, Algebra.ofId_apply, eq_ratCast, eq_ratCast, map_ratCast]

variable (K) in
/-- The extension of scalars from `K` to `K` changes nothing. -/
private theorem tensorMapBaseChange_self (f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) :
    tensorMapBaseChange K K f = f :=
  (tensorPowerBasis K n d).ext fun I ↦ (tensorPowerBasis K n e).ext_elem fun J ↦
    repr_tensorMapBaseChange_basis K f I J

/-! ### Equivariant maps -/

/-- The polynomials in the entries of an `n × n` matrix `g` that are the entries of `f ∘ g^{⊗ d} - g^{⊗ e} ∘ f`. -/
private noncomputable def commutatorEntry (f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) (I : Fin d → Fin n)
    (J : Fin e → Fin n) : MvPolynomial (Fin n × Fin n) K :=
  ∑ L, C ((tensorPowerBasis K n e).repr (f (tensorPowerBasis K n d L)) J) * ∏ i, X (L i, I i) -
    ∑ L, C ((tensorPowerBasis K n e).repr (f (tensorPowerBasis K n d I)) L) * ∏ i, X (J i, L i)

/-- The value of `commutatorEntry` at a matrix over a larger field. -/
private theorem aeval_commutatorEntry (f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)) (g : GL (Fin n) k)
    (I : Fin d → Fin n) (J : Fin e → Fin n) :
    aeval (fun ij : Fin n × Fin n ↦ g.1 ij.1 ij.2) (commutatorEntry f I J) = (tensorPowerBasis k n e).repr
      ((tensorMapBaseChange K k f ∘ₗ tensorPowerRep k n d g - tensorPowerRep k n e g ∘ₗ tensorMapBaseChange K k f)
        (tensorPowerBasis k n d I)) J := by
  have h1 {l : ℕ} (I : Fin l → Fin n) : tensorPowerRep k n l g (tensorPowerBasis k n l I) =
      ∑ L, (∏ i, g.1 (L i) (I i)) • tensorPowerBasis k n l L := by
    simpa [Representation.tensorPower_apply] using g.1.piTensorProductMap_tensorPowerBasis I
  have h2 : tensorPowerRep k n e g (tensorMapBaseChange K k f (tensorPowerBasis k n d I)) =
      ∑ L, algebraMap K k ((tensorPowerBasis K n e).repr (f (tensorPowerBasis K n d I)) L) •
        tensorPowerRep k n e g (tensorPowerBasis k n e L) := by
    conv_lhs => rw [← (tensorPowerBasis k n e).sum_repr (tensorMapBaseChange K k f (tensorPowerBasis k n d I))]
    simp only [map_sum, map_smul, repr_tensorMapBaseChange_basis]
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_sub, _root_.sub_apply,
    commutatorEntry, map_sub]
  congr 1
  · simp only [map_sum, map_smul, map_mul, map_prod, aeval_X, algHom_C, _root_.sum_apply, _root_.smul_apply,
      repr_tensorMapBaseChange_basis, smul_eq_mul, mul_comm]
  · simp only [h1, map_sum, map_smul, map_mul, map_prod, aeval_X, algHom_C, _root_.sum_apply, _root_.smul_apply,
      Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- A matrix that preserves the split form is invertible. -/
private theorem exists_generalLinear_eq {k : Type*} [Field k] {g : Matrix (Fin n) (Fin n) k}
    (hg : g * formMatrix k n * gᵀ = formMatrix k n) : ∃ g' : GL (Fin n) k, g'.1 = g :=
  have h := (mul_formMatrix_mul_transpose_eq_iff g).1 hg
  ⟨⟨g, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

variable (K n) in
/-- The matrix of the polynomials in the entries of an `n × n` matrix `g` that are the entries of `g * J * gᵀ - J`,
where `J` is the matrix of the split form. -/
private noncomputable def isometryMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  mvPolynomialX (Fin n) (Fin n) K * formMatrix _ n * (mvPolynomialX (Fin n) (Fin n) K)ᵀ - formMatrix _ n

/-- The common zeros of the entries of `isometryMatrix` are the matrices that preserve the split form. -/
private theorem forall_aeval_isometryMatrix_eq_zero_iff (x : Matrix (Fin n) (Fin n) k) :
    (∀ ij : Fin n × Fin n, aeval (fun ij ↦ x ij.1 ij.2) (isometryMatrix K n ij.1 ij.2) = 0) ↔
      x * formMatrix k n * xᵀ = formMatrix k n := by
  have h1 := mvPolynomialX_mapMatrix_aeval K x
  rw [AlgHom.mapMatrix_apply] at h1
  have h2 : (isometryMatrix K n).map (aeval fun ij : Fin n × Fin n ↦ x ij.1 ij.2) =
      x * formMatrix k n * xᵀ - formMatrix k n := by
    rw [isometryMatrix, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, transpose_map, h1,
      map_formMatrix _ _ _ (map_zero _) (map_one _)]
  rw [← sub_eq_zero, ← h2, ← Matrix.ext_iff, Prod.forall]
  rfl

/-- **Equivariance over larger fields.** Let `K` be an algebraically closed field and `k` a field that contains `K`. If
a linear map `(Kⁿ)^{⊗ d} → (Kⁿ)^{⊗ e}` commutes with the isometries of the split symmetric form over `K`, then its
extension of scalars commutes with the isometries over `k`. -/
theorem tensorMapBaseChange_comp_tensorPowerRep [IsAlgClosed K] {f : (⨂[K]^d (Fin n → K)) →ₗ[K] ⨂[K]^e (Fin n → K)}
    (hf : ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix K n),
      f ∘ₗ tensorPowerRep K n d g = tensorPowerRep K n e g ∘ₗ f)
    {g : GL (Fin n) k} (hg : g ∈ ConstantForm.pointsSubgroup (formMatrix k n)) :
    tensorMapBaseChange K k f ∘ₗ tensorPowerRep k n d g = tensorPowerRep k n e g ∘ₗ tensorMapBaseChange K k f := by
  refine sub_eq_zero.1 ((tensorPowerBasis k n d).ext fun I ↦ (tensorPowerBasis k n e).ext_elem fun J ↦ ?_)
  rw [← aeval_commutatorEntry, LinearMap.zero_apply, map_zero, _root_.zero_apply]
  refine aeval_eq_zero_of_forall_aeval_eq_zero (q := fun ij : Fin n × Fin n ↦ isometryMatrix K n ij.1 ij.2)
    (fun x hx ↦ ?_) ((forall_aeval_isometryMatrix_eq_zero_iff k g.1).2 ((ConstantForm.mem_pointsSubgroup_iff g).1 hg))
  have hx' := (forall_aeval_isometryMatrix_eq_zero_iff K (Matrix.of fun i j ↦ x (i, j))).1 hx
  obtain ⟨g', hg'⟩ := exists_generalLinear_eq hx'
  have h1 : tensorMapBaseChange K K f ∘ₗ tensorPowerRep K n d g' -
      tensorPowerRep K n e g' ∘ₗ tensorMapBaseChange K K f = 0 := by
    rw [tensorMapBaseChange_self]
    exact sub_eq_zero.2 (hf g' ((ConstantForm.mem_pointsSubgroup_iff g').2 (hg' ▸ hx')))
  have h2 := aeval_commutatorEntry K f g' I J
  rw [h1, LinearMap.zero_apply, map_zero, _root_.zero_apply, hg'] at h2
  exact h2

end Tensor

end Functoriality
