/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearBorel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel

/-!
# The Borel subgroups of `GL_n` over a field

* `exists_eq_conjugate_upperTriangular_of_isBorelOver`: every Borel subgroup of `GL_n` over a field `K` is the conjugate
  of the group of upper triangular matrices by a point of `GL_n(K)`.
* `exists_eq_conjugate_generalLinearBorel`: the same over a completion `F_v` of a global function field `F`, for the
  base change of `GL_n` from `F`.

The definition of `IsSatakeParameter` allows every Borel subgroup over `F_v`. With the second statement it is enough to
consider the upper triangular matrices, see `Functoriality.Examples.GeneralLinearSatake`.

## The proof

Over an algebraically closed field the statement is in TauCeti. Let `L` be an algebraic closure of `K`. Over `L` the
Borel subgroup is `P B P⁻¹` for the group `B` of upper triangular matrices and an invertible matrix `P` over `L`. It is
enough to find an invertible matrix `U` over `K` such that `P⁻¹ U` is upper triangular: then `U B U⁻¹` is contained in
the given Borel subgroup, and so the two are equal (`eq_of_isBorel_of_le`).

In other words, the flag of the columns of `P` has to be defined over `K`. The field `L` need not be separable over `K`,
so there is no Galois descent here. Instead the proof considers the linear functions `x ↦ tr(a x)` in the ideal of the
subgroup, for matrices `a` over `L`. They are the ones for which `P⁻¹ a P` is strictly upper triangular
(`traceForm_mem_definingHopfIdeal_iff`). Since the ideal is defined over `K`, this space of matrices is stable under all
`K`-linear maps from `L` to `K`, applied to the entries. By induction on the steps of the flag, the subspaces of the
flag are stable under these maps too, and so they are defined over `K` (`exists_isUpperTriangular_inv_mul_map`).
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

section Flag

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Finitely many elements of an extension `L` of a field `K` are linear combinations, with the same coefficients, of
their images under linear maps from `L` to `K`. -/
private theorem exists_eq_sum_mul_algebraMap {ι : Type*} [Finite ι] (x : ι → L) :
    ∃ (s : Finset L) (φ : L → L →ₗ[K] K), ∀ i, x i = ∑ a ∈ s, a * algebraMap K L (φ a (x i)) := by
  classical
  have := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace K L
  let t := Finset.univ.biUnion fun i ↦ (b.repr (x i)).support
  have hb (i : ι) : x i = ∑ a ∈ t, b a * algebraMap K L (b.coord a (x i)) := by
    conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i ↦ (b.repr (x i)).support)
      (Finset.mem_univ i)) _ (by simp)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Algebra.smul_def, mul_comm, Module.Basis.coord_apply]
  refine ⟨t.map ⟨b, b.injective⟩, Function.extend b b.coord 0, fun i ↦ (hb i).trans ?_⟩
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Function.Embedding.coeFn_mk, b.injective.extend_apply]

variable {n : ℕ}

/-- The product of a strictly upper triangular matrix with a vector whose coordinates vanish from the place `j + 1` on
has zero coordinates from the place `j` on. -/
private theorem mulVec_eq_zero {A : Matrix (Fin n) (Fin n) L} (hA : ∀ a b, b ≤ a → A a b = 0) {j : ℕ} {w : Fin n → L}
    (hw : ∀ a : Fin n, j + 1 ≤ a → w a = 0) (a : Fin n) (ha : j ≤ a) : A.mulVec w a = 0 := by
  rw [Matrix.mulVec_eq_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Pi.smul_apply, Matrix.transpose_apply, op_smul_eq_mul]
  obtain hb | hb := le_or_gt b a
  · rw [hA a b hb, zero_mul]
  · rw [hw b (ha.trans_lt (Fin.lt_def.mp hb)), mul_zero]

/-- Let `P` be an invertible matrix over an extension `L` of a field `K`. If the matrices `A` for which `P⁻¹ A P` is
strictly upper triangular are stable under the `K`-linear maps `L → K`, applied to the entries, then the flag of the
columns of `P` is defined over `K`: there is an invertible matrix `U` over `K` such that `P⁻¹ U` is upper triangular. -/
private theorem exists_isUpperTriangular_inv_mul_map (P : GL (Fin n) L)
    (hP : ∀ A : Matrix (Fin n) (Fin n) L, (∀ a b, b ≤ a → (P⁻¹.val * A * P.val) a b = 0) → ∀ φ : L →ₗ[K] K,
      ∀ a b, b ≤ a → (P⁻¹.val * (A.map φ).map (algebraMap K L) * P.val) a b = 0) :
    ∃ U : GL (Fin n) K, (P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap K L) U).val.IsUpperTriangular := by
  have hPP (w : Fin n → L) : P.val.mulVec (P⁻¹.val.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hPA (A : Matrix (Fin n) (Fin n) L) (w : Fin n → L) :
      P⁻¹.val.mulVec (A.mulVec w) = (P⁻¹.val * A * P.val).mulVec (P⁻¹.val.mulVec w) := by
    rw [← Matrix.mulVec_mulVec, hPP, Matrix.mulVec_mulVec]
  have hP₁ (a b : Fin n) : P⁻¹.val.mulVec (fun i ↦ P.val i b) a = (1 : Matrix (Fin n) (Fin n) L) a b := by
    rw [← Units.val_one, ← inv_mul_cancel P]
    rfl
  -- the subspaces of the flag are stable under the `K`-linear maps from `L` to `K`
  have hφ (φ : L →ₗ[K] K) (j : ℕ) : ∀ w : Fin n → L, (∀ a : Fin n, j ≤ a → P⁻¹.val.mulVec w a = 0) →
      ∀ a : Fin n, j ≤ a → P⁻¹.val.mulVec (fun i ↦ algebraMap K L (φ (w i))) a = 0 := by
    induction j with
    | zero =>
      intro w hw a _
      have h : w = 0 := by
        rw [← hPP w, funext fun a ↦ hw a (Nat.zero_le _)]
        exact Matrix.mulVec_zero _
      simp [h, Matrix.mulVec, dotProduct]
    | succ j ih =>
      intro w hw a ha
      set w' : Fin n → L := fun i ↦ algebraMap K L (φ (w i))
      -- the matrix that maps the column `a` of `P` to the column `a - 1` and the other columns to zero
      let a' : Fin n := ⟨a - 1, by omega⟩
      let A : Matrix (Fin n) (Fin n) L := P.val * Matrix.single a' a 1 * P⁻¹.val
      have hA : P⁻¹.val * A * P.val = Matrix.single a' a 1 := by
        rw [show P⁻¹.val * A * P.val = (P⁻¹ * P).val * Matrix.single a' a 1 * (P⁻¹ * P).val by
          simp only [A, Units.val_mul, mul_assoc], inv_mul_cancel, Units.val_one, one_mul, mul_one]
      have h (ψ : L →ₗ[K] K) : P⁻¹.val.mulVec (((A.map ψ).map (algebraMap K L)).mulVec w') a' = 0 := by
        have h₁ : ((A.map ψ).map (algebraMap K L)).mulVec w' = fun i ↦
            algebraMap K L (φ (((A.map ψ).map (algebraMap K L)).mulVec w i)) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, w', ← map_mul, ← Algebra.smul_def, map_smul,
            smul_eq_mul]
        rw [h₁]
        refine ih _ (fun b hb ↦ ?_) a' (by simp only [a']; omega)
        rw [hPA]
        refine mulVec_eq_zero (hP A (fun c d hcd ↦ ?_) ψ) hw b hb
        rw [hA]
        refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (by simp only [a', Fin.le_def]; omega)
      -- this matrix is a linear combination of its images under the linear maps from `L` to `K`
      obtain ⟨s, ψ, hs⟩ := exists_eq_sum_mul_algebraMap (K := K) fun p : Fin n × Fin n ↦ A p.1 p.2
      have hA' : A = ∑ l ∈ s, l • (A.map (ψ l)).map (algebraMap K L) := by
        ext i i'
        simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using hs (i, i')
      have h' : P⁻¹.val.mulVec (A.mulVec w') a' = 0 := by
        rw [hA', Matrix.sum_mulVec, Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, h, smul_zero]
      rwa [hPA, hA, Matrix.single_mulVec, Function.update_self, one_mul] at h'
  -- choose a vector over `K` in each subspace of the flag that is not in the previous one
  have hex (j : Fin n) : ∃ φ : L →ₗ[K] K, P⁻¹.val.mulVec (fun i ↦ algebraMap K L (φ (P.val i j))) j ≠ 0 := by
    by_contra! h
    obtain ⟨s, ψ, hs⟩ := exists_eq_sum_mul_algebraMap (K := K) fun i ↦ P.val i j
    have h₁ : (fun i ↦ P.val i j) = ∑ l ∈ s, l • fun i ↦ algebraMap K L (ψ l (P.val i j)) := by
      funext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hs i
    have h₂ := hP₁ j j
    rw [h₁, Matrix.mulVec_sum, Finset.sum_apply, Matrix.one_apply_eq,
      Finset.sum_eq_zero fun l _ ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, h, smul_zero]] at h₂
    exact zero_ne_one h₂
  choose φ hφ' using hex
  let U : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ φ j (P.val i j)
  have hU (a j : Fin n) : (P⁻¹.val * U.map (algebraMap K L)) a j =
      P⁻¹.val.mulVec (fun i ↦ algebraMap K L (φ j (P.val i j))) a := rfl
  have hT : (P⁻¹.val * U.map (algebraMap K L)).IsUpperTriangular := by
    intro a j (hja : j < a)
    exact (hU a j).trans (hφ (φ j) (j + 1) (fun i ↦ P.val i j)
      (fun b hb ↦ (hP₁ b j).trans (Matrix.one_apply_ne (Fin.ne_of_gt hb))) a hja)
  have hdet : U.det ≠ 0 := by
    intro h
    have h₁ : (P⁻¹.val * U.map (algebraMap K L)).det = 0 := by
      rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero, mul_zero]
    rw [Matrix.det_of_isUpperTriangular hT] at h₁
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h₁
    exact hφ' j ((hU j j).symm.trans hj)
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero U hdet, hT⟩

end Flag

section LinearForms

variable {n : ℕ}

/-- The function `x ↦ tr(a x)` on `GL_n`, for a matrix `a` over the base ring. -/
private noncomputable def traceForm {R : Type*} [CommRing R] (a : Matrix (Fin n) (Fin n) R) :
    GeneralLinear.coordinateHopfAlgebra R n :=
  (a.map (algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)) * GeneralLinear.genericMatrix R n).trace

/-- The function `traceForm a` as a sum over the entries of `a`. -/
private theorem traceForm_eq_sum {R : Type*} [CommRing R] (a : Matrix (Fin n) (Fin n) R) :
    traceForm a = ∑ i, ∑ j, a i j • GeneralLinear.genericMatrix R n j i := by
  simp only [traceForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Algebra.smul_def]

/-- The value of `traceForm a` at a point. -/
private theorem ofConv_traceForm {R : Type*} [CommRing R] (a : Matrix (Fin n) (Fin n) R)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] R)) :
    g.ofConv (traceForm a) = (a * (GeneralLinear.pointsMulEquiv n g).val).trace := by
  have h (i j) : g.ofConv (GeneralLinear.genericMatrix R n i j) = (GeneralLinear.pointsMulEquiv n g).val i j := by
    rw [GeneralLinear.genericMatrix_apply, GeneralLinear.pointsMulEquiv_apply]
    exact (GeneralLinear.pointToGeneralLinear_apply n g i j).symm
  simp only [traceForm_eq_sum, map_sum, map_smul, h, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul]

/-- Conjugation by `P` transforms the function `x ↦ tr(a x)` into `x ↦ tr(P⁻¹ a P x)`. -/
private theorem pointConjugationAlgHom_traceForm {R : Type*} [CommRing R] (a : Matrix (Fin n) (Fin n) R)
    (P : GL (Fin n) R) :
    HopfAlgebra.pointConjugationAlgHom ((GeneralLinear.pointsMulEquiv n).symm P) (traceForm a) =
      traceForm (P⁻¹.val * a * P.val) := by
  let ψ := HopfAlgebra.pointConjugationAlgHom ((GeneralLinear.pointsMulEquiv (R := R) (A := R) n).symm P)
  let ι := algebraMap R (GeneralLinear.coordinateHopfAlgebra R n)
  have h : (GeneralLinear.genericMatrix R n).map ψ =
      P.val.map ι * GeneralLinear.genericMatrix R n * P⁻¹.val.map ι := by
    have h' := GeneralLinear.map_genericMatrix_comp_pointConjugationAlgHom P
      (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R n))
    rw [AlgHom.id_comp, ← map_inv] at h'
    exact h'
  have ha : (a.map ι).map ψ = a.map ι := Matrix.ext fun i j ↦ ψ.commutes (a i j)
  rw [traceForm, AddMonoidHom.map_trace, Matrix.map_mul, ha, h, traceForm, Matrix.map_mul, Matrix.map_mul,
    ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc]

/-- The function `x ↦ tr(a x)` vanishes on the upper triangular matrices exactly if `a` is strictly upper triangular. -/
private theorem traceForm_mem_definingHopfIdeal_iff {L : Type*} [Field L] [Infinite L]
    {a : Matrix (Fin n) (Fin n) L} :
    traceForm a ∈ GeneralLinear.UpperTriangular.definingHopfIdeal L n ↔ ∀ i j, j ≤ i → a i j = 0 := by
  classical
  constructor
  · intro h i j hij
    have hb (b : GL (Fin n) L) (hb : b ∈ upperTriangularGroup (Fin n) L) : (a * b.val).trace = 0 := by
      have hg := (GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff L n
        ((GeneralLinear.pointsMulEquiv n).symm b)).mpr (by rwa [MulEquiv.apply_symm_apply])
      have h' := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hg _ h
      rwa [ofConv_traceForm, MulEquiv.apply_symm_apply] at h'
    -- compare the values at the matrices `1` and `1 + c E_ji`
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset L)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let m : Matrix (Fin n) (Fin n) L := 1 + Matrix.single j i c
    have hm_apply (b d) : m b d = (1 : Matrix (Fin n) (Fin n) L) b d + Matrix.single j i c b d := rfl
    have hm : m.IsUpperTriangular := by
      intro b d (hbd : d < b)
      rw [hm_apply, Matrix.one_apply_ne hbd.ne', zero_add]
      exact Matrix.single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact hbd.not_ge hij)
    have hdet : m.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hm, Finset.prod_ne_zero_iff]
      intro b _
      rw [hm_apply, Matrix.one_apply_eq, Matrix.single_apply]
      split_ifs
      · exact fun h ↦ hc.2 (eq_neg_of_add_eq_zero_right h)
      · simp
    have h₁ := hb (Matrix.GeneralLinearGroup.mkOfDetNeZero m hdet) (UpperTriangularGroup.mem_iff.mpr hm)
    have h₂ := hb 1 (one_mem _)
    change (a * m).trace = 0 at h₁
    rw [mul_add, Matrix.trace_add, Matrix.trace_mul_single] at h₁
    rw [Units.val_one] at h₂
    rw [h₂, zero_add] at h₁
    simpa [hc.1] using h₁
  · intro h
    rw [traceForm_eq_sum, ← HopfIdeal.mem_toIdeal]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    obtain hij | hij := le_or_gt j i
    · rw [h i j hij, zero_smul]
      exact zero_mem _
    · rw [Algebra.smul_def, GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span
        ((GeneralLinear.UpperTriangular.mem_definingRelationSet_iff ..).mpr
          ⟨j, i, hij, GeneralLinear.genericMatrix_apply ..⟩))

end LinearForms

section Conjugacy

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- If the base change to `L` of an ideal `I` of `H` contains `x ∈ L ⊗ H`, then `I` contains the images of `x` under the
linear maps from `L` to `K`. -/
private theorem lid_rTensor_mem {L : Type u} [Field L] [Algebra K L] {H : _root_.CommHopfAlgCat.{u} K}
    {I : HopfIdeal K H} {x : L ⊗[K] H} (hx : x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) (φ : L →ₗ[K] K) :
    TensorProduct.lid K H (φ.rTensor H x) ∈ I := by
  rw [← HopfIdeal.mem_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal] at hx
  obtain ⟨y, rfl⟩ := (Ideal.mem_rightTensorIdeal_iff K L).mp
    (Ideal.rightTensorIdeal_def (R := K) (A := L) I.toIdeal ▸ hx)
  clear hx
  rw [← HopfIdeal.mem_toIdeal]
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.smul_def]
    exact I.toIdeal.mul_mem_left _ a.2
  | add x y hx hy => simpa only [map_add] using add_mem hx hy

/-- Two Borel subgroups over a field are equal if one contains the other. -/
private theorem eq_of_isBorel_of_le {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H] {I J : HopfIdeal K H}
    (hI : I.IsBorel K H) (hJ : J.IsBorel K H) (hIJ : I ≤ J) : I = J := by
  have hI' := (HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp
    ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange ..).mp hI)
  have hJ' := (HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp
    ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange ..).mp hJ)
  exact hIJ.antisymm ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := AlgebraicClosure K) _ _).mp
    (hJ'.2.le_of_le hI'.2.prop (CommHopfAlgCat.baseChangeHopfIdeal_mono hIJ)))

/-- **The Borel subgroups of `GL_n` over a field `K`** are conjugate, by points of `GL_n(K)`, to the group of upper
triangular matrices. -/
theorem exists_eq_conjugate_upperTriangular_of_isBorelOver {I : HopfIdeal K (GeneralLinear.coordinateHopfAlgebra K n)}
    (hI : I.IsBorelOver K (GeneralLinear.coordinateHopfAlgebra K n)) :
    ∃ g : WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] K),
      I = (GeneralLinear.UpperTriangular.definingHopfIdeal K n).conjugate g := by
  let L := AlgebraicClosure K
  let e := GeneralLinear.coordinateHopfAlgebraBaseChangeIso K L n
  let J := CommHopfAlgCat.baseChangeHopfIdeal (K := L) I
  -- over the algebraic closure `L` the subgroup is a conjugate of the upper triangular matrices
  obtain ⟨g, hg⟩ := (GeneralLinear.UpperTriangular.isBorelOverAlgClosed_iff_exists_eq_conjugate _).mp
    ((hI.geometricFiber L).comapOfIso (H := FiniteTypeCommHopfAlgCat.of L (GeneralLinear.coordinateHopfAlgebra L n))
      (ObjectProperty.isoMk _ e.symm))
  let P := GeneralLinear.pointsMulEquiv n g
  have key (a : Matrix (Fin n) (Fin n) L) : (∑ i, ∑ j, a i j ⊗ₜ[K] GeneralLinear.genericMatrix K n j i) ∈ J ↔
      ∀ i j, j ≤ i → (P⁻¹.val * a * P.val) i j = 0 := by
    have h : e.hom.hom (∑ i, ∑ j, a i j ⊗ₜ[K] GeneralLinear.genericMatrix K n j i) = traceForm a := by
      simp only [traceForm_eq_sum, map_sum, GeneralLinear.genericMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simpa using
        GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_apply.{u, u} K L n (a i j) (MvPolynomial.X (j, i))
    rw [← traceForm_mem_definingHopfIdeal_iff, ← pointConjugationAlgHom_traceForm, MulEquiv.symm_apply_apply,
      ← HopfIdeal.mem_conjugate, ← hg, HopfIdeal.mem_comapOfSurjective, ← h]
    exact iff_of_eq (congrArg (· ∈ J) (e.hom_inv_id_apply _).symm)
  -- the functions `x ↦ tr(a x)` over `K` in the ideal of the subgroup
  have hKL (a : Matrix (Fin n) (Fin n) K) (ha : traceForm a ∈ I) (i j) (hij : j ≤ i) :
      (P⁻¹.val * a.map (algebraMap K L) * P.val) i j = 0 := by
    refine (key _).mp ?_ i j hij
    have h := CommHopfAlgCat.tmul_mem_baseChangeHopfIdeal (K := L) (1 : L) ha
    simpa only [traceForm_eq_sum, TensorProduct.tmul_sum, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul] using h
  have hLK (a : Matrix (Fin n) (Fin n) L) (ha : ∀ i j, j ≤ i → (P⁻¹.val * a * P.val) i j = 0) (φ : L →ₗ[K] K) :
      traceForm (a.map φ) ∈ I := by
    have h := lid_rTensor_mem ((key a).mpr ha) φ
    simpa only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, traceForm_eq_sum, Matrix.map_apply] using h
  -- so the flag of the subgroup is defined over `K`
  obtain ⟨U, hU⟩ := exists_isUpperTriangular_inv_mul_map (K := K) P fun A hA φ i j hij ↦ hKL _ (hLK A hA φ) i j hij
  refine ⟨(GeneralLinear.pointsMulEquiv n).symm U, (eq_of_isBorel_of_le
    ((GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal K n).conjugate _) hI.isBorel ?_).symm⟩
  rw [HopfIdeal.conjugate_le_iff_le_conjugate_inv, ← HopfIdeal.toIdeal_le_toIdeal,
    GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal, Ideal.span_le]
  intro x hx
  obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.UpperTriangular.mem_definingRelationSet_iff ..).mp hx
  have hij' : traceForm (Matrix.single j i (1 : K)) = GeneralLinear.genericMatrix K n i j := by
    rw [traceForm, Matrix.map_single, map_one, Matrix.trace_single_mul, one_smul]
  rw [SetLike.mem_coe, HopfIdeal.mem_toIdeal, ← GeneralLinear.genericMatrix_apply, ← hij', HopfIdeal.mem_conjugate,
    ← map_inv, pointConjugationAlgHom_traceForm, inv_inv]
  -- extend the scalars to `L`, where the matrix `T = P⁻¹ U` is upper triangular
  let a := U.val * Matrix.single j i 1 * U⁻¹.val
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have ha : (a.map (algebraMap K L)).map φ = a := Matrix.ext fun b c ↦ DFunLike.congr_fun hφ (a b c)
  change traceForm a ∈ I
  rw [← ha]
  refine hLK _ (fun b c hbc ↦ ?_) φ
  let T := P⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap K L) U
  have hT : T⁻¹.val.IsUpperTriangular :=
    UpperTriangularGroup.mem_iff.mp (inv_mem (UpperTriangularGroup.mem_iff.mpr hU))
  have hPT : P⁻¹.val * a.map (algebraMap K L) * P.val = T.val * Matrix.single j i 1 * T⁻¹.val := by
    have h : a.map (algebraMap K L) = (Matrix.GeneralLinearGroup.map (algebraMap K L) U).val * Matrix.single j i 1 *
        (Matrix.GeneralLinearGroup.map (algebraMap K L) U)⁻¹.val := by
      rw [← map_inv, Matrix.map_mul, Matrix.map_mul, Matrix.map_single, map_one]
      rfl
    rw [h, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rw [hPT, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  obtain rfl | hd := eq_or_ne d i
  · rw [Matrix.mul_single_apply_same, mul_one]
    obtain hjb | hjb := lt_or_ge j b
    · rw [hU hjb, zero_mul]
    · rw [hT (hbc.trans_lt (hjb.trans_lt hij)), mul_zero]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hd, zero_mul]

/-- **The Borel subgroups of `GL_n` over the completion `F_v`** are conjugate, by points of `GL_n(F_v)`, to the group of
upper triangular matrices. -/
theorem exists_eq_conjugate_generalLinearBorel {k F : Type} [Field k] [Field F] [Algebra k F] {v : Place k F}
    {B : HopfIdeal v.Completion (localGroup (generalLinear F n) v).obj}
    (hB : B.IsBorelOver v.Completion (localGroup (generalLinear F n) v).obj) :
    ∃ g : Points (generalLinear F n) v.Completion,
      B = (generalLinearBorel n v).conjugate (localPointsEquiv (generalLinear F n) v g) := by
  -- the isomorphism of the base change of `GL_n` with the group `GL_n` over `F_v`
  let e := GeneralLinear.coordinateHopfAlgebraBaseChangeIso F v.Completion n
  obtain ⟨g, hg⟩ := exists_eq_conjugate_upperTriangular_of_isBorelOver (hB.comapOfIso e.symm)
  have he : Function.Bijective e.hom.hom := ConcreteCategory.bijective_of_isIso e.hom
  have h₁ : (GeneralLinear.UpperTriangular.definingHopfIdeal v.Completion n).comapOfSurjective e.hom.hom he.2 =
      generalLinearBorel n v := by
    rw [← GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal F v.Completion]
    exact HopfIdeal.comapOfSurjective_map_of_bijective _ _ he
  refine ⟨(localPointsEquiv (generalLinear F n) v).symm (toConv (g.ofConv.comp e.hom.hom.toAlgHom)), ?_⟩
  rw [ContinuousMulEquiv.apply_symm_apply, ← h₁, HopfIdeal.conjugate_comapOfSurjective, ← hg]
  exact (CommHopfAlgCat.comapOfSurjective_inv_hom e B).symm

end Conjugacy

end Functoriality
