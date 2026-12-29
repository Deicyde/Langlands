/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Hermitian.Diagonalization

/-!
# Hermitian matrices as quadratic forms over the base ring

Let `L` be a quadratic étale algebra over a commutative ring `K`, for example a local field or the ring of adeles of a
global field. We write `u*` for the conjugate transpose of a column vector or of a matrix over `L`. A Hermitian matrix
`T` over `L` defines the quadratic form `v ↦ v* T v` over `K` on `L^ι`. This file contains

* `tracePairing K L ι`: the symmetric nondegenerate bilinear form `(u, v) ↦ Tr(u* v)` over `K` on `L^ι`;
* `hermitianForm K T`: the quadratic form `v ↦ v* T v` over `K` on `L^ι`.

The polar form of `hermitianForm K T` is `(u, v) ↦ Tr(u* T v)` for a Hermitian matrix `T` (`polar_hermitianForm`). No
division by two occurs, and everything holds in every characteristic.

The form `hermitianForm K T` is defined for all square matrices `T`, with the projection `IsQuadraticEtale.toBase` from
`L` to `K`. This makes it additive in `T`, and proofs that `T` is Hermitian are needed only where they are used. For
Hermitian matrices the projection changes nothing (`algebraMap_hermitianForm`); for other matrices the form has no
meaning.

The determinant of a Hermitian matrix belongs to `K` (`Matrix.IsHermitian.exists_algebraMap_eq_det`). If `K` is a field,
then every invertible Hermitian matrix `T` can be diagonalized by `T ↦ a* T a`
(`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_diagonal`), also in characteristic two.
-/

@[expose] public section

open Matrix

namespace Functoriality

section CommRing

variable (K : Type*) {L ι : Type*} [CommRing K] [Nontrivial K] [CommRing L] [StarRing L] [Algebra K L]
  [IsQuadraticEtale K L] [Fintype ι]

/-! ### The trace pairing -/

omit [Fintype ι] in
/-- The conjugation of columns is linear over `K`. -/
theorem star_smul_pi (a : K) (v : ι → L) : star (a • v) = a • star v :=
  funext fun i ↦ IsQuadraticEtale.star_smul K a (v i)

variable (L ι) in
/-- The pairing `(u, v) ↦ Tr(u* v)` on `L^ι`, as a bilinear form over `K`. Here `u*` is the conjugate transpose of the
column `u`. -/
noncomputable def tracePairing : LinearMap.BilinForm K (ι → L) :=
  LinearMap.mk₂ K (fun u v ↦ Algebra.trace K L (star u ⬝ᵥ v))
    (fun u u' v ↦ by rw [star_add, add_dotProduct, map_add])
    (fun a u v ↦ by rw [star_smul_pi, smul_dotProduct, map_smul])
    (fun u v v' ↦ by rw [dotProduct_add, map_add])
    (fun a u v ↦ by rw [dotProduct_smul, map_smul])

/-- The value of the trace pairing. -/
@[simp]
theorem tracePairing_apply (u v : ι → L) : tracePairing K L ι u v = Algebra.trace K L (star u ⬝ᵥ v) := rfl

/-- The value of the trace pairing, as an element of `L`. -/
theorem algebraMap_tracePairing (u v : ι → L) :
    algebraMap K L (tracePairing K L ι u v) = star u ⬝ᵥ v + star v ⬝ᵥ u := by
  rw [tracePairing_apply, IsQuadraticEtale.algebraMap_trace, star_dotProduct, star_star, dotProduct_comm (star v)]

/-- The trace pairing is symmetric. -/
theorem tracePairing_comm (u v : ι → L) : tracePairing K L ι u v = tracePairing K L ι v u := by
  rw [tracePairing_apply, tracePairing_apply, ← IsQuadraticEtale.trace_star, star_dotProduct, star_star,
    dotProduct_comm]

variable (L ι) in
/-- The trace pairing is nondegenerate. -/
theorem nondegenerate_tracePairing : (tracePairing K L ι).Nondegenerate := by
  classical
  have h : ∀ u, (∀ v, tracePairing K L ι u v = 0) → u = 0 := fun u hu ↦ funext fun i ↦ by
    refine star_eq_zero.1 ((IsQuadraticEtale.nondegenerate_traceForm K L).1 _ fun x ↦ ?_)
    simpa [Algebra.traceForm_apply] using hu (Pi.single i x)
  exact ⟨h, fun v hv ↦ h v fun u ↦ (tracePairing_comm K v u).trans (hv u)⟩

/-- The adjoint of a matrix for the trace pairing is its conjugate transpose. -/
theorem tracePairing_mulVec_left (a : Matrix ι ι L) (u v : ι → L) :
    tracePairing K L ι (a *ᵥ u) v = tracePairing K L ι u (aᴴ *ᵥ v) := by
  rw [tracePairing_apply, tracePairing_apply, star_mulVec, dotProduct_mulVec]

/-- The adjoint of a matrix for the trace pairing is its conjugate transpose. -/
theorem tracePairing_mulVec_right (a : Matrix ι ι L) (u v : ι → L) :
    tracePairing K L ι u (a *ᵥ v) = tracePairing K L ι (aᴴ *ᵥ u) v := by
  rw [tracePairing_mulVec_left, conjTranspose_conjTranspose]

/-! ### The quadratic form of a Hermitian matrix -/

/-- The quadratic form `v ↦ v* T v` over `K` on `L^ι`, for a square matrix `T` over `L`. The case of interest is a
Hermitian matrix `T`: then `v* T v` belongs to `K`. For other matrices this is the projection of `v* T v` to `K`. -/
noncomputable def hermitianForm (T : Matrix ι ι L) : QuadraticForm K (ι → L) :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ K (fun u v ↦ IsQuadraticEtale.toBase K L (star u ⬝ᵥ T *ᵥ v))
    (fun u u' v ↦ by rw [star_add, add_dotProduct, map_add])
    (fun a u v ↦ by rw [star_smul_pi, smul_dotProduct, map_smul])
    (fun u v v' ↦ by rw [mulVec_add, dotProduct_add, map_add])
    (fun a u v ↦ by rw [mulVec_smul, dotProduct_smul, map_smul])

/-- The quadratic form of a matrix, in terms of the projection to `K`. -/
theorem hermitianForm_apply (T : Matrix ι ι L) (v : ι → L) :
    hermitianForm K T v = IsQuadraticEtale.toBase K L (star v ⬝ᵥ T *ᵥ v) := rfl

/-- For a Hermitian matrix `T`, the value of the quadratic form of `T` at `v` is `v* T v`. -/
theorem algebraMap_hermitianForm {T : Matrix ι ι L} (hT : T.IsHermitian) (v : ι → L) :
    algebraMap K L (hermitianForm K T v) = star v ⬝ᵥ T *ᵥ v :=
  IsQuadraticEtale.algebraMap_toBase K (hT.star_dotProduct_mulVec_comm v v)

/-- For a Hermitian matrix `T`, the polar form of `v ↦ v* T v` is `(u, v) ↦ Tr(u* T v)`. -/
theorem polar_hermitianForm {T : Matrix ι ι L} (hT : T.IsHermitian) (u v : ι → L) :
    QuadraticMap.polar (hermitianForm K T) u v = tracePairing K L ι u (T *ᵥ v) := by
  apply IsQuadraticEtale.algebraMap_injective K L
  rw [QuadraticMap.polar, map_sub, map_sub, algebraMap_hermitianForm K hT, algebraMap_hermitianForm K hT,
    algebraMap_hermitianForm K hT, tracePairing_apply, IsQuadraticEtale.algebraMap_trace,
    hT.star_dotProduct_mulVec_comm, star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add]
  abel

/-- For a Hermitian matrix `T`, `(u + v)* T (u + v) = u* T u + v* T v + Tr(u* T v)`. -/
theorem hermitianForm_apply_add {T : Matrix ι ι L} (hT : T.IsHermitian) (u v : ι → L) :
    hermitianForm K T (u + v) = hermitianForm K T u + hermitianForm K T v + tracePairing K L ι u (T *ᵥ v) := by
  rw [← polar_hermitianForm K hT, QuadraticMap.polar]
  abel

/-- The quadratic form of the zero matrix is zero. -/
@[simp]
theorem hermitianForm_zero : hermitianForm K (0 : Matrix ι ι L) = 0 := by
  ext v
  simp [hermitianForm_apply]

/-- The quadratic form of a matrix is additive in the matrix. -/
theorem hermitianForm_add (T T' : Matrix ι ι L) :
    hermitianForm K (T + T') = hermitianForm K T + hermitianForm K T' := by
  ext v
  simp [hermitianForm_apply, add_mulVec]

/-- The quadratic form of `-T` is minus the one of `T`. -/
theorem hermitianForm_neg (T : Matrix ι ι L) : hermitianForm K (-T) = -hermitianForm K T := by
  ext v
  simp [hermitianForm_apply, neg_mulVec]

/-- The change of variables `v ↦ a v` replaces the matrix `T` by `a* T a`. -/
theorem hermitianForm_mulVec (T a : Matrix ι ι L) (v : ι → L) :
    hermitianForm K T (a *ᵥ v) = hermitianForm K (aᴴ * T * a) v := by
  rw [hermitianForm_apply, hermitianForm_apply, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ aᴴ]

/-- The quadratic form of a diagonal matrix with entries in `K` is an orthogonal sum of multiples of the norm form. -/
theorem hermitianForm_diagonal [DecidableEq ι] (d : ι → K) (v : ι → L) :
    hermitianForm K (diagonal fun i ↦ algebraMap K L (d i)) v = ∑ i, d i * Algebra.norm K (v i) := by
  apply IsQuadraticEtale.algebraMap_injective K L
  rw [algebraMap_hermitianForm K (by ext i j; by_cases h : i = j <;> simp [diagonal, h, eq_comm])]
  simp only [mulVec_diagonal, dotProduct, map_sum, map_mul, IsQuadraticEtale.algebraMap_norm, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The quadratic form of a matrix is continuous. -/
theorem continuous_hermitianForm [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace L] [IsModuleTopology K L]
    (T : Matrix ι ι L) : Continuous (hermitianForm K T) :=
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.continuousStar K L
  (IsQuadraticEtale.continuous_toBase K L).comp
    (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))

/-- The determinant of a Hermitian matrix belongs to `K`. -/
theorem _root_.Matrix.IsHermitian.exists_algebraMap_eq_det [DecidableEq ι] {T : Matrix ι ι L} (hT : T.IsHermitian) :
    ∃ d : K, algebraMap K L d = T.det :=
  (IsQuadraticEtale.star_eq_iff K).1 (by rw [← det_conjTranspose, hT.eq])

end CommRing

/-- **Diagonalization of Hermitian matrices.** For every invertible Hermitian matrix `T` over a quadratic étale algebra
`L` over a field `K` there is an invertible matrix `a` such that `a* T a` is a diagonal matrix with entries in `Kˣ`.
This holds in every characteristic. -/
theorem _root_.Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_diagonal (K : Type*) {L ι : Type*} [Field K]
    [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [Fintype ι] [DecidableEq ι] {T : Matrix ι ι L}
    (hT : T.IsHermitian) (h : IsUnit T) : ∃ (a : GL ι L) (d : ι → Kˣ),
      (a : Matrix ι ι L)ᴴ * T * (a : Matrix ι ι L) = diagonal fun i ↦ algebraMap K L (d i) := by
  have := IsQuadraticEtale.nontrivial K L
  obtain hL | ⟨e, he⟩ := IsQuadraticEtale.isField_or_exists_algEquiv K L
  · obtain ⟨_, rfl⟩ : ∃ F : Field L, F.toCommRing = ‹CommRing L› := ⟨hL.toField, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, d, hd⟩ :=
      hT.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal (IsQuadraticEtale.exists_star_ne K)
    -- the entries of the diagonal matrix belong to `K` and are not zero
    have h1 (i : ι) : ∃ x : K, algebraMap K L x = d i := by
      refine (IsQuadraticEtale.star_eq_iff K).1 ?_
      have h2 := isHermitian_conjTranspose_mul_mul (a : Matrix ι ι L) hT
      rw [hd] at h2
      simpa using h2.apply i i
    choose x hx using h1
    have h3 : IsUnit (diagonal d) := hd ▸ ((a.isUnit.star).mul h).mul a.isUnit
    have h4 (i : ι) : x i ≠ 0 := by
      intro h0
      rw [isUnit_diagonal, Pi.isUnit_iff] at h3
      exact (h3 i).ne_zero (by rw [← hx, h0, map_zero])
    exact ⟨a, fun i ↦ .mk0 (x i) (h4 i), hd.trans (congrArg diagonal (funext fun i ↦ (hx i).symm))⟩
  · -- in the split case take `a = e₁ T⁻¹ + e₂` for the two idempotents `e₁` and `e₂`; then `a* T a = 1`
    set e₁ : L := e.symm (1, 0) with he₁
    set e₂ : L := e.symm (0, 1) with he₂
    have h1 : e₁ + e₂ = 1 := by
      rw [he₁, he₂, ← map_add]
      exact (congrArg e.symm (by simp)).trans (map_one e.symm)
    have h2 : e₁ * e₂ = 0 := by
      rw [he₁, he₂, ← map_mul]
      exact (congrArg e.symm (by simp)).trans (map_zero e.symm)
    have h3 : star e₁ = e₂ := e.injective (by rw [he, he₁, he₂, e.apply_symm_apply, e.apply_symm_apply]; rfl)
    have h4 : star e₂ = e₁ := by rw [← h3, star_star]
    have h5 : e₁ * e₁ = e₁ := by linear_combination e₁ * h1 - h2
    have h6 : e₂ * e₂ = e₂ := by linear_combination e₂ * h1 - h2
    have hTT : T * T⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h)
    have hTT' : T⁻¹ * T = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)
    have h7 : (e₁ • T⁻¹ + e₂ • (1 : Matrix ι ι L)) * (e₁ • T + e₂ • 1) = 1 := by
      simp only [add_mul, mul_add, smul_mul_smul_comm, hTT', mul_one, one_mul, h2, mul_comm e₂ e₁, h5, h6, zero_smul,
        add_zero, zero_add, ← add_smul, h1, one_smul]
    refine ⟨⟨e₁ • T⁻¹ + e₂ • 1, e₁ • T + e₂ • 1, h7, mul_eq_one_comm.1 h7⟩, 1, ?_⟩
    have h8 : (e₁ • T⁻¹ + e₂ • (1 : Matrix ι ι L))ᴴ = e₂ • T⁻¹ + e₁ • 1 := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h3, h4, hT.inv.eq, conjTranspose_one]
    have h9 : (e₂ • T⁻¹ + e₁ • (1 : Matrix ι ι L)) * T = e₂ • 1 + e₁ • T := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hTT', one_mul]
    change (e₁ • T⁻¹ + e₂ • (1 : Matrix ι ι L))ᴴ * T * (e₁ • T⁻¹ + e₂ • 1) = _
    rw [h8, h9]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hTT, mul_one, one_mul, h2, mul_comm e₂ e₁, h5, h6, zero_smul,
      add_zero, zero_add, ← add_smul, h1, one_smul]
    simp

end Functoriality
