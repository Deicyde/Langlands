/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Star
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.QuadraticAlgebra.Trichotomy
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.RingTheory.Etale.Discriminant
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Trace.Projective

/-!
# Quadratic étale algebras with their conjugation

Let `K` be a commutative ring. The class `IsQuadraticEtale K L` says that the commutative ring `L` with the involution
`star` is a quadratic étale algebra over `K`: it is étale and free of rank two, and `x + star x` is the trace of `x`.
Then `x * star x` is the norm of `x` (`IsQuadraticEtale.algebraMap_norm`), and `K` consists of the elements that are
fixed by `star` (`IsQuadraticEtale.star_eq_iff`). If `K` is a field, then there are two cases
(`IsQuadraticEtale.isField_or_exists_algEquiv`): either `L` is a separable quadratic extension of `K` and `star` is its
nontrivial automorphism, or `L` is isomorphic to `K × K` and `star` exchanges the two factors.

The files in `Functoriality.WeilRepresentation` use this class for the coefficients of Hermitian matrices and of unitary
groups. They treat the two cases together, in every characteristic.

## Examples

* `isQuadraticEtale_of_algEquiv`: a separable quadratic extension of fields with its nontrivial automorphism.
* `isQuadraticEtale_prod`: the split algebra `K × K` with the exchange of the two factors.
* `IsQuadraticEtale.isQuadraticEtale_baseChange`: the base change `K ⊗ E` of a quadratic étale algebra `E` over `F` to
  an `F`-algebra `K`, with the conjugation `IsQuadraticEtale.baseChangeStarRing`. Let `E / F` be a separable quadratic
  extension of global fields. For a place `v` of `F` this is the algebra `F_v ⊗ E` over the completion `F_v`. It is a
  field or split, and this depends on `v`. For the ring of adeles `𝔸` of `F` it is the algebra `𝔸 ⊗ E` over `𝔸`.

## Choices

* The condition on `star` is about the trace. It is easy to check, and the trace form is what the theory needs: a
  finite free algebra is étale if and only if its trace form is a perfect pairing, also in characteristic two.
* Almost nothing in this file needs a field. Apart from local fields, the theory uses three kinds of base rings `K`: the
  ring of integers of a local field, because the ring of integers of an unramified algebra is a quadratic étale algebra
  over it; the residue field of a local ring; and the ring of adeles of a global field, for the global theory.
* `IsQuadraticEtale.toBase K L` is a `K`-linear projection from `L` to `K`. It turns an element `x` with `star x = x`
  into the element of `K` with the image `x`, for example the value `v* T v` of a Hermitian form.
* If `K` is a topological ring, then `L` has the topology of a free module of rank two (`IsModuleTopology K L`). The
  facts that `L` is then a topological ring and that `star` is continuous are theorems and not instances, because the
  ring `K` cannot be found from the statement.
-/

@[expose] public section

open scoped TensorProduct

namespace Functoriality

/-- The commutative ring `L` with the involution `star` is a **quadratic étale algebra** over the commutative ring `K`,
and `star` is its conjugation: `L` is étale and free of rank two over `K`, and `x + star x` is the trace of `x`. -/
class IsQuadraticEtale (K L : Type*) [CommRing K] [Nontrivial K] [CommRing L] [StarRing L] [Algebra K L] : Prop
    extends Algebra.IsQuadraticExtension K L, Algebra.Etale K L where
  /-- The sum of `x` and its conjugate is the trace. -/
  algebraMap_trace (x : L) : algebraMap K L (Algebra.trace K L x) = x + star x

namespace IsQuadraticEtale

variable (K : Type*) {L : Type*} [CommRing K] [Nontrivial K] [CommRing L] [StarRing L] [Algebra K L]
  [IsQuadraticEtale K L]

/-! ### The conjugation -/

/-- The conjugation is trivial on `K`. -/
@[simp]
theorem star_algebraMap (a : K) : star (algebraMap K L a) = algebraMap K L a := by
  have h := algebraMap_trace (algebraMap K L a) (K := K)
  rw [Algebra.trace_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, two_smul, map_add] at h
  exact (add_left_cancel h).symm

/-- The conjugation is linear over `K`. -/
@[simp]
theorem star_smul (a : K) (x : L) : star (a • x) = a • star x := by
  rw [Algebra.smul_def, Algebra.smul_def, star_mul', star_algebraMap]

variable (L) in
/-- The conjugation as an automorphism of the `K`-algebra `L`. -/
def conj : L ≃ₐ[K] L :=
  .ofCommutes starRingAut (star_algebraMap K)

/-- The automorphism `conj` is the involution `star`. -/
@[simp]
theorem conj_apply (x : L) : conj K L x = star x := rfl

/-- The product of `x` and its conjugate is the norm. -/
theorem algebraMap_norm (x : L) : algebraMap K L (Algebra.norm K x) = x * star x := by
  -- `x² - Tr(x) x + N(x) = 0`
  have h := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K x
  rw [Algebra.smul_def, algebraMap_trace] at h
  linear_combination h

/-! ### Trace and norm -/

variable (L) in
include K in
/-- A quadratic étale algebra is not the zero ring. -/
theorem nontrivial : Nontrivial L :=
  Module.nontrivial_of_finrank_pos (R := K) (by rw [Algebra.IsQuadraticExtension.finrank_eq_two K L]; norm_num)

variable (L) in
/-- The base ring embeds in a quadratic étale algebra. -/
theorem algebraMap_injective : Function.Injective (algebraMap K L) :=
  have := nontrivial K L
  FaithfulSMul.algebraMap_injective K L

variable (L) in
/-- The trace form of a quadratic étale algebra is a perfect pairing. -/
theorem bijective_traceForm : Function.Bijective (Algebra.traceForm K L) := by
  rw [← Algebra.projectiveTraceForm_eq_traceForm]
  exact Algebra.etale_iff_projectiveTraceForm_bijective.1 inferInstance

variable (L) in
/-- The trace form of a quadratic étale algebra is nondegenerate. -/
theorem nondegenerate_traceForm : (Algebra.traceForm K L).Nondegenerate :=
  (Algebra.traceForm_isSymm K (S := L)).isRefl.nondegenerate_iff_separatingLeft.2
    (LinearMap.separatingLeft_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot.2 (bijective_traceForm K L).1))

/-- Conjugate elements have the same trace. -/
@[simp]
theorem trace_star (x : L) : Algebra.trace K L (star x) = Algebra.trace K L x := by
  apply algebraMap_injective K L
  rw [algebraMap_trace, algebraMap_trace, star_star, add_comm]

/-- Conjugate elements have the same norm. -/
@[simp]
theorem norm_star (x : L) : Algebra.norm K (star x) = Algebra.norm K x := by
  apply algebraMap_injective K L
  rw [algebraMap_norm, algebraMap_norm, star_star, mul_comm]

variable (L) in
/-- There is an element of trace one. -/
theorem exists_trace_eq_one : ∃ x : L, Algebra.trace K L x = 1 := by
  -- a coordinate of `L` is the trace of a multiple
  let b := Module.finBasisOfFinrankEq K L (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  obtain ⟨x, hx⟩ := (bijective_traceForm K L).2 (b.coord 0)
  exact ⟨x * b 0, by rw [← Algebra.traceForm_apply, hx]; simp⟩

/-! ### The elements that are fixed by the conjugation -/

variable (L) in
/-- A `K`-linear projection of `L` to `K`, given by `x ↦ Tr(ε x)` for an element `ε` of trace one. We use it to read an
element that is fixed by the conjugation as an element of `K`, see `algebraMap_toBase`. On these elements it does not
depend on `ε`. -/
noncomputable def toBase : L →ₗ[K] K :=
  Algebra.trace K L ∘ₗ LinearMap.mulLeft K (exists_trace_eq_one K L).choose

/-- The projection to `K` in terms of an element of trace one. -/
private theorem exists_toBase_eq : ∃ ε : L, Algebra.trace K L ε = 1 ∧ ∀ x, toBase K L x = Algebra.trace K L (ε * x) :=
  ⟨_, (exists_trace_eq_one K L).choose_spec, fun _ ↦ rfl⟩

/-- An element that is fixed by the conjugation is the image of its projection to `K`. -/
theorem algebraMap_toBase {x : L} (hx : star x = x) : algebraMap K L (toBase K L x) = x := by
  obtain ⟨ε, hε, h⟩ := exists_toBase_eq K (L := L)
  rw [h, algebraMap_trace, star_mul', hx, ← add_mul, ← algebraMap_trace (K := K), hε, map_one, one_mul]

/-- The projection to `K` is the identity on `K`. -/
@[simp]
theorem toBase_algebraMap (a : K) : toBase K L (algebraMap K L a) = a :=
  algebraMap_injective K L (algebraMap_toBase K (star_algebraMap K a))

/-- The elements that are fixed by the conjugation are those of `K`. -/
theorem star_eq_iff {x : L} : star x = x ↔ x ∈ Set.range (algebraMap K L) :=
  ⟨fun h ↦ ⟨_, algebraMap_toBase K h⟩, by rintro ⟨a, rfl⟩; exact star_algebraMap K a⟩

include K in
/-- The conjugation of a quadratic étale algebra is not the identity. -/
theorem exists_star_ne : ∃ x : L, star x ≠ x := by
  have := nontrivial K L
  by_contra! h
  have h1 := Algebra.IsQuadraticExtension.finrank_eq_two K L
  have h2 : Module.finrank K L ≤ 1 := finrank_le_one (1 : L) fun x ↦ by
    obtain ⟨c, hc⟩ := (star_eq_iff K).1 (h x)
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  lia

/-- The projection to `K` of the product of two conjugate elements is the norm. -/
@[simp]
theorem toBase_mul_star (x : L) : toBase K L (x * star x) = Algebra.norm K x := by
  rw [← algebraMap_norm K, toBase_algebraMap]

variable (L) in
/-- The norm from `L` to `K`, as a quadratic form over `K`. Its polar form is `(x, y) ↦ Tr(bar x * y)`. -/
noncomputable def normForm : QuadraticForm K L where
  toFun := Algebra.norm K
  toFun_smul a x := by
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two K L, pow_two,
      smul_eq_mul]
  exists_companion' := ⟨(Algebra.traceForm K L).comp (conj K L).toLinearMap .id, fun x y ↦ by
    apply algebraMap_injective K L
    simp only [LinearMap.BilinForm.comp_apply, Algebra.traceForm_apply, map_add, algebraMap_norm, algebraMap_trace,
      star_add, star_mul', LinearMap.id_apply, AlgEquiv.toLinearMap_apply, conj_apply, star_star]
    ring⟩

/-- The value of the norm form is the norm. -/
@[simp]
theorem normForm_apply (x : L) : normForm K L x = Algebra.norm K x := rfl

/-- The polar form of the norm is `(x, y) ↦ Tr(bar x * y)`. -/
theorem polar_normForm (x y : L) : QuadraticMap.polar (normForm K L) x y = Algebra.trace K L (star x * y) := by
  apply algebraMap_injective K L
  simp only [QuadraticMap.polar, normForm_apply, map_sub, algebraMap_norm, algebraMap_trace, star_add, star_mul',
    star_star]
  ring

variable (L) in
/-- The polar form of the norm form is nondegenerate, in every characteristic. -/
theorem nondegenerate_polarBilin_normForm : (QuadraticMap.polarBilin (normForm K L)).Nondegenerate := by
  have h (x : L) (hx : ∀ y, Algebra.trace K L (star x * y) = 0) : x = 0 :=
    star_eq_zero.1 ((nondegenerate_traceForm K L).1 _ hx)
  refine ⟨fun x hx ↦ h x fun y ↦ ?_, fun y hy ↦ h y fun x ↦ ?_⟩
  · rw [← polar_normForm]
    exact hx y
  · rw [← polar_normForm, QuadraticMap.polar_comm]
    exact hy x

/-! ### The topology -/

section Topology

variable [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace L] [IsModuleTopology K L]

variable (L) in
include K in
/-- A quadratic étale algebra is a topological ring for the topology of a finite free module. -/
theorem isTopologicalRing : IsTopologicalRing L := IsModuleTopology.isTopologicalRing K L

variable (L) in
/-- The projection to `K` is continuous. -/
theorem continuous_toBase : Continuous (toBase K L) :=
  IsModuleTopology.continuous_of_linearMap _

variable (L) in
include K in
/-- The conjugation is continuous. -/
theorem continuousStar : ContinuousStar L where
  continuous_star :=
    have := isTopologicalRing K L
    IsModuleTopology.continuous_of_linearMap (conj K L).toLinearMap

variable (L) in
/-- The norm is continuous. -/
theorem continuous_norm : Continuous (Algebra.norm K : L → K) := by
  have := isTopologicalRing K L
  have := continuousStar K L
  exact ((continuous_toBase K L).comp (continuous_id.mul continuous_star)).congr (toBase_mul_star K)

end Topology

end IsQuadraticEtale

/-! ### Examples -/

/-- A separable quadratic field extension with its nontrivial automorphism is a quadratic étale algebra. -/
theorem isQuadraticEtale_of_algEquiv {K L : Type*} [Field K] [Field L] [StarRing L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (h : ∀ x : L, star x = σ x) :
    IsQuadraticEtale K L :=
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one K L hσ
  have : Algebra.Etale K L := (TauCeti.Algebra.etale_iff_traceForm_nondegenerate K L).2 (traceForm_nondegenerate K L)
  { algebraMap_trace := fun x ↦ by rw [h, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ] }

/-- The exchange of the two factors, as an involution of `R × R`. This is not an instance, because Mathlib has another
involution on products. -/
abbrev prodSwapStarRing (R : Type*) [CommRing R] : StarRing (R × R) where
  star := Prod.swap
  star_involutive _ := rfl
  star_mul _ _ := Prod.ext (mul_comm _ _) (mul_comm _ _)
  star_add _ _ := rfl

/-- The algebra `K × K` with the exchange of the two factors is a quadratic étale algebra. -/
theorem isQuadraticEtale_prod (K : Type*) [CommRing K] [Nontrivial K] :
    letI := prodSwapStarRing K
    IsQuadraticEtale K (K × K) :=
  letI := prodSwapStarRing K
  have h (x : K × K) : Algebra.trace K (K × K) x = x.1 + x.2 := by simp [Algebra.trace_prod_apply]
  have : Algebra.Etale K (K × K) := by
    refine TauCeti.Algebra.etale_of_isUnit_discr (Module.Basis.finTwoProd K) ?_
    simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply, h]
  { algebraMap_trace := fun x ↦ Prod.ext (h x) ((h x).trans (add_comm _ _)) }

/-- Quadratic étale algebras are stable under base change. -/
theorem IsQuadraticEtale.baseChange {F E K : Type*} [CommRing F] [Nontrivial F] [CommRing E] [StarRing E] [Algebra F E]
    [IsQuadraticEtale F E] [CommRing K] [Nontrivial K] [Algebra F K] [StarRing (K ⊗[F] E)]
    (h : ∀ (a : K) (x : E), star (a ⊗ₜ[F] x) = a ⊗ₜ[F] star x) : IsQuadraticEtale K (K ⊗[F] E) where
  finrank_eq_two' := by rw [Module.finrank_baseChange, Algebra.IsQuadraticExtension.finrank_eq_two]
  algebraMap_trace x := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy, star_add]; abel
    | tmul a x =>
      rw [TauCeti.Algebra.trace_tmul, h, ← TensorProduct.tmul_add, ← algebraMap_trace (K := F),
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, mul_comm, ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]

/-- The conjugation `a ⊗ x ↦ a ⊗ star x` of a base change of a quadratic étale algebra. This is not an instance, because
Mathlib has the involution `a ⊗ x ↦ star a ⊗ star x` if all rings have an involution. -/
noncomputable abbrev IsQuadraticEtale.baseChangeStarRing (F E K : Type*) [CommRing F] [Nontrivial F] [CommRing E]
    [StarRing E] [Algebra F E] [IsQuadraticEtale F E] [CommRing K] [Algebra F K] : StarRing (K ⊗[F] E) :=
  let f : K ⊗[F] E →ₐ[F] K ⊗[F] E := Algebra.TensorProduct.map (.id F K) (conj F E).toAlgHom
  { star := f
    star_involutive := fun x ↦ by
      induction x with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul a x => simp [f]
    star_mul := fun x y ↦ by rw [map_mul, mul_comm]
    star_add := map_add f }

/-- The conjugation of a base change of a quadratic étale algebra on a pure tensor. -/
theorem IsQuadraticEtale.star_baseChange_tmul {F E K : Type*} [CommRing F] [Nontrivial F] [CommRing E] [StarRing E]
    [Algebra F E] [IsQuadraticEtale F E] [CommRing K] [Algebra F K] (a : K) (x : E) :
    letI := baseChangeStarRing F E K
    star (a ⊗ₜ[F] x) = a ⊗ₜ[F] star x :=
  Algebra.TensorProduct.map_tmul ..

/-- The base change of a quadratic étale algebra, with the conjugation `a ⊗ x ↦ a ⊗ star x`, is a quadratic étale
algebra. -/
theorem IsQuadraticEtale.isQuadraticEtale_baseChange (F E K : Type*) [CommRing F] [Nontrivial F] [CommRing E]
    [StarRing E] [Algebra F E] [IsQuadraticEtale F E] [CommRing K] [Nontrivial K] [Algebra F K] :
    letI := baseChangeStarRing F E K
    IsQuadraticEtale K (K ⊗[F] E) :=
  letI := baseChangeStarRing F E K
  .baseChange star_baseChange_tmul

/-- A quadratic étale algebra over a field `K` is a field, or isomorphic to `K × K` with the exchange of the two
factors. -/
theorem IsQuadraticEtale.isField_or_exists_algEquiv (K L : Type*) [Field K] [CommRing L] [StarRing L] [Algebra K L]
    [IsQuadraticEtale K L] : IsField L ∨ ∃ e : L ≃ₐ[K] K × K, ∀ x, e (star x) = (e x).swap := by
  obtain ⟨a, b, ⟨e⟩⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := K) (A := L)
  obtain ⟨⟨f⟩⟩ | h | ⟨⟨f⟩⟩ := QuadraticAlgebra.trichotomy a b
  · -- the conjugation is determined by the trace
    refine .inr ⟨e.trans f, fun x ↦ ?_⟩
    have h : e.trans f (star x) = algebraMap K (K × K) (Algebra.trace K L x) - e.trans f x := by
      rw [← (e.trans f).commutes, algebraMap_trace, map_add, add_sub_cancel_left]
    rw [h, ← Algebra.trace_eq_of_algEquiv (e.trans f), Algebra.trace_prod_apply]
    ext <;> simp
  · exact .inl (e.toMulEquiv.isField h)
  · -- an étale algebra over a field is reduced, but the ring of dual numbers is not
    have := Algebra.FormallyUnramified.isReduced_of_field K L
    exact (DualNumber.not_isReduced (isReduced_of_injective (e.trans f).symm (e.trans f).symm.injective)).elim

end Functoriality
