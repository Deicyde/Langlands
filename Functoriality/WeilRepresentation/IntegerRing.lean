/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.Algebra.QuadraticAlgebra.Etale
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.IntegralOrder.DivisionAlgebra
import TauCeti.RingTheory.Japanese
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# The ring of integers of a quadratic étale algebra over a local field

Let `L` be a quadratic étale algebra over a nonarchimedean local field `K` with the ring of integers `𝒪[K]`. The ring of
integers `integerRing K L` of `L` is the integral closure of `𝒪[K]` in `L`. It consists of the elements whose trace and
norm are integral (`mem_integerRing_iff`). If `L` is a field, then this is the usual ring of integers, and an element
belongs to it as soon as its norm is integral (`mem_integerRing_iff_norm_mem_integer`). For `L = K × K` it is
`𝒪[K] × 𝒪[K]`. This file proves that the conjugation of `L` preserves the ring of integers and that this ring is a
lattice in `L`, and it defines the lattice `integralLattice K L ι` of the vectors in `L^ι` with integral entries.

The algebra `L` is called **unramified** over `K` if its ring of integers is étale over `𝒪[K]`. In Lean, this is the
instance argument `[Algebra.Etale 𝒪[K] (integerRing K L)]`.

* `etale_integerRing_of_isUnit` is a criterion: `L` is unramified if it contains an element with integral trace `t` and
  integral norm `n` for which `t² - 4n` is a unit. For a separable quadratic extension `E / F` of global fields it shows
  that the algebras `F_v ⊗ E` are unramified for almost all places `v` of `F`, because one element of `E` that generates
  `E` over `F` can be used for all `v`.
* `etale_integerRing_of_not_isField`: the split algebra is unramified.
* `isQuadraticEtale_integerRing`: if `L` is unramified over `K`, then its ring of integers is a quadratic étale algebra
  over `𝒪[K]` in the sense of `Functoriality.IsQuadraticEtale`.
* `mem_integerRing_of_forall_trace_mem_integer`: if `L` is unramified over `K`, then an element `y` of `L` is integral
  as soon as `Tr(x y)` is integral for all integral `x`. So the ring of integers is its own dual lattice for the trace
  form.

In this file and the files that use it, a vector or a matrix over `L` is called integral if its entries are.

## Implementation notes

Statements about integral elements of `L` should use `integerRing K L` and not `integralClosure 𝒪[K] L`. In the
application to a quadratic extension `E / F` of global fields, `L` is a tensor product `K ⊗[F] E`. If one writes
`integralClosure 𝒪[K] (K ⊗[F] E)`, then Lean uses the structure of an `𝒪[K]`-algebra that belongs to the tensor product
of the `𝒪[K]`-algebra `K` with `E`. It is equal to the structure that comes from the one of a `K`-algebra, which is used
here, but the search for instances does not see this. The name `integerRing K L` always means the second one.
-/

@[expose] public section

open Module Submodule ValuativeRel
open scoped Matrix TensorProduct

namespace Functoriality.IsQuadraticEtale

variable (K L : Type*) [Field K] [ValuativeRel K] [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L]

/-! ### Integral elements and the conjugation -/

/-- The **ring of integers** of a quadratic étale algebra `L` over `K`: the elements of `L` that are integral over the
ring of integers of `K`. -/
noncomputable abbrev integerRing : Subalgebra 𝒪[K] L := integralClosure 𝒪[K] L

variable {K L} in
/-- The conjugation preserves the ring of integers. -/
theorem star_mem_integerRing {x : L} (hx : x ∈ integerRing K L) : star x ∈ integerRing K L :=
  IsIntegral.map ((conj K L).toAlgHom.restrictScalars 𝒪[K]) hx

/-- The conjugation of the ring of integers of a quadratic étale algebra. -/
noncomputable instance : StarRing (integerRing K L) where
  star x := ⟨star (x : L), star_mem_integerRing x.2⟩
  star_involutive x := Subtype.ext (star_star (x : L))
  star_mul x y := Subtype.ext (star_mul (x : L) y)
  star_add x y := Subtype.ext (star_add (x : L) y)

/-- The conjugation of the ring of integers is the restriction of the conjugation of `L`. -/
@[simp]
theorem coe_star_integerRing (x : integerRing K L) : ((star x : integerRing K L) : L) = star (x : L) := rfl

variable {K L}

/-- An element of `K` is integral as an element of `L` if and only if it belongs to the ring of integers of `K`. -/
theorem algebraMap_mem_integerRing_iff {a : K} : algebraMap K L a ∈ integerRing K L ↔ a ∈ 𝒪[K] := by
  have := nontrivial K L
  rw [mem_integralClosure_iff, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

/-- The trace of an integral element is integral. -/
theorem trace_mem_integer {x : L} (hx : x ∈ integerRing K L) : Algebra.trace K L x ∈ 𝒪[K] := by
  rw [← algebraMap_mem_integerRing_iff (L := L), algebraMap_trace]
  exact add_mem hx (star_mem_integerRing hx)

/-- The norm of an integral element is integral. -/
theorem norm_mem_integer {x : L} (hx : x ∈ integerRing K L) : Algebra.norm K x ∈ 𝒪[K] := by
  rw [← algebraMap_mem_integerRing_iff (L := L), algebraMap_norm]
  exact mul_mem hx (star_mem_integerRing hx)

/-- An element of `L` is integral if and only if its trace and its norm are integral. -/
theorem mem_integerRing_iff {x : L} :
    x ∈ integerRing K L ↔ Algebra.trace K L x ∈ 𝒪[K] ∧ Algebra.norm K x ∈ 𝒪[K] := by
  refine ⟨fun hx ↦ ⟨trace_mem_integer hx, norm_mem_integer hx⟩, fun ⟨ht, hn⟩ ↦ ?_⟩
  -- the element `x` is a zero of the polynomial `X² - Tr(x) X + Nm(x)`
  let t : 𝒪[K] := ⟨_, ht⟩
  let n : 𝒪[K] := ⟨_, hn⟩
  have h : x * x = (-n) • (1 : L) + t • x := by
    change x * x = (-Algebra.norm K x) • (1 : L) + Algebra.trace K L x • x
    rw [Algebra.smul_def, Algebra.smul_def, map_neg, algebraMap_norm, algebraMap_trace]
    ring
  rw [mem_integralClosure_iff]
  simpa using (Algebra.IsIntegral.isIntegral (R := 𝒪[K]) QuadraticAlgebra.omega).map (QuadraticAlgebra.lift ⟨x, h⟩)

variable (K L)

/-! ### The lattice of integers -/

variable {L} in
/-- Every element of a quadratic étale algebra has a nonzero multiple that is integral. -/
private theorem exists_smul_mem_integerRing (x : L) : ∃ c : K, c ≠ 0 ∧ c • x ∈ integerRing K L := by
  obtain ⟨c, hc⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors 𝒪[K]) (Rₘ := K) x
    (Algebra.IsIntegral.isIntegral x)
  exact ⟨(c : 𝒪[K]), by simp, hc⟩

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {K L} in
/-- If `L` is a field, then an element of `L` is integral if and only if its norm is integral. -/
theorem mem_integerRing_iff_norm_mem_integer (hL : IsField L) {x : L} :
    x ∈ integerRing K L ↔ Algebra.norm K x ∈ 𝒪[K] := by
  have := hL.isDomain
  rw [mem_integralClosure_iff, TauCeti.IntegralOrder.isIntegral_iff_isIntegral_norm (R := 𝒪[K]) K,
    IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

/-- The ring of integers of a quadratic étale algebra is a lattice. -/
instance isFullLattice_integerRing : (Subalgebra.toSubmodule (integerRing K L)).IsFullLattice K :=
  have : IsLattice K (Subalgebra.toSubmodule (integerRing K L)) :=
    .of_fg K (Module.Finite.iff_fg.1 (TauCeti.Ring.finite_integralClosure_of_etale K L))
  { span_eq_top := eq_top_iff.2 fun x _ ↦ by
      obtain ⟨c, hc0, hc⟩ := exists_smul_mem_integerRing K x
      rw [← inv_smul_smul₀ hc0 x]
      exact smul_mem _ _ (subset_span hc) }

/-- The lattice of the vectors in `L^ι` whose entries belong to the ring of integers of `L`. -/
noncomputable def integralLattice (ι : Type*) : Submodule 𝒪[K] (ι → L) :=
  Submodule.pi Set.univ fun _ ↦ Subalgebra.toSubmodule (integerRing K L)

variable {ι : Type*}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [StarRing L] [IsQuadraticEtale K L] in
variable {K L} in
/-- A vector belongs to the lattice of integral vectors if and only if its entries are integral. -/
@[simp]
theorem mem_integralLattice {u : ι → L} : u ∈ integralLattice K L ι ↔ ∀ i, u i ∈ integerRing K L := by
  simp [integralLattice, Submodule.mem_pi]

/-- The integral vectors form a lattice in `L^ι`. -/
instance isFullLattice_integralLattice [Finite ι] : (integralLattice K L ι).IsFullLattice K :=
  IsFullLattice.pi _

section Fintype

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {K L} [Fintype ι]

omit [StarRing L] [IsQuadraticEtale K L] in
/-- A matrix with integral entries maps integral vectors to integral vectors. -/
theorem mulVec_mem_integralLattice {a : Matrix ι ι L} (ha : ∀ i j, a i j ∈ integerRing K L) {u : ι → L}
    (hu : u ∈ integralLattice K L ι) : a *ᵥ u ∈ integralLattice K L ι :=
  mem_integralLattice.2 fun i ↦ sum_mem fun j _ ↦ mul_mem (ha i j) (mem_integralLattice.1 hu j)

/-- The product `u* v` of two integral vectors is integral. -/
theorem star_dotProduct_mem_integerRing {u v : ι → L} (hu : u ∈ integralLattice K L ι)
    (hv : v ∈ integralLattice K L ι) : star u ⬝ᵥ v ∈ integerRing K L :=
  sum_mem fun i _ ↦ mul_mem (star_mem_integerRing (mem_integralLattice.1 hu i)) (mem_integralLattice.1 hv i)

end Fintype

/-! ### Unramified algebras -/

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
variable {K L} in
/-- **A criterion for unramified algebras.** Suppose that `L` contains an element `θ` whose trace `t` and norm `n` are
integral, such that the discriminant `t² - 4n` is a unit of the ring of integers of `K`. Then `L` is unramified over
`K`: the ring of integers of `L` is étale over the one of `K`. -/
theorem etale_integerRing_of_isUnit {θ : L} {t n : 𝒪[K]} (ht : algebraMap K L t = θ + star θ)
    (hn : algebraMap K L n = θ * star θ) (h : IsUnit (t ^ 2 - 4 * n)) :
    Algebra.Etale 𝒪[K] (integerRing K L) := by
  have := nontrivial K L
  replace ht : algebraMap 𝒪[K] L t = θ + star θ := ht
  replace hn : algebraMap 𝒪[K] L n = θ * star θ := hn
  -- the algebra `𝒪[ω]` with `ω² = tω - n` is étale over `𝒪 = 𝒪[K]`, and `ω ↦ θ` defines a homomorphism to `L`
  have : Algebra.Etale 𝒪[K] (QuadraticAlgebra 𝒪[K] (-n) t) := QuadraticAlgebra.etale_iff_isUnit_discr.2 <| by
    rw [QuadraticAlgebra.discr_def]
    convert h using 1
    ring
  have hθ : θ * θ = (-n) • (1 : L) + t • θ := by
    rw [Algebra.smul_def, Algebra.smul_def, map_neg, ht, hn]
    ring
  let χ : K ⊗[𝒪[K]] QuadraticAlgebra 𝒪[K] (-n) t →ₐ[K] L :=
    Algebra.TensorProduct.lift (Algebra.ofId K L) (QuadraticAlgebra.lift ⟨θ, hθ⟩) fun _ _ ↦ .all _ _
  -- the element `θ` does not belong to `K`, because otherwise the discriminant would vanish
  have hθK : θ ∉ Set.range (algebraMap K L) := by
    rintro ⟨a, rfl⟩
    refine (h.map (algebraMap 𝒪[K] L)).ne_zero ?_
    rw [map_sub, map_pow, map_mul, map_ofNat, ht, hn, star_algebraMap]
    ring
  -- so `1` and `θ` span `L`, and the ring of integers of `L` is the image of `𝒪[ω]`
  refine χ.etale_integralClosure_of_surjective fun x ↦ ?_
  obtain ⟨a, b, rfl⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hθK x
  exact ⟨b ⊗ₜ 1 + a ⊗ₜ QuadraticAlgebra.omega, by
    simp [χ, Algebra.ofId_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The split algebra is unramified. -/
theorem etale_integerRing_of_not_isField (hL : ¬IsField L) : Algebra.Etale 𝒪[K] (integerRing K L) := by
  -- an idempotent `θ` with `θ + star θ = 1` and `θ * star θ = 0`
  obtain ⟨e, he⟩ := (isField_or_exists_algEquiv K L).resolve_left hL
  have h : star (e.symm (1, 0)) = e.symm (0, 1) := e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply]; rfl)
  refine etale_integerRing_of_isUnit (θ := e.symm (1, 0)) (t := 1) (n := 0) ?_ ?_ (by simp)
  · exact e.injective (by simp [h, Prod.one_eq_mk])
  · exact e.injective (by simp [h, Prod.zero_eq_mk])

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A quadratic étale algebra is a localization of its ring of integers. -/
private theorem isLocalization_integerRing :
    IsLocalization (Algebra.algebraMapSubmonoid (integerRing K L) (nonZeroDivisors 𝒪[K])) L :=
  TauCeti.IsIntegralClosure.isLocalization_of_isIntegral K

/-- If `L` is unramified over `K`, then the ring of integers of `L` is a quadratic étale algebra over the one of `K`. -/
theorem isQuadraticEtale_integerRing [Algebra.Etale 𝒪[K] (integerRing K L)] :
    IsQuadraticEtale 𝒪[K] (integerRing K L) := by
  have := isLocalization_integerRing K L
  have : Free 𝒪[K] (integerRing K L) := IsLattice.free K (Subalgebra.toSubmodule (integerRing K L))
  have : Module.Finite 𝒪[K] (integerRing K L) := IsLattice.finite K (Subalgebra.toSubmodule (integerRing K L))
  exact
    { finrank_eq_two' := (IsFullLattice.finrank_eq K (Subalgebra.toSubmodule (integerRing K L))).trans
        (Algebra.IsQuadraticExtension.finrank_eq_two K L)
      -- the trace of an integral element is the same over `𝒪[K]` and over `K`
      algebraMap_trace := fun x ↦ Subtype.ext <| by
        change algebraMap K L (algebraMap 𝒪[K] K _) = (x : L) + star (x : L)
        rw [← Algebra.trace_localization (Sₘ := L) 𝒪[K] (nonZeroDivisors 𝒪[K]), algebraMap_trace]
        rfl }

variable {K L} in
/-- **The ring of integers of an unramified algebra is its own dual lattice for the trace form.** If `L` is unramified
over `K` and `y` is an element of `L` such that `Tr(x y)` is integral for all integral elements `x` of `L`, then `y` is
integral. The converse holds for every `L`, by `trace_mem_integer`. -/
theorem mem_integerRing_of_forall_trace_mem_integer [Algebra.Etale 𝒪[K] (integerRing K L)] {y : L}
    (h : ∀ x ∈ integerRing K L, Algebra.trace K L (x * y) ∈ 𝒪[K]) : y ∈ integerRing K L := by
  have := isLocalization_integerRing K L
  have := isQuadraticEtale_integerRing K L
  -- the linear form `x ↦ Tr(x y)` on the ring of integers is `x ↦ Tr(z x)` for an element `z` of this ring
  obtain ⟨z, hz⟩ := (bijective_traceForm 𝒪[K] (integerRing K L)).2
    { toFun := fun x ↦ ⟨_, h x x.2⟩
      map_add' := fun x x' ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun a x ↦ Subtype.ext <| by
        change Algebra.trace K L ((a : K) • (x : L) * y) = a * Algebra.trace K L (x * y)
        rw [smul_mul_assoc, map_smul, smul_eq_mul] }
  -- the elements `z` and `y` agree, because the trace form of `L` is nondegenerate
  suffices (z : L) - y = 0 from sub_eq_zero.1 this ▸ z.2
  refine (nondegenerate_traceForm K L).1 _ fun x ↦ ?_
  obtain ⟨c, hc0, hc⟩ := exists_smul_mem_integerRing K x
  have h1 : Algebra.trace K L (z * c • x) = Algebra.trace K L (c • x * y) := by
    have h2 := congrArg (algebraMap 𝒪[K] K) (LinearMap.congr_fun hz ⟨_, hc⟩)
    rwa [Algebra.traceForm_apply, ← Algebra.trace_localization (Sₘ := L) 𝒪[K] (nonZeroDivisors 𝒪[K])] at h2
  rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, mul_comm x] at h1
  rw [Algebra.traceForm_apply, sub_mul, map_sub, smul_right_injective K hc0 h1, sub_self]

end Functoriality.IsQuadraticEtale
