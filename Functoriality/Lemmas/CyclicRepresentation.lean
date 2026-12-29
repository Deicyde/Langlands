/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.Ideal.Quotient.AlgHom

/-!
# One-dimensional quotients of cyclic representations of commutative groups

Let a finitely generated commutative group `A` act on a complex vector space `V` that is spanned by the vectors
`ρ(a) w`, for one vector `w ≠ 0`. The space `V` can have infinite dimension. This file shows that `V` has a quotient of
dimension one in which the image of `w` is not zero (`exists_character_of_span_range_eq_top`).

This is used to embed a spherical representation of a reductive group over a local field into a principal series: there
`V` is its Jacquet module, `w` is the image of a spherical vector, and `A` is the group of the points of a maximal split
torus modulo its integral points. For `GL_n` see `Functoriality.Examples.GeneralLinearSpherical`.
-/

@[expose] public section

namespace Functoriality

/-- **One-dimensional quotients of cyclic representations.** Let a finitely generated commutative group `A` act on a
complex vector space that is spanned by the vectors `ρ(a) w`, for one vector `w ≠ 0`. Then there are a character `ξ` of
`A` and a linear form `l` with `l(w) = 1` and `l(ρ(a) x) = ξ(a) l(x)` for all `a` and `x`. -/
theorem exists_character_of_span_range_eq_top {A V : Type*} [CommGroup A] [Group.FG A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) {w : V} (hw : w ≠ 0) (h : Submodule.span ℂ (Set.range fun a ↦ ρ a w) = ⊤) :
    ∃ (ξ : A →* ℂˣ) (l : V →ₗ[ℂ] ℂ), l w = 1 ∧ ∀ a x, l (ρ a x) = ξ a * l x := by
  have : Nontrivial V := ⟨w, 0, hw⟩
  -- the group algebra `ℂ[A]` acts on `V`; by the Nullstellensatz, a maximal ideal that contains the kernel of the
  -- action is the kernel of a homomorphism `φ` to `ℂ`
  obtain ⟨M, hM, hIM⟩ := (RingHom.ker (ρ.asAlgebraHom : MonoidAlgebra ℂ A →+* Module.End ℂ V)).exists_le_maximal
    (RingHom.ker_ne_top _)
  have : Module.Finite ℂ (MonoidAlgebra ℂ A ⧸ M) := by
    let := Ideal.Quotient.field M
    exact finite_of_finite_type_of_isJacobsonRing ℂ _
  obtain ⟨φ, hφ⟩ := hM.exists_algHom_ker_eq ℂ ℂ
  -- an element of `ℂ[A]` that annihilates `w` acts as zero, so `φ` factors through the map `r ↦ ρ(r) w`
  obtain ⟨l, hl⟩ : φ.toLinearMap ∈
      LinearMap.range ((LinearMap.applyₗ w).comp ρ.asAlgebraHom.toLinearMap : MonoidAlgebra ℂ A →ₗ[ℂ] V).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro r (hr : ρ.asAlgebraHom r w = 0)
    have hr' : ρ.asAlgebraHom r = 0 := LinearMap.ext_on_range h fun a ↦ by
      rw [← ρ.asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hr, map_zero,
        LinearMap.zero_apply]
    exact (hφ ▸ hIM hr' : r ∈ RingHom.ker (φ : MonoidAlgebra ℂ A →+* ℂ))
  replace hl (r : MonoidAlgebra ℂ A) : l (ρ.asAlgebraHom r w) = φ r := DFunLike.congr_fun hl r
  let ξ := ((φ : MonoidAlgebra ℂ A →* ℂ).comp (MonoidAlgebra.of ℂ A)).toHomUnits
  refine ⟨ξ, l, by simpa using hl 1, fun a ↦ LinearMap.congr_fun (LinearMap.ext_on_range h (f := l ∘ₗ ρ a)
    (g := (ξ a : ℂ) • l) fun a' ↦ ?_)⟩
  have h₁ := hl (MonoidAlgebra.of ℂ A a * MonoidAlgebra.of ℂ A a')
  rw [map_mul, map_mul, ← hl (MonoidAlgebra.of ℂ A a'), mul_apply_eq_comp, ρ.asAlgebraHom_of, ρ.asAlgebraHom_of] at h₁
  exact h₁

end Functoriality
