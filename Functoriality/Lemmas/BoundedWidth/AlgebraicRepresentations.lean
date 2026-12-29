/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.RepresentationTheory.MatrixCoefficients

/-!
# Representations with matrix coefficients in an algebra of functions

Theorem 24.14 is about functors on the algebraic representations of a reductive group `Z` over an algebraically closed
field `k`. The results of `Functoriality.Lemmas.BoundedWidth.FunctorValues` hold for every group `G` and every class of
representations of `G` over `k` that is stable under direct summands and contains the tensor powers of the given
representation `V`. This file shows that the finite-dimensional algebraic representations are such a class.

* `withCoefficientsIn A` is the class of the finite-dimensional representations of a group `G` whose matrix coefficients
  belong to a given algebra `A` of functions on `G`. It is stable under direct summands, and with `V` it contains the
  tensor powers of `V` (`withCoefficientsIn.tensorPower`).
* For an affine group over `k` with the Hopf algebra `H`, the group of its `k`-points is `WithConv (H →ₐ[k] k)`, and
  `regularFunctions k H` is the algebra of the functions on it that the elements of `H` define. The finite-dimensional
  comodules of `H` give representations of the group of points in the class `withCoefficientsIn (regularFunctions k H)`
  (`withCoefficientsIn_basePointsRepresentation`).

So for `P = withCoefficientsIn (regularFunctions k H)` the results apply to all affine groups over `k`, connected or
not, reductive or not. If a functor is given on another category `𝒞` with a fully faithful functor `ω` to the
representations of `G`, for example on a category of comodules, then one can take for `P` the essential image of `ω`,
provided that it is stable under direct summands and contains the tensor powers of `V`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open CategoryTheory Module TauCeti

universe w

namespace Functoriality

section Class

variable {k G : Type*} [Field k] [Group G]

/-- The class of the finite-dimensional representations of a group `G` over a field `k` whose matrix coefficients
`g ↦ f (g • x)` belong to a given algebra `A` of functions on `G`. If `G` is the group of points of an algebraic group
over an algebraically closed field of characteristic zero and `A` is the algebra of regular functions, these are the
finite-dimensional algebraic representations. -/
def withCoefficientsIn (A : Subalgebra k (G → k)) : ObjectProperty (Rep.{w} k G) := fun X ↦
  FiniteDimensional k X ∧ ∀ (f : Dual k X) (x : X), X.ρ.matrixCoefficient f x ∈ A

variable {A : Subalgebra k (G → k)}

/-- The class `withCoefficientsIn A` is closed under direct summands. -/
instance : (withCoefficientsIn.{w} A).IsStableUnderRetracts where
  of_retract {X Y} h hY := by
    have hr (x : X) : h.r.hom (h.i.hom x) = x := congrArg (fun f : X ⟶ X ↦ f.hom x) h.retract
    have := hY.1
    refine ⟨.of_injective h.i.hom.toLinearMap (Function.LeftInverse.injective hr), fun f x ↦ ?_⟩
    -- the coefficient of `X` at `f` and `x` is the coefficient of `Y` at `f ∘ r` and `i x`
    convert hY.2 (f ∘ₗ h.r.hom.toLinearMap) (h.i.hom x) using 1
    funext g
    rw [Representation.matrixCoefficient_apply, Representation.matrixCoefficient_apply]
    refine congrArg f ((hr _).symm.trans (congrArg h.r.hom ?_))
    exact Representation.IntertwiningMap.isIntertwining _ _ h.i.hom g x

/-- The class `withCoefficientsIn A` contains the tensor powers of its members. -/
theorem withCoefficientsIn.tensorPower {V : Type w} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : withCoefficientsIn A (Rep.of ρ)) (n : ℕ) : withCoefficientsIn A (Rep.of (ρ.tensorPower n)) := by
  have : FiniteDimensional k V := hρ.1
  let b := finBasis k V
  let c := Basis.piTensorProduct fun _ : Fin n ↦ b
  refine ⟨.of_basis c, fun f x ↦ ?_⟩
  -- a coefficient is a linear combination of the entries of the matrix in the basis of pure tensors
  have key : (ρ.tensorPower n).matrixCoefficient f x = ∑ i, ∑ j, (f (c i) * c.repr x j) •
      fun g ↦ LinearMap.toMatrix c c (ρ.tensorPower n g) i j := by
    funext g
    rw [Representation.matrixCoefficient_apply]
    conv_lhs => rw [← c.sum_repr (ρ.tensorPower n g x), ← LinearMap.toMatrix_mulVec_repr c c]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact key ▸ sum_mem fun i _ ↦ sum_mem fun j _ ↦ A.smul_mem (Representation.toMatrix_tensorPower_mem A b
    (fun p l ↦ by simpa only [Representation.toMatrix_apply_eq_matrixCoefficient] using hρ.2 (b.coord p) (b l)) i j) _

end Class

section Comodule

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The functions on the group of `k`-points of an affine group that are given by elements of its Hopf algebra `H`. -/
def regularFunctions : Subalgebra k (WithConv (H →ₐ[k] k) → k) :=
  (AlgHom.pi fun g : WithConv (H →ₐ[k] k) ↦ g.ofConv).range

variable {k H}

/-- The representation of the group of `k`-points on a finite-dimensional comodule of the Hopf algebra has regular
matrix coefficients. -/
theorem withCoefficientsIn_basePointsRepresentation (M : Type w) [AddCommGroup M] [Module k M] [Comodule k H M]
    [FiniteDimensional k M] :
    withCoefficientsIn (regularFunctions k H) (Rep.of (Comodule.basePointsRepresentation (H := H) M)) :=
  ⟨inferInstanceAs (FiniteDimensional k M), fun f x ↦
    ⟨Comodule.matrixCoefficient (C := H) f x, funext fun g ↦
      (Comodule.apply_matrixCoefficient g f x).trans (Representation.matrixCoefficient_apply _ _ _ g).symm⟩⟩

end Comodule

end Functoriality
