/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
public import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Hyperspecial subgroups and unramified principal series

Let `G` be an affine algebraic group over a global function field `F` and `v` a place.

* `IsHyperspecial G v K`: the subgroup `K` of `G(F_v)` is the group of integral points of a reductive model of `G` over
  the ring of integers of `F_v`.
* `closedSubgroupPoints G v B` is the group `B(F_v)` for a closed subgroup `B` of `G` over `F_v`, given by its Hopf
  ideal.
* `IsUnramifiedCharacter χ`: the character `χ` of a topological group is trivial on every compact subgroup. For the
  group `B(F_v)` of a Borel subgroup these are the unramified characters of the torus quotient of `B`, since the
  unipotent radical is a union of compact subgroups.
* `principalSeries B χ` is the **normalized** induction of `χ` from `B(F_v)`: the smooth functions `f` on `G(F_v)` with
  `f (b * g) = δ_B(b) ^ (1/2) * χ(b) * f(g)`, with the action by right translation. Here `δ_B` is the modulus character
  `b ↦ |det (Ad b | Lie U)|`, and the square root is the positive one.

## The modulus character

Mathlib's `MeasureTheory.Measure.modularCharacter` is `g ↦ μ(E g⁻¹) / μ(E)` for a left Haar measure `μ`. On `B = T U`
with coordinates `b = u t`, a left Haar measure is `δ_B(t)⁻¹ du dt`, and so `μ(E t⁻¹) = δ_B(t) μ(E)`. The modular
character is therefore `δ_B`, not its inverse.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] (G : FiniteTypeCommHopfAlgCat.{0, 0} F) (v : Place k F)

/-- The base change of `G` to the completion of `F` at `v`. -/
noncomputable abbrev localGroup : FiniteTypeCommHopfAlgCat.{0, 0} v.Completion :=
  FiniteTypeCommHopfAlgCat.baseChange (K := v.Completion) G

/-- The group `G(F_v)` as the group of points of the base change of `G` to `F_v`. -/
noncomputable def localPointsEquiv :
    Points G v.Completion ≃ₜ* WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion) :=
  PointTopology.baseChangePointsContinuousMulEquiv (k := F) (K := v.Completion) (A := G.obj) (R := v.Completion)

/-- A subgroup of `G(F_v)` is **hyperspecial** if it is the group of integral points of a reductive model of `G` over
the ring of integers of `F_v`. -/
def IsHyperspecial (K : Subgroup (Points G v.Completion)) : Prop :=
  IntegralModel.IsHyperspecialSubgroup v.completionPlace.integers (H := localGroup G v)
    (K.map (localPointsEquiv G v).toMulEquiv.toMonoidHom)

/-- The group `B(F_v)`, as a subgroup of `G(F_v)`, for a closed subgroup `B` of `G` over `F_v`. -/
noncomputable def closedSubgroupPoints (B : HopfIdeal v.Completion (localGroup G v).obj) :
    Subgroup (Points G v.Completion) :=
  (CommHopfAlgCat.quotientPointsSubgroup (localGroup G v).obj B (CommAlgCat.of v.Completion v.Completion)).comap
    (localPointsEquiv G v).toMulEquiv.toMonoidHom

variable {G v}

theorem isClosed_closedSubgroupPoints (B : HopfIdeal v.Completion (localGroup G v).obj) :
    IsClosed (closedSubgroupPoints G v B : Set (Points G v.Completion)) :=
  (PointTopology.isClosed_quotientPointsSubgroup v.Completion (localGroup G v).obj B).preimage
    (localPointsEquiv G v).continuous

variable [IsGlobalFunctionField k F]

example : LocallyCompactSpace (Points G v.Completion) := inferInstance

instance locallyCompactSpace_closedSubgroupPoints (B : HopfIdeal v.Completion (localGroup G v).obj) :
    LocallyCompactSpace (closedSubgroupPoints G v B) :=
  (isClosed_closedSubgroupPoints B).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- A character of a topological group is **unramified** if it is trivial on every compact subgroup. -/
def IsUnramifiedCharacter {A : Type} [Group A] [TopologicalSpace A] (χ : A →* ℂˣ) : Prop :=
  ∀ K : Subgroup A, IsCompact (K : Set A) → ∀ b ∈ K, χ b = 1

/-- The **normalized induction** to `G(F_v)` of a character `χ` of `B(F_v)`, as a subrepresentation of the functions on
`G(F_v)` with the action by right translation. -/
noncomputable def principalSeries (B : HopfIdeal v.Completion (localGroup G v).obj)
    (χ : closedSubgroupPoints G v B →* ℂˣ) : Subrepresentation (rightTranslation (Points G v.Completion)) where
  toSubmodule :=
    { carrier := {f | f ∈ (rightTranslation (Points G v.Completion)).smoothVectors.toSubmodule ∧
        ∀ (b : closedSubgroupPoints G v B) (g : Points G v.Completion),
          f (b * g) = (Real.sqrt (MeasureTheory.Measure.modularCharacter b) : ℂ) * χ b * f g}
      add_mem' := fun {f f'} hf hf' ↦ ⟨add_mem hf.1 hf'.1, fun b g ↦ by
        rw [Pi.add_apply, Pi.add_apply, hf.2, hf'.2, mul_add]⟩
      zero_mem' := ⟨zero_mem _, fun b g ↦ by simp⟩
      smul_mem' := fun c f hf ↦ ⟨Submodule.smul_mem _ c hf.1, fun b g ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, hf.2, smul_eq_mul, smul_eq_mul]
        ring⟩ }
  apply_mem_toSubmodule g f hf :=
    ⟨Representation.apply_mem_smoothVectors hf.1 g, fun b x ↦ by
      rw [rightTranslation_apply, rightTranslation_apply, mul_assoc, hf.2]⟩

end Functoriality
