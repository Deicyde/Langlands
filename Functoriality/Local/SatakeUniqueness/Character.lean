/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import Functoriality.Local.Satake

/-!
# The values of a character of a Borel subgroup on the split torus

Let `𝒢` be a smooth model of `G` over the ring of integers of `F_v`, let `T` be a maximal split torus of `𝒢` with the
group `Y₀ = T.CocharacterGroup` of cocharacters, and let `ψ ∈ Y₀`. A character `χ` of `P(ψ)(F_v)` has a value at the
point `μ(u)` of the split torus, for all `μ ∈ Y₀` and all units `u` of `F_v`. This gives a homomorphism
`T.satakeCharacter ψ χ u : Y₀ → ℂˣ`. For an unramified character and a uniformizer `u` this homomorphism contains all
information about `χ` that the Satake parameter needs.

The subgroup `P(ψ)(F_v)` of `G(F_v)` occurs here in two forms: as the group `closedSubgroupPoints G v B` of the
definition of the principal series, where `B` is the Hopf ideal of `P(ψ)`, and as `Cocharacter.parabolic`, a subgroup of
the points of the base change of `G` to `F_v`. The isomorphism `localPointsEquiv` relates them
(`mem_closedSubgroupPoints_parabolicDefiningHopfIdeal_iff`).
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}

/-- The value `l(c)` of a cocharacter over `F_v` as a point of the base change of `G` to `F_v`. -/
theorem localPointsEquiv_eval (l : LocalCocharacter G v) (c : v.Completionˣ) :
    localPointsEquiv G v (l.eval v.Completion c) = Cocharacter.pointsHom v.Completion l c :=
  (PointTopology.baseChangePointsContinuousMulEquiv_apply _).trans (MulEquiv.apply_symm_apply _ _)

/-- The points of `P(l)` over `F_v`, as points of `G` and as points of its base change to `F_v`. -/
theorem mem_closedSubgroupPoints_parabolicDefiningHopfIdeal_iff {l : LocalCocharacter G v}
    {g : Points G v.Completion} : g ∈ closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal l) ↔
      localPointsEquiv G v g ∈ Cocharacter.parabolic v.Completion l := by
  rw [closedSubgroupPoints, Subgroup.mem_comap, Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  rfl

namespace MaximalSplitTorus

variable {𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v)} {T : MaximalSplitTorus 𝒢}

/-- The values of the cocharacters of the split torus lie in `P(ψ)(F_v)`. -/
theorem eval_generic_mem (ψ μ : T.CocharacterGroup) (u : v.Completionˣ) :
    LocalCocharacter.eval (T.generic μ) v.Completion u ∈
      closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) := by
  rw [mem_closedSubgroupPoints_parabolicDefiningHopfIdeal_iff, localPointsEquiv_eval]
  exact Cocharacter.levi_le_parabolic (pointsHom_generic_mem_levi μ ψ u)

/-- The homomorphism `μ ↦ χ (μ(u))` on the cocharacters of the split torus, for a character `χ` of `P(ψ)(F_v)` and a
unit `u` of `F_v`. -/
noncomputable def satakeCharacter (ψ : T.CocharacterGroup)
    (χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) →* ℂˣ) (u : v.Completionˣ) :
    T.CocharacterGroup →* ℂˣ where
  toFun μ := χ ⟨LocalCocharacter.eval (T.generic μ) v.Completion u, eval_generic_mem ψ μ u⟩
  map_one' := by
    rw [← map_one χ]
    refine congrArg χ (Subtype.ext ((localPointsEquiv G v).injective ?_))
    rw [localPointsEquiv_eval, pointsHom_generic_one]
    exact (map_one _).symm
  map_mul' μ μ' := by
    rw [← map_mul χ]
    refine congrArg χ (Subtype.ext ((localPointsEquiv G v).injective ?_))
    rw [localPointsEquiv_eval, pointsHom_generic_mul, Subgroup.coe_mul, map_mul, localPointsEquiv_eval,
      localPointsEquiv_eval]

/-- The value of `T.satakeCharacter ψ χ u` at `μ` is the value of `χ` at the point `μ(u)`. -/
theorem satakeCharacter_apply (ψ : T.CocharacterGroup)
    (χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) →* ℂˣ) (u : v.Completionˣ)
    (μ : T.CocharacterGroup) : T.satakeCharacter ψ χ u μ =
      χ ⟨LocalCocharacter.eval (T.generic μ) v.Completion u, eval_generic_mem ψ μ u⟩ := rfl

end MaximalSplitTorus

end Functoriality
