/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
import Functoriality.Group.RationalPoints
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Adelic points of parabolic subgroups

Let `P` be a parabolic subgroup of an affine algebraic group `G` over a global function field `F`, with the group `N`
and the Levi quotient `M`. This file specializes `Functoriality.Group.ParabolicPoints` to the adeles `𝔸` of `F`.

* `adelic_exact_sequence`: the sequence `1 → N(𝔸) → P(𝔸) → M(𝔸) → 1` of topological groups is exact, it is split by the
  inclusion `M(𝔸) → P(𝔸)`, and it is compatible with the rational points and with the components at all places. As an
  extension of topological groups it is `P.extension (Adele k F)`.
* `mem_points_adele_iff`: an element of `G(𝔸)` lies in `P(𝔸)` exactly when its component at `v` lies in `P(F_v)` for all
  places `v`; the same holds for `N` and `M`.
* `rational_mem_points_iff`: an element of `G(F)` lies in `P(𝔸)` exactly when it lies in `P(F)`; the same holds for `N`
  and `M`.
* `isDiscrete_range_mapUnipotentPoints`, `isClosed_range_mapUnipotentPoints`: the group `N(F)` is a discrete and closed
  subgroup of `N(𝔸)`.

## The maps between `F`, `F_v` and `𝔸`

The maps `F → 𝔸` and `𝔸 → F_v` are homomorphisms of `F`-algebras. So the maps on `P`, `N` and `M` are the general ones,
such as `P.mapPoints (Algebra.ofId F (Adele k F))` and `P.mapPoints (Adele.eval v)`, and their compatibility with the
projections is naturality. On `G` these maps are `Points.rational` and `Points.toLocal`.

The embedding `F_v → 𝔸` that extends by zero does not preserve `1`. So the embedding `Points.ofLocal : G(F_v) → G(𝔸)`,
which extends by `1` at the other places, does not come from a homomorphism of algebras, and naturality says nothing
about it. It still maps `P(F_v)` to `P(𝔸)`, `N(F_v)` to `N(𝔸)` and `M(F_v)` to `M(𝔸)`, and an element of `G(F_v)` whose
image lies in `P(𝔸)` is in `P(F_v)` (`ofLocal_mem_points_iff`). The restrictions are `pointsOfLocal`,
`unipotentPointsOfLocal` and `leviPointsOfLocal`, and they are compatible with the projections (`toLevi_pointsOfLocal`,
`toLeviGroup_pointsOfLocal`), as one sees at each place.
-/

@[expose] public section

open TauCeti Topology WithConv
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality.ParabolicSubgroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-! ### Rational points -/

section Rational

/-- The homomorphism `P(F) → P(𝔸)` is the diagonal embedding. -/
theorem coe_mapPoints_rational (p : P.points F) :
    (P.mapPoints (Algebra.ofId F (Adele k F)) p : Points G (Adele k F)) = Points.rational k G p :=
  rfl

/-- `G(F) ∩ P(𝔸) = P(F)`. -/
theorem rational_mem_points_iff {x : Points G F} : Points.rational k G x ∈ P.points (Adele k F) ↔ x ∈ P.points F :=
  P.mapValue_mem_points_iff (algebraMap F (Adele k F)).injective

/-- `G(F) ∩ N(𝔸) = N(F)`. -/
theorem rational_mem_unipotentPoints_iff {x : Points G F} :
    Points.rational k G x ∈ P.unipotentPoints (Adele k F) ↔ x ∈ P.unipotentPoints F :=
  P.mapValue_mem_unipotentPoints_iff (algebraMap F (Adele k F)).injective

/-- `G(F) ∩ M(𝔸) = M(F)`. -/
theorem rational_mem_leviPoints_iff {x : Points G F} :
    Points.rational k G x ∈ P.leviPoints (Adele k F) ↔ x ∈ P.leviPoints F :=
  P.mapValue_mem_leviPoints_iff (algebraMap F (Adele k F)).injective

/-- The projection from `P(𝔸)` onto the adelic points of the algebraic group `M` maps `P(F)` to the rational points
of `M`. -/
theorem toLeviGroup_rational (p : P.points F) :
    P.toLeviGroup (Adele k F) (P.mapPoints (Algebra.ofId F (Adele k F)) p) =
      Points.rational k P.levi (P.toLeviGroup F p) :=
  P.toLeviGroup_mapPoints (Algebra.ofId F (Adele k F)) p

/-- The embedding of the adelic points of the algebraic group `M` into `P(𝔸)` maps the rational points of `M` to
`P(F)`. -/
theorem ofLeviGroup_rational (m : Points P.levi F) :
    P.ofLeviGroup (Adele k F) (Points.rational k P.levi m) =
      P.mapPoints (Algebra.ofId F (Adele k F)) (P.ofLeviGroup F m) :=
  P.ofLeviGroup_mapValue (Algebra.ofId F (Adele k F)) m

end Rational

/-! ### Local components -/

section Local

/-- A family of functions vanishes at an adelic point exactly when it vanishes at all components. -/
private theorem forall_ofConv_eq_zero_iff (I : HopfIdeal F G.obj) (x : Points G (Adele k F)) :
    (∀ h ∈ I, x.ofConv h = 0) ↔ ∀ v, ∀ h ∈ I, (Points.toLocal G v x).ofConv h = 0 := by
  simp only [Points.toLocal_ofConv_apply]
  exact ⟨fun hx v h hh ↦ by rw [hx h hh]; rfl, fun hx h hh ↦ RestrictedProduct.ext _ _ fun v ↦ hx v h hh⟩

/-- An adelic point lies in `P(𝔸)` exactly when all its components lie in `P(F_v)`. -/
theorem mem_points_adele_iff {x : Points G (Adele k F)} :
    x ∈ P.points (Adele k F) ↔ ∀ v, Points.toLocal G v x ∈ P.points v.Completion := by
  simp only [mem_points_iff, forall_ofConv_eq_zero_iff]

/-- An adelic point lies in `N(𝔸)` exactly when all its components lie in `N(F_v)`. -/
theorem mem_unipotentPoints_adele_iff {x : Points G (Adele k F)} :
    x ∈ P.unipotentPoints (Adele k F) ↔ ∀ v, Points.toLocal G v x ∈ P.unipotentPoints v.Completion := by
  simp only [mem_unipotentPoints_iff, forall_ofConv_eq_zero_iff]

/-- An adelic point lies in `M(𝔸)` exactly when all its components lie in `M(F_v)`. -/
theorem mem_leviPoints_adele_iff {x : Points G (Adele k F)} :
    x ∈ P.leviPoints (Adele k F) ↔ ∀ v, Points.toLocal G v x ∈ P.leviPoints v.Completion := by
  simp only [mem_leviPoints_iff, forall_ofConv_eq_zero_iff]

/-- The homomorphism `P(𝔸) → P(F_v)` is the component at `v`. -/
theorem coe_mapPoints_eval (v : Place k F) (p : P.points (Adele k F)) :
    (P.mapPoints (Adele.eval v) p : Points G v.Completion) = Points.toLocal G v p :=
  rfl

/-- A condition at all places holds for the point supported at `v` exactly when it holds at `v`. -/
private theorem forall_toLocal_ofLocal_mem_iff (S : ∀ w : Place k F, Subgroup (Points G w.Completion)) (v : Place k F)
    (x : Points G v.Completion) : (∀ w, Points.toLocal G w (Points.ofLocal G v x) ∈ S w) ↔ x ∈ S v := by
  refine ⟨fun h ↦ Points.toLocal_ofLocal_same G v x ▸ h v, fun h w ↦ ?_⟩
  rcases eq_or_ne w v with rfl | hw
  · rwa [Points.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne G hw]
    exact one_mem _

/-- The embedding `G(F_v) → G(𝔸)` at the place `v` maps exactly the elements of `P(F_v)` to `P(𝔸)`. -/
theorem ofLocal_mem_points_iff (v : Place k F) {x : Points G v.Completion} :
    Points.ofLocal G v x ∈ P.points (Adele k F) ↔ x ∈ P.points v.Completion :=
  P.mem_points_adele_iff.trans (forall_toLocal_ofLocal_mem_iff (fun w ↦ P.points w.Completion) v x)

/-- The embedding `G(F_v) → G(𝔸)` at the place `v` maps exactly the elements of `N(F_v)` to `N(𝔸)`. -/
theorem ofLocal_mem_unipotentPoints_iff (v : Place k F) {x : Points G v.Completion} :
    Points.ofLocal G v x ∈ P.unipotentPoints (Adele k F) ↔ x ∈ P.unipotentPoints v.Completion :=
  P.mem_unipotentPoints_adele_iff.trans (forall_toLocal_ofLocal_mem_iff (fun w ↦ P.unipotentPoints w.Completion) v x)

/-- The embedding `G(F_v) → G(𝔸)` at the place `v` maps exactly the elements of `M(F_v)` to `M(𝔸)`. -/
theorem ofLocal_mem_leviPoints_iff (v : Place k F) {x : Points G v.Completion} :
    Points.ofLocal G v x ∈ P.leviPoints (Adele k F) ↔ x ∈ P.leviPoints v.Completion :=
  P.mem_leviPoints_adele_iff.trans (forall_toLocal_ofLocal_mem_iff (fun w ↦ P.leviPoints w.Completion) v x)

/-- The embedding `P(F_v) → P(𝔸)` at the place `v`. -/
noncomputable def pointsOfLocal (v : Place k F) : P.points v.Completion →* P.points (Adele k F) :=
  ((Points.ofLocal G v).comp (P.points v.Completion).subtype).codRestrict (P.points (Adele k F)) fun p ↦
    (P.ofLocal_mem_points_iff v).2 p.2

/-- The embedding `N(F_v) → N(𝔸)` at the place `v`. -/
noncomputable def unipotentPointsOfLocal (v : Place k F) :
    P.unipotentPoints v.Completion →* P.unipotentPoints (Adele k F) :=
  ((Points.ofLocal G v).comp (P.unipotentPoints v.Completion).subtype).codRestrict (P.unipotentPoints (Adele k F))
    fun n ↦ (P.ofLocal_mem_unipotentPoints_iff v).2 n.2

/-- The embedding `M(F_v) → M(𝔸)` at the place `v`. -/
noncomputable def leviPointsOfLocal (v : Place k F) : P.leviPoints v.Completion →* P.leviPoints (Adele k F) :=
  ((Points.ofLocal G v).comp (P.leviPoints v.Completion).subtype).codRestrict (P.leviPoints (Adele k F)) fun m ↦
    (P.ofLocal_mem_leviPoints_iff v).2 m.2

/-- The embedding `P(F_v) → P(𝔸)` is the restriction of `G(F_v) → G(𝔸)`. -/
@[simp]
theorem coe_pointsOfLocal_apply (v : Place k F) (p : P.points v.Completion) :
    (P.pointsOfLocal v p : Points G (Adele k F)) = Points.ofLocal G v p :=
  rfl

/-- The embedding `N(F_v) → N(𝔸)` is the restriction of `G(F_v) → G(𝔸)`. -/
@[simp]
theorem coe_unipotentPointsOfLocal_apply (v : Place k F) (n : P.unipotentPoints v.Completion) :
    (P.unipotentPointsOfLocal v n : Points G (Adele k F)) = Points.ofLocal G v n :=
  rfl

/-- The embedding `M(F_v) → M(𝔸)` is the restriction of `G(F_v) → G(𝔸)`. -/
@[simp]
theorem coe_leviPointsOfLocal_apply (v : Place k F) (m : P.leviPoints v.Completion) :
    (P.leviPointsOfLocal v m : Points G (Adele k F)) = Points.ofLocal G v m :=
  rfl

/-- The embedding `P(F_v) → P(𝔸)` is continuous. -/
theorem continuous_pointsOfLocal (v : Place k F) : Continuous (P.pointsOfLocal v) :=
  continuous_induced_rng.2 ((Points.continuous_ofLocal G v).comp continuous_subtypeVal)

/-- The embedding `N(F_v) → N(𝔸)` is continuous. -/
theorem continuous_unipotentPointsOfLocal (v : Place k F) : Continuous (P.unipotentPointsOfLocal v) :=
  continuous_induced_rng.2 ((Points.continuous_ofLocal G v).comp continuous_subtypeVal)

/-- The embedding `M(F_v) → M(𝔸)` is continuous. -/
theorem continuous_leviPointsOfLocal (v : Place k F) : Continuous (P.leviPointsOfLocal v) :=
  continuous_induced_rng.2 ((Points.continuous_ofLocal G v).comp continuous_subtypeVal)

/-- The component at `v` of the element of `P(𝔸)` supported at `v`. -/
theorem mapPoints_eval_pointsOfLocal_same (v : Place k F) (p : P.points v.Completion) :
    P.mapPoints (Adele.eval v) (P.pointsOfLocal v p) = p :=
  Subtype.ext (Points.toLocal_ofLocal_same G v p)

/-- The components away from `v` of the element of `P(𝔸)` supported at `v` are trivial. -/
theorem mapPoints_eval_pointsOfLocal_of_ne {v w : Place k F} (h : w ≠ v) (p : P.points v.Completion) :
    P.mapPoints (Adele.eval w) (P.pointsOfLocal v p) = 1 :=
  Subtype.ext (Points.toLocal_ofLocal_of_ne G h p)

/-- The projection `P(𝔸) → M(𝔸)` is compatible with the embeddings at the place `v`. -/
theorem toLevi_pointsOfLocal (v : Place k F) (p : P.points v.Completion) :
    P.toLevi (Adele k F) (P.pointsOfLocal v p) = P.leviPointsOfLocal v (P.toLevi v.Completion p) := by
  refine Subtype.ext (Points.ext_toLocal fun w ↦ ?_)
  refine (congrArg Subtype.val (P.toLevi_mapPoints (Adele.eval w) (P.pointsOfLocal v p))).symm.trans ?_
  rcases eq_or_ne w v with rfl | hw
  · rw [mapPoints_eval_pointsOfLocal_same, coe_leviPointsOfLocal_apply, Points.toLocal_ofLocal_same]
  · rw [P.mapPoints_eval_pointsOfLocal_of_ne hw, map_one, coe_leviPointsOfLocal_apply,
      Points.toLocal_ofLocal_of_ne G hw, OneMemClass.coe_one]

/-- The projection from `P(𝔸)` onto the adelic points of the algebraic group `M` is compatible with the components. -/
theorem toLocal_toLeviGroup (v : Place k F) (p : P.points (Adele k F)) :
    Points.toLocal P.levi v (P.toLeviGroup (Adele k F) p) =
      P.toLeviGroup v.Completion (P.mapPoints (Adele.eval v) p) :=
  (P.toLeviGroup_mapPoints (Adele.eval v) p).symm

/-- The projection from `P(𝔸)` onto the adelic points of the algebraic group `M` is compatible with the embeddings at
the place `v`. -/
theorem toLeviGroup_pointsOfLocal (v : Place k F) (p : P.points v.Completion) :
    P.toLeviGroup (Adele k F) (P.pointsOfLocal v p) = Points.ofLocal P.levi v (P.toLeviGroup v.Completion p) := by
  refine Points.ext_toLocal fun w ↦ ?_
  refine (P.toLeviGroup_mapPoints (Adele.eval w) (P.pointsOfLocal v p)).symm.trans ?_
  rcases eq_or_ne w v with rfl | hw
  · rw [mapPoints_eval_pointsOfLocal_same, Points.toLocal_ofLocal_same]
  · rw [P.mapPoints_eval_pointsOfLocal_of_ne hw, map_one, Points.toLocal_ofLocal_of_ne P.levi hw]

end Local

/-! ### The exact sequence -/

/-- **The exact sequence `1 → N(𝔸) → P(𝔸) → M(𝔸) → 1`** of the adelic points of a parabolic subgroup `P`. In the order
of the statement:

* the inclusion `N(𝔸) → P(𝔸)` is a closed embedding, and its image is the kernel of `P(𝔸) → M(𝔸)`;
* the projection `P(𝔸) → M(𝔸)` is continuous, open and surjective;
* the inclusion `M(𝔸) → P(𝔸)` is continuous, and it is a section of the projection;
* the projection is compatible with the maps from `P(F)` to `P(𝔸)` and from `M(F)` to `M(𝔸)`;
* for every place `v` it is compatible with the maps from `P(𝔸)` to `P(F_v)` and from `M(𝔸)` to `M(F_v)`. -/
theorem adelic_exact_sequence :
    IsClosedEmbedding (Subgroup.inclusion (P.unipotentPoints_le_points (Adele k F))) ∧
      (Subgroup.inclusion (P.unipotentPoints_le_points (Adele k F))).range = (P.toLevi (Adele k F)).ker ∧
      IsOpenQuotientMap (P.toLevi (Adele k F)) ∧
      Continuous (Subgroup.inclusion (P.leviPoints_le_points (Adele k F))) ∧
      (∀ m, P.toLevi (Adele k F) (Subgroup.inclusion (P.leviPoints_le_points (Adele k F)) m) = m) ∧
      (∀ p : P.points F, P.toLevi (Adele k F) (P.mapPoints (Algebra.ofId F (Adele k F)) p) =
        P.mapLeviPoints (Algebra.ofId F (Adele k F)) (P.toLevi F p)) ∧
      ∀ (v : Place k F) (p : P.points (Adele k F)), P.toLevi v.Completion (P.mapPoints (Adele.eval v) p) =
        P.mapLeviPoints (Adele.eval v) (P.toLevi (Adele k F) p) := by
  exact ⟨P.isClosedEmbedding_inclusion_unipotentPoints _, P.range_inclusion_unipotentPoints _,
    P.isOpenQuotientMap_toLevi _, continuous_inclusion (P.leviPoints_le_points _), fun m ↦ P.toLevi_of_mem m.2,
    P.toLevi_mapPoints _, fun v ↦ P.toLevi_mapPoints _⟩

/-! ### Discreteness of `N(F)` in `N(𝔸)` -/

/-- An element of `N(𝔸)` comes from `N(F)` exactly when it comes from `G(F)`. -/
private theorem range_mapUnipotentPoints_rational :
    Set.range (P.mapUnipotentPoints (Algebra.ofId F (Adele k F))) =
      Subtype.val ⁻¹' Set.range (Points.rational k G) := by
  ext n
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, P.rational_mem_unipotentPoints_iff.1 (hx ▸ n.2)⟩, Subtype.ext hx⟩

variable (k) in
/-- The group `N(F)` is discrete in `N(𝔸)`. -/
theorem isDiscrete_range_mapUnipotentPoints :
    IsDiscrete (Set.range (P.mapUnipotentPoints (Algebra.ofId F (Adele k F)))) := by
  rw [range_mapUnipotentPoints_rational]
  exact (Points.isDiscrete_range_rational k G).preimage continuous_subtypeVal.continuousOn Subtype.val_injective

variable (k) in
/-- The group `N(F)` is closed in `N(𝔸)`. -/
theorem isClosed_range_mapUnipotentPoints :
    IsClosed (Set.range (P.mapUnipotentPoints (Algebra.ofId F (Adele k F)))) := by
  rw [range_mapUnipotentPoints_rational]
  exact (Points.isClosed_range_rational k G).preimage continuous_subtypeVal

/-! ### Local compactness

The groups `P(𝔸)`, `N(𝔸)`, `M(𝔸)` and their local versions are locally compact, so that they have Haar measures. The
same holds for parabolic subgroups of the group `M`. -/

example : LocallyCompactSpace (P.points (Adele k F)) := inferInstance
example : LocallyCompactSpace (P.unipotentPoints (Adele k F)) := inferInstance
example (v : Place k F) : LocallyCompactSpace (P.leviPoints v.Completion) := inferInstance
example (Q : ParabolicSubgroup P.levi) : LocallyCompactSpace (Q.unipotentPoints (Adele k F)) := inferInstance

end Functoriality.ParabolicSubgroup
