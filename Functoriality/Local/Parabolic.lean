/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
public import Functoriality.Local.PrincipalSeries
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange

/-!
# Parabolic subgroups over extensions of the base field and over completions

Let `P` be a parabolic subgroup of an affine algebraic group `G` over a field `F`, given by a cocharacter over `F`.

* `P.baseChange K` is the parabolic subgroup `P_K` of the base change `G_K` to a field `K` over `F`, given by the base
  change of the cocharacter. The Hopf ideals of `P_K`, `N_K` and `M_K` are the base changes of those of `P`, `N` and
  `M`. For a `K`-algebra `A` the isomorphism of `G(A)` with `G_K(A)` identifies `P(A)` with `P_K(A)`, and likewise for
  `N`, for `M` and for the projection `P(A) → M(A)`.
* The files on local representation theory describe a closed subgroup `B` of `G` over the completion `F_v` by a Hopf
  ideal of the base change `localGroup G v`, and its group of points `B(F_v)` is `closedSubgroupPoints G v B`. For the
  base change of the ideal of `P` this is the group `P(F_v)` of `Functoriality.Group.ParabolicPoints`
  (`closedSubgroupPoints_baseChangeHopfIdeal_ideal`). So for a Borel subgroup of `G` that is given by a cocharacter over
  `F`, the normalized induction `principalSeries` is induction from `P(F_v)`. More generally, for a parabolic subgroup
  `Q` of `localGroup G v` the two groups of points correspond to each other under the isomorphism of `G(F_v)` with the
  points of `localGroup G v` (`closedSubgroupPoints_ideal`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

namespace ParabolicSubgroup

/-! ### Extension of the base field -/

section BaseChange

variable (K : Type) [Field K] [Algebra F K] (P : ParabolicSubgroup G)

/-- The base change `P_K` of `P` to a field `K` over `F`, as a parabolic subgroup of the base change `G_K`. -/
noncomputable def baseChange : ParabolicSubgroup (FiniteTypeCommHopfAlgCat.baseChange (K := K) G) where
  cocharacter := P.cocharacter.baseChangeCocharacter K

/-- The cocharacter of `P_K` is the base change of the cocharacter of `P`. -/
@[simp]
theorem baseChange_cocharacter : (P.baseChange K).cocharacter = P.cocharacter.baseChangeCocharacter K :=
  rfl

/-- The Hopf ideal of `P_K` is the base change of the Hopf ideal of `P`. -/
theorem ideal_baseChange : (P.baseChange K).ideal = CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.ideal :=
  (Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal P.cocharacter).symm

/-- The Hopf ideal of `N_K` is the base change of the Hopf ideal of `N`. -/
theorem unipotentIdeal_baseChange :
    (P.baseChange K).unipotentIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.unipotentIdeal :=
  (Cocharacter.baseChangeHopfIdeal_unipotentDefiningHopfIdeal P.cocharacter).symm

/-- The Hopf ideal of `M_K` is the base change of the Hopf ideal of `M`. -/
theorem leviIdeal_baseChange :
    (P.baseChange K).leviIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.leviIdeal :=
  (Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal P.cocharacter).symm

variable {K} {A : Type} [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]

/-- For a `K`-algebra `A` the isomorphism of `G(A)` with `G_K(A)` identifies `P(A)` with `P_K(A)`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_points_iff {x : Points G A} :
    AlgHom.baseChangePointsMulEquiv (K := K) x ∈ (P.baseChange K).points A ↔ x ∈ P.points A :=
  Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff P.cocharacter x

/-- For a `K`-algebra `A` the isomorphism of `G(A)` with `G_K(A)` identifies `N(A)` with `N_K(A)`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_unipotentPoints_iff {x : Points G A} :
    AlgHom.baseChangePointsMulEquiv (K := K) x ∈ (P.baseChange K).unipotentPoints A ↔ x ∈ P.unipotentPoints A :=
  Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff P.cocharacter x

/-- For a `K`-algebra `A` the isomorphism of `G(A)` with `G_K(A)` identifies `M(A)` with `M_K(A)`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_leviPoints_iff {x : Points G A} :
    AlgHom.baseChangePointsMulEquiv (K := K) x ∈ (P.baseChange K).leviPoints A ↔ x ∈ P.leviPoints A :=
  Cocharacter.baseChangePointsMulEquiv_mem_levi_iff P.cocharacter x

/-- For a `K`-algebra `A` the isomorphism of `G(A)` with `G_K(A)` is compatible with the projections `P(A) → M(A)` and
`P_K(A) → M_K(A)`. -/
theorem coe_toLevi_baseChangePointsMulEquiv (p : P.points A) :
    ((P.baseChange K).toLevi A ⟨AlgHom.baseChangePointsMulEquiv (K := K) (p : Points G A),
      P.baseChangePointsMulEquiv_mem_points_iff.2 p.2⟩ : Points (FiniteTypeCommHopfAlgCat.baseChange (K := K) G) A) =
      AlgHom.baseChangePointsMulEquiv (K := K) (P.toLevi A p : Points G A) := by
  rw [toLevi, toLevi, Cocharacter.coe_limitToLevi_apply, Cocharacter.coe_limitToLevi_apply]
  exact (Cocharacter.baseChangePointsMulEquiv_limit P.cocharacter p).symm

end BaseChange

end ParabolicSubgroup

/-! ### Agreement with the groups `B(F_v)` of closed subgroups over `F_v` -/

section Local

variable {k : Type} [Field k] [Algebra k F] {v : Place k F}

/-- For a parabolic subgroup `Q` of the base change of `G` to `F_v`, the subgroup `closedSubgroupPoints G v Q.ideal` of
`G(F_v)` consists of the elements that correspond to the points of `Q`. -/
theorem closedSubgroupPoints_ideal (Q : ParabolicSubgroup (localGroup G v)) :
    closedSubgroupPoints G v Q.ideal =
      (Q.points v.Completion).comap (localPointsEquiv G v).toMulEquiv.toMonoidHom :=
  congrArg (Subgroup.comap _) (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal ..)

/-- For a closed subgroup of `G` over `F` with Hopf ideal `I`, the group of its points in `F_v` consists of the points
of `G` in `F_v` at which all functions in `I` vanish. -/
theorem mem_closedSubgroupPoints_baseChangeHopfIdeal_iff (I : HopfIdeal F G.obj) {x : Points G v.Completion} :
    x ∈ closedSubgroupPoints G v (CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) I) ↔
      ∀ h ∈ I, x.ofConv h = 0 := by
  refine Iff.trans ?_ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj I (CommAlgCat.of F v.Completion) x)
  refine Iff.trans ?_ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem
    (K := v.Completion) (R := v.Completion) I x).symm
  rw [← PointTopology.baseChangePointsContinuousMulEquiv_apply]
  rfl

/-- **Two descriptions of `P(F_v)`**: for a parabolic subgroup `P` of `G` over `F`, the points in `F_v` of the closed
subgroup given by the base change of the Hopf ideal of `P` form the group `P(F_v)`. -/
theorem closedSubgroupPoints_baseChangeHopfIdeal_ideal (P : ParabolicSubgroup G) :
    closedSubgroupPoints G v (CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) P.ideal) =
      P.points v.Completion :=
  Subgroup.ext fun _ ↦ (mem_closedSubgroupPoints_baseChangeHopfIdeal_iff _).trans P.mem_points_iff.symm

/-! The conjugation action and the local compactness are available for parabolic subgroups over `F_v`. -/

noncomputable example (g : Points (localGroup G v) v.Completion) (Q : ParabolicSubgroup (localGroup G v)) :
    ParabolicSubgroup (localGroup G v) := g • Q
example [IsGlobalFunctionField k F] (Q : ParabolicSubgroup (localGroup G v)) :
    LocallyCompactSpace (Q.unipotentPoints v.Completion) := inferInstance

end Local

end Functoriality
