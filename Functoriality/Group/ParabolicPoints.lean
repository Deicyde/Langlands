/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Points of parabolic subgroups

Let `P` be a parabolic subgroup of an affine algebraic group `G` over a field `F`, with the group `N` and the Levi
quotient `M` as in `Functoriality.Group.Parabolic`. This file is about the points of these groups in an `F`-algebra `A`,
for example in `F`, in a completion of `F` or in the adeles.

* `P.points A`, `P.unipotentPoints A` and `P.leviPoints A` are the subgroups `P(A)`, `N(A)` and `M(A)` of `G(A)`.
* `P.toLevi A : P(A) → M(A)` is the projection. It is the identity on `M(A)`, and its kernel is `N(A)`.
* `P.groupExtension A` is the exact sequence `1 → N(A) → P(A) → M(A) → 1`, and `P.splitting A` is its splitting by the
  inclusion `M(A) → P(A)`. The sequence is exact for every `A`, since the splitting makes `P(A) → M(A)` surjective.

## Topology

If `A` is a topological ring, then `G(A)` is a topological group.

* The three subgroups are closed if the points of `A` are closed (`isClosed_points` and so on). So they are locally
  compact if `A` is a locally compact Hausdorff ring.
* The projection `P(A) → M(A)` is continuous and open (`isOpenQuotientMap_toLevi`), and the multiplication
  `N(A) × M(A) → P(A)` is a homeomorphism (`decomposition`).
* `P.extension A` is the exact sequence as an extension of topological groups.

## The points of `P`, `N` and `M` as algebraic groups

The algebraic groups `P.group`, `P.unipotent` and `P.levi` have their own groups of points. The isomorphisms of
topological groups `pointsEquiv`, `unipotentPointsEquiv` and `leviPointsEquiv` identify them with the subgroups `P(A)`,
`N(A)` and `M(A)` of `G(A)`. The exact sequence for the points of the three algebraic groups is
`exact_mapDomain_projection`.

`P.toLeviGroup A` is the projection from `P(A)` to the points of the algebraic group `M`, and `P.ofLeviGroup A` is its
section, the embedding of the points of `M`. These are the maps to use when an object on the group `M`, such as an
automorphic form or a representation, is inflated to `P(A)`, or an object on `P(A)` is restricted to `M`. Both are
continuous homomorphisms, as the functors for smooth representations in TauCeti need them:
`TauCeti.SmoothRep.parabolicInd` for the subgroup `P(A)` of `G(A)` and the projection `P.toLeviGroup A`, and
`TauCeti.SmoothRep.jacquetFunctor` for the normal subgroup `N(A)` of `P(A)` and the embedding `P.ofLeviGroup A`.

## Compatibilities

* A homomorphism `A → B` of `F`-algebras induces `mapPoints`, `mapUnipotentPoints` and `mapLeviPoints`, which are
  continuous if `A → B` is, and compatible with the projections (`toLevi_mapPoints`, `toLeviGroup_mapPoints`) and with
  the embeddings of the points of `M` (`ofLeviGroup_mapValue`).
* The projection `P → M` depends only on the subgroups `P` and `N`, up to an isomorphism of `M` (`leviIso`,
  `mapDomain_leviIso_toLeviGroup`).
* The last section describes the points for `P = G`, for the opposite parabolic subgroup and for conjugates.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed., Cambridge University Press, 2015, §2.1.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapter 13.
-/

@[expose] public section

open TauCeti CategoryTheory Topology WithConv
open TauCeti.FiniteTypeCommHopfAlgCat (toBialgHom)
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
variable {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

/-- The homomorphism `G(A) → G(B)` in coordinates. -/
private theorem mapValue_ofConv_apply (φ : A →ₐ[F] B) (x : Points G A) (h : G.obj) :
    (AlgHom.mapValue φ x).ofConv h = φ (x.ofConv h) := by
  simp [AlgHom.mapValue_apply]

/-! ### Points of a closed subgroup -/

namespace Points

variable (I : HopfIdeal F G.obj)

/-- The group of points of the closed subgroup of `G` with Hopf ideal `I` is the subgroup `S` of `G(A)` that consists of
the points at which all functions in `I` vanish. -/
noncomputable def closedSubgroupMulEquiv (S : Subgroup (Points G A)) (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0) :
    Points (FiniteTypeCommHopfAlgCat.quotient G I) A ≃* S :=
  CommHopfAlgCat.quotientPointsMulEquivOfMemIff G.obj I (A := CommAlgCat.of F A) (MulEquiv.refl _) S fun x ↦
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj I (CommAlgCat.of F A) x).trans (hS x).symm

/-- The isomorphism `closedSubgroupMulEquiv` is the homomorphism `quotientPointsHom` of TauCeti. -/
private theorem coe_closedSubgroupMulEquiv_eq_quotientPointsHom (S : Subgroup (Points G A))
    (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0) (x : Points (FiniteTypeCommHopfAlgCat.quotient G I) A) :
    (closedSubgroupMulEquiv I S hS x : Points G A) =
      CommHopfAlgCat.quotientPointsHom G.obj I (CommAlgCat.of F A) x :=
  CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff ..

/-- The isomorphism `closedSubgroupMulEquiv` in coordinates: a function on `G` is evaluated at a point of the closed
subgroup by restricting it. -/
@[simp]
theorem closedSubgroupMulEquiv_ofConv_apply (S : Subgroup (Points G A))
    (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0) (x : Points (FiniteTypeCommHopfAlgCat.quotient G I) A) (h : G.obj) :
    (closedSubgroupMulEquiv I S hS x : Points G A).ofConv h =
      x.ofConv ((CommHopfAlgCat.mkQuotient G.obj I).hom h) := by
  rw [coe_closedSubgroupMulEquiv_eq_quotientPointsHom]
  exact CommHopfAlgCat.quotientPointsHom_apply_apply G.obj I (CommAlgCat.of F A) x h

/-- The isomorphism `closedSubgroupMulEquiv` is the map on points of the closed immersion. -/
theorem coe_closedSubgroupMulEquiv_apply (S : Subgroup (Points G A)) (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0)
    (x : Points (FiniteTypeCommHopfAlgCat.quotient G I) A) : (closedSubgroupMulEquiv I S hS x : Points G A) =
      BialgHom.mapDomain (toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G I)) x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [closedSubgroupMulEquiv_ofConv_apply, BialgHom.mapDomain_apply_apply]
  rfl

/-- The isomorphisms `closedSubgroupMulEquiv` are natural in the algebra. -/
theorem coe_closedSubgroupMulEquiv_mapValue (φ : A →ₐ[F] B) {S : Subgroup (Points G A)} {T : Subgroup (Points G B)}
    (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0) (hT : ∀ x, x ∈ T ↔ ∀ h ∈ I, x.ofConv h = 0)
    (x : Points (FiniteTypeCommHopfAlgCat.quotient G I) A) :
    (closedSubgroupMulEquiv I T hT (AlgHom.mapValue φ x) : Points G B) =
      AlgHom.mapValue φ (closedSubgroupMulEquiv I S hS x : Points G A) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [closedSubgroupMulEquiv_ofConv_apply, mapValue_ofConv_apply, mapValue_ofConv_apply,
    closedSubgroupMulEquiv_ofConv_apply]

/-- The isomorphisms `closedSubgroupMulEquiv` respect inclusions between closed subgroups. -/
theorem coe_closedSubgroupMulEquiv_quotientMapOfLe {I J : HopfIdeal F G.obj} (hIJ : I ≤ J)
    {S T : Subgroup (Points G A)} (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0)
    (hT : ∀ x, x ∈ T ↔ ∀ h ∈ J, x.ofConv h = 0) (x : Points (FiniteTypeCommHopfAlgCat.quotient G J) A) :
    (closedSubgroupMulEquiv I S hS
      (BialgHom.mapDomain (toBialgHom (FiniteTypeCommHopfAlgCat.quotientMapOfLe G hIJ)) x) : Points G A) =
      closedSubgroupMulEquiv J T hT x := by
  rw [coe_closedSubgroupMulEquiv_apply, coe_closedSubgroupMulEquiv_apply,
    ← FiniteTypeCommHopfAlgCat.mkQuotient_comp_quotientMapOfLe G hIJ, FiniteTypeCommHopfAlgCat.toBialgHom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The isomorphism `closedSubgroupMulEquiv` is an isomorphism of topological groups. -/
noncomputable def closedSubgroupEquiv [TopologicalSpace A] (S : Subgroup (Points G A))
    (hS : ∀ x, x ∈ S ↔ ∀ h ∈ I, x.ofConv h = 0) : Points (FiniteTypeCommHopfAlgCat.quotient G I) A ≃ₜ* S where
  toMulEquiv := closedSubgroupMulEquiv I S hS
  continuous_toFun := by
    exact continuous_induced_rng.2 ((PointTopology.isEmbedding_quotientPointsHom A G.obj I).continuous.congr fun x ↦
      (coe_closedSubgroupMulEquiv_eq_quotientPointsHom I S hS x).symm)
  continuous_invFun := by
    refine (PointTopology.isEmbedding_quotientPointsHom A G.obj I).continuous_iff.2 ?_
    refine continuous_subtypeVal.congr fun x ↦ ?_
    exact (congrArg Subtype.val ((closedSubgroupMulEquiv I S hS).apply_symm_apply x)).symm.trans
      (coe_closedSubgroupMulEquiv_eq_quotientPointsHom I S hS _)

end Points

namespace ParabolicSubgroup

variable (P Q : ParabolicSubgroup G)

/-! ### The groups `P(A)`, `N(A)` and `M(A)` -/

section Points

variable (A) in
/-- The group `P(A)` as a subgroup of `G(A)`. -/
noncomputable abbrev points : Subgroup (Points G A) := Cocharacter.parabolic A P.cocharacter

variable (A) in
/-- The group `N(A)` as a subgroup of `G(A)`. -/
noncomputable abbrev unipotentPoints : Subgroup (Points G A) := Cocharacter.unipotent A P.cocharacter

variable (A) in
/-- The group `M(A)` as a subgroup of `G(A)`. -/
noncomputable abbrev leviPoints : Subgroup (Points G A) := Cocharacter.levi A P.cocharacter

/-- The elements of `P(A)` are the points at which all functions in the Hopf ideal of `P` vanish. -/
theorem mem_points_iff {x : Points G A} : x ∈ P.points A ↔ ∀ h ∈ P.ideal, x.ofConv h = 0 := by
  rw [points, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj P.ideal (CommAlgCat.of F A) x

/-- The elements of `N(A)` are the points at which all functions in the Hopf ideal of `N` vanish. -/
theorem mem_unipotentPoints_iff {x : Points G A} :
    x ∈ P.unipotentPoints A ↔ ∀ h ∈ P.unipotentIdeal, x.ofConv h = 0 := by
  rw [unipotentPoints, ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj P.unipotentIdeal (CommAlgCat.of F A) x

/-- The elements of `M(A)` are the points at which all functions in the Hopf ideal of `M` vanish. -/
theorem mem_leviPoints_iff {x : Points G A} : x ∈ P.leviPoints A ↔ ∀ h ∈ P.leviIdeal, x.ofConv h = 0 := by
  rw [leviPoints, ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal P.cocharacter (CommAlgCat.of F A)]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj P.leviIdeal (CommAlgCat.of F A) x

variable (A) in
/-- `N(A) ⊆ P(A)`. -/
theorem unipotentPoints_le_points : P.unipotentPoints A ≤ P.points A :=
  Cocharacter.unipotent_le_parabolic

variable (A) in
/-- `M(A) ⊆ P(A)`. -/
theorem leviPoints_le_points : P.leviPoints A ≤ P.points A :=
  Cocharacter.levi_le_parabolic

/-- Conjugation by an element of `P(A)` maps `N(A)` to itself. -/
theorem conj_mem_unipotentPoints {p n : Points G A} (hp : p ∈ P.points A) (hn : n ∈ P.unipotentPoints A) :
    p * n * p⁻¹ ∈ P.unipotentPoints A :=
  Cocharacter.conj_mem_unipotent hp hn

-- Like the instances for local compactness below, this one is stated for a cocharacter `l`, not for `P`.
/-- `N(A)` is a normal subgroup of `P(A)`. -/
instance normal_unipotentPoints {H : Type} [CommRing H] [HopfAlgebra F H] (l : H →ₐc[F] LaurentPolynomial F) :
    ((Cocharacter.unipotent A l).subgroupOf (Cocharacter.parabolic A l)).Normal :=
  (Subgroup.normal_subgroupOf_iff Cocharacter.unipotent_le_parabolic).2 fun _ _ hn hp ↦
    Cocharacter.conj_mem_unipotent hp hn

/-- `P` is contained in `Q` exactly when this holds for the points in all `F`-algebras. -/
theorem le_iff_points_le {P Q : ParabolicSubgroup G} :
    P ≤ Q ↔ ∀ (A : Type) [CommRing A] [Algebra F A], P.points A ≤ Q.points A := by
  refine ⟨fun h A _ _ x hx ↦ Q.mem_points_iff.2 fun y hy ↦ P.mem_points_iff.1 hx y (h hy), fun h ↦ ?_⟩
  refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).2 fun A ↦ ?_
  have := h A
  rwa [points, points, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at this

/-- `P` and `Q` are the same subgroup of `G` exactly when they have the same points in all `F`-algebras. -/
theorem ideal_eq_iff_points_eq {P Q : ParabolicSubgroup G} :
    P.ideal = Q.ideal ↔ ∀ (A : Type) [CommRing A] [Algebra F A], P.points A = Q.points A :=
  ⟨fun h A _ _ ↦ (le_iff_points_le.1 (le_def.2 h.ge) A).antisymm (le_iff_points_le.1 (le_def.2 h.le) A),
    fun h ↦ (le_def.1 (le_iff_points_le.2 fun A _ _ ↦ (h A).ge)).antisymm
      (le_def.1 (le_iff_points_le.2 fun A _ _ ↦ (h A).le))⟩

/-! ### The projection `P(A) → M(A)` -/

variable (A) in
/-- The projection `P(A) → M(A)`, `p ↦ lim λ(t) p λ(t)⁻¹`. -/
noncomputable def toLevi : P.points A →* P.leviPoints A := Cocharacter.limitToLevi A P.cocharacter

/-- The projection `P(A) → M(A)` in coordinates: the constant coefficient of the function `t ↦ h(λ(t) p λ(t)⁻¹)`. -/
theorem toLevi_ofConv_apply (p : P.points A) (h : G.obj) : (P.toLevi A p : Points G A).ofConv h =
    (p : Points G A).ofConv ((Cocharacter.conjugationAlgHom P.cocharacter h).coeff 0) := by
  rw [toLevi, Cocharacter.coe_limitToLevi_apply, Cocharacter.limit_apply_eq_coeff_conjugate,
    Cocharacter.coeff_conjugate]

/-- The projection `P(A) → M(A)` is the identity on `M(A)`. -/
@[simp]
theorem toLevi_of_mem {m : Points G A} (hm : m ∈ P.leviPoints A) :
    P.toLevi A ⟨m, P.leviPoints_le_points A hm⟩ = ⟨m, hm⟩ :=
  Subtype.ext <| (Cocharacter.coe_limitToLevi_apply ..).trans (Cocharacter.limit_of_mem_levi hm)

/-- The kernel of the projection `P(A) → M(A)` is `N(A)`. -/
theorem toLevi_eq_one_iff {p : P.points A} : P.toLevi A p = 1 ↔ (p : Points G A) ∈ P.unipotentPoints A := by
  rw [Cocharacter.mem_unipotent_iff, ← Subtype.coe_inj, toLevi, Cocharacter.coe_limitToLevi_apply]
  exact ⟨fun h ↦ ⟨p.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The kernel of the projection `P(A) → M(A)` is `N(A)`. -/
theorem ker_toLevi : (P.toLevi A).ker = (P.unipotentPoints A).subgroupOf (P.points A) :=
  Subgroup.ext fun _ ↦ P.toLevi_eq_one_iff

variable (A) in
/-- The sequence `N(A) → P(A) → M(A)` is exact in the middle. -/
theorem range_inclusion_unipotentPoints :
    (Subgroup.inclusion (P.unipotentPoints_le_points A)).range = (P.toLevi A).ker :=
  (Subgroup.inclusion_range _).trans P.ker_toLevi.symm

/-- The projection `P(A) → M(A)` sends a product `n m` with `n ∈ N(A)` and `m ∈ M(A)` to `m`. -/
theorem toLevi_mk_mul {n m : Points G A} (hn : n ∈ P.unipotentPoints A) (hm : m ∈ P.leviPoints A) :
    P.toLevi A ⟨n * m, mul_mem (P.unipotentPoints_le_points A hn) (P.leviPoints_le_points A hm)⟩ = ⟨m, hm⟩ := by
  have h := map_mul (P.toLevi A) ⟨n, P.unipotentPoints_le_points A hn⟩ ⟨m, P.leviPoints_le_points A hm⟩
  have hn' : P.toLevi A ⟨n, P.unipotentPoints_le_points A hn⟩ = 1 := P.toLevi_eq_one_iff.2 hn
  rwa [hn', one_mul, P.toLevi_of_mem hm] at h

/-- Two elements of `P(A)` have the same projection to `M(A)` exactly when they differ by an element of `N(A)`. -/
theorem toLevi_eq_toLevi_iff {p q : P.points A} :
    P.toLevi A p = P.toLevi A q ↔ (p : Points G A) * (q : Points G A)⁻¹ ∈ P.unipotentPoints A := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, toLevi_eq_one_iff]
  rfl

/-- An element `p` of `P(A)` differs from its projection to `M(A)` by an element of `N(A)`. -/
theorem mul_inv_toLevi_mem (p : P.points A) :
    (p : Points G A) * (P.toLevi A p : Points G A)⁻¹ ∈ P.unipotentPoints A := by
  rw [toLevi, Cocharacter.coe_limitToLevi_apply]
  exact Cocharacter.mul_limit_inv_mem_unipotent p.2

variable (A) in
/-- The projection `P(A) → M(A)` is surjective. -/
theorem toLevi_surjective : Function.Surjective (P.toLevi A) :=
  fun m ↦ ⟨⟨m, P.leviPoints_le_points A m.2⟩, P.toLevi_of_mem m.2⟩

variable (A) in
/-- The exact sequence `1 → N(A) → P(A) → M(A) → 1`. -/
noncomputable def groupExtension : GroupExtension (P.unipotentPoints A) (P.points A) (P.leviPoints A) :=
  Cocharacter.leviGroupExtension A P.cocharacter

/-- The first map of the exact sequence is the inclusion of `N(A)`. -/
@[simp]
theorem coe_groupExtension_inl_apply (n : P.unipotentPoints A) :
    ((P.groupExtension A).inl n : Points G A) = n :=
  (congrArg Subtype.val (Cocharacter.leviGroupExtension_inl_apply A P.cocharacter n)).trans
    (Cocharacter.coe_unipotentToParabolic_apply A P.cocharacter n)

/-- The second map of the exact sequence is the projection to `M(A)`. -/
@[simp]
theorem groupExtension_rightHom_apply (p : P.points A) : (P.groupExtension A).rightHom p = P.toLevi A p :=
  Cocharacter.leviGroupExtension_rightHom_apply A P.cocharacter p

variable (A) in
/-- The inclusion `M(A) → P(A)` splits the exact sequence `1 → N(A) → P(A) → M(A) → 1`. -/
noncomputable def splitting : (P.groupExtension A).Splitting :=
  Cocharacter.leviGroupExtensionSplitting A P.cocharacter

/-- The splitting of the exact sequence is the inclusion of `M(A)`. -/
@[simp]
theorem coe_splitting_apply (m : P.leviPoints A) : (P.splitting A m : Points G A) = m :=
  (congrArg Subtype.val (Cocharacter.leviGroupExtensionSplitting_apply A P.cocharacter m)).trans
    (Cocharacter.coe_leviToParabolic_apply A P.cocharacter m)

/-! ### Topology -/

section Topology

variable [TopologicalSpace A]

variable (A) in
/-- `P(A)` is closed in `G(A)`. -/
theorem isClosed_points [T1Space A] : IsClosed (P.points A : Set (Points G A)) := by
  rw [points, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact PointTopology.isClosed_quotientPointsSubgroup A G.obj P.ideal

variable (A) in
/-- `N(A)` is closed in `G(A)`. -/
theorem isClosed_unipotentPoints [T1Space A] : IsClosed (P.unipotentPoints A : Set (Points G A)) := by
  rw [unipotentPoints, ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact PointTopology.isClosed_quotientPointsSubgroup A G.obj P.unipotentIdeal

variable (A) in
/-- `M(A)` is closed in `G(A)`. -/
theorem isClosed_leviPoints [T1Space A] : IsClosed (P.leviPoints A : Set (Points G A)) := by
  rw [leviPoints, ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal P.cocharacter (CommAlgCat.of F A)]
  exact PointTopology.isClosed_quotientPointsSubgroup A G.obj P.leviIdeal

variable (A) in
/-- The inclusion `N(A) → P(A)` is a closed embedding. -/
theorem isClosedEmbedding_inclusion_unipotentPoints [T1Space A] :
    IsClosedEmbedding (Subgroup.inclusion (P.unipotentPoints_le_points A)) :=
  (P.isClosed_points A).isClosedEmbedding_subtypeVal.of_comp_iff.1
    (P.isClosed_unipotentPoints A).isClosedEmbedding_subtypeVal

section LocallyCompact

/-! The next instances are stated for a cocharacter `l` of the group with an arbitrary Hopf algebra `H`, not for
`P.points A`. In this form they are found for every `G`, also for the Levi quotients `P.levi` and for base changes. -/

variable {H : Type} [CommRing H] [HopfAlgebra F H] [Algebra.FiniteType F H] (l : H →ₐc[F] LaurentPolynomial F)
  [IsTopologicalRing A] [T1Space A] [LocallyCompactSpace A]

/-- For a locally compact Hausdorff ring `A` the group `P(A)` is locally compact. -/
instance locallyCompactSpace_points : LocallyCompactSpace (Cocharacter.parabolic A l) :=
  let P : ParabolicSubgroup (FiniteTypeCommHopfAlgCat.of F H) := ⟨l⟩
  (P.isClosed_points A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- For a locally compact Hausdorff ring `A` the group `N(A)` is locally compact. -/
instance locallyCompactSpace_unipotentPoints : LocallyCompactSpace (Cocharacter.unipotent A l) :=
  let P : ParabolicSubgroup (FiniteTypeCommHopfAlgCat.of F H) := ⟨l⟩
  (P.isClosed_unipotentPoints A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- For a locally compact Hausdorff ring `A` the group `M(A)` is locally compact. -/
instance locallyCompactSpace_leviPoints : LocallyCompactSpace (Cocharacter.levi A l) :=
  let P : ParabolicSubgroup (FiniteTypeCommHopfAlgCat.of F H) := ⟨l⟩
  (P.isClosed_leviPoints A).isClosedEmbedding_subtypeVal.locallyCompactSpace

end LocallyCompact

variable (A) in
/-- The projection `P(A) → M(A)` is continuous. -/
theorem continuous_toLevi : Continuous (P.toLevi A) := by
  refine continuous_induced_rng.2 (PointTopology.continuous_withConv_iff.2 fun h ↦ ?_)
  exact ((PointTopology.continuous_eval_ofConv _).comp continuous_subtypeVal).congr fun p ↦
    (P.toLevi_ofConv_apply p h).symm

variable (A) in
/-- The splitting `M(A) → P(A)` is continuous. -/
theorem continuous_splitting : Continuous (P.splitting A) := by
  refine continuous_induced_rng.2 ?_
  convert continuous_subtypeVal (p := fun x ↦ x ∈ P.leviPoints A) using 1
  exact funext P.coe_splitting_apply

variable [IsTopologicalRing A]

variable (A) in
/-- The Levi decomposition `N(A) × M(A) ≃ P(A)`, `(n, m) ↦ n m`, as a homeomorphism. -/
noncomputable def decomposition : P.unipotentPoints A × P.leviPoints A ≃ₜ P.points A where
  toFun x := ⟨x.1 * x.2, mul_mem (P.unipotentPoints_le_points A x.1.2) (P.leviPoints_le_points A x.2.2)⟩
  invFun p := (⟨p * (P.toLevi A p : Points G A)⁻¹, P.mul_inv_toLevi_mem p⟩, P.toLevi A p)
  left_inv x := by
    have h := P.toLevi_mk_mul x.1.2 x.2.2
    exact Prod.ext (Subtype.ext (by simp [h])) h
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have := P.continuous_toLevi A
    fun_prop

/-- The Levi decomposition is the multiplication `N(A) × M(A) → P(A)`. -/
@[simp]
theorem coe_decomposition_apply (x : P.unipotentPoints A × P.leviPoints A) :
    (P.decomposition A x : Points G A) = x.1 * x.2 :=
  rfl

/-- The component in `M(A)` of the Levi decomposition is the projection. -/
@[simp]
theorem decomposition_symm_apply_snd (p : P.points A) : ((P.decomposition A).symm p).2 = P.toLevi A p :=
  rfl

/-- The component in `N(A)` of the Levi decomposition. -/
@[simp]
theorem coe_decomposition_symm_apply_fst (p : P.points A) :
    (((P.decomposition A).symm p).1 : Points G A) = p * (P.toLevi A p : Points G A)⁻¹ :=
  rfl

variable (A) in
/-- The projection `P(A) → M(A)` is an open quotient map. -/
theorem isOpenQuotientMap_toLevi : IsOpenQuotientMap (P.toLevi A) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (continuous_inclusion (P.leviPoints_le_points A)) (P.continuous_toLevi A) fun m ↦ P.toLevi_of_mem m.2

variable (A) in
/-- **The exact sequence `1 → N(A) → P(A) → M(A) → 1` of topological groups.** -/
noncomputable def extension : TopologicalExtension (P.unipotentPoints A) (P.points A) (P.leviPoints A) where
  toGroupExtension := P.groupExtension A
  isEmbedding_inl := by
    refine IsEmbedding.subtypeVal.of_comp_iff.1 ?_
    convert IsEmbedding.subtypeVal (p := fun x ↦ x ∈ P.unipotentPoints A) using 1
    exact funext P.coe_groupExtension_inl_apply
  isQuotientMap_rightHom := by
    convert (P.isOpenQuotientMap_toLevi A).isQuotientMap using 1
    exact funext P.groupExtension_rightHom_apply

end Topology

/-! ### The points of the algebraic groups `P`, `N` and `M` -/

section Dictionary

variable (A) in
/-- `P(A)` is the group of points of the algebraic group `P`. -/
noncomputable def pointsMulEquiv : Points P.group A ≃* P.points A :=
  Points.closedSubgroupMulEquiv P.ideal (P.points A) fun _ ↦ P.mem_points_iff

variable (A) in
/-- `N(A)` is the group of points of the algebraic group `N`. -/
noncomputable def unipotentPointsMulEquiv : Points P.unipotent A ≃* P.unipotentPoints A :=
  Points.closedSubgroupMulEquiv P.unipotentIdeal (P.unipotentPoints A) fun _ ↦ P.mem_unipotentPoints_iff

variable (A) in
/-- `M(A)` is the group of points of the algebraic group `M`. -/
noncomputable def leviPointsMulEquiv : Points P.levi A ≃* P.leviPoints A :=
  Points.closedSubgroupMulEquiv P.leviIdeal (P.leviPoints A) fun _ ↦ P.mem_leviPoints_iff

/-- The isomorphism between the points of `P` and `P(A)` is the closed immersion `P → G` on points. -/
theorem coe_pointsMulEquiv_apply (x : Points P.group A) :
    (P.pointsMulEquiv A x : Points G A) = BialgHom.mapDomain (toBialgHom P.inclusion) x :=
  Points.coe_closedSubgroupMulEquiv_apply ..

/-- The isomorphisms with the groups of points respect the inclusion `N → P`. -/
theorem coe_pointsMulEquiv_unipotentInclusion (x : Points P.unipotent A) :
    (P.pointsMulEquiv A (BialgHom.mapDomain (toBialgHom P.unipotentInclusion) x) : Points G A) =
      P.unipotentPointsMulEquiv A x :=
  Points.coe_closedSubgroupMulEquiv_quotientMapOfLe ..

/-- The isomorphisms with the groups of points respect the inclusion `M → P`. -/
theorem coe_pointsMulEquiv_leviInclusion (x : Points P.levi A) :
    (P.pointsMulEquiv A (BialgHom.mapDomain (toBialgHom P.leviInclusion) x) : Points G A) =
      P.leviPointsMulEquiv A x :=
  Points.coe_closedSubgroupMulEquiv_quotientMapOfLe ..

/-- The isomorphisms with the groups of points respect the projection `P → M`. -/
theorem leviPointsMulEquiv_projection (x : Points P.group A) :
    P.leviPointsMulEquiv A (BialgHom.mapDomain (toBialgHom P.projection) x) = P.toLevi A (P.pointsMulEquiv A x) := by
  refine Subtype.ext (WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_))
  rw [toLevi_ofConv_apply, leviPointsMulEquiv, pointsMulEquiv, Points.closedSubgroupMulEquiv_ofConv_apply,
    Points.closedSubgroupMulEquiv_ofConv_apply, BialgHom.mapDomain_apply_apply]
  exact congrArg x.ofConv (P.cocharacter.parabolicLimitToLeviCoordinateMap_mk h)

variable (A) in
/-- The projection from `P(A)` onto the group of points of the algebraic group `M`. -/
noncomputable def toLeviGroup : P.points A →* Points P.levi A :=
  (P.leviPointsMulEquiv A).symm.toMonoidHom.comp (P.toLevi A)

/-- The projections `toLeviGroup` and `toLevi` agree. -/
@[simp]
theorem leviPointsMulEquiv_toLeviGroup (p : P.points A) :
    P.leviPointsMulEquiv A (P.toLeviGroup A p) = P.toLevi A p :=
  (P.leviPointsMulEquiv A).apply_symm_apply _

/-- On the points of the algebraic groups, `toLeviGroup` is the projection `P → M`. -/
theorem toLeviGroup_pointsMulEquiv (x : Points P.group A) :
    P.toLeviGroup A (P.pointsMulEquiv A x) = BialgHom.mapDomain (toBialgHom P.projection) x :=
  (P.leviPointsMulEquiv A).symm_apply_eq.2 (P.leviPointsMulEquiv_projection x).symm

/-- The kernel of `toLeviGroup` is `N(A)`. -/
theorem toLeviGroup_eq_one_iff {p : P.points A} :
    P.toLeviGroup A p = 1 ↔ (p : Points G A) ∈ P.unipotentPoints A :=
  (map_eq_one_iff _ (P.leviPointsMulEquiv A).symm.injective).trans P.toLevi_eq_one_iff

variable (A) in
/-- The projection from `P(A)` onto the group of points of the algebraic group `M` is surjective. -/
theorem toLeviGroup_surjective : Function.Surjective (P.toLeviGroup A) :=
  (P.leviPointsMulEquiv A).symm.surjective.comp (P.toLevi_surjective A)

variable (A) in
/-- The embedding of the group of points of the algebraic group `M` into `P(A)`. -/
noncomputable def ofLeviGroup : Points P.levi A →* P.points A :=
  (Subgroup.inclusion (P.leviPoints_le_points A)).comp (P.leviPointsMulEquiv A).toMonoidHom

/-- As a map to `G(A)`, the embedding `ofLeviGroup` is the isomorphism `leviPointsMulEquiv` with the subgroup `M(A)`. -/
@[simp]
theorem coe_ofLeviGroup_apply (m : Points P.levi A) : (P.ofLeviGroup A m : Points G A) = P.leviPointsMulEquiv A m :=
  rfl

/-- The embedding `ofLeviGroup` is a section of the projection `toLeviGroup`. -/
@[simp]
theorem toLeviGroup_ofLeviGroup (m : Points P.levi A) : P.toLeviGroup A (P.ofLeviGroup A m) = m :=
  (P.leviPointsMulEquiv A).symm_apply_eq.2 (P.toLevi_of_mem (P.leviPointsMulEquiv A m).2)

variable (A) in
/-- **The exact sequence `1 → N(A) → P(A) → M(A) → 1` for the points of the algebraic groups `N`, `P` and `M`.** The
maps are those of the closed immersion `N → P` and of the projection `P → M`. -/
theorem exact_mapDomain_projection :
    Function.Injective (BialgHom.mapDomain (A := A) (toBialgHom P.unipotentInclusion)) ∧
      (BialgHom.mapDomain (A := A) (toBialgHom P.unipotentInclusion)).range =
        (BialgHom.mapDomain (A := A) (toBialgHom P.projection)).ker ∧
      Function.Surjective (BialgHom.mapDomain (A := A) (toBialgHom P.projection)) := by
  refine ⟨fun x y h ↦ ?_, Subgroup.ext fun x ↦ ?_, fun m ↦ ?_⟩
  · refine (P.unipotentPointsMulEquiv A).injective (Subtype.ext ?_)
    rw [← coe_pointsMulEquiv_unipotentInclusion, ← coe_pointsMulEquiv_unipotentInclusion, h]
  · rw [MonoidHom.mem_ker, ← toLeviGroup_pointsMulEquiv, toLeviGroup_eq_one_iff]
    refine ⟨?_, fun hx ↦ ⟨(P.unipotentPointsMulEquiv A).symm ⟨_, hx⟩, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      rw [coe_pointsMulEquiv_unipotentInclusion]
      exact Subtype.prop _
    · refine (P.pointsMulEquiv A).injective (Subtype.ext ?_)
      rw [coe_pointsMulEquiv_unipotentInclusion, MulEquiv.apply_symm_apply]
  · obtain ⟨p, hp⟩ := P.toLevi_surjective A (P.leviPointsMulEquiv A m)
    refine ⟨(P.pointsMulEquiv A).symm p, (P.leviPointsMulEquiv A).injective ?_⟩
    rw [leviPointsMulEquiv_projection, MulEquiv.apply_symm_apply, hp]

section Topology

variable [TopologicalSpace A]

variable (A) in
/-- `P(A)` is the topological group of points of the algebraic group `P`. -/
noncomputable def pointsEquiv : Points P.group A ≃ₜ* P.points A :=
  Points.closedSubgroupEquiv P.ideal (P.points A) fun _ ↦ P.mem_points_iff

variable (A) in
/-- `N(A)` is the topological group of points of the algebraic group `N`. -/
noncomputable def unipotentPointsEquiv : Points P.unipotent A ≃ₜ* P.unipotentPoints A :=
  Points.closedSubgroupEquiv P.unipotentIdeal (P.unipotentPoints A) fun _ ↦ P.mem_unipotentPoints_iff

variable (A) in
/-- `M(A)` is the topological group of points of the algebraic group `M`. -/
noncomputable def leviPointsEquiv : Points P.levi A ≃ₜ* P.leviPoints A :=
  Points.closedSubgroupEquiv P.leviIdeal (P.leviPoints A) fun _ ↦ P.mem_leviPoints_iff

/-- The isomorphism of topological groups `pointsEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem coe_pointsEquiv : ⇑(P.pointsEquiv A) = P.pointsMulEquiv A :=
  rfl

/-- The isomorphism of topological groups `unipotentPointsEquiv` is `unipotentPointsMulEquiv`. -/
@[simp]
theorem coe_unipotentPointsEquiv : ⇑(P.unipotentPointsEquiv A) = P.unipotentPointsMulEquiv A :=
  rfl

/-- The isomorphism of topological groups `leviPointsEquiv` is `leviPointsMulEquiv`. -/
@[simp]
theorem coe_leviPointsEquiv : ⇑(P.leviPointsEquiv A) = P.leviPointsMulEquiv A :=
  rfl

variable (A) in
/-- The projection from `P(A)` onto the group of points of the algebraic group `M` is continuous. -/
theorem continuous_toLeviGroup : Continuous (P.toLeviGroup A) :=
  (P.leviPointsEquiv A).symm.continuous.comp (P.continuous_toLevi A)

variable (A) in
/-- The embedding of the group of points of the algebraic group `M` into `P(A)` is continuous. -/
theorem continuous_ofLeviGroup : Continuous (P.ofLeviGroup A) :=
  (continuous_inclusion (P.leviPoints_le_points A)).comp (P.leviPointsEquiv A).continuous

variable (A) in
/-- The projection from `P(A)` onto the group of points of the algebraic group `M` is an open quotient map. -/
theorem isOpenQuotientMap_toLeviGroup [IsTopologicalRing A] : IsOpenQuotientMap (P.toLeviGroup A) :=
  (P.leviPointsEquiv A).symm.toHomeomorph.isOpenQuotientMap.comp (P.isOpenQuotientMap_toLevi A)

end Topology

end Dictionary

/-! ### Naturality in the algebra -/

section Naturality

variable (φ : A →ₐ[F] B)

/-- The homomorphism `P(A) → P(B)` of a homomorphism `A → B` of `F`-algebras. -/
noncomputable def mapPoints : P.points A →* P.points B :=
  ((AlgHom.mapValue φ).comp (P.points A).subtype).codRestrict (P.points B) fun p ↦
    Cocharacter.parabolic_le_comap φ p.2

/-- The homomorphism `N(A) → N(B)` of a homomorphism `A → B` of `F`-algebras. -/
noncomputable def mapUnipotentPoints : P.unipotentPoints A →* P.unipotentPoints B :=
  ((AlgHom.mapValue φ).comp (P.unipotentPoints A).subtype).codRestrict (P.unipotentPoints B) fun n ↦
    Cocharacter.unipotent_le_comap φ n.2

/-- The homomorphism `M(A) → M(B)` of a homomorphism `A → B` of `F`-algebras. -/
noncomputable def mapLeviPoints : P.leviPoints A →* P.leviPoints B :=
  ((AlgHom.mapValue φ).comp (P.leviPoints A).subtype).codRestrict (P.leviPoints B) fun m ↦
    Cocharacter.levi_le_comap φ m.2

/-- The homomorphism `P(A) → P(B)` is the restriction of `G(A) → G(B)`. -/
@[simp]
theorem coe_mapPoints_apply (p : P.points A) : (P.mapPoints φ p : Points G B) = AlgHom.mapValue φ (p : Points G A) :=
  rfl

/-- The homomorphism `N(A) → N(B)` is the restriction of `G(A) → G(B)`. -/
@[simp]
theorem coe_mapUnipotentPoints_apply (n : P.unipotentPoints A) :
    (P.mapUnipotentPoints φ n : Points G B) = AlgHom.mapValue φ (n : Points G A) :=
  rfl

/-- The homomorphism `M(A) → M(B)` is the restriction of `G(A) → G(B)`. -/
@[simp]
theorem coe_mapLeviPoints_apply (m : P.leviPoints A) :
    (P.mapLeviPoints φ m : Points G B) = AlgHom.mapValue φ (m : Points G A) :=
  rfl

/-- The projection `P(A) → M(A)` is natural in `A`. -/
theorem toLevi_mapPoints (p : P.points A) : P.toLevi B (P.mapPoints φ p) = P.mapLeviPoints φ (P.toLevi A p) := by
  refine Subtype.ext ?_
  rw [coe_mapLeviPoints_apply, toLevi, toLevi, Cocharacter.coe_limitToLevi_apply, Cocharacter.coe_limitToLevi_apply,
    Cocharacter.mapValue_limit]
  rfl

/-- The isomorphism of the points of the algebraic group `P` with `P(A)` is natural in `A`. -/
theorem pointsMulEquiv_mapValue (x : Points P.group A) :
    P.pointsMulEquiv B (AlgHom.mapValue φ x) = P.mapPoints φ (P.pointsMulEquiv A x) :=
  Subtype.ext (Points.coe_closedSubgroupMulEquiv_mapValue P.ideal φ (fun _ ↦ P.mem_points_iff) _ x)

/-- The isomorphism of the points of the algebraic group `N` with `N(A)` is natural in `A`. -/
theorem unipotentPointsMulEquiv_mapValue (x : Points P.unipotent A) :
    P.unipotentPointsMulEquiv B (AlgHom.mapValue φ x) = P.mapUnipotentPoints φ (P.unipotentPointsMulEquiv A x) :=
  Subtype.ext (Points.coe_closedSubgroupMulEquiv_mapValue P.unipotentIdeal φ (fun _ ↦ P.mem_unipotentPoints_iff) _ x)

/-- The isomorphism of the points of the algebraic group `M` with `M(A)` is natural in `A`. -/
theorem leviPointsMulEquiv_mapValue (x : Points P.levi A) :
    P.leviPointsMulEquiv B (AlgHom.mapValue φ x) = P.mapLeviPoints φ (P.leviPointsMulEquiv A x) :=
  Subtype.ext (Points.coe_closedSubgroupMulEquiv_mapValue P.leviIdeal φ (fun _ ↦ P.mem_leviPoints_iff) _ x)

/-- The projection from `P(A)` onto the group of points of the algebraic group `M` is natural in `A`. -/
theorem toLeviGroup_mapPoints (p : P.points A) :
    P.toLeviGroup B (P.mapPoints φ p) = AlgHom.mapValue φ (P.toLeviGroup A p) :=
  (P.leviPointsMulEquiv B).injective <| by
    rw [leviPointsMulEquiv_toLeviGroup, leviPointsMulEquiv_mapValue, leviPointsMulEquiv_toLeviGroup, toLevi_mapPoints]

/-- The embedding of the group of points of the algebraic group `M` into `P(A)` is natural in `A`. -/
theorem ofLeviGroup_mapValue (m : Points P.levi A) :
    P.ofLeviGroup B (AlgHom.mapValue φ m) = P.mapPoints φ (P.ofLeviGroup A m) := by
  refine Subtype.ext ?_
  rw [coe_ofLeviGroup_apply, leviPointsMulEquiv_mapValue, coe_mapLeviPoints_apply, coe_mapPoints_apply,
    coe_ofLeviGroup_apply]

variable {φ} in
/-- For a subalgebra `A` of `B` the intersection of `G(A)` with `P(B)` is `P(A)`. -/
theorem mapValue_mem_points_iff (hφ : Function.Injective φ) {x : Points G A} :
    AlgHom.mapValue φ x ∈ P.points B ↔ x ∈ P.points A := by
  simp only [mem_points_iff, mapValue_ofConv_apply, map_eq_zero_iff φ hφ]

variable {φ} in
/-- For a subalgebra `A` of `B` the intersection of `G(A)` with `N(B)` is `N(A)`. -/
theorem mapValue_mem_unipotentPoints_iff (hφ : Function.Injective φ) {x : Points G A} :
    AlgHom.mapValue φ x ∈ P.unipotentPoints B ↔ x ∈ P.unipotentPoints A := by
  simp only [mem_unipotentPoints_iff, mapValue_ofConv_apply, map_eq_zero_iff φ hφ]

variable {φ} in
/-- For a subalgebra `A` of `B` the intersection of `G(A)` with `M(B)` is `M(A)`. -/
theorem mapValue_mem_leviPoints_iff (hφ : Function.Injective φ) {x : Points G A} :
    AlgHom.mapValue φ x ∈ P.leviPoints B ↔ x ∈ P.leviPoints A := by
  simp only [mem_leviPoints_iff, mapValue_ofConv_apply, map_eq_zero_iff φ hφ]

variable [TopologicalSpace A] [TopologicalSpace B]

variable {φ} in
/-- A continuous homomorphism `A → B` induces a continuous homomorphism `P(A) → P(B)`. -/
theorem continuous_mapPoints (hφ : Continuous φ) : Continuous (P.mapPoints φ) :=
  continuous_induced_rng.2 ((AlgHom.continuous_mapValue hφ).comp continuous_subtypeVal)

variable {φ} in
/-- A continuous homomorphism `A → B` induces a continuous homomorphism `N(A) → N(B)`. -/
theorem continuous_mapUnipotentPoints (hφ : Continuous φ) : Continuous (P.mapUnipotentPoints φ) :=
  continuous_induced_rng.2 ((AlgHom.continuous_mapValue hφ).comp continuous_subtypeVal)

variable {φ} in
/-- A continuous homomorphism `A → B` induces a continuous homomorphism `M(A) → M(B)`. -/
theorem continuous_mapLeviPoints (hφ : Continuous φ) : Continuous (P.mapLeviPoints φ) :=
  continuous_induced_rng.2 ((AlgHom.continuous_mapValue hφ).comp continuous_subtypeVal)

end Naturality

/-! ### Independence of the cocharacter -/

section Independence

variable {P Q}

/-- Homomorphisms of algebraic groups are determined by their maps on points. -/
private theorem hom_ext_of_points {H K : FiniteTypeCommHopfAlgCat.{0, 0} F} {f g : H ⟶ K}
    (h : ∀ x : Points K K.obj, BialgHom.mapDomain (toBialgHom f) x = BialgHom.mapDomain (toBialgHom g) x) :
    f = g := by
  refine ObjectProperty.hom_ext _ (CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_))
  simpa [BialgHom.mapDomain_apply_apply] using congrArg (fun y ↦ y.ofConv a) (h (toConv (AlgHom.id F K.obj)))

/-- If `P` contains `M_Q` for a parabolic subgroup `Q`, then `M_Q → P → M_P` is on points the projection `P → M_P`,
restricted to `M_Q`. -/
private theorem leviPointsMulEquiv_projection_comp (h : P.ideal ≤ Q.leviIdeal) (y : Points Q.levi A)
    (hy : (Q.leviPointsMulEquiv A y : Points G A) ∈ P.points A) :
    P.leviPointsMulEquiv A
        (BialgHom.mapDomain (toBialgHom (P.projection ≫ FiniteTypeCommHopfAlgCat.quotientMapOfLe G h)) y) =
      P.toLevi A ⟨Q.leviPointsMulEquiv A y, hy⟩ := by
  rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    leviPointsMulEquiv_projection]
  exact congrArg (P.toLevi A) (Subtype.ext
    (Points.coe_closedSubgroupMulEquiv_quotientMapOfLe h _ (fun _ ↦ Q.mem_leviPoints_iff) y))

/-- If `P` and `Q` have the same group of points, and `N_P` and `N_Q` have too, then `P → M_P` factors through
`P → M_Q`. -/
private theorem toLevi_toLevi (h : P.points A = Q.points A) (h' : P.unipotentPoints A = Q.unipotentPoints A)
    (p : Points G A) (hp : p ∈ P.points A) (hpQ : p ∈ Q.points A) :
    P.toLevi A ⟨Q.toLevi A ⟨p, hpQ⟩, h.ge (Q.leviPoints_le_points A (Q.toLevi A ⟨p, hpQ⟩).2)⟩ =
      P.toLevi A ⟨p, hp⟩ := by
  have hn := Q.mul_inv_toLevi_mem ⟨p, hpQ⟩
  rw [← h'] at hn
  exact ((P.toLevi_eq_toLevi_iff (p := ⟨p, hp⟩) (q := ⟨_, _⟩)).2 hn).symm

/-- If `P` and `Q` have the same `N`, then `N_P(A) = N_Q(A)`. -/
private theorem unipotentPoints_eq (h : P.unipotentIdeal = Q.unipotentIdeal) :
    P.unipotentPoints A = Q.unipotentPoints A :=
  Subgroup.ext fun x ↦ by rw [mem_unipotentPoints_iff, mem_unipotentPoints_iff, h]

/-- The homomorphisms `M_Q → P → M_P` and `M_P → Q → M_Q` are inverse to each other. -/
private theorem projection_comp_projection_comp (h : P.ideal = Q.ideal) (h' : P.unipotentIdeal = Q.unipotentIdeal) :
    (P.projection ≫ FiniteTypeCommHopfAlgCat.quotientMapOfLe G (h.le.trans Q.ideal_le_leviIdeal)) ≫
      (Q.projection ≫ FiniteTypeCommHopfAlgCat.quotientMapOfLe G (h.ge.trans P.ideal_le_leviIdeal)) = 𝟙 P.levi := by
  have hP := ideal_eq_iff_points_eq.1 h P.levi.obj
  refine hom_ext_of_points fun y ↦ (P.leviPointsMulEquiv _).injective ?_
  have hy := P.leviPoints_le_points _ (P.leviPointsMulEquiv P.levi.obj y).2
  rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    leviPointsMulEquiv_projection_comp _ _ (hP.ge (Q.leviPoints_le_points _ (Subtype.prop _)))]
  simp only [leviPointsMulEquiv_projection_comp (h.ge.trans P.ideal_le_leviIdeal) y (hP.le hy)]
  rw [toLevi_toLevi hP (unipotentPoints_eq h') _ hy, P.toLevi_of_mem (Subtype.prop _),
    FiniteTypeCommHopfAlgCat.toBialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- **The Levi quotient depends only on `P` and `N`**, and not on the cocharacter: if `P` and `Q` are the same subgroup
of `G` and have the same group `N`, then the projection `P → M_P` restricts to an isomorphism `M_Q ≃ M_P`. -/
noncomputable def leviIso (h : P.ideal = Q.ideal) (h' : P.unipotentIdeal = Q.unipotentIdeal) : P.levi ≅ Q.levi where
  hom := P.projection ≫ FiniteTypeCommHopfAlgCat.quotientMapOfLe G (h.le.trans Q.ideal_le_leviIdeal)
  inv := Q.projection ≫ FiniteTypeCommHopfAlgCat.quotientMapOfLe G (h.ge.trans P.ideal_le_leviIdeal)
  hom_inv_id := by exact projection_comp_projection_comp h h'
  inv_hom_id := by exact projection_comp_projection_comp h.symm h'.symm

/-- The isomorphism `leviIso` is compatible with the projections `P(A) → M_P(A)` and `P(A) → M_Q(A)`. -/
theorem mapDomain_leviIso_toLeviGroup (h : P.ideal = Q.ideal) (h' : P.unipotentIdeal = Q.unipotentIdeal)
    {p : Points G A} (hp : p ∈ P.points A) (hpQ : p ∈ Q.points A) :
    BialgHom.mapDomain (toBialgHom (leviIso h h').hom) (Q.toLeviGroup A ⟨p, hpQ⟩) = P.toLeviGroup A ⟨p, hp⟩ := by
  have hP := ideal_eq_iff_points_eq.1 h A
  refine (P.leviPointsMulEquiv A).injective ?_
  rw [leviIso, leviPointsMulEquiv_projection_comp _ _ (hP.ge (Q.leviPoints_le_points A (Subtype.prop _)))]
  simp only [leviPointsMulEquiv_toLeviGroup]
  exact toLevi_toLevi hP (unipotentPoints_eq h') p hp hpQ

end Independence

/-! ### The whole group, the opposite parabolic subgroup and conjugates -/

section Examples

variable (A) in
/-- For `P = G` the group `P(A)` is `G(A)`. -/
@[simp]
theorem points_top : (⊤ : ParabolicSubgroup G).points A = ⊤ :=
  eq_top_iff.2 fun x _ ↦ (⊤ : ParabolicSubgroup G).mem_points_iff.2 fun h hh ↦ by
    rw [ideal_top, HopfIdeal.mem_bot] at hh
    rw [hh, map_zero]

variable (A) in
/-- For `P = G` the group `M(A)` is `G(A)`. -/
@[simp]
theorem leviPoints_top : (⊤ : ParabolicSubgroup G).leviPoints A = ⊤ :=
  eq_top_iff.2 fun x _ ↦ (⊤ : ParabolicSubgroup G).mem_leviPoints_iff.2 fun h hh ↦ by
    rw [leviIdeal_top, HopfIdeal.mem_bot] at hh
    rw [hh, map_zero]

variable (A) in
/-- For `P = G` the group `N(A)` is trivial. -/
@[simp]
theorem unipotentPoints_top : (⊤ : ParabolicSubgroup G).unipotentPoints A = ⊥ := by
  rw [← Cocharacter.unipotent_inf_levi (A := A) (l := (⊤ : ParabolicSubgroup G).cocharacter)]
  exact (inf_eq_left.2 (le_top.trans_eq (leviPoints_top (G := G) A).symm)).symm

variable (A) in
/-- `P` and its opposite have the same group `M(A)`. -/
theorem leviPoints_opposite : P.opposite.leviPoints A = P.leviPoints A :=
  Cocharacter.levi_oppositeCocharacter P.cocharacter

variable (A) in
/-- `P` and its opposite intersect in `M`. -/
theorem points_inf_points_opposite : P.points A ⊓ P.opposite.points A = P.leviPoints A :=
  Cocharacter.parabolic_inf_oppositeCocharacter P.cocharacter

variable (A) in
/-- `N` intersects the parabolic subgroup opposite to `P` trivially. -/
theorem disjoint_unipotentPoints_points_opposite : Disjoint (P.unipotentPoints A) (P.opposite.points A) :=
  Cocharacter.disjoint_unipotent_parabolic_oppositeCocharacter P.cocharacter

/-- The points of a conjugate `g P g⁻¹` with `g ∈ G(F)`. -/
theorem mem_points_smul_iff (g : Points G F) {x : Points G A} : x ∈ (g • P).points A ↔
    (AlgHom.mapValue (Algebra.ofId F A) g)⁻¹ * x * AlgHom.mapValue (Algebra.ofId F A) g ∈ P.points A :=
  P.cocharacter.mem_parabolic_conjCocharacter_iff g x

/-- The points of the group `N` of a conjugate `g P g⁻¹` with `g ∈ G(F)`. -/
theorem mem_unipotentPoints_smul_iff (g : Points G F) {x : Points G A} : x ∈ (g • P).unipotentPoints A ↔
    (AlgHom.mapValue (Algebra.ofId F A) g)⁻¹ * x * AlgHom.mapValue (Algebra.ofId F A) g ∈ P.unipotentPoints A :=
  P.cocharacter.mem_unipotent_conjCocharacter_iff g x

/-- The points of the group `M` of a conjugate `g P g⁻¹` with `g ∈ G(F)`. -/
theorem mem_leviPoints_smul_iff (g : Points G F) {x : Points G A} : x ∈ (g • P).leviPoints A ↔
    (AlgHom.mapValue (Algebra.ofId F A) g)⁻¹ * x * AlgHom.mapValue (Algebra.ofId F A) g ∈ P.leviPoints A :=
  P.cocharacter.mem_levi_conjCocharacter_iff g x

/-- The projection `P(A) → M(A)` for a conjugate `g P g⁻¹` with `g ∈ G(F)`. -/
theorem coe_toLevi_smul (g : Points G F) (x : (g • P).points A) :
    ((g • P).toLevi A x : Points G A) = AlgHom.mapValue (Algebra.ofId F A) g *
      P.toLevi A ⟨_, (P.mem_points_smul_iff g).1 x.2⟩ * (AlgHom.mapValue (Algebra.ofId F A) g)⁻¹ := by
  rw [toLevi, toLevi, Cocharacter.coe_limitToLevi_apply, Cocharacter.coe_limitToLevi_apply]
  exact P.cocharacter.limit_conjCocharacter g x.2

/-- Conjugation by an element of `P(F)` does not change `P`. -/
theorem ideal_smul_of_mem {p : Points G F} (hp : p ∈ P.points F) : (p • P).ideal = P.ideal :=
  P.cocharacter.parabolicDefiningHopfIdeal_conjCocharacter_of_mem_parabolic hp

/-- Conjugation by an element of `P(F)` does not change `N`. -/
theorem unipotentIdeal_smul_of_mem {p : Points G F} (hp : p ∈ P.points F) :
    (p • P).unipotentIdeal = P.unipotentIdeal :=
  P.cocharacter.unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic hp

/-- Conjugation by an element of `G(F)` fixes the cocharacter of `P` exactly when the element lies in `M(F)`. -/
theorem smul_eq_self_iff {g : Points G F} : g • P = P ↔ g ∈ P.leviPoints F :=
  ParabolicSubgroup.ext_iff.trans (P.cocharacter.conjCocharacter_eq_self_iff g)

end Examples

end Points

end ParabolicSubgroup

end Functoriality
