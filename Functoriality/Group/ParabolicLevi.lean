/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical

/-!
# Parabolic subgroups of `G` and of a Levi quotient

Let `P` be a parabolic subgroup of an affine algebraic group `G` over a field, with unipotent subgroup `N_P` and Levi
quotient `M_P`. For reductive `G` the parabolic subgroups `Q` of `G` that are contained in `P` correspond to the
parabolic subgroups `R` of `M_P`: `R` is the image of `Q` under the projection `P → M_P`, and `Q` is the preimage of
`R`. This is the relation that induction in stages needs, see `Functoriality.Group.InductionInStages`.

## The relation between `Q` and `R`

`P.IsPreimage R Q` says that `Q` is the preimage of `R` in `P` and that `N_Q` is the preimage of `N_R`, on points in all
algebras. It is a property and not a construction, because many cocharacters give the same subgroup, and it is all that
is used about the pair. The main consequences are

* `Q = N_P R` and `N_Q = N_P N_R` on points (`IsPreimage.coe_points_eq_mul`, `IsPreimage.coe_unipotentPoints_eq_mul`),
* the exact sequence `1 → N_P(A) → N_Q(A) → N_R(A) → 1` with a splitting
  (`IsPreimage.range_inclusion_unipotentPoints`, `IsPreimage.unipotentPointsSection`),
* the isomorphism `M_Q ≃ M_R` of algebraic groups and of topological groups of points (`IsPreimage.leviIso`,
  `IsPreimage.leviEquiv`),
* `Q ≤ Q'` holds exactly if `R ≤ R'` (`IsPreimage.le_iff_le`), so `Q` and `R` determine each other as subgroups.

The first two statements hold for the preimage `T` in `P(A)` of any subgroup `S` of `M_P(A)`. This general case is
stated first, with the projection `preimageProjection` from `T` to `S` and its section `preimageSection`, because it
also applies to closed subgroups of `M_P` that are not given by a cocharacter.

## The two constructions

* **From `Q` to `R`.** Let `Q` be a parabolic subgroup of `G` with `M_Q ⊆ M_P`. Then the cocharacter of `Q` has values
  in `M_P`; in particular it commutes with the cocharacter of `P`. The parabolic subgroup `P.restrictLevi Q` of `M_P`
  is defined by the same cocharacter, and on points it is `Q ∩ M_P`. If moreover `Q ≤ P` and `N_P ⊆ Q`, then `Q` is the
  preimage of `P.restrictLevi Q` (`isPreimage_restrictLevi`). All three inclusions can be checked on points
  (`leviIdeal_le_iff_leviPoints_le`, `le_iff_points_le`, `ideal_le_unipotentIdeal_iff_unipotentPoints_le`).
* **From `R` to `Q`.** This is `ParabolicSubgroup.preimage` in the file `Functoriality.Group.ParabolicPreimage`.

## The hypothesis `N_P ⊆ Q`

For connected reductive `G`, `Q ≤ P` implies `N_P ⊆ N_Q`. For general `G` it does not. Let the torus of dimension two
act on the additive group with weight `(1, -1)`, let `G` be the semidirect product, and let `P` and `Q` be given by the
cocharacters `(1, 0)` and `(0, 1)` of the torus. Then `P = G`, and `N_P` is the additive group, but `Q` is the torus.

So a hypothesis is necessary, and the theorem has the weakest one. It is satisfied if `G` is smooth and `Q` is parabolic
in the usual sense, which means that `Q` contains a Borel subgroup after base change to algebraically closed fields
(`ideal_le_unipotentIdeal_of_isParabolicOver`, `isPreimage_restrictLevi_of_isParabolicOver`). The reason is that a Borel
subgroup of `G` in `P` is a Borel subgroup of `P`, so it contains the connected unipotent normal subgroup `N_P` of `P`.
That the groups `P(λ)` of a connected reductive group are parabolic in this sense is a fact that TauCeti does not have
for general `G`, see `Functoriality.Group.Parabolic`; for `GL_n` it is proved in `Functoriality.Group.ParabolicGL`.
-/

@[expose] public section

open TauCeti CategoryTheory Topology WithConv
open TauCeti.FiniteTypeCommHopfAlgCat (toBialgHom)
open scoped Pointwise TauCeti.PointTopology

namespace Functoriality.ParabolicSubgroup

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-! ### Preimages of subgroups of `M(A)` -/

section Preimage

variable {P : ParabolicSubgroup G} {A : Type} [CommRing A] [Algebra F A] {S : Subgroup (Points P.levi A)}
  {T : Subgroup (Points G A)} (h : ∀ g, g ∈ T ↔ ∃ hg : g ∈ P.points A, P.toLeviGroup A ⟨g, hg⟩ ∈ S)

/-- Let `T` be the group of the elements of `P(A)` with image in a subgroup `S` of `M(A)`. This is the projection
`T → S`, the restriction of `P(A) → M(A)`. -/
noncomputable def preimageProjection : T →* S :=
  ((P.toLeviGroup A).comp (Subgroup.inclusion fun g hg ↦ ((h g).1 hg).1)).codRestrict S fun t ↦ ((h t).1 t.2).2

/-- The projection `T → S` is the projection `P(A) → M(A)`. -/
@[simp]
theorem coe_preimageProjection_apply (t : T) :
    (preimageProjection h t : Points P.levi A) = P.toLeviGroup A ⟨t, ((h t).1 t.2).1⟩ :=
  rfl

/-- Let `T` be the group of the elements of `P(A)` with image in a subgroup `S` of `M(A)`. This is the embedding
`S → T`, the restriction of `M(A) → P(A)`. It is a section of the projection. -/
noncomputable def preimageSection : S →* T :=
  ((P.points A).subtype.comp ((P.ofLeviGroup A).comp S.subtype)).codRestrict T fun m ↦
    (h _).2 ⟨(P.ofLeviGroup A m).2, by
      convert m.2
      exact P.toLeviGroup_ofLeviGroup _⟩

/-- The embedding `S → T` is the embedding `M(A) → P(A)`. -/
@[simp]
theorem coe_preimageSection_apply (m : S) : (preimageSection h m : Points G A) = P.ofLeviGroup A m :=
  rfl

/-- The embedding `S → T` is a section of the projection. -/
@[simp]
theorem preimageProjection_preimageSection (m : S) : preimageProjection h (preimageSection h m) = m :=
  Subtype.ext (P.toLeviGroup_ofLeviGroup _)

include h in
/-- The group `T` contains `N(A)`. -/
theorem unipotentPoints_le_preimage : P.unipotentPoints A ≤ T := fun n hn ↦
  (h n).2 ⟨P.unipotentPoints_le_points A hn, by
    rw [P.toLeviGroup_eq_one_iff.2 hn]
    exact one_mem S⟩

/-- **The exact sequence `1 → N(A) → T → S → 1`**: the kernel of the projection is `N(A)`. -/
theorem range_inclusion_unipotentPoints_preimage :
    (Subgroup.inclusion (unipotentPoints_le_preimage h)).range = (preimageProjection h).ker := by
  ext t
  rw [Subgroup.inclusion_range, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff,
    coe_preimageProjection_apply, OneMemClass.coe_one, P.toLeviGroup_eq_one_iff]

include h in
/-- The group `T` is the product of `N(A)` and `S`. -/
theorem coe_preimage_eq_mul : (T : Set (Points G A)) = (P.unipotentPoints A : Set (Points G A)) *
    ((fun m ↦ (P.ofLeviGroup A m : Points G A)) '' (S : Set (Points P.levi A))) := by
  ext g
  rw [Set.mem_mul]
  constructor
  · intro hg
    refine ⟨_, P.mul_inv_toLevi_mem ⟨g, ((h g).1 hg).1⟩, _, ⟨_, ((h g).1 hg).2, rfl⟩, ?_⟩
    simp only [coe_ofLeviGroup_apply, leviPointsMulEquiv_toLeviGroup, inv_mul_cancel_right]
  · rintro ⟨n, hn, _, ⟨m, hm, rfl⟩, rfl⟩
    exact mul_mem (unipotentPoints_le_preimage h hn) (preimageSection h ⟨m, hm⟩).2

variable [TopologicalSpace A]

/-- The projection `T → S` is continuous. -/
theorem continuous_preimageProjection : Continuous (preimageProjection h) :=
  ((P.continuous_toLeviGroup A).comp (continuous_inclusion fun g hg ↦ ((h g).1 hg).1)).subtype_mk _

/-- The embedding `S → T` is continuous. -/
theorem continuous_preimageSection : Continuous (preimageSection h) :=
  (continuous_subtypeVal.comp ((P.continuous_ofLeviGroup A).comp continuous_subtypeVal)).subtype_mk _

/-- The projection `T → S` is an open quotient map. -/
theorem isOpenQuotientMap_preimageProjection [IsTopologicalRing A] : IsOpenQuotientMap (preimageProjection h) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (continuous_preimageSection h) (continuous_preimageProjection h) (preimageProjection_preimageSection h)

/-- `N(A)` is a closed subgroup of `T`. -/
theorem isClosedEmbedding_inclusion_unipotentPoints_preimage [T1Space A] :
    IsClosedEmbedding (Subgroup.inclusion (unipotentPoints_le_preimage h)) :=
  ⟨.inclusion (unipotentPoints_le_preimage h), (Set.range_inclusion (unipotentPoints_le_preimage h)).symm ▸
    (P.isClosed_unipotentPoints A).preimage continuous_subtypeVal⟩

end Preimage

/-! ### Preimages of parabolic subgroups of the Levi quotient -/

/-- Let `R` be a parabolic subgroup of the Levi quotient `M` of `P`. The parabolic subgroup `Q` of `G` **is the
preimage** of `R` if the points of `Q` are the points of `P` with image in `R`, and the points of `N_Q` are the points
of `P` with image in `N_R`. -/
structure IsPreimage (P : ParabolicSubgroup G) (R : ParabolicSubgroup P.levi) (Q : ParabolicSubgroup G) : Prop where
  /-- A point of `G` lies in `Q` exactly when it lies in `P` and its image in `M` lies in `R`. -/
  mem_points_iff {A : Type} [CommRing A] [Algebra F A] {g : Points G A} :
    g ∈ Q.points A ↔ ∃ hg : g ∈ P.points A, P.toLeviGroup A ⟨g, hg⟩ ∈ R.points A
  /-- A point of `G` lies in `N_Q` exactly when it lies in `P` and its image in `M` lies in `N_R`. -/
  mem_unipotentPoints_iff {A : Type} [CommRing A] [Algebra F A] {g : Points G A} :
    g ∈ Q.unipotentPoints A ↔ ∃ hg : g ∈ P.points A, P.toLeviGroup A ⟨g, hg⟩ ∈ R.unipotentPoints A

namespace IsPreimage

variable {P : ParabolicSubgroup G} {R : ParabolicSubgroup P.levi} {Q : ParabolicSubgroup G}
variable {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

variable (A) in
/-- `Q(A)` is contained in `P(A)`. -/
theorem points_le (h : P.IsPreimage R Q) : Q.points A ≤ P.points A :=
  fun _ hq ↦ (h.mem_points_iff.1 hq).1

/-- The preimage `Q` is contained in `P`. -/
theorem le (h : P.IsPreimage R Q) : Q ≤ P :=
  le_iff_points_le.2 fun A _ _ ↦ h.points_le A

/-- **Inclusions between preimages.** If `Q` and `Q'` are the preimages of `R` and `R'`, then `Q ≤ Q'` holds exactly if
`R ≤ R'`. -/
theorem le_iff_le (h : P.IsPreimage R Q) {R' : ParabolicSubgroup P.levi} {Q' : ParabolicSubgroup G}
    (h' : P.IsPreimage R' Q') : Q ≤ Q' ↔ R ≤ R' := by
  simp only [le_iff_points_le]
  refine ⟨fun hQ A _ _ r hr ↦ ?_, fun hR A _ _ q hq ↦ ?_⟩
  · -- the element `r` of `R(A)` is the image of an element of `Q(A)`
    have hr' : P.toLeviGroup A (P.ofLeviGroup A r) = r := P.toLeviGroup_ofLeviGroup r
    obtain ⟨_, h₁⟩ := h'.mem_points_iff.1 (hQ A (h.mem_points_iff.2 ⟨(P.ofLeviGroup A r).2, hr'.symm ▸ hr⟩))
    exact hr' ▸ h₁
  · obtain ⟨hq₁, hq₂⟩ := h.mem_points_iff.1 hq
    exact h'.mem_points_iff.2 ⟨hq₁, hR A hq₂⟩

variable (A) in
/-- `N_P(A)` is contained in `N_Q(A)`. -/
theorem unipotentPoints_le (h : P.IsPreimage R Q) : P.unipotentPoints A ≤ Q.unipotentPoints A :=
  unipotentPoints_le_preimage fun _ ↦ h.mem_unipotentPoints_iff

/-- **The decomposition `Q = N_P R` on points**: the elements of `Q(A)` are the products of an element of `N_P(A)` and
an element of `R(A)`, where `R(A)` is embedded in `G(A)` as a subgroup of `M_P(A)`. -/
theorem coe_points_eq_mul (h : P.IsPreimage R Q) :
    (Q.points A : Set (Points G A)) = (P.unipotentPoints A : Set (Points G A)) *
      ((fun m ↦ (P.ofLeviGroup A m : Points G A)) '' (R.points A : Set (Points P.levi A))) :=
  coe_preimage_eq_mul fun _ ↦ h.mem_points_iff

/-- **The decomposition `N_Q = N_P N_R` on points**: the elements of `N_Q(A)` are the products of an element of `N_P(A)`
and an element of `N_R(A)`, where `N_R(A)` is embedded in `G(A)` as a subgroup of `M_P(A)`. -/
theorem coe_unipotentPoints_eq_mul (h : P.IsPreimage R Q) :
    (Q.unipotentPoints A : Set (Points G A)) = (P.unipotentPoints A : Set (Points G A)) *
      ((fun m ↦ (P.ofLeviGroup A m : Points G A)) '' (R.unipotentPoints A : Set (Points P.levi A))) :=
  coe_preimage_eq_mul fun _ ↦ h.mem_unipotentPoints_iff

/-! ### The projections -/

variable (h : P.IsPreimage R Q)

variable (A) in
/-- The projection `Q(A) → R(A)`, the restriction of `P(A) → M(A)`. -/
noncomputable def projection : Q.points A →* R.points A :=
  preimageProjection fun _ ↦ h.mem_points_iff

/-- The projection `Q(A) → R(A)` is the projection `P(A) → M(A)`. -/
@[simp]
theorem coe_projection_apply (q : Q.points A) :
    (h.projection A q : Points P.levi A) = P.toLeviGroup A ⟨q, h.points_le A q.2⟩ :=
  rfl

variable (A) in
/-- The embedding `R(A) → Q(A)`, the restriction of `M(A) → P(A)`. It is a section of the projection. -/
noncomputable def pointsSection : R.points A →* Q.points A :=
  preimageSection fun _ ↦ h.mem_points_iff

/-- The embedding `R(A) → Q(A)` is the embedding `M(A) → P(A)`. -/
@[simp]
theorem coe_pointsSection_apply (r : R.points A) : (h.pointsSection A r : Points G A) = P.ofLeviGroup A r :=
  rfl

/-- The embedding `R(A) → Q(A)` is a section of the projection. -/
@[simp]
theorem projection_pointsSection (r : R.points A) : h.projection A (h.pointsSection A r) = r :=
  Subtype.ext (P.toLeviGroup_ofLeviGroup _)

variable (A) in
/-- The projection `N_Q(A) → N_R(A)`, the restriction of `P(A) → M(A)`. -/
noncomputable def unipotentProjection : Q.unipotentPoints A →* R.unipotentPoints A :=
  preimageProjection fun _ ↦ h.mem_unipotentPoints_iff

/-- The projection `N_Q(A) → N_R(A)` is the projection `P(A) → M(A)`. -/
@[simp]
theorem coe_unipotentProjection_apply (n : Q.unipotentPoints A) :
    (h.unipotentProjection A n : Points P.levi A) =
      P.toLeviGroup A ⟨n, h.points_le A (Q.unipotentPoints_le_points A n.2)⟩ :=
  rfl

variable (A) in
/-- The embedding `N_R(A) → N_Q(A)`, the restriction of `M(A) → P(A)`. It is a section of the projection. -/
noncomputable def unipotentPointsSection : R.unipotentPoints A →* Q.unipotentPoints A :=
  preimageSection fun _ ↦ h.mem_unipotentPoints_iff

/-- The embedding `N_R(A) → N_Q(A)` is the embedding `M(A) → P(A)`. -/
@[simp]
theorem coe_unipotentPointsSection_apply (n : R.unipotentPoints A) :
    (h.unipotentPointsSection A n : Points G A) = P.ofLeviGroup A n :=
  rfl

/-- The embedding `N_R(A) → N_Q(A)` is a section of the projection. -/
@[simp]
theorem unipotentProjection_unipotentPointsSection (n : R.unipotentPoints A) :
    h.unipotentProjection A (h.unipotentPointsSection A n) = n :=
  Subtype.ext (P.toLeviGroup_ofLeviGroup _)

/-- **The exact sequence `1 → N_P(A) → N_Q(A) → N_R(A) → 1`**: the kernel of the projection is `N_P(A)`. The projection
is surjective because it has a section, `IsPreimage.unipotentPointsSection`. -/
theorem range_inclusion_unipotentPoints :
    (Subgroup.inclusion (h.unipotentPoints_le A)).range = (h.unipotentProjection A).ker :=
  range_inclusion_unipotentPoints_preimage fun _ ↦ h.mem_unipotentPoints_iff

/-! ### The Levi quotient of the preimage -/

/-- The projection `Q → M_Q` and the composition `Q → R → M_R` have the same kernel `N_Q`. -/
theorem toLeviGroup_projection_eq_one_iff {q : Q.points A} :
    R.toLeviGroup A (h.projection A q) = 1 ↔ Q.toLeviGroup A q = 1 := by
  rw [R.toLeviGroup_eq_one_iff, Q.toLeviGroup_eq_one_iff, h.mem_unipotentPoints_iff, coe_projection_apply]
  exact ⟨fun hq ↦ ⟨h.points_le A q.2, hq⟩, fun ⟨_, hq⟩ ↦ hq⟩

/-- Two elements of `Q(A)` have the same image in `M_R(A)` exactly when they have the same image in `M_Q(A)`. -/
theorem toLeviGroup_projection_eq_iff {q q' : Q.points A} :
    R.toLeviGroup A (h.projection A q) = R.toLeviGroup A (h.projection A q') ↔
      Q.toLeviGroup A q = Q.toLeviGroup A q' := by
  rw [← div_eq_one, ← map_div, ← map_div, toLeviGroup_projection_eq_one_iff, map_div, div_eq_one]

variable (A) in
/-- **The Levi quotient of the preimage.** If `Q` is the preimage of `R`, then the projection `Q → R` induces an
isomorphism between the groups of points of the Levi quotients `M_Q` and `M_R`. -/
noncomputable def leviMulEquiv : Points Q.levi A ≃* Points R.levi A where
  toFun m := R.toLeviGroup A (h.projection A (Q.ofLeviGroup A m))
  invFun m := Q.toLeviGroup A (h.pointsSection A (R.ofLeviGroup A m))
  left_inv m := by
    have : Q.toLeviGroup A (h.pointsSection A (R.ofLeviGroup A (R.toLeviGroup A (h.projection A
        (Q.ofLeviGroup A m))))) = Q.toLeviGroup A (Q.ofLeviGroup A m) :=
      h.toLeviGroup_projection_eq_iff.1 (by simp only [projection_pointsSection, toLeviGroup_ofLeviGroup])
    exact this.trans (Q.toLeviGroup_ofLeviGroup m)
  right_inv m := by
    have : R.toLeviGroup A (h.projection A (Q.ofLeviGroup A (Q.toLeviGroup A (h.pointsSection A
        (R.ofLeviGroup A m))))) = R.toLeviGroup A (h.projection A (h.pointsSection A (R.ofLeviGroup A m))) :=
      h.toLeviGroup_projection_eq_iff.2 (Q.toLeviGroup_ofLeviGroup _)
    simpa only [projection_pointsSection, toLeviGroup_ofLeviGroup] using this
  map_mul' m m' := by simp only [map_mul]

/-- The isomorphism `leviMulEquiv` is compatible with the projections from `Q(A)`. -/
@[simp]
theorem leviMulEquiv_toLeviGroup (q : Q.points A) :
    h.leviMulEquiv A (Q.toLeviGroup A q) = R.toLeviGroup A (h.projection A q) :=
  h.toLeviGroup_projection_eq_iff.2 (Q.toLeviGroup_ofLeviGroup _)

/-- The projection `Q(A) → R(A)` is natural in `A`. -/
theorem projection_mapPoints (φ : A →ₐ[F] B) (q : Q.points A) :
    h.projection B (Q.mapPoints φ q) = R.mapPoints φ (h.projection A q) :=
  Subtype.ext (P.toLeviGroup_mapPoints φ ⟨q, h.points_le A q.2⟩)

/-- The isomorphism `M_Q(A) ≃ M_R(A)` is natural in `A`. -/
theorem leviMulEquiv_mapValue (φ : A →ₐ[F] B) (m : Points Q.levi A) :
    h.leviMulEquiv B (AlgHom.mapValue φ m) = AlgHom.mapValue φ (h.leviMulEquiv A m) := by
  obtain ⟨q, rfl⟩ := Q.toLeviGroup_surjective A m
  rw [← toLeviGroup_mapPoints, leviMulEquiv_toLeviGroup, leviMulEquiv_toLeviGroup, projection_mapPoints,
    toLeviGroup_mapPoints]

/-- **The Levi quotient of the preimage, as an algebraic group.** If `Q` is the preimage of `R`, then the projection
`Q → R` induces an isomorphism `M_Q ≃ M_R` of algebraic groups. On points it is `IsPreimage.leviMulEquiv`, see
`IsPreimage.mapDomain_leviIso_hom`. -/
noncomputable def leviIso : R.levi ≅ Q.levi :=
  ObjectProperty.isoMk _ <| CommHopfAlgCat.isoOfPoints (H := Q.levi.obj) (K := R.levi.obj) (fun A ↦ Points R.levi A)
    (fun A ↦ h.leviMulEquiv A) (fun _ ↦ MulEquiv.refl _) fun φ x _ hxy ↦
      (h.leviMulEquiv_mapValue φ.hom x).trans (congrArg (AlgHom.mapValue φ.hom) hxy)

/-- On points the isomorphism of algebraic groups `leviIso` is `leviMulEquiv`. -/
theorem mapDomain_leviIso_hom (m : Points Q.levi A) :
    BialgHom.mapDomain (toBialgHom h.leviIso.hom) m = h.leviMulEquiv A m :=
  (BialgHom.mapDomain_apply _ _).trans <| CommHopfAlgCat.apply_comp_isoOfPoints_hom_self (H := Q.levi.obj)
    (K := R.levi.obj) (fun A ↦ Points R.levi A) (fun A ↦ h.leviMulEquiv A) (fun _ ↦ MulEquiv.refl _)
    (fun φ x _ hxy ↦ (h.leviMulEquiv_mapValue φ.hom x).trans (congrArg (AlgHom.mapValue φ.hom) hxy))
    (CommAlgCat.of F A) m

/-! ### Topology -/

section Topology

variable [TopologicalSpace A]

variable (A) in
/-- The projection `Q(A) → R(A)` is continuous. -/
theorem continuous_projection : Continuous (h.projection A) :=
  continuous_preimageProjection _

variable (A) in
/-- The projection `N_Q(A) → N_R(A)` is continuous. -/
theorem continuous_unipotentProjection : Continuous (h.unipotentProjection A) :=
  continuous_preimageProjection _

variable (A) in
/-- `N_P(A)` is a closed subgroup of `N_Q(A)`. -/
theorem isClosedEmbedding_inclusion_unipotentPoints [T1Space A] :
    IsClosedEmbedding (Subgroup.inclusion (h.unipotentPoints_le A)) :=
  isClosedEmbedding_inclusion_unipotentPoints_preimage fun _ ↦ h.mem_unipotentPoints_iff

variable (A) in
/-- The embedding `R(A) → Q(A)` is continuous. -/
theorem continuous_pointsSection : Continuous (h.pointsSection A) :=
  continuous_preimageSection _

variable (A) in
/-- The embedding `N_R(A) → N_Q(A)` is continuous. -/
theorem continuous_unipotentPointsSection : Continuous (h.unipotentPointsSection A) :=
  continuous_preimageSection _

variable (A) in
/-- The projection `Q(A) → R(A)` is an open quotient map. -/
theorem isOpenQuotientMap_projection [IsTopologicalRing A] : IsOpenQuotientMap (h.projection A) :=
  isOpenQuotientMap_preimageProjection _

variable (A) in
/-- The projection `N_Q(A) → N_R(A)` is an open quotient map. -/
theorem isOpenQuotientMap_unipotentProjection [IsTopologicalRing A] : IsOpenQuotientMap (h.unipotentProjection A) :=
  isOpenQuotientMap_preimageProjection _

variable (A) in
/-- The isomorphism `M_Q(A) ≃ M_R(A)` as an isomorphism of topological groups. -/
noncomputable def leviEquiv : Points Q.levi A ≃ₜ* Points R.levi A where
  toMulEquiv := h.leviMulEquiv A
  continuous_toFun := (R.continuous_toLeviGroup A).comp ((h.continuous_projection A).comp (Q.continuous_ofLeviGroup A))
  continuous_invFun :=
    (Q.continuous_toLeviGroup A).comp ((h.continuous_pointsSection A).comp (R.continuous_ofLeviGroup A))

/-- The isomorphism of topological groups `leviEquiv` is `leviMulEquiv`. -/
@[simp]
theorem leviEquiv_apply (m : Points Q.levi A) : h.leviEquiv A m = h.leviMulEquiv A m :=
  rfl

/-- The inverse of `leviEquiv` is the inverse of `leviMulEquiv`. -/
@[simp]
theorem leviEquiv_symm_apply (m : Points R.levi A) :
    (h.leviEquiv A).symm m = (h.leviMulEquiv A).symm m :=
  rfl

end Topology

end IsPreimage

/-! ### Inclusions between the subgroups of two parabolic subgroups -/

/-- `M_Q` is contained in `M_P` exactly when this holds for the points in all `F`-algebras. -/
theorem leviIdeal_le_iff_leviPoints_le {P Q : ParabolicSubgroup G} : P.leviIdeal ≤ Q.leviIdeal ↔
    ∀ (A : Type) [CommRing A] [Algebra F A], Q.leviPoints A ≤ P.leviPoints A := by
  refine ⟨fun h A _ _ x hx ↦ P.mem_leviPoints_iff.2 fun y hy ↦ Q.mem_leviPoints_iff.1 hx y (h hy), fun h ↦ ?_⟩
  refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).2 fun A ↦ ?_
  have := h A
  rwa [leviPoints, leviPoints, ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal,
    ← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal] at this

/-- `N_P` is contained in `Q` exactly when this holds for the points in all `F`-algebras. -/
theorem ideal_le_unipotentIdeal_iff_unipotentPoints_le {P Q : ParabolicSubgroup G} : Q.ideal ≤ P.unipotentIdeal ↔
    ∀ (A : Type) [CommRing A] [Algebra F A], P.unipotentPoints A ≤ Q.points A := by
  refine ⟨fun h A _ _ x hx ↦ Q.mem_points_iff.2 fun y hy ↦ P.mem_unipotentPoints_iff.1 hx y (h hy), fun h ↦ ?_⟩
  refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).2 fun A ↦ ?_
  have := h A
  rwa [unipotentPoints, points, ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at this

/-! ### The parabolic subgroup of the Levi quotient -/

section RestrictLevi

variable (P Q : ParabolicSubgroup G) (hM : P.leviIdeal ≤ Q.leviIdeal)

/-- Let `P` and `Q` be parabolic subgroups of `G` such that `M_Q` is contained in `M_P`. Then the cocharacter of `Q` has
values in `M_P`, and this is the parabolic subgroup `Q ∩ M_P` of `M_P` that it defines. -/
noncomputable def restrictLevi : ParabolicSubgroup P.levi where
  cocharacter := Bialgebra.Quotient.liftBialgHom P.leviIdeal.toIdeal Q.cocharacter
    (le_trans (HopfIdeal.toIdeal_le_toIdeal.2 hM) Q.cocharacter.leviDefiningHopfIdeal_le_ker)

variable {A : Type} [CommRing A] [Algebra F A]

/-- The cocharacter of `restrictLevi`, composed with the closed immersion `M_P → G`, is the cocharacter of `Q`. -/
@[simp]
theorem restrictLevi_cocharacter_comp : (P.restrictLevi Q hM).cocharacter.comp
    (toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G P.leviIdeal)) = Q.cocharacter :=
  Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom P.leviIdeal.toIdeal Q.cocharacter
    (le_trans (HopfIdeal.toIdeal_le_toIdeal.2 hM) Q.cocharacter.leviDefiningHopfIdeal_le_ker)

variable {P Q}

/-- On points the parabolic subgroup `P.restrictLevi Q` of `M_P` is the intersection of `Q` with `M_P`. -/
theorem mem_points_restrictLevi_iff {m : Points P.levi A} :
    m ∈ (P.restrictLevi Q hM).points A ↔ (P.leviPointsMulEquiv A m : Points G A) ∈ Q.points A := by
  rw [leviPointsMulEquiv, Points.coe_closedSubgroupMulEquiv_apply, points, points,
    ← P.restrictLevi_cocharacter_comp Q hM]
  exact BialgHom.mem_parabolic_iff_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj P.leviIdeal) _ m

/-- On points the unipotent subgroup of `P.restrictLevi Q` is the intersection of `N_Q` with `M_P`. -/
theorem mem_unipotentPoints_restrictLevi_iff {m : Points P.levi A} :
    m ∈ (P.restrictLevi Q hM).unipotentPoints A ↔ (P.leviPointsMulEquiv A m : Points G A) ∈ Q.unipotentPoints A := by
  rw [leviPointsMulEquiv, Points.coe_closedSubgroupMulEquiv_apply, unipotentPoints, unipotentPoints,
    ← P.restrictLevi_cocharacter_comp Q hM]
  exact BialgHom.mem_unipotent_iff_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj P.leviIdeal) _ m

/-- On points the Levi subgroup of `P.restrictLevi Q` is `M_Q`, regarded as a subgroup of `M_P`. -/
theorem mem_leviPoints_restrictLevi_iff {m : Points P.levi A} :
    m ∈ (P.restrictLevi Q hM).leviPoints A ↔ (P.leviPointsMulEquiv A m : Points G A) ∈ Q.leviPoints A := by
  rw [leviPointsMulEquiv, Points.coe_closedSubgroupMulEquiv_apply, leviPoints, leviPoints,
    ← P.restrictLevi_cocharacter_comp Q hM]
  exact Cocharacter.mem_levi_iff_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj P.leviIdeal) _ m

include hM in
/-- If `M_Q` is contained in `M_P` and `N_P` is contained in `Q`, then `N_P` is contained in `N_Q`. -/
theorem unipotentPoints_le_of_leviIdeal_le (hN : Q.ideal ≤ P.unipotentIdeal) :
    P.unipotentPoints A ≤ Q.unipotentPoints A := by
  have hM' := leviIdeal_le_iff_leviPoints_le.1 hM
  intro n hn
  have hnQ : n ∈ Q.points A := ideal_le_unipotentIdeal_iff_unipotentPoints_le.1 hN A hn
  -- the points `λ(t) n λ(t)⁻¹` lie in `N_P`, where `λ` is the cocharacter of `Q`; so their limit does
  let E := Cocharacter.extend A Q.cocharacter ⟨n, hnQ⟩
  have hE : E ∈ P.unipotentPoints (Polynomial A) := by
    refine (P.mapValue_mem_unipotentPoints_iff (φ := (Polynomial.toLaurentAlg (R := A)).restrictScalars F)
      Polynomial.toLaurent_injective).1 ?_
    have h₁ : AlgHom.mapValue ((Polynomial.toLaurentAlg (R := A)).restrictScalars F) E =
        Cocharacter.conjugate A Q.cocharacter n := by
      rw [AlgHom.mapValue_apply, ← Cocharacter.ofPolyPoint_apply]
      exact Cocharacter.ofPolyPoint_extend _
    rw [h₁, Cocharacter.conjugate_apply]
    exact P.conj_mem_unipotentPoints (P.leviPoints_le_points _ (hM' _ (Cocharacter.genericPoint_mem_levi _)))
      (Cocharacter.constPoint_mem_unipotent hn)
  have h₂ : Cocharacter.limit A Q.cocharacter ⟨n, hnQ⟩ ∈ P.unipotentPoints A := by
    rw [Cocharacter.limit_apply, Cocharacter.evalZeroPoint_apply, ← AlgHom.mapValue_apply]
    exact Cocharacter.unipotent_le_comap _ hE
  -- the limit lies in `M_Q` too, hence in `M_P`, so it is trivial
  exact Cocharacter.mem_unipotent_iff.2 ⟨hnQ, Cocharacter.eq_one_of_mem_unipotent_of_mem_levi h₂
    (hM' A (Cocharacter.limit_mem_levi _))⟩

/-- An element of `P(A)` lies in a subgroup that contains `N_P(A)` exactly when its projection to `M_P(A)` does. -/
private theorem coe_toLevi_mem_iff {S : Subgroup (Points G A)} (hS : P.unipotentPoints A ≤ S) (p : P.points A) :
    (P.toLevi A p : Points G A) ∈ S ↔ (p : Points G A) ∈ S := by
  rw [← S.mul_mem_cancel_left (hS (P.mul_inv_toLevi_mem p)), inv_mul_cancel_right]

/-- **The parabolic subgroups of `G` in `P` and of the Levi quotient.** Let `Q ≤ P` be parabolic subgroups of `G` such
that `M_Q` is contained in `M_P` and `N_P` is contained in `Q`. Then `Q` is the preimage of the parabolic subgroup
`Q ∩ M_P` of `M_P`. -/
theorem isPreimage_restrictLevi (hQ : Q ≤ P) (hN : Q.ideal ≤ P.unipotentIdeal) :
    P.IsPreimage (P.restrictLevi Q hM) Q where
  mem_points_iff {A} _ _ {g} := by
    have hS : P.unipotentPoints A ≤ Q.points A :=
      (unipotentPoints_le_of_leviIdeal_le hM hN).trans (Q.unipotentPoints_le_points A)
    simp only [mem_points_restrictLevi_iff, leviPointsMulEquiv_toLeviGroup, coe_toLevi_mem_iff hS]
    exact ⟨fun hg ↦ ⟨le_iff_points_le.1 hQ A hg, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩
  mem_unipotentPoints_iff {A} _ _ {g} := by
    have hS : P.unipotentPoints A ≤ Q.unipotentPoints A := unipotentPoints_le_of_leviIdeal_le hM hN
    simp only [mem_unipotentPoints_restrictLevi_iff, leviPointsMulEquiv_toLeviGroup, coe_toLevi_mem_iff hS]
    exact ⟨fun hg ↦ ⟨le_iff_points_le.1 hQ A (Q.unipotentPoints_le_points A hg), hg⟩, fun ⟨_, hg⟩ ↦ hg⟩

/-! ### Parabolic subgroups that contain a Borel subgroup -/

/-- Let `B` be a Borel subgroup of a smooth group over an algebraically closed field. If `B` is contained in `P(l)`,
then it contains `U(l)`. -/
private theorem le_unipotentDefiningHopfIdeal_of_isBorelOverAlgClosed {k : Type} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{0, 0} k} [Algebra.Smooth k H.obj] (l : H.obj →ₐc[k] LaurentPolynomial k)
    {B : HopfIdeal k H.obj} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (h : Cocharacter.parabolicDefiningHopfIdeal l ≤ B) : B ≤ l.unipotentDefiningHopfIdeal := by
  -- `B` is a Borel subgroup of `P(l)`, so it contains the unipotent radical of `P(l)`, which contains `U(l)`
  have h₁ := (hB.map_of_le h).le_unipotentRadicalDefiningIdeal.trans
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le _ _
      (BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l))
  have h₂ := HopfIdeal.comapOfSurjective_mono
    (Bialgebra.Quotient.mkBialgHom (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
    Ideal.Quotient.mk_surjective h₁
  exact (HopfIdeal.comapOfSurjective_map_mkBialgHom h).ge.trans <| h₂.trans
    (HopfIdeal.comapOfSurjective_map_mkBialgHom l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal).le

/-- **The unipotent radical of the larger parabolic subgroup.** Let `Q ≤ P` be parabolic subgroups of a smooth group,
and let `Q` be parabolic in the sense of `TauCeti.HopfIdeal.IsParabolicOver`: after base change to an algebraically
closed field `Q` contains a Borel subgroup. Then `N_P` is contained in `Q`. -/
theorem ideal_le_unipotentIdeal_of_isParabolicOver [Algebra.Smooth F G.obj] (hQ : Q ≤ P)
    (hB : HopfIdeal.IsParabolicOver F G.obj Q.ideal) : Q.ideal ≤ P.unipotentIdeal := by
  obtain ⟨B, hB, hQB⟩ := hB.isParabolic.exists_le_isBorelOverAlgClosed
  refine (CommHopfAlgCat.baseChangeHopfIdeal_le_iff (K := AlgebraicClosure F) (algebraMap F _).injective).1 ?_
  have hPB := (CommHopfAlgCat.baseChangeHopfIdeal_mono (K := AlgebraicClosure F) (le_def.1 hQ)).trans hQB
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hPB
  rw [Cocharacter.baseChangeHopfIdeal_unipotentDefiningHopfIdeal]
  exact hQB.trans (le_unipotentDefiningHopfIdeal_of_isBorelOverAlgClosed _ hB hPB)

/-- **The parabolic subgroups of `G` in `P` and of the Levi quotient**, for parabolic subgroups in the usual sense. Let
`Q ≤ P` be parabolic subgroups of a smooth group `G` such that `M_Q` is contained in `M_P`, and let `Q` contain a Borel
subgroup after base change to algebraically closed fields. Then `Q` is the preimage of the parabolic subgroup `Q ∩ M_P`
of `M_P`. -/
theorem isPreimage_restrictLevi_of_isParabolicOver [Algebra.Smooth F G.obj] (hQ : Q ≤ P)
    (hB : HopfIdeal.IsParabolicOver F G.obj Q.ideal) : P.IsPreimage (P.restrictLevi Q hM) Q :=
  isPreimage_restrictLevi hM hQ (ideal_le_unipotentIdeal_of_isParabolicOver hQ hB)

end RestrictLevi

end Functoriality.ParabolicSubgroup
