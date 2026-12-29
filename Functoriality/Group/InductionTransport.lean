/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicInduction
public import Functoriality.Local.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType

/-!
# Normalized parabolic induction and isomorphisms of groups

Let `P` be a parabolic subgroup of an algebraic group `G` over a field `F`, given by a cocharacter, and let `A` be a
topological `F`-algebra. The normalized induction from the Levi quotient of `P` depends only on the topological group
`G(A)` and its subgroups `P(A)` and `N(A)`, and not on `F`, `A` or the cocharacter. This file makes that precise. Let
`P'` be a parabolic subgroup of `G'` over a field `F'`, and let `e : G(A) ≃ G'(A')` be an isomorphism of topological
groups that identifies `P(A)` with `P'(A')` and `N(A)` with `N'(A')`.

* `leviCongr e`: the isomorphism `e` induces an isomorphism between the points of the two Levi quotients.
* `normalizedInductionTransport e`: composition with `e` identifies the induction from `P'` with the induction from `P`,
  for representations `τ'` and `τ` of the Levi quotients that correspond to each other. The modulus characters
  correspond to each other by `modulus_congr`.

## Applications

* **Base change.** Let `P_K` be the base change of `P` to a field `K` over `F`. For a `K`-algebra `A` the groups `G(A)`
  and `G_K(A)` are isomorphic, and the Levi quotient of `P_K` is the base change of the Levi quotient of `P`
  (`leviBaseChangeIso`). So the inductions for `P` and for `P_K` agree (`normalizedInductionBaseChangeEquiv`). For
  `K = A = F_v` this connects parabolic subgroups over the global field `F` with parabolic subgroups over the completion
  `F_v`, which do not always come from `F`.
* **Isomorphic groups.** `P.mapIso φ` is the image of `P` under an isomorphism of algebraic groups, and
  `Points.equivOfIso A φ` is the isomorphism between the groups of points. For example, a parabolic subgroup of the base
  change of the Levi quotient of `P` gives one of the Levi quotient of `P_K`. This is used for preimages over `F_v` in
  `Functoriality.Local.ParabolicInduction`.
* **Other cocharacters and conjugates.** The case `G = G'` is not stated separately. For the identity map it says that
  the induction does not depend on the cocharacter, but only on the subgroups `P` and `N`. For the conjugation by an
  element of `G(F)` it says that conjugate parabolic subgroups have isomorphic inductions.
-/

@[expose] public section

open CategoryTheory TauCeti Topology WithConv
open TauCeti.FiniteTypeCommHopfAlgCat (toBialgHom)
open scoped NNReal TauCeti.PointTopology

namespace Functoriality

namespace ParabolicSubgroup

/-! ### Isomorphisms between groups of points -/

section Transport

variable {F F' : Type} [Field F] [Field F'] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {G' : FiniteTypeCommHopfAlgCat.{0, 0} F'} {P : ParabolicSubgroup G} {P' : ParabolicSubgroup G'}
variable {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A]
variable {A' : Type} [CommRing A'] [Algebra F' A'] [TopologicalSpace A']
variable (e : Points G A ≃ₜ* Points G' A') (hP : ∀ x, x ∈ P.points A ↔ e x ∈ P'.points A')
  (hN : ∀ x, x ∈ P.unipotentPoints A ↔ e x ∈ P'.unipotentPoints A')

/-- The restriction of `e` to `P(A)`. -/
private noncomputable def pointsCongr : P.points A ≃ₜ* P'.points A' :=
  .mk' (e.toHomeomorph.subtype hP) fun p p' ↦ Subtype.ext (map_mul e (p : Points G A) p')

include hN in
/-- Two elements of `P(A)` have the same image in the Levi quotient exactly if this holds for their images under
`e`. -/
private theorem toLeviGroup_pointsCongr_eq_iff {p q : P.points A} :
    P'.toLeviGroup A' (pointsCongr e hP p) = P'.toLeviGroup A' (pointsCongr e hP q) ↔
      P.toLeviGroup A p = P.toLeviGroup A q := by
  rw [← div_eq_one, ← map_div, ← map_div, toLeviGroup_eq_one_iff, ← div_eq_one, ← map_div, toLeviGroup_eq_one_iff]
  exact (hN _).symm

/-- An isomorphism `e` between `G(A)` and `G'(A')` that identifies `P(A)` with `P'(A')` and `N(A)` with `N'(A')` induces
an isomorphism between the groups of points of the Levi quotients. -/
@[no_expose]
noncomputable def leviCongr : Points P.levi A ≃ₜ* Points P'.levi A' where
  toFun m := P'.toLeviGroup A' (pointsCongr e hP (P.ofLeviGroup A m))
  invFun m := P.toLeviGroup A ((pointsCongr e hP).symm (P'.ofLeviGroup A' m))
  left_inv m := by
    rw [← toLeviGroup_ofLeviGroup P m, ← toLeviGroup_pointsCongr_eq_iff e hP hN]
    simp only [ContinuousMulEquiv.apply_symm_apply, toLeviGroup_ofLeviGroup]
  right_inv m := by
    nth_rw 2 [← toLeviGroup_ofLeviGroup P' m]
    rw [← (pointsCongr e hP).apply_symm_apply (P'.ofLeviGroup A' m), toLeviGroup_pointsCongr_eq_iff e hP hN]
    exact P.toLeviGroup_ofLeviGroup _
  map_mul' m m' := by simp only [map_mul]
  continuous_toFun :=
    (P'.continuous_toLeviGroup A').comp ((pointsCongr e hP).continuous.comp (P.continuous_ofLeviGroup A))
  continuous_invFun :=
    (P.continuous_toLeviGroup A).comp ((pointsCongr e hP).symm.continuous.comp (P'.continuous_ofLeviGroup A'))

/-- The isomorphism `leviCongr` is compatible with the projections from `P(A)` and `P'(A')`. -/
theorem leviCongr_toLeviGroup (p : P.points A) :
    leviCongr e hP hN (P.toLeviGroup A p) = P'.toLeviGroup A' ⟨e p, (hP p).1 p.2⟩ :=
  (toLeviGroup_pointsCongr_eq_iff e hP hN).2 (P.toLeviGroup_ofLeviGroup _)

variable [IsTopologicalRing A] [LocallyCompactSpace A] [T1Space A] [IsTopologicalRing A'] [LocallyCompactSpace A']
  [T1Space A']
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ (Points P.levi A) V}
  {τ' : Representation ℂ (Points P'.levi A') V}
  (hτ : ∀ p : P.points A, τ (P.toLeviGroup A p) = τ' (P'.toLeviGroup A' ⟨e p, (hP p).1 p.2⟩))

include hN hτ in
/-- The transport `normalizedInductionTransport` in terms of functions. -/
theorem comp_mem_normalizedInduction_iff {f : Points G' A' → V} :
    f ∘ e ∈ P.normalizedInduction τ ↔ f ∈ P'.normalizedInduction τ' := by
  rw [mem_normalizedInduction_iff, mem_normalizedInduction_iff]
  refine and_congr ⟨fun ⟨U, hU⟩ ↦ ⟨U.comap e.symm e.symm.continuous, fun u hu ↦ e.surjective.forall.2 fun g ↦ ?_⟩,
    fun ⟨U, hU⟩ ↦ ⟨U.comap e e.continuous, fun u hu g ↦ ?_⟩⟩ ?_
  · simpa using hU _ hu g
  · exact (congrArg f (map_mul e g u)).trans (hU _ hu (e g))
  · refine (e.toEquiv.subtypeEquiv hP).forall_congr fun {p} ↦ e.toEquiv.forall_congr fun {g} ↦ ?_
    have h₁ : f (e (p * g)) = f (e p * e g) := congrArg f (map_mul e _ _)
    refine Eq.congr h₁ ?_
    rw [hτ, ← modulus_congr e hN (p' := ⟨e p, (hP p).1 p.2⟩) rfl]
    rfl

/-- **Transport of normalized induction.** Let `e` be an isomorphism between `G(A)` and `G'(A')` that identifies `P(A)`
with `P'(A')` and `N(A)` with `N'(A')`, and let `τ` and `τ'` be representations of the Levi quotients on the same space
that correspond to each other. Then the composition with `e` is an isomorphism from the induction of `τ'` to the
induction of `τ`. For a given `τ'` one can take the composition of `τ'` with `leviCongr` as `τ`. -/
noncomputable def normalizedInductionTransport :
    Representation.Equiv ((P'.normalizedInduction τ').toRepresentation.comp e.toMulEquiv.toMonoidHom)
      (P.normalizedInduction τ).toRepresentation :=
  .mk
    { toFun := fun f ↦ ⟨f.val ∘ e, (comp_mem_normalizedInduction_iff e hP hN hτ).2 f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f.val ∘ e.symm, (comp_mem_normalizedInduction_iff e hP hN hτ).1
        (by simp [Function.comp_assoc])⟩
      left_inv := fun f ↦ Subtype.ext (by simp [Function.comp_assoc])
      right_inv := fun f ↦ Subtype.ext (by simp [Function.comp_assoc]) }
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
      have h₁ := Representation.rightRegular_apply (k := ℂ) (e g) f.val (e x)
      have h₂ := Representation.rightRegular_apply (k := ℂ) g (f.val ∘ e) x
      exact h₁.trans ((congrArg f.val (map_mul e x g).symm).trans h₂.symm)

/-- The equivalence `normalizedInductionTransport e` is the composition with `e`. -/
@[simp]
theorem coe_normalizedInductionTransport_apply (f : P'.normalizedInduction τ') :
    (normalizedInductionTransport e hP hN hτ f : Points G A → V) = f.val ∘ e :=
  rfl

end Transport

end ParabolicSubgroup

/-! ### Isomorphisms of algebraic groups -/

section Iso

variable {F : Type} [Field F] {G G' : FiniteTypeCommHopfAlgCat.{0, 0} F}
variable {A : Type} [CommRing A] [Algebra F A]

/-- The composition with an isomorphism of algebraic groups and with its inverse is the identity on points. -/
private theorem mapDomain_inv_mapDomain_hom (φ : G' ≅ G) (x : Points G A) :
    BialgHom.mapDomain (toBialgHom φ.inv) (BialgHom.mapDomain (toBialgHom φ.hom) x) = x := by
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp, φ.inv_hom_id,
    FiniteTypeCommHopfAlgCat.toBialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]

variable [TopologicalSpace A]

variable (A) in
/-- An isomorphism from an algebraic group `G` to an algebraic group `G'` induces an isomorphism `G(A) ≃ G'(A)` of
topological groups. The isomorphism is given by the map `φ` from the functions on `G'` to the functions on `G`. -/
noncomputable def Points.equivOfIso (φ : G' ≅ G) : Points G A ≃ₜ* Points G' A where
  toFun := BialgHom.mapDomain (toBialgHom φ.hom)
  invFun := BialgHom.mapDomain (toBialgHom φ.inv)
  left_inv := by exact mapDomain_inv_mapDomain_hom φ
  right_inv := by exact mapDomain_inv_mapDomain_hom φ.symm
  map_mul' := map_mul _
  continuous_toFun := BialgHom.continuous_mapDomain _
  continuous_invFun := BialgHom.continuous_mapDomain _

/-- The isomorphism `equivOfIso φ` is the composition of points with `φ`. -/
theorem Points.equivOfIso_apply (φ : G' ≅ G) (x : Points G A) :
    Points.equivOfIso A φ x = BialgHom.mapDomain (toBialgHom φ.hom) x :=
  rfl

/-- The inverse of `equivOfIso φ` belongs to the inverse of `φ`. -/
theorem Points.equivOfIso_symm (φ : G' ≅ G) : (Points.equivOfIso A φ).symm = Points.equivOfIso A φ.symm :=
  rfl

namespace ParabolicSubgroup

/-- The image of the parabolic subgroup `P` under an isomorphism from `G` to an algebraic group `G'`, which is given by
the map `φ` from the functions on `G'` to the functions on `G`. -/
noncomputable def mapIso (P : ParabolicSubgroup G) (φ : G' ≅ G) : ParabolicSubgroup G' where
  cocharacter := P.cocharacter.comp (toBialgHom φ.hom)

variable {P : ParabolicSubgroup G} {φ : G' ≅ G} {x : Points G' A}

/-- The points of `P.mapIso φ` are the image of `P(A)` under the isomorphism `G(A) ≃ G'(A)`. -/
theorem mem_points_mapIso_iff : x ∈ (P.mapIso φ).points A ↔ (Points.equivOfIso A φ).symm x ∈ P.points A := by
  obtain ⟨y, rfl⟩ := (Points.equivOfIso A φ).surjective x
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (BialgHom.mem_parabolic_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso φ.hom).2 _ _).symm

/-- The points of the unipotent subgroup of `P.mapIso φ` are the image of `N(A)` under the isomorphism
`G(A) ≃ G'(A)`. -/
theorem mem_unipotentPoints_mapIso_iff :
    x ∈ (P.mapIso φ).unipotentPoints A ↔ (Points.equivOfIso A φ).symm x ∈ P.unipotentPoints A := by
  obtain ⟨y, rfl⟩ := (Points.equivOfIso A φ).surjective x
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (BialgHom.mem_unipotent_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso φ.hom).2 _ _).symm

/-- The points of the Levi subgroup of `P.mapIso φ` are the image of `M(A)` under the isomorphism `G(A) ≃ G'(A)`. -/
theorem mem_leviPoints_mapIso_iff :
    x ∈ (P.mapIso φ).leviPoints A ↔ (Points.equivOfIso A φ).symm x ∈ P.leviPoints A := by
  obtain ⟨y, rfl⟩ := (Points.equivOfIso A φ).surjective x
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (Cocharacter.mem_levi_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso φ.hom).2 _ _).symm

end ParabolicSubgroup

end Iso

namespace ParabolicSubgroup

/-! ### Extension of the base field -/

section BaseChange

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)
variable (K : Type) [Field K] [Algebra F K]

/-- **The Levi quotient of the base change** `P_K` is the base change of the Levi quotient of `P`. -/
noncomputable def leviBaseChangeIso : FiniteTypeCommHopfAlgCat.baseChange (K := K) P.levi ≅ (P.baseChange K).levi :=
  FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq P.leviIdeal _ (P.leviIdeal_baseChange K).symm

variable {A : Type} [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]

/-- The isomorphism `leviBaseChangeIso` is compatible with the projections from `P(A)` and `P_K(A)`. -/
theorem mapDomain_leviBaseChangeIso_toLeviGroup (p : P.points A) :
    BialgHom.mapDomain (toBialgHom (P.leviBaseChangeIso K).hom) ((P.baseChange K).toLeviGroup A
      ⟨AlgHom.baseChangePointsMulEquiv (K := K) (p : Points G A), P.baseChangePointsMulEquiv_mem_points_iff.2 p.2⟩) =
        AlgHom.baseChangePointsMulEquiv (K := K) (P.toLeviGroup A p) := by
  -- compare the images in the base change of `G`
  let π := FiniteTypeCommHopfAlgCat.mkQuotient G P.leviIdeal
  refine BialgHom.mapDomain_injective_of_surjective (toBialgHom (FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) π))
    (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj P.leviIdeal)) ?_
  have h₁ (m : Points P.levi A) : BialgHom.mapDomain (toBialgHom π) m = P.leviPointsMulEquiv A m :=
    (Points.coe_closedSubgroupMulEquiv_apply P.leviIdeal _ (fun _ ↦ P.mem_leviPoints_iff) m).symm
  have h₂ (m : Points (P.baseChange K).levi A) : BialgHom.mapDomain (toBialgHom
      (FiniteTypeCommHopfAlgCat.mkQuotient _ (P.baseChange K).leviIdeal)) m = (P.baseChange K).leviPointsMulEquiv A m :=
    (Points.coe_closedSubgroupMulEquiv_apply _ _ (fun _ ↦ (P.baseChange K).mem_leviPoints_iff) m).symm
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp,
    leviBaseChangeIso, FiniteTypeCommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom, h₂,
    leviPointsMulEquiv_toLeviGroup, coe_toLevi_baseChangePointsMulEquiv,
    FiniteTypeCommHopfAlgCat.toBialgHom_baseChangeMap, ← BialgHom.baseChangePointsMulEquiv_mapDomain, h₁,
    leviPointsMulEquiv_toLeviGroup]

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T1Space A]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (Points (FiniteTypeCommHopfAlgCat.baseChange (K := K) P.levi) A) V)

/-- **Normalized induction and base change.** Let `P_K` be the base change of `P` to a field `K` over `F`, let `A` be a
topological `K`-algebra, and let `σ` be a representation of the points of the base change of the Levi quotient `M` of
`P`. As a representation of the points of the Levi quotient of `P_K` it has an induction to `G_K(A)`, and as a
representation of `M(A)` it has an induction to `G(A)`. The composition with the isomorphism `G(A) ≃ G_K(A)` identifies
the two. -/
noncomputable def normalizedInductionBaseChangeEquiv :
    Representation.Equiv (((P.baseChange K).normalizedInduction
        (σ.comp (Points.equivOfIso A (P.leviBaseChangeIso K)).toMonoidHom)).toRepresentation.comp
        (PointTopology.baseChangePointsContinuousMulEquiv (k := F) (K := K) (A := G.obj) (R := A)).toMonoidHom)
      (P.normalizedInduction (σ.comp (PointTopology.baseChangePointsContinuousMulEquiv (k := F) (K := K)
        (A := P.levi.obj) (R := A)).toMonoidHom)).toRepresentation :=
  have he (H : FiniteTypeCommHopfAlgCat.{0, 0} F) (x : Points H A) :
      PointTopology.baseChangePointsContinuousMulEquiv (K := K) x = AlgHom.baseChangePointsMulEquiv (K := K) x :=
    PointTopology.baseChangePointsContinuousMulEquiv_apply x
  normalizedInductionTransport (P := P) (P' := P.baseChange K) PointTopology.baseChangePointsContinuousMulEquiv
    (fun x ↦ by rw [he, baseChangePointsMulEquiv_mem_points_iff])
    (fun x ↦ by rw [he, baseChangePointsMulEquiv_mem_unipotentPoints_iff]) fun p ↦ by
      simp only [he]
      exact congrArg σ ((he P.levi _).trans (P.mapDomain_leviBaseChangeIso_toLeviGroup K p).symm)

/-- The equivalence `normalizedInductionBaseChangeEquiv` is the composition with the isomorphism `G(A) ≃ G_K(A)`. -/
theorem coe_normalizedInductionBaseChangeEquiv_apply (f : (P.baseChange K).normalizedInduction
    (σ.comp (Points.equivOfIso A (P.leviBaseChangeIso K)).toMonoidHom)) :
    (P.normalizedInductionBaseChangeEquiv K σ f : Points G A → V) =
      f.val ∘ PointTopology.baseChangePointsContinuousMulEquiv (K := K) :=
  rfl

end BaseChange

end ParabolicSubgroup

end Functoriality
