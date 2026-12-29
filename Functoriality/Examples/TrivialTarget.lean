/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.SplitTorus
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Torus
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.RepresentationTheory.Irreducible

/-!
# The main theorem for the trivial target group

Let `H` be the trivial group over `F`: all functions on it are constant, that is, `algebraMap F H.obj` is surjective.
Then the conclusion of the main theorem can be checked by hand. This uses every definition in the statement of the main
theorem, so this file is a test of these definitions. It does not test the normalizations (the square root of the
modulus character, the geometric Frobenius), because all characters that occur here are trivial.

* `isFunctorialLift_trivial`: the trivial representation of `H(𝔸) = 1` on `ℂ` is a functorial lift of `π` along `r`.
  Here `G`, the L-homomorphism `r : ^LG → ^LH` and the data of `H` (absolute root datum, dual group, pinned form) are
  arbitrary, and `π` is any representation of `G(𝔸)` that has a Satake parameter at every good place.
* `langlands_functoriality_of_trivial_target`: the same in the form of the main theorem.
* `langlands_functoriality_of_trivial_groups`: if `G` is trivial as well, then the main theorem holds without a further
  hypothesis on `π`.

The hypothesis on `π` is the field `IsFunctorialLift.exists_parameter`. It is a statement about `G` and `π`, because the
good places do not depend on the trivial group `H` or on `r` (`isGoodPlace_iff_of_trivial_target`). For automorphic `π`
it is always true (`IsGoodPlace.exists_isSatakeParameterAt`), so the main theorem for the trivial target group holds
without it. This is `langlands_functoriality_to_trivialGroup` in `Functoriality.Examples.MainTheoremToTori`.

## The proof

* *Dual group.* The root datum of `H` has rank zero. So the maximal torus of the dual group is trivial, and there are no
  roots. A connected reductive group without roots is equal to its maximal torus, hence `Ĥ = 1`
  (`DualGroup.algebraMap_surjective`). The L-group of `H` is the Weil group, and `r` is the projection to it.
* *Automorphic forms.* All functions on `H(𝔸) = 1` are automorphic forms, and evaluation at `1` identifies the space of
  these functions with `ℂ`.
* *Satake parameters.* The local component at `v` is the trivial representation of `H(F_v) = 1` on `ℂ`. Every subgroup
  of `H(F_v)` is hyperspecial, because the split torus of rank zero over the integers is a reductive model. The group
  `H` is its own Borel subgroup, and the principal series is the space of functions on `H(F_v)`. So the Satake
  parameter over a geometric Frobenius element `Φ` is `Φ` itself (`isSatakeParameterAt_iff_of_trivial_group`). The
  parameters of `π` lie over `Φ`, and `r` sends them to `Φ`.

## The theorem is not empty

The trivial group has an absolute root datum (`exists_absoluteRootData_of_algebraMap_surjective`), each of them has a
dual group (`DualGroup.nonempty_of_algebraMap_surjective`), and there is a pinned form
(`PinnedForm.nonempty_of_algebraMap_surjective`). For every `G` there is an L-homomorphism `r`
(`LHom.exists_apply_eq_inr`). A place is good as soon as `G` and `π` are unramified there
(`isGoodPlace_iff_of_trivial_target`). If `G` is trivial as well, then the trivial representation is an automorphic `π`,
and all places are good (`goodPlaces_eq_univ_of_trivial_groups`).
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct
open scoped PlaceCompletionExtension SemidirectProduct

namespace Functoriality

/-! ### Groups on which all functions are constant -/

section Constants

variable {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- If all functions on a group are constant, then zero is the only function that vanishes at the identity. -/
private theorem augmentation_eq_bot (h : Function.Surjective (algebraMap R A)) : HopfIdeal.augmentation R A = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := h x
  rw [HopfIdeal.mem_augmentation, Bialgebra.counit_algebraMap] at hx
  rw [hx, map_zero]
  exact zero_mem _

/-- The trivial group has only one point. -/
private theorem subsingleton_points (B : Type*) [CommRing B] [Algebra R B] (h : Function.Surjective (algebraMap R A)) :
    Subsingleton (WithConv (A →ₐ[R] B)) :=
  AlgHom.subsingleton_withConv_of_augmentation_eq_bot (augmentation_eq_bot h)

/-- The trivial group has only one closed subgroup. -/
private theorem subsingleton_hopfIdeal (h : Function.Surjective (algebraMap R A)) : Subsingleton (HopfIdeal R A) :=
  subsingleton_of_forall_eq ⊥ fun I ↦ eq_bot_iff.2 (I.le_augmentation.trans_eq (augmentation_eq_bot h))

/-- The base change of the trivial group is trivial. -/
private theorem surjective_algebraMap_baseChange {R A : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring A] [Algebra R A] (h : Function.Surjective (algebraMap R A)) :
    Function.Surjective (algebraMap S (S ⊗[R] A)) :=
  Algebra.TensorProduct.includeLeft_surjective S S h

/-- The trivial group is the split torus of rank zero. -/
private noncomputable def isoSplitTorus {K : Type} [Field K] {A : FiniteTypeCommHopfAlgCat.{0, 0} K}
    (h : Function.Surjective (algebraMap K A.obj)) :
    A ≅ DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{0} (Fin 0))) :=
  ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (HopfIdeal.counitBialgEquivOfAugmentationEqBot (augmentation_eq_bot h))) ≪≫ (rankZeroSplitTorusIso K).symm

/-- The trivial group is a torus. -/
private theorem torus_of_surjective {K : Type} [Field K] {A : FiniteTypeCommHopfAlgCat.{0, 0} K}
    (h : Function.Surjective (algebraMap K A.obj)) : torusCommHopfAlgProperty K A :=
  splitTorusCommHopfAlgProperty.torus K _ ((splitTorusCommHopfAlgProperty K).prop_of_iso
    (isoSplitTorus h).symm (SplitTorus.splitTorus_coordinateRing K _))

variable {K : Type} [Field K] {A : _root_.CommHopfAlgCat.{0} K} [Algebra.FiniteType K A]

/-- The only closed subgroup of the trivial group, the group itself, is a Borel subgroup. -/
private theorem isBorelOver (h : Function.Surjective (algebraMap K A)) (I : HopfIdeal K A) : I.IsBorelOver K A := by
  -- over the algebraic closure there is a Borel subgroup, and there is only one closed subgroup
  let E := AlgebraicClosure K
  let AE := FiniteTypeCommHopfAlgCat.baseChange (K := E) (.of K A)
  have hE : Function.Surjective (algebraMap E AE.obj) := surjective_algebraMap_baseChange E h
  have := subsingleton_hopfIdeal hE
  obtain ⟨J, -, hJ⟩ := HopfIdeal.exists_isBorelOverAlgClosed_le_of_torus AE
    (HopfIdeal.isMaximalTorus_bot (torus_of_surjective hE)).torus
  obtain rfl := Subsingleton.elim J (CommHopfAlgCat.baseChangeHopfIdeal (K := E) I)
  exact ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange K A I).mpr hJ).isBorelOver

/-- The trivial group has exactly one pinning. -/
private theorem nonempty_unique_pinning [Algebra.Smooth K A] (h : Function.Surjective (algebraMap K A)) :
    Nonempty (Unique (Pinning K A 0)) := by
  have hT := torus_of_surjective (A := .of K A) h
  have := hT.isCocomm
  have := subsingleton_hopfIdeal h
  let e := isoSplitTorus (A := .of K A) h
  let T : SplitMaximalTorus K A 0 :=
    { coordinateMap := e.hom.hom
      surjective := (ConcreteCategory.bijective_of_isIso e.hom).2
      maximal := fun E _ _ _ ↦ by
        rw [Subsingleton.elim (HopfIdeal.kerOfSurjective _ _) ⊥]
        exact HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot hT E }
  refine ⟨⟨⟨{
    reductive := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hT.reductive
    torus := T
    borel := ⊥
    isBorel := isBorelOver h ⊥
    borel_le_torus := bot_le
    rootSpaceEquiv := fun α ↦ absurd α.2 (T.not_isSimpleRoot_of_isCocomm _ _) }⟩, fun P ↦ ?_⟩⟩
  -- a homomorphism is determined by the constants, and there are no simple roots
  refine Pinning.ext_rootVector (SplitMaximalTorus.ext (_root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_)))
    (Subsingleton.elim _ _) fun α hα ↦ absurd hα (P.torus.not_isSimpleRoot_of_isCocomm _ _)
  obtain ⟨c, rfl⟩ := h a
  exact (AlgHomClass.commutes P.torus.coordinateMap.hom c).trans (AlgHomClass.commutes T.coordinateMap.hom c).symm

end Constants

/-! ### The data of the trivial group -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}

/-- The trivial group has an absolute root datum. -/
theorem exists_absoluteRootData_of_algebraMap_surjective (hH : Function.Surjective (algebraMap F H.obj)) :
    ∃ (ι X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y), Nonempty (AbsoluteRootData H ι X Y) :=
  ⟨_, _, _, _, _, AbsoluteRootData.nonempty_of_torus (torus_of_surjective hH)⟩

/-- The trivial group has no nonzero cocharacters. -/
private theorem subsingleton_cocharacters (D' : AbsoluteRootData H ι' X' Y')
    (hH : Function.Surjective (algebraMap F H.obj)) : Subsingleton Y' :=
  have := D'.subsingleton_of_algebraMap_surjective hH
  D'.rootDatum.flip.toLinearMap.toPerfPair.toEquiv.subsingleton

/-- Every absolute root datum of the trivial group has a dual group. -/
theorem DualGroup.nonempty_of_algebraMap_surjective (D' : AbsoluteRootData H ι' X' Y')
    (hH : Function.Surjective (algebraMap F H.obj)) : Nonempty (DualGroup D') := by
  have := subsingleton_cocharacters D' hH
  have := D'.subsingleton_of_algebraMap_surjective hH
  have : IsEmpty ι' := ⟨fun i ↦ D'.rootDatum.ne_zero i (Subsingleton.elim _ _)⟩
  have h : Function.Surjective (algebraMap ℂ (_root_.CommHopfAlgCat.of ℂ ℂ)) := fun x ↦ ⟨x, rfl⟩
  have := (torus_of_surjective (A := .of ℂ ℂ) h).isCocomm
  obtain ⟨_⟩ := nonempty_unique_pinning h
  let _ : Unique Y' := uniqueOfSubsingleton 0
  exact ⟨{
    coord := .of ℂ ℂ
    rank := 0
    pinning := default
    charEquiv := AddEquiv.ofUnique
    isSimpleRoot_iff := fun y ↦ iff_of_false (SplitMaximalTorus.not_isSimpleRoot_of_isCocomm _ _ _) (by simp)
    reflection_mem_weylGroup := isEmptyElim
    action := 1
    isOpen_ker_action := by simp
    comapOfIso_action := fun σ ↦ Subsingleton.elim _ _ }⟩

/-- The trivial group has a pinned form. -/
theorem PinnedForm.nonempty_of_algebraMap_surjective (hH : Function.Surjective (algebraMap F H.obj)) :
    Nonempty (PinnedForm k H) := by
  have hk : Function.Surjective (algebraMap k (_root_.CommHopfAlgCat.of k k)) := fun x ↦ ⟨x, rfl⟩
  obtain ⟨_⟩ := nonempty_unique_pinning hk
  -- both groups are trivial over the algebraic closure
  let e : AlgebraicClosure F ⊗[k] k ≃ₐc[AlgebraicClosure F] AlgebraicClosure F ⊗[F] H.obj :=
    (HopfIdeal.counitBialgEquivOfAugmentationEqBot (augmentation_eq_bot (surjective_algebraMap_baseChange _ hk))).trans
      (HopfIdeal.counitBialgEquivOfAugmentationEqBot
        (augmentation_eq_bot (surjective_algebraMap_baseChange _ hH))).symm
  have he (a : k) : e (1 ⊗ₜ a) = 1 ⊗ₜ algebraMap F H.obj (algebraMap k F a) := by
    have h : (1 : AlgebraicClosure F) ⊗ₜ[k] a = algebraMap (AlgebraicClosure F) _ (algebraMap k _ a) :=
      (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
    rw [h, AlgHomClass.commutes, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, ← IsScalarTower.algebraMap_apply]
    rfl
  have hσ (σ : Gal(AlgebraicClosure F/F)) (x : H.obj) : σ • ((1 : AlgebraicClosure F) ⊗ₜ[F] x) = 1 ⊗ₜ x := by simp
  exact ⟨{
    split := .of k k
    rank := 0
    pinning := default
    action := 1
    isOpen_ker_action := by simp
    exists_reindex := fun _ ↦ ⟨.refl _, Subsingleton.elim _ _⟩
    equiv := e
    equiv_mem_range := fun a ↦ ⟨1 ⊗ₜ algebraMap F H.obj (algebraMap k F a), by rw [he]; simp⟩
    smul_equiv := fun σ a ↦ by
      rw [he]
      exact (hσ σ _).trans (he a).symm }⟩

/-! ### The dual group is trivial -/

/-- A connected reductive group without roots, over a field of characteristic zero, is equal to its maximal torus,
because both have the same Lie algebra. -/
private theorem injective_coordinateMap {K : Type} [Field K] [CharZero K] {A : _root_.CommHopfAlgCat.{0} K}
    [Algebra.FiniteType K A] {r : ℕ} (hA : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K A))
    (T : SplitMaximalTorus K A r) (hT : Derivation.nontrivialAdjointWeights T.coordinateMap.hom = ∅) :
    Function.Injective T.coordinateMap.hom := by
  rw [← HopfIdeal.kerOfSurjective_eq_bot_iff _ T.surjective, ← T.definingIdeal_eq_kerOfSurjective]
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero hA.geometricallyConnected _ (eq_top_iff.2 fun d _ ↦ ?_)
  rw [Derivation.nontrivialAdjointWeights_eq_empty_iff] at hT
  have h := (T.mem_adjointWeightSpace_one_iff hA (x := Derivation.cotangentLinearEquiv.symm d)).1
    (hT ▸ Submodule.mem_top)
  rwa [LinearEquiv.apply_symm_apply] at h

/-- **The dual group of the trivial group is trivial**: all functions on it are constant. -/
theorem DualGroup.algebraMap_surjective (Hd : DualGroup D') (hH : Function.Surjective (algebraMap F H.obj)) :
    Function.Surjective (algebraMap ℂ Hd.coord) := by
  -- the maximal torus of the pinning has no nontrivial characters, so there are no roots
  have := subsingleton_cocharacters D' hH
  have := Hd.charEquiv.symm.toEquiv.subsingleton
  have hT : Derivation.nontrivialAdjointWeights Hd.pinning.torus.coordinateMap.hom = ∅ :=
    Set.eq_empty_of_forall_notMem fun α hα ↦
      ((Derivation.mem_nontrivialAdjointWeights ..).1 hα).1 (Subsingleton.elim (α := _ →₀ ℤ) α.toAdd 0)
  have hinj := injective_coordinateMap Hd.pinning.reductive.reductiveCommHopfAlgProperty _ hT
  -- so the functions on the dual group are functions on the trivial torus
  let e := MonoidAlgebra.bialgEquivOfSubsingleton (R := ℂ) (SplitTorus.characterGroup (ULift.{0} (Fin Hd.rank))).obj
  refine fun a ↦ ⟨e (Hd.pinning.torus.coordinateMap.hom a), hinj (EquivLike.injective e ?_)⟩
  rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.algebraMap_self_apply]

/-! ### Representations of the trivial group -/

section Representations

variable {A V W : Type} [Group A] [Subsingleton A] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Every representation of the trivial group is trivial. -/
private theorem isTrivial_of_subsingleton (ρ : Representation ℂ A V) : ρ.IsTrivial :=
  ⟨fun g ↦ by rw [Subsingleton.elim g 1, map_one]; rfl⟩

/-- Every linear map between representations of the trivial group is an intertwining map. -/
private def intertwiningMap (ρ : Representation ℂ A V) (σ : Representation ℂ A W) (f : V →ₗ[ℂ] W) :
    ρ.IntertwiningMap σ :=
  ⟨f, fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩

/-- Every linear quotient of a representation of the trivial group is a quotient representation. -/
private theorem exists_surjective_intertwiningMap (ρ : Representation ℂ A V) (σ : Representation ℂ A W) {f : V →ₗ[ℂ] W}
    (hf : Function.Surjective f) :
    ∃ g : (⊤ : Subrepresentation ρ).toRepresentation.IntertwiningMap σ, Function.Surjective g :=
  ⟨intertwiningMap _ _ (f ∘ₗ Submodule.subtype ⊤), fun w ↦ (hf w).imp' (⟨·, Submodule.mem_top⟩) fun _ h ↦ h⟩

end Representations

/-- Every subgroup of the local points of the trivial group is hyperspecial, because the split torus of rank zero over
the integers is a reductive model. -/
private theorem isHyperspecial (hH : Function.Surjective (algebraMap F H.obj)) (v : Place k F)
    (K : Subgroup (Points H v.Completion)) : IsHyperspecial H v K := by
  let O := v.completionPlace.integers
  have hv := surjective_algebraMap_baseChange v.Completion hH
  have := subsingleton_points v.Completion hv
  let 𝒢 : IntegralModel.SmoothModel O v.Completion (localGroup H v) :=
    { coord := DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{0} (Fin 0)))
      smooth := SplitTorus.algebraSmooth_coordinateRing O _
      genericFiberIso := DiagonalizableGroup.baseChangeCoordinateRingIso O v.Completion _ ≪≫ (isoSplitTorus hv).symm }
  exact (IntegralModel.isHyperspecialSubgroup_iff O _).2 ⟨𝒢,
    IntegralModel.SmoothModel.isReductive_of_reductiveCommHopfAlgPropertyOver
      (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing O 0), Subsingleton.elim _ _⟩

variable [IsGlobalFunctionField k F] {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A Satake parameter lies over the geometric Frobenius element. -/
private theorem IsSatakeParameterAt.right_eq {π : Representation ℂ (Points G (Adele k F)) V} {v : Place k F}
    {Φ : GeometricFrobenius v} {x : Gd.LGroup k} (hx : IsSatakeParameterAt Gd π Φ x) : x.right = Φ.element := by
  obtain ⟨_, _, _, _, -, -, _, _, _, -, -, -, ⟨g, rfl⟩, -⟩ := hx
  simp

/-- **The Satake parameters of the trivial group.** At every place and for every nonzero representation they are the
elements of the L-group over the geometric Frobenius element. There is exactly one, because the dual group is
trivial. -/
theorem isSatakeParameterAt_iff_of_trivial_group (hH : Function.Surjective (algebraMap F H.obj)) [Nontrivial V]
    (π : Representation ℂ (Points H (Adele k F)) V) {v : Place k F} (Φ : GeometricFrobenius v) {x : Hd.LGroup k} :
    IsSatakeParameterAt Hd π Φ x ↔ x.right = Φ.element := by
  refine ⟨fun hx ↦ hx.right_eq, fun hx ↦ ?_⟩
  have := subsingleton_points v.Completion hH
  have := subsingleton_points ℂ (Hd.algebraMap_surjective hH)
  have := isTrivial_of_subsingleton (rightTranslation (Points H v.Completion))
  -- the local component is the trivial representation on `ℂ`, embedded by a nonzero vector `w`
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  refine ⟨ℂ, inferInstance, inferInstance, .trivial ℂ _ ℂ, ⟨inferInstance, inferInstance,
    intertwiningMap _ _ (LinearMap.toSpanSingleton ℂ V w),
      fun h ↦ hw ((one_smul ℂ w).symm.trans (DFunLike.congr_fun h 1))⟩,
    ⟨⊤, isHyperspecial hH v _, 1, one_ne_zero, fun _ _ ↦ rfl⟩, ?_⟩
  -- it is a quotient of the principal series of the trivial character of `B = H`, by evaluation at `1`
  refine ⟨⊥, 1, 1, isBorelOver (surjective_algebraMap_baseChange v.Completion hH) ⊥, fun _ _ _ _ ↦ rfl,
    ⟨⊤, exists_surjective_intertwiningMap _ _ (f := LinearMap.proj 1 ∘ₗ (principalSeries ⊥ 1).toSubmodule.subtype)
      fun c ↦ ⟨⟨fun _ ↦ c, Representation.IsSmooth.mem_smoothVectors _, fun b g ↦ ?_⟩, rfl⟩⟩,
    ⟨1, SemidirectProduct.ext (Subsingleton.elim _ _) (by simp [hx])⟩, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  obtain rfl := Subsingleton.elim b 1
  simp

/-! ### The main theorem -/

/-- **The main theorem for the trivial target group**, with the lift: the trivial representation of `H(𝔸) = 1` on `ℂ` is
a functorial lift of every representation `π` that has a Satake parameter at every good place. -/
theorem isFunctorialLift_trivial (hH : Function.Surjective (algebraMap F H.obj)) (P : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V)
    (hπ : ∀ v ∈ goodPlaces r π, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    IsFunctorialLift P r π (Representation.trivial ℂ (Points H (Adele k F)) ℂ) where
  isAutomorphic := by
    have := subsingleton_points (Adele k F) hH
    have := isTrivial_of_subsingleton (rightTranslation (Points H (Adele k F)))
    -- all functions on `H(𝔸) = 1` are automorphic forms, and `ℂ` is their quotient by evaluation at `1`
    exact ⟨inferInstance, ⊤, fun φ _ ↦ ⟨fun _ _ ↦ congrArg φ (Subsingleton.elim _ _), inferInstance⟩,
      exists_surjective_intertwiningMap _ _ (f := LinearMap.proj 1) fun c ↦ ⟨fun _ ↦ c, rfl⟩⟩
  isAdmissible := inferInstance
  exists_fixed := ⟨1, one_ne_zero, fun _ _ ↦ rfl⟩
  exists_parameter := hπ
  map_parameter _ _ Φ x hx :=
    (isSatakeParameterAt_iff_of_trivial_group hH _ Φ).2 ((r.right_apply x).trans hx.right_eq)

/-- **The main theorem for the trivial target group.** This is the conclusion of the main theorem. The representation
`π` need not be automorphic, but it is a hypothesis that it has a Satake parameter at every good place. -/
theorem langlands_functoriality_of_trivial_target (hH : Function.Surjective (algebraMap F H.obj)) (P : PinnedForm k H)
    (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    (hπ : ∀ v ∈ goodPlaces r π, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLift P r π π' :=
  ⟨ℂ, _, _, _, isFunctorialLift_trivial hH P r π hπ⟩

/-- **The main theorem for two trivial groups.** There is no further hypothesis, because an automorphic representation
of the trivial group has Satake parameters. -/
theorem langlands_functoriality_of_trivial_groups (hG : Function.Surjective (algebraMap F G.obj))
    (hH : Function.Surjective (algebraMap F H.obj)) (P : PinnedForm k H) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      IsFunctorialLift P r π π' :=
  have := hπ.irreducible.nontrivial
  langlands_functoriality_of_trivial_target hH P r π fun _ _ Φ ↦
    ⟨SemidirectProduct.inr Φ.element, (isSatakeParameterAt_iff_of_trivial_group hG π Φ).2 rfl⟩

/-! ### The theorem is not empty -/

/-- For all `G` and `H` there is an L-homomorphism, the projection of `^LG` to the Weil group followed by the inclusion
of the Weil group in `^LH`. -/
theorem LHom.exists_apply_eq_inr (Gd : DualGroup D) (Hd : DualGroup D') :
    ∃ r : LHom k Gd Hd, ∀ x, r.toMonoidHom x = SemidirectProduct.inr x.right :=
  ⟨{
    toMonoidHom := SemidirectProduct.inr.comp SemidirectProduct.rightHom
    continuous_toFun := SemidirectProduct.continuous_inr.comp SemidirectProduct.continuous_right
    right_apply := fun _ ↦ rfl
    exists_bialgHom := ⟨(Bialgebra.unitBialgHom ℂ Gd.coord).comp (Bialgebra.counitBialgHom ℂ Hd.coord), fun g ↦ by
      rw [BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, map_one]
      exact map_one _⟩
    isSemisimple := fun w ↦ Langlands.LGroup.isSemisimple_inr w }, fun _ ↦ rfl⟩

/-- The trivial group is unramified at every place. -/
theorem IsUnramifiedAt.of_algebraMap_surjective (D' : AbsoluteRootData H ι' X' Y')
    (hH : Function.Surjective (algebraMap F H.obj)) (v : Place k F) : IsUnramifiedAt D' v where
  exists_isBorelOver := ⟨⊥, isBorelOver (surjective_algebraMap_baseChange v.Completion hH) ⊥⟩
  galoisAction_eq_one w _ := by
    have := D'.subsingleton_of_algebraMap_surjective hH
    exact RootPairing.Equiv.weightHom_injective _ (Subsingleton.elim _ _)

/-- If the target group is trivial, then a place is good as soon as `G` and `π` are unramified there: the conditions on
the target group and on the L-homomorphism hold at every place. -/
theorem isGoodPlace_iff_of_trivial_target (hH : Function.Surjective (algebraMap F H.obj)) (r : LHom k Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (v : Place k F) :
    IsGoodPlace r π v ↔ IsUnramifiedAt D v ∧ ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
      ∃ x ≠ 0, ∀ g ∈ K, π (Points.ofLocal G v g) x = x := by
  have := subsingleton_points ℂ (Hd.algebraMap_surjective hH)
  exact ⟨fun h ↦ ⟨h.source, h.exists_fixed⟩, fun h ↦ ⟨h.1, IsUnramifiedAt.of_algebraMap_surjective D' hH v,
    fun w _ ↦ SemidirectProduct.ext (Subsingleton.elim _ _) (r.right_apply _), h.2⟩⟩

/-- If both groups are trivial, then **all places are good**. -/
theorem goodPlaces_eq_univ_of_trivial_groups (hG : Function.Surjective (algebraMap F G.obj))
    (hH : Function.Surjective (algebraMap F H.obj)) (r : LHom k Gd Hd) [Nontrivial V]
    (π : Representation ℂ (Points G (Adele k F)) V) : goodPlaces r π = Set.univ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine Set.eq_univ_of_forall fun v ↦ (isGoodPlace_iff_of_trivial_target hH r π v).2
    ⟨IsUnramifiedAt.of_algebraMap_surjective D hG v, ⊥, isHyperspecial hG v ⊥, x, hx, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_bot.1 hg, map_one, map_one]
  rfl

end Functoriality
