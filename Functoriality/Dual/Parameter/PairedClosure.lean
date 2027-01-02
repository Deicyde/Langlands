/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.CyclicClosure
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Image
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.SupDisjoint
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# Reductive closure of the target of a Weil-parameter change

This file proves the algebraic target-closure argument of Proposition 2.5, Step 2 of
liuxiv:2612.0205v2, pp. 15–16, from the Step 1 homomorphisms in a common finite-component
model. It does not construct those homomorphisms or transport the coefficient fields.

The paired-image closure need not be a direct product: its unipotent radical maps trivially
to both projection images. A closed-graph argument then passes to the actual target closure
without assuming that the regular formula is a group homomorphism on the ambient product.
We use characteristic zero and do not assume that a semisimple cyclic closure is connected.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv

namespace Functoriality

universe u

variable {K : Type u} [Field K]

/-- The image of the closure of a subgroup under an algebraic group morphism is cut out by the
vanishing ideal of the image of the subgroup. This states scheme-theoretic dominance on the image
closure rather than pointwise surjectivity of the original subgroup. -/
private theorem ker_restrictToClosure (A B : FiniteTypeCommHopfAlgCat.{u, u} K)
    (f : A.obj ⟶ B.obj) (T : Subgroup (WithConv (B →ₐ[K] K))) :
    HopfIdeal.ker (f ≫ CommHopfAlgCat.mkQuotient B.obj (HopfIdeal.vanishingIdeal T)).hom =
      HopfIdeal.vanishingIdeal (T.map (BialgHom.mapDomain f.hom)) := by
  rw [CommHopfAlgCat.ker_comp_mkQuotient]
  ext x
  rw [HopfIdeal.mem_comap, HopfIdeal.mem_vanishingIdeal, HopfIdeal.mem_vanishingIdeal]
  constructor
  · intro h g
    rcases g with ⟨_, p, hp, rfl⟩
    simpa only [BialgHom.mapDomain_apply_apply] using h ⟨p, hp⟩
  · intro h p
    have h' := h ⟨_, Subgroup.mem_map_of_mem _ p.property⟩
    simpa only [BialgHom.mapDomain_apply_apply] using h'

variable [IsAlgClosed K] [CharZero K]

/-- The image of the unipotent radical in a linearly reductive projection image is trivial. -/
private theorem comap_radical_eq_augmentation (A B : FiniteTypeCommHopfAlgCat.{u, u} K)
    (f : A.obj ⟶ B.obj) (h : linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.image f)) :
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal B).comap f.hom = HopfIdeal.augmentation K A := by
  let D := FiniteTypeCommHopfAlgCat.quotient A (HopfIdeal.ker f.hom)
  let : IsReduced D := HopfAlgebra.isReduced_of_charZero K D
  have hD : linearlyReductiveCommHopfAlgProperty K D.obj := h
  have hker := FiniteTypeCommHopfAlgCat.kernelHopfIdeal_le_unipotentRadicalDefiningIdeal_of_eq_augmentation
    B D hD.unipotentRadicalDefiningIdeal_eq_augmentation (CommHopfAlgCat.imageι f)
      (CommHopfAlgCat.imageι_injective f)
  rw [CommHopfAlgCat.kernelHopfIdeal_imageι, CommHopfAlgCat.kernelHopfIdeal_def, HopfIdeal.map_le_iff] at hker
  exact le_antisymm (HopfIdeal.le_augmentation K A _) (fun _ hx ↦ HopfIdeal.mem_comap.mpr (hker hx))

/-- If both projections of a subgroup have linearly reductive Zariski closures, the closure of
the paired image itself is linearly reductive. It can have any relation between its factors. -/
theorem linearlyReductive_pairedClosure (A C : FiniteTypeCommHopfAlgCat.{u, u} K)
    (T : Subgroup (WithConv (FiniteTypeCommHopfAlgCat.tensorProduct A C →ₐ[K] K)))
    (hA : linearlyReductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient A
      (HopfIdeal.vanishingIdeal (T.map (BialgHom.mapDomain (A := K) (H₁ := A)
        (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
        (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeLeft A C)))))).obj)
    (hC : linearlyReductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient C
      (HopfIdeal.vanishingIdeal (T.map (BialgHom.mapDomain (A := K) (H₁ := C)
        (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
        (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeRight A C)))))).obj) :
    linearlyReductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.tensorProduct A C) (HopfIdeal.vanishingIdeal T)).obj := by
  let P := FiniteTypeCommHopfAlgCat.tensorProduct A C
  let B := FiniteTypeCommHopfAlgCat.quotient P (HopfIdeal.vanishingIdeal T)
  let q : P.obj ⟶ B.obj := CommHopfAlgCat.mkQuotient P.obj (HopfIdeal.vanishingIdeal T)
  let f := (FiniteTypeCommHopfAlgCat.includeLeft A C).hom
  let g := (FiniteTypeCommHopfAlgCat.includeRight A C).hom
  have hf : linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.image (f ≫ q)) := by
    change linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.quotient A.obj (HopfIdeal.ker (f ≫ q).hom))
    rw [ker_restrictToClosure A P f T]
    exact hA
  have hg : linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.image (g ≫ q)) := by
    change linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.quotient C.obj (HopfIdeal.ker (g ≫ q).hom))
    rw [ker_restrictToClosure C P g T]
    exact hC
  let U := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal B
  let J : HopfIdeal K P := U.comap q.hom
  have hJ : J = HopfIdeal.augmentation K P := by
    apply HopfIdeal.eq_augmentation_of_comap_includeLeft_of_comap_includeRight (H := A) (K := C) J
    · have hh := comap_radical_eq_augmentation A B (f ≫ q) hf
      ext x
      simpa only [J, U, HopfIdeal.mem_comap, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
        using SetLike.ext_iff.mp hh x
    · have hh := comap_radical_eq_augmentation C B (g ≫ q) hg
      ext x
      simpa only [J, U, HopfIdeal.mem_comap, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
        using SetLike.ext_iff.mp hh x
  have hU : U = HopfIdeal.augmentation K B := by
    ext x
    obtain ⟨p, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective P.obj (HopfIdeal.vanishingIdeal T) x
    simpa only [J, HopfIdeal.mem_comap, HopfIdeal.mem_augmentation, CoalgHomClass.counit_comp_apply]
      using SetLike.ext_iff.mp hJ p
  let : IsReduced B := HopfIdeal.isReduced_quotient_vanishingIdeal T
  exact (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed B).2
    (B.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation hU)

omit [CharZero K] in
/-- Projection onto a semisimple element's cyclic subgroup supplies a linearly reductive factor,
without a neatness or a connectedness hypothesis. -/
private theorem linearlyReductive_cyclicClosure (D : FiniteTypeCommHopfAlgCat.{u, u} K)
    {a : WithConv (D →ₐ[K] K)} (ha : HopfAlgebra.IsSemisimplePoint a) :
    linearlyReductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient D (HopfIdeal.vanishingIdeal (Subgroup.zpowers a))).obj := by
  apply (linearlyReductiveCommHopfAlgProperty_iff K _).2
  exact (Coalgebra.isLinearlyReductive_iff_of_coalgEquiv K
    (HopfAlgebra.eigenvalueSubgroupBialgEquiv ha).toCoalgEquiv).1
      ((linearlyReductiveCommHopfAlgProperty_iff K _).1
        (linearlyReductiveCommHopfAlgProperty_monoidAlgebra K _))

/-- Pair two homomorphisms on points into the affine product, not into two independent images. -/
noncomputable def pairedPointHom {A C : FiniteTypeCommHopfAlgCat.{u, u} K} {Γ : Type*} [Group Γ]
    (p : Γ →* WithConv (A →ₐ[K] K)) (b : Γ →* WithConv (C →ₐ[K] K)) :
    Γ →* WithConv (FiniteTypeCommHopfAlgCat.tensorProduct A C →ₐ[K] K) :=
  (AffineGroup.Product.pointsMulEquiv (R := K) (H₁ := A) (H₂ := C) (A := K)).symm.toMonoidHom.comp (p.prod b)

omit [IsAlgClosed K] [CharZero K] in
private theorem pairedRange_map_left {A C : FiniteTypeCommHopfAlgCat.{u, u} K} {Γ : Type*} [Group Γ]
    (p : Γ →* WithConv (A →ₐ[K] K)) (b : Γ →* WithConv (C →ₐ[K] K)) :
    Subgroup.map (G := WithConv (FiniteTypeCommHopfAlgCat.tensorProduct A C →ₐ[K] K))
      (N := WithConv (A →ₐ[K] K)) (BialgHom.mapDomain (A := K) (H₁ := A)
        (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
        (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeLeft A C)))
      (pairedPointHom (A := A) (C := C) p b).range = p.range := by
  rw [MonoidHom.map_range]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro γ
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  change (BialgHom.mapDomain (A := K) (H₁ := A) (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeLeft A C))
    (pairedPointHom p b γ)).ofConv a = (p γ).ofConv a
  rw [BialgHom.mapDomain_apply_apply, FiniteTypeCommHopfAlgCat.includeLeft_apply]
  simp only [pairedPointHom, MonoidHom.comp_apply, MonoidHom.prod_apply, MulEquiv.coe_toMonoidHom,
    AffineGroup.Product.pointsMulEquiv_symm_apply, ofConv_toConv]
  change (p γ).ofConv a * (b γ).ofConv (1 : C) = (p γ).ofConv a
  rw [map_one, mul_one]

omit [IsAlgClosed K] [CharZero K] in
private theorem pairedRange_map_right {A C : FiniteTypeCommHopfAlgCat.{u, u} K} {Γ : Type*} [Group Γ]
    (p : Γ →* WithConv (A →ₐ[K] K)) (b : Γ →* WithConv (C →ₐ[K] K)) :
    Subgroup.map (G := WithConv (FiniteTypeCommHopfAlgCat.tensorProduct A C →ₐ[K] K))
      (N := WithConv (C →ₐ[K] K)) (BialgHom.mapDomain (A := K) (H₁ := C)
        (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
        (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeRight A C)))
      (pairedPointHom (A := A) (C := C) p b).range = b.range := by
  rw [MonoidHom.map_range]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro γ
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  change (BialgHom.mapDomain (A := K) (H₁ := C) (H₂ := FiniteTypeCommHopfAlgCat.tensorProduct A C)
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.includeRight A C))
    (pairedPointHom p b γ)).ofConv a = (b γ).ofConv a
  rw [BialgHom.mapDomain_apply_apply, FiniteTypeCommHopfAlgCat.includeRight_apply]
  simp only [pairedPointHom, MonoidHom.comp_apply, MonoidHom.prod_apply, MulEquiv.coe_toMonoidHom,
    AffineGroup.Product.pointsMulEquiv_symm_apply, ofConv_toConv]
  change (p γ).ofConv (1 : A) * (b γ).ofConv a = (b γ).ofConv a
  rw [map_one, one_mul]

/-- The subgroup in the manuscript: the geometric kernel of the twist, together with the
chosen Frobenius power. It is not in general the inverse image of the twist's cyclic image. -/
noncomputable def geometricFrobeniusSubgroup {Γ D : Type*} [Group Γ] [Group D]
    (d : Γ →* Multiplicative ℤ) (b : Γ →* D) (t : Γ) (m : ℕ) : Subgroup Γ :=
  (d.ker ⊓ b.ker) ⊔ Subgroup.zpowers (t ^ m)

open scoped Pointwise in
/-- Normality of the kernel intersection, not of the full subgroup, gives the set-product formula. -/
theorem coe_geometricFrobeniusSubgroup {Γ D : Type*} [Group Γ] [Group D]
    (d : Γ →* Multiplicative ℤ) (b : Γ →* D) (t : Γ) (m : ℕ) :
    (geometricFrobeniusSubgroup d b t m : Set Γ) =
      ((d.ker ⊓ b.ker : Subgroup Γ) : Set Γ) * (Subgroup.zpowers (t ^ m) : Set Γ) :=
  Subgroup.normal_mul _ _

/-- Finiteness on the degree kernel and the positive Frobenius power imply finite index for
the actual set product, not just for the inverse image of the cyclic group. -/
private theorem finiteIndex_geometricFrobeniusSubgroup {Γ D : Type*} [Group Γ] [Group D]
    (d : Γ →* Multiplicative ℤ) (b : Γ →* D) {t : Γ} (ht : d t = Multiplicative.ofAdd (1 : ℤ))
    {m : ℕ} (hm : 0 < m) (hgeom : Finite (d.ker.map b)) :
    (geometricFrobeniusSubgroup d b t m).FiniteIndex := by
  let P := geometricFrobeniusSubgroup d b t m
  have hd : Function.Surjective d := fun z ↦ ⟨t ^ z.toAdd, by
    apply Multiplicative.toAdd.injective
    simp [ht]⟩
  let : Finite (d.ker.map b) := hgeom
  have hkg : (d.ker ⊓ b.ker).relIndex d.ker ≠ 0 := by
    rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]
    exact Nat.card_pos.ne'
  have hle : d.ker ⊓ b.ker ≤ P := le_sup_left
  have hr : P.relIndex d.ker ≠ 0 :=
    ne_zero_of_dvd_ne_zero hkg (Subgroup.relIndex_dvd_of_le_left d.ker hle)
  have htm : t ^ m ∈ P := (show Subgroup.zpowers (t ^ m) ≤ P from le_sup_right) (Subgroup.mem_zpowers _)
  have hdm : d (t ^ m) = Multiplicative.ofAdd (m : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp [ht]
  let : (Subgroup.zpowers (Multiplicative.ofAdd (m : ℤ))).FiniteIndex :=
    ⟨by simpa only [Subgroup.index_zpowers_ofAdd, Int.natAbs_natCast] using hm.ne'⟩
  let : (P.map d).FiniteIndex := Subgroup.finiteIndex_of_le
    (Subgroup.zpowers_le.mpr ⟨t ^ m, htm, hdm⟩)
  have hJ : (P ⊔ d.ker).index ≠ 0 := by
    rw [Subgroup.index_sup_ker, d.range_eq_top_of_surjective hd, Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hn : P ≤ Subgroup.normalizer (d.ker : Set Γ) := by rw [Subgroup.normalizer_eq_top]; exact le_top
  have hRJ : P.relIndex (P ⊔ d.ker) ≠ 0 := by
    rw [Subgroup.relIndex_sup_of_le_normalizer hn]
    exact hr
  refine ⟨?_⟩
  change P.index ≠ 0
  rw [← Subgroup.relIndex_mul_index (show P ≤ P ⊔ d.ker from le_sup_left)]
  exact mul_ne_zero hRJ hJ

/-- The actual finite-index subgroup has cyclic second projection and its paired image has
linearly reductive closure. Source-parameter reductivity and semisimplicity of the selected
power are inputs from the preceding construction; target reductivity is not an input. -/
theorem geometricFrobenius_pairedClosure {Γ : Type*} [Group Γ]
    {A C : FiniteTypeCommHopfAlgCat.{u, u} K} (d : Γ →* Multiplicative ℤ)
    (p : Γ →* WithConv (A →ₐ[K] K)) (b : Γ →* WithConv (C →ₐ[K] K))
    {t : Γ} (ht : d t = Multiplicative.ofAdd (1 : ℤ)) {m : ℕ} (hm : 0 < m)
    (hgeom : Finite (d.ker.map b))
    (hsource : reductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient A (HopfIdeal.vanishingIdeal p.range).identityComponent))
    (hsemi : HopfAlgebra.IsSemisimplePoint (b t ^ m)) :
    let P := geometricFrobeniusSubgroup d b t m
    P.FiniteIndex ∧ t ^ m ∈ P ∧ P.map b = Subgroup.zpowers (b t ^ m) ∧
      linearlyReductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.tensorProduct A C) (HopfIdeal.vanishingIdeal
          (pairedPointHom (p.comp P.subtype) (b.comp P.subtype)).range)).obj := by
  let P := geometricFrobeniusSubgroup d b t m
  have hP : P.FiniteIndex := finiteIndex_geometricFrobeniusSubgroup d b ht hm hgeom
  have htm : t ^ m ∈ P := (show Subgroup.zpowers (t ^ m) ≤ P from le_sup_right) (Subgroup.mem_zpowers _)
  have hP_le : P ≤ (Subgroup.zpowers (b t ^ m)).comap b := by
    apply sup_le
    · intro x hx
      change b x ∈ Subgroup.zpowers (b t ^ m)
      rw [MonoidHom.mem_ker.mp hx.2]
      exact one_mem _
    · apply Subgroup.zpowers_le.mpr
      change b (t ^ m) ∈ Subgroup.zpowers (b t ^ m)
      rw [map_pow]
      exact Subgroup.mem_zpowers _
  have hcyc : P.map b = Subgroup.zpowers (b t ^ m) := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr hP_le) (Subgroup.zpowers_le.mpr ?_)
    exact ⟨_, htm, map_pow b t m⟩
  refine ⟨hP, htm, hcyc, linearlyReductive_pairedClosure A C _ ?_ ?_⟩
  · rw [pairedRange_map_left, ← MonoidHom.map_range, Subgroup.range_subtype]
    have htP : P.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.mpr hP
    have : (P.map p).IsFiniteRelIndex p.range := by
      simpa only [MonoidHom.range_eq_map] using htP.map p
    apply (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).2
    apply HopfIdeal.reductive_quotient_identityComponent_iff.mp
    rwa [HopfIdeal.identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex (Subgroup.map_le_range _ _)]
  · rw [pairedRange_map_right, ← MonoidHom.map_range, Subgroup.range_subtype, hcyc]
    exact linearlyReductive_cyclicClosure C hsemi
/-! ## Passing from a paired image to the target parameter -/

open scoped TensorProduct

omit [IsAlgClosed K] [CharZero K] in
/-- Let two abstract group homomorphisms into affine groups agree on the source with a regular
map of the underlying affine schemes. If the first image has linearly reductive closure, the
second one does too. The regular map need not preserve multiplication on the ambient group.
We use its closed graph on the image, not a homomorphism hypothesis on the coordinate map. -/
theorem linearlyReductive_regularImageClosure {Γ : Type*} [Group Γ]
    {A H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (p : Γ →* WithConv (A →ₐ[K] K)) (y : Γ →* WithConv (H →ₐ[K] K))
    (L : H →ₐ[K] A) (hy : ∀ γ u, (y γ).ofConv u = (p γ).ofConv (L u))
    (hp : linearlyReductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient A (HopfIdeal.vanishingIdeal p.range)).obj) :
    linearlyReductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal y.range)).obj := by
  let P := FiniteTypeCommHopfAlgCat.tensorProduct A H
  let T : Subgroup (WithConv (P →ₐ[K] K)) := (pairedPointHom p y).range
  let Z := FiniteTypeCommHopfAlgCat.quotient P (HopfIdeal.vanishingIdeal T)
  let q : P.obj ⟶ Z.obj := CommHopfAlgCat.mkQuotient P.obj (HopfIdeal.vanishingIdeal T)
  let i := (FiniteTypeCommHopfAlgCat.includeLeft A H).hom
  let j := (FiniteTypeCommHopfAlgCat.includeRight A H).hom
  let f : A.obj ⟶ Z.obj := i ≫ q
  let g : H.obj ⟶ Z.obj := j ≫ q
  have hleft : HopfIdeal.ker f.hom = HopfIdeal.vanishingIdeal p.range :=
    (ker_restrictToClosure A P i T).trans (congrArg HopfIdeal.vanishingIdeal (pairedRange_map_left p y))
  have hright : HopfIdeal.ker g.hom = HopfIdeal.vanishingIdeal y.range :=
    (ker_restrictToClosure H P j T).trans (congrArg HopfIdeal.vanishingIdeal (pairedRange_map_right p y))
  have hrel (u : H) : q.hom ((1 : A) ⊗ₜ[K] u) = q.hom (L u ⊗ₜ[K] (1 : H)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (CommHopfAlgCat.mkQuotient_eq_zero_iff P.obj (HopfIdeal.vanishingIdeal T) _).mpr
    rw [HopfIdeal.mem_vanishingIdeal]
    rintro ⟨_, γ, rfl⟩
    simp only [pairedPointHom, MonoidHom.comp_apply, MonoidHom.prod_apply, MulEquiv.coe_toMonoidHom,
      AffineGroup.Product.pointsMulEquiv_symm_apply, ofConv_toConv, map_sub]
    change (p γ).ofConv 1 * (y γ).ofConv u - (p γ).ofConv (L u) * (y γ).ofConv 1 = 0
    rw [map_one, map_one, one_mul, mul_one, hy, sub_self]
  have hf_apply (a : A) : f.hom a = q.hom (a ⊗ₜ[K] (1 : H)) :=
    congrArg q.hom (FiniteTypeCommHopfAlgCat.includeLeft_apply A H a)
  have hsurj : Function.Surjective f.hom := by
    intro z
    obtain ⟨v, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective P.obj (HopfIdeal.vanishingIdeal T) z
    change ∃ a, f.hom a = q.hom v
    induction v using TensorProduct.inductionOn with
    | tmul a u =>
      refine ⟨a * L u, ?_⟩
      rw [hf_apply]
      calc
        q.hom ((a * L u) ⊗ₜ[K] (1 : H)) =
            q.hom ((a ⊗ₜ[K] (1 : H)) * (L u ⊗ₜ[K] (1 : H))) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        _ = q.hom ((a ⊗ₜ[K] (1 : H)) * ((1 : A) ⊗ₜ[K] u)) := by rw [map_mul, map_mul, hrel]
        _ = q.hom (a ⊗ₜ[K] u) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy' =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy'
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  have hiSurj : Function.Surjective (CommHopfAlgCat.imageι f).hom := by
    intro z
    obtain ⟨a, ha⟩ := hsurj z
    exact ⟨(CommHopfAlgCat.mkImage f).hom a, (CommHopfAlgCat.imageι_mkImage_apply f a).trans ha⟩
  have hI : linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.image f) := by
    change linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.quotient A.obj (HopfIdeal.ker f.hom))
    rwa [hleft]
  let e := BialgEquiv.ofBijective (CommHopfAlgCat.imageι f).hom ⟨CommHopfAlgCat.imageι_injective f, hiSurj⟩
  have hZ : linearlyReductiveCommHopfAlgProperty K Z.obj :=
    (linearlyReductiveCommHopfAlgProperty_iff K _).2 <|
      (Coalgebra.isLinearlyReductive_iff_of_coalgEquiv K e.toCoalgEquiv).1
        ((linearlyReductiveCommHopfAlgProperty_iff K _).1 hI)
  have hg := linearlyReductiveCommHopfAlgProperty.of_injective
    (CommHopfAlgCat.imageι g) (CommHopfAlgCat.imageι_injective g) hZ
  change linearlyReductiveCommHopfAlgProperty K (CommHopfAlgCat.quotient H.obj (HopfIdeal.ker g.hom)) at hg
  rwa [hright] at hg

/-- The algebraic target-closure conclusion of Proposition 2.5, Step 2. The construction of
the group homomorphism `y` is a Step 1 input. Its agreement with a regular expression in the
two input maps is used only on their paired image, not to assert that the expression is an
ambient group homomorphism. The conclusion is on the entire target image, not just its
restriction to the finite-index subgroup. -/
theorem reductive_targetClosure_of_regular_pairedParameter {Γ : Type*} [Group Γ]
    {A C H : FiniteTypeCommHopfAlgCat.{u, u} K} (d : Γ →* Multiplicative ℤ)
    (p : Γ →* WithConv (A →ₐ[K] K)) (b : Γ →* WithConv (C →ₐ[K] K))
    (y : Γ →* WithConv (H →ₐ[K] K)) (L : H →ₐ[K] FiniteTypeCommHopfAlgCat.tensorProduct A C)
    (hy : ∀ γ u, (y γ).ofConv u = (pairedPointHom p b γ).ofConv (L u))
    {t : Γ} (ht : d t = Multiplicative.ofAdd (1 : ℤ)) {m : ℕ} (hm : 0 < m)
    (hgeom : Finite (d.ker.map b)) (hsource : reductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient A (HopfIdeal.vanishingIdeal p.range).identityComponent))
    (hsemi : HopfAlgebra.IsSemisimplePoint (b t ^ m)) :
    reductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal y.range).identityComponent) := by
  let P := geometricFrobeniusSubgroup d b t m
  obtain ⟨hP, _, _, hpair⟩ := geometricFrobenius_pairedClosure d p b ht hm hgeom hsource hsemi
  have hsmall := linearlyReductive_regularImageClosure
    (pairedPointHom (p.comp P.subtype) (b.comp P.subtype)) (y.comp P.subtype) L (fun x u ↦ hy x u) hpair
  have hred := HopfIdeal.reductive_quotient_identityComponent_iff.mpr
    ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed _).1 hsmall)
  rw [← MonoidHom.map_range, Subgroup.range_subtype] at hred
  have htP : P.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.mpr hP
  have : (P.map y).IsFiniteRelIndex y.range := by
    simpa only [MonoidHom.range_eq_map] using htP.map y
  rwa [HopfIdeal.identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex (Subgroup.map_le_range _ _)] at hred

/-! ### The Step 1 formula in the common finite-component models -/

open scoped SemidirectProduct

/-- The affine finite-component model `G ⋊ Δ` for a finite splitting group. Its coordinate
algebra is finite type because as an algebra it is the finite product of copies of `O(G)`. -/
noncomputable abbrev finiteWeilActionModel {G : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K G]
    {Δ : Type u} [Group Δ] [Finite Δ] (ρ : Δ →* Aut G) : FiniteTypeCommHopfAlgCat.{u,u} K :=
  let : Algebra.FiniteType K (Δ → G) := .trans (S := G) inferInstance inferInstance
  let : Algebra.FiniteType K (ConstantGroup.action ρ).coordinateHopfAlgebra :=
    .equiv (inferInstance : Algebra.FiniteType K (Δ → G)) (ConstantGroup.semidirectProductAlgEquiv ρ).symm
  FiniteTypeCommHopfAlgCat.of K (ConstantGroup.action ρ).coordinateHopfAlgebra

/-- The variety projection to the normal coordinate. It is not asserted to be a group morphism. -/
private noncomputable def leftChart {G : _root_.CommHopfAlgCat.{u} K} {Δ : Type u}
    [Group Δ] [Finite Δ] (ρ : Δ →* Aut G) :
    G →ₐ[K] (ConstantGroup.action ρ).coordinateHopfAlgebra :=
  (ConstantGroup.semidirectProductAlgEquiv ρ).symm.toAlgHom.comp (Pi.constAlgHom K Δ G)

omit [IsAlgClosed K] [CharZero K] in
private theorem leftChart_eval {G : _root_.CommHopfAlgCat.{u} K} {Δ : Type u}
    [Group Δ] [Finite Δ] (ρ : Δ →* Aut G)
    (z : WithConv (G →ₐ[K] K) ⋊[CommHopfAlgCat.pointsAction ρ K] Δ) (a : G) :
    (ConstantGroup.semidirectPoint ρ K z).ofConv (leftChart ρ a) = z.left.ofConv a := by
  rw [ConstantGroup.ofConv_semidirectPoint_apply]
  change z.left.ofConv ((ConstantGroup.semidirectProductAlgEquiv ρ
    ((ConstantGroup.semidirectProductAlgEquiv ρ).symm (fun _ ↦ a))) z.right) = _
  rw [AlgEquiv.apply_symm_apply]

/-- For a regular (not necessarily homomorphic) map `A → H`, the coordinate map of
`(x,z) ↦ l(x)·z` is dual to comultiplication followed by pullback on the first factor. -/
private noncomputable def regularLeftProduct {A H : FiniteTypeCommHopfAlgCat.{u,u} K}
    (l : H →ₐ[K] A) : H →ₐ[K] FiniteTypeCommHopfAlgCat.tensorProduct A H :=
  (Algebra.TensorProduct.map l (AlgHom.id K H)).comp (Bialgebra.comulAlgHom K H)

omit [IsAlgClosed K] [CharZero K] in
private theorem regularLeftProduct_eval {A H : FiniteTypeCommHopfAlgCat.{u,u} K}
    (l : H →ₐ[K] A) (x : WithConv (A →ₐ[K] K)) (z : WithConv (H →ₐ[K] K)) (u : H) :
    (toConv (x.ofConv.comp l) * z).ofConv u =
      ((AffineGroup.Product.pointsMulEquiv (R := K) (H₁ := A) (H₂ := H) (A := K)).symm (x, z)).ofConv
        (regularLeftProduct (A := A) (H := H) l u) := by
  have ev (v : H ⊗[K] H) :
      Algebra.TensorProduct.productMap x.ofConv z.ofConv (Algebra.TensorProduct.map l (AlgHom.id K H) v) =
        Algebra.TensorProduct.productMap (x.ofConv.comp l) z.ofConv v := by
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.id_apply, AlgHom.comp_apply]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hm : (toConv (x.ofConv.comp l) * z).ofConv =
      (Algebra.TensorProduct.productMap (x.ofConv.comp l) z.ofConv).comp (Bialgebra.comulAlgHom K H) := by
    rw [AlgHom.convMul_def, ofConv_toConv, Algebra.TensorProduct.productMap_eq_comp_map]
    rfl
  rw [hm, AffineGroup.Product.pointsMulEquiv_symm_apply, ofConv_toConv]
  exact (ev (Bialgebra.comulAlgHom K H u)).symm

/-- If Step 1 supplies the three actual homomorphisms into the source and target finite
Weil forms, its formula `y(w) = (f(g_w),1) · b(w)` gives reductive identity component for
the Zariski closure of the full target image. Both forms have the same finite splitting group.
No ambient algebraic *group* morphism from the product, no finite-index subgroup or its
target reductivity is assumed. Continuity, transport of coefficients, and admissibility's
semisimplicity at the selected power are earlier inputs, not conclusions of this theorem. -/
theorem reductive_finiteWeilTargetClosure_of_stepOne {Γ : Type*} [Group Γ]
    {G H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K G] [Algebra.FiniteType K H]
    {Δ : Type u} [Group Δ] [Finite Δ] (ρG : Δ →* Aut G) (ρH : Δ →* Aut H) (f : H ⟶ G)
    (d : Γ →* Multiplicative ℤ)
    (p : Γ →* WithConv (G →ₐ[K] K) ⋊[CommHopfAlgCat.pointsAction ρG K] Δ)
    (b y : Γ →* WithConv (H →ₐ[K] K) ⋊[CommHopfAlgCat.pointsAction ρH K] Δ)
    (hcomp : ∀ γ, (b γ).right = (p γ).right)
    (hy : ∀ γ, y γ = SemidirectProduct.inl (BialgHom.mapDomain f.hom (p γ).left) * b γ)
    {t : Γ} (ht : d t = Multiplicative.ofAdd (1 : ℤ)) {m : ℕ} (hm : 0 < m)
    (hkill : (b (t ^ m)).right = 1) (hgeom : Finite (d.ker.map b))
    (hsource : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient (finiteWeilActionModel ρG)
      (HopfIdeal.vanishingIdeal ((ConstantGroup.semidirectPoint ρG K).comp p).range).identityComponent))
    (hsemi : HopfAlgebra.IsSemisimplePoint (ConstantGroup.semidirectPoint ρH K (b t) ^ m)) :
    (∀ γ, (y γ).right = (p γ).right) ∧ (geometricFrobeniusSubgroup d b t m).FiniteIndex ∧
      (∀ w ∈ geometricFrobeniusSubgroup d b t m,
        (p w).right = 1 ∧ (b w).right = 1 ∧ (y w).right = 1) ∧
      reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient (finiteWeilActionModel ρH)
        (HopfIdeal.vanishingIdeal ((ConstantGroup.semidirectPoint ρH K).comp y).range).identityComponent) := by
  let A := finiteWeilActionModel ρG
  let C := finiteWeilActionModel ρH
  let P : Γ →* WithConv (A →ₐ[K] K) := (ConstantGroup.semidirectPoint ρG K).comp p
  let B : Γ →* WithConv (C →ₐ[K] K) := (ConstantGroup.semidirectPoint ρH K).comp b
  let Y : Γ →* WithConv (C →ₐ[K] K) := (ConstantGroup.semidirectPoint ρH K).comp y
  let l : C →ₐ[K] A := (leftChart ρG).comp (f.hom.toAlgHom.comp (ConstantGroup.action ρH).coordinateInl.hom.toAlgHom)
  have hexpr (γ : Γ) : Y γ = toConv ((P γ).ofConv.comp l) * B γ := by
    change ConstantGroup.semidirectPoint ρH K (y γ) = _
    rw [hy, map_mul, ConstantGroup.semidirectPoint_inl]
    apply congrArg (fun v ↦ v * B γ)
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro u
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, ofConv_toConv, AlgHom.comp_apply]
    exact (leftChart_eval ρG (p γ) (f.hom ((ConstantGroup.action ρH).coordinateInl.hom u))).symm
  have hr (γ : Γ) : (y γ).right = (p γ).right := by
    rw [hy]
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul] using hcomp γ
  have hgeoF : Finite (d.ker.map B) := by
    change Finite (d.ker.map ((ConstantGroup.semidirectPoint ρH K).comp b))
    rw [← Subgroup.map_map]
    exact Finite.of_surjective _ ((ConstantGroup.semidirectPoint ρH K).subgroupMap_surjective (d.ker.map b))
  have hker : B.ker = b.ker := MonoidHom.ker_comp_of_injective b (ConstantGroup.semidirectPoint ρH K)
    (ConstantGroup.semidirectPoint_injective ρH)
  have hsub : geometricFrobeniusSubgroup d B t m = geometricFrobeniusSubgroup d b t m := by
    simp only [geometricFrobeniusSubgroup, hker]
  have hfin := finiteIndex_geometricFrobeniusSubgroup d B ht hm hgeoF
  rw [hsub] at hfin
  let right : Γ →* Δ := SemidirectProduct.rightHom.comp b
  have hk : geometricFrobeniusSubgroup d b t m ≤ right.ker := by
    apply sup_le
    · intro w hw
      change (b w).right = 1
      rw [MonoidHom.mem_ker.mp hw.2]
      rfl
    · exact Subgroup.zpowers_le.mpr hkill
  refine ⟨hr, hfin, ?_, reductive_targetClosure_of_regular_pairedParameter
    d P B Y (regularLeftProduct (A := A) (H := C) l) (fun γ u ↦ ?_) ht hm hgeoF hsource hsemi⟩
  · intro w hw
    have hb : (b w).right = 1 := hk hw
    have hp := (hcomp w).symm.trans hb
    exact ⟨hp, hb, (hr w).trans hp⟩
  · rw [hexpr]
    exact regularLeftProduct_eval l (P γ) (B γ) u

end Functoriality
