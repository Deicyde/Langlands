/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.GeometricallyInner
public import Functoriality.Group.PinnedForm
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.PinnedRootData
import Functoriality.Group.PointsMap
import Functoriality.Group.StandardSubgroup.Points
import Functoriality.Lemmas.AbsoluteRootDatum
import Functoriality.Lemmas.PinnedDescent
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Two pinned forms of the same group

Let `H` be a connected reductive group over a global function field `F`. A pinned form of `H` is an isomorphism of `H`
with a split group with a pinning over the algebraic closure, such that the Galois group acts on the split group by
automorphisms that respect the pinning. Two pinned forms of `H` differ by an automorphism of `H`:

* `PinnedForm.exists_isGeometricallyInner`: there is an automorphism `θ` of `H` over `F`, inner over the algebraic
  closure, that carries the one isomorphism to the other, up to an isomorphism `ψ` of the split groups over the
  constants.
* `PinnedForm.map_mem_standardSubgroup_iff` and `PinnedForm.map_mem_level_iff`: such an automorphism carries the
  standard compact open subgroups for the one pinned form to those for the other, at all places.

## Proof

Two pinnings of a group over an algebraically closed field are conjugate by a point `g`, up to a renaming of the
characters of the tori. The conjugation with `g` is unique, so it commutes with the action of the Galois group, see
`HasRootDatum.exists_pointConjugationAlgHom_eq`. The isomorphisms of `H` with the split groups are defined over the
separable closure of `F`, and so is this conjugation. By Galois descent it is defined over `F`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality

section Descent

variable {F K A : Type*} [Field F] [Field K] [Algebra F K] [CommRing A]

/-- Let `L` be a field between `F` and `K`. A linear map over `K` that maps the elements of a generating set, which have
coefficients in `L`, to elements with coefficients in `L` has this property for all elements with coefficients in `L`:
the coefficients of a combination of the generators can be replaced by their images under a retraction of `K` to `L`. -/
private theorem map_mem_range_of_span [Algebra F A] (L : IntermediateField F K) (f : K ⊗[F] A →ₗ[K] K ⊗[F] A)
    {U : Set (K ⊗[F] A)} (hU : ∀ u ∈ U, u ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range)
    (hf : ∀ u ∈ U, f u ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range) (hspan : Submodule.span K U = ⊤)
    {x : K ⊗[F] A} (hx : x ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range) :
    f x ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L K)
    (LinearMap.ker_eq_bot.mpr (algebraMap L K).injective)
  have hp₁ : p 1 = 1 := by simpa using DFunLike.congr_fun hp 1
  let q : K ⊗[F] A →ₗ[F] K ⊗[F] A := LinearMap.rTensor A (L.val.toLinearMap ∘ₗ p.restrictScalars F)
  have key (c : K) {u : K ⊗[F] A} (hu : u ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range) :
      q (c • u) = (p c : K) • u := by
    obtain ⟨u, rfl⟩ := hu
    induction u using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add, smul_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hy hz
    | tmul l a =>
      have h : p (c * l) = l * p c := by rw [mul_comm]; exact map_smul p l c
      change (p (c * l) : K) ⊗ₜ[F] a = ((p c : K) * l) ⊗ₜ[F] a
      rw [h, L.coe_mul, mul_comm]
  have hall (x : K ⊗[F] A) (c : K) : f (q (c • x)) ∈ (Algebra.TensorProduct.map L.val (AlgHom.id F A)).range := by
    have hx : x ∈ Submodule.span K U := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction generalizing c with
    | mem u hu =>
      rw [key c (hU u hu), map_smul, Algebra.smul_def]
      exact mul_mem ⟨p c ⊗ₜ 1, rfl⟩ (hf u hu)
    | zero => simp [zero_mem]
    | add x y _ _ hx hy =>
      rw [smul_add, map_add, map_add]
      exact add_mem (hx c) (hy c)
    | smul a x _ hx =>
      rw [smul_smul]
      exact hx _
  have h := hall x 1
  rwa [key 1 hx, hp₁, OneMemClass.coe_one, one_smul] at h

/-- An automorphism over `K` of a group that is defined over `F` descends to `F`, if it maps functions over `F` to
functions over `F`. -/
private theorem exists_bialgEquiv_of_forall_mem_range [HopfAlgebra F A] (E : K ⊗[F] A ≃ₐc[K] K ⊗[F] A)
    (hE : ∀ a, E (1 ⊗ₜ a) ∈ (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A).range) :
    ∃ θ : A ≃ₐc[F] A, ∀ a, (1 : K) ⊗ₜ[F] θ a = E (1 ⊗ₜ a) := by
  have hι : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  let φ : A →ₐ[F] K ⊗[F] A := ((E : K ⊗[F] A →ₐ[K] K ⊗[F] A).restrictScalars F).comp Algebra.TensorProduct.includeRight
  obtain ⟨f, hf⟩ := (AlgHom.range_comp_left_of_injective _ hι).ge fun a ↦ show φ a ∈ _ from hE a
  have hf' (a : A) : E.toBialgHom (1 ⊗ₜ a) = 1 ⊗ₜ f a := (DFunLike.congr_fun hf a).symm
  have hbij : Function.Bijective (BialgHom.ofBaseChange (algebraMap F K).injective f E.toBialgHom hf') := by
    rw [funext (BialgHom.ofBaseChange_apply _ f _ hf')]
    refine (LinearMap.baseChange_bijective_iff (A := K) (f := f.toLinearMap)).1 ?_
    have : f.toLinearMap.baseChange K = (E : K ⊗[F] A →ₐ[K] K ⊗[F] A).toLinearMap := by
      ext x
      exact (hf' _).symm
    rw [this]
    exact EquivLike.bijective E
  exact ⟨.ofBijective _ hbij, fun a ↦ (congrArg ((1 : K) ⊗ₜ[F] ·) (BialgHom.ofBaseChange_apply ..)).trans (hf' a).symm⟩

/-- An element of `K ⊗ A` whose coefficients are separable over `F` and are fixed by the automorphisms of the normal
extension `K / F` has coefficients in `F`. -/
private theorem mem_range_includeRight_of_forall_smul_eq [Algebra F A] [Normal F K] {x : K ⊗[F] A}
    (hs : x ∈ (Algebra.TensorProduct.map (separableClosure F K).val (AlgHom.id F A)).range)
    (hx : ∀ σ : Gal(K/F), σ • x = x) :
    x ∈ (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A).range := by
  let b := Module.Free.chooseBasis F A
  obtain ⟨a, ha⟩ := b.exists_one_tmul_eq_of_baseChange_repr_mem_range x fun i ↦ by
    obtain ⟨c, hc⟩ := (b.mem_range_rTensor_iff (separableClosure F K).val.toLinearMap).1 hs i
    exact mem_range_algebraMap_of_isSeparable_of_fixed (hc ▸ mem_separableClosure_iff.1 c.2) fun σ ↦
      (b.baseChange_repr_smul σ x i).symm.trans (by rw [hx])
  exact ⟨a, ha⟩

end Descent

variable {k F : Type} [Field k] [Field F] [Algebra k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}

namespace PinnedForm

/-- **Two pinned forms of `H` differ by an automorphism of `H` over `F` that is inner over the algebraic closure.** It
carries the isomorphism of `H` with the split group of `P₂` to the one for `P₁`, up to an isomorphism `ψ` of the split
groups. The absolute root data `D` are only used in the proof. -/
theorem exists_isGeometricallyInner [PerfectField k] {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData H ι X Y) (P₁ P₂ : PinnedForm k H) :
    ∃ θ : H.obj ≃ₐc[F] H.obj, IsGeometricallyInner θ ∧ ∃ ψ : P₂.split ≅ P₁.split,
      ∀ s, θ.baseChange (AlgebraicClosure F) (P₂.equiv (1 ⊗ₜ s)) = P₁.equiv (1 ⊗ₜ ψ.hom.hom s) := by
  have := D.finite_index
  have hG := D.reductive.baseChange (K := AlgebraicClosure F)
  have := hG.smooth
  have := (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace (AlgebraicClosure F) _).mp
    hG.geometricallyConnected
  have : Algebra.Smooth F H.obj := D.reductive.smooth
  obtain ⟨g, ψ, hψ, hg⟩ := (hasRootDatum_torusCoordinate D).exists_pointConjugationAlgHom_eq D.base P₁.pinning
    P₂.pinning P₁.equiv P₂.equiv
  -- the conjugation with `g` commutes with the Galois action
  have hσ (σ : Gal(AlgebraicClosure F/F)) (x : AlgebraicClosure F ⊗[F] H.obj) :
      HopfAlgebra.pointConjugationAlgHom g (σ • x) = σ • HopfAlgebra.pointConjugationAlgHom g x :=
    hg σ _ _ (P₁.smul_equiv (Field.absoluteGaloisGroup.toAlgEquiv.symm σ))
      (P₂.smul_equiv (Field.absoluteGaloisGroup.toAlgEquiv.symm σ)) (P₁.exists_reindex _) (P₂.exists_reindex _) x
  -- it preserves the functions with separable coefficients, so it preserves the functions over `F`
  have hE (a : H.obj) : HopfAlgebra.pointConjugationAlgHom g (1 ⊗ₜ a) ∈
      (Algebra.TensorProduct.includeRight : H.obj →ₐ[F] AlgebraicClosure F ⊗[F] H.obj).range := by
    refine mem_range_includeRight_of_forall_smul_eq ?_ fun σ ↦ ?_
    · refine map_mem_range_of_span (separableClosure F (AlgebraicClosure F))
        (HopfAlgebra.pointConjugationAlgHom g).toLinearMap ?_ ?_ P₂.span_range_equiv_one_tmul ⟨1 ⊗ₜ a, rfl⟩
      · rintro _ ⟨s, rfl⟩
        exact P₂.equiv_mem_range s
      · rintro _ ⟨s, rfl⟩
        exact (hψ s).symm ▸ P₁.equiv_mem_range (ψ.hom.hom s)
    · refine (hσ σ _).symm.trans (congrArg _ ?_)
      rw [ScalarAut.smul_tmul, map_one]
  have hg' := HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g
  obtain ⟨θ, hθ⟩ := exists_bialgEquiv_of_forall_mem_range (HopfAlgebra.pointConjugationBialgEquiv g) fun a ↦
    (DFunLike.congr_fun hg' _).symm ▸ hE a
  replace hθ (a : H.obj) : (1 : AlgebraicClosure F) ⊗ₜ[F] θ a = HopfAlgebra.pointConjugationAlgHom g (1 ⊗ₜ a) :=
    (hθ a).trans (DFunLike.congr_fun hg' _)
  refine ⟨θ, isGeometricallyInner_iff_exists_pointConjugationAlgHom.mpr ⟨g, hθ⟩, ψ, fun s ↦ .trans ?_ (hψ s)⟩
  have h : ((θ.baseChange (AlgebraicClosure F)).toBialgHom : AlgebraicClosure F ⊗[F] H.obj →ₐ[AlgebraicClosure F]
      AlgebraicClosure F ⊗[F] H.obj) = HopfAlgebra.pointConjugationAlgHom g :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ (θ.baseChange_tmul 1 a).trans (hθ a))
  exact DFunLike.congr_fun h (P₂.equiv (1 ⊗ₜ s))

section Points

variable {P₁ P₂ : PinnedForm k H} {θ : H.obj ≃ₐc[F] H.obj} {ψ : P₂.split ≅ P₁.split} {v : Place k F}

/-- Let `θ` be an automorphism of `H` that corresponds to an isomorphism `ψ` of the split groups of two pinned forms.
The points of the split groups that belong to `θ x` and to `x` correspond to each other under `ψ`. -/
theorem splitPoint_map
    (h : ∀ s, θ.baseChange (AlgebraicClosure F) (P₂.equiv (1 ⊗ₜ s)) = P₁.equiv (1 ⊗ₜ ψ.hom.hom s))
    (i : PlaceEmbedding v) (x : Points H v.Completion) (s : P₂.split) :
    (P₂.splitPoint i (Points.map θ.toBialgHom v.Completion x)).ofConv s =
      (P₁.splitPoint i x).ofConv (ψ.hom.hom s) := by
  rw [P₂.splitPoint_apply, P₁.splitPoint_apply, ← h]
  generalize P₂.equiv (1 ⊗ₜ s) = y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul c a =>
    rw [BialgEquiv.baseChange_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul]
    refine congrArg (i c * ·) (congrArg (algebraMap v.Completion (AlgebraicClosure v.Completion)) ?_)
    exact BialgHom.mapDomain_apply_apply ..

variable [IsGlobalFunctionField k F]

/-- **The standard compact open subgroups for two pinned forms correspond to each other**, under an automorphism `θ` of
`H` that corresponds to an isomorphism `ψ` of the split groups. -/
theorem map_mem_standardSubgroup_iff
    (h : ∀ s, θ.baseChange (AlgebraicClosure F) (P₂.equiv (1 ⊗ₜ s)) = P₁.equiv (1 ⊗ₜ ψ.hom.hom s))
    {x : Points H v.Completion} :
    Points.map θ.toBialgHom v.Completion x ∈ P₂.standardSubgroup v ↔ x ∈ P₁.standardSubgroup v := by
  let i : PlaceEmbedding v := IsAlgClosed.lift
  rw [P₂.mem_standardSubgroup_iff i, P₁.mem_standardSubgroup_iff i]
  refine ⟨fun hx a ↦ ?_, fun hx s ↦ (splitPoint_map h i x s).symm ▸ hx _⟩
  obtain ⟨s, rfl⟩ : ∃ s, ψ.hom.hom s = a := (ConcreteCategory.bijective_of_isIso ψ.hom).2 a
  exact splitPoint_map h i x s ▸ hx s

/-- If an automorphism `θ` of `H` carries the standard compact open subgroups for `P₁` to those for `P₂`, then it also
carries the level subgroups for `P₁` to those for `P₂`. -/
theorem map_mem_level_iff
    (h : ∀ v (x : Points H v.Completion),
      Points.map θ.toBialgHom v.Completion x ∈ P₂.standardSubgroup v ↔ x ∈ P₁.standardSubgroup v)
    {S : Set (Place k F)} {x : Points H (Adele k F)} :
    Points.map θ.toBialgHom (Adele k F) x ∈ P₂.level S ↔ x ∈ P₁.level S := by
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_)
  · rw [← Points.mapDomain_toLocal]
    exact h v _
  · rw [← Points.mapDomain_toLocal]
    exact map_eq_one_iff (Points.mapEquiv θ v.Completion) (Points.mapEquiv θ v.Completion).injective

end Points

end PinnedForm

end Functoriality
