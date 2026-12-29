/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.HopfAlgebra.Form
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.HopfAlgebra.Form.BaseChange
import TauCeti.RingTheory.Flat.Models

/-!
# Flat models over finitely generated rings

Let `G` be an affine group of finite type over a field `K`, given by its coordinate Hopf algebra, and let `O → K` be a
homomorphism from a ring `O`. A `FlatModel` of `G` over `O` is a flat affine group of finite type over `O` with an
isomorphism of its base change to `K` with `G`.

If `K` is an extension of a field `k₀`, then `G` has a model over some finitely generated `k₀`-subalgebra `O` of `K`
(`exists_flatModel`). This is the first step of *spreading out*: the fibres of the model over the residue fields of the
maximal ideals of `O` are groups over finite extensions of `k₀`. The theorem holds for every field `k₀`, and `K` can be
larger than an algebraic closure of the fraction field of `O`. Here `O` is a domain, because it is a subring of `K`, and
it is noetherian, but it is not a Dedekind domain in general. Models over a Dedekind domain with fraction field `K`, and
over its rings of `S`-integers, are in TauCeti (`TauCeti.CommHopfAlgCat.exists_flat_bialgEquiv_baseChange` and
`TauCeti.CommHopfAlgCat.exists_finset_bialgEquiv_baseChange`).

As everywhere, arrows between coordinate rings go backwards. The coordinate ring of the base change of `A` is
`K ⊗[O] A`.

## The construction

Let `H` be the coordinate ring of `G`.

* As an algebra `H` is flat and of finite presentation over `K`. So it is the base change of a flat algebra `B` of
  finite type over a finitely generated subalgebra `O₀` of `K`; this is
  `Module.Flat.exists_subalgebra_fg_of_finitePresentation` in TauCeti. There is no Hopf algebra structure on `B` yet.
* Finitely many generators of `B` give generators of `H`. The Hopf operations of `H` on these generators have finitely
  many coefficients in `K`. If a subalgebra `O` of `K` contains `O₀` and these coefficients, then the generators
  generate an `O`-subalgebra `A` of `H` that is stable under the Hopf operations
  (`exists_finset_forall_isStableUnderHopfOps_adjoin`). As an algebra `A` is the base change of `B` from `O₀` to `O`.
  So it is flat over `O`, and it becomes `H` over `K`.
* An `O`-subalgebra of finite type of `H` that is flat over `O`, stable under the Hopf operations, and that becomes `H`
  over `K` is the coordinate ring of a flat model (`FlatModel.nonempty_of_isStableUnderHopfOps`).

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV₃, §8.
* B. Conrad, *Reductive Group Schemes* (2014), §3.1.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u v

namespace Functoriality

/-- A **flat model** over `O` of an affine group over `K`: a flat commutative Hopf algebra of finite type over `O`, with
an isomorphism of its base change to `K` with the coordinate ring of the group. -/
structure FlatModel (O : Type u) [CommRing O] {K : Type u} [CommRing K] [Algebra O K] (H : CommHopfAlgCat.{u} K) where
  /-- The coordinate ring of the model. -/
  obj : CommHopfAlgCat.{u} O
  /-- The coordinate ring of the model is an algebra of finite type. -/
  finiteType : Algebra.FiniteType O obj
  /-- The coordinate ring of the model is flat. -/
  flat : Module.Flat O obj
  /-- The base change of the model is the given group. -/
  iso : CommHopfAlgCat.baseChange (K := K) obj ≅ H

attribute [instance] FlatModel.finiteType FlatModel.flat

namespace FlatModel

variable {O : Type u} [CommRing O] {K : Type u} [CommRing K] [Algebra O K] {H : CommHopfAlgCat.{u} K}

/-- The base change of a flat model along `O → O'`, for a homomorphism `O → K` that factors over `O'`. -/
noncomputable def baseChange (M : FlatModel O H) (O' : Type u) [CommRing O'] [Algebra O O'] [Algebra O' K]
    [IsScalarTower O O' K] : FlatModel O' H where
  obj := CommHopfAlgCat.baseChange (K := O') M.obj
  finiteType := inferInstanceAs (Algebra.FiniteType O' (O' ⊗[O] M.obj))
  flat := inferInstanceAs (Module.Flat O' (O' ⊗[O] M.obj))
  iso := CommHopfAlgCat.baseChangeTowerIso O K M.obj ≪≫ M.iso

/-- A function on the model gives a function on its base change along `O → O'`, and the two give the same function on
the group over `K`. -/
theorem baseChange_iso_hom_one_tmul (M : FlatModel O H) (O' : Type u) [CommRing O'] [Algebra O O'] [Algebra O' K]
    [IsScalarTower O O' K] (a : M.obj) :
    (M.baseChange O').iso.hom.hom (1 ⊗ₜ (1 ⊗ₜ a)) = M.iso.hom.hom (1 ⊗ₜ a) := by
  change M.iso.hom.hom ((CommHopfAlgCat.baseChangeTowerIso O K M.obj).hom.hom (1 ⊗ₜ (1 ⊗ₜ a))) = _
  rw [CommHopfAlgCat.baseChangeTowerIso_hom_apply, one_smul]

/-- If `H` is a quotient of `K ⊗[O] B`, then generators of `B` over `O` give generators of `H` over `K`. -/
private theorem adjoin_image_one_tmul_eq_top {O K B H : Type*} [CommRing O] [CommRing K] [Algebra O K] [CommRing B]
    [Algebra O B] [CommRing H] [Algebra K H] {f : K ⊗[O] B →ₐ[K] H} (hf : Function.Surjective f) {s : Set B}
    (hs : Algebra.adjoin O s = ⊤) : Algebra.adjoin K ((fun b ↦ f (1 ⊗ₜ b)) '' s) = ⊤ := by
  rw [← Set.image_image f, ← AlgHom.map_adjoin, Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs,
    Algebra.map_top, (AlgHom.range_eq_top f).2 hf]

/-- Generators of the coordinate ring of a model over `O` give generators of the coordinate ring of the group over
`K`. -/
theorem adjoin_image_eq_top (M : FlatModel O H) {s : Set M.obj} (hs : Algebra.adjoin O s = ⊤) :
    Algebra.adjoin K ((fun a ↦ M.iso.hom.hom (1 ⊗ₜ a)) '' s) = ⊤ :=
  adjoin_image_one_tmul_eq_top (f := M.iso.hom.hom.toAlgHom) (ConcreteCategory.bijective_of_isIso M.iso.hom).2 hs

end FlatModel

section Subalgebra

variable {O K : Type u} [CommRing O] [Field K] [Algebra O K] [FaithfulSMul O K] {H : CommHopfAlgCat.{u} K}
  [Algebra O H] [IsScalarTower O K H]

/-- If a flat subalgebra `A` over `O` becomes `H` over `K`, then the tensor square and the tensor cube of `A` over `O`
become those of `H` over `K`. As `A` is flat, the tensor cube of `A` is a submodule of that of `H`. -/
private theorem isTensorSeparated_of_isBaseChange (A : Subalgebra O H) [Module.Flat O A]
    (h : IsBaseChange K A.val.toLinearMap) : Subalgebra.IsTensorSeparated K A O where
  one_tmul_eq_zero t ht := by
    have h₂ : IsBaseChange K (Subalgebra.tensorSquareMap K A).toLinearMap :=
      .of_equiv ((TensorProduct.AlgebraTensorModule.distribBaseChange O K A A).trans
        (TensorProduct.congr h.equiv h.equiv)) fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add]
          | tmul x y => simp [h.equiv_tmul]
    have h₃ : IsBaseChange K (Subalgebra.tensorCubeMap K A) :=
      .of_equiv ((TensorProduct.AlgebraTensorModule.distribBaseChange O K A (A ⊗[O] A)).trans
        (TensorProduct.congr h.equiv h₂.equiv)) fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add]
          | tmul x y => simp [h.equiv_tmul, h₂.equiv_tmul]
    have hinj : Function.Injective (LinearMap.rTensor (A ⊗[O] (A ⊗[O] A)) (Algebra.linearMap O K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (FaithfulSMul.algebraMap_injective O K)
    refine hinj ?_
    rw [LinearMap.rTensor_tmul, map_zero, Algebra.linearMap_apply, map_one]
    exact h₃.equiv.injective (by rw [h₃.equiv_tmul, ht, smul_zero, map_zero])

/-- The base change to `K` of the Hopf algebra structure on a stable subalgebra `A` is that of `H`. -/
private theorem nonempty_bialgEquiv_of_isBaseChange (A : Subalgebra O H) (h : IsBaseChange K A.val.toLinearMap)
    (hA : A.IsStableUnderHopfOps K) [Subalgebra.IsTensorSeparated K A K] :
    letI := hA.baseChangeHopfAlgebra K
    Nonempty (K ⊗[O] A ≃ₐc[K] H) := by
  let _ := hA.baseChangeHopfAlgebra K
  have hsq (t : A ⊗[O] A) : Algebra.TensorProduct.map h.algEquiv.toAlgHom h.algEquiv.toAlgHom
      (Algebra.TensorProduct.baseChangeSquare O K A t) = Subalgebra.tensorSquareMap K A t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => simp
  refine ⟨BialgEquiv.ofAlgEquiv (R := K) (A := K ⊗[O] A) (B := H) h.algEquiv ?_ ?_⟩
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_)
    change Coalgebra.counit (R := K) (h.algEquiv (1 ⊗ₜ a)) = Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[O] a)
    rw [hA.counit_baseChangeBialgebra, hA.baseChangeCounit_tmul, h.algEquiv_tmul, one_smul, Algebra.smul_def, mul_one,
      hA.algebraMap_counitAlgHom]
    rfl
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_)
    obtain ⟨t, ht⟩ := hA.comul_mem a.2
    change Algebra.TensorProduct.map h.algEquiv.toAlgHom h.algEquiv.toAlgHom
      (Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[O] a)) = Coalgebra.comul (R := K) (h.algEquiv (1 ⊗ₜ a))
    rw [hA.comul_baseChangeBialgebra, hA.baseChangeComul_one_tmul K a t ht, hsq, h.algEquiv_tmul, one_smul]
    exact ht

/-- **Models from subalgebras.** Let `O` be a subring of `K`, and let `A` be an `O`-subalgebra of the coordinate ring
`H` of a group over `K` that is flat, of finite type and stable under the Hopf operations, with `K ⊗[O] A = H`. Then `A`
is the coordinate ring of a flat model of the group. It is not assumed that `K` is the fraction field of `O`. -/
theorem FlatModel.nonempty_of_isStableUnderHopfOps (A : Subalgebra O H) [Module.Flat O A] [Algebra.FiniteType O A]
    (h : IsBaseChange K A.val.toLinearMap) (hA : A.IsStableUnderHopfOps K) : Nonempty (FlatModel O H) := by
  have := isTensorSeparated_of_isBaseChange A h
  have : Subalgebra.IsTensorSeparated K A K := .of_isScalarTower (S := O) K
  -- the structure that TauCeti defines on `S ⊗[O] A` for every `S`, here for `S = O` and `S = K`
  let _ : HopfAlgebra O (O ⊗[O] A) := hA.baseChangeHopfAlgebra O
  let _ : HopfAlgebra K (K ⊗[O] A) := hA.baseChangeHopfAlgebra K
  obtain ⟨e⟩ := nonempty_bialgEquiv_of_isBaseChange A h hA
  exact ⟨{
    obj := CommHopfAlgCat.of O (O ⊗[O] A)
    finiteType := .equiv ‹_› (Algebra.TensorProduct.lid O A).symm
    flat := inferInstanceAs (Module.Flat O (O ⊗[O] A))
    iso := _root_.CommHopfAlgCat.isoMk ((hA.baseChangeCancelBialgEquiv O K).trans e) }⟩

end Subalgebra

/-- **The Hopf operations have finitely many coefficients.** Let `s` be a finite set of generators of a Hopf algebra `H`
over `K`, where `K` is an algebra over `R`. There is a finite subset `C` of `K` such that, for every `R`-subalgebra `O`
of `K` that contains `C`, the `O`-subalgebra of `H` generated by `s` is stable under the Hopf operations. A version for
rings of `S`-integers is `TauCeti.HopfAlgebra.exists_finset_isStableUnderHopfOps_adjoin_of_adjoin_eq_top`. -/
theorem exists_finset_forall_isStableUnderHopfOps_adjoin (R : Type*) {K : Type u} {H : Type v} [CommSemiring R]
    [CommSemiring K] [Algebra R K] [Semiring H] [HopfAlgebra K H] {s : Set H} (hfin : s.Finite)
    (hs : Algebra.adjoin K s = ⊤) :
    ∃ C : Finset K, ∀ O : Subalgebra R K, (C : Set K) ⊆ O → (Algebra.adjoin O s).IsStableUnderHopfOps K := by
  classical
  -- `F y` contains the coefficients of a polynomial in the elements of `s` that gives `y`
  choose F hF using fun y : H ↦
    TauCeti.Algebra.exists_finset_forall_mem_adjoin.{u, v, u} (hs ▸ Algebra.mem_top : y ∈ Algebra.adjoin K s)
  -- the comultiplication of `x` is the sum of the tensors `y ⊗ z` with `(y, z)` in `P x`
  choose P hP using fun x : H ↦ TensorProduct.exists_finset (R := K) (Coalgebra.comul x)
  let T (x : H) : Finset H := insert (HopfAlgebra.antipode K x) ((P x).image Prod.fst ∪ (P x).image Prod.snd)
  refine ⟨hfin.toFinset.biUnion fun x ↦ insert (Coalgebra.counit x) ((T x).biUnion F), fun O hO ↦ ?_⟩
  simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Finset.coe_insert, Set.iUnion₂_subset_iff,
    Set.insert_subset_iff] at hO
  have hT {x y : H} (hx : x ∈ s) (hy : y ∈ T x) : y ∈ Algebra.adjoin O s :=
    hF y O fun c hc ↦ ⟨⟨c, (hO x hx).2 y hy hc⟩, rfl⟩
  refine .adjoin (fun x hx ↦ ?_) (fun x hx ↦ ⟨⟨_, (hO x hx).1⟩, rfl⟩) fun x hx ↦ hT hx (Finset.mem_insert_self ..)
  rw [hP x]
  refine Subalgebra.sum_mem _ fun p hp ↦ Subalgebra.tmul_mem_range_tensorSquareMap (hT hx ?_) (hT hx ?_)
  · simp [T, Finset.mem_image_of_mem Prod.fst hp]
  · simp [T, Finset.mem_image_of_mem Prod.snd hp]

/-- Let `O₀ → O → K` be homomorphisms with `O → K` injective, and let `B` be a flat algebra over `O₀` that becomes `H`
over `K`. The `O`-subalgebra of `H` generated by the image of `B` is flat over `O` and becomes `H` over `K`. -/
private theorem flat_and_isBaseChange_adjoin {O₀ O K H B : Type*} [CommRing O₀] [CommRing O] [CommRing K]
    [Algebra O₀ O] [Algebra O K] [Algebra O₀ K] [IsScalarTower O₀ O K] [FaithfulSMul O K] [CommRing H] [Algebra K H]
    [Algebra O H] [IsScalarTower O K H] [Algebra O₀ H] [IsScalarTower O₀ K H] [IsScalarTower O₀ O H] [CommRing B]
    [Algebra O₀ B] [Module.Flat O₀ B] {j : B →ₐ[O₀] H} (hj : IsBaseChange K j.toLinearMap) {s : Set B}
    (hs : Algebra.adjoin O₀ s = ⊤) :
    Module.Flat O (Algebra.adjoin O (j '' s)) ∧ IsBaseChange K (Algebra.adjoin O (j '' s)).val.toLinearMap := by
  -- the subalgebra is the image of `f : O ⊗[O₀] B → H`
  let f : O ⊗[O₀] B →ₐ[O] H := AlgHom.liftEquiv O₀ O B H j
  have hf (b : B) : f (1 ⊗ₜ b) = j b := by simp [f]
  have hrange : f.range = Algebra.adjoin O (j '' s) := by
    rw [← Algebra.map_top, ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs, AlgHom.map_adjoin,
      Set.image_image]
    simp only [hf]
  have hbase : IsBaseChange K f.toLinearMap := by
    refine .of_comp (TensorProduct.isBaseChange O₀ B O) ?_
    convert hj
    ext b
    exact hf b
  -- `f` is injective because `O ⊗[O₀] B` is flat over `O`
  have hinj : Function.Injective f := fun x y hxy ↦
    Algebra.TensorProduct.includeRight_injective (A := K) (FaithfulSMul.algebraMap_injective O K)
      (hbase.equiv.injective (by simpa using hxy))
  let e : O ⊗[O₀] B ≃ₐ[O] f.range := AlgEquiv.ofInjective f hinj
  rw [← hrange]
  exact ⟨.of_linearEquiv e.symm.toLinearEquiv, .of_comp (.ofEquiv e.toLinearEquiv) hbase⟩

/-- **Spreading out an affine group.** Let `G` be an affine group of finite type over an extension `K` of a field `k₀`.
There is a finitely generated `k₀`-subalgebra `O` of `K` over which `G` has a flat model of finite type. -/
theorem exists_flatModel (k₀ : Type v) [Field k₀] {K : Type u} [Field K] [Algebra k₀ K] (H : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K H] : ∃ O : Subalgebra k₀ K, O.FG ∧ Nonempty (FlatModel O H) := by
  -- a flat model `B` of the algebra `H` over a finitely generated subalgebra `O₀`, and generators `s` of `B`
  have : Algebra.FinitePresentation K H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨O₀, B, _, _, hO₀, _, _, ⟨e⟩⟩ := Module.Flat.exists_subalgebra_fg_of_finitePresentation k₀ K H
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType O₀ B).out
  let j : B →ₐ[O₀] H := (e.symm.toAlgHom.restrictScalars O₀).comp Algebra.TensorProduct.includeRight
  have hj : IsBaseChange K j.toLinearMap := .of_equiv e.symm.toLinearEquiv fun _ ↦ rfl
  have hjs : Algebra.adjoin K (j '' s) = ⊤ :=
    FlatModel.adjoin_image_one_tmul_eq_top (f := e.symm.toAlgHom) e.symm.surjective hs
  -- `O` is generated by `O₀` and the coefficients of the Hopf operations on the generators `j b` of `H`
  obtain ⟨C, hC⟩ := exists_finset_forall_isStableUnderHopfOps_adjoin k₀ (s.finite_toSet.image j) hjs
  let O : Subalgebra k₀ K := O₀ ⊔ Algebra.adjoin k₀ C
  let : Algebra O₀ O := (Subalgebra.inclusion le_sup_left).toAlgebra
  have : IsScalarTower O₀ O K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower O₀ O H := .of_algebraMap_eq fun _ ↦ rfl
  -- these generators generate the coordinate ring of the model over `O`
  obtain ⟨_, hbase⟩ := flat_and_isBaseChange_adjoin (O := O) hj hs
  have : Algebra.FiniteType O (Algebra.adjoin O (j '' s)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, s.finite_toSet.image j, rfl⟩)
  exact ⟨O, hO₀.sup (Subalgebra.fg_adjoin_finset C), FlatModel.nonempty_of_isStableUnderHopfOps _ hbase
    (hC O (Algebra.subset_adjoin.trans (le_sup_right (a := O₀))))⟩

end Functoriality
