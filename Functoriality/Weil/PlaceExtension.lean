/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.CompletionExtension
public import Functoriality.Weil.FiniteExtension
public import Functoriality.Weil.LocalRestriction
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
import Functoriality.Weil.Density

/-!
# The Weil groups of the completions of a finite extension

Let `F' / F` be a finite extension of global function fields with an embedding `ι` of `F'` in the separable closure of
`F`. Let `v` be a place of `F` and `w` a place of `F'` above `v`. This file compares the inclusion of the Weil group of
`F'` in the one of `F` with the inclusion of the Weil group of `F'_w` in the one of `F_v`.

Consider an embedding `i` of the algebraic closure of `F` in the one of `F_v`, and an embedding `j` of `F'_w` in the
separable closure of `F_v` over `F_v`. They *agree on `F'`* if `j(x) = i(ι(x))` for all `x ∈ F'`.

* `exists_placeEmbedding_algHom_completion_eq`: for every `w` there are `i` and `j` that agree on `F'`. Conversely, for
  every `i` there are `w` and `j` that agree with `i` on `F'` (`exists_algHom_completion_eq`).
* `exists_extend_weilRestriction_eq`: if `i` and `j` agree on `F'`, then the homomorphisms between the Weil groups of
  `F'_w`, `F_v`, `F'` and `F` form a commutative square, for some embedding of the algebraic closure of `F'` in the one
  of `F'_w`.
* `exists_weilRestriction_eq_of_extend_eq`: an element of the Weil group of `F'` that comes from the Weil group of `F_v`
  comes from the Weil group of `F'_w`, for some `w` above `v`.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F'] {v : Place k F}

section Embedding

variable (ι : F' →ₐ[F] SeparableClosure F) (w : {w : Place k' F' // w.restrict k F = v})

/-- For every place `w` of `F'` above `v` there are an embedding of the algebraic closure of `F` in the one of `F_v` and
an embedding of `F'_w` in the separable closure of `F_v` that agree on `F'`. -/
theorem exists_placeEmbedding_algHom_completion_eq :
    ∃ (i : PlaceEmbedding v) (j : w.val.Completion →ₐ[v.Completion] SeparableClosure v.Completion),
      ∀ x : F', j (w.val.completionEmbedding x) = i.restrictSeparableClosure (ι x) := by
  have : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_algHom F (SeparableClosure F) ι
  let j : w.val.Completion →ₐ[v.Completion] SeparableClosure v.Completion := IsSepClosed.lift
  -- the restriction of `j` to `F'`, with values in the algebraic closure of `F_v`
  let f : F' →ₐ[F] AlgebraicClosure v.Completion :=
    { (algebraMap (SeparableClosure v.Completion) (AlgebraicClosure v.Completion)).comp
        ((j : w.val.Completion →+* SeparableClosure v.Completion).comp
          (w.val.completionEmbedding : F' →+* w.val.Completion)) with
      commutes' x := by
        change algebraMap _ _ (j (w.val.completionEmbedding (algebraMap F F' x))) = _
        rw [← v.completionExtension_completionEmbedding _ w.property, ← Place.algebraMap_completionFibreAlgebra,
          j.commutes, ← v.algebraMap_completion, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] }
  -- the algebraic closure of `F` is an algebraic extension of `F'`, so `f` extends to it
  let _ : Algebra F' (AlgebraicClosure F) :=
    ((algebraMap (SeparableClosure F) (AlgebraicClosure F)).comp (ι : F' →+* SeparableClosure F)).toAlgebra
  have : IsScalarTower F F' (AlgebraicClosure F) := .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.IsAlgebraic F' (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) F'
  obtain ⟨i, hi⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := AlgebraicClosure F) f
  exact ⟨i, j, fun x ↦ Subtype.ext ((DFunLike.congr_fun hi x).symm.trans (i.coe_restrictSeparableClosure_apply _).symm)⟩

variable {ι w}

/-- If `i` and `j` agree on `F'`, then some embedding for `F'_w` agrees with `i` on the separable closure of `F'`. -/
private theorem exists_placeEmbedding_eq {i : PlaceEmbedding v}
    {j : w.val.Completion →ₐ[v.Completion] SeparableClosure v.Completion}
    (hj : ∀ x : F', j (w.val.completionEmbedding x) = i.restrictSeparableClosure (ι x)) :
    ∃ i' : PlaceEmbedding w.val, ∀ y : SeparableClosure F',
      separableClosureRingEquiv v.Completion w.val.Completion j (i'.restrictSeparableClosure y) =
        i.restrictSeparableClosure (separableClosureRingEquiv F F' ι y) := by
  let e := separableClosureRingEquiv F F' ι
  let e' := separableClosureRingEquiv v.Completion w.val.Completion j
  -- the embedding of the separable closures
  let f : SeparableClosure F' →ₐ[F'] SeparableClosure w.val.Completion :=
    { (e'.symm : SeparableClosure v.Completion →+* SeparableClosure w.val.Completion).comp
        ((i.restrictSeparableClosure : SeparableClosure F →+* SeparableClosure v.Completion).comp
          (e : SeparableClosure F' →+* SeparableClosure F)) with
      commutes' x := by
        simp [e, e', ← hj, IsScalarTower.algebraMap_apply F' w.val.Completion (SeparableClosure w.val.Completion)] }
  -- it extends to the algebraic closures
  have : IsScalarTower F' (SeparableClosure w.val.Completion) (AlgebraicClosure w.val.Completion) :=
    .to₁₃₄ F' w.val.Completion _ _
  obtain ⟨i', hi'⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := AlgebraicClosure F')
    ((IsScalarTower.toAlgHom F' _ (AlgebraicClosure w.val.Completion)).comp f)
  have hf (y : SeparableClosure F') : i'.restrictSeparableClosure y = f y :=
    Subtype.ext ((i'.coe_restrictSeparableClosure_apply y).trans (DFunLike.congr_fun hi' y))
  exact ⟨i', fun y ↦ (congrArg e' (hf y)).trans (e'.apply_symm_apply _)⟩

/-- The embedding of the separable closure of `F` in the one of `F_v` commutes with the Galois group of `F_v`. -/
private theorem restrictSeparableClosure_decompositionHom (i : PlaceEmbedding v)
    (g : Field.absoluteGaloisGroup v.Completion) (x : SeparableClosure F) :
    i.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv F (decompositionHom i g) x) =
      absoluteGaloisGroupRestrictEquiv v.Completion g (i.restrictSeparableClosure x) := by
  rw [← (absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff i).2 fun x ↦ (apply_decompositionHom_smul i g x).symm,
    absoluteGaloisGroupMap_commutes]

end Embedding

section WeilGroup

variable [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F'] {ι : F' →ₐ[F] SeparableClosure F}
  {i : PlaceEmbedding v}

/-- Let the embeddings `i` of the algebraic closure of `F` and `j` of `F'_w` agree on `F'`. Then the inclusion of the
Weil group of `F'_w` in the one of `F_v` and the inclusion of the Weil group of `F'` in the one of `F` are compatible,
for some embedding of the algebraic closure of `F'` in the one of `F'_w`. -/
theorem exists_extend_weilRestriction_eq {w : {w : Place k' F' // w.restrict k F = v}}
    {j : w.val.Completion →ₐ[v.Completion] SeparableClosure v.Completion}
    (hj : ∀ x : F', j (w.val.completionEmbedding x) = i.restrictSeparableClosure (ι x)) :
    ∃ i' : PlaceEmbedding w.val, ∀ a : ClassFieldTheory.WeilGroup w.val.Completion,
      WeilGroup.extend k k' ι (weilRestriction i' a) =
        weilRestriction i (ClassFieldTheory.weilTransfer v.Completion w.val.Completion j a) := by
  obtain ⟨i', hi'⟩ := exists_placeEmbedding_eq hj
  refine ⟨i', fun a ↦ WeilGroup.toGalois_injective ((absoluteGaloisGroupRestrictEquiv F).injective
    (AlgEquiv.ext fun x ↦ i.restrictSeparableClosure.toRingHom.injective ?_))⟩
  obtain ⟨y, rfl⟩ := (separableClosureRingEquiv F F' ι).surjective x
  change i.restrictSeparableClosure _ = i.restrictSeparableClosure _
  rw [WeilGroup.toGalois_extend, absoluteGaloisGroupExtend_apply_separableClosureRingEquiv, ← hi',
    toGalois_weilRestriction, toGalois_weilRestriction, restrictSeparableClosure_decompositionHom,
    restrictSeparableClosure_decompositionHom, ← hi', ClassFieldTheory.weilToAbsolute_weilTransfer,
    absoluteGaloisGroupExtend_apply_separableClosureRingEquiv]

/-- Let `u` be an element of the Weil group of `F'` that comes from an element `g` of the Weil group of `F_v`. Then `u`
and `g` come from the same element of the Weil group of `F'_w`, for some place `w` of `F'` above `v`.

*Proof.* Take `w` and an embedding of `F'_w` that agrees with `i` on `F'`. Then `g` acts trivially on `F'`, and so on
`F'_w`. -/
theorem exists_weilRestriction_eq_of_extend_eq {g : ClassFieldTheory.WeilGroup v.Completion} {u : WeilGroup k' F'}
    (hu : WeilGroup.extend k k' ι u = weilRestriction i g) :
    ∃ (w : {w : Place k' F' // w.restrict k F = v}) (i' : PlaceEmbedding w.val)
      (j : w.val.Completion →ₐ[v.Completion] SeparableClosure v.Completion)
      (a : ClassFieldTheory.WeilGroup w.val.Completion),
      weilRestriction i' a = u ∧ ClassFieldTheory.weilTransfer v.Completion w.val.Completion j a = g := by
  -- a place `w` and an embedding `j` of `F'_w` that agrees with `i` on `F'`
  obtain ⟨w, j, hj⟩ := exists_algHom_completion_eq k' (v := v) (i.restrictSeparableClosure.comp ι)
  obtain ⟨i', hi'⟩ := exists_extend_weilRestriction_eq (ι := ι) (i := i) hj
  obtain ⟨a, rfl⟩ : g ∈ (ClassFieldTheory.weilTransfer v.Completion w.val.Completion j).range := by
    rw [ClassFieldTheory.range_weilTransfer, Subgroup.mem_comap, mem_range_absoluteGaloisGroupExtend_iff,
      mem_galoisSubgroup_iff]
    let σ := absoluteGaloisGroupRestrictEquiv v.Completion (ClassFieldTheory.weilToAbsolute v.Completion g)
    refine DFunLike.congr_fun (algHom_completion_ext (f := (σ : _ →ₐ[v.Completion] _).comp j) (g := j) fun x ↦ ?_)
    -- the image of `u` in the Galois group of `F` fixes `F'`
    have hx : absoluteGaloisGroupRestrictEquiv F (WeilGroup.toGalois k F (WeilGroup.extend k k' ι u)) (ι x) = ι x := by
      rw [WeilGroup.toGalois_extend]
      exact (mem_galoisSubgroup_iff F F' ι).1 ((mem_range_absoluteGaloisGroupExtend_iff F F' ι).1 ⟨_, rfl⟩) x
    change σ (j _) = _
    rw [hj, AlgHom.comp_apply, ← restrictSeparableClosure_decompositionHom, ← toGalois_weilRestriction, ← hu, hx]
  exact ⟨w, i', j, a, WeilGroup.extend_injective ι ((hi' a).trans hu.symm), rfl⟩

end WeilGroup

end Functoriality
