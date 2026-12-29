/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Semilocal.Basic
public import TauCeti.NumberTheory.LocalField.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic

/-!
# Completions of a finite extension

Let `F' / F` be a finite extension of global function fields, `v` a place of `F` and `w` a place of `F'` above `v`. This
file is about the extension `F'_w / F_v` of the completions.

*The extension.* The places above `v` form the type `{w : Place k' F' // w.restrict k F = v}`. For `w` in this type,
`F'_w` is an algebra over `F_v` by an instance of TauCeti in the scope `PlaceCompletionExtension`. This file adds the
instances that `F'_w` is of finite dimension over `F_v` (`finiteDimensional_completionFibre`), that it is separable over
`F_v` if `F'` is separable over `F` (`isSeparable_completionFibre`), and that the valuations are compatible
(`valuativeExtension_completionFibre`).

*Embeddings.* Every embedding of `F'` in an extension of `F_v` extends to an embedding of `F'_w`, for some place `w`
above `v` (`exists_algHom_completion_eq`), and the extension to `F'_w` is unique (`algHom_completion_ext`).

*Norms.* `completionNorm h` is the norm `F'_wˣ → F_vˣ`, for a proof `h` that `w` lies above `v`. The order of `x` is
multiplied by the relative degree of `w` (`ord_completionNorm`), because this is the inertia degree of `F'_w / F_v`
(`inertiaDegree_completionFibre`). At an unramified place, the elements whose order is a multiple of the relative degree
are norms (`exists_completionNorm_eq`). The norm is the identity for `F' = F` (`completionNorm_self`), and it is
transitive in towers (`completionNorm_completionNorm`).
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F'] {v : Place k F}

/-! ### Embeddings -/

/-- The completion `F'_w` is a finite extension of `F_v`. -/
instance finiteDimensional_completionFibre (w : {w : Place k' F' // w.restrict k F = v}) :
    FiniteDimensional v.Completion w.val.Completion := v.finiteDimensional_completion w.val w.property

/-- If `F' / F` is separable, then `F'_w / F_v` is separable. -/
instance isSeparable_completionFibre [Algebra.IsSeparable F F'] (w : {w : Place k' F' // w.restrict k F = v}) :
    Algebra.IsSeparable v.Completion w.val.Completion := v.isSeparable_completion w.val w.property

/-- A homomorphism of algebras over `F_v` from `F'_w` to `M` is determined by its values on `F'`. -/
theorem algHom_completion_ext {w : {w : Place k' F' // w.restrict k F = v}} {M : Type*} [Semiring M]
    [Algebra v.Completion M] {f g : w.val.Completion →ₐ[v.Completion] M}
    (h : ∀ x : F', f (w.val.completionEmbedding x) = g (w.val.completionEmbedding x)) : f = g := by
  refine AlgHom.ext fun z ↦ ?_
  -- `F_v ⊗ F'` maps onto `F'_w`
  obtain ⟨t, rfl⟩ := (Function.surjective_eval w).comp (Place.completionSemilocalHom_surjective k' F' v) z
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Function.comp_apply, Function.eval, Place.completionSemilocalHom_tmul, map_mul, map_mul, f.commutes, g.commutes,
      h]
  | add s t hs ht => simp_all

variable [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F']

variable (k') in
/-- An embedding over `F` of `F'` in an extension `M` of `F_v` extends to an embedding over `F_v` of the completion of
`F'` at some place above `v`.

*Proof.* The product of the completions of `F'` at the places above `v` is `F_v ⊗ F'`, so it maps to `M`. Exactly one of
the idempotents that belong to the factors goes to `1`, and the homomorphism depends only on this factor. -/
theorem exists_algHom_completion_eq {M : Type*} [CommRing M] [IsDomain M] [Algebra F M] [Algebra v.Completion M]
    [IsScalarTower F v.Completion M] (φ : F' →ₐ[F] M) :
    ∃ (w : {w : Place k' F' // w.restrict k F = v}) (φ' : w.val.Completion →ₐ[v.Completion] M),
      ∀ x : F', φ' (w.val.completionEmbedding x) = φ x := by
  classical
  have : Finite k' := IsGlobalFunctionField.finite F'
  have := Place.moduleFinite_integralClosure_of_isFunctionField F' v (IsGlobalFunctionField.isFunctionField k F)
  have := Fintype.ofFinite {w : Place k' F' // w.restrict k F = v}
  -- the homomorphism `f` from the product
  let e := Place.completionSemilocalEquiv k' F' v
  let f := (Algebra.TensorProduct.lift (Algebra.ofId v.Completion M) φ fun _ _ ↦ .all _ _).comp e.symm.toAlgHom
  have hf (x : F') : f (fun w ↦ w.val.completionEmbedding x) = φ x := by
    have : e (1 ⊗ₜ x) = fun w ↦ w.val.completionEmbedding x := funext fun w ↦ by simp [e]
    simp [f, ← this]
  -- the factor `w` whose idempotent goes to `1`
  obtain ⟨w, hw⟩ : ∃ w, f (Pi.single w 1) = 1 := by
    by_contra! h
    have h0 (w) : f (Pi.single w 1) = 0 := (IsIdempotentElem.iff_eq_zero_or_one.1 (by
      rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, one_mul])).resolve_right (h w)
    exact one_ne_zero (α := M) (by rw [← map_one f, ← Finset.univ_sum_single 1, map_sum]; simp [h0])
  have hf' (x) : f (Pi.single w (x w)) = f x := by
    rw [← mul_one (f x), ← hw, ← map_mul, ← Pi.single_mul_right, mul_one]
  let φ' : w.val.Completion →ₐ[v.Completion] M := .ofLinearMap (f.toLinearMap.comp (LinearMap.single v.Completion
    (fun w : {w : Place k' F' // w.restrict k F = v} ↦ w.val.Completion) w)) hw fun x y ↦ by simp [Pi.single_mul]
  exact ⟨w, φ', fun x ↦ (hf' fun w ↦ w.val.completionEmbedding x).trans (hf x)⟩

/-! ### Norms -/

/-- The valuation of `F'_w` extends the one of `F_v`. -/
instance valuativeExtension_completionFibre (w : {w : Place k' F' // w.restrict k F = v}) :
    ValuativeExtension v.Completion w.val.Completion :=
  .of_isNonarchimedeanLocalField v.Completion w.val.Completion

/-- The **norm** of the extension `F'_w / F_v` of completions, for a place `w` of `F'` above the place `v` of `F`. -/
noncomputable def completionNorm {w : Place k' F'} (h : w.restrict k F = v) : w.Completionˣ →ₜ* v.Completionˣ :=
  letI := v.completionExtensionAlgebra w h
  { TauCeti.Algebra.normUnits v.Completion with
    continuous_toFun :=
      have := valuativeExtension_completionFibre ⟨w, h⟩
      continuous_normUnits v.Completion w.Completion }

/-- As an element of `F_v`, the norm of `x` is the norm of the extension of fields `F'_w / F_v`. -/
theorem coe_completionNorm (w : {w : Place k' F' // w.restrict k F = v}) (x : w.val.Completionˣ) :
    (completionNorm w.2 x : v.Completion) = Algebra.norm v.Completion (x : w.val.Completion) :=
  Algebra.coe_normUnits v.Completion x

/-- For `F' = F` the norm is the identity. -/
theorem completionNorm_self (h : v.restrict k F = v) (x : v.Completionˣ) : completionNorm h x = x := by
  -- the algebra structure is the one of `F_v` over itself
  have h' : v.completionExtensionAlgebra v h = .id v.Completion := Algebra.algebra_ext _ _ fun x ↦
    DFunLike.congr_fun ((v.algebraMap_completionExtensionAlgebra v h).trans v.completionExtension_self) x
  have h'' : @Algebra.norm v.Completion v.Completion _ _ (v.completionExtensionAlgebra v h) = .id v.Completion := by
    rw [h', Algebra.norm_self]
  exact Units.ext ((coe_completionNorm ⟨v, h⟩ x).trans (DFunLike.congr_fun h'' _))

section Tower

variable {k'' F'' : Type} [Field k''] [Field F''] [Algebra k k''] [Algebra k' k''] [Algebra k'' F''] [Algebra k F'']
  [Algebra k' F''] [Algebra F F''] [Algebra F' F''] [IsScalarTower k k'' F''] [IsScalarTower k F F'']
  [IsScalarTower k' k'' F''] [IsScalarTower k' F' F''] [IsScalarTower F F' F''] [FiniteDimensional F F'']
  [FiniteDimensional F' F''] [IsGlobalFunctionField k'' F'']

/-- Norms are transitive: for places `u`, `w` and `v` of a tower `F'' / F' / F` that lie above each other, the norm of
`F''_u / F_v` is the composition of the norms of `F''_u / F'_w` and `F'_w / F_v`. -/
theorem completionNorm_completionNorm {w : Place k' F'} {u : Place k'' F''} (h : w.restrict k F = v)
    (h' : u.restrict k' F' = w) (h'' : u.restrict k F = v) (x : u.Completionˣ) :
    completionNorm h (completionNorm h' x) = completionNorm h'' x := by
  let _ := v.completionExtensionAlgebra w h
  let _ := w.completionExtensionAlgebra u h'
  let _ := v.completionExtensionAlgebra u h''
  have : IsScalarTower v.Completion w.Completion u.Completion := .of_algebraMap_eq' <| by
    rw [v.algebraMap_completionExtensionAlgebra u h'', w.algebraMap_completionExtensionAlgebra u h',
      v.algebraMap_completionExtensionAlgebra w h, v.completionExtension_comp w h u h']
  refine Units.ext ((coe_completionNorm ⟨w, h⟩ _).trans (.trans ?_ (coe_completionNorm ⟨u, h''⟩ x).symm))
  exact (congrArg (Algebra.norm v.Completion) (coe_completionNorm ⟨u, h'⟩ x)).trans Algebra.norm_norm

end Tower

/-- The ramification index of the extension `F'_w / F_v` of local fields is the ramification index of `w`. -/
theorem ramificationIndex_completionFibre (w : {w : Place k' F' // w.restrict k F = v}) :
    ramificationIndex v.Completion w.val.Completion = Place.ramificationIdx F w.val :=
  ramificationIndex_eq_iff.2 fun x ↦ by
    simp [-normalizedValuation_algebraMap, Place.normalizedValuation_completion, ← ofAdd_nsmul]

/-- The inertia degree of the extension `F'_w / F_v` of local fields is the relative degree of `w`. -/
theorem inertiaDegree_completionFibre (w : {w : Place k' F' // w.restrict k F = v}) :
    inertiaDegree v.Completion w.val.Completion = Place.relativeDegree k F w.val := by
  -- for both notions, the product with the ramification index is the degree of the extension
  refine Nat.eq_of_mul_eq_mul_left (ramificationIndex_pos (K := v.Completion) (L := w.val.Completion)) ?_
  rw [ramificationIndex_mul_inertiaDegree, ramificationIndex_completionFibre]
  exact v.finrank_completion w.val w.2

/-- The order of the norm of `x` is the order of `x`, multiplied by the relative degree of `w`. -/
theorem ord_completionNorm {w : Place k' F'} (h : w.restrict k F = v) (x : w.Completionˣ) :
    v.completionPlace.ord (completionNorm h x : v.Completion) =
      Place.relativeDegree k F w * w.completionPlace.ord (x : w.Completion) := by
  lift w to {w : Place k' F' // w.restrict k F = v} using h
  have key := toAdd_normalizedValuation_norm (K := v.Completion) x
  rwa [Place.normalizedValuation_completion, Place.normalizedValuation_completion, inertiaDegree_completionFibre] at key

/-- Let `w` be unramified over `v`. Then the elements of `F_vˣ` whose order is a multiple of the relative degree of `w`
are norms from `F'_wˣ`. -/
theorem exists_completionNorm_eq {w : Place k' F'} (h : w.restrict k F = v) (he : Place.ramificationIdx F w = 1)
    {x : v.Completionˣ} (hx : (Place.relativeDegree k F w : ℤ) ∣ v.completionPlace.ord (x : v.Completion)) :
    ∃ y, completionNorm h y = x := by
  lift w to {w : Place k' F' // w.restrict k F = v} using h
  have : IsUnramified v.Completion w.val.Completion :=
    (isUnramified_iff_ramificationIndex_eq_one _ _).2 ((ramificationIndex_completionFibre w).trans he)
  have key := (mem_normGroup_iff_dvd_normalizedValuation (K := v.Completion) (L := w.val.Completion) (x := x)).2 (by
    rwa [inertiaDegree_completionFibre, Place.normalizedValuation_completion, toAdd_ofAdd])
  rwa [normGroup_def] at key

end Functoriality
