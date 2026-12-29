/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.CompletionExtension
public import Functoriality.FunctionField.Idele
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
import Functoriality.FunctionField.IdeleTopology
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FiniteField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# The norm of ideles

Let `F' / F` be a finite extension of global function fields with fields of constants `k'` and `k`. It may be
inseparable.

* `Idele.norm k k' F F'`: the norm from the ideles of `F'` to the ideles of `F`. The component at `v` is the product of
  the norms of the completions (`completionNorm`) over the places above `v` (`Idele.toLocal_norm`). There are finitely
  many, and at almost all `v` the factors are units.
* `Idele.norm_ofLocal`, `Idele.norm_rational`: the norm on `F'_wˣ` and on `F'ˣ`.
* `Idele.norm_self`, `Idele.norm_norm`: the norm is the identity for `F' = F`, and it is transitive in towers.
* `Idele.degree_norm`: the degree of an idele is multiplied by `[k' : k]`.
* `Idele.exists_norm_eq_ofLocal`: elements of `F_vˣ` that are norms from the ideles of an extension of the constants.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F']

namespace Idele

omit [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F'] in
variable (k F) in
/-- If something holds at almost all places of `F'`, then for almost all places `v` of `F` it holds at all places
above `v`. -/
private theorem eventually_forall_restrict_eq {p : Place k' F' → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : Place k F in cofinite, ∀ w : Place k' F', w.restrict k F = v → p w := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 h).image fun w ↦ w.restrict k F).subset fun v hv ↦ ?_)
  simpa [and_comm] using hv

/-- The product of the norms of units is a unit. -/
private theorem finprod_completionNorm_mem_unitGroup {v : Place k F} {x : ∀ w : Place k' F', w.Completionˣ}
    (hx : ∀ w : Place k' F', w.restrict k F = v → x w ∈ w.completionPlace.integers.unitGroup) :
    ∏ᶠ w : {w : Place k' F' // w.restrict k F = v}, completionNorm w.2 (x w.1) ∈
      v.completionPlace.integers.unitGroup :=
  finprod_induction (· ∈ v.completionPlace.integers.unitGroup) (one_mem _) (fun _ _ ↦ mul_mem) fun w ↦ by
    have := hx w.1 w.2
    rw [Place.mem_unitGroup_iff_ord_eq_zero] at this ⊢
    rw [ord_completionNorm, this, mul_zero]

variable (k k' F F') in
/-- The **norm of ideles**: the component at `v` of the norm of `x` is the product of the norms of the components of `x`
at the places above `v`. -/
noncomputable def norm : Idele k' F' →ₜ* Idele k F :=
  (equivIdeleGroup k F).symm.toContinuousMonoidHom.comp <| .comp
    { toFun x := ⟨fun v ↦ ∏ᶠ w : {w : Place k' F' // w.restrict k F = v}, completionNorm w.2 (x w.1), by
        exact (eventually_forall_restrict_eq k F x.2).mono fun v ↦ finprod_completionNorm_mem_unitGroup⟩
      map_one' := RestrictedProduct.ext _ _ fun v ↦ by simp
      map_mul' x y := RestrictedProduct.ext _ _ fun v ↦ (finprod_congr fun w ↦ map_mul _ _ _).trans
        (finprod_mul_distrib (Set.toFinite _) (Set.toFinite _))
      continuous_toFun := by
        -- it is enough to look at the ideles that are units at all places of a set `T` with a finite complement
        refine RestrictedProduct.continuous_dom.2 fun T hT ↦ ?_
        -- their norms are units at all places `v` such that `T` contains the places above `v`
        have hT' := le_principal_iff.2 (eventually_forall_restrict_eq k F (le_principal_iff.1 hT))
        refine (continuous_restrictedProduct_iff_of_forall_mem hT' fun x v hv ↦ ?_).2 (continuous_pi fun v ↦ ?_)
        · exact finprod_completionNorm_mem_unitGroup fun w hw ↦ eventually_principal.1 x.2 w (hv w hw)
        · exact continuous_finprod (fun w ↦ (map_continuous (completionNorm w.2)).comp
            (RestrictedProduct.continuous_eval w.1)) (locallyFinite_of_finite _) }
    (equivIdeleGroup k' F').toContinuousMonoidHom

/-- The components of the norm of an idele. -/
theorem toLocal_norm (v : Place k F) (x : Idele k' F') :
    toLocal v (norm k k' F F' x) =
      ∏ᶠ w : {w : Place k' F' // w.restrict k F = v}, completionNorm w.2 (toLocal w.1 x) := by
  simp only [← equivIdeleGroup_apply]
  exact congrArg (fun y : IdeleGroup k F ↦ y v) ((equivIdeleGroup k F).apply_symm_apply _)

/-- The norm of an idele that is concentrated at a place `w` above `v`. -/
theorem norm_ofLocal {v : Place k F} {w : Place k' F'} (h : w.restrict k F = v) (x : w.Completionˣ) :
    norm k k' F F' (ofLocal w x) = ofLocal v (completionNorm h x) := by
  refine ext_toLocal fun u ↦ ?_
  rw [toLocal_norm]
  -- at the places different from `w` the factor is `1`
  have hu (w' : {w' : Place k' F' // w'.restrict k F = u}) (hw' : w'.1 ≠ w) :
      completionNorm w'.2 (toLocal w'.1 (ofLocal w x)) = 1 := by rw [toLocal_ofLocal_of_ne hw', map_one]
  obtain rfl | huv := eq_or_ne u v
  · rw [finprod_eq_single _ ⟨w, h⟩ fun w' hw' ↦ hu w' fun h' ↦ hw' (Subtype.ext h'), toLocal_ofLocal_same,
      toLocal_ofLocal_same]
  · rw [toLocal_ofLocal_of_ne huv]
    exact finprod_eq_one_of_forall_eq_one fun w' ↦ hu w' fun h' ↦ huv (w'.2.symm.trans (h' ▸ h))

/-- For `F' = F` the norm of ideles is the identity. -/
@[simp]
theorem norm_self (x : Idele k F) : norm k k F F x = x :=
  mem_of_forall_ofLocal_toLocal_mem (N := (norm k k F F : Idele k F →* Idele k F).eqLocus (.id _))
    (isClosed_eq (norm k k F F).continuous continuous_id) fun v ↦
      (norm_ofLocal v.restrict_self _).trans (congrArg _ (completionNorm_self _ _))

/-- On `F'ˣ` the norm of ideles is the norm of the extension `F' / F`. -/
theorem norm_rational (b : F'ˣ) :
    norm k k' F F' (rational k' b) = rational k (Units.map (Algebra.norm F) b) := by
  have : Finite k' := IsGlobalFunctionField.finite F'
  refine ext_toLocal fun v ↦ Units.ext ?_
  -- the image in `F_v` of the norm of `b` is the product of the norms of the images of `b`
  have key := v.completionEmbedding_norm k' (IsGlobalFunctionField.isFunctionField k F) (b : F')
  rw [← v.algebraMap_completion] at key
  rw [toLocal_norm, toLocal_rational]
  refine ((Units.coeHom v.Completion).map_finprod (Set.toFinite _)).trans (.trans (finprod_congr fun w ↦ ?_) key.symm)
  refine (coe_completionNorm w _).trans (congrArg (Algebra.norm v.Completion) ?_)
  rw [toLocal_rational, Units.coe_map, MonoidHom.coe_ofClass, w.1.algebraMap_completion]

/-- The degree of the norm of an idele. -/
theorem degree_norm (x : Idele k' F') :
    degree (norm k k' F F' x) = degree x ^ Module.finrank k k' := by
  -- both sides are continuous homomorphisms, so it is enough to look at the ideles that are concentrated at a place `w`
  have hN : IsClosed {x : Idele k' F' | degree (norm k k' F F' x) = degree x ^ Module.finrank k k'} :=
    isClosed_eq (continuous_degree.comp (map_continuous _)) (continuous_degree.pow _)
  refine mem_of_forall_ofLocal_toLocal_mem (N := (degree.comp (norm k k' F F' : Idele k' F' →* Idele k F)).eqLocus
    ((powMonoidHom (Module.finrank k k')).comp degree)) hN fun w ↦ ?_
  change degree (norm k k' F F' (ofLocal w _)) = degree (ofLocal w _) ^ _
  rw [norm_ofLocal rfl, degree_ofLocal, degree_ofLocal, ord_completionNorm, ← ofAdd_nsmul, nsmul_eq_mul]
  -- there the statement is the formula for the degree of a place of `F'`
  have h : (Module.finrank k k' : ℤ) * w.degree = Place.relativeDegree k F w * (w.restrict k F).degree := by
    exact_mod_cast Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F w
  exact congrArg _ (by linear_combination -w.completionPlace.ord (toLocal w x : w.Completion) * h)

/-- **Norms in an extension of the constants**: if `F' = F k'`, then an element `x` of `F_vˣ` is a norm from the ideles
of `F'` as soon as `[k' : k]` divides `ord_v(x) * deg(v)`. -/
theorem exists_norm_eq_ofLocal (h : constantCompositum F k' F' = ⊤) {v : Place k F} {x : v.Completionˣ}
    (hx : (Module.finrank k k' : ℤ) ∣ v.completionPlace.ord (x : v.Completion) * v.degree) :
    ∃ y, norm k k' F F' y = ofLocal v x := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  have : Finite k := IsGlobalFunctionField.finite F
  have : Finite k' := IsGlobalFunctionField.finite F'
  obtain ⟨w, hw : w.restrict k F = v⟩ := Place.restrict_surjective_of_finiteDimensional hF
    (IsGlobalFunctionField.isFunctionField k' F') v
  -- let `f` be the relative degree of the place `w` above `v`, so that `[k' : k] * deg(w) = f * deg(v)`
  have hf := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F w
  -- then `f` divides the order of `x`, because `deg(w)` divides every `n` such that `deg(v)` divides `[k' : k] * n`
  have hfx : (Place.relativeDegree k F w : ℤ) ∣ v.completionPlace.ord (x : v.Completion) := by
    obtain ⟨n, hn⟩ := Int.natCast_dvd.1 hx
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
    obtain ⟨m, rfl⟩ := (Place.degree_dvd_iff_of_constantCompositum_eq_top hF
      (IsGlobalFunctionField.isIntegrallyClosedIn k F) h w n).2 ⟨_, by rw [hw, ← hn, mul_comm]⟩
    rw [← mul_assoc, hf, hw, mul_right_comm] at hn
    exact Int.natCast_dvd.2 ⟨m, Nat.eq_of_mul_eq_mul_right (v.one_le_degree_of_isFunctionField hF) hn⟩
  -- since `w` is unramified over `v`, it follows that `x` is a norm from `F'_wˣ`
  obtain ⟨y, rfl⟩ := exists_completionNorm_eq hw
    (Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h w) hfx
  exact ⟨ofLocal w y, norm_ofLocal hw y⟩

section Tower

variable {k'' F'' : Type} [Field k''] [Field F''] [Algebra k k''] [Algebra k' k''] [Algebra k'' F''] [Algebra k F'']
  [Algebra k' F''] [Algebra F F''] [Algebra F' F''] [IsScalarTower k k'' F''] [IsScalarTower k F F'']
  [IsScalarTower k' k'' F''] [IsScalarTower k' F' F''] [IsScalarTower F F' F''] [FiniteDimensional F F'']
  [FiniteDimensional F' F''] [IsGlobalFunctionField k'' F'']

/-- The norm of ideles is transitive in towers `F'' / F' / F`. -/
theorem norm_norm (x : Idele k'' F'') : norm k k' F F' (norm k' k'' F' F'' x) = norm k k'' F F'' x := by
  -- it is enough to look at the ideles that are concentrated at one place `u` of `F''`
  let N : Idele k'' F'' →ₜ* Idele k F := (norm k k' F F').comp (norm k' k'' F' F'')
  refine mem_of_forall_ofLocal_toLocal_mem (N := (N : Idele k'' F'' →* Idele k F).eqLocus (norm k k'' F F''))
    (isClosed_eq N.continuous (norm k k'' F F'').continuous) fun u ↦ ?_
  change norm k k' F F' (norm k' k'' F' F'' (ofLocal u _)) = norm k k'' F F'' (ofLocal u _)
  have hu : (u.restrict k' F').restrict k F = u.restrict k F := Place.restrict_restrict u
  rw [norm_ofLocal rfl, norm_ofLocal hu, norm_ofLocal rfl, completionNorm_completionNorm]

end Tower

end Idele

end Functoriality
