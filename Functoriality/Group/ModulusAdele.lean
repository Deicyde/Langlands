/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Modulus
import Functoriality.Group.Density
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The adelic modulus character is the product of the local ones

Let `P` be a parabolic subgroup of an affine algebraic group over a global function field `F`. The modulus character of
`P(𝔸)` is the product of the modulus characters of the groups `P(F_v)`:

  `δ_P(p) = ∏ v, δ_{P, v}(p_v)` for `p ∈ P(𝔸)` with components `p_v ∈ P(F_v)`,

where almost all factors are equal to `1`.

* `ParabolicSubgroup.modulus_pointsOfLocal`: the characters `δ_P` and `δ_{P, v}` agree on `P(F_v)`, embedded in `P(𝔸)`
  at the place `v`. This is the main step. An element of `P(F_v)` acts by conjugation on the component `N(F_v)` of
  `N(𝔸)`, and trivially on the kernel of the projection `N(𝔸) → N(F_v)`.
* `ParabolicSubgroup.eventually_modulus_eval_eq_one` and `ParabolicSubgroup.modulus_adele_eq_finprod`: almost all
  factors are `1`, and `δ_P` is the product. Both follow from the first point, because the kernel of `δ_P` is open and
  closed. The version for the characters of the Levi quotient is `ParabolicSubgroup.leviModulus_adele_eq_finprod`.
* `ParabolicSubgroup.finprod_modulus_rational`: `∏ v, δ_{P, v}(γ) = 1` for `γ ∈ P(F)`, by
  `ParabolicSubgroup.modulus_rational`.
-/

@[expose] public section

open Filter TauCeti Topology WithConv
open scoped NNReal PlaceCompletionExtension RestrictedProduct TauCeti.PointTopology

namespace Functoriality.ParabolicSubgroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-- The projection `N(𝔸) → N(F_v)` is continuous. -/
private theorem continuous_mapUnipotentPoints_eval (v : Place k F) :
    Continuous (P.mapUnipotentPoints (Adele.eval v)) :=
  ((Points.continuous_toLocal G v).comp continuous_subtypeVal).subtype_mk _

/-- **The adelic modulus character on `P(F_v)`.** For an element of `P(𝔸)` that is supported at the place `v`, the
modulus character of `P(𝔸)` is the one of `P(F_v)`. -/
@[simp]
theorem modulus_pointsOfLocal (v : Place k F) (p : P.points v.Completion) :
    P.modulus (Adele k F) (P.pointsOfLocal v p) = P.modulus v.Completion p := by
  let π := P.mapUnipotentPoints (Adele.eval (k := k) (F := F) v)
  have hπ : Continuous π := P.continuous_mapUnipotentPoints_eval v
  have hπ' : IsOpenQuotientMap π := MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse (P.continuous_unipotentPointsOfLocal v) hπ fun n ↦ Subtype.ext (Points.toLocal_ofLocal_same G v n)
  have hK₀ : IsClosed (π.ker : Set (P.unipotentPoints (Adele k F))) := isClosed_singleton.preimage hπ
  have hK : IsClosedEmbedding π.ker.subtype := hK₀.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace π.ker := hK.locallyCompactSpace
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  have : NonarchimedeanGroup (Points G v.Completion) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  -- conjugation by `p` is trivial on the kernel of `N(𝔸) → N(F_v)`
  have h := haarModulus_eq_mul_of_range_eq_ker hK hπ hπ'.isOpenMap π.ker.range_subtype (φN := 1)
    (φ := P.conjUnipotentPoints (Adele k F) (P.pointsOfLocal v p)) (φM := P.conjUnipotentPoints v.Completion p)
    (fun n ↦ Subtype.ext ?_) (fun n ↦ Subtype.ext ?_)
  · rw [modulus_apply, h, map_one, one_mul, modulus_apply]
  · have hn : Points.toLocal G v (n : P.unipotentPoints (Adele k F)) = 1 := congrArg Subtype.val n.2
    rw [coe_conjUnipotentPoints_apply]
    exact (mul_inv_eq_iff_eq_mul.2 (Points.commute_ofLocal G hn p).eq).symm
  · have hp : Points.toLocal G v (P.pointsOfLocal v p) = p := Points.toLocal_ofLocal_same G v p
    rw [coe_conjUnipotentPoints_apply]
    refine (congrArg (Points.toLocal G v) (P.coe_conjUnipotentPoints_apply (P.pointsOfLocal v p) n)).trans ?_
    rw [map_mul, map_mul, map_inv, hp]
    rfl

/-- For an element `p` of `P(𝔸)` almost all of the components `p_v` have modulus `1`. -/
theorem eventually_modulus_eval_eq_one (p : P.points (Adele k F)) :
    ∀ᶠ v in cofinite, P.modulus v.Completion (P.mapPoints (Adele.eval v) p) = 1 := by
  -- the elements of `P(𝔸)` with one component `p_v` tend to `1`, and the kernel of the modulus character is open
  have h₀ : Tendsto (fun v ↦ Points.ofLocal G v (Points.toLocal G v p)) cofinite (𝓝 1) :=
    Points.tendsto_ofLocal_cofinite G fun a ↦ by
      simp only [Points.toLocal_ofConv_apply]
      exact ((p : Points G (Adele k F)).ofConv a).2
  have h₁ : Tendsto (fun v ↦ P.pointsOfLocal v (P.mapPoints (Adele.eval v) p)) cofinite (𝓝 1) :=
    tendsto_subtype_rng.2 h₀
  filter_upwards [h₁ ((P.isOpen_ker_modulus (Adele k F)).mem_nhds (one_mem _))] with v hv
  exact (P.modulus_pointsOfLocal v _).symm.trans hv

/-- The modulus of `p ∈ P(𝔸)` is the product of the local ones over a finite set of places, if this set contains all
places `v` with `δ_{P, v}(p_v) ≠ 1`. -/
theorem modulus_adele_eq_prod (S : Finset (Place k F)) (p : P.points (Adele k F))
    (hS : ∀ v ∉ S, P.modulus v.Completion (P.mapPoints (Adele.eval v) p) = 1) :
    P.modulus (Adele k F) p = ∏ v ∈ S, P.modulus v.Completion (P.mapPoints (Adele.eval v) p) := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    -- the kernel of the modulus character is closed, and it contains the images of all components of `p`
    have hK : IsClosed ((P.modulus (Adele k F)).ker.map (P.points (Adele k F)).subtype : Set (Points G (Adele k F))) :=
      (P.isClosed_points (Adele k F)).isClosedEmbedding_subtypeVal.isClosedMap _
        (Subgroup.isClosed_of_isOpen _ (P.isOpen_ker_modulus (Adele k F)))
    obtain ⟨p', hp', h⟩ := Points.mem_of_forall_ofLocal_toLocal_mem hK (x := p) fun v ↦
      ⟨P.pointsOfLocal v (P.mapPoints (Adele.eval v) p),
        (P.modulus_pointsOfLocal v _).trans (hS v (Finset.notMem_empty v)), rfl⟩
    exact Subtype.ext h ▸ hp'
  | insert w S hw ih =>
    -- remove the component at `w`
    let q := P.pointsOfLocal w (P.mapPoints (Adele.eval w) p)
    have h₁ : P.mapPoints (Adele.eval w) (p * q⁻¹) = 1 := by
      rw [map_mul, map_inv, mapPoints_eval_pointsOfLocal_same, mul_inv_cancel]
    have h₂ (v : Place k F) (hv : v ≠ w) : P.mapPoints (Adele.eval v) (p * q⁻¹) = P.mapPoints (Adele.eval v) p := by
      rw [map_mul, map_inv, P.mapPoints_eval_pointsOfLocal_of_ne hv, inv_one, mul_one]
    have h₃ := ih (p * q⁻¹) fun v hv ↦ by
      obtain rfl | hvw := eq_or_ne v w
      · rw [h₁, map_one]
      · rw [h₂ v hvw, hS v (by simp [hv, hvw])]
    rw [map_mul, map_inv, modulus_pointsOfLocal, mul_inv_eq_iff_eq_mul₀ (P.modulus_pos _).ne'] at h₃
    rw [h₃, Finset.prod_insert hw, mul_comm]
    exact congrArg _ (Finset.prod_congr rfl fun v hv ↦ by rw [h₂ v (ne_of_mem_of_not_mem hv hw)])

/-- **The modulus character of `P(𝔸)` is the product of the modulus characters of the groups `P(F_v)`**. Almost all
factors are equal to `1`, see `eventually_modulus_eval_eq_one`. -/
theorem modulus_adele_eq_finprod (p : P.points (Adele k F)) :
    P.modulus (Adele k F) p = ∏ᶠ v, P.modulus v.Completion (P.mapPoints (Adele.eval v) p) := by
  have h : {v | P.modulus v.Completion (P.mapPoints (Adele.eval v) p) ≠ 1}.Finite := P.eventually_modulus_eval_eq_one p
  rw [finprod_eq_prod_of_mulSupport_subset (s := h.toFinset) _ (by simp [Function.mulSupport])]
  exact P.modulus_adele_eq_prod h.toFinset p fun v hv ↦ by simpa using hv

/-- The modulus character of `M(𝔸)` is the product of the modulus characters of the groups `M(F_v)`. -/
theorem leviModulus_adele_eq_finprod (m : Points P.levi (Adele k F)) :
    P.leviModulus (Adele k F) m = ∏ᶠ v, P.leviModulus v.Completion (Points.toLocal P.levi v m) := by
  rw [leviModulus_apply, modulus_adele_eq_finprod]
  exact finprod_congr fun v ↦ congrArg _ (P.ofLeviGroup_mapValue (Adele.eval v) m).symm

variable (k) in
/-- **The product formula for the local modulus characters**: for `γ ∈ P(F)` the product of the numbers `δ_{P, v}(γ)`
over all places `v` is `1`. -/
theorem finprod_modulus_rational (γ : P.points F) :
    ∏ᶠ v : Place k F, P.modulus v.Completion (P.mapPoints (Algebra.ofId F v.Completion) γ) = 1 := by
  rw [← P.modulus_rational k γ, modulus_adele_eq_finprod]
  refine finprod_congr fun v ↦ congrArg _ <| Subtype.ext <| WithConv.ofConv_injective <| AlgHom.ext fun a ↦ ?_
  simp only [coe_mapPoints_apply, AlgHom.mapValue_apply, AlgHom.comp_apply]
  exact ((Adele.eval v).commutes _).symm

end Functoriality.ParabolicSubgroup
