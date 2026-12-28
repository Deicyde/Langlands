/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Points
import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# Adelic points are limits of finite products of local points

A point `x` of `G(𝔸)` has a component at every place `v`, and `Points.ofLocal` maps this component back to `G(𝔸)`. The
products of these images over the finite sets of places converge to `x`. So a closed subgroup of `G(𝔸)` contains `x` if
it contains the images of all components of `x` (`Points.mem_of_forall_ofLocal_toLocal_mem`).
-/

@[expose] public section

open TauCeti WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology Topology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- A closed subgroup of `G(𝔸)` contains a point `x` if it contains the images of all local components of `x`. -/
theorem Points.mem_of_forall_ofLocal_toLocal_mem {N : Subgroup (Points G (Adele k F))}
    (hN : IsClosed (N : Set (Points G (Adele k F)))) {x : Points G (Adele k F)}
    (hx : ∀ v, Points.ofLocal G v (Points.toLocal G v x) ∈ N) : x ∈ N := by
  classical
  -- the point `y s` is the product of the local components at the places in the finite set `s`
  have h (s : Finset (Place k F)) :
      ∃ y ∈ N, ∀ v, Points.toLocal G v y = if v ∈ s then Points.toLocal G v x else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem N, fun v ↦ by simp⟩
    | insert w s hw ih =>
      obtain ⟨y, hy, h⟩ := ih
      refine ⟨_, mul_mem (hx w) hy, fun v ↦ ?_⟩
      rw [map_mul, h, Points.toLocal_ofLocal]
      obtain rfl | hv := eq_or_ne v w
      · simp [hw]
      · simp [hv]
  choose y hyN hy using h
  -- it suffices that these points converge to `x` in every coordinate `a`
  refine hN.mem_of_tendsto (f := y) (b := Filter.atTop)
    (PointTopology.isHomeomorph_ofConv.isEmbedding.tendsto_nhds_iff.mpr
      (PointTopology.isEmbedding_coeFn.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun a ↦
        tendsto_sub_nhds_zero_iff.mp (Filter.tendsto_def.mpr fun V hV ↦ ?_)))) (.of_forall hyN)
  -- the neighbourhood `V` contains all integral adeles that vanish on some finite set `T`
  obtain ⟨T, hT⟩ := RestrictedProduct.exists_finset_forall_mem_of_mem_nhds_zero hV
  have hfin := Filter.eventually_cofinite.mp
    (algebraMap F (Adele k F) (Coalgebra.counit (R := F) a) - x.ofConv a).2
  filter_upwards [Filter.eventually_ge_atTop (T ∪ hfin.toFinset)] with s hs
  have h (v : Place k F) : ((y s).ofConv a - x.ofConv a) v =
      if v ∈ s then 0 else (algebraMap F (Adele k F) (Coalgebra.counit (R := F) a) - x.ofConv a) v := by
    rw [RestrictedProduct.sub_apply, ← Points.toLocal_ofConv_apply, hy]
    split_ifs
    · rw [Points.toLocal_ofConv_apply, sub_self]
    · rw [RestrictedProduct.sub_apply, AlgHom.convOne_apply]
      exact congrArg (· - _) ((Adele.eval v).commutes _).symm
  refine hT _ (fun v ↦ (h v).symm ▸ ?_) fun v hv ↦ (h v).trans (ite_eq_left (hs (Finset.mem_union_left _ hv)))
  split_ifs with hv
  · exact zero_mem _
  · by_contra hv'
    exact hv (hs (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv')))

end Functoriality
