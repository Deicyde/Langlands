/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.QuadraticEtale
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.IsOpenUnits
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# The topology of a quadratic étale algebra over a local field

A quadratic étale algebra `L` over a topological field `K` has the topology of a free `K`-module of rank two
(`IsModuleTopology K L`). For a nonarchimedean local field `K` this file proves that `L` is a locally compact and
totally disconnected Hausdorff space, that the units of `L` are open and inversion is continuous on them
(`IsOpenUnits L`), and that every neighbourhood of `1` in `Lˣ` contains an open subgroup.

These are theorems and not instances, because the field `K` cannot be found from the statements. Proofs use them with
`have`.
-/

@[expose] public section

open Filter Topology

namespace Functoriality.IsQuadraticEtale

variable (K L : Type*) [Field K] [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L]

section Units

variable [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K] [IsModuleTopology K L]

include K in
/-- The units of a quadratic étale algebra over a topological field form an open subset, on which inversion is
continuous. -/
theorem isOpenUnits : IsOpenUnits L := by
  have := isTopologicalRing K L
  have := continuousStar K L
  refine .of_nhds_one fun U hU ↦ ?_
  -- the inverse of `x` is `(Nm x)⁻¹ • star x`
  have hN : ContinuousAt (Algebra.norm K : L → K) 1 := (continuous_norm K L).continuousAt
  have h1 : Algebra.norm K (1 : L) ≠ 0 := by simp
  have h2 : Tendsto (fun x : L ↦ (Algebra.norm K x)⁻¹ • star x) (𝓝 1) (𝓝 1) := by
    have h : ContinuousAt (fun x : L ↦ (Algebra.norm K x)⁻¹ • star x) 1 :=
      (hN.inv₀ h1).smul continuous_star.continuousAt
    simpa [ContinuousAt] using h
  filter_upwards [hN.eventually_ne h1, h2 hU] with x hx hxU
  have h : x * ((Algebra.norm K x)⁻¹ • star x) = 1 := by
    rw [mul_smul_comm, ← algebraMap_norm K, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hx, one_smul]
  exact ⟨⟨x, _, h, by rw [mul_comm, h]⟩, rfl, hxU⟩

end Units

section LocalField

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsModuleTopology K L]

include K in
/-- A quadratic étale algebra over a nonarchimedean local field is a Hausdorff space. -/
theorem t2Space : T2Space L :=
  TauCeti.ModuleTopology.t2Space (Module.finBasis K L)

include K in
/-- A quadratic étale algebra over a nonarchimedean local field is locally compact. -/
theorem locallyCompactSpace : LocallyCompactSpace L :=
  TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis K L)

include K in
/-- A quadratic étale algebra over a nonarchimedean local field is second countable. -/
theorem secondCountableTopology : SecondCountableTopology L :=
  TauCeti.ModuleTopology.secondCountableTopology (Module.finBasis K L)

include K in
/-- A quadratic étale algebra over a nonarchimedean local field is totally disconnected. -/
theorem totallyDisconnectedSpace : TotallyDisconnectedSpace L :=
  let e := TauCeti.ModuleTopology.equivFunHomeomorph (Module.finBasis K L)
  ⟨e.isEmbedding.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

include K in
/-- The unit group of a quadratic étale algebra over a nonarchimedean local field has arbitrarily small open subgroups.
-/
theorem nonarchimedeanGroup_units : NonarchimedeanGroup Lˣ := by
  have := isTopologicalRing K L
  have := isOpenUnits K L
  have := t2Space K L
  have := locallyCompactSpace K L
  have := totallyDisconnectedSpace K L
  have h := IsOpenUnits.isOpenEmbedding_unitsVal (M := L)
  have : LocallyCompactSpace Lˣ := h.locallyCompactSpace
  have : TotallyDisconnectedSpace Lˣ :=
    ⟨h.isEmbedding.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  infer_instance

end LocalField

end Functoriality.IsQuadraticEtale
