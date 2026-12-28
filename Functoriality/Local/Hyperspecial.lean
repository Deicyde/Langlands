/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology

/-!
# Hyperspecial subgroups are compact and open

A hyperspecial subgroup of `G(F_v)` is the group of points with values in the ring of integers `𝒪_v` of a model of `G`
over `𝒪_v`. The ring `𝒪_v` is compact and open in `F_v`, so the subgroup is compact and open in `G(F_v)`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {K : Subgroup (Points G v.Completion)}

/-- A hyperspecial subgroup consists of the points of a model with values in the ring of integers. -/
private theorem IsHyperspecial.exists_image_eq_range (hK : IsHyperspecial G v K) :
    ∃ 𝒢 : IntegralModel.SmoothModel v.completionPlace.integers v.Completion (localGroup G v),
      localPointsEquiv G v '' K = Set.range (IntegralModel.pointsMap
        (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso))
        (⊥ : Subalgebra v.completionPlace.integers v.Completion)) := by
  obtain ⟨𝒢, -, h⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hK
  rw [𝒢.integralPoints_eq_pointsIn_bot, 𝒢.pointsIn_def] at h
  exact ⟨𝒢, (congrArg SetLike.coe h).symm⟩

/-- The ring of integers as the smallest subalgebra over itself. -/
private theorem coe_bot_integers : ((⊥ : Subalgebra v.completionPlace.integers v.Completion) : Set v.Completion) =
    v.completionPlace.integers := by
  ext x
  simp

/-- A hyperspecial subgroup is open. -/
theorem IsHyperspecial.isOpen (hK : IsHyperspecial G v K) : IsOpen (K : Set (Points G v.Completion)) := by
  obtain ⟨𝒢, h⟩ := hK.exists_image_eq_range
  refine (localPointsEquiv G v).toHomeomorph.isOpen_image.mp
    ((congrArg IsOpen h).mpr (IntegralModel.isOpen_range_pointsMap _ _ ?_))
  rw [coe_bot_integers]
  exact v.isOpen_completionPlace_integers

/-- A hyperspecial subgroup is compact. -/
theorem IsHyperspecial.isCompact [IsGlobalFunctionField k F] (hK : IsHyperspecial G v K) :
    IsCompact (K : Set (Points G v.Completion)) := by
  obtain ⟨𝒢, h⟩ := hK.exists_image_eq_range
  refine (localPointsEquiv G v).toHomeomorph.isCompact_image.mp
    ((congrArg IsCompact h).mpr (IntegralModel.isCompact_range_pointsMap _ _ ?_))
  rw [coe_bot_integers]
  exact isCompact_iff_compactSpace.mpr (Adele.compactSpace_integers v)

end Functoriality
