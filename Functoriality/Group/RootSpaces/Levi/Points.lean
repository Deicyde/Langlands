/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic

/-!
# Points of closed subgroups

Let `I` be the Hopf ideal of a closed subgroup of an affine group with coordinate ring `H`. A homomorphism `H ⧸ I → A`
is a point of the subgroup. As a point of the whole group it is the composition with the quotient map `H → H ⧸ I`. It
lies in the subgroup `TauCeti.CommHopfAlgCat.quotientPointsSubgroup` of the points of the whole group
(`toConv_comp_mkₐ_mem_quotientPointsSubgroup`).
-/

@[expose] public section

open TauCeti WithConv

namespace Functoriality

/-- A homomorphism from the quotient by a Hopf ideal, as a point of the whole group, lies in the closed subgroup. -/
theorem toConv_comp_mkₐ_mem_quotientPointsSubgroup {R A : Type*} [CommRing R] {H : CommHopfAlgCat R} [CommRing A]
    [Algebra R A] (I : HopfIdeal R H) (f : (H ⧸ I.toIdeal) →ₐ[R] A) :
    toConv (f.comp (Ideal.Quotient.mkₐ R I.toIdeal)) ∈
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of R A) :=
  (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun _ hx ↦
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero f)

end Functoriality
