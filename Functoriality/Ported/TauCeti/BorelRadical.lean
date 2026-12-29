/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField

/-!
# The radical and the intersection of the Borel subgroups

Over an algebraically closed field the solvable radical `R(G)` of a reduced affine group `G` of finite type lies in
every Borel subgroup. This file proves that it is the greatest smooth connected subgroup with this property: every
smooth connected closed subgroup that is contained in all the Borel subgroups lies in `R(G)`.

This file is ported from [TauCeti](https://github.com/TauCetiProject/TauCeti), pull request 73792, commit
`f072085d3b2e6643364538d2dde8f711c23c9c13`, file `TauCeti/Algebra/AlgebraicGroup/Borel/Radical.lean`. It contains only
the theorem that the pull request adds to that file. It can be deleted when the project moves to a version of TauCeti
with `TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed`.

## Main result

* `solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed`: over an algebraically closed field, a smooth
  connected closed subgroup contained in every Borel subgroup is contained in the solvable radical.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **The radical is the greatest smooth connected subgroup contained in every Borel subgroup.** Over an algebraically
closed field, a smooth connected closed subgroup lying in every Borel subgroup of a reduced group lies in the solvable
radical. -/
theorem solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    [IsReduced H] {I : HopfIdeal k H} [IsReduced (FiniteTypeCommHopfAlgCat.quotient H I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    (hI : ∀ B : HopfIdeal k H, HopfIdeal.IsBorelOverAlgClosed k H B → B ≤ I) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H ≤ I := by
  -- Let `N` be the closure of the group `Γ` of rational points lying in every Borel subgroup.
  let Γ : Subgroup (WithConv (H →ₐ[k] k)) :=
    ⨅ (B : HopfIdeal k H) (_ : HopfIdeal.IsBorelOverAlgClosed k H B),
      CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)
  let N := HopfIdeal.vanishingIdeal Γ
  have hN : IsReduced (FiniteTypeCommHopfAlgCat.quotient H N) := HopfIdeal.isReduced_quotient_vanishingIdeal Γ
  have hΓ : Γ.Normal := ⟨fun x hx g ↦ by
    simp only [Γ, Subgroup.mem_iInf] at hx ⊢
    intro B hB
    have h := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (B.conjugate g⁻¹) g x).mpr (hx _ (hB.conjugate g⁻¹))
    rwa [HopfIdeal.conjugate_conjugate_inv] at h⟩
  have hnormal : N.IsNormal := HopfIdeal.isNormal_of_forall_le_conjugate N fun g ↦
    (HopfIdeal.conjugate_vanishingIdeal_eq_self_of_mem_normalizer (Γ.normalizer_eq_top ▸ Subgroup.mem_top g)).ge
  obtain ⟨B, hBmin⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  have hB := (HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hBmin⟩
  have hBN : B ≤ N := (HopfIdeal.le_vanishingIdeal_iff _ _).mpr (iInf₂_le B hB)
  have hNI : N ≤ I := HopfIdeal.le_of_quotientPointsSubgroup_le (H := H.obj) (K := k)
    ((le_iInf₂ fun B hB ↦ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj (hI B hB) _).trans
      (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ))
  -- The identity component of `N` is smooth, connected, normal and, inside a Borel subgroup, solvable.
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H N) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  refine (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le H N.identityComponent
    (HopfIdeal.IsSolvableRadicalCandidate.mk hnormal.identityComponent
      N.geometricallyConnected_identityComponent N.smooth_identityComponent ?_)).trans
    (HopfIdeal.identityComponent_le_of_le hNI hconn)
  exact geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
    (CommHopfAlgCat.quotientMapOfLe H.obj (hBN.trans N.le_identityComponent))
    (CommHopfAlgCat.quotientMapOfLe_surjective _ _)
    hBmin.1.geometricallySolvable

end Functoriality
