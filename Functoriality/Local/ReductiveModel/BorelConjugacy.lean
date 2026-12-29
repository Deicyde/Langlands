/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import Functoriality.Group.RationalBorel
import Functoriality.Local.ReductiveModel.Iwasawa
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Torus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation

/-!
# Borel subgroups are conjugate under a hyperspecial subgroup

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`. The main result
`exists_mem_integralPoints_eq_conjugate` says that two Borel subgroups over `F` of the generic fibre of `𝒢` are
conjugate by a point of `𝒢(𝒪)`. The group need not be split.

In the proof we compare both Borel subgroups with the group `P(ψ)`, for a regular cocharacter `ψ` of the model. A Borel
subgroup `B` over `F` is conjugate to `P(ψ)` by a point `g` of `G(F)` (`Functoriality.Group.RationalBorel`). By the
Iwasawa decomposition `g = k p` with `k ∈ 𝒢(𝒪)` and `p ∈ P(ψ)(F)`. So `B` is conjugate to `P(ψ)` by `k`.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv

namespace Functoriality

/-- **Borel subgroups are conjugate under a hyperspecial subgroup**: two Borel subgroups over `F` of the generic fibre
of a reductive model over `𝒪[F]` are conjugate by an integral point. -/
theorem exists_mem_integralPoints_eq_conjugate {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}
    (h𝒢 : 𝒢.IsReductive) {B B' : HopfIdeal F H.obj} (hB : B.IsBorelOver F H.obj) (hB' : B'.IsBorelOver F H.obj) :
    ∃ k ∈ 𝒢.integralPoints, B' = B.conjugate k := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  obtain ⟨T⟩ := nonempty_maximalSplitTorus h𝒢
  obtain ⟨ψ, hψ⟩ := T.exists_isRegularCocharacter
  -- both are conjugate to `P(ψ)` by integral points
  have h {J : HopfIdeal F H.obj} (hJ : J.IsBorelOver F H.obj) :
      ∃ k ∈ 𝒢.integralPoints, J = (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)).conjugate k := by
    obtain ⟨g, rfl⟩ := exists_eq_conjugate_parabolicDefiningHopfIdeal (hψ.isBorelOver h𝒢) hJ
    obtain ⟨k, hk, p, hp, rfl⟩ := hψ.exists_eq_integralPoints_mul_parabolic h𝒢 g
    exact ⟨k, hk, by rw [HopfIdeal.conjugate_mul,
      BialgHom.conjugate_parabolicDefiningHopfIdeal_eq_self_of_mem_parabolic _ hp]⟩
  obtain ⟨k, hk, rfl⟩ := h hB
  obtain ⟨k', hk', rfl⟩ := h hB'
  exact ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), by rw [← HopfIdeal.conjugate_mul, inv_mul_cancel_right]⟩

end Functoriality
