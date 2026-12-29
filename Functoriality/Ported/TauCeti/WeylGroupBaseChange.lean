/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# The Weyl group under base change and under relabelling of the characters

Let `π : H → R[X]` be the coordinate map of a closed immersion `D(X) → G` of affine groups over `R`. The Weyl group of
`D(X)` in `G` is the group of automorphisms of the characters `X` that are induced by points of `G` over `R` that
normalize `D(X)`. This file contains two compatibilities.

* For an `R`-algebra `S`, the Weyl group of `D(X)` is contained in that of its base change `D(X)_S` in `G_S`. The
  inclusion can be strict, because `G` can have more points over `S`.
* For an isomorphism `e : X ≃* Y`, the map `H → R[Y]` obtained from `π` by relabelling the characters along `e` has the
  adjoint weights `e α`, for the adjoint weights `α` of `π`, and its Weyl group contains the conjugates of the elements
  of the Weyl group of `π` by `e`.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti). The first statement is from pull request
73168, commit `cb849ed1db380a286c51552af7a8abd593969466`, file
`TauCeti/Algebra/AlgebraicGroup/DiagonalizableGroup/Normalizer/WeylGroup.lean`. The statements on relabelling are
special cases of `BialgHom.conj_mem_weylGroup_of_baseChange` and
`Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange`, which newer versions of TauCeti contain. The file can
be deleted when the project moves to a version of TauCeti with these three results.

## Main results

* `BialgHom.weylGroup_le_weylGroup_of_baseChange`: base change enlarges the Weyl group.
* `BialgHom.conj_mem_weylGroup_domCongr`: the Weyl group under relabelling.
* `Derivation.apply_mem_nontrivialAdjointWeights_domCongr_iff`: the adjoint weights under relabelling.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

namespace BialgHom

open _root_.BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [ConnectedSpace (PrimeSpectrum R)]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- **Base change enlarges the Weyl group.** Let `πS` be the base change of `π` along `R → S`. Every automorphism of the
characters induced by an `R`-point normalizing `D(X)` is induced by the same point over `S`. The inclusion can be
strict, since there may be more points over `S`. -/
theorem weylGroup_le_weylGroup_of_baseChange {S : Type*} [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
    {πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S X} (hπS : Function.Surjective πS)
    (h : ∀ x, πS (1 ⊗ₜ x) = MonoidAlgebra.mapAlgHom X (Algebra.ofId R S) (π x)) :
    weylGroup π hπ ≤ weylGroup πS hπS := by
  intro w hw
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff π hπ).mp hw
  rw [← conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom] at hg
  refine (mem_weylGroup_iff πS hπS).mpr
    ⟨(AlgHom.baseChangePointsMulEquiv (K := S) (AlgHom.mapValue (Algebra.ofId R S) g⁻¹))⁻¹, ?_⟩
  rw [← conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom, inv_inv, conjugatesBy_baseChangePointsMulEquiv_iff h]
  exact hg.mapValue _

variable {π hπ} in
/-- **The Weyl group under relabelling of the characters.** An automorphism `w` of `X` in the Weyl group of `π` gives
the automorphism `e w e⁻¹` of `Y` in the Weyl group of the map with the characters relabelled along `e : X ≃* Y`. It is
induced by the same point. -/
theorem conj_mem_weylGroup_domCongr {Y : Type*} [CommGroup Y] (e : X ≃* Y) {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (hρ : Function.Surjective ρ) (h : ∀ x, ρ x = MonoidAlgebra.domCongr R R e (π x)) {w : MulAut X}
    (hw : w ∈ weylGroup π hπ) : (e.symm.trans (MulEquiv.trans w e) : MulAut Y) ∈ weylGroup ρ hρ := by
  obtain ⟨g, hg⟩ := (mem_weylGroup_iff π hπ).mp hw
  refine (mem_weylGroup_iff ρ hρ).mpr ⟨g, AlgHom.ext fun x ↦ ?_⟩
  -- relabelling intertwines `w` with its conjugate by `e`
  have hy (y : MonoidAlgebra R X) : MonoidAlgebra.domCongr R R e (MonoidAlgebra.domCongr R R w y) =
      MonoidAlgebra.domCongr R R (e.symm.trans (MulEquiv.trans w e)) (MonoidAlgebra.domCongr R R e y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single m a => simp
  have hx := AlgHom.congr_fun hg x
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, AlgEquiv.coe_toAlgHom] at hx ⊢
  rw [h, h, hx, hy]

end BialgHom

/-- **The adjoint weights under relabelling of the characters.** For `e : X ≃* Y`, the character `e α` is a nontrivial
adjoint weight of the map relabelled along `e` exactly when `α` is one of the given map. -/
theorem Derivation.apply_mem_nontrivialAdjointWeights_domCongr_iff {R H X Y : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] [CommGroup X] [CommGroup Y] (e : X ≃* Y)
    {π : H →ₐc[R] MonoidAlgebra R X} {ρ : H →ₐc[R] MonoidAlgebra R Y}
    (h : ∀ x, ρ x = MonoidAlgebra.domCongr R R e (π x)) (α : X) :
    e α ∈ Derivation.nontrivialAdjointWeights ρ ↔ α ∈ Derivation.nontrivialAdjointWeights π := by
  obtain rfl : ρ = (MonoidAlgebra.domCongrBialgEquiv R R e).toBialgHom.comp π := BialgHom.ext h
  rw [Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
    Derivation.adjointWeightSpace_domCongr]
  exact and_congr_left' (not_congr e.map_eq_one_iff)

end Functoriality
