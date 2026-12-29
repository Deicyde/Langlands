/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.TorusParameter
import Functoriality.Dual.PinnedHom
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Lemmas.PrincipalSl2
import Functoriality.Local.ChangeOfFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# The sum of the positive roots and its inverse in the dual group

Let `H` be a connected reductive group over a global function field `F` with an absolute root datum `D`. The sum `2ρ` of
the positive roots of `D` is a cocharacter of the maximal torus of the dual group of `H` (`sumPositiveRoots`). This file
proves that `2ρ(z)` and `2ρ(z)⁻¹ = 2ρ(z⁻¹)` are conjugate in the dual group for every `z`. More precisely, there is a
point `n` of the dual group that conjugates `2ρ(z)` to `2ρ(z⁻¹)` for all `z` and that is fixed by the Galois group
(`DualGroup.exists_conj_torusPoint_sumPositiveRoots`). It follows that `n` conjugates the element `2ρ(z) ⋊ w` of the
L-group to `2ρ(z⁻¹) ⋊ w` (`DualGroup.exists_conj_inl_torusPoint_sumPositiveRoots`), and the L-homomorphism
`LHom.ofSumPositiveRoots` for a character `c` of the Weil group to the one for `c⁻¹`
(`LHom.exists_conj_ofSumPositiveRoots`). The first result holds over every field `F`.

A Satake parameter is determined only up to conjugation by the dual group, so Satake parameters cannot distinguish the
L-homomorphisms for `c` and for `c⁻¹`. This is the reason why the trivial representation of `H(𝔸)` is a lift both for
the square root of the norm and for its inverse, see `Functoriality.Local.SatakeTrivial` and
`Functoriality.Examples.TrivialRepresentation`.

*Proof.* The simple roots of the dual group are the simple coroots of `D`. The pairing of `2ρ` with each of them is `2`,
and `2ρ` is an integral combination of the simple roots of `D`, which are the simple coroots of the dual group. So `2ρ`
is the restriction of the principal `SL₂` of the dual group to the diagonal matrices
(`Functoriality.Lemmas.PrincipalSl2`). The Weyl element of `SL₂` conjugates `diag(z, z⁻¹)` to its inverse, and `n` is
its image. The Galois group permutes the positive roots of `D` and the simple root vectors of the dual group, so it
fixes `2ρ` and the sum of these root vectors. These two determine the principal `SL₂`, so the Galois group fixes `n`.

(The point `n` represents the longest element of the Weyl group, which maps `2ρ` to `-2ρ`. This is not needed here.)
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

/-- The elements of `X` as additive functions on the characters of the maximal torus of a dual group. -/
private noncomputable def dualTorusCocharacter (Gd : DualGroup D) (χ : X) : (ULift.{0} (Fin Gd.rank) →₀ ℤ) →+ ℤ :=
  (D.rootDatum.toLinearMap χ).toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom

/-- The homomorphism from the multiplicative group to the dual group that belongs to `χ ∈ X` has the values of
`torusCocharacter D χ`. -/
private theorem pointsHom_cocharacter_eq_torusPoint (Gd : DualGroup D) (χ : X) (z : ℂˣ) :
    Cocharacter.pointsHom ℂ (Gd.pinning.torus.coordinateMap.hom.cocharacter
      (dualTorusCocharacter Gd χ).toMultiplicative) z = Gd.torusPoint (torusCocharacter D χ z) := by
  rw [BialgHom.pointsHom_cocharacter]
  refine congrArg (BialgHom.mapDomain _) ((DiagonalizableGroup.pointsMulEquiv (R := ℂ) (A := ℂ)).injective ?_)
  refine Eq.trans (MonoidHom.ext fun a ↦ ?_) (MulEquiv.apply_symm_apply _ _).symm
  exact (DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom (R := ℂ) _ z a).trans
    (congrArg (z ^ ·) (DiagonalizableGroup.pairing_def a _))

/-- The Galois group fixes the sum of the simple root vectors of the dual group, because it permutes them. -/
private theorem dualCotangentMap_action_sum_rootVector (Gd : DualGroup D) (s : Field.absoluteGaloisGroup F) :
    Derivation.dualCotangentMap (Gd.action s).asIso.hom.hom (∑ i : D.base.support, Gd.rootVector i.2) =
      ∑ i : D.base.support, Gd.rootVector i.2 := by
  let g : D.base.basedAut := ⟨D.galoisAction s, D.galoisAction_mem_basedAut s⟩
  have hg (i : D.base.support) : (D.base.basedAutSupportPerm g i : ι) = (D.galoisAction s).indexEquiv i :=
    RootPairing.Base.coe_basedAutSupportPerm_apply g i
  have he {i j : ι} (hij : i = j) (hi : i ∈ D.base.support) (hj : j ∈ D.base.support) :
      Gd.rootVector hi = Gd.rootVector hj := by
    subst hij
    rfl
  rw [map_sum, ← Equiv.sum_comp (D.base.basedAutSupportPerm g)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hg i ▸ (D.base.basedAutSupportPerm g i).2
  rw [he (hg i) _ hi, Gd.dualCotangentMap_action_rootVector s i.2 hi]

/-- **The points `2ρ(z)` and `2ρ(z⁻¹)` of the dual group are conjugate**, by a point `n` that does not depend on `z` and
that is fixed by the Galois group. Here `2ρ` is the sum of the positive roots, a cocharacter of the dual torus. -/
theorem DualGroup.exists_conj_torusPoint_sumPositiveRoots (Gd : DualGroup D) : ∃ n : Gd.Points,
    (∀ s, BialgHom.mapDomain (Gd.action s).asIso.hom.hom n = n) ∧
      ∀ z, n * Gd.torusPoint (torusCocharacter D (sumPositiveRoots D) z) * n⁻¹ =
        Gd.torusPoint (torusCocharacter D (sumPositiveRoots D) z⁻¹) := by
  have := D.finite_index
  -- the sum of the positive roots is a combination of the simple roots, which are the simple coroots of the dual group
  obtain ⟨m, hm⟩ : ∃ m : D.base.support → ℤ, ∑ i, m i • D.rootDatum.root i = sumPositiveRoots D := by
    rw [← Submodule.mem_span_range_iff_exists_fun, sumPositiveRoots, twoWeylVector_def]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := D.base.root_mem_span_int i
    rwa [Set.image_eq_range] at h
  -- its pairing with the simple coroots, which are the simple roots of the dual group, is `2`
  obtain ⟨n, hn, hE⟩ := Gd.isPinnedBy.exists_conj_pointsHom_eq_inv (m := m)
    (y := dualTorusCocharacter Gd (sumPositiveRoots D))
    (by
      rw [dualTorusCocharacter, ← hm]
      ext a
      simp)
    (fun i ↦ by
      have h := coroot'_twoWeylVector D.rootDatum D.base i.2
      simpa [dualTorusCocharacter, sumPositiveRoots] using h)
  simp_rw [pointsHom_cocharacter_eq_torusPoint] at hn
  refine ⟨n, fun s ↦ hE _ ?_ (dualCotangentMap_action_sum_rootVector Gd s), hn⟩
  -- the Galois group fixes the sum of the positive roots
  refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := ℂ) (algebraMap ℂ ℂ).injective ?_
  refine Set.infinite_univ.mono fun z _ ↦ ?_
  rw [Set.mem_ofPred_eq, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← Cocharacter.pointsHom_apply, pointsHom_cocharacter_eq_torusPoint, Gd.mapDomain_action_torusPoint]
  exact congrArg Gd.torusPoint (MonoidHom.ext fun y ↦
    torusCocharacter_dualGaloisAction_smul (galoisAction_smul_sumPositiveRoots D s) z y.toAdd)

variable {k : Type} [Field k] [Algebra k F] [IsGlobalFunctionField k F]

/-- **The elements `2ρ(z) ⋊ w` and `2ρ(z⁻¹) ⋊ w` of the L-group are conjugate**, by a point of the dual group that does
not depend on `z` and `w`. Here `2ρ` is the sum of the positive roots. -/
theorem DualGroup.exists_conj_inl_torusPoint_sumPositiveRoots (Gd : DualGroup D) :
    ∃ n : Gd.Points, ∀ z (w : WeilGroup k F),
      (inl n * (inl (Gd.torusPoint (torusCocharacter D (sumPositiveRoots D) z)) * inr w) * (inl n)⁻¹ : Gd.LGroup k) =
        inl (Gd.torusPoint (torusCocharacter D (sumPositiveRoots D) z⁻¹)) * inr w := by
  obtain ⟨n, hn, h⟩ := Gd.exists_conj_torusPoint_sumPositiveRoots
  refine ⟨n, fun z w ↦ ?_⟩
  -- the elements of the Weil group commute with `n`
  have hw : (inr w * inl n⁻¹ * (inr w)⁻¹ : Gd.LGroup k) = inl n⁻¹ := by
    rw [← map_inv, ← SemidirectProduct.inl_aut, map_inv, CommHopfAlgCat.pointsAction_apply, ← map_inv (Gd.weilAction k)]
    exact congrArg (fun x ↦ inl x⁻¹) (hn _)
  rw [← h, map_mul, map_mul, ← map_inv, ← mul_assoc, mul_assoc _ (inr w), mul_inv_eq_iff_eq_mul.1 hw, ← mul_assoc]

/-- **The L-homomorphisms `x ↦ 2ρ(c(w)) ⋊ w` for `c` and for `c⁻¹` are conjugate**, by a point of the dual group of `H`
that does not depend on the character `c` of the Weil group. -/
theorem LHom.exists_conj_ofSumPositiveRoots (Gd : DualGroup D) (Hd : DualGroup D') :
    ∃ n : Hd.Points, ∀ (c : WeilGroup k F →ₜ* ℂˣ) (x : Gd.LGroup k),
      inl n * (ofSumPositiveRoots Gd Hd c).toMonoidHom x * (inl n)⁻¹ =
        (ofSumPositiveRoots Gd Hd c⁻¹).toMonoidHom x := by
  obtain ⟨n, hn⟩ := Hd.exists_conj_inl_torusPoint_sumPositiveRoots (k := k)
  exact ⟨n, fun c x ↦ hn (c x.right) x.right⟩

end Functoriality
