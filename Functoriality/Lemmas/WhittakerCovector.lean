/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BorelProduct
public import Functoriality.Lemmas.ChevalleyDatumAlgebra
public import Functoriality.Lemmas.ChevalleyDatumNilradical
import Functoriality.Lemmas.AffineGroupPoints
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Gauss
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Quotient
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Root
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Opposition
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Linear forms that annihilate the nilradical of exactly one Borel subgroup

Let `H` be a Chevalley group over an algebraically closed field `k` of any characteristic, with its split maximal torus
`T`, its positive roots and its root vectors `e_γ`. Let `ξ` be a linear form on the Lie algebra of `H` that vanishes on
the Lie algebra of `T` and at all root vectors except those of the positive simple roots, where it is not zero. This
file proves that exactly one Borel subgroup `B` of `H` satisfies `ξ (Lie R_u B) = 0`, the one that is opposite to the
positive Borel subgroup. This is the first statement of Theorem 8.1 of the paper, piece `8.1a` of the roadmap. The
second one, piece `8.1b`, is about the set of the linear forms that annihilate only finitely many Borel subgroups. It is
proved in `Functoriality.Lemmas.BorelIncidence`, and this file proves that `ξ` belongs to this set. The other parts of
Theorem 8.1, the version over the integers and the part about modifications of bundles, are not proved in these files.

## Main definitions and results

* `IsWhittakerCovector ξ`: the condition on the linear form `ξ`. The linear form `whittakerCovector D k a` has the value
  `a i` at the root vector of the simple root with the number `i`. By `isWhittakerCovector_iff_exists` the Whittaker
  covectors are these linear forms with `a i ≠ 0` for all `i`.
* `IsWhittakerCovector.annihilatedBorels_eq`: the opposite Borel subgroup is the only Borel subgroup that is annihilated
  by a Whittaker covector. Other forms of this are `IsWhittakerCovector.existsUnique` and
  `IsWhittakerCovector.forall_mem_lieSubalgebra_unipotentRadical_iff`.
* `annihilatedBorels_eq_singleton`: this is also true for a linear form that vanishes on the Lie algebra of the opposite
  Borel subgroup and not at the root vectors of the simple roots, with any values at the other positive roots.
* `IsWhittakerCovector.mem_finiteBorelCovectors`: a Whittaker covector lies in the open set `finiteBorelCovectors`.
* `mem_finiteBorelCovectors_of_apply_rootVector`: a linear form lies in this open set if it is not zero at the root
  vectors of the simple roots and zero at those of the other positive roots, with any values on the Lie algebra of the
  opposite Borel subgroup.
* `isWhittakerCovector_comp_symm_iff`, `comp_symm_mem_finiteBorelCovectors`: the Whittaker covectors, and the linear
  forms of the previous statement, in terms of any model of the Lie algebra with known root vectors. For example, this
  can be the base change of the Chevalley Lie algebra over `ℤ` with its explicit brackets, for every description of the
  root datum and every table of structure constants.
* `IsWhittakerCovector.exists_dual_adjointRepresentation_torusPoints_eq`: the torus acts transitively on the set of the
  Whittaker covectors.
* `annihilatedBorels_productGroup_eq_of_isWhittakerCovector`, `annihilatedBorels_eq_of_isWhittakerCovector_of_iso`,
  `mem_finiteBorelCovectors_of_isWhittakerCovector_of_iso`: the theorem for finite products of Chevalley groups, and for
  all groups that are isomorphic to such a product.

## Choices

* The groups are the Chevalley groups of the data of TauCeti (see `Functoriality.Lemmas.ChevalleyDatumGroup`). These
  comprise all simple types and exist in every characteristic. The theorem does not need that the group is simply
  connected. The simply connected groups are those of the data `t.scChevalleyDatum ht`.
* A split semisimple group that is simply connected is a product of simple groups of this kind. This classification is
  not proved here: the last theorems have the isomorphism with a product as a hypothesis.
* Borel subgroups, unipotent radicals and Lie algebras are those of the general theory of affine algebraic groups in
  TauCeti, and the opposite Borel subgroup is `chevalleyOppositeBorel D k`.
* The root vector `e_γ = chevalleyRootVector D k γ` is the tangent vector of the root group `x_γ` at `1`. The matrices
  and the brackets of the root vectors are computed in `Functoriality.Lemmas.ChevalleyDatumMatrix`, and
  `Functoriality.Lemmas.ChevalleyDatumAlgebra` contains the comparison with the Chevalley Lie algebra over `ℤ`.
* The name is explained by the generic characters of the unipotent radical of the positive Borel subgroup, which define
  Whittaker models: their differentials are the restrictions of such linear forms.

## Proof

By the Bruhat decomposition every Borel subgroup is `b w B⁻ w⁻¹ b⁻¹`, where `b` is a point of the opposite Borel
subgroup `B⁻` and `w` is an element of the Weyl group. If `w ≠ 1`, then `w⁻¹ δ` is negative for some positive simple
root `δ`. So `e_δ` belongs to the nilradical of `w B⁻ w⁻¹`, and `Ad(b) e_δ` belongs to the nilradical of
`b w B⁻ w⁻¹ b⁻¹`. But `Ad(b) e_δ` is a nonzero multiple of `e_δ` modulo the Lie algebra of `B⁻`, and so `ξ` does not
vanish at this vector.

## References

* Jihao Liu, preprint 2612.0205, Theorem 8.1 (pages 178–180).
* R. Steinberg, *Lectures on Chevalley groups*, §§3 and 5.
* A. Borel, *Linear algebraic groups*, second edition, §14.
-/

@[expose] public section

open CategoryTheory DualNumber Multiplicative TauCeti TauCeti.DynkinType TrivSqZeroExt WithConv

namespace Functoriality

universe u v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {k : Type u} [Field k]

/-- The Lie algebra of the Chevalley group of a datum `D` over a field `k`. -/
local notation "𝔏[" D ", " k "]" =>
  Derivation k (chevalleyGroup D k) (Bialgebra.CounitAlgebra k (chevalleyGroup D k) k)

section Conjugation

/-- The root group of a simple root `δ` normalizes the group generated by the root groups of the negative roots other
than `-δ`. -/
private theorem range_rootSubgroupPoints_le_normalizer (i : Fin t.rank) :
    (D.rootSubgroupPoints (t.simpleIndex ht i) k).range ≤ Subgroup.normalizer
      (D.subsystemPoints (negRoots (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) \
        {(t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)}) k :
          Set (D.points k)) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  let P := t.simplyConnectedRootDatum ht
  let b := t.simplyConnectedBase ht
  let π := P.weylGroupToPerm (longestElement P b)
  -- A representative `n` of the longest element maps some simple root `α` to `-δ`.
  obtain ⟨n, hn⟩ := D.weylProjection_surjective k (longestElement P b)
  let j := t.opposition ht i
  have hπ : π (t.simpleIndex ht j) = P.reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i) := by
    refine P.root.injective ?_
    rw [← P.weylGroup_apply_root, t.longestElement_smul_root_simpleIndex, t.opposition_opposition,
      P.root_reflectionPerm, P.reflection_apply_self]
  have hπ' : π (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) = t.simpleIndex ht i := by
    rw [P.weylGroupToPerm_reflectionPerm_self]
    change P.reflectionPerm (π _) (π _) = _
    simp [hπ]
  -- So the assertion follows from the one for the positive roots.
  have h : (D.rootSubgroupPoints (P.reflectionPerm (t.simpleIndex ht j) (t.simpleIndex ht j)) k).range ≤
      Subgroup.normalizer (D.puncturedPositivePoints k j : Set (D.points k)) := by
    rintro _ ⟨u, rfl⟩
    exact D.closure_simpleRootPair_le_normalizer_puncturedPositivePoints k j
      (Subgroup.subset_closure (Or.inr ⟨u, rfl⟩))
  have h₁ := (Subgroup.map_mono (f := (MulAut.conj (n : D.points k)).toMonoidHom) h).trans
    (Subgroup.le_normalizer_map _)
  rw [D.map_range_rootSubgroupPoints_conj, hn, D.puncturedPositivePoints_eq_iSup, D.map_iSup_rootSubgroupPoints_conj,
    hn, Set.image_sdiff (Equiv.injective _), posRoots_rationalRootSystem,
    image_weylGroupToPerm_longestElement_posRoots, Set.image_singleton] at h₁
  rw [D.subsystemPoints_eq_iSup]
  change (D.rootSubgroupPoints (π _) k).range ≤ Subgroup.normalizer
    ((⨆ γ ∈ negRoots P b \ {π _}, _ : Subgroup (D.points k)) : Set (D.points k)) at h₁
  rwa [hπ, hπ'] at h₁

/-- The elements of a group that preserve a subspace `L` of a representation and multiply the vector `e` by a nonzero
scalar modulo `L`. -/
private def eigenSubgroup {G V : Type*} [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (L : Submodule k V) (e : V) : Subgroup G where
  carrier := {g | (∀ x, ρ g x ∈ L ↔ x ∈ L) ∧ ∃ c : k, c ≠ 0 ∧ ρ g e - c • e ∈ L}
  one_mem' := ⟨fun x ↦ by rw [map_one, one_apply_eq_self], 1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, c, hc, hce⟩ ⟨hh, d, hd, hde⟩
    refine ⟨fun x ↦ by rw [map_mul, mul_apply_eq_comp, hg, hh], d * c, mul_ne_zero hd hc, ?_⟩
    have := add_mem ((hg _).mpr hde) (L.smul_mem d hce)
    rwa [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul, ← mul_apply_eq_comp, ← map_mul] at this
  inv_mem' := by
    rintro g ⟨hg, c, hc, hce⟩
    have hg' (x : V) : ρ g (ρ g⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    refine ⟨fun x ↦ by rw [← hg, hg'], c⁻¹, inv_ne_zero hc, (hg _).mp ?_⟩
    have := L.smul_mem (-c⁻¹) hce
    rwa [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul, sub_neg_eq_add,
      neg_add_eq_sub, ← hg' e, ← map_smul, ← map_sub, hg' e] at this

variable {D} in
/-- A criterion for the congruence `Ad(g) e_γ ≡ e_γ` modulo the Lie algebra of the opposite Borel subgroup. -/
private theorem adjointRepresentation_sub_mem {g : D.points k} {γ : Fin t.numRoots}
    (h : (D.rootSubgroupPoints γ k[ε] (ofAdd ε))⁻¹ *
      ((D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) g *
        D.rootSubgroupPoints γ k[ε] (ofAdd ε) *
        ((D.pointsPresentation k).map (D.pointsPresentation k[ε]) (algebraMap k k[ε]) g)⁻¹) ∈
      D.negativePoints k[ε] ⊔ (D.torusPoints k[ε]).range) :
    Derivation.adjointRepresentation k (chevalleyGroup D k) k ((chevalleyPoints D k k).symm g)
        (chevalleyRootVector D k γ) - (1 : k) • chevalleyRootVector D k γ ∈
      (chevalleyOppositeBorel D k).lieSubalgebra (B := k) := by
  rw [mem_lieSubalgebra_chevalleyOppositeBorel_iff_chevalleyTangentPoint_mem, one_smul, sub_eq_neg_add, ofAdd_add,
    map_mul, ofAdd_neg, map_inv, chevalleyTangentPoint_adjointRepresentation, chevalleyTangentPoint_rootVector,
    MulEquiv.apply_symm_apply]
  exact h

/-- The congruence `Ad(g) e_δ ≡ e_δ` modulo the Lie algebra of the opposite Borel subgroup, for a simple root `δ` and
elements `g = x_{-δ}(a)`. -/
private theorem adjointRepresentation_sub_mem_of_opposite (γ : Fin t.numRoots)
    (hγ : (t.simplyConnectedBase ht).IsPos γ) (a : k) :
    Derivation.adjointRepresentation k (chevalleyGroup D k) k
        ((chevalleyPoints D k k).symm (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) k
          (ofAdd a))) (chevalleyRootVector D k γ) - (1 : k) • chevalleyRootVector D k γ ∈
      (chevalleyOppositeBorel D k).lieSubalgebra (B := k) := by
  refine adjointRepresentation_sub_mem ?_
  rw [D.map_rootSubgroupPoints]
  -- By the factorization of `x_{-δ}(a) x_δ(ε)`.
  have h := D.opposite_mul_rootSubgroupPoints_eq_gauss γ k[ε] ε (algebraMap k k[ε] a) (dualNumberUnit a) (by
    rw [coe_dualNumberUnit, mul_comm ε]
    exact congrArg (1 + ·) ((inl_mul_inr _ _).trans (congrArg inr (mul_one a))).symm)
  have hu : (ε : k[ε]) * (↑(dualNumberUnit a)⁻¹ : k[ε]) = ε := by
    rw [Units.mul_inv_eq_iff_eq_mul, coe_dualNumberUnit, mul_add, mul_one]
    exact (add_eq_left.mpr (inr_mul_inr _ _ _)).symm
  rw [toAdd_ofAdd, h, hu, mul_assoc, mul_assoc, inv_mul_cancel_left]
  have hneg (u : Multiplicative k[ε]) :
      D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) k[ε] u ∈
        D.negativePoints k[ε] ⊔ (D.torusPoints k[ε]).range := by
    refine Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_negativePoints _ ?_ _)
    rw [negRoots_rationalRootSystem, ← reflectionPerm_self_mem_posRoots_iff_mem_negRoots, mem_posRoots]
    simpa using hγ
  exact mul_mem (Subgroup.mem_sup_right ⟨_, rfl⟩) (mul_mem (hneg _) (inv_mem (hneg _)))

/-- The congruence `Ad(g) e_δ ≡ e_δ` modulo the Lie algebra of the opposite Borel subgroup, for a simple root `δ` and
elements `g` of the group generated by the root groups of the negative roots other than `-δ`. -/
private theorem adjointRepresentation_sub_mem_of_mem_subsystemPoints [Infinite k] (i : Fin t.rank) {g : D.points k}
    (hg : g ∈ D.subsystemPoints (negRoots (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) \
      {(t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)}) k) :
    Derivation.adjointRepresentation k (chevalleyGroup D k) k ((chevalleyPoints D k k).symm g)
        (chevalleyRootVector D k (t.simpleIndex ht i)) - (1 : k) • chevalleyRootVector D k (t.simpleIndex ht i) ∈
      (chevalleyOppositeBorel D k).lieSubalgebra (B := k) := by
  refine adjointRepresentation_sub_mem ?_
  let γ := t.simpleIndex ht i
  let S := negRoots (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) \
    {(t.simplyConnectedRootDatum ht).reflectionPerm γ γ}
  have hS : D.subsystemPoints S k ≤ D.negativePoints k ⊔ (D.torusPoints k).range := by
    refine le_trans ?_ le_sup_left
    rw [D.negativePoints_def, negRoots_rationalRootSystem]
    exact D.subsystemPoints_mono Set.sdiff_subset k
  -- For `r` in `k` the points `x_δ(r)⁻¹ g x_δ(r) g⁻¹` lie in the opposite Borel subgroup.
  have h (r : k) : (D.rootSubgroupPoints γ k (ofAdd r))⁻¹ * (g * D.rootSubgroupPoints γ k (ofAdd r) * g⁻¹) ∈
      D.negativePoints k ⊔ (D.torusPoints k).range := by
    have hr := range_rootSubgroupPoints_le_normalizer D i (inv_mem ⟨ofAdd r, rfl⟩ :
      (D.rootSubgroupPoints γ k (ofAdd r))⁻¹ ∈ (D.rootSubgroupPoints γ k).range)
    have := mul_mem ((Subgroup.mem_normalizer_iff.mp hr g).mp hg) (inv_mem hg)
    rw [inv_inv] at this
    exact hS (by simpa only [mul_assoc] using this)
  -- So this is true for the point over `k[X]` with `r = X`, and for its specialization at `X = ε`.
  let G := (D.rootSubgroupPoints γ (Polynomial k) (ofAdd Polynomial.X))⁻¹ *
    ((D.pointsPresentation k).map (D.pointsPresentation (Polynomial k)) (algebraMap k (Polynomial k)) g *
      D.rootSubgroupPoints γ (Polynomial k) (ofAdd Polynomial.X) *
      ((D.pointsPresentation k).map (D.pointsPresentation (Polynomial k)) (algebraMap k (Polynomial k)) g)⁻¹)
  have hG {A : Type u} [CommRing A] [Algebra k A] (a : A) :
      (D.pointsPresentation (Polynomial k)).map (D.pointsPresentation A) (Polynomial.aeval (R := k) a).toRingHom G =
        (D.rootSubgroupPoints γ A (ofAdd a))⁻¹ *
          ((D.pointsPresentation k).map (D.pointsPresentation A) (algebraMap k A) g *
            D.rootSubgroupPoints γ A (ofAdd a) *
            ((D.pointsPresentation k).map (D.pointsPresentation A) (algebraMap k A) g)⁻¹) := by
    have hg' : (D.pointsPresentation (Polynomial k)).map (D.pointsPresentation A)
        (Polynomial.aeval (R := k) a).toRingHom
        ((D.pointsPresentation k).map (D.pointsPresentation (Polynomial k)) (algebraMap k (Polynomial k)) g) =
          (D.pointsPresentation k).map (D.pointsPresentation A) (algebraMap k A) g := by
      rw [← MonoidHom.comp_apply, ← GeneralLinear.IntegralPointsPresentation.map_comp]
      exact congrArg (fun f ↦ (D.pointsPresentation k).map (D.pointsPresentation A) f g)
        (Polynomial.aeval (R := k) a).comp_algebraMap
    simp only [G, map_mul, map_inv, hg', D.map_rootSubgroupPoints, toAdd_ofAdd]
    exact congrArg (fun a ↦ (D.rootSubgroupPoints γ A (ofAdd a))⁻¹ * (_ * D.rootSubgroupPoints γ A (ofAdd a) * _))
      (Polynomial.aeval_X a)
  have h₁ := map_mem_quotientPointsSubgroup_of_forall_aeval D k (J := chevalleyOppositeBorel D k) (g := G)
    (fun a ↦ ?_) (Polynomial.aeval (ε : k[ε]))
  · rwa [mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff, MulEquiv.apply_symm_apply, hG] at h₁
  · rw [mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff, MulEquiv.apply_symm_apply, hG,
      Algebra.algebraMap_self, GeneralLinear.IntegralPointsPresentation.map_id]
    exact h a

/-- A point of the opposite Borel subgroup multiplies the root vector of a simple root by a nonzero scalar, modulo the
Lie algebra of the opposite Borel subgroup. -/
theorem exists_adjointRepresentation_sub_smul_mem [Infinite k] (i : Fin t.rank)
    {g : WithConv (chevalleyGroup D k →ₐ[k] k)} (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (chevalleyGroup D k).obj
      (chevalleyOppositeBorel D k) (CommAlgCat.of k k)) :
    ∃ c : k, c ≠ 0 ∧ Derivation.adjointRepresentation k (chevalleyGroup D k) k g
        (chevalleyRootVector D k (t.simpleIndex ht i)) - c • chevalleyRootVector D k (t.simpleIndex ht i) ∈
      (chevalleyOppositeBorel D k).lieSubalgebra (B := k) := by
  let ρ := Derivation.adjointRepresentation k (chevalleyGroup D k) k
  let L := ((chevalleyOppositeBorel D k).lieSubalgebra (B := k)).toSubmodule
  let e := chevalleyRootVector D k (t.simpleIndex ht i)
  -- The points of the opposite Borel subgroup preserve its Lie algebra.
  have hL {b : D.points k} (hb : b ∈ D.negativePoints k ⊔ (D.torusPoints k).range) (x : 𝔏[D, k]) :
      ρ ((chevalleyPoints D k k).symm b) x ∈ L ↔ x ∈ L := by
    have hb' : (chevalleyPoints D k k).symm b ∈ CommHopfAlgCat.quotientPointsSubgroup (chevalleyGroup D k).obj
        (chevalleyOppositeBorel D k) (CommAlgCat.of k k) := by
      rwa [mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff, MulEquiv.apply_symm_apply]
    exact adjointRepresentation_mem_lieSubalgebra_iff hb'
  -- The assertion holds for the generators.
  have key : D.negativePoints k ⊔ (D.torusPoints k).range ≤
      (eigenSubgroup ρ L e).comap (chevalleyPoints D k k).symm.toMonoidHom := by
    refine sup_le (D.negativePoints_le_iff.mpr fun γ hγ u ↦ ?_) ?_
    · refine ⟨hL (Subgroup.mem_sup_left (D.rootSubgroupPoints_mem_negativePoints k hγ u)), 1, one_ne_zero, ?_⟩
      by_cases h : γ = (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) (t.simpleIndex ht i)
      · subst h
        exact adjointRepresentation_sub_mem_of_opposite D _ (isPos_simplyConnectedBase_simpleIndex i) u.toAdd
      · rw [negRoots_rationalRootSystem] at hγ
        exact adjointRepresentation_sub_mem_of_mem_subsystemPoints D i
          (D.rootSubgroupPoints_mem_subsystemPoints k (Set.mem_sdiff_singleton.mpr ⟨hγ, h⟩) u)
    · rintro _ ⟨s, rfl⟩
      refine ⟨hL (Subgroup.mem_sup_right ⟨s, rfl⟩),
        (torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) : kˣ), Units.ne_zero _, ?_⟩
      have h := sub_eq_zero.mpr (adjointRepresentation_torusPoints_rootVector D s (t.simpleIndex ht i))
      exact (congrArg (· ∈ L) h).mpr L.zero_mem
  have h := (key (mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff.mp hg)).2
  rwa [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h

end Conjugation

section Uniqueness

variable [IsAlgClosed k]

/-- If a representative `n` of an element `w ≠ 1` of the Weyl group conjugates the opposite Borel subgroup to `B`, then
the nilradical of `B` contains the root vector of some simple root. -/
private theorem exists_chevalleyRootVector_mem_of_ne_one {n : D.weylSubgroup k} (hn : D.weylProjection k n ≠ 1) :
    ∃ i, chevalleyRootVector D k (t.simpleIndex ht i) ∈ ((chevalleyOppositeBorel D k).conjugate
      ((chevalleyPoints D k k).symm (n : D.points k))).unipotentRadical.lieSubalgebra (B := k) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  let P := t.simplyConnectedRootDatum ht
  let b := t.simplyConnectedBase ht
  let w := D.weylProjection k n
  -- Some simple root `δ` becomes negative under `w⁻¹`.
  obtain ⟨i, hi⟩ : ∃ i, ¬ b.IsPos (P.weylGroupToPerm w⁻¹ (t.simpleIndex ht i)) := by
    by_contra! h
    refine hn (inv_eq_one.mp (eq_one_of_forall_mem_support_mem_posRoots P b fun j hj ↦ ?_))
    rw [← support_rationalBase] at hj
    obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hj
    exact (mem_posRoots P b _).mpr (h i)
  refine ⟨i, chevalleyRootVector_mem_lieSubalgebra fun a ↦ ?_⟩
  -- So the root group of `δ` is the conjugate by `n` of the root group of the negative root `w⁻¹ δ`.
  obtain ⟨c, hc⟩ := D.exists_unit_conj_rootSubgroupPoints k n (P.weylGroupToPerm w⁻¹ (t.simpleIndex ht i))
  have h := hc ((c⁻¹ : kˣ) * a)
  have hw : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ (t.simpleIndex ht i)) = t.simpleIndex ht i := by
    simp
  rw [Units.mul_inv_cancel_left, hw, MulAut.conj_apply] at h
  rw [HopfIdeal.unipotentRadical_conjugate, mem_quotientPointsSubgroup_conjugate_iff, ← h, map_mul, map_mul, map_inv]
  simpa [mul_assoc] using rootSubgroupPoints_mem_unipotentRadical_chevalleyOppositeBorel D hi _

variable {D} in
/-- A linear form annihilates the opposite Borel subgroup if and only if it vanishes at the root vectors of the negative
roots. -/
theorem chevalleyOppositeBorel_mem_annihilatedBorels_iff {ξ : Module.Dual k 𝔏[D, k]} :
    chevalleyOppositeBorel D k ∈ annihilatedBorels (chevalleyGroup D k) ξ ↔
      ∀ γ, ¬ (t.simplyConnectedBase ht).IsPos γ → ξ (chevalleyRootVector D k γ) = 0 := by
  rw [mem_annihilatedBorels, forall_mem_lieSubalgebra_unipotentRadical_chevalleyOppositeBorel_iff]
  exact and_iff_right (isBorelOverAlgClosed_chevalleyOppositeBorel D k)

/-- **Uniqueness of the Borel subgroup annihilated by a linear form.** Let `ξ` be a linear form on the Lie algebra of a
Chevalley group over an algebraically closed field of any characteristic. If `ξ` vanishes on the Lie algebra of the
opposite Borel subgroup and not at the root vectors of the simple roots, then the opposite Borel subgroup is the only
Borel subgroup such that `ξ` vanishes on the Lie algebra of its unipotent radical. -/
theorem annihilatedBorels_eq_singleton {ξ : Module.Dual k 𝔏[D, k]}
    (h₀ : ∀ x ∈ (chevalleyOppositeBorel D k).lieSubalgebra (B := k), ξ x = 0)
    (h₁ : ∀ i, ξ (chevalleyRootVector D k (t.simpleIndex ht i)) ≠ 0) :
    annihilatedBorels (chevalleyGroup D k) ξ = {chevalleyOppositeBorel D k} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨isBorelOverAlgClosed_chevalleyOppositeBorel D k, fun x hx ↦
    h₀ x (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.le_unipotentRadical _) hx)⟩, ?_⟩
  rintro B ⟨hB, hξ⟩
  -- By the Bruhat decomposition `B` is the conjugate of the opposite Borel subgroup by a product `b n` with `b` in the
  -- opposite Borel subgroup and `n` a representative of an element of the Weyl group.
  obtain ⟨g, rfl⟩ := (isBorelOverAlgClosed_chevalleyOppositeBorel D k).exists_conjugate_eq hB
  obtain ⟨b, hb, n, b', hb', h⟩ := exists_mul_weylSubgroup_mul_eq' D (chevalleyPoints D k k g)
  have hself {b : D.points k} (hb : b ∈ D.negativePoints k ⊔ (D.torusPoints k).range) :
      (chevalleyOppositeBorel D k).conjugate ((chevalleyPoints D k k).symm b) = chevalleyOppositeBorel D k :=
    HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _
      (mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff.mpr (by rwa [MulEquiv.apply_symm_apply]))
  have hg : (chevalleyOppositeBorel D k).conjugate g = ((chevalleyOppositeBorel D k).conjugate
      ((chevalleyPoints D k k).symm (n : D.points k))).conjugate ((chevalleyPoints D k k).symm b) := by
    rw [← (chevalleyPoints D k k).symm_apply_apply g, ← h, map_mul, map_mul]
    exact (HopfIdeal.conjugate_mul _ _ _).trans
      ((congrArg (fun I : HopfIdeal k (chevalleyGroup D k) ↦ I.conjugate _) (hself hb')).trans
        (HopfIdeal.conjugate_mul _ _ _))
  by_cases hn : D.weylProjection k n = 1
  · rw [D.weylProjection_eq_one_iff_mem_range_torusPoints] at hn
    rw [hg, hself (Subgroup.mem_sup_right hn), hself hb]
  · -- Otherwise the nilradical of `B` contains `Ad(b) e_δ` for some simple root `δ`, and `ξ` does not vanish there.
    exfalso
    obtain ⟨i, hi⟩ := exists_chevalleyRootVector_mem_of_ne_one D hn
    obtain ⟨c, hc, hci⟩ := exists_adjointRepresentation_sub_smul_mem D i
      (g := (chevalleyPoints D k k).symm b)
      (mem_quotientPointsSubgroup_chevalleyOppositeBorel_iff.mpr (by rwa [MulEquiv.apply_symm_apply]))
    rw [hg, HopfIdeal.unipotentRadical_conjugate] at hξ
    have h₂ := h₀ _ hci
    rw [map_sub, hξ _ (adjointRepresentation_mem_lieSubalgebra_conjugate_iff.mpr hi), map_smul, zero_sub, neg_eq_zero,
      smul_eq_zero] at h₂
    exact h₂.elim hc (h₁ i)

end Uniqueness

section Definition

variable {D}

/-- **The linear forms `ξ` of Theorem 8.1.** A linear form `ξ` on the Lie algebra of the Chevalley group of a datum is
a *Whittaker covector* if it vanishes on the Lie algebra of the torus and at the root vectors `e_γ` of all roots `γ`
except the positive simple roots, and if it does not vanish at the root vectors of the positive simple roots. -/
structure IsWhittakerCovector (ξ : Module.Dual k 𝔏[D, k]) : Prop where
  /-- The form vanishes on the Lie algebra of the torus. -/
  apply_torusVector : ∀ c, ξ (chevalleyTorusVector D k c) = 0
  /-- The form vanishes at the root vectors of the roots that are not positive simple roots. -/
  apply_rootVector : ∀ γ, γ ∉ Set.range (t.simpleIndex ht) → ξ (chevalleyRootVector D k γ) = 0
  /-- The form does not vanish at the root vectors of the positive simple roots. -/
  apply_rootVector_simpleIndex_ne_zero : ∀ i, ξ (chevalleyRootVector D k (t.simpleIndex ht i)) ≠ 0

variable (D k) in
/-- The linear form with the value `a i` at the root vector of the simple root with number `i`, which vanishes on the
Lie algebra of the torus and at all other root vectors. -/
noncomputable def whittakerCovector (a : Fin t.rank → k) : Module.Dual k 𝔏[D, k] :=
  ∑ i, a i • (chevalleyLieBasis D k).coord (Sum.inr (t.simpleIndex ht i))

/-- The value of the standard form at an element of the Lie algebra. -/
theorem whittakerCovector_apply (a : Fin t.rank → k) (x : 𝔏[D, k]) :
    whittakerCovector D k a x = ∑ i, a i * (chevalleyLieBasis D k).repr x (Sum.inr (t.simpleIndex ht i)) := by
  simp [whittakerCovector]

/-- The standard form vanishes on the Lie algebra of the torus. -/
@[simp]
theorem whittakerCovector_torusVector (a c : Fin t.rank → k) :
    whittakerCovector D k a (chevalleyTorusVector D k c) = 0 := by
  simp [whittakerCovector_apply]

/-- The value of the standard form at the root vector of a simple root. -/
@[simp]
theorem whittakerCovector_rootVector_simpleIndex (a : Fin t.rank → k) (i : Fin t.rank) :
    whittakerCovector D k a (chevalleyRootVector D k (t.simpleIndex ht i)) = a i := by
  classical
  simp [whittakerCovector_apply, Finsupp.single_apply]

/-- The standard form vanishes at the root vectors of the roots that are not positive simple roots. -/
theorem whittakerCovector_rootVector_of_notMem (a : Fin t.rank → k) {γ : Fin t.numRoots}
    (hγ : γ ∉ Set.range (t.simpleIndex ht)) : whittakerCovector D k a (chevalleyRootVector D k γ) = 0 := by
  rw [whittakerCovector_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : γ ≠ t.simpleIndex ht i := fun h ↦ hγ ⟨i, h.symm⟩
  simp [h]

/-- The Whittaker covectors are the standard forms with nonzero values at the root vectors of the simple roots. -/
theorem isWhittakerCovector_iff_exists {ξ : Module.Dual k 𝔏[D, k]} :
    IsWhittakerCovector ξ ↔ ∃ a : Fin t.rank → k, (∀ i, a i ≠ 0) ∧ whittakerCovector D k a = ξ := by
  constructor
  · intro h
    refine ⟨_, h.apply_rootVector_simpleIndex_ne_zero, (chevalleyLieBasis D k).ext fun j ↦ ?_⟩
    rcases j with i | γ
    · rw [chevalleyLieBasis_inl, whittakerCovector_torusVector, h.apply_torusVector]
    · rw [chevalleyLieBasis_inr]
      by_cases hγ : γ ∈ Set.range (t.simpleIndex ht)
      · obtain ⟨i, rfl⟩ := hγ
        exact whittakerCovector_rootVector_simpleIndex _ i
      · rw [whittakerCovector_rootVector_of_notMem _ hγ, h.apply_rootVector γ hγ]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨whittakerCovector_torusVector a, fun γ hγ ↦ whittakerCovector_rootVector_of_notMem a hγ,
      fun i ↦ by rw [whittakerCovector_rootVector_simpleIndex]; exact ha i⟩

/-- The standard form is a Whittaker covector if its values at the root vectors of the simple roots are not zero. -/
theorem isWhittakerCovector_whittakerCovector {a : Fin t.rank → k} (ha : ∀ i, a i ≠ 0) :
    IsWhittakerCovector (whittakerCovector D k a) :=
  isWhittakerCovector_iff_exists.mpr ⟨a, ha, rfl⟩

/-- A nonzero multiple of a Whittaker covector is a Whittaker covector. -/
theorem IsWhittakerCovector.smul {ξ : Module.Dual k 𝔏[D, k]} (hξ : IsWhittakerCovector ξ) {c : k} (hc : c ≠ 0) :
    IsWhittakerCovector (c • ξ) where
  apply_torusVector x := by simp [hξ.apply_torusVector x]
  apply_rootVector γ hγ := by simp [hξ.apply_rootVector γ hγ]
  apply_rootVector_simpleIndex_ne_zero i := by simp [hc, hξ.apply_rootVector_simpleIndex_ne_zero i]

/-- A Whittaker covector vanishes on the Lie algebra of the opposite Borel subgroup. -/
theorem IsWhittakerCovector.apply_eq_zero_of_mem {ξ : Module.Dual k 𝔏[D, k]} (hξ : IsWhittakerCovector ξ) {x : 𝔏[D, k]}
    (hx : x ∈ (chevalleyOppositeBorel D k).lieSubalgebra (B := k)) : ξ x = 0 := by
  refine (forall_mem_lieSubalgebra_chevalleyOppositeBorel_iff D).mpr ⟨hξ.apply_torusVector, fun γ hγ ↦ ?_⟩ x hx
  refine hξ.apply_rootVector γ ?_
  rintro ⟨i, rfl⟩
  exact hγ (isPos_simplyConnectedBase_simpleIndex i)

end Definition

section Main

variable {D} [IsAlgClosed k] {ξ : Module.Dual k 𝔏[D, k]}

/-- **Theorem 8.1, piece `8.1a`.** Let `ξ` be a linear form on the Lie algebra of a Chevalley group over an
algebraically closed field of any characteristic that vanishes on the Lie algebra of the torus and on all root spaces
except those of the positive simple roots, where it is not zero. Then `ξ` annihilates exactly one Borel subgroup, the
opposite Borel subgroup, which is generated by the torus and the root groups of the negative roots. -/
theorem IsWhittakerCovector.annihilatedBorels_eq (hξ : IsWhittakerCovector ξ) :
    annihilatedBorels (chevalleyGroup D k) ξ = {chevalleyOppositeBorel D k} :=
  annihilatedBorels_eq_singleton D (fun _ hx ↦ hξ.apply_eq_zero_of_mem hx) hξ.apply_rootVector_simpleIndex_ne_zero

/-- Piece `8.1a` of Theorem 8.1 for one Borel subgroup `B`: a Whittaker covector vanishes on the Lie algebra of the
unipotent radical of `B` if and only if `B` is the opposite Borel subgroup. -/
theorem IsWhittakerCovector.forall_mem_lieSubalgebra_unipotentRadical_iff (hξ : IsWhittakerCovector ξ)
    {B : HopfIdeal k (chevalleyGroup D k)} (hB : B.IsBorelOverAlgClosed k (chevalleyGroup D k)) :
    (∀ x ∈ B.unipotentRadical.lieSubalgebra (B := k), ξ x = 0) ↔ B = chevalleyOppositeBorel D k := by
  have h := Set.ext_iff.mp hξ.annihilatedBorels_eq B
  rw [mem_annihilatedBorels, Set.mem_singleton_iff] at h
  exact ⟨fun h' ↦ h.mp ⟨hB, h'⟩, fun h' ↦ (h.mpr h').2⟩

/-- Piece `8.1a` of Theorem 8.1 in the form of existence and uniqueness. -/
theorem IsWhittakerCovector.existsUnique (hξ : IsWhittakerCovector ξ) :
    ∃! B : HopfIdeal k (chevalleyGroup D k), B.IsBorelOverAlgClosed k (chevalleyGroup D k) ∧
      ∀ x ∈ B.unipotentRadical.lieSubalgebra (B := k), ξ x = 0 := by
  refine ⟨chevalleyOppositeBorel D k, ?_, fun B hB ↦ ?_⟩
  · exact mem_annihilatedBorels.mp (hξ.annihilatedBorels_eq ▸ Set.mem_singleton _)
  · exact (hξ.forall_mem_lieSubalgebra_unipotentRadical_iff hB.1).mp hB.2

/-- The Whittaker covectors annihilate only finitely many Borel subgroups. For the assertions of piece `8.1b` of
Theorem 8.1 about the set of all linear forms with this property see `isOpen_finiteBorelCovectors`,
`dual_adjointRepresentation_mem_finiteBorelCovectors_iff` and `smul_mem_finiteBorelCovectors_iff`, which apply to the
Chevalley group. -/
theorem IsWhittakerCovector.mem_finiteBorelCovectors (hξ : IsWhittakerCovector ξ) :
    ξ ∈ finiteBorelCovectors (chevalleyGroup D k) := by
  rw [Functoriality.mem_finiteBorelCovectors, hξ.annihilatedBorels_eq]
  exact Set.finite_singleton _

end Main

section Torus

variable {D}

/-- The coadjoint action of a point of the torus multiplies the value at the root vector of `γ` by the inverse of the
value of `γ`. -/
theorem dual_adjointRepresentation_torusPoints_rootVector (s : Fin t.rank → kˣ) (A : Module.Dual k 𝔏[D, k])
    (γ : Fin t.numRoots) :
    (Derivation.adjointRepresentation k (chevalleyGroup D k) k).dual
        ((chevalleyPoints D k k).symm (D.torusPoints k s)) A (chevalleyRootVector D k γ) =
      (((torusCharacter s (D.coordinateRoot γ))⁻¹ : kˣ) : k) * A (chevalleyRootVector D k γ) := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, ← map_inv, ← map_inv,
    adjointRepresentation_torusPoints_rootVector, map_smul, smul_eq_mul, torusCharacter_inv]

/-- The coadjoint action of a point of the torus does not change the values on the Lie algebra of the torus. -/
theorem dual_adjointRepresentation_torusPoints_torusVector (s : Fin t.rank → kˣ) (A : Module.Dual k 𝔏[D, k])
    (c : Fin t.rank → k) :
    (Derivation.adjointRepresentation k (chevalleyGroup D k) k).dual
        ((chevalleyPoints D k k).symm (D.torusPoints k s)) A (chevalleyTorusVector D k c) =
      A (chevalleyTorusVector D k c) := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, ← map_inv, ← map_inv,
    adjointRepresentation_torusPoints_torusVector]

/-- The coadjoint action of the torus preserves the set of the Whittaker covectors. -/
theorem IsWhittakerCovector.dual_adjointRepresentation_torusPoints {ξ : Module.Dual k 𝔏[D, k]}
    (hξ : IsWhittakerCovector ξ) (s : Fin t.rank → kˣ) :
    IsWhittakerCovector ((Derivation.adjointRepresentation k (chevalleyGroup D k) k).dual
      ((chevalleyPoints D k k).symm (D.torusPoints k s)) ξ) where
  apply_torusVector c := by rw [dual_adjointRepresentation_torusPoints_torusVector, hξ.apply_torusVector]
  apply_rootVector γ hγ := by
    rw [dual_adjointRepresentation_torusPoints_rootVector, hξ.apply_rootVector γ hγ, mul_zero]
  apply_rootVector_simpleIndex_ne_zero i := by
    rw [dual_adjointRepresentation_torusPoints_rootVector]
    exact mul_ne_zero (Units.ne_zero _) (hξ.apply_rootVector_simpleIndex_ne_zero i)

variable [IsAlgClosed k]

/-- Over an algebraically closed field the simple roots take arbitrary nonzero values at the points of the torus of the
simply connected group. -/
private theorem exists_torusCharacter_simpleIndex_eq (c : Fin t.rank → kˣ) :
    ∃ s : Fin t.rank → kˣ, ∀ i, torusCharacter s ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) = c i := by
  have h : LinearIndependent ℤ fun i ↦ (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) :=
    (t.simplyConnectedBase ht).linearIndepOn_root.comp
      (fun i ↦ ⟨t.simpleIndex ht i, by rw [← support_rationalBase]; exact simpleIndex_mem_support i⟩)
      fun i j h ↦ t.simpleIndex_injective ht (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := torusPointMap_surjective_of_injective
    (linearIndependent_iff_injective_fintypeLinearCombination.mp h) c
  refine ⟨s, fun i ↦ ?_⟩
  rw [← hs, torusPointMap_apply, Fintype.linearCombination_apply_single, one_smul]

variable (D)

/-- Over an algebraically closed field the simple roots take arbitrary nonzero values at the points of the torus. -/
theorem exists_torusCharacter_coordinateRoot_simpleIndex_eq (c : Fin t.rank → kˣ) :
    ∃ s : Fin t.rank → kˣ, ∀ i, torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) = c i := by
  obtain ⟨s, hs⟩ := exists_torusCharacter_simpleIndex_eq (ht := ht) c
  refine ⟨D.fullWeightTorusRestriction k s, fun i ↦ ?_⟩
  rw [D.torusCharacter_fullWeightTorusRestriction_coordinateRoot, hs]

/-- Over an algebraically closed field, for every `a ≠ 0` there is a point of the torus at which every root has the
value `a ^ h`, where `h` is the height of the root. -/
theorem exists_torusCharacter_eq_zpow_height (a : kˣ) :
    ∃ s : Fin t.rank → kˣ, ∀ γ, torusCharacter s (D.coordinateRoot γ) = a ^ (t.simplyConnectedBase ht).height γ := by
  obtain ⟨s, hs⟩ := exists_torusCharacter_simpleIndex_eq (ht := ht) (fun _ ↦ a)
  refine ⟨D.fullWeightTorusRestriction k s, fun γ ↦ ?_⟩
  rw [D.torusCharacter_fullWeightTorusRestriction_coordinateRoot]
  let f : (Fin t.rank → ℤ) →+ Additive kˣ :=
    AddMonoidHom.mk' (fun μ ↦ Additive.ofMul (torusCharacter s μ)) fun μ ν ↦ by rw [torusCharacter_add, ofMul_mul]
  refine Additive.ofMul.injective ((t.simplyConnectedBase ht).apply_root_eq_height_zsmul f (c := Additive.ofMul a)
    (fun j hj ↦ ?_) γ)
  rw [← support_rationalBase] at hj
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hj
  exact congrArg Additive.ofMul (hs i)

variable {D}

/-- The torus acts transitively on the set of the Whittaker covectors. -/
theorem IsWhittakerCovector.exists_dual_adjointRepresentation_torusPoints_eq {ξ ξ' : Module.Dual k 𝔏[D, k]}
    (hξ : IsWhittakerCovector ξ) (hξ' : IsWhittakerCovector ξ') :
    ∃ s : Fin t.rank → kˣ, (Derivation.adjointRepresentation k (chevalleyGroup D k) k).dual
      ((chevalleyPoints D k k).symm (D.torusPoints k s)) ξ = ξ' := by
  obtain ⟨s, hs⟩ := exists_torusCharacter_coordinateRoot_simpleIndex_eq D fun i ↦
    Units.mk0 _ (hξ.apply_rootVector_simpleIndex_ne_zero i) / Units.mk0 _ (hξ'.apply_rootVector_simpleIndex_ne_zero i)
  have hs' := hξ.dual_adjointRepresentation_torusPoints s
  refine ⟨s, (chevalleyLieBasis D k).ext fun j ↦ ?_⟩
  rcases j with i | γ
  · rw [chevalleyLieBasis_inl, hs'.apply_torusVector, hξ'.apply_torusVector]
  · rw [chevalleyLieBasis_inr]
    by_cases hγ : γ ∈ Set.range (t.simpleIndex ht)
    · obtain ⟨i, rfl⟩ := hγ
      rw [dual_adjointRepresentation_torusPoints_rootVector, hs]
      simp [hξ.apply_rootVector_simpleIndex_ne_zero i]
    · rw [hs'.apply_rootVector γ hγ, hξ'.apply_rootVector γ hγ]

end Torus

section Contraction

variable {D}

/-- The curve with the coordinates `u ^ n i * A (b i)`, for a linear form `A` and a basis `b`. -/
private theorem eval_sum_single_apply_basis {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module k V]
    (b : Module.Basis ι k V) (A : Module.Dual k V) (n : ι → ℕ) (u : k) (j : ι) :
    PolynomialModule.eval u (∑ i, PolynomialModule.single k (n i) (A (b i) • b.coord i)) (b j) =
      u ^ n j * A (b j) := by
  classical
  simp [map_sum, PolynomialModule.eval_single, Finsupp.single_apply]

/-- **Contraction to a Whittaker covector.** Let `A` be a linear form on the Lie algebra of the Chevalley group that is
not zero at the root vectors of the positive simple roots, and zero at the root vectors of the other positive roots.
There is no condition on the values on the Lie algebra of the opposite Borel subgroup. Then `A` annihilates only
finitely many Borel subgroups.

*Proof.* Let `s` be a point of the torus at which all simple roots have the value `u`. The coadjoint action of `s`,
followed by the multiplication by `u`, does not change the values at the root vectors of the simple roots, and it
multiplies the other values by positive powers of `u`. For `u = 0` we get a Whittaker covector. -/
theorem mem_finiteBorelCovectors_of_apply_rootVector [IsAlgClosed k] {A : Module.Dual k 𝔏[D, k]}
    (h₀ : ∀ γ, (t.simplyConnectedBase ht).IsPos γ → γ ∉ Set.range (t.simpleIndex ht) →
      A (chevalleyRootVector D k γ) = 0)
    (h₁ : ∀ i, A (chevalleyRootVector D k (t.simpleIndex ht i)) ≠ 0) :
    A ∈ finiteBorelCovectors (chevalleyGroup D k) := by
  let b := chevalleyLieBasis D k
  let h : Fin t.numRoots → ℤ := (t.simplyConnectedBase ht).height
  have hh (i) : h (t.simpleIndex ht i) = 1 :=
    RootPairing.Base.height_one_of_mem_support (support_rationalBase t ht ▸ simpleIndex_mem_support i)
  let n : Fin t.rank ⊕ Fin t.numRoots → ℕ := Sum.elim (fun _ ↦ 1) fun γ ↦ (1 - h γ).toNat
  let γ : PolynomialModule k (Module.Dual k 𝔏[D, k]) :=
    ∑ i, PolynomialModule.single k (n i) (A (b i) • b.coord i)
  have hγ (u : k) (j) : PolynomialModule.eval u γ (b j) = u ^ n j * A (b j) :=
    eval_sum_single_apply_basis b A n u j
  have hγ' (u : k) (δ) : PolynomialModule.eval u γ (chevalleyRootVector D k δ) =
      u ^ (1 - h δ).toNat * A (chevalleyRootVector D k δ) := by
    simpa [b, n] using hγ u (Sum.inr δ)
  refine mem_finiteBorelCovectors_of_contraction γ (IsWhittakerCovector.mem_finiteBorelCovectors ?_) fun u hu ↦ ?_
  · -- The value of the curve at `0` is a Whittaker covector.
    refine ⟨fun c ↦ ?_, fun δ hδ ↦ ?_, fun i ↦ ?_⟩
    · rw [chevalleyTorusVector_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, ← chevalleyLieBasis_inl, hγ]
      simp [n]
    · rw [hγ']
      by_cases hpos : (t.simplyConnectedBase ht).IsPos δ
      · rw [h₀ δ hpos hδ, mul_zero]
      · rw [zero_pow, zero_mul]
        have : ¬ 0 < h δ := hpos
        lia
    · rw [hγ', hh]
      simpa using h₁ i
  · -- Its value at `u ≠ 0` is a multiple of a translate of `A`.
    obtain ⟨s, hs⟩ := exists_torusCharacter_eq_zpow_height D (Units.mk0 u hu)
    refine ⟨(chevalleyPoints D k k).symm (D.torusPoints k s), u, hu, b.ext fun j ↦ ?_⟩
    rw [hγ]
    rcases j with i | δ
    · simp only [b, n, chevalleyLieBasis_inl, Sum.elim_inl, pow_one]
      exact congrArg (u * ·) (dual_adjointRepresentation_torusPoints_torusVector s A _).symm
    · simp only [b, n, chevalleyLieBasis_inr, Sum.elim_inr]
      refine Eq.trans ?_ (congrArg (u * ·) (dual_adjointRepresentation_torusPoints_rootVector s A δ).symm)
      rw [hs, ← zpow_neg, ← mul_assoc]
      by_cases hδ : 0 < h δ ∧ δ ∉ Set.range (t.simpleIndex ht)
      · rw [h₀ δ hδ.1 hδ.2, mul_zero, mul_zero]
      · have h1 : h δ ≤ 1 := by
          rcases not_and_or.mp hδ with hδ | hδ
          · lia
          · obtain ⟨i, rfl⟩ := not_not.mp hδ
            exact (hh i).le
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg (by lia), sub_eq_add_neg, zpow_add₀ hu, zpow_one,
          Units.val_zpow_eq_zpow_val, Units.val_mk0]

end Contraction

section Model

variable {D} {ι X Y L : Type*} [AddCommGroup X] [AddCommGroup Y] [LieRing L] [LieAlgebra k L]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {g : P.Equiv (chevalleyRootDatum D)} {s : ι → ℤˣ} {e : L ≃ₗ⁅k⁆ 𝔏[D, k]}
  {h : Y → L} {r : ι → L}

/-- The value of a linear form on a model `L` of the Lie algebra at the element that corresponds to a root vector of the
Chevalley group. -/
private theorem apply_symm_chevalleyRootVector
    (hr : ∀ i, e (r i) = ((s i : ℤ) : k) • chevalleyRootVector D k (g.indexEquiv i)) (ξ : Module.Dual k L) (i : ι) :
    ξ (e.symm (chevalleyRootVector D k (g.indexEquiv i))) = ((s i : ℤ) : k) * ξ (r i) := by
  have hs : ((s i : ℤ) : k) * ((s i : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hi : chevalleyRootVector D k (g.indexEquiv i) = ((s i : ℤ) : k) • e (r i) := by
    rw [hr, smul_smul, hs, one_smul]
  rw [hi, map_smul, LieEquiv.symm_apply_apply, map_smul, smul_eq_mul]

/-- The signs are not zero in the field `k`. -/
private theorem intCast_units_ne_zero (u : ℤˣ) : ((u : ℤ) : k) ≠ 0 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- **Whittaker covectors in a model of the Lie algebra.** Let `P` be a root datum with a base `b`, and let `g` be an
isomorphism of `P` with the root datum of the Chevalley group of `D` that maps `b` to the base of the simple roots. Let
`L` be a Lie algebra with elements `h y` for the cocharacters `y` of `P` and elements `r i` for the roots. Let `e` be an
isomorphism of `L` with the Lie algebra of the Chevalley group that maps `h y` to the tangent vector of the torus with
the corresponding coordinates, and `r i` to the corresponding root vector up to a sign. By
`exists_lieEquiv_chevalleyGroup` there is such an isomorphism for the base change to `k` of the Chevalley Lie algebra
over `ℤ`, for every table of structure constants.

A linear form `ξ` on `L` corresponds under `e` to a Whittaker covector if and only if it vanishes at all `h y` and at
the `r i` for all roots that are not simple, and does not vanish at the `r i` for the simple roots. -/
theorem isWhittakerCovector_comp_symm_iff (hg : b.map g = chevalleyRootDatumBase D)
    (hh : ∀ y, e (h y) = chevalleyTorusVector D k fun i ↦ (g.coweightEquiv.symm y i : k))
    (hr : ∀ i, e (r i) = ((s i : ℤ) : k) • chevalleyRootVector D k (g.indexEquiv i)) {ξ : Module.Dual k L} :
    IsWhittakerCovector (ξ ∘ₗ (e.symm : 𝔏[D, k] →ₗ⁅k⁆ L).toLinearMap) ↔
      (∀ y, ξ (h y) = 0) ∧ (∀ i ∉ b.support, ξ (r i) = 0) ∧ ∀ i ∈ b.support, ξ (r i) ≠ 0 := by
  have hroot (i : ι) := apply_symm_chevalleyRootVector hr ξ i
  have hs (i : ι) := intCast_units_ne_zero (k := k) (s i)
  have hsimple (i : ι) := indexEquiv_mem_range_simpleIndex_iff_of_map_eq hg i
  constructor
  · intro hξ
    refine ⟨fun y ↦ ?_, fun i hi ↦ ?_, fun i hi h₀ ↦ ?_⟩
    · rw [← e.symm_apply_apply (h y), hh]
      exact hξ.apply_torusVector _
    · exact (mul_eq_zero.mp ((hroot i).symm.trans (hξ.apply_rootVector _ (mt (hsimple i).mp hi)))).resolve_left (hs i)
    · obtain ⟨j, hj⟩ := (hsimple i).mpr hi
      refine hξ.apply_rootVector_simpleIndex_ne_zero j ?_
      rw [hj]
      exact (hroot i).trans (by rw [h₀, mul_zero])
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun a ↦ ?_, fun γ hγ ↦ ?_, fun i ↦ ?_⟩
    · -- The Lie algebra of the torus is spanned by images of the vectors `h y`.
      change ξ (e.symm _) = 0
      rw [chevalleyTorusVector_eq_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h' : chevalleyTorusVector D k (Pi.single i 1) = e (h (g.coweightEquiv (Pi.single i 1))) := by
        rw [hh, LinearEquiv.symm_apply_apply]
        refine congrArg _ (funext fun j ↦ ?_)
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [h', map_smul, LieEquiv.symm_apply_apply, map_smul, h₁, smul_zero]
    · obtain ⟨i, rfl⟩ := g.indexEquiv.surjective γ
      exact (hroot i).trans (by rw [h₂ i (mt (hsimple i).mpr hγ), mul_zero])
    · obtain ⟨j, hj⟩ := g.indexEquiv.surjective (t.simpleIndex ht i)
      rw [← hj]
      exact fun h₀ ↦ mul_ne_zero (hs j) (h₃ j ((hsimple j).mp ⟨i, hj.symm⟩)) ((hroot j).symm.trans h₀)

/-- **Linear forms on a model of the Lie algebra that annihilate only finitely many Borel subgroups.** Let `b`, `g`,
`L`, `r` and `e` be as in `isWhittakerCovector_comp_symm_iff`, and let `A` be a linear form on `L` that does not vanish
at the `r i` for the simple roots of `b`, and vanishes at the `r i` for the other positive roots. There is no condition
on the values at the elements `h y` and at the `r i` for the negative roots. Then the linear form that corresponds to
`A` under `e` annihilates only finitely many Borel subgroups of the Chevalley group. -/
theorem comp_symm_mem_finiteBorelCovectors [IsAlgClosed k] (hg : b.map g = chevalleyRootDatumBase D)
    (hr : ∀ i, e (r i) = ((s i : ℤ) : k) • chevalleyRootVector D k (g.indexEquiv i)) {A : Module.Dual k L}
    (h₀ : ∀ i, b.IsPos i → i ∉ b.support → A (r i) = 0) (h₁ : ∀ i ∈ b.support, A (r i) ≠ 0) :
    A ∘ₗ (e.symm : 𝔏[D, k] →ₗ⁅k⁆ L).toLinearMap ∈ finiteBorelCovectors (chevalleyGroup D k) := by
  have hroot (i : ι) := apply_symm_chevalleyRootVector hr A i
  have hsimple (i : ι) := indexEquiv_mem_range_simpleIndex_iff_of_map_eq hg i
  refine mem_finiteBorelCovectors_of_apply_rootVector (fun γ hγ hγ' ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, rfl⟩ := g.indexEquiv.surjective γ
    exact (hroot i).trans
      (by rw [h₀ i ((isPos_indexEquiv_iff_of_map_eq hg i).mp hγ) (mt (hsimple i).mpr hγ'), mul_zero])
  · obtain ⟨j, hj⟩ := g.indexEquiv.surjective (t.simpleIndex ht i)
    rw [← hj]
    exact fun h₂ ↦ mul_ne_zero (intCast_units_ne_zero (s j)) (h₁ j ((hsimple j).mp ⟨i, hj.symm⟩))
      ((hroot j).symm.trans h₂)

end Model

section Product

variable {ι : Type v} [Finite ι] {s : ι → DynkinType} {hs : ∀ i, (s i).Valid} {E : ∀ i, ChevalleyDatum (s i) (hs i)}
  [IsAlgClosed k]

/-- The Lie algebra of an affine group with coordinate ring `A`: the derivations of `A` at the identity. -/
local notation "𝔏[" A "]" => Derivation k A (Bialgebra.CounitAlgebra k A k)

/-- **Piece `8.1a` of Theorem 8.1 for a product.** Let `ξ` be a linear form on the Lie algebra of a finite product of
Chevalley groups over an algebraically closed field, and suppose that the restriction of `ξ` to the Lie algebra of every
factor is a Whittaker covector. Then `ξ` annihilates exactly one Borel subgroup, the product of the opposite Borel
subgroups. -/
theorem annihilatedBorels_productGroup_eq_of_isWhittakerCovector
    {ξ : Module.Dual k 𝔏[productGroup fun i ↦ chevalleyGroup (E i) k]}
    (hξ : ∀ i, IsWhittakerCovector (ξ ∘ₗ derivationComp (projectFactorHom (fun i ↦ chevalleyGroup (E i) k) i))) :
    annihilatedBorels (productGroup fun i ↦ chevalleyGroup (E i) k) ξ =
      {productHopfIdeal fun i ↦ chevalleyOppositeBorel (E i) k} :=
  annihilatedBorels_productGroup_eq_singleton fun i ↦ (hξ i).annihilatedBorels_eq

/-- **Piece `8.1a` of Theorem 8.1 for semisimple groups that are not simple.** Let `G` be an algebraic group over an
algebraically closed field of any characteristic that is isomorphic to a finite product of Chevalley groups. Let `ξ` be
a linear form on the Lie algebra of `G` whose restriction to the Lie algebra of every factor is a Whittaker covector.
Then `ξ` annihilates exactly one Borel subgroup of `G`, the image of the product of the opposite Borel subgroups. -/
theorem annihilatedBorels_eq_of_isWhittakerCovector_of_iso {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (e : G ≅ productGroup fun i ↦ chevalleyGroup (E i) k) {ξ : Module.Dual k 𝔏[G]}
    (hξ : ∀ i, IsWhittakerCovector ((ξ ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) ∘ₗ
      derivationComp (projectFactorHom (fun i ↦ chevalleyGroup (E i) k) i))) :
    annihilatedBorels G ξ =
      {(productHopfIdeal fun i ↦ chevalleyOppositeBorel (E i) k).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2} :=
  (annihilatedBorels_eq_image_comapOfSurjective e ξ).trans
    ((congrArg _ (annihilatedBorels_productGroup_eq_of_isWhittakerCovector hξ)).trans Set.image_singleton)

/-- Piece `8.1a` of Theorem 8.1 for semisimple groups that are not simple, in the form of existence and uniqueness:
exactly one Borel subgroup `B` of `G` satisfies `ξ (Lie R_u B) = 0`. -/
theorem existsUnique_of_isWhittakerCovector_of_iso {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (e : G ≅ productGroup fun i ↦ chevalleyGroup (E i) k) {ξ : Module.Dual k 𝔏[G]}
    (hξ : ∀ i, IsWhittakerCovector ((ξ ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) ∘ₗ
      derivationComp (projectFactorHom (fun i ↦ chevalleyGroup (E i) k) i))) :
    ∃! B : HopfIdeal k G, B.IsBorelOverAlgClosed k G ∧ ∀ x ∈ B.unipotentRadical.lieSubalgebra (B := k), ξ x = 0 := by
  have h := annihilatedBorels_eq_of_isWhittakerCovector_of_iso e hξ
  exact ⟨_, mem_annihilatedBorels.mp (h ▸ Set.mem_singleton _), fun B hB ↦
    Set.mem_singleton_iff.mp (h ▸ mem_annihilatedBorels.mpr hB)⟩

/-- The linear forms `ξ` of `annihilatedBorels_eq_of_isWhittakerCovector_of_iso` annihilate only finitely many Borel
subgroups. For the assertions of piece `8.1b` of Theorem 8.1 about the set of all linear forms with this property see
`isOpen_finiteBorelCovectors`, `dual_adjointRepresentation_mem_finiteBorelCovectors_iff` and
`smul_mem_finiteBorelCovectors_iff`, which are about all reduced algebraic groups. -/
theorem mem_finiteBorelCovectors_of_isWhittakerCovector_of_iso {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (e : G ≅ productGroup fun i ↦ chevalleyGroup (E i) k) {ξ : Module.Dual k 𝔏[G]}
    (hξ : ∀ i, IsWhittakerCovector ((ξ ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) ∘ₗ
      derivationComp (projectFactorHom (fun i ↦ chevalleyGroup (E i) k) i))) :
    ξ ∈ finiteBorelCovectors G :=
  (comp_derivationComp_mem_finiteBorelCovectors_iff e).mp
    (mem_finiteBorelCovectors_productGroup fun i ↦ (hξ i).mem_finiteBorelCovectors)

end Product

end Functoriality
