/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.TorusRootDatum
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Lemmas.BorelInvariants
import Functoriality.Lemmas.RootGroups
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Equalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Uniqueness of pinned automorphisms in every characteristic

Let `G` be a reductive group over an algebraically closed field `K` of any characteristic, and `T` a maximal torus of
`G` with root datum `P` (`HasRootDatum`), such that the root spaces of the simple roots of a base are lines. An
endomorphism of `G` that is the identity on `T` and on the root spaces of the simple roots is the identity
(`HasRootDatum.eq_id_of_forall_dualCotangentMap_eq`). For characteristic zero this is proved with Lie algebras in
`Functoriality/Lemmas/PinnedAutomorphisms.lean`. In positive characteristic the Lie algebra does not determine
homomorphisms, and the proof is different.

*Proof.* Let `i` be a simple root, and `L` the centralizer of its wall. It is connected, and its only roots are `i` and
its negative. The endomorphism `θ` is the identity on `T`, which is its own centralizer, and on the root group of `i`
(`HasRootDatum.mapDomain_eq_self_of_mem_rootGroup`). Together they generate a Borel subgroup of `L`. A homomorphism on a
connected group is determined by its restriction to a Borel subgroup
(`eq_of_equalizerHopfIdeal_le_isBorelOverAlgClosed`), so `θ` is the identity on `L`. In particular `θ` fixes points that
induce the simple reflections. So it is the identity on all conjugates of the groups `L` by products of such points.
These groups generate a dense subgroup of `G` (`vanishingIdeal_eq_bot_of_forall_exists`), because every root is the
image of a simple root under a product of simple reflections.

## References

* M. Demazure, *Groupes réductifs : unicité des groupes épinglés*, SGA 3, Exposé XXIII, Théorème 4.1.
* B. Conrad, *Reductive group schemes* (2014), Theorem 6.1.17.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv RootPairing TauCeti.Cocharacter

namespace Functoriality

universe u v w

variable {K H M : Type u} {ι : Type v} {N : Type w} [Field K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  [AddCommGroup M] [AddCommGroup N]

omit [Algebra.FiniteType K H] in
/-- A tangent vector of a closed subgroup `L` is tangent to a closed subgroup of `L` if and only if its image is tangent
to the image of this subgroup. -/
private theorem mem_lieSubalgebra_comapOfSurjective_iff {L : Type u} [CommRing L] [HopfAlgebra K L] (q : H →ₐc[K] L)
    (hq : Function.Surjective q) (J : HopfIdeal K L) (x : Module.Dual K (Bialgebra.CotangentSpace K L)) :
    Derivation.cotangentLinearEquiv (B := K) (Derivation.dualCotangentMap q x) ∈
      (J.comapOfSurjective q hq).lieSubalgebra (B := K) ↔
        Derivation.cotangentLinearEquiv (B := K) x ∈ J.lieSubalgebra (B := K) := by
  rw [HopfIdeal.lieSubalgebra_comapOfSurjective, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨y, rfl⟩ := (Derivation.cotangentLinearEquiv (R := K) (A := L) (B := K)).surjective d
    rw [derivationCompLieHom_apply, ← Derivation.cotangentLinearEquiv_dualCotangentMap,
      EmbeddingLike.apply_eq_iff_eq] at he
    rwa [← q.dualCotangentMap_injective_of_surjective hq he]
  · intro hx
    exact ⟨_, hx, (derivationCompLieHom_apply ..).trans
      (Derivation.cotangentLinearEquiv_dualCotangentMap q x).symm⟩

omit [Algebra.FiniteType K H] in
/-- An endomorphism that is the identity on a closed subgroup fixes its points. -/
private theorem mapDomain_eq_self_of_mem_ker {X : Type u} [CommGroup X] {π : H →ₐc[K] MonoidAlgebra K X}
    (hπ : Function.Surjective π) {θ : H →ₐc[K] H} (hθ : π.comp θ = π) {t : WithConv (H →ₐ[K] K)}
    (ht : t ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (HopfIdeal.kerOfSurjective π hπ)
      (.of K K)) : BialgHom.mapDomain θ t = t := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at ht
  apply ofConv_injective
  refine AlgHom.ext fun x ↦ ?_
  rw [BialgHom.mapDomain_apply_apply, ← sub_eq_zero, ← map_sub]
  refine ht _ ((HopfIdeal.mem_kerOfSurjective ..).mpr ?_)
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun hθ x

omit [Algebra.FiniteType K H] in
/-- A tangent vector that is tangent to a closed subgroup comes from a tangent vector of this subgroup. -/
private theorem exists_dualCotangentMap_eq {L : Type u} [CommRing L] [HopfAlgebra K L] (q : H →ₐc[K] L)
    (hq : Function.Surjective q) {x : Module.Dual K (Bialgebra.CotangentSpace K H)}
    (hx : Derivation.cotangentLinearEquiv (B := K) x ∈ (HopfIdeal.kerOfSurjective q hq).lieSubalgebra (B := K)) :
    ∃ y, Derivation.dualCotangentMap q y = x := by
  rw [BialgHom.lieSubalgebra_kerOfSurjective, LieHom.mem_range] at hx
  obtain ⟨d, hd⟩ := hx
  obtain ⟨y, rfl⟩ := (Derivation.cotangentLinearEquiv (R := K) (A := L) (B := K)).surjective d
  refine ⟨y, (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).injective ?_⟩
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, ← hd, derivationCompLieHom_apply]

namespace HasRootDatum

variable {π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)} {P : RootDatum ι M N}

/-- A group of points that contains the centralizers of the walls of all simple roots contains, for every root, the
centralizer of a cocharacter that is orthogonal to this root. -/
private theorem exists_levi_le_of_forall_wallCocharacter [Finite ι] (h : HasRootDatum π P) (b : P.Base)
    {Γ : Subgroup (WithConv (H →ₐ[K] K))} (hΓ : ∀ i ∈ b.support, levi K (π.cocharacter (wallCocharacter b i)) ≤ Γ)
    (j : ι) : ∃ ψ : Multiplicative M →* Multiplicative ℤ,
      DiagonalizableGroup.pairing (Multiplicative.ofAdd (P.root j)) ψ = 0 ∧ levi K (π.cocharacter ψ) ≤ Γ := by
  have := b.isReduced
  refine b.induction_reflect (p := fun j ↦ ∃ ψ : Multiplicative M →* Multiplicative ℤ,
    DiagonalizableGroup.pairing (Multiplicative.ofAdd (P.root j)) ψ = 0 ∧ levi K (π.cocharacter ψ) ≤ Γ) j ?_
      (fun i hi ↦ ⟨_, pairing_root_wallCocharacter_self b i, hΓ i hi⟩) ?_
  · rintro i ⟨ψ, hψ, hle⟩
    refine ⟨ψ, ?_, hle⟩
    rw [P.root_reflectionPerm_self, ofAdd_neg, DiagonalizableGroup.pairing_def, map_inv, toAdd_inv,
      ← DiagonalizableGroup.pairing_def, hψ, neg_zero]
  · rintro i j ⟨ψ, hψ, hle⟩ hj
    refine ⟨ψ.comp (MulDistribMulAction.toMulAut P.Aut (Multiplicative M)
      (RootPairing.Equiv.reflection P j)).toMonoidHom, ?_, fun x hx ↦ ?_⟩
    · have h1 : (MulDistribMulAction.toMulAut P.Aut (Multiplicative M) (RootPairing.Equiv.reflection P j))
          (Multiplicative.ofAdd (P.root (P.reflectionPerm j i))) = Multiplicative.ofAdd (P.root i) :=
        congrArg Multiplicative.ofAdd ((congrArg (P.reflection j) (P.root_reflectionPerm j i)).trans
          (P.reflection_same j (P.root i)))
      rw [DiagonalizableGroup.pairing_def] at hψ ⊢
      exact (congrArg (fun y ↦ (ψ y).toAdd) h1).trans hψ
    -- the reflection is induced by a point of the centralizer of the wall
    obtain ⟨n, hn⟩ :=
      (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mp (h.reflection_mem_weylGroup j)
    have hc (φ : Multiplicative M →* Multiplicative ℤ) :=
      BialgHom.conjCocharacter_cocharacter π h.surjective n⁻¹ φ
    rw [inv_inv, hn] at hc
    have hnΓ := hc (wallCocharacter b j)
    rw [wallCocharacter_comp_reflection, BialgHom.conjCocharacter_eq_self_iff] at hnΓ
    replace hnΓ := hΓ j hj hnΓ
    rw [← hc, BialgHom.mem_levi_conjCocharacter_iff_inv_mul_mul_mem] at hx
    have h2 := mul_mem (mul_mem hnΓ (hle hx)) (inv_mem hnΓ)
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h2

variable [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K]

/-- In a closed connected subgroup `L` that contains the torus, the dynamic parabolic subgroup of `2ρ^∨` is smooth,
connected and solvable. -/
private theorem isBorelCandidate_parabolicDefiningHopfIdeal_of_surjective [Finite ι] (h : HasRootDatum π P) (b : P.Base)
    {L : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K L] [ConnectedSpace (PrimeSpectrum L)]
    {q : H →ₐc[K] L} (hq : Function.Surjective q) {πL : L →ₐc[K] MonoidAlgebra K (Multiplicative M)}
    (hπ : πL.comp q = π) :
    HopfIdeal.IsBorelCandidate K L (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))) := by
  refine .mk (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal _)
    (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal _) ?_
  -- it is a closed subgroup of the solvable dynamic parabolic subgroup of the whole group
  let J := parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))
  have hle : parabolicDefiningHopfIdeal (π.cocharacter (P.twoWeylCocharacter b)) ≤ J.comapOfSurjective q hq := by
    rw [BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal, BialgHom.cocharacter_comp, hπ]
    exact le_sup_left
  let f := Bialgebra.Quotient.liftBialgHom (parabolicDefiningHopfIdeal (π.cocharacter
    (P.twoWeylCocharacter b))).toIdeal ((Bialgebra.Quotient.mkBialgHom J.toIdeal).comp q) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_comapOfSurjective.mp (hle hx))
  refine geometricallySolvablePointsCommHopfAlgProperty_of_surjective K (_root_.CommHopfAlgCat.ofHom f) ?_
    (h.isBorelCandidate_parabolicDefiningHopfIdeal b).geometricallySolvable
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := hq y
  exact ⟨Ideal.Quotient.mk _ x, Bialgebra.Quotient.liftBialgHom_mk ..⟩

/-- In a smooth connected closed subgroup `L` that contains the torus and whose only roots are a simple root `i` and its
negative, the dynamic parabolic subgroup of `2ρ^∨` is a Borel subgroup, if the root spaces are lines. -/
private theorem isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_surjective [Finite ι] (h : HasRootDatum π P)
    (b : P.Base) {i : ι} (hi : i ∈ b.support)
    (hα : Module.finrank K (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-P.root i))) = 1)
    {L : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K L] [ConnectedSpace (PrimeSpectrum L)]
    {q : H →ₐc[K] L} (hq : Function.Surjective q) {πL : L →ₐc[K] MonoidAlgebra K (Multiplicative M)}
    (hπ : πL.comp q = π) (hw : ∀ χ ∈ Derivation.nontrivialAdjointWeights πL,
      χ = Multiplicative.ofAdd (P.root i) ∨ χ = Multiplicative.ofAdd (-P.root i))
    (hL : ∀ x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)),
      ∃ y, Derivation.dualCotangentMap q y = x) :
    HopfIdeal.IsBorelOverAlgClosed K L (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))) := by
  have := b.isReduced
  have hi2 := (P.pairing_ofAdd_root_twoWeylCocharacter_pos b
    ((mem_posRoots ..).mpr (RootPairing.Base.isPos_of_mem_support hi))).le
  have hcand := h.isBorelCandidate_parabolicDefiningHopfIdeal_of_surjective b hq hπ
  obtain ⟨B', hB', hm⟩ := HopfIdeal.exists_minimal_isBorelCandidate_le _ hcand
  have hBL : HopfIdeal.IsBorelOverAlgClosed K L B' := (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance, hm⟩
  suffices hle : B'.lieSubalgebra (B := K) ≤
      (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra (B := K) by
    have : Algebra.Smooth K (L ⧸ (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))).toIdeal) :=
      (smoothCommHopfAlgProperty_iff _).mp hcand.smooth
    rwa [← HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected (K := L.obj) hm.prop.geometricallyConnected
      hB' hle]
  have hBπ (y) (hy : y ∈ B') : πL y = 0 := πL.parabolicDefiningHopfIdeal_cocharacter_le_ker _ (hB' hy)
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, B'.lieSubalgebra_toSubmodule_eq_iSup_inf_adjointWeightSpace πL hBπ,
    BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule]
  refine iSup_le fun χ ↦ ?_
  rintro _ ⟨hd, x, hx, rfl⟩
  by_cases hp : 0 ≤ DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b)
  · exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hp hx))
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_mem _
  exfalso
  have hχ : χ ∈ Derivation.nontrivialAdjointWeights πL := Derivation.mem_nontrivialAdjointWeights.mpr
    ⟨fun h1 ↦ hp (by rw [h1, DiagonalizableGroup.pairing_one_left]),
      fun h0 ↦ hx0 ((Submodule.eq_bot_iff _).mp h0 x hx)⟩
  rcases hw χ hχ with rfl | rfl
  · exact hp hi2
  -- otherwise a Borel subgroup of the whole group would contain two opposite root spaces
  obtain ⟨B, hBB, hmB⟩ := HopfIdeal.exists_minimal_isBorelCandidate_le _
    ((HopfIdeal.isBorelCandidate_comapOfSurjective_iff (H := FiniteTypeCommHopfAlgCat.of K H) (K := L)
      (FiniteTypeCommHopfAlgCat.ofHom q) hq B').mpr hm.prop)
  refine h.not_le_lieSubalgebra b ((HopfIdeal.isBorelOverAlgClosed_iff ..).mpr ⟨inferInstance, hmB⟩)
    (fun y hy ↦ ?_) i (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rw [HopfIdeal.mem_kerOfSurjective, ← hπ]
    exact hBπ _ (HopfIdeal.mem_comapOfSurjective.mp (hBB hy))
  · obtain ⟨y, rfl⟩ := hL y hy
    rw [← hπ, Derivation.dualCotangentMap_mem_adjointWeightSpace_iff q hq] at hy
    refine HopfIdeal.lieSubalgebra_antitone hBB ((mem_lieSubalgebra_comapOfSurjective_iff q hq B' y).mpr
      (HopfIdeal.lieSubalgebra_antitone hB' ?_))
    rw [← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule]
    exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hi2 hy))
  · have hx' : Derivation.dualCotangentMap q x ∈
        Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-P.root i)) := by
      rwa [← hπ, Derivation.dualCotangentMap_mem_adjointWeightSpace_iff q hq]
    have hx0' : Derivation.dualCotangentMap q x ≠ 0 := fun h0 ↦
      hx0 ((map_eq_zero_iff _ (q.dualCotangentMap_injective_of_surjective hq)).mp h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨_, hx'⟩ : Derivation.adjointWeightSpace π
      (Multiplicative.ofAdd (-P.root i))) fun h0 ↦ hx0' (congrArg Subtype.val h0)).mp hα ⟨y, hy⟩
    rw [show y = c • Derivation.dualCotangentMap q x from (congrArg Subtype.val hc).symm, map_smul]
    exact Submodule.smul_mem _ c (HopfIdeal.lieSubalgebra_antitone hBB
      ((mem_lieSubalgebra_comapOfSurjective_iff q hq B' x).mpr hd))

/-- An endomorphism that is the identity on the torus and on the root space of a simple root `i` is the identity on the
centralizer `L` of the wall of `i`. -/
private theorem comp_eq_of_kerOfSurjective_eq_leviDefiningHopfIdeal [Finite ι] (h : HasRootDatum π P) (b : P.Base)
    (hC : BialgHom.centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π h.surjective) {i : ι} (hi : i ∈ b.support)
    (hα : Module.finrank K (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-P.root i))) = 1)
    {θ : H →ₐc[K] H} (hθ : π.comp θ = π)
    (hd : ∀ x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)),
      Derivation.dualCotangentMap θ x = x)
    {L : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K L] [ConnectedSpace (PrimeSpectrum L)]
    {q : H →ₐc[K] L} (hq : Function.Surjective q) {πL : L →ₐc[K] MonoidAlgebra K (Multiplicative M)}
    (hπ : πL.comp q = π) (hw : ∀ χ ∈ Derivation.nontrivialAdjointWeights πL,
      χ = Multiplicative.ofAdd (P.root i) ∨ χ = Multiplicative.ofAdd (-P.root i))
    (hL : HopfIdeal.kerOfSurjective q hq = leviDefiningHopfIdeal (π.cocharacter (wallCocharacter b i))) :
    q.comp θ = q := by
  have := b.isReduced
  have hB := h.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_of_surjective b hi hα hq hπ hw
    fun x hx ↦ exists_dualCotangentMap_eq q hq (by
      rw [hL, ← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule]
      exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
        (pairing_root_wallCocharacter_self b i) hx)))
  have hl : (πL.cocharacter (P.twoWeylCocharacter b)).comp q = π.cocharacter (P.twoWeylCocharacter b) := by
    rw [BialgHom.cocharacter_comp, hπ]
  -- the endomorphism is the identity on the points of the Borel subgroup
  have hfix (g : WithConv (L →ₐ[K] K)) (hg : g ∈ parabolic K (πL.cocharacter (P.twoWeylCocharacter b))) :
      BialgHom.mapDomain θ (BialgHom.mapDomain q g) = BialgHom.mapDomain q g := by
    obtain ⟨u, hu, z, hz, rfl⟩ := exists_mem_unipotent_mem_levi hg
    rw [map_mul, map_mul]
    congr 1
    · refine h.mapDomain_eq_self_of_mem_rootGroup b hi hθ hd
        ((mem_quotientPointsSubgroup_rootGroupIdeal_iff ..).mpr ⟨?_, ?_⟩)
      · rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of K K), ← hL,
          CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
        intro x hx
        rw [BialgHom.mapDomain_apply_apply, (HopfIdeal.mem_kerOfSurjective ..).mp hx, map_zero]
      · rwa [BialgHom.mem_unipotent_iff_of_surjective q hq, hl] at hu
    · refine mapDomain_eq_self_of_mem_ker h.surjective hθ ?_
      rw [← hC, ← BialgHom.leviDefiningHopfIdeal_cocharacter_twoWeylCocharacter_eq_centralizerHopfIdeal b
        h.nontrivialAdjointWeights_eq.le, quotientPointsSubgroup_leviDefiningHopfIdeal]
      rwa [mem_levi_iff_of_surjective q hq, hl] at hz
  -- a Borel subgroup determines homomorphisms
  have : Algebra.Smooth K (L ⧸ (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.prop.smooth
  have : _root_.IsReduced (L ⧸ (parabolicDefiningHopfIdeal (πL.cocharacter (P.twoWeylCocharacter b))).toIdeal) :=
    isReduced_of_smooth K _
  have : _root_.IsReduced L := isReduced_of_smooth K L
  have key : _root_.CommHopfAlgCat.ofHom (q.comp θ) = _root_.CommHopfAlgCat.ofHom q := by
    refine eq_of_equalizerHopfIdeal_le_isBorelOverAlgClosed hB (HopfIdeal.le_of_quotientPointsSubgroup_le (K := K)
      (H := L.obj) fun g hg ↦ ?_)
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_equalizerHopfIdeal_iff]
    replace hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K L) _ (.of K K) := hg
    rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg
    have h1 := hfix g hg
    rwa [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp] at h1
  exact congrArg _root_.CommHopfAlgCat.Hom.hom key

/-- **Uniqueness in rank one.** An endomorphism that is the identity on the torus and on the root space of a simple root
`i` fixes the points of the centralizer of the wall of `i`, if the torus is its own centralizer and the root spaces are
lines. -/
private theorem mapDomain_eq_self_of_mem_levi_wallCocharacter [Finite ι] (h : HasRootDatum π P) (b : P.Base)
    (hC : BialgHom.centralizerHopfIdeal π = HopfIdeal.kerOfSurjective π h.surjective) {i : ι} (hi : i ∈ b.support)
    (hα : Module.finrank K (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-P.root i))) = 1)
    {θ : H →ₐc[K] H} (hθ : π.comp θ = π)
    (hd : ∀ x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)),
      Derivation.dualCotangentMap θ x = x)
    {g : WithConv (H →ₐ[K] K)} (hg : g ∈ levi K (π.cocharacter (wallCocharacter b i))) :
    BialgHom.mapDomain θ g = g := by
  have := b.isReduced
  let I := leviDefiningHopfIdeal (π.cocharacter (wallCocharacter b i))
  have hs : Algebra.Smooth K (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (BialgHom.smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of K H) _)
  have hc : ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal)) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K (_root_.CommHopfAlgCat.of K (H ⧸ I.toIdeal))).mp
      (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _)
  have key := h.comp_eq_of_kerOfSurjective_eq_leviDefiningHopfIdeal b hC hi hα hθ hd
    (L := FiniteTypeCommHopfAlgCat.of K (H ⧸ I.toIdeal))
    (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
    (Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ π (π.leviDefiningHopfIdeal_cocharacter_le_ker _))
    (fun χ hχ ↦ by
      obtain ⟨h1, h2⟩ := mem_and_pairing_eq_zero_of_mem_nontrivialAdjointWeights_lift π _ hχ
      rw [h.nontrivialAdjointWeights_eq] at h1
      obtain ⟨j, rfl⟩ := h1
      exact (eq_or_eq_of_pairing_root_wallCocharacter_eq_zero b hi h2).imp (congrArg _) (congrArg _))
    I.kerOfSurjective_mkBialgHom
  obtain ⟨g', rfl⟩ : ∃ g' : WithConv (H ⧸ I.toIdeal →ₐ[K] K),
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) g' = g := by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ (.of K K)] at hg
    exact (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff I).mpr fun x hx ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hg x hx
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
  exact congrArg (fun f ↦ BialgHom.mapDomain f g') key

/-- A group of points that contains the points of the torus and of the centralizers of the walls of all simple roots is
dense, if the torus is its own centralizer. -/
private theorem vanishingIdeal_eq_bot [Finite ι] (h : HasRootDatum π P) (b : P.Base)
    {Γ : Subgroup (WithConv (H →ₐ[K] K))}
    (hC : CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of K H) (BialgHom.centralizerHopfIdeal π)
      (.of K K) ≤ Γ)
    (hΓ : ∀ i ∈ b.support, levi K (π.cocharacter (wallCocharacter b i)) ≤ Γ) : HopfIdeal.vanishingIdeal Γ = ⊥ := by
  refine vanishingIdeal_eq_bot_of_forall_exists π Γ fun χ x hx ↦ ?_
  by_cases hχ : χ = 1 ∨ x = 0
  · refine ⟨BialgHom.centralizerHopfIdeal π, smooth_quotient_centralizerHopfIdeal π, hC, ?_⟩
    rw [← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule]
    refine Submodule.mem_map_of_mem ?_
    rcases hχ with rfl | rfl
    · exact hx
    · exact zero_mem _
  · push Not at hχ
    have hχ' : χ ∈ Derivation.nontrivialAdjointWeights π := Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨hχ.1, fun h0 ↦ hχ.2 ((Submodule.eq_bot_iff _).mp h0 x hx)⟩
    rw [h.nontrivialAdjointWeights_eq] at hχ'
    obtain ⟨j, rfl⟩ := hχ'
    obtain ⟨ψ, hψ, hle⟩ := h.exists_levi_le_of_forall_wallCocharacter b hΓ j
    refine ⟨leviDefiningHopfIdeal (π.cocharacter ψ), (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of K H) _),
      by rwa [quotientPointsSubgroup_leviDefiningHopfIdeal], ?_⟩
    rw [← LieSubalgebra.mem_toSubmodule, BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule]
    exact Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hψ hx))

/-- **Uniqueness of pinned automorphisms, in every characteristic.** An endomorphism of a reductive group that is the
identity on a maximal torus and on the root spaces of the simple roots is the identity, if these root spaces are
lines. -/
theorem eq_id_of_forall_dualCotangentMap_eq (h : HasRootDatum π P)
    (hG : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) (b : P.Base)
    (hb : ∀ i ∈ b.support, Module.finrank K
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i))) = 1)
    {θ : H →ₐc[K] H} (hθ : π.comp θ = π)
    (hd : ∀ i ∈ b.support, ∀ x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)),
      Derivation.dualCotangentMap θ x = x) : θ = BialgHom.id K H := by
  have := h.finite_index
  have hC := h.centralizerHopfIdeal_eq hG b hb
  let Γ : Subgroup (WithConv (H →ₐ[K] K)) := (BialgHom.mapDomain θ).eqLocus (MonoidHom.id _)
  have hΓ : HopfIdeal.vanishingIdeal Γ = ⊥ := by
    refine h.vanishingIdeal_eq_bot b (fun t ht ↦ ?_) fun i hi g hg ↦ ?_
    · rw [hC] at ht
      exact mapDomain_eq_self_of_mem_ker h.surjective hθ ht
    · refine h.mapDomain_eq_self_of_mem_levi_wallCocharacter b hC hi ?_ hθ (hd i hi) hg
      rw [← P.root_reflectionPerm_self]
      exact h.finrank_adjointWeightSpace_eq_one b hb _
  have key : CommHopfAlgCat.equalizerHopfIdeal (_root_.CommHopfAlgCat.ofHom θ)
      (_root_.CommHopfAlgCat.ofHom (BialgHom.id K H)) = ⊥ := by
    refine le_bot_iff.mp (((HopfIdeal.le_vanishingIdeal_iff Γ _).mpr fun g hg ↦ ?_).trans hΓ.le)
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_equalizerHopfIdeal_iff]
    refine (show BialgHom.mapDomain θ g = g from hg).trans ?_
    exact (DFunLike.congr_fun BialgHom.mapDomain_id g).symm
  exact congrArg _root_.CommHopfAlgCat.Hom.hom ((CommHopfAlgCat.equalizerHopfIdeal_eq_bot_iff ..).mp key)

end HasRootDatum

end Functoriality
