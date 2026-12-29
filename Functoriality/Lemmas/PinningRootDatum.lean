/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ParametrizedTorus
public import Functoriality.Lemmas.TorusRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Isomorphism
import Functoriality.Lemmas.PinnedUniqueness
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism

/-!
# Pinnings and root data over an algebraically closed field

Let `G` be a reductive group over an algebraically closed field of any characteristic, and `P` the root datum of a
maximal torus `T` of `G` (`HasRootDatum`).

* The root datum is transported along isomorphisms of groups (`HasRootDatum.comp_bialgEquiv`), and the Weyl group of `T`
  is the Weyl group of `P` (`HasRootDatum.exists_smul_of_mem_weylGroup`).
* TauCeti defines the positive and the simple roots of a Borel subgroup that contains `T` by the Lie algebra of this
  subgroup. They are the positive and the simple roots for a base of `P`, and this base is conjugate to any given one
  under the Weyl group (`HasRootDatum.exists_isPositiveRoot_iff`, `HasRootDatum.exists_isSimpleRoot_iff`).
* An automorphism of `G` that fixes a pinning is the identity (`HasRootDatum.eq_refl_of_comapOfIso_eq`).

The characters of the torus of a pinning are elements of a standard lattice `ℤ^r`, so all statements allow a renaming
`j` of the characters.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv

namespace Functoriality

universe u v w

section Transport

variable {K H L M : Type u} {ι : Type v} {N : Type w} [Field K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  [CommRing L] [HopfAlgebra K L] [Algebra.FiniteType K L]
  [AddCommGroup M] [AddCommGroup N] {π : H →ₐc[K] MonoidAlgebra K (Multiplicative M)} {P : RootDatum ι M N}

/-- The Weyl group is transported along isomorphisms of groups. -/
private theorem mem_weylGroup_comp_bialgEquiv {A X : Type u} [CommRing A] [HopfAlgebra K A] [CommGroup X]
    {π : A →ₐc[K] MonoidAlgebra K X} (hπ : Function.Surjective π)
    {B : Type u} [CommRing B] [HopfAlgebra K B] (e : B ≃ₐc[K] A)
    (h : Function.Surjective (π.comp e.toBialgHom)) {w : MulAut X} (hw : w ∈ BialgHom.weylGroup π hπ) :
    w ∈ BialgHom.weylGroup (π.comp e.toBialgHom) h := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff ..).mp hw
  refine (BialgHom.mem_weylGroup_iff ..).mpr ⟨BialgHom.mapDomain e.toBialgHom g, AlgHom.ext fun x ↦ ?_⟩
  have h₁ := DFunLike.congr_fun (BialgHom.comp_pointConjugationAlgHom_mapDomain e.toBialgHom g⁻¹) x
  have h₂ := DFunLike.congr_fun hg (e x)
  rw [map_inv] at h₁
  exact (congrArg π h₁).trans h₂

/-- Root data are transported along isomorphisms of groups. -/
theorem HasRootDatum.comp_bialgEquiv (h : HasRootDatum π P) (e : L ≃ₐc[K] H) :
    HasRootDatum (π.comp e.toBialgHom) P where
  surjective := h.surjective.comp e.surjective
  isMaximalTorus := by
    have := h.isMaximalTorus.comapOfIso (H := FiniteTypeCommHopfAlgCat.of K L) (K := FiniteTypeCommHopfAlgCat.of K H)
      (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk e))
    convert this using 1
    refine HopfIdeal.ext fun x ↦ (HopfIdeal.mem_kerOfSurjective ..).trans ?_
    exact ((HopfIdeal.mem_comapOfSurjective (R := K)).trans (HopfIdeal.mem_kerOfSurjective ..)).symm
  nontrivialAdjointWeights_eq := by
    rw [← h.nontrivialAdjointWeights_eq]
    exact Derivation.nontrivialAdjointWeights_comp_bialgEquiv e π
  reflection_mem_weylGroup i := mem_weylGroup_comp_bialgEquiv h.surjective e _ (h.reflection_mem_weylGroup i)

/-- The Weyl group of the torus is the Weyl group of the root datum. -/
theorem HasRootDatum.exists_smul_of_mem_weylGroup [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]
    (h : HasRootDatum π P) (b : P.Base) {u : MulAut (Multiplicative M)} (hu : u ∈ BialgHom.weylGroup π h.surjective) :
    ∃ w ∈ P.weylGroup, ∀ x : M, u (Multiplicative.ofAdd x) = Multiplicative.ofAdd (w • x) := by
  rw [BialgHom.weylGroup_eq_map_weylGroup b h.nontrivialAdjointWeights_eq h.reflection_mem_weylGroup] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  exact ⟨w, hw, fun x ↦ rfl⟩

end Transport

section Pinning

variable {K X : Type u} {ι : Type v} {Y : Type w} [Field K] {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {π : H →ₐc[K] MonoidAlgebra K (Multiplicative X)} {P : RootDatum ι X Y} {r : ℕ}

/-- **The positive roots of a Borel subgroup form a positive system of the root datum.** -/
theorem HasRootDatum.exists_isPositiveRoot_iff (h : HasRootDatum π P) (T : SplitMaximalTorus K H r)
    {j : Multiplicative X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hj : ∀ a, T.coordinateMap.hom a = reindexTorus π j a) {B : HopfIdeal K H} (hB : B.IsBorelOver K H)
    (hBT : B ≤ T.definingIdeal) (b : P.Base) :
    ∃ v ∈ P.weylGroup, ∀ α, T.IsPositiveRoot B α ↔
      ∃ i, (b.map v).IsPos i ∧ Multiplicative.ofAdd α = j (Multiplicative.ofAdd (P.root i)) := by
  have hπ : T.coordinateMap.hom = reindexTorus π j := BialgHom.ext hj
  have hBT' : B ≤ HopfIdeal.kerOfSurjective π h.surjective := fun x hx ↦ by
    refine (HopfIdeal.mem_kerOfSurjective ..).mpr ?_
    rw [← reindexTorus_eq_zero_iff π j, ← hj]
    exact (T.mem_definingIdeal x).mp (hBT hx)
  have hB' := HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.mp hB
  obtain ⟨v, hv, hbv⟩ := h.exists_base_le_parabolicDefiningHopfIdeal b hB' hBT'
  refine ⟨v, hv, fun α ↦ ?_⟩
  obtain ⟨x, hx⟩ := j.surjective (Multiplicative.ofAdd α)
  have hα : T.IsPositiveRoot B α ↔ x ∈ Derivation.nontrivialAdjointWeights π ∧
      ∀ y ∈ Derivation.adjointWeightSpace π x, Derivation.cotangentLinearEquiv (B := K) y ∈ B.lieSubalgebra := by
    rw [SplitMaximalTorus.isPositiveRoot_iff, hπ, ← mem_nontrivialAdjointWeights_reindexTorus_iff π j,
      ← adjointWeightSpace_reindexTorus π j, hx]
    rfl
  rw [hα, ← hx, h.nontrivialAdjointWeights_eq]
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, (h.forall_mem_lieSubalgebra_iff hB' hBT' hbv i).mp hi, rfl⟩
  · rintro ⟨i, hi, hα⟩
    obtain rfl := j.injective hα
    exact ⟨⟨i, rfl⟩, (h.forall_mem_lieSubalgebra_iff hB' hBT' hbv i).mpr hi⟩

/-- **The simple roots of a Borel subgroup form a base of the root datum**, which is conjugate to a given one under the
Weyl group. -/
theorem HasRootDatum.exists_isSimpleRoot_iff_mem_support_map (h : HasRootDatum π P) (T : SplitMaximalTorus K H r)
    {j : Multiplicative X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hj : ∀ a, T.coordinateMap.hom a = reindexTorus π j a) {B : HopfIdeal K H} (hB : B.IsBorelOver K H)
    (hBT : B ≤ T.definingIdeal) (b : P.Base) :
    ∃ v ∈ P.weylGroup, ∀ α, T.IsSimpleRoot B α ↔
      ∃ i ∈ (b.map v).support, Multiplicative.ofAdd α = j (Multiplicative.ofAdd (P.root i)) := by
  obtain ⟨v, hv, hpos⟩ := h.exists_isPositiveRoot_iff T hj hB hBT b
  refine ⟨v, hv, fun α ↦ ?_⟩
  rw [SplitMaximalTorus.isSimpleRoot_iff]
  -- the sum of two positive roots of the Borel subgroup is the sum of the corresponding roots of the root datum
  have hadd (i i' i'' : ι) : j (Multiplicative.ofAdd (P.root i)) =
      j (Multiplicative.ofAdd (P.root i')) * j (Multiplicative.ofAdd (P.root i'')) ↔
        P.root i = P.root i' + P.root i'' := by
    rw [← map_mul, j.injective.eq_iff, ← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff]
  constructor
  · rintro ⟨hα, hne⟩
    obtain ⟨i, hi, hαi⟩ := (hpos α).mp hα
    refine ⟨i, (mem_support_iff_isPos_and_forall_ne_add ..).mpr ⟨hi, fun i' i'' hi' hi'' hsum ↦ ?_⟩, hαi⟩
    refine hne (j (Multiplicative.ofAdd (P.root i'))).toAdd (j (Multiplicative.ofAdd (P.root i''))).toAdd
      ((hpos _).mpr ⟨i', hi', rfl⟩) ((hpos _).mpr ⟨i'', hi'', rfl⟩) (Multiplicative.ofAdd.injective ?_)
    rw [hαi, ofAdd_add]
    exact (hadd i i' i'').mpr hsum
  · rintro ⟨i, hi, hαi⟩
    obtain ⟨hi, hne⟩ := (mem_support_iff_isPos_and_forall_ne_add ..).mp hi
    refine ⟨(hpos α).mpr ⟨i, hi, hαi⟩, fun β γ hβ hγ hsum ↦ ?_⟩
    obtain ⟨i', hi', hβi⟩ := (hpos β).mp hβ
    obtain ⟨i'', hi'', hγi⟩ := (hpos γ).mp hγ
    refine hne i' i'' hi' hi'' ((hadd i i' i'').mp ?_)
    rw [← hαi, ← hβi, ← hγi, hsum, ofAdd_add]

/-- **The simple roots of a Borel subgroup form a base of the root datum**, which is the given one up to an element of
the Weyl group. -/
theorem HasRootDatum.exists_isSimpleRoot_iff (h : HasRootDatum π P) (T : SplitMaximalTorus K H r)
    {j : Multiplicative X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hj : ∀ a, T.coordinateMap.hom a = reindexTorus π j a) {B : HopfIdeal K H} (hB : B.IsBorelOver K H)
    (hBT : B ≤ T.definingIdeal) (b : P.Base) :
    ∃ v ∈ P.weylGroup, ∀ α, T.IsSimpleRoot B α ↔
      ∃ i ∈ b.support, Multiplicative.ofAdd α = j (Multiplicative.ofAdd (v • P.root i)) := by
  obtain ⟨v, hv, hsimple⟩ := h.exists_isSimpleRoot_iff_mem_support_map T hj hB hBT b
  refine ⟨v, hv, fun α ↦ (hsimple α).trans ?_⟩
  constructor
  · rintro ⟨i, hi, hα⟩
    refine ⟨_, (b.mem_support_map_iff v i).mp hi, hα.trans ?_⟩
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul, Equiv.apply_symm_apply]
  · rintro ⟨i, hi, hα⟩
    refine ⟨v.indexEquiv i, (b.mem_support_map_iff v _).mpr (by rwa [Equiv.symm_apply_apply]), hα.trans ?_⟩
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul]

/-- **Pinned automorphisms are determined by their action on the characters**, over an algebraically closed field of any
characteristic: an automorphism that fixes a pinning is the identity. -/
theorem HasRootDatum.eq_refl_of_comapOfIso_eq (h : HasRootDatum π P) (b : P.Base) (Q : Pinning K H r)
    {j : Multiplicative X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hj : ∀ a, Q.torus.coordinateMap.hom a = reindexTorus π j a) {θ : H ≅ H} (hθ : Q.comapOfIso θ = Q) :
    θ = Iso.refl H := by
  obtain ⟨v, -, hsimple⟩ := h.exists_isSimpleRoot_iff_mem_support_map Q.torus hj Q.isBorel Q.borel_le_torus b
  have hπ : Q.torus.coordinateMap.hom = reindexTorus π j := BialgHom.ext hj
  -- a simple root of the root datum, as a simple root of the pinning
  let α (i : ι) : ULift.{u} (Fin r) →₀ ℤ := (j (Multiplicative.ofAdd (P.root i))).toAdd
  have hα (i : ι) (hi : i ∈ (b.map v).support) : Q.torus.IsSimpleRoot Q.borel (α i) := (hsimple _).mpr ⟨i, hi, rfl⟩
  have hspace (i : ι) : Derivation.adjointWeightSpace Q.torus.coordinateMap.hom (Multiplicative.ofAdd (α i)) =
      Derivation.adjointWeightSpace π (Multiplicative.ofAdd (P.root i)) :=
    (congrArg (Derivation.adjointWeightSpace · _) hπ).trans (adjointWeightSpace_reindexTorus π j _)
  -- the automorphism is the identity on the torus
  have hT (a : H) : Q.torus.coordinateMap.hom (θ.hom.hom a) = Q.torus.coordinateMap.hom a := by
    have h' := congrArg (fun Q' ↦ Q'.torus.coordinateMap.hom a) hθ
    dsimp only at h'
    rwa [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap] at h'
  have key : θ.hom.hom = BialgHom.id K H := by
    refine h.eq_id_of_forall_dualCotangentMap_eq Q.reductive.reductiveCommHopfAlgProperty (b.map v) (fun i hi ↦ ?_)
      (BialgHom.ext fun a ↦ ?_) fun i hi x hx ↦ ?_
    · rw [← hspace i, ← (Q.rootSpaceEquiv ⟨α i, hα i hi⟩).finrank_eq, Module.finrank_self]
    · refine (reindexTorus_apply_eq_iff π j).mp ?_
      exact (hj _).symm.trans ((hT a).trans (hj a))
    · rw [← hspace i] at hx
      obtain ⟨c, hc⟩ := (Q.rootSpaceEquiv ⟨α i, hα i hi⟩).surjective ⟨x, hx⟩
      obtain rfl : c • Q.rootVector ⟨α i, hα i hi⟩ = x := by
        rw [← Q.coe_rootSpaceEquiv_apply, hc]
      rw [map_smul]
      have h' := Pinning.rootVector_congr hθ (α i) ((Q.isSimpleRoot_comapOfIso_iff θ _).mpr (hα i hi)) (hα i hi)
      rw [Pinning.comapOfIso_rootVector] at h'
      rw [h']
  refine Iso.ext (_root_.CommHopfAlgCat.hom_ext ?_)
  rw [key]
  rfl

end Pinning

end Functoriality
