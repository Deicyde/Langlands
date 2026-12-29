/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PinningRootDatum
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import Functoriality.Dual.PinnedIso
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.TorusConjugacy
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# Pinnings of a reductive group over an algebraically closed field are conjugate

Let `G` be a reductive group over an algebraically closed field of any characteristic. The group `G` acts by conjugation
on its pinnings.

* The action is transitive: for any two pinnings there is a point of `G` that carries the first to the second, up to a
  renaming of the characters of the torus (`HasRootDatum.exists_comapOfIso_innerConjugationIso_eq_reindex`). The pairs
  of a maximal torus and a Borel subgroup that contains it are conjugate, and the torus acts transitively on the choices
  of the root vectors, because the simple roots are linearly independent (`HasRootDatum.linearIndepOn_isSimpleRoot`).
* An inner automorphism that fixes a pinning, up to a renaming of the characters of the torus, is the identity
  (`HasRootDatum.innerConjugationIso_eq_refl`).

A pinning of `G` contains a parametrization of the torus by the standard lattice `ℤ^r`, which has nothing to do with the
conjugation. So the statements hold up to an automorphism `φ` of this lattice. That `G` is reductive enters through its
root datum `P` with a base (`HasRootDatum`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv

namespace Functoriality

universe u v w

variable {K X : Type u} {ι : Type v} {Y : Type w} [Field K] {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {π : H →ₐc[K] MonoidAlgebra K (Multiplicative X)} {P : RootDatum ι X Y} {r s : ℕ}

omit [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Two pairs of a Borel subgroup and a maximal torus of it are conjugate. -/
private theorem exists_conjugate_eq_and_conjugate_eq {I₁ I₂ B₁ B₂ : HopfIdeal K H}
    (hI₁ : HopfIdeal.IsMaximalTorus K H I₁) (hI₂ : HopfIdeal.IsMaximalTorus K H I₂) (hB₁ : B₁.IsBorelOver K H)
    (hB₂ : B₂.IsBorelOver K H) (h₁ : B₁ ≤ I₁) (h₂ : B₂ ≤ I₂) :
    ∃ g : WithConv (H →ₐ[K] K), I₁.conjugate g = I₂ ∧ B₁.conjugate g = B₂ := by
  have hB₁' := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed (H := H)).mp hB₁
  have hB₂' := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed (H := H)).mp hB₂
  obtain ⟨g, rfl⟩ := HopfIdeal.IsMaximalTorus.exists_conjugate_eq (H := FiniteTypeCommHopfAlgCat.of K H) hI₁ hI₂
  obtain ⟨n, hn, hnB⟩ := HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of K H) hI₂ (hB₁'.conjugate g) hB₂' (HopfIdeal.conjugate_mono g h₁) h₂
  refine ⟨n * g, ?_, ?_⟩
  · rw [HopfIdeal.conjugate_mul]
    exact hn
  · rw [HopfIdeal.conjugate_mul]
    exact hnB

omit [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **All split maximal tori of a group over an algebraically closed field have the same rank.** -/
theorem rank_eq_of_splitMaximalTorus (T₁ : SplitMaximalTorus K H r) (T₂ : SplitMaximalTorus K H s) : r = s := by
  obtain ⟨-, j, -⟩ := exists_reindexTorus_pointConjugation_eq T₁.surjective T₂.surjective
    (T₁.definingIdeal_eq_kerOfSurjective ▸ T₁.isMaximalTorus_definingIdeal)
    (T₂.definingIdeal_eq_kerOfSurjective ▸ T₂.isMaximalTorus_definingIdeal)
  exact rank_eq_of_addEquiv (AddEquiv.toMultiplicative.symm j)

omit [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι] in
/-- A root datum of a reductive group over an algebraically closed field is a root datum of every split maximal torus,
after a renaming of the characters: the maximal tori are conjugate. -/
theorem HasRootDatum.exists_coordinateMap_eq (h : HasRootDatum π P) (T : SplitMaximalTorus K H r) :
    ∃ (π' : H →ₐc[K] MonoidAlgebra K (Multiplicative X))
      (j : Multiplicative X ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      HasRootDatum π' P ∧ ∀ a, T.coordinateMap.hom a = reindexTorus π' j a := by
  obtain ⟨g, j, hj⟩ := exists_reindexTorus_pointConjugation_eq h.surjective T.surjective h.isMaximalTorus
    (T.definingIdeal_eq_kerOfSurjective ▸ T.isMaximalTorus_definingIdeal)
  refine ⟨_, j, h.comp_bialgEquiv (HopfAlgebra.pointConjugationBialgEquiv g), fun a ↦ (hj a).symm.trans ?_⟩
  have hc : HopfAlgebra.pointConjugationBialgEquiv g a = HopfAlgebra.pointConjugationAlgHom g a :=
    DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) _
  exact congrArg (reindexTorus π j) hc.symm

/-- The simple roots of a Borel subgroup that contains a split maximal torus are linearly independent. -/
theorem HasRootDatum.linearIndepOn_isSimpleRoot (h : HasRootDatum π P) (b : P.Base) (T : SplitMaximalTorus K H r)
    {B : HopfIdeal K H} (hB : B.IsBorelOver K H) (hBT : B ≤ T.definingIdeal) :
    LinearIndepOn ℤ id {α | T.IsSimpleRoot B α} := by
  obtain ⟨π', j, h', hj⟩ := h.exists_coordinateMap_eq T
  obtain ⟨v, -, hv⟩ := h'.exists_isSimpleRoot_iff T hj hB hBT b
  let e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ) :=
    ((DistribMulAction.toAddEquiv X v).trans (AddEquiv.toMultiplicative.symm j)).toIntLinearEquiv
  have he : {α | T.IsSimpleRoot B α} = (fun i ↦ e (P.root i)) '' b.support := by
    ext α
    exact (hv α).trans (exists_congr fun i ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ (congrArg Multiplicative.toAdd h).symm, fun h ↦ (congrArg Multiplicative.ofAdd h).symm⟩)
  rw [he]
  exact ((b.linearIndepOn_root.map_injOn e.toLinearMap e.injective.injOn)).id_image

/-- **Conjugacy of pinnings.** Any two pinnings of a reductive group over an algebraically closed field are conjugate by
a point of the group, up to a renaming of the characters of the torus. -/
theorem HasRootDatum.exists_comapOfIso_innerConjugationIso_eq_reindex (h : HasRootDatum π P) (b : P.Base)
    (Q₁ Q₂ : Pinning K H r) :
    ∃ (g : WithConv (H →ₐ[K] K)) (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)),
      Q₁.comapOfIso (H.innerConjugationIso g) = Q₂.reindex φ := by
  obtain ⟨g, hgT, hgB⟩ := exists_conjugate_eq_and_conjugate_eq Q₁.torus.isMaximalTorus_definingIdeal
    Q₂.torus.isMaximalTorus_definingIdeal Q₁.isBorel Q₂.isBorel Q₁.borel_le_torus Q₂.borel_le_torus
  let Q := Q₁.comapOfIso (H.innerConjugationIso g)
  have hc (I : HopfIdeal K H) : I.comapOfSurjective (H.innerConjugationIso g).hom.hom
      (ConcreteCategory.bijective_of_isIso (H.innerConjugationIso g).hom).2 = I.conjugate g := by
    simp only [CommHopfAlgCat.innerConjugationIso_hom_hom, ← HopfIdeal.conjugate_eq_comapOfSurjective]
  have hQT : Q.torus.definingIdeal = Q₂.torus.definingIdeal := by
    rw [Pinning.comapOfIso_torus, SplitMaximalTorus.definingIdeal_comapOfIso, hc, hgT]
  have hQB : Q.borel = Q₂.borel := by rw [Pinning.comapOfIso_borel, hc, hgB]
  -- the two parametrizations of the torus differ by an isomorphism of the characters
  obtain ⟨j, hj⟩ := exists_reindexTorus_eq Q₂.torus.surjective Q.torus.surjective fun a ↦ by
    rw [← SplitMaximalTorus.mem_definingIdeal, ← SplitMaximalTorus.mem_definingIdeal, hQT]
  let φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ) := AddEquiv.toMultiplicative.symm j
  have hT : Q.torus = (Q₂.reindex φ).torus := by
    refine SplitMaximalTorus.ext (_root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_))
    refine (DFunLike.congr_fun hj a).symm.trans ((reindexTorus_apply ..).trans ?_)
    rw [Pinning.reindex_torus, SplitMaximalTorus.reindex_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply, SplitTorus.hom_characterCoordinateRingIso_hom]
    rfl
  obtain ⟨t, ht⟩ := Q.forall_exists_comapOfIso_innerConjugationIso_eq_iff.mpr
    (SplitMaximalTorus.simpleRootValues_surjective (h.linearIndepOn_isSimpleRoot b Q.torus Q.isBorel Q.borel_le_torus))
    (Q₂.reindex φ) hT (hQB.trans (Q₂.reindex_borel φ).symm)
  refine ⟨BialgHom.mapDomain Q.torus.coordinateMap.hom t * g, φ, ?_⟩
  rw [← ht, CommHopfAlgCat.innerConjugationIso_mul]
  exact (Pinning.comapOfIso_comapOfIso ..).symm

/-- **An inner automorphism that preserves a pinning is trivial**, also if it is only assumed to preserve the pinning up
to a renaming of the characters of the torus. The renaming belongs to the Weyl group and preserves the simple roots. -/
theorem HasRootDatum.innerConjugationIso_eq_refl (h : HasRootDatum π P) (b : P.Base) (Q : Pinning K H r)
    {g : WithConv (H →ₐ[K] K)} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hg : Q.comapOfIso (H.innerConjugationIso g) = Q.reindex φ) : H.innerConjugationIso g = Iso.refl H := by
  obtain ⟨π', j, h', hj⟩ := h.exists_coordinateMap_eq Q.torus
  have hj' : Q.torus.coordinateMap.hom = reindexTorus π' j := BialgHom.ext hj
  -- the action on the characters of the torus belongs to the Weyl group
  let u : MulAut (Multiplicative X) := (j.trans (AddEquiv.toMultiplicative φ)).trans j.symm
  have hT (a : H) : reindexTorus π' j (HopfAlgebra.pointConjugationAlgHom g a) =
      reindexTorus (reindexTorus π' j) (AddEquiv.toMultiplicative φ) a := by
    have h₁ := congrArg (fun Q' ↦ Q'.torus.coordinateMap.hom a) hg
    dsimp only at h₁
    rw [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
      SplitMaximalTorus.reindex_coordinateMap, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      SplitTorus.hom_characterCoordinateRingIso_hom, hj'] at h₁
    have hc : (H.innerConjugationIso g).hom.hom a = HopfAlgebra.pointConjugationAlgHom g a :=
      DFunLike.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom H g) a
    exact (congrArg (reindexTorus π' j) hc.symm).trans (h₁.trans (reindexTorus_apply ..).symm)
  have hu : u ∈ BialgHom.weylGroup π' h'.surjective := by
    refine (BialgHom.mem_weylGroup_iff ..).mpr ⟨g⁻¹, AlgHom.ext fun x ↦ ?_⟩
    rw [inv_inv]
    have h₂ := congrArg (MonoidAlgebra.domCongr K K j.symm) (hT x)
    simp only [← reindexTorus_apply] at h₂
    rw [reindexTorus_reindexTorus, reindexTorus_reindexTorus, reindexTorus_reindexTorus, j.self_trans_symm] at h₂
    rw [reindexTorus_apply, MonoidAlgebra.domCongr_refl, reindexTorus_apply] at h₂
    exact h₂
  obtain ⟨w, hw, hwu⟩ := h'.exists_smul_of_mem_weylGroup b hu
  have hwφ (x : X) : AddEquiv.toMultiplicative φ (j (Multiplicative.ofAdd x)) = j (Multiplicative.ofAdd (w • x)) :=
    (MulEquiv.symm_apply_eq _).mp (hwu x)
  -- it preserves the simple roots, so it is trivial
  obtain ⟨v, -, hsimple⟩ := h'.exists_isSimpleRoot_iff_mem_support_map Q.torus hj Q.isBorel Q.borel_le_torus b
  have hb : w ∈ (b.map v).basedAut := by
    refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
    have hα := (hsimple (j (Multiplicative.ofAdd (P.root i))).toAdd).mpr ⟨i, hi, rfl⟩
    have hφα := (Q.isSimpleRoot_reindex_iff φ (φ (j (Multiplicative.ofAdd (P.root i))).toAdd)).mpr
      (by rwa [φ.symm_apply_apply])
    rw [← hg, Q.isSimpleRoot_comapOfIso_iff] at hφα
    obtain ⟨i', hi', hi''⟩ := (hsimple _).mp hφα
    have h₃ : w • P.root i = P.root i' :=
      congrArg Multiplicative.toAdd (j.injective ((hwφ (P.root i)).symm.trans hi''))
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul] at h₃
    exact P.root.injective h₃ ▸ hi'
  have := b.isReduced
  have hw₁ : w = 1 := Subgroup.disjoint_def.mp
    (RootPairing.Base.isComplement'_weylGroup_basedAut (b.map v)).disjoint hw hb
  have hφ : φ = AddEquiv.refl _ := by
    refine AddEquiv.ext fun x ↦ ?_
    have h₃ := hwφ (j.symm (Multiplicative.ofAdd x)).toAdd
    rw [hw₁, one_smul, ofAdd_toAdd, j.apply_symm_apply] at h₃
    exact congrArg Multiplicative.toAdd h₃
  rw [hφ, Pinning.reindex_refl] at hg
  exact h'.eq_refl_of_comapOfIso_eq b Q hj hg

end Functoriality
