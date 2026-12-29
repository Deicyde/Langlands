/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import Functoriality.Lemmas.AbsoluteRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Lemmas.PinningRootDatum
import Functoriality.Lemmas.RootDatumConjugacy
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Pinned forms and absolute root data

A pinned form `P` of a reductive group `H` over `F` and absolute root data `D` of `H` both describe the Galois action on
the based root datum of `H`. The pinned form does it through the characters of the torus of a split pinned group, the
absolute root data through the characters of a maximal torus of `H` over `F` and a base. This file shows that the two
descriptions agree.

* `PinnedForm.exists_characterEquiv`: there is an isomorphism of the character lattice of the pinned torus with the
  character lattice of `D` that is induced by conjugation by a point of `H` over the algebraic closure. It carries the
  simple roots of the pinning to the simple roots of `D`, and the action of the Galois group on the pinned torus to
  `D.galoisAction`.
* `PinnedForm.action_eq_one`: a Galois automorphism that acts trivially on the based root datum acts trivially on the
  split group of the pinned form.

*Proof.* Over the algebraic closure the two tori are conjugate by a point `g`. The simple roots of the Borel subgroup of
the pinning are a base of the root datum, so after a change by an element of the Weyl group they correspond to the given
base. The two Galois actions on the characters differ by the element of the Weyl group that belongs to the point
`g⁻¹ · σ⁻¹(g)` (`ActsThrough.mem_weylGroup`). The action of the pinned form preserves the simple roots, and
`D.galoisAction σ` is the only automorphism of the root datum in this coset of the Weyl group that preserves the base.
For the second statement we use that a pinned automorphism that is trivial on the torus is trivial
(`HasRootDatum.eq_refl_of_comapOfIso_eq`).

The results hold in every characteristic.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

namespace PinnedForm

variable {k F : Type} [Field k] [Field F] [Algebra k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H)

/-! ### The pinned torus -/

/-- **The torus of a pinned form over the algebraic closure**, as a subgroup of `H`: the restriction of functions from
`H` to the torus of the pinning of the split group. -/
noncomputable def pinnedTorus :
    AlgebraicClosure F ⊗[F] H.obj →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (ULift.{0} (Fin P.rank) →₀ ℤ)) :=
  BialgHom.comp (P.pinning.torus.baseChange (AlgebraicClosure F)).coordinateMap.hom P.equiv.symm.toBialgHom

/-- The restriction to the pinned torus of a function that comes from the split group. -/
theorem pinnedTorus_equiv (y : AlgebraicClosure F ⊗[k] P.split) :
    P.pinnedTorus (P.equiv y) = (P.pinning.torus.baseChange (AlgebraicClosure F)).coordinateMap.hom y :=
  congrArg (P.pinning.torus.baseChange (AlgebraicClosure F)).coordinateMap.hom (P.equiv.symm_apply_apply y)

/-- The pinned torus is a closed subgroup. -/
theorem pinnedTorus_surjective : Function.Surjective (P.pinnedTorus :) :=
  (P.pinning.torus.baseChange (AlgebraicClosure F)).surjective.comp P.equiv.symm.surjective

/-- The pinned torus is a maximal torus of `H` over the algebraic closure. -/
theorem isMaximalTorus_pinnedTorus :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure F) (_root_.CommHopfAlgCat.of (AlgebraicClosure F)
      (AlgebraicClosure F ⊗[F] H.obj)) (HopfIdeal.kerOfSurjective (P.pinnedTorus :) P.pinnedTorus_surjective) := by
  have h := HopfIdeal.IsMaximalTorus.comapOfIso (H := FiniteTypeCommHopfAlgCat.baseChange H)
    (K := FiniteTypeCommHopfAlgCat.baseChange (FiniteTypeCommHopfAlgCat.of k P.split))
    (P.pinning.torus.maximal (AlgebraicClosure F))
    (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk P.equiv.symm))
  convert h using 1
  refine HopfIdeal.ext fun x ↦ (HopfIdeal.mem_kerOfSurjective ..).trans ?_
  refine Iff.trans ?_ (HopfIdeal.mem_comapOfSurjective (R := AlgebraicClosure F)).symm
  rw [← SplitMaximalTorus.definingIdeal_eq_kerOfSurjective, ← SplitMaximalTorus.definingIdeal_baseChange]
  exact ((P.pinning.torus.baseChange (AlgebraicClosure F)).mem_definingIdeal _).symm

/-- The functions on `H` over the algebraic closure are spanned by the functions on the split group. -/
theorem span_range_equiv_one_tmul :
    Submodule.span (AlgebraicClosure F) (Set.range fun s : P.split ↦ P.equiv (1 ⊗ₜ s)) = ⊤ := by
  have h := congrArg (Submodule.map (P.equiv : AlgebraicClosure F ⊗[k] P.split ≃ₗ[AlgebraicClosure F]
    AlgebraicClosure F ⊗[F] H.obj).toLinearMap) (span_one_tmul_eq_top (X := (_root_.id : P.split → P.split)) (by simp))
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at h

variable {P} {σ : Field.absoluteGaloisGroup F}
  {φ : (ULift.{0} (Fin P.rank) →₀ ℤ) ≃+ (ULift.{0} (Fin P.rank) →₀ ℤ)}

/-- The action of a Galois automorphism on the functions on the split group and on the characters of its torus. -/
private theorem coordinateMap_action (hφ : P.pinning.comapOfIso (P.action σ).asIso = P.pinning.reindex φ)
    (s : P.split) : P.pinning.torus.coordinateMap.hom ((P.action σ).asIso.hom.hom s) =
      MonoidAlgebra.domCongr k k (AddEquiv.toMultiplicative φ) (P.pinning.torus.coordinateMap.hom s) := by
  have h := congrArg (fun Q ↦ Q.torus.coordinateMap.hom s) hφ
  dsimp only at h
  rw [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
    SplitMaximalTorus.reindex_coordinateMap] at h
  refine h.trans ?_
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, SplitTorus.hom_characterCoordinateRingIso_hom]
  rfl

/-- The Galois group permutes the simple roots of the pinning. -/
private theorem isSimpleRoot_apply_iff (hφ : P.pinning.comapOfIso (P.action σ).asIso = P.pinning.reindex φ)
    (α : ULift.{0} (Fin P.rank) →₀ ℤ) :
    P.pinning.torus.IsSimpleRoot P.pinning.borel (φ α) ↔ P.pinning.torus.IsSimpleRoot P.pinning.borel α := by
  rw [← P.pinning.isSimpleRoot_comapOfIso_iff (P.action σ).asIso, hφ, Pinning.isSimpleRoot_reindex_iff,
    AddEquiv.symm_apply_apply]

/-- An automorphism of the algebraic closure over `F` fixes the coefficients in the constants. -/
private theorem domCongr_mapRingHom_mapAlgHom {M : Type} [CommGroup M]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (φ : M ≃* M) (z : MonoidAlgebra k M) :
    MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F) φ
        (MonoidAlgebra.mapRingHom M (σ : AlgebraicClosure F →+* AlgebraicClosure F)
          (MonoidAlgebra.mapAlgHom M (Algebra.ofId k (AlgebraicClosure F)) z)) =
      MonoidAlgebra.mapAlgHom M (Algebra.ofId k (AlgebraicClosure F)) (MonoidAlgebra.domCongr k k φ z) := by
  ext
  simp [Algebra.ofId_apply, IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]

/-- **The Galois group acts on the pinned torus through its action on the characters of the pinning.** -/
theorem actsThrough_pinnedTorus (hφ : P.pinning.comapOfIso (P.action σ).asIso = P.pinning.reindex φ) :
    ActsThrough (F := F) (A := H.obj) (Field.absoluteGaloisGroup.toAlgEquiv σ) (P.pinnedTorus :)
      (AddEquiv.toMultiplicative φ) := by
  refine actsThrough_of_span P.span_range_equiv_one_tmul ?_
  rintro _ ⟨s, rfl⟩
  have h : Field.absoluteGaloisGroup.toAlgEquiv σ • P.equiv (1 ⊗ₜ s) =
      P.equiv (1 ⊗ₜ (P.action σ).asIso.hom.hom s) := P.smul_equiv σ s
  rw [h, pinnedTorus_equiv, pinnedTorus_equiv, SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul,
    SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul, coordinateMap_action hφ,
    ← domCongr_mapRingHom_mapAlgHom (Field.absoluteGaloisGroup.toAlgEquiv σ)]

/-! ### The comparison with absolute root data -/

variable (P) {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- The split group of a pinned form is connected over the algebraic closure. -/
private theorem connectedSpace_baseChange_split : ConnectedSpace (PrimeSpectrum (AlgebraicClosure F ⊗[k] P.split)) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace (AlgebraicClosure F) _).mp
    (P.pinning.reductive.fiber (AlgebraicClosure F)).geometricallyConnected

/-- The root datum of absolute root data as a root datum of the split group, after conjugation by a point. -/
private theorem hasRootDatum_split
    (g : WithConv (AlgebraicClosure F ⊗[F] H.obj →ₐ[AlgebraicClosure F] AlgebraicClosure F)) :
    HasRootDatum (((torusCoordinate D).comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom).comp
      P.equiv.toBialgHom) D.rootDatum :=
  ((hasRootDatum_torusCoordinate D).comp_bialgEquiv (HopfAlgebra.pointConjugationBialgEquiv g)).comp_bialgEquiv P.equiv

/-- The torus of the pinning and the torus of absolute root data, as subgroups of the split group. -/
private theorem coordinateMap_baseChange_eq
    {g : WithConv (AlgebraicClosure F ⊗[F] H.obj →ₐ[AlgebraicClosure F] AlgebraicClosure F)}
    {j : Multiplicative X ≃* Multiplicative (ULift.{0} (Fin P.rank) →₀ ℤ)}
    (hj : ∀ x, reindexTorus (torusCoordinate D) j (HopfAlgebra.pointConjugationAlgHom g x) = P.pinnedTorus x)
    (a : AlgebraicClosure F ⊗[k] P.split) :
    (P.pinning.baseChange (AlgebraicClosure F)).torus.coordinateMap.hom a =
      reindexTorus (((torusCoordinate D).comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom).comp
        P.equiv.toBialgHom) j a := by
  have hc : HopfAlgebra.pointConjugationBialgEquiv g (P.equiv a) = HopfAlgebra.pointConjugationAlgHom g (P.equiv a) :=
    DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) _
  refine Eq.trans ?_ ((hj (P.equiv a)).symm.trans (congrArg (reindexTorus (torusCoordinate D) j) hc.symm))
  rw [pinnedTorus_equiv, Pinning.baseChange_torus]

/-- The comparison of the tori and of the simple roots. -/
private theorem exists_characterEquiv_aux :
    ∃ e : (ULift.{0} (Fin P.rank) →₀ ℤ) ≃+ X,
      (∃ g : WithConv (AlgebraicClosure F ⊗[F] H.obj →ₐ[AlgebraicClosure F] AlgebraicClosure F),
        ∀ x, reindexTorus (torusCoordinate D) (AddEquiv.toMultiplicative e.symm)
          (HopfAlgebra.pointConjugationAlgHom g x) = P.pinnedTorus x) ∧
      ∀ α, P.pinning.torus.IsSimpleRoot P.pinning.borel α ↔ ∃ i ∈ D.base.support, D.rootDatum.root i = e α := by
  have := D.finite_index
  have := P.connectedSpace_baseChange_split
  have hD := hasRootDatum_torusCoordinate D
  obtain ⟨g, j, hj⟩ := exists_reindexTorus_pointConjugation_eq hD.surjective P.pinnedTorus_surjective
    hD.isMaximalTorus P.isMaximalTorus_pinnedTorus
  let Q := P.pinning.baseChange (AlgebraicClosure F)
  obtain ⟨v, hv, hsimple⟩ := (hasRootDatum_split P D g).exists_isSimpleRoot_iff Q.torus
    (coordinateMap_baseChange_eq P D hj) Q.isBorel Q.borel_le_torus D.base
  -- the element `v` of the Weyl group is induced by a point `n`
  obtain ⟨n, hn⟩ := hD.exists_pointConjugation_of_mem_weylGroup (inv_mem hv)
  let e : (ULift.{0} (Fin P.rank) →₀ ℤ) ≃+ X :=
    ((DistribMulAction.toAddEquiv X v).trans (AddEquiv.toMultiplicative.symm j)).symm
  have he (α) : e α = v⁻¹ • (j.symm (Multiplicative.ofAdd α)).toAdd := rfl
  refine ⟨e, ⟨g * n, fun x ↦ ?_⟩, fun α ↦ ?_⟩
  · let u := MulDistribMulAction.toMulAut D.rootDatum.Aut (Multiplicative X)
    have hu : (u v⁻¹).trans (AddEquiv.toMultiplicative e.symm) = j :=
      MulEquiv.ext fun m ↦ congrArg j (smul_inv_smul v m)
    rw [HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply, reindexTorus_apply, hn, ← reindexTorus_apply,
      ← reindexTorus_apply, reindexTorus_reindexTorus, hu, hj]
  · refine (P.pinning.isSimpleRoot_baseChange_iff (AlgebraicClosure F) α).symm.trans ((hsimple α).trans ?_)
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    rw [he, eq_inv_smul_iff, ← MulEquiv.symm_apply_eq]
    exact ⟨fun h ↦ (congrArg Multiplicative.toAdd h).symm, fun h ↦ (congrArg Multiplicative.ofAdd h).symm⟩

/-- **A pinned form and absolute root data have the same based root datum with Galois action.** There is an isomorphism
`e` of the character lattice of the pinned torus with the character lattice of the absolute root data that is induced by
conjugation by a point `g` of `H` over the algebraic closure, which carries the one torus to the other. It carries the
simple roots of the pinning to the simple roots of the root datum. If a Galois automorphism `σ` acts on the characters
of the pinned torus by `φ`, then `e` carries `φ` to the action of `σ` on the based root datum. -/
theorem exists_characterEquiv :
    ∃ e : (ULift.{0} (Fin P.rank) →₀ ℤ) ≃+ X,
      (∃ g : WithConv (AlgebraicClosure F ⊗[F] H.obj →ₐ[AlgebraicClosure F] AlgebraicClosure F),
        ∀ x, reindexTorus (torusCoordinate D) (AddEquiv.toMultiplicative e.symm)
          (HopfAlgebra.pointConjugationAlgHom g x) = P.pinnedTorus x) ∧
      (∀ α, P.pinning.torus.IsSimpleRoot P.pinning.borel α ↔ ∃ i ∈ D.base.support, D.rootDatum.root i = e α) ∧
      ∀ σ φ, P.pinning.comapOfIso (P.action σ).asIso = P.pinning.reindex φ →
        ∀ x, e (φ x) = D.galoisAction σ • e x := by
  obtain ⟨e, ⟨g, hg⟩, hsimple⟩ := exists_characterEquiv_aux P D
  refine ⟨e, ⟨g, hg⟩, hsimple, fun σ φ hφ x ↦ ?_⟩
  -- the two actions differ by an element of the Weyl group
  have := D.finite_index
  have hG := D.reductive.baseChange (K := AlgebraicClosure F)
  have := hG.smooth
  have := (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace (AlgebraicClosure F) _).mp
    hG.geometricallyConnected
  obtain ⟨w, hw, hwu⟩ := (hasRootDatum_torusCoordinate D).exists_smul_of_mem_weylGroup D.base
    ((actsThrough_torusCoordinate D σ).mem_weylGroup (actsThrough_pinnedTorus hφ) (torusCoordinate_surjective D) hg)
  have hwx (x) : e (φ x) = (D.torusGaloisAction σ * w) • e x := by
    have h := (MulEquiv.symm_apply_eq _).mp ((MulEquiv.trans_apply ..).symm.trans (hwu (e x)))
    refine (congrArg (fun y ↦ e (φ y)) (e.symm_apply_apply x)).symm.trans ((congrArg Multiplicative.toAdd h).trans ?_)
    rw [mul_smul]
    rfl
  -- the automorphism of the root datum that corresponds to `φ` preserves the base
  have hδ : D.torusGaloisAction σ * w ∈ D.base.basedAut := by
    refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_
    obtain ⟨i', hi', h⟩ := (hsimple _).mp ((isSimpleRoot_apply_iff hφ (e.symm (D.rootDatum.root i))).mpr
      ((hsimple _).mpr ⟨i, hi, (e.apply_symm_apply _).symm⟩))
    rw [hwx, e.apply_symm_apply, ← RootPairing.Equiv.root_indexEquiv_eq_smul] at h
    exact D.rootDatum.root.injective h ▸ hi'
  rw [hwx, (D.galoisAction_eq_iff hδ).mpr ⟨_, RootPairing.weylGroup_normal.conj_mem w hw (D.torusGaloisAction σ),
    inv_mul_cancel_right _ _⟩]

variable {D} in
/-- **A Galois automorphism that acts trivially on the based root datum acts trivially on the split group** of a pinned
form. -/
theorem action_eq_one (hσ : D.galoisAction σ = 1) : P.action σ = 1 := by
  obtain ⟨φ, hφ⟩ := P.exists_reindex σ
  obtain ⟨e, ⟨g, hg⟩, -, he⟩ := P.exists_characterEquiv D
  obtain rfl : φ = AddEquiv.refl _ := AddEquiv.ext fun x ↦ e.injective <| by
    rw [he σ φ hφ, hσ, one_smul]
    rfl
  rw [Pinning.reindex_refl] at hφ
  -- the automorphism fixes the pinning over the algebraic closure, so it is the identity there
  have := D.finite_index
  have := P.connectedSpace_baseChange_split
  have hθ := (hasRootDatum_split P D g).eq_refl_of_comapOfIso_eq D.base
    (P.pinning.baseChange (AlgebraicClosure F)) (coordinateMap_baseChange_eq P D hg)
    ((P.pinning.baseChange_comapOfIso (AlgebraicClosure F) (P.action σ).asIso).symm.trans (by rw [hφ]))
  -- the functions on the split group over the constants embed into the functions over the algebraic closure
  refine Aut.ext (Iso.ext (_root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun s ↦ ?_)))
  have h := congrArg (fun θ ↦ θ.hom.hom (1 ⊗ₜ s)) hθ
  dsimp only at h
  rw [Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map, CommHopfAlgCat.baseChangeMap_apply_tmul] at h
  exact Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective k (AlgebraicClosure F)) h

end PinnedForm

end Functoriality
