/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.BorelDimension
import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Ported.TauCeti.RegularCocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# A criterion for a split torus to be maximal

Let `S` be a closed split torus of rank `r` in a connected reductive group `G` over a field `k`. If the vectors of the
Lie algebra of `G` that are fixed by `S` form a space of dimension `r`, then `S` is a split maximal torus of `G`
(`Functoriality.exists_splitMaximalTorus_of_finrank_eq`). The converse is
`Functoriality.SplitMaximalTorus.finrank_lieSubalgebra_definingIdeal` together with
`Functoriality.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`. The field is arbitrary.

*Proof.* The centralizer `C` of `S` in `G` is smooth and connected, and its Lie algebra is the space of fixed vectors.
It contains `S`, whose Lie algebra has the dimension `r`. So `C = S`
(`Functoriality.centralizerHopfIdeal_eq_kerOfSurjective`). A torus that contains `S` is commutative, so it is contained
in `C = S`. The hypotheses are stable under extensions of the field, so the same is true over every algebraically closed
extension of `k`.

## References

* A. Borel, *Linear Algebraic Groups* (1991), §§8, 11, 13.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

universe u

/-- Let a diagonalizable group act on an affine group `G` over a field by conjugation through a homomorphism to `G`. A
commutative closed subgroup of `G` that contains the image of the diagonalizable group is contained in its
centralizer. -/
theorem BialgHom.centralizerHopfIdeal_le_of_isCocomm {R : Type u} [Field R] {H : Type u} [CommRing H] [HopfAlgebra R H]
    {X : Type u} [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X) {J : HopfIdeal R H}
    [Coalgebra.IsCocomm R (H ⧸ J.toIdeal)] (h : J.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom) :
    π.centralizerHopfIdeal ≤ J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal
  let π' := Bialgebra.Quotient.liftBialgHom J.toIdeal π h
  have hπ : π'.comp q = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
  have key := (π.centralizerHopfIdeal_le_ker_iff (toConv q.toAlgHom)).mpr fun B _ _ φ t ↦ by
    have h1 : BialgHom.mapDomain π t = BialgHom.mapDomain q (BialgHom.mapDomain π' t) := by
      rw [← hπ, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    have h2 : AlgHom.mapValue φ (toConv q.toAlgHom) = BialgHom.mapDomain q (toConv φ) := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    rw [h1, h2]
    exact (Commute.all _ _).map (BialgHom.mapDomain q)
  rw [← HopfIdeal.toIdeal_le_toIdeal]
  exact fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (key hx)

namespace Functoriality

/-- A closed subgroup whose coordinate ring is that of a split torus is a split torus. -/
private theorem splitTorus_quotient_kerOfSurjective {L : Type u} [CommRing L] {A : CommHopfAlgCat.{u} L}
    [Algebra.FiniteType L A] {r : ℕ}
    (π : A ⟶ CommHopfAlgCat.of L (MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
    (hπ : Function.Surjective π.hom) :
    splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of L A)
      (HopfIdeal.kerOfSurjective π.hom hπ)) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  exact ⟨r, ⟨ObjectProperty.isoMk _ (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso π hπ).symm⟩⟩

/-- Let `S` be a closed split torus of rank `r` in a smooth connected affine group over a field. If the vectors of the
Lie algebra that are fixed by `S` form a space of dimension `r`, then `S` is its own centralizer. -/
theorem centralizerHopfIdeal_eq_kerOfSurjective {L : Type u} [Field L] {A : CommHopfAlgCat.{u} L}
    [Algebra.FiniteType L A] [Algebra.Smooth L A] (hA : geometricallyConnectedCommHopfAlgProperty L A) {r : ℕ}
    (π : A ⟶ CommHopfAlgCat.of L (MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
    (hπ : Function.Surjective π.hom) (h : Module.finrank L (Derivation.adjointWeightSpace π.hom 1) = r) :
    π.hom.centralizerHopfIdeal = HopfIdeal.kerOfSurjective π.hom hπ := by
  have := hA.connectedSpace
  have : Algebra.Smooth L (A ⧸ (HopfIdeal.kerOfSurjective π.hom hπ).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp ((splitTorus_quotient_kerOfSurjective π hπ).torus L _).smooth
  have hle := BialgHom.centralizerHopfIdeal_le_kerOfSurjective π.hom hπ
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (geometricallyConnectedCommHopfAlgProperty_quotient_centralizerHopfIdeal π.hom) hle ?_
  refine (Submodule.eq_of_le_of_finrank_eq (HopfIdeal.lieSubalgebra_antitone (B := L) hle) ?_).ge
  have h1 : Module.finrank L (π.hom.centralizerHopfIdeal.lieSubalgebra (B := L)).toSubmodule = r := by
    rw [BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule]
    exact (LinearEquiv.finrank_map_eq _ _).trans h
  refine Eq.trans ?_ h1.symm
  beta_reduce
  rw [BialgHom.lieSubalgebra_kerOfSurjective]
  refine (LinearMap.finrank_range_of_inj (f := (derivationCompLieHom (B := L) π.hom).toLinearMap)
    (derivationCompLieHom_injective_of_surjective _ hπ)).trans ?_
  rw [Module.finrank_eq_card_basis (SplitTorus.tangentBasis (R := L) (B := L) (I := ULift.{u} (Fin r)))]
  simp

/-- **A criterion for maximal tori.** Let `S` be a closed split torus of rank `r` in a connected reductive group over an
arbitrary field. If the vectors of the Lie algebra that are fixed by `S` form a space of dimension `r`, then `S` is a
split maximal torus. -/
theorem exists_splitMaximalTorus_of_finrank_eq {L : Type u} [Field L] {A : CommHopfAlgCat.{u} L}
    [Algebra.FiniteType L A] (hA : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.of L A)) {r : ℕ}
    (π : A →ₐc[L] MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (hπ : Function.Surjective π)
    (h : Module.finrank L (Derivation.adjointWeightSpace π 1) = r) :
    ∃ S : SplitMaximalTorus L A r, S.coordinateMap.hom = π := by
  let p : A ⟶ CommHopfAlgCat.of L (MonoidAlgebra L (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := CommHopfAlgCat.ofHom π
  refine ⟨⟨p, hπ, fun F _ _ _ ↦ ?_⟩, rfl⟩
  -- the torus over the algebraically closed field
  let e := DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso L F (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let q : CommHopfAlgCat.baseChange (K := F) A ⟶
      CommHopfAlgCat.of F (MonoidAlgebra F (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    CommHopfAlgCat.baseChangeMap (K := F) p ≫ e.hom
  have hq : Function.Surjective q.hom := by
    rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso _).2.comp (CommHopfAlgCat.baseChangeMap_surjective _ hπ)
  have hker : CommHopfAlgCat.baseChangeHopfIdeal (K := F) (HopfIdeal.kerOfSurjective p.hom hπ) =
      HopfIdeal.kerOfSurjective q.hom hq :=
    (HopfIdeal.map_id _).symm.trans (CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective (Iso.refl _) e hπ hq
      (by rw [Iso.refl_inv, Category.id_comp]))
  have hF := hA.baseChange (K := F)
  have : Algebra.Smooth F (F ⊗[L] A) := hF.smooth
  have hC := centralizerHopfIdeal_eq_kerOfSurjective (A := CommHopfAlgCat.baseChange (K := F) A)
    hF.geometricallyConnected q hq (by
      refine (Derivation.finrank_adjointWeightSpace_baseChange π _ (fun a ↦ ?_) 1).trans h
      rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
        DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
        one_smul]
      rfl)
  rw [hker]
  refine (HopfIdeal.isMaximalTorus_iff _ _ _).2
    ⟨(splitTorus_quotient_kerOfSurjective q hq).torus F _, fun J hJ hle ↦ ?_⟩
  have : Coalgebra.IsCocomm F ((CommHopfAlgCat.baseChange (K := F) A) ⧸ J.toIdeal) := hJ.isCocomm F _
  rw [← hC]
  exact q.hom.centralizerHopfIdeal_le_of_isCocomm fun x hx ↦ (HopfIdeal.mem_kerOfSurjective _ hq).1 (hle hx)

end Functoriality
