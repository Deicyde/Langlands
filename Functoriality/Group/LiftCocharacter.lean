/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Functoriality.Group.DiagonalizableLift
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Lifting cocharacters from the special fibre

Let `O` be a complete noetherian local ring, for example a complete discrete valuation ring, with the residue field `κ`,
and let `𝒢 = Spec A` be a smooth affine group over `O`. This file compares the cocharacters `ψ : 𝔾ₘ → 𝒢` over `O` with
the cocharacters of the special fibre `𝒢_κ`. As everywhere, `ψ` is given by a homomorphism of bialgebras
`ψ : A →ₐc[O] LaurentPolynomial O`. We call its base change `ψ.baseChangeCocharacter κ` its reduction.

## Main results

* `exists_lift_cocharacter`: every cocharacter of `𝒢_κ` is the reduction of a cocharacter of `𝒢`.
* `exists_conjCocharacter_eq`: two cocharacters of `𝒢` with the same reduction are conjugate by an element of the kernel
  of `𝒢(O) → 𝒢(κ)`.
* `eq_trivialCocharacter_of_baseChangeCocharacter_eq`: a cocharacter with a trivial reduction is trivial.
* `baseChangeCocharacter_injective_of_isCocomm`: cocharacters of a commutative group are determined by their reductions.
* `isCentralPoint_baseChangeCocharacter_iff`: a cocharacter is central if and only if its reduction is central.
* `splitTorusCommHopfAlgProperty_of_specialFiber`: `𝒢` is a split torus if its special fibre is a split torus.

The last two results need the condition that the coordinate ring `A` is separated: `⋂ n, 𝔪 ^ n • A = 0` for the maximal
ideal `𝔪` of `O`. This holds if the generic fibre is geometrically connected (`isHausdorff_of_geometricallyConnected`),
because then `A` is a domain. So it holds for a smooth model of a connected group (`isHausdorff_coord`), and we get:

* `isCentralPoint_of_hasConnectedFibers`: a cocharacter of a smooth model with connected fibres is central if its
  reduction is central.
* `splitTorusCommHopfAlgProperty_quotient_leviDefiningHopfIdeal`: the centralizer `Z(ψ)` of a cocharacter `ψ` is a split
  torus if the centralizer of its reduction is a split torus.

Central cocharacters are those with `Z(ψ) = 𝒢` (`leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint`). A common proof of
the statement on central cocharacters compares the dimensions of the fibres of the smooth group `Z(ψ)`. We do not need
dimensions.

## The proofs

`𝔾ₘ` is the diagonalizable group with the character group `ℤ`. All results are special cases of those of
`Functoriality.Group.DiagonalizableLift`, where the proofs are explained. The library writes the coordinate ring of
`𝔾ₘ` as the ring of Laurent polynomials, and the coordinate rings of diagonalizable groups as group algebras of
multiplicative groups. So most of the work in this file is the translation (`toDiagonalizable`).

## References

* [SGA3] M. Demazure, A. Grothendieck, *Schémas en groupes*, Exposé IX.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

/-! ### Cocharacters as homomorphisms from a diagonalizable group -/

section Diagonalizable

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- A cocharacter `𝔾ₘ → Spec H`, as a homomorphism from the diagonalizable group with the character group `ℤ`. -/
private noncomputable def toDiagonalizable (ψ : H →ₐc[R] LaurentPolynomial R) :
    H →ₐc[R] MonoidAlgebra R (Multiplicative ℤ) :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp ψ

/-- `toDiagonalizable` is injective. -/
private theorem toDiagonalizable_injective : Function.Injective (toDiagonalizable (R := R) (H := H)) := by
  intro ψ ψ' h
  ext a : 1
  exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective (DFunLike.congr_fun h a)

/-- `toDiagonalizable` is surjective. -/
private theorem toDiagonalizable_surjective : Function.Surjective (toDiagonalizable (R := R) (H := H)) := by
  refine fun ψ ↦ ⟨(AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp ψ, ?_⟩
  ext a : 1
  exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).apply_symm_apply (ψ a)

/-- `toDiagonalizable` commutes with base change. -/
private theorem toDiagonalizable_baseChangeCocharacter (S : Type*) [CommRing S] [Algebra R S]
    (ψ : H →ₐc[R] LaurentPolynomial R) :
    toDiagonalizable (ψ.baseChangeCocharacter S) = (toDiagonalizable ψ).monoidAlgebraBaseChange S := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ ?_))
  ext n
  refine (BialgHom.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul S ψ a n).trans ?_
  simp [toDiagonalizable, Algebra.ofId_apply]

/-- Cocharacters with the same base change, as homomorphisms from the diagonalizable group. -/
private theorem toDiagonalizable_monoidAlgebraBaseChange_eq {S : Type*} [CommRing S] [Algebra R S]
    {ψ ψ' : H →ₐc[R] LaurentPolynomial R} (h : ψ.baseChangeCocharacter S = ψ'.baseChangeCocharacter S) :
    (toDiagonalizable ψ).monoidAlgebraBaseChange S = (toDiagonalizable ψ').monoidAlgebraBaseChange S := by
  rw [← toDiagonalizable_baseChangeCocharacter, h, toDiagonalizable_baseChangeCocharacter]

variable (R H) in
/-- `toDiagonalizable` takes the trivial cocharacter to the trivial homomorphism. -/
private theorem toDiagonalizable_trivialCocharacter : toDiagonalizable (trivialCocharacter R H) =
    (Bialgebra.unitBialgHom R (MonoidAlgebra R (Multiplicative ℤ))).comp (Bialgebra.counitBialgHom R H) := by
  ext a : 1
  exact AlgHomClass.commutes (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ) (Coalgebra.counit (R := R) a)

/-- A cocharacter is central if and only if `toDiagonalizable` takes it to a central homomorphism. -/
private theorem isCentralPoint_toDiagonalizable_iff {ψ : H →ₐc[R] LaurentPolynomial R} :
    HopfAlgebra.IsCentralPoint (toConv (toDiagonalizable ψ).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv ψ.toAlgHom) := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  have h₁ : AlgHom.mapValue e.toBialgHom.toAlgHom (toConv ψ.toAlgHom) = toConv (toDiagonalizable ψ).toAlgHom :=
    AlgHom.mapValue_apply _ _
  have h₂ : AlgHom.mapValue e.symm.toBialgHom.toAlgHom (toConv (toDiagonalizable ψ).toAlgHom) = toConv ψ.toAlgHom :=
    (AlgHom.mapValue_apply _ _).trans (ofConv_injective (AlgHom.ext fun a ↦ e.symm_apply_apply (ψ a)))
  exact ⟨fun h ↦ h₂ ▸ h.mapValue _, fun h ↦ h₁ ▸ h.mapValue _⟩

/-- A cocharacter `ψ` is central if and only if its centralizer `Z(ψ)` is the whole group. -/
theorem leviDefiningHopfIdeal_eq_bot_iff_isCentralPoint {ψ : H →ₐc[R] LaurentPolynomial R} :
    Cocharacter.leviDefiningHopfIdeal ψ = ⊥ ↔ HopfAlgebra.IsCentralPoint (toConv ψ.toAlgHom) := by
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal, BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint]
  exact isCentralPoint_toDiagonalizable_iff

end Diagonalizable

/-! ### Cocharacters over a local ring -/

section Local

variable {O A : Type*} [CommRing O] [IsLocalRing O] [CommRing A] [HopfAlgebra O A]

variable (O) in
/-- The kernel of `O → κ` is the maximal ideal. -/
private theorem ker_algebraMap_residueField : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O := by
  rw [ResidueField.algebraMap_eq, ker_residue]

/-- **Cocharacters of the special fibre lift.** Let `O` be a complete noetherian local ring with the residue field `κ`,
and let `𝒢 = Spec A` be a smooth affine group over `O`. Then every cocharacter of the special fibre `𝒢_κ` is the
reduction of a cocharacter of `𝒢`. -/
theorem exists_lift_cocharacter [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra.Smooth O A]
    (φ : ResidueField O ⊗[O] A →ₐc[ResidueField O] LaurentPolynomial (ResidueField O)) :
    ∃ ψ : A →ₐc[O] LaurentPolynomial O, ψ.baseChangeCocharacter (ResidueField O) = φ := by
  have : IsAdicComplete (RingHom.ker (algebraMap O (ResidueField O))) O := by rwa [ker_algebraMap_residueField]
  obtain ⟨ψ, hψ⟩ := exists_monoidAlgebraBaseChange_eq (R := O) residue_surjective (toDiagonalizable φ)
  obtain ⟨ψ, rfl⟩ := toDiagonalizable_surjective ψ
  exact ⟨ψ, toDiagonalizable_injective ((toDiagonalizable_baseChangeCocharacter _ ψ).trans hψ)⟩

/-- **Lifts of a cocharacter are conjugate.** Let `O` be a complete local ring with the residue field `κ`, and let
`𝒢 = Spec A` be a smooth affine group over `O`. If two cocharacters `ψ` and `ψ'` of `𝒢` have the same reduction, then
`ψ' = g ψ g⁻¹` for an element `g` of the kernel of `𝒢(O) → 𝒢(κ)`. -/
theorem exists_conjCocharacter_eq [IsAdicComplete (maximalIdeal O) O] [Algebra.Smooth O A]
    {ψ ψ' : A →ₐc[O] LaurentPolynomial O}
    (h : ψ.baseChangeCocharacter (ResidueField O) = ψ'.baseChangeCocharacter (ResidueField O)) :
    ∃ g ∈ HopfAlgebra.congruenceSubgroup O A (maximalIdeal O), ψ.conjCocharacter g = ψ' := by
  have : IsAdicComplete (RingHom.ker (algebraMap O (ResidueField O))) O := by rwa [ker_algebraMap_residueField]
  obtain ⟨g, hg, hg'⟩ := exists_comp_pointConjugationBialgEquiv_eq (toDiagonalizable_monoidAlgebraBaseChange_eq h)
  refine ⟨g, by rwa [← ker_algebraMap_residueField], toDiagonalizable_injective ?_⟩
  rw [BialgHom.conjCocharacter_def]
  exact hg'

/-- **A cocharacter with a trivial reduction is trivial.** -/
theorem eq_trivialCocharacter_of_baseChangeCocharacter_eq [IsHausdorff (maximalIdeal O) O]
    {ψ : A →ₐc[O] LaurentPolynomial O}
    (h : ψ.baseChangeCocharacter (ResidueField O) = trivialCocharacter (ResidueField O) (ResidueField O ⊗[O] A)) :
    ψ = trivialCocharacter O A := by
  have : IsHausdorff (RingHom.ker (algebraMap O (ResidueField O))) O := by rwa [ker_algebraMap_residueField]
  apply toDiagonalizable_injective
  rw [toDiagonalizable_trivialCocharacter]
  apply eq_unitBialgHom_comp_counitBialgHom_of_monoidAlgebraBaseChange_eq (κ := ResidueField O)
  rw [← toDiagonalizable_baseChangeCocharacter, h, toDiagonalizable_trivialCocharacter]

/-- **Cocharacters of a commutative group are determined by their reductions.** -/
theorem baseChangeCocharacter_injective_of_isCocomm [Coalgebra.IsCocomm O A] [IsHausdorff (maximalIdeal O) O] :
    Function.Injective fun ψ : A →ₐc[O] LaurentPolynomial O ↦ ψ.baseChangeCocharacter (ResidueField O) := by
  have : IsHausdorff (RingHom.ker (algebraMap O (ResidueField O))) O := by rwa [ker_algebraMap_residueField]
  exact fun ψ ψ' h ↦ toDiagonalizable_injective
    (monoidAlgebraBaseChange_injective_of_isCocomm (toDiagonalizable_monoidAlgebraBaseChange_eq h))

/-- **A cocharacter is central if and only if its reduction is central**, if the coordinate ring of the group is
separated. The groups with a geometrically connected generic fibre satisfy this condition
(`isHausdorff_of_geometricallyConnected`). -/
theorem isCentralPoint_baseChangeCocharacter_iff [IsHausdorff (maximalIdeal O) A] {ψ : A →ₐc[O] LaurentPolynomial O} :
    HopfAlgebra.IsCentralPoint (toConv (ψ.baseChangeCocharacter (ResidueField O)).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv ψ.toAlgHom) := by
  have : IsHausdorff (RingHom.ker (algebraMap O (ResidueField O))) A := by rwa [ker_algebraMap_residueField]
  rw [← isCentralPoint_toDiagonalizable_iff, ← isCentralPoint_toDiagonalizable_iff,
    toDiagonalizable_baseChangeCocharacter]
  exact isCentralPoint_monoidAlgebraBaseChange_iff_of_surjective residue_surjective

universe u

/-- **A smooth group whose special fibre is a split torus is a split torus**, if its coordinate ring is separated. The
groups with a geometrically connected generic fibre satisfy this condition
(`isHausdorff_of_geometricallyConnected`). -/
theorem splitTorusCommHopfAlgProperty_of_specialFiber {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] {A : FiniteTypeCommHopfAlgCat.{u, u} O} [Algebra.Smooth O A]
    [IsHausdorff (maximalIdeal O) A] (h : splitTorusCommHopfAlgProperty (ResidueField O)
      (FiniteTypeCommHopfAlgCat.baseChange (K := ResidueField O) A)) : splitTorusCommHopfAlgProperty O A := by
  have : IsAdicComplete (RingHom.ker (algebraMap O (ResidueField O))) O := by rwa [ker_algebraMap_residueField]
  have : IsHausdorff (RingHom.ker (algebraMap O (ResidueField O))) A := by rwa [ker_algebraMap_residueField]
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).1 h
  let e : ResidueField O ⊗[O] A ≃ₐc[ResidueField O]
      MonoidAlgebra (ResidueField O) (SplitTorus.characterGroup (ULift.{u} (Fin n))) :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i.symm)
  obtain ⟨e', -⟩ := exists_bialgEquiv_monoidAlgebraBaseChange_eq residue_surjective e
  exact (splitTorusCommHopfAlgProperty_iff _ _).2
    ⟨n, ⟨ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk e'.symm)⟩⟩

end Local

/-! ### Groups with a connected generic fibre -/

section Connected

/-- The coordinate ring of a smooth affine group over a subring `O` of a field `F` is a domain if the base change of the
group to `F` is geometrically connected. -/
theorem isDomain_of_geometricallyConnected {O A F : Type*} [CommRing O] [CommRing A] [HopfAlgebra O A]
    [Algebra.Smooth O A] [Field F] [Algebra O F] [FaithfulSMul O F]
    (h : geometricallyConnectedCommHopfAlgProperty F (.of F (F ⊗[O] A))) : IsDomain A := by
  have : ConnectedSpace (PrimeSpectrum (F ⊗[O] A)) := h.connectedSpace
  have : IsReduced (F ⊗[O] A) := isReduced_of_smooth F _
  have : IsDomain (F ⊗[O] A) := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace F (.of F (F ⊗[O] A))
  exact (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective O F)).isDomain
    (Algebra.TensorProduct.includeRight : A →ₐ[O] F ⊗[O] A).toRingHom

/-- The coordinate ring of a smooth affine group over a noetherian local subring `O` of a field `F` is separated if the
base change of the group to `F` is geometrically connected. -/
theorem isHausdorff_of_geometricallyConnected {O A F : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing A] [HopfAlgebra O A] [Algebra.Smooth O A] [Field F] [Algebra O F] [FaithfulSMul O F]
    (h : geometricallyConnectedCommHopfAlgProperty F (.of F (F ⊗[O] A))) : IsHausdorff (maximalIdeal O) A := by
  have : IsDomain A := isDomain_of_geometricallyConnected h
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  exact isHausdorff_of_isDomain (maximalIdeal.isMaximal O).ne_top

universe u

variable {O F : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Field F] [Algebra O F] [FaithfulSMul O F]

/-- The coordinate ring of a smooth model of a connected group is separated. -/
theorem isHausdorff_coord {H : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hH : geometricallyConnectedCommHopfAlgProperty F H.obj) (𝒢 : IntegralModel.SmoothModel O F H) :
    IsHausdorff (maximalIdeal O) 𝒢.coord :=
  isHausdorff_of_geometricallyConnected
    (((geometricallyConnectedCommHopfAlgProperty F).prop_iff_of_iso
      ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)).2 hH)

/-- **A cocharacter of a smooth model with connected fibres is central if its reduction is central.** Connectedness of
the generic fibre suffices: combine `isHausdorff_coord` with `isCentralPoint_baseChangeCocharacter_iff`. -/
theorem isCentralPoint_of_hasConnectedFibers {H : FiniteTypeCommHopfAlgCat.{u, u} F}
    {𝒢 : IntegralModel.SmoothModel O F H} (h𝒢 : 𝒢.HasConnectedFibers) {ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O}
    (h : HopfAlgebra.IsCentralPoint (toConv (ψ.baseChangeCocharacter (ResidueField O)).toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv ψ.toAlgHom) :=
  have := isHausdorff_coord h𝒢.genericFiber 𝒢
  isCentralPoint_baseChangeCocharacter_iff.1 h

/-- The coordinate ring of the centralizer `Z(ψ)` of a cocharacter `ψ` is separated if the base change of the smooth
affine group to `F` is geometrically connected. -/
theorem isHausdorff_quotient_leviDefiningHopfIdeal {A : Type u} [CommRing A] [HopfAlgebra O A] [Algebra.Smooth O A]
    (hA : geometricallyConnectedCommHopfAlgProperty F (.of F (F ⊗[O] A))) (ψ : A →ₐc[O] LaurentPolynomial O) :
    IsHausdorff (maximalIdeal O) (A ⧸ (Cocharacter.leviDefiningHopfIdeal ψ).toIdeal) := by
  have : ConnectedSpace (PrimeSpectrum (F ⊗[O] A)) := hA.connectedSpace
  have h := (ψ.baseChangeCocharacter F).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
  rw [← Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at h
  exact isHausdorff_of_geometricallyConnected ((geometricallyConnectedCommHopfAlgProperty F).prop_of_iso
    (CommHopfAlgCat.quotientBaseChangeIso (H := .of O A) (Cocharacter.leviDefiningHopfIdeal ψ)) h)

/-- **The centralizer of a cocharacter is a split torus if the centralizer of its reduction is a split torus.** Let `O`
be a complete noetherian local subring of a field `F`, with the residue field `κ`, and let `𝒢 = Spec A` be a smooth
affine group over `O` whose base change to `F` is geometrically connected. If `ψ` is a cocharacter of `𝒢` and `Z(ψ_κ)`
is a split torus over `κ`, then `Z(ψ)` is a split torus over `O`. -/
theorem splitTorusCommHopfAlgProperty_quotient_leviDefiningHopfIdeal [IsAdicComplete (maximalIdeal O) O]
    {A : FiniteTypeCommHopfAlgCat.{u, u} O} [Algebra.Smooth O A]
    (hA : geometricallyConnectedCommHopfAlgProperty F (.of F (F ⊗[O] A))) {ψ : A →ₐc[O] LaurentPolynomial O}
    (h : splitTorusCommHopfAlgProperty (ResidueField O)
      (.quotient (.baseChange (K := ResidueField O) A)
        (Cocharacter.leviDefiningHopfIdeal (ψ.baseChangeCocharacter (ResidueField O))))) :
    splitTorusCommHopfAlgProperty O (.quotient A (Cocharacter.leviDefiningHopfIdeal ψ)) := by
  let Z : FiniteTypeCommHopfAlgCat.{u, u} O := .quotient A (Cocharacter.leviDefiningHopfIdeal ψ)
  have : Algebra.Smooth O Z := inferInstanceAs (Algebra.Smooth O (A ⧸ (Cocharacter.leviDefiningHopfIdeal ψ).toIdeal))
  have : IsHausdorff (maximalIdeal O) Z := isHausdorff_quotient_leviDefiningHopfIdeal hA ψ
  -- the special fibre of `Z(ψ)` is the centralizer of the reduction
  rw [← Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at h
  exact splitTorusCommHopfAlgProperty_of_specialFiber (A := Z) ((splitTorusCommHopfAlgProperty _).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (Cocharacter.leviDefiningHopfIdeal ψ))) h)

end Connected

end Functoriality
