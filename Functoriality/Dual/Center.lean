/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
public import Functoriality.Group.ZExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import Functoriality.Group.ZExtension.Characters
import Functoriality.Lemmas.PinnedAutomorphisms
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.Torsion

/-!
# The centre of the dual group

Let `H` be a connected reductive group over a field of characteristic zero, with a split maximal torus `T`. The centre
of `H` is the intersection of the kernels of the roots of `T`. So it is the diagonalizable group whose characters are
the characters of `T` modulo the subgroup that the roots generate, and it is connected if and only if this quotient is
torsion-free.

Now let `G` be a connected reductive group over a field `F` with absolute root datum `(X, Φ, Y, Φ^∨)`. The roots of its
complex dual group `Ĝ` are the coroots `Φ^∨`, in the character lattice `Y` of the maximal torus of `Ĝ`. So the
characters of the centre of `Ĝ` form the group `Y ⧸ ℤΦ^∨`, the algebraic fundamental group of `G`, and the centre is
connected if and only if the derived group of `G` is simply connected. This is what a z-extension `E → M` does on the
dual side: the centre of the dual group of `E` is a torus.

## Main results

* `centerDefiningIdeal_eq_kerOfSurjective`, `centerCoordinateIso`: the centre of a connected reductive group with a
  split maximal torus in characteristic zero.
* `torusCommHopfAlgProperty_center_iff`, `connectedSpace_center_iff`: it is a torus, or connected, if and only if the
  characters modulo the root lattice are torsion-free.
* `DualGroup.centerIso`: the centre of the dual group is the diagonalizable group with character group `Y ⧸ ℤΦ^∨`.
* `DualGroup.torus_center_iff`, `DualGroup.connectedSpace_center_iff`: the centre of the dual group of `G` is a torus,
  or connected, if and only if the derived group of `G` is simply connected.
* `IsZExtension.torus_center`: for a z-extension `E → M` the centre of the dual group of `E` is a torus.

The exact sequence of the centres of the dual groups of `M` and `E` is stated on characters, in
`Functoriality/Group/ZExtension/RootDatum.lean`. The inclusion of the dual group of `M` into the one of `E` is in
`Functoriality/Group/ZExtension/DualGroup.lean`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21, for the centre of a split reductive group.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998), §1, for the algebraic
  fundamental group.
-/

@[expose] public section

open CategoryTheory TauCeti Derivation

namespace Functoriality

universe u

/-! ### The centre and the roots -/

section Center

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}

/-- The centralizer of a subgroup contains the centre. -/
private theorem centralizerHopfIdeal_le_centerDefiningIdeal {C : Type*} [CommRing C] [Bialgebra k C]
    (π : H →ₐc[k] C) : BialgHom.centralizerHopfIdeal π ≤ CommHopfAlgCat.centerDefiningIdeal H := by
  have h := BialgHom.centralizerHopfIdeal_comp_le (BialgHom.id k H) π
  rwa [BialgHom.comp_id, ← CommHopfAlgCat.centerDefiningIdeal_eq_centralizerHopfIdeal] at h

variable [Algebra.FiniteType k H] {r : ℕ} (T : SplitMaximalTorus k H r) {A : Type u} [CommGroup A]
  {q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* A}

/-- A surjective homomorphism from the characters of the torus `T` to a group `A` defines a closed subgroup of `T`. -/
theorem mapDomainBialgHom_comp_coordinateMap_surjective (hq : Function.Surjective q) :
    Function.Surjective ((MonoidAlgebra.mapDomainBialgHom k q).comp T.coordinateMap.hom) := by
  rw [BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k hq).comp T.surjective

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

include hH

/-- **The centre of a connected reductive group lies in every split maximal torus**, here in characteristic zero. The
torus is the centralizer of a cocharacter on which no root vanishes, and the centre centralizes every subgroup. -/
theorem definingIdeal_le_centerDefiningIdeal : T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H := by
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero (finite_nontrivialAdjointWeights T.coordinateMap.hom)
    fun h ↦ (mem_nontrivialAdjointWeights.mp h).1 rfl
  have h := T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal] at h
  exact h ▸ centralizerHopfIdeal_le_centerDefiningIdeal _

variable (hq : Function.Surjective q)
  (hker : q.ker = Subgroup.closure (nontrivialAdjointWeights T.coordinateMap.hom))

include hker

/-- **The centre is the intersection of the kernels of the roots.** Let `H` be connected and reductive in characteristic
zero, with a split maximal torus `T`, and let `q` be a surjective homomorphism from the characters of `T` to a group `A`
whose kernel is generated by the roots. Then the centre of `H` is the subgroup of `T` with character group `A`. -/
theorem centerDefiningIdeal_eq_kerOfSurjective : CommHopfAlgCat.centerDefiningIdeal H =
    HopfIdeal.kerOfSurjective ((MonoidAlgebra.mapDomainBialgHom k q).comp T.coordinateMap.hom)
      (mapDomainBialgHom_comp_coordinateMap_surjective T hq) := by
  have := hH.geometricallyConnected.connectedSpace
  refine le_antisymm ?_ fun x hx ↦ ?_
  · -- the roots are trivial on this subgroup, so it is central
    rw [CommHopfAlgCat.centerDefiningIdeal_le_iff, ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral,
      BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, hker]
    exact Subgroup.subset_closure
  · -- the centre lies in `T`, so it is the diagonalizable group with some character group `B`
    have hle := definingIdeal_le_centerDefiningIdeal T hH
    obtain ⟨B, _, π, hπ, hB⟩ := DiagonalizableGroup.groupLikeSpannedProperty.exists_kerOfSurjective_eq k
      (H := .of k H) (J := CommHopfAlgCat.centerDefiningIdeal H)
      (.of_surjective k (.quotient (.of k H) T.definingIdeal) _
        (ObjectProperty.homMk (CommHopfAlgCat.quotientMapOfLe H hle))
        (CommHopfAlgCat.quotientMapOfLe_surjective H hle) (T.splitTorus_quotient.groupLikeSpanned k _))
    obtain ⟨g, hg⟩ := exists_bialgHom_forall_eq T.surjective π fun y hy ↦ by
      rw [← HopfIdeal.mem_kerOfSurjective π hπ, hB]
      exact hle ((T.mem_definingIdeal y).2 hy)
    -- it is central, so the roots lie in the kernel of the map `q'` of character groups
    let q' := MonoidAlgebra.mapDomainBialgHomPreimage k g
    have hq' : (MonoidAlgebra.mapDomainBialgHom k q').comp T.coordinateMap.hom = π :=
      BialgHom.ext fun y ↦ by simp [q', hg]
    have hc := (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral π hπ).2
      (hB ▸ CommHopfAlgCat.isCentral_centerDefiningIdeal H)
    rw [← hq', BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, ← Subgroup.closure_le, ← hker] at hc
    -- so `q'` factors through `q`
    have h : (MonoidAlgebra.mapDomainBialgHom k (q.liftOfSurjective hq ⟨q', hc⟩)).comp
        ((MonoidAlgebra.mapDomainBialgHom k q).comp T.coordinateMap.hom) = π := by
      rw [← hq', ← BialgHom.comp_assoc, ← MonoidAlgebra.mapDomainBialgHom_comp, MonoidHom.liftOfRightInverse_comp]
    rw [← hB, HopfIdeal.mem_kerOfSurjective, ← h, BialgHom.comp_apply,
      (HopfIdeal.mem_kerOfSurjective _ _).1 hx, map_zero]

/-- **The centre of a connected reductive group** `H` in characteristic zero with a split maximal torus `T` is the
diagonalizable group with character group `A`, for a surjective homomorphism `q` from the characters of `T` to `A` whose
kernel is generated by the roots. -/
noncomputable def centerCoordinateIso :
    CommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H) ≅ .of k (MonoidAlgebra k A) :=
  CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
    (CommHopfAlgCat.ofHom ((MonoidAlgebra.mapDomainBialgHom k q).comp T.coordinateMap.hom))
    (mapDomainBialgHom_comp_coordinateMap_surjective T hq) (centerDefiningIdeal_eq_kerOfSurjective T hH hq hker).symm

/-- The identification of the centre is compatible with the restriction of functions from `H` to the torus `T`. -/
@[simp]
theorem mkQuotient_comp_centerCoordinateIso_hom :
    CommHopfAlgCat.mkQuotient H (CommHopfAlgCat.centerDefiningIdeal H) ≫ (centerCoordinateIso T hH hq hker).hom =
      CommHopfAlgCat.ofHom ((MonoidAlgebra.mapDomainBialgHom k q).comp T.coordinateMap.hom) :=
  CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

include hq

/-- **The centre is a torus if and only if the root lattice is saturated**: the characters of `T` modulo the subgroup
generated by the roots are torsion-free. -/
theorem torusCommHopfAlgProperty_center_iff :
    torusCommHopfAlgProperty k (.quotient (.of k H) (CommHopfAlgCat.centerDefiningIdeal H)) ↔ IsMulTorsionFree A := by
  have : Group.FG A := Group.fg_of_surjective hq
  let e : DiagonalizableGroup.coordinateRing k (.of A) ≅
      FiniteTypeCommHopfAlgCat.quotient (.of k H) (CommHopfAlgCat.centerDefiningIdeal H) :=
    ObjectProperty.isoMk _ (centerCoordinateIso T hH hq hker).symm
  rw [← (torusCommHopfAlgProperty k).prop_iff_of_iso e]
  exact torus_iff_isMulTorsionFree_of_baseChange_iso_coordinateRing (.of A)
    (DiagonalizableGroup.baseChangeCoordinateRingIso k (AlgebraicClosure k) (.of A)).symm

/-- **The centre is connected if and only if the root lattice is saturated.** -/
theorem connectedSpace_center_iff :
    ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H))) ↔
      IsMulTorsionFree A := by
  have : Group.FG A := Group.fg_of_surjective hq
  let e : CommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H) ≃ₐc[k] MonoidAlgebra k A :=
    CommHopfAlgCat.ofIso (centerCoordinateIso T hH hq hker)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra k A)) :=
      (PrimeSpectrum.homeomorphOfRingEquiv (e : _ ≃+* _)).connectedSpace_iff.1 h
    have := HopfAlgebra.isReduced_of_charZero k (MonoidAlgebra k A)
    exact isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k A
  · exact ((torusCommHopfAlgProperty_center_iff T hH hq hker).2 h).geometricallyConnected.connectedSpace

end Center

/-! ### The dual group -/

section Dual

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

namespace DualGroup

attribute [local instance] DualGroup.finiteType DualGroup.smooth

variable (Gd : DualGroup D)

/-- The projection from the characters of the maximal torus of the dual group, which are the cocharacters `Y` of the
maximal torus of `G`, to the algebraic fundamental group `Y ⧸ ℤΦ^∨`. -/
noncomputable def centerCharacter :
    Multiplicative (ULift.{0} (Fin Gd.rank) →₀ ℤ) →* Multiplicative (Y ⧸ D.rootDatum.corootSpan ℤ) :=
  ((D.rootDatum.corootSpan ℤ).mkQ.toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom).toMultiplicative

/-- The projection `centerCharacter` maps a character to the class of the corresponding cocharacter. -/
@[simp]
theorem centerCharacter_apply (x : Multiplicative (ULift.{0} (Fin Gd.rank) →₀ ℤ)) :
    Gd.centerCharacter x = Multiplicative.ofAdd (Submodule.Quotient.mk (Gd.charEquiv.symm x.toAdd)) := rfl

/-- The projection `centerCharacter` is surjective. -/
theorem centerCharacter_surjective : Function.Surjective Gd.centerCharacter := fun z ↦ by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.toAdd
  exact ⟨.ofAdd (Gd.charEquiv y), by simp [hy]⟩

/-- **The roots of the dual group generate the coroot lattice of `G`.** -/
theorem ker_centerCharacter :
    Gd.centerCharacter.ker = Subgroup.closure (nontrivialAdjointWeights Gd.pinning.torus.coordinateMap.hom) := by
  have hker (x : ULift.{0} (Fin Gd.rank) →₀ ℤ) :
      Multiplicative.ofAdd x ∈ Gd.centerCharacter.ker ↔ Gd.charEquiv.symm x ∈ D.rootDatum.corootSpan ℤ := by
    rw [MonoidHom.mem_ker, centerCharacter_apply, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero, toAdd_ofAdd]
  have hred := Gd.pinning.reductive.reductiveCommHopfAlgProperty
  refine le_antisymm (fun x hx ↦ ?_) ((Subgroup.closure_le _).2 fun x hx ↦ ?_)
  · -- the coroot lattice is generated by the simple coroots, and these are roots of the dual group
    obtain ⟨y, rfl⟩ : ∃ y, Multiplicative.ofAdd (Gd.charEquiv y) = x := ⟨Gd.charEquiv.symm x.toAdd, by simp⟩
    rw [hker, AddEquiv.symm_apply_apply, RootPairing.corootSpan, ← D.base.span_int_coroot_support] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have h := (Gd.isSimpleRoot_iff (D.rootDatum.coroot i)).2 ⟨i, hi, rfl⟩
      exact Subgroup.subset_closure ((SplitMaximalTorus.isPositiveRoot_iff _ _ _).1
        ((SplitMaximalTorus.isSimpleRoot_iff _ _ _).1 h).1).1
    | zero => simp
    | add y z _ _ hy hz => simpa using mul_mem hy hz
    | smul n y _ hy =>
      rw [map_zsmul, ofAdd_zsmul]
      exact zpow_mem hy n
  · -- a positive root is a sum of simple roots, and these are the simple coroots of `G`
    have hpos {α : ULift.{0} (Fin Gd.rank) →₀ ℤ} (hα : Gd.pinning.torus.IsPositiveRoot Gd.pinning.borel α) :
        Gd.charEquiv.symm α ∈ D.rootDatum.corootSpan ℤ := by
      refine isPositiveRoot_induction (p := fun α ↦ Gd.charEquiv.symm α ∈ D.rootDatum.corootSpan ℤ) hred
        Gd.pinning.isBorel Gd.pinning.borel_le_torus (fun α h ↦ ?_) (fun β γ _ _ _ hβ hγ ↦ ?_) hα
      · obtain ⟨i, -, hi⟩ := (Gd.isSimpleRoot_iff (Gd.charEquiv.symm α)).1 (by simpa using h)
        exact hi ▸ Submodule.subset_span ⟨i, rfl⟩
      · rw [map_add]
        exact add_mem hβ hγ
    obtain ⟨α, rfl⟩ : ∃ α : ULift.{0} (Fin Gd.rank) →₀ ℤ, Multiplicative.ofAdd α = x := ⟨x, rfl⟩
    refine (hker α).2 ?_
    rcases isPositiveRoot_or_neg hred Gd.pinning.isBorel Gd.pinning.borel_le_torus hx with h | h
    · exact hpos h
    · simpa using hpos h

/-- **The centre of the dual group.** The centre of the complex dual group of `G` is the diagonalizable group whose
character group is the algebraic fundamental group `Y ⧸ ℤΦ^∨` of `G`. -/
noncomputable def centerIso : CommHopfAlgCat.quotient Gd.coord (CommHopfAlgCat.centerDefiningIdeal Gd.coord) ≅
    .of ℂ (MonoidAlgebra ℂ (Multiplicative (Y ⧸ D.rootDatum.corootSpan ℤ))) :=
  centerCoordinateIso Gd.pinning.torus Gd.pinning.reductive.reductiveCommHopfAlgProperty Gd.centerCharacter_surjective
    Gd.ker_centerCharacter

/-- The identification of the centre of the dual group is compatible with the restriction of functions to the maximal
torus and with the projection `Y → Y ⧸ ℤΦ^∨`. -/
@[simp]
theorem mkQuotient_comp_centerIso_hom :
    CommHopfAlgCat.mkQuotient Gd.coord (CommHopfAlgCat.centerDefiningIdeal Gd.coord) ≫ Gd.centerIso.hom =
      CommHopfAlgCat.ofHom
        ((MonoidAlgebra.mapDomainBialgHom ℂ Gd.centerCharacter).comp Gd.pinning.torus.coordinateMap.hom) :=
  mkQuotient_comp_centerCoordinateIso_hom ..

/-- An abelian group, written multiplicatively, is torsion-free if and only if it is torsion-free as a `ℤ`-module. -/
private theorem isMulTorsionFree_iff {B : Type*} [AddCommGroup B] :
    IsMulTorsionFree (Multiplicative B) ↔ Module.IsTorsionFree ℤ B := by
  rw [Module.isTorsionFree_int_iff_hasUniqueDiv]
  exact ⟨fun h ↦ ⟨fun _ hn a b hab ↦ h.eq_of_pow_eq_pow_of_commute hn (a := .ofAdd a) (b := .ofAdd b) (.all _ _) hab⟩,
    fun h ↦ inferInstance⟩

/-- **The centre of the dual group of `G` is a torus if and only if the derived group of `G` is simply connected.** -/
theorem torus_center_iff :
    torusCommHopfAlgProperty ℂ (.quotient (.of ℂ Gd.coord) (CommHopfAlgCat.centerDefiningIdeal Gd.coord)) ↔
      HasSimplyConnectedDerivedGroup G := by
  rw [hasSimplyConnectedDerivedGroup_iff D, ← isMulTorsionFree_iff]
  exact torusCommHopfAlgProperty_center_iff Gd.pinning.torus Gd.pinning.reductive.reductiveCommHopfAlgProperty
    Gd.centerCharacter_surjective Gd.ker_centerCharacter

/-- **The centre of the dual group of `G` is connected if and only if the derived group of `G` is simply connected.** -/
theorem connectedSpace_center_iff :
    ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient Gd.coord (CommHopfAlgCat.centerDefiningIdeal Gd.coord))) ↔
      HasSimplyConnectedDerivedGroup G := by
  rw [hasSimplyConnectedDerivedGroup_iff D, ← isMulTorsionFree_iff]
  exact Functoriality.connectedSpace_center_iff Gd.pinning.torus
    Gd.pinning.reductive.reductiveCommHopfAlgProperty Gd.centerCharacter_surjective Gd.ker_centerCharacter

end DualGroup

attribute [local instance] DualGroup.finiteType in
/-- **Z-extensions on the dual side.** If `E → M` is a z-extension, then the centre of the dual group of `E` is a
torus. -/
theorem IsZExtension.torus_center {M : FiniteTypeCommHopfAlgCat.{0, 0} F} {p : M ⟶ G} (h : IsZExtension p)
    (Gd : DualGroup D) :
    torusCommHopfAlgProperty ℂ (.quotient (.of ℂ Gd.coord) (CommHopfAlgCat.centerDefiningIdeal Gd.coord)) :=
  Gd.torus_center_iff.2 h.hasSimplyConnectedDerivedGroup

end Dual

end Functoriality
