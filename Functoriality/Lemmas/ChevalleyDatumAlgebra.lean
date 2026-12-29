/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyDatumLie
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Chevalley.Semisimple
public import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
public import TauCeti.LinearAlgebra.RootSystem.WeightAction
import Functoriality.Lemmas.ChevalleyDatumMatrix
import TauCeti.Algebra.Lie.Chevalley.SignComparison
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The Lie algebra of the Chevalley group of a datum and the Chevalley Lie algebra over the integers

For a root pairing `P` over `ℤ` and a table `c` of Chevalley structure constants, TauCeti defines the Lie algebra
`RootPairing.ChevalleyLieAlgebra c` over `ℤ` by explicit brackets. Let `D` be a Chevalley datum and let `k` be a field
of any characteristic. This file proves that the Lie algebra of the group `chevalleyGroup D k` is the base change to
`k` of the Chevalley Lie algebra over `ℤ` for the root datum of the group. So a computation with explicit root vectors
and structure constants is a computation in the Lie algebra of the group.

## Main definitions and results

* `chevalleyRootDatum D`: the root datum of the Chevalley group, in the coordinates of the torus. The characters and the
  cocharacters are vectors of integers, and the pairing is the dot product. The roots are the characters
  `D.coordinateRoot γ`, by which the torus acts on the root vectors, and the coroots are the vectors
  `coordinateCoroot D γ`. The roots have the same numbers as in the simply connected root datum of the type, and the
  Cartan integers are the same (`chevalleyRootDatum_pairing`).
* `chevalleyRootDatumBase D`: the base of the simple roots, which have the numbers `t.simpleIndex ht i`.
* `simplyConnectedRootDatumEquiv`: if the weights of the lattice of `D` span the whole weight lattice, this root datum
  is isomorphic to the simply connected root datum of the type.
* `nonempty_equiv_chevalleyRootDatum_of_hasCartanType`: in this case every reduced root datum with a base of the same
  Cartan type whose coroots span the cocharacters is isomorphic to the root datum of the Chevalley group. So the results
  of this file apply to a root datum that is given by explicit vectors.
* `exists_map_eq_chevalleyRootDatumBase`: an isomorphism of a root datum with the one of the Chevalley group can be
  chosen in such a way that it maps a given base to the base of the simple roots. Such an isomorphism respects the
  simple roots and the positive roots (`indexEquiv_mem_range_simpleIndex_iff_of_map_eq`,
  `isPos_indexEquiv_iff_of_map_eq`).
* `chevalleyRootDatumConstants D`: the structure constants `TauCeti.DynkinType.structureConstant` as a table for the
  root datum of the Chevalley group.
* `chevalleyLieEquiv D k`: the isomorphism from the base change of the Chevalley Lie algebra over `ℤ` with this table to
  the Lie algebra of the Chevalley group. It maps the Cartan vector of `y` to the tangent vector of the torus with the
  coordinates `y`, and the root vectors to the root vectors `chevalleyRootVector D k γ`.
* `exists_lieEquiv_chevalleyGroup`: such an isomorphism exists for every root datum that is isomorphic to the one of the
  Chevalley group, and for every table of structure constants. It maps the root vectors to the root vectors up to signs,
  and there are no signs for the simple roots of a given base.
* `exists_lieEquiv_chevalleyGroup_of_hasCartanType`: the same for the simply connected group and a root datum of which
  the Cartan type is known.

## Choices

* All isogeny types are allowed. The root datum depends on the lattice `D.weightLattice` of the weights. If the
  characteristic is small, the Lie algebra depends on this lattice as well, not only on the type.
* The root datum has the coordinates of the torus because TauCeti describes the torus of a datum by coordinates. Every
  other description is allowed in `exists_lieEquiv_chevalleyGroup`.

## Proof

The brackets of the root vectors and of the tangent vectors of the torus are known from
`Functoriality.Lemmas.ChevalleyDatumMatrix`. So there is a homomorphism from the Chevalley Lie algebra over `ℤ`, and
after the base change it maps a basis to a basis. Any two tables of structure constants for the same root datum are
related by a change of signs of the root vectors, by a theorem of TauCeti.

If the coroots span the cocharacters, the group of the cocharacters is the quotient of the free group on the roots by
the relations between the coroots, and the Cartan integers determine these relations. So root data with this property
and the same Cartan integers are isomorphic (`exists_indexEquiv_eq_of_pairing_eq`).

## References

* R. Steinberg, *Lectures on Chevalley groups*, §§1–3.
* J. C. Jantzen, *Representations of algebraic groups*, second edition, II.1.
-/

@[expose] public section

open CategoryTheory Matrix TauCeti TauCeti.DynkinType TensorProduct

namespace Functoriality

universe u

section Isomorphism

variable {ι κ X Y X' Y' : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']

/-- **Simply connected root data with the same Cartan integers are isomorphic.** Let `P` and `Q` be root data whose
coroots span the cocharacters. Then every bijection of the roots that preserves the Cartan integers comes from an
isomorphism of root data. -/
theorem exists_indexEquiv_eq_of_pairing_eq {P : RootPairing ι ℤ X Y} {Q : RootPairing κ ℤ X' Y'} (e : ι ≃ κ)
    (he : ∀ i j, Q.pairing (e i) (e j) = P.pairing i j) (hP : P.corootSpan ℤ = ⊤) (hQ : Q.corootSpan ℤ = ⊤) :
    ∃ g : P.Equiv Q, g.indexEquiv = e := by
  -- The cocharacters of both root data are the same quotient of the free group on the roots.
  let φ := Finsupp.linearCombination ℤ P.coroot
  let ψ := Finsupp.linearCombination ℤ (Q.coroot ∘ e)
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hP
  have hψ : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, e.surjective.range_comp]
    exact hQ
  have hker : LinearMap.ker φ = LinearMap.ker ψ := by
    ext z
    exact (RootPairing.linearCombination_root_eq_zero_iff_of_pairingIn (P := P.flip) (P₂ := Q.flip) e
      (RootPairing.pairingIn_eq_of_pairing_eq (P := P.flip) (P₂ := Q.flip) fun i j ↦ he j i) z).symm
  let f : Y ≃ₗ[ℤ] Y' := (φ.quotKerEquivOfSurjective hφ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ))
  have hf (i : ι) : f (P.coroot i) = Q.coroot (e i) := by
    have h : P.coroot i = φ (Finsupp.single i 1) := by simp [φ]
    have h' : (φ.quotKerEquivOfSurjective hφ).symm (φ (Finsupp.single i 1)) =
        Submodule.Quotient.mk (Finsupp.single i 1) :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    rw [h]
    refine (congrArg (fun q ↦ ψ.quotKerEquivOfSurjective hψ (Submodule.quotEquivOfEq _ _ hker q)) h').trans ?_
    exact (Finsupp.linearCombination_single ℤ 1 i).trans (one_smul _ _)
  -- The isomorphism of the characters is contragredient to `f`.
  let g : X ≃ₗ[ℤ] X' := P.toLinearMap.toPerfPair.trans (f.symm.dualMap.trans Q.toLinearMap.toPerfPair.symm)
  have hg (x : X) (y : Y) : Q.toLinearMap (g x) (f y) = P.toLinearMap x y := by
    simp [g]
  refine ⟨RootPairing.Equiv.ofWeightEquiv P Q g e (fun i ↦ ?_)
    fun i x ↦ (congrArg (Q.toLinearMap (g x)) (hf i).symm).trans (hg x _),
    RootPairing.Equiv.indexEquiv_ofWeightEquiv _ _⟩
  refine Q.toLinearMap.toPerfPair.injective (LinearMap.ext_on_range hQ fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := e.surjective j
  exact (congrArg (Q.toLinearMap (g (P.root i))) (hf j).symm).trans ((hg _ _).trans (he i j).symm)

end Isomorphism

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

section RootDatum

/-- **The coroot of `γ` in the coordinates of the torus** of the Chevalley group: its values at the basis of the weight
lattice of `D`. -/
noncomputable def coordinateCoroot (γ : Fin t.numRoots) (i : Fin t.rank) : ℤ :=
  (t.simplyConnectedRootDatum ht).coroot' γ (D.weightLatticeBasis i)

/-- The dot product of the coordinates of a weight and of a coroot is the value of the coroot at the weight. -/
theorem repr_dotProduct_coordinateCoroot (μ : D.weightLattice) (γ : Fin t.numRoots) :
    (D.weightLatticeBasis.repr μ : Fin t.rank → ℤ) ⬝ᵥ coordinateCoroot D γ =
      (t.simplyConnectedRootDatum ht).coroot' γ μ := by
  have h := congrArg (fun v : D.weightLattice ↦ (t.simplyConnectedRootDatum ht).coroot' γ v)
    (D.weightLatticeBasis.sum_repr μ)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul] at h
  exact h

/-- The dot product of the coordinates of a root and of a coroot is the Cartan integer. -/
theorem coordinateRoot_dotProduct_coordinateCoroot (β γ : Fin t.numRoots) :
    D.coordinateRoot β ⬝ᵥ coordinateCoroot D γ = (t.simplyConnectedRootDatum ht).pairing β γ := by
  rw [D.coordinateRoot_def, repr_dotProduct_coordinateCoroot, RootPairing.root_coroot'_eq_pairing]

/-- A coroot is determined by its coordinates. -/
theorem coordinateCoroot_injective : Function.Injective (coordinateCoroot D) := fun β γ h ↦ by
  have := t.isReduced_simplyConnectedRootDatum ht
  refine (RootPairing.pairing_two_two_iff (t.simplyConnectedRootDatum ht) β γ).mp ⟨?_, ?_⟩
  · rw [← coordinateRoot_dotProduct_coordinateCoroot D, ← h, coordinateRoot_dotProduct_coordinateCoroot,
      RootPairing.pairing_same]
  · rw [← coordinateRoot_dotProduct_coordinateCoroot D, h, coordinateRoot_dotProduct_coordinateCoroot,
      RootPairing.pairing_same]

/-- The reflections of the roots in the coordinates of the torus. -/
private theorem coordinateRoot_sub_smul (β γ : Fin t.numRoots) :
    D.coordinateRoot γ - (D.coordinateRoot γ ⬝ᵥ coordinateCoroot D β) • D.coordinateRoot β =
      D.coordinateRoot ((t.simplyConnectedRootDatum ht).reflectionPerm β γ) := by
  have h : (⟨_, D.root_mem_weightLattice γ⟩ : D.weightLattice) -
      (t.simplyConnectedRootDatum ht).pairing γ β • ⟨_, D.root_mem_weightLattice β⟩ =
        ⟨_, D.root_mem_weightLattice ((t.simplyConnectedRootDatum ht).reflectionPerm β γ)⟩ :=
    Subtype.ext ((t.simplyConnectedRootDatum ht).reflectionPerm_root β γ)
  rw [coordinateRoot_dotProduct_coordinateCoroot, D.coordinateRoot_def, D.coordinateRoot_def, D.coordinateRoot_def,
    ← h, map_sub, map_smul]
  rfl

/-- The reflections of the coroots in the coordinates of the torus. -/
private theorem coordinateCoroot_sub_smul (β γ : Fin t.numRoots) :
    coordinateCoroot D γ - (D.coordinateRoot β ⬝ᵥ coordinateCoroot D γ) • coordinateCoroot D β =
      coordinateCoroot D ((t.simplyConnectedRootDatum ht).reflectionPerm β γ) := by
  refine funext fun i ↦ Eq.trans ?_ (congrArg ((t.simplyConnectedRootDatum ht).toLinearMap (D.weightLatticeBasis i))
    ((t.simplyConnectedRootDatum ht).reflectionPerm_coroot β γ))
  rw [map_sub, map_smul, coordinateRoot_dotProduct_coordinateCoroot]
  rfl

/-- **The root datum of the Chevalley group** of the datum `D`, in the coordinates of the torus: the characters and the
cocharacters of the torus are vectors of integers, and the pairing is the dot product. The roots are the characters
`D.coordinateRoot γ`, by which the torus acts on the root groups. -/
noncomputable def chevalleyRootDatum : RootDatum (Fin t.numRoots) (Fin t.rank → ℤ) (Fin t.rank → ℤ) where
  toLinearMap := (dotProductEquiv ℤ (Fin t.rank)).toLinearMap
  root := ⟨D.coordinateRoot, D.coordinateRoot_injective⟩
  coroot := ⟨coordinateCoroot D, coordinateCoroot_injective D⟩
  root_coroot_two γ := (coordinateRoot_dotProduct_coordinateCoroot D γ γ).trans (RootPairing.pairing_same _ γ)
  reflectionPerm := (t.simplyConnectedRootDatum ht).reflectionPerm
  reflectionPerm_root := by exact coordinateRoot_sub_smul D
  reflectionPerm_coroot := by exact coordinateCoroot_sub_smul D

/-- The roots of the root datum. -/
@[simp]
theorem chevalleyRootDatum_root (γ : Fin t.numRoots) : (chevalleyRootDatum D).root γ = D.coordinateRoot γ := rfl

/-- The coroots of the root datum. -/
@[simp]
theorem chevalleyRootDatum_coroot (γ : Fin t.numRoots) : (chevalleyRootDatum D).coroot γ = coordinateCoroot D γ := rfl

/-- The pairing of the root datum is the dot product. -/
@[simp]
theorem chevalleyRootDatum_toLinearMap_apply (μ y : Fin t.rank → ℤ) :
    (chevalleyRootDatum D).toLinearMap μ y = μ ⬝ᵥ y := rfl

/-- The numbers of the roots `-γ` and `s_β γ` are the same as in the simply connected root datum. -/
@[simp]
theorem chevalleyRootDatum_reflectionPerm (β : Fin t.numRoots) :
    (chevalleyRootDatum D).reflectionPerm β = (t.simplyConnectedRootDatum ht).reflectionPerm β := rfl

/-- The Cartan integers are the same as in the simply connected root datum. They do not depend on the lattice of `D`. -/
theorem chevalleyRootDatum_pairing (β γ : Fin t.numRoots) :
    (chevalleyRootDatum D).pairing β γ = (t.simplyConnectedRootDatum ht).pairing β γ :=
  coordinateRoot_dotProduct_coordinateCoroot D β γ

/-- **The root datum in the simply connected case.** If the weights of the lattice of `D` span the whole weight
lattice, then the root datum of the Chevalley group is isomorphic to the simply connected root datum of the type `t`.
For the datum `t.scChevalleyDatum ht` the hypothesis is the theorem `scChevalleyDatum_weightLattice`. -/
noncomputable def simplyConnectedRootDatumEquiv (h : D.weightLattice = ⊤) :
    (t.simplyConnectedRootDatum ht).Equiv (chevalleyRootDatum D) :=
  RootPairing.Equiv.ofWeightEquiv _ _ ((LinearEquiv.ofTop _ h).symm.trans D.weightLatticeBasis.equivFun)
    (Equiv.refl _) (fun γ ↦ by exact (D.coordinateRoot_def γ).symm)
    (fun γ μ ↦ by exact repr_dotProduct_coordinateCoroot D _ γ)

/-- The isomorphism with the simply connected root datum does not change the numbers of the roots. -/
@[simp]
theorem indexEquiv_simplyConnectedRootDatumEquiv (h : D.weightLattice = ⊤) :
    (simplyConnectedRootDatumEquiv D h).indexEquiv = Equiv.refl _ :=
  RootPairing.Equiv.indexEquiv_ofWeightEquiv _ _

/-- The Cartan integers of the two root data agree. -/
private theorem pairingIn_eq (β γ : Fin t.numRoots) : (chevalleyRootDatum D).pairingIn ℤ (Equiv.refl _ β)
    (Equiv.refl _ γ) = (t.simplyConnectedRootDatum ht).pairingIn ℤ β γ :=
  RootPairing.pairingIn_eq_of_pairing_eq (e := Equiv.refl (Fin t.numRoots)) (chevalleyRootDatum_pairing D) β γ

/-- The root datum of the Chevalley group is reduced. -/
instance isReduced_chevalleyRootDatum : (chevalleyRootDatum D).IsReduced :=
  (RootPairing.isReduced_iff_of_pairingIn (Equiv.refl _) (pairingIn_eq D)).mpr
    (t.isReduced_simplyConnectedRootDatum ht)

/-- The base of the root datum of the Chevalley group that consists of the simple roots. -/
noncomputable def chevalleyRootDatumBase : (chevalleyRootDatum D).Base :=
  (t.simplyConnectedBase ht).mapOfPairingIn (Equiv.refl _) (by exact pairingIn_eq D)

/-- The simple roots of the base are the ones with the numbers `t.simpleIndex ht i`. -/
theorem mem_support_chevalleyRootDatumBase_iff {γ : Fin t.numRoots} :
    γ ∈ (chevalleyRootDatumBase D).support ↔ γ ∈ Set.range (t.simpleIndex ht) := by
  have h : γ ∈ (chevalleyRootDatumBase D).support ↔ γ ∈ (t.rationalBase ht).support := by
    rw [chevalleyRootDatumBase, RootPairing.Base.support_mapOfPairingIn, support_rationalBase]
    simp
  exact h.trans ⟨fun h ↦ by exact exists_simpleIndex_eq_of_mem_support h,
    fun ⟨i, hi⟩ ↦ hi ▸ simpleIndex_mem_support i⟩

/-- The positive roots of the base are the positive roots of the type. -/
theorem isPos_chevalleyRootDatumBase_iff {γ : Fin t.numRoots} :
    (chevalleyRootDatumBase D).IsPos γ ↔ (t.simplyConnectedBase ht).IsPos γ :=
  (t.simplyConnectedBase ht).isPos_mapOfPairingIn_iff (Equiv.refl _) (pairingIn_eq D) γ

section Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- **Isomorphisms that respect the simple roots.** Let `P` be a root datum that is isomorphic to the root datum of the
Chevalley group, and let `b` be a base of `P`. Then there is an isomorphism that maps `b` to the base of the simple
roots of the Chevalley group, because the Weyl group acts transitively on the bases. -/
theorem exists_map_eq_chevalleyRootDatumBase [Finite ι] (b : P.Base)
    (h : Nonempty (P.Equiv (chevalleyRootDatum D))) :
    ∃ g : P.Equiv (chevalleyRootDatum D), b.map g = chevalleyRootDatumBase D := by
  classical
  obtain ⟨g⟩ := h
  obtain ⟨w, hw, -⟩ := (b.map g).existsUnique_map_eq (chevalleyRootDatumBase D)
  refine ⟨(w : (chevalleyRootDatum D).Aut).comp g, hw ▸ RootPairing.Base.ext ?_⟩
  simp only [RootPairing.Base.support_map_eq, Finset.image_image]
  rfl

variable {D} {b : P.Base} {g : P.Equiv (chevalleyRootDatum D)} (hg : b.map g = chevalleyRootDatumBase D)

include hg

/-- An isomorphism that maps a base `b` to the base of the simple roots maps the simple roots of `b` to the roots with
the numbers `t.simpleIndex ht i`. -/
theorem indexEquiv_mem_range_simpleIndex_iff_of_map_eq (i : ι) :
    g.indexEquiv i ∈ Set.range (t.simpleIndex ht) ↔ i ∈ b.support := by
  classical
  rw [← mem_support_chevalleyRootDatumBase_iff D, ← hg, RootPairing.Base.support_map_eq]
  exact g.indexEquiv.injective.mem_finset_image

/-- An isomorphism that maps a base `b` to the base of the simple roots maps the positive roots of `b` to the positive
roots. -/
theorem isPos_indexEquiv_iff_of_map_eq (i : ι) : (t.simplyConnectedBase ht).IsPos (g.indexEquiv i) ↔ b.IsPos i := by
  rw [← isPos_chevalleyRootDatumBase_iff D, ← hg, RootPairing.Base.isPos_map_iff]

end Base

/-- **The root datum of the simply connected Chevalley group and the Cartan type.** Let `P` be a reduced root datum with
a base of the Cartan type `t`, and suppose that the coroots span the cocharacters of `P`. If the weights of the lattice
of `D` span the whole weight lattice, then `P` is isomorphic to the root datum of the Chevalley group of `D`. -/
theorem nonempty_equiv_chevalleyRootDatum_of_hasCartanType {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} [P.IsReduced] {b : P.Base} (hb : HasCartanType P b t) (hP : P.corootSpan ℤ = ⊤)
    (hD : D.weightLattice = ⊤) : Nonempty (P.Equiv (chevalleyRootDatum D)) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  obtain ⟨e, he⟩ := hb.exists_supportEquiv_cartanMatrix_eq (hasCartanType_simplyConnectedRootDatum t ht)
  -- The coroots of the simply connected root datum contain the standard basis.
  have hQ : (t.simplyConnectedRootDatum ht).corootSpan ℤ = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℤ (Fin t.rank)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨t.simpleIndex ht i, by rw [coroot_simpleIndex, Pi.basisFun_apply]⟩
  obtain ⟨g, -⟩ := exists_indexEquiv_eq_of_pairing_eq (P := P) (Q := t.simplyConnectedRootDatum ht)
    (b.indexEquivOfCartanMatrixEq (t.simplyConnectedBase ht) e he)
    (fun i j ↦ by
      have h := b.pairingIn_indexEquivOfCartanMatrixEq (t.simplyConnectedBase ht) e he i j
      rwa [RootPairing.pairingIn_eq_pairing, RootPairing.pairingIn_eq_pairing] at h) hP hQ
  exact ⟨(simplyConnectedRootDatumEquiv D hD).comp g⟩

/-- **The structure constants for the root datum of the Chevalley group**: TauCeti's structure constants of the split
Lie algebra of the type `t` over `ℚ` for its Chevalley system. -/
noncomputable def chevalleyRootDatumConstants : (chevalleyRootDatum D).ChevalleyConstants :=
  t.chevalleyConstants ht (chevalleyRootDatum D) (Equiv.refl _) (chevalleyRootDatum_pairing D)

/-- If the sum of the roots `α` and `β` is a root, the entry of the table is the structure constant of TauCeti. -/
theorem chevalleyRootDatumConstants_structConst {α β γ : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β) :
    (chevalleyRootDatumConstants D).structConst α β = t.structureConstant ht α β := by
  refine (chevalleyConstants_structConst _ _ _ _ _ _ _).trans
    ((simplyConnectedChevalleyConstants_structConst_of_root_eq_add _ _ h).trans ((eq_structureConstant_iff h _).mpr ?_))
  simpa only [extendRootFamily_rootEquiv] using
    (t.isChevalleySystem_chevalleySystem ht).lie_eq_intStructureConstant_zsmul (t.rootEquiv ht α) (t.rootEquiv ht β)
      (t.rootEquiv ht γ) (LieSubalgebra.isNonZero_coe_root _) (coe_rootEquiv_eq_add_iff.mpr h)

end RootDatum

section LieAlgebra

open RootPairing

variable (k : Type u) [Field k]

/-- The Lie algebra of the Chevalley group of the datum `D` over `k`. -/
local notation "𝔏[" D ", " k "]" =>
  Derivation k (chevalleyGroup D k) (Bialgebra.CounitAlgebra k (chevalleyGroup D k) k)

/-- The homomorphism from the Chevalley Lie algebra over `ℤ` to the Lie algebra of the Chevalley group over `k`. It
maps the Cartan vector of `y` to the tangent vector of the torus with the coordinates `y`, and root vectors to root
vectors. -/
noncomputable def chevalleyLieHom : ChevalleyLieAlgebra (chevalleyRootDatumConstants D) →ₗ⁅ℤ⁆ 𝔏[D, k] :=
  ChevalleyLieAlgebra.liftLieHom (chevalleyRootDatumConstants D)
    ((chevalleyTorusVector D k).toAddMonoidHom.toIntLinearMap.comp
      ((Int.castAddHom k).toIntLinearMap.compLeft (Fin t.rank)))
    (chevalleyRootVector D k)
    (fun y z ↦ by exact lie_chevalleyTorusVector_torusVector D _ _)
    (fun y γ ↦ by
      refine (lie_chevalleyTorusVector_rootVector D _ γ).trans (Eq.trans ?_ (Int.cast_smul_eq_zsmul k _ _))
      refine congrArg (· • chevalleyRootVector D k γ) ?_
      rw [chevalleyRootDatum_toLinearMap_apply, dotProduct, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Int.cast_mul _ _).symm)
    (fun {β γ} h ↦ by
      have h' := (RootPairing.root_add_eq_zero_iff_of_pairingIn (Equiv.refl _) (pairingIn_eq D) β γ).mp h
      obtain rfl : γ = (t.simplyConnectedRootDatum ht).reflectionPerm β β :=
        (t.simplyConnectedRootDatum ht).root.injective (by
          rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          exact eq_neg_of_add_eq_zero_right h')
      exact lie_chevalleyRootVector_reflectionPerm D β)
    (fun {α β γ} h ↦ by
      have h' := (RootPairing.root_eq_add_iff_of_pairingIn (Equiv.refl _) (pairingIn_eq D) γ α β).mp h
      refine (lie_chevalleyRootVector_of_root_eq_add D h').trans ?_
      rw [chevalleyRootDatumConstants_structConst D h']
      exact Int.cast_smul_eq_zsmul k _ _)
    (fun {α β} h h₀ ↦ by
      exact lie_chevalleyRootVector_eq_zero D
        (mt (RootPairing.root_add_mem_range_iff_of_pairingIn (Equiv.refl _) (pairingIn_eq D) α β).mpr h)
        (mt (RootPairing.root_add_eq_zero_iff_of_pairingIn (Equiv.refl _) (pairingIn_eq D) α β).mpr h₀))

/-- The image of a Cartan vector is a tangent vector of the torus. -/
@[simp]
theorem chevalleyLieHom_cartan (y : Fin t.rank → ℤ) :
    chevalleyLieHom D k (ChevalleyLieAlgebra.cartan _ y) = chevalleyTorusVector D k fun i ↦ (y i : k) :=
  ChevalleyLieAlgebra.liftLieHom_cartan _ _ _ _ _ _ _ _ y

/-- The image of a root vector is the root vector. -/
@[simp]
theorem chevalleyLieHom_root (γ : Fin t.numRoots) :
    chevalleyLieHom D k (ChevalleyLieAlgebra.root _ γ) = chevalleyRootVector D k γ :=
  ChevalleyLieAlgebra.liftLieHom_root _ _ _ _ _ _ _ _ γ

/-- After the base change to `k` the homomorphism maps a basis to a basis. -/
private theorem bijective_liftBaseChange_chevalleyLieHom :
    Function.Bijective ((chevalleyLieHom D k).liftBaseChange k) := by
  let b := (ChevalleyLieAlgebra.basis (chevalleyRootDatumConstants D) (Pi.basisFun ℤ (Fin t.rank))).baseChange k
  let e := b.equiv (chevalleyLieBasis D k) (Equiv.refl _)
  have h (x) : (chevalleyLieHom D k).liftBaseChange k x = e x := by
    refine LinearMap.congr_fun (f := ((chevalleyLieHom D k).liftBaseChange k).toLinearMap) (g := e.toLinearMap)
      (b.ext fun j ↦ ?_) x
    refine Eq.trans ?_ (b.equiv_apply j (chevalleyLieBasis D k) (Equiv.refl _)).symm
    refine (congrArg ((chevalleyLieHom D k).liftBaseChange k) (Module.Basis.baseChange_apply _ _ j)).trans
      ((LieHom.liftBaseChange_tmul k (chevalleyLieHom D k) 1 _).trans ((one_smul k _).trans ?_))
    rcases j with j | γ
    · rw [ChevalleyLieAlgebra.basis_inl, chevalleyLieHom_cartan]
      refine Eq.trans (congrArg (chevalleyTorusVector D k) (funext fun i ↦ ?_)) (chevalleyLieBasis_inl D j).symm
      rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [ChevalleyLieAlgebra.basis_inr, chevalleyLieHom_root]
      exact (chevalleyLieBasis_inr D γ).symm
  exact (funext h : ⇑((chevalleyLieHom D k).liftBaseChange k) = e) ▸ e.bijective

/-- **The Lie algebra of the Chevalley group and the Chevalley Lie algebra.** The Lie algebra of the Chevalley group of
the datum `D` over a field `k` of any characteristic is isomorphic to the base change to `k` of the Chevalley Lie
algebra over `ℤ` for the root datum of the group. -/
noncomputable def chevalleyLieEquiv :
    k ⊗[ℤ] ChevalleyLieAlgebra (chevalleyRootDatumConstants D) ≃ₗ⁅k⁆ 𝔏[D, k] :=
  LieEquiv.ofBijective ((chevalleyLieHom D k).liftBaseChange k) (by exact bijective_liftBaseChange_chevalleyLieHom D k)

variable {k}

/-- The isomorphism `chevalleyLieEquiv` maps the Cartan vectors to the tangent vectors of the torus. -/
@[simp]
theorem chevalleyLieEquiv_tmul_cartan (a : k) (y : Fin t.rank → ℤ) :
    chevalleyLieEquiv D k (a ⊗ₜ ChevalleyLieAlgebra.cartan _ y) =
      a • chevalleyTorusVector D k fun i ↦ (y i : k) :=
  (LieHom.liftBaseChange_tmul k (chevalleyLieHom D k) a _).trans (congrArg (a • ·) (chevalleyLieHom_cartan D k y))

/-- The isomorphism `chevalleyLieEquiv` maps the root vectors to the root vectors. -/
@[simp]
theorem chevalleyLieEquiv_tmul_root (a : k) (γ : Fin t.numRoots) :
    chevalleyLieEquiv D k (a ⊗ₜ ChevalleyLieAlgebra.root _ γ) = a • chevalleyRootVector D k γ :=
  (LieHom.liftBaseChange_tmul k (chevalleyLieHom D k) a _).trans (congrArg (a • ·) (chevalleyLieHom_root D k γ))

section Comparison

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

variable (k) in
/-- **Comparison for every description of the root datum and every table of structure constants.** Let `P` be a root
datum with a base `b`, let `g` be an isomorphism of `P` with the root datum of the Chevalley group of `D`, and let `c`
be a table of Chevalley structure constants for `P`. Then there is an isomorphism `e` from the base change to `k` of the
Chevalley Lie algebra over `ℤ` with this table to the Lie algebra of the Chevalley group. It maps the Cartan vectors to
the tangent vectors of the torus with the corresponding coordinates, and the root vectors to the root vectors up to
signs, without a sign for the simple roots of `b`. -/
theorem exists_lieEquiv_chevalleyGroup (c : P.ChevalleyConstants) (b : P.Base) (g : P.Equiv (chevalleyRootDatum D)) :
    ∃ (s : ι → ℤˣ) (e : k ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ⁅k⁆ 𝔏[D, k]), (∀ i ∈ b.support, s i = 1) ∧
      (∀ y, e (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
        chevalleyTorusVector D k fun i ↦ (g.coweightEquiv.symm y i : k)) ∧
      ∀ i, e (1 ⊗ₜ ChevalleyLieAlgebra.root c i) = ((s i : ℤ) : k) • chevalleyRootVector D k (g.indexEquiv i) := by
  classical
  obtain ⟨s, ⟨hs, e, he₁, he₂⟩, -⟩ := ChevalleyLieAlgebra.existsUnique_exists_lieEquiv
    (c.reindex g.indexEquiv fun _ _ ↦ g.toHom.pairing) (chevalleyRootDatumConstants D) (b.map g) 1
  refine ⟨fun i ↦ s (g.indexEquiv i),
    (LieEquiv.baseChange k ((ChevalleyLieAlgebra.equivOfRootPairingEquiv c g).trans e)).trans (chevalleyLieEquiv D k),
    fun i hi ↦ hs ⟨g.indexEquiv i, ?_⟩, fun y ↦ ?_, fun i ↦ ?_⟩
  · rw [RootPairing.Base.support_map_eq]
    exact Finset.mem_image_of_mem _ hi
  · rw [LieEquiv.trans_apply, LieEquiv.baseChange_tmul, LieEquiv.trans_apply,
      ChevalleyLieAlgebra.equivOfRootPairingEquiv_cartan, he₁]
    exact (chevalleyLieEquiv_tmul_cartan D 1 _).trans (one_smul k _)
  · rw [LieEquiv.trans_apply, LieEquiv.baseChange_tmul, LieEquiv.trans_apply,
      ChevalleyLieAlgebra.equivOfRootPairingEquiv_root, he₂]
    rw [← TensorProduct.smul_tmul, zsmul_one]
    exact chevalleyLieEquiv_tmul_root D _ _

variable (k) in
/-- **Comparison for a root datum of a given Cartan type.** Let `P` be a reduced root datum with a base `b` of the
Cartan type `t`, and suppose that the coroots span the cocharacters of `P`. Let `D` be a datum such that the weights of
its lattice span the whole weight lattice, for example `t.scChevalleyDatum ht`, and let `c` be a table of Chevalley
structure constants for `P`. Then there are an isomorphism `g` of `P` with the root datum of the Chevalley group of `D`
that maps `b` to the simple roots, and an isomorphism `e` as in `exists_lieEquiv_chevalleyGroup`. -/
theorem exists_lieEquiv_chevalleyGroup_of_hasCartanType [P.IsReduced] {b : P.Base} (hb : HasCartanType P b t)
    (hP : P.corootSpan ℤ = ⊤) (hD : D.weightLattice = ⊤) (c : P.ChevalleyConstants) :
    ∃ (g : P.Equiv (chevalleyRootDatum D)) (s : ι → ℤˣ) (e : k ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ⁅k⁆ 𝔏[D, k]),
      b.map g = chevalleyRootDatumBase D ∧ (∀ i ∈ b.support, s i = 1) ∧
      (∀ y, e (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) =
        chevalleyTorusVector D k fun i ↦ (g.coweightEquiv.symm y i : k)) ∧
      ∀ i, e (1 ⊗ₜ ChevalleyLieAlgebra.root c i) = ((s i : ℤ) : k) • chevalleyRootVector D k (g.indexEquiv i) := by
  obtain ⟨g, hg⟩ :=
    exists_map_eq_chevalleyRootDatumBase D b (nonempty_equiv_chevalleyRootDatum_of_hasCartanType D hb hP hD)
  obtain ⟨s, e, h⟩ := exists_lieEquiv_chevalleyGroup D k c b g
  exact ⟨g, s, e, hg, h⟩

end Comparison

end LieAlgebra

end Functoriality
