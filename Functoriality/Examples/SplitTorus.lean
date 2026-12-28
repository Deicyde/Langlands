/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
public import Functoriality.Group.PinnedForm
public import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SolvableRadical

/-!
# The split torus: root datum, dual group and pinned form

The main theorem takes an absolute root datum, a dual group and a pinned form as data. This file gives the data for the
first example, the split torus `𝔾ₘⁿ` over a field `F`. It is the trivial group for `n = 0` and the multiplicative group
for `n = 1`.

* `splitTorus F n` is the group `𝔾ₘⁿ`. Its coordinate ring is the group algebra of `ℤⁿ`, so the characters are the
  monomials.
* `splitTorusRootData F n` is the absolute root datum: the characters and the cocharacters are `ℤⁿ` with the standard
  pairing, and there are no roots. The maximal torus is the whole group, it splits over `F` itself, and the Galois group
  acts trivially (`splitTorusRootData_galoisAction`). TauCeti has an absolute root datum for every torus
  (`AbsoluteRootData.ofTorus`), whose lattices are the geometric characters and their dual. Here both lattices are `ℤⁿ`,
  so that the dual torus and the Satake parameters have coordinates.
* `splitTorusDualGroup F n` is the dual group: the split torus over `ℂ` whose characters are the cocharacters of `𝔾ₘⁿ`,
  with the trivial action of the Galois group.
* `splitTorusPinnedForm k F n` is the pinned form: the split torus over the field of constants `k`, with the trivial
  action of the Galois group.

The dual group and the pinned form use the same pinning, over `ℂ` and over `k` (`splitTorusPinning`). The maximal torus
and the Borel subgroup are the whole group, given by the zero ideal, since a torus has no other Borel subgroup
(`isBorelOver_iff_eq_bot_of_torus`). There are no simple roots, and so no root vectors to choose.

The Satake parameters for this example are computed in `Functoriality.Examples.SplitTorusSatake`, and
`Functoriality.Examples.SplitTorusLift` treats automorphic characters and their functorial lifts.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct

namespace Functoriality

universe u

/-- The only Borel subgroup of a torus over a field is the torus itself, given by the zero ideal. -/
theorem isBorelOver_iff_eq_bot_of_torus {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hH : torusCommHopfAlgProperty K H) {B : HopfIdeal K H.obj} : B.IsBorelOver K H.obj ↔ B = ⊥ := by
  -- over the algebraic closure, the solvable radical of the torus is the whole torus
  refine HopfIdeal.isBorelOver_iff_isBorel.trans ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange ..).trans
    ((HopfIdeal.isBorelOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
      (hH.baseChange _).solvableRadicalDefiningIdeal_eq_bot).trans
        ((and_iff_right (AlgebraicClosure.isAlgClosed K)).trans ?_)))
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact (CommHopfAlgCat.baseChangeHopfIdeal_injective (K := AlgebraicClosure K)).eq_iff

section Pinning

variable (R : Type) (n : ℕ)

/-- The **split torus** `𝔾ₘⁿ` over a ring `R`, given by the group algebra of its character lattice `ℤⁿ`. -/
noncomputable abbrev splitTorus [CommRing R] : FiniteTypeCommHopfAlgCat.{0, 0} R :=
  DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{0} (Fin n)))

/-- The split torus is smooth. -/
instance smooth_splitTorus [CommRing R] : Algebra.Smooth R (splitTorus R n).obj :=
  SplitTorus.algebraSmooth_coordinateRing R _

/-- The **pinning** of the split torus: the maximal torus and the Borel subgroup are the whole group, and there are no
simple roots. -/
noncomputable def splitTorusPinning [Field R] : Pinning R (splitTorus R n).obj n where
  reductive := by exact SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R n
  torus :=
    { coordinateMap := 𝟙 _
      surjective := Function.surjective_id
      maximal K _ _ _ := by
        have h := (HopfIdeal.kerOfSurjective_eq_bot_iff (_root_.CommHopfAlgCat.Hom.hom (𝟙 (splitTorus R n).obj))
          Function.surjective_id).mpr Function.injective_id
        exact h ▸ HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot (SplitTorus.splitTorus_coordinateRing R _).torus K }
  borel := ⊥
  isBorel := (isBorelOver_iff_eq_bot_of_torus (SplitTorus.splitTorus_coordinateRing R _).torus).mpr rfl
  borel_le_torus := bot_le
  rootSpaceEquiv α := (SplitMaximalTorus.not_isSimpleRoot_of_isCocomm _ _ _ α.2).elim

end Pinning

section RootDatum

variable (F : Type) [Field F] (n : ℕ)

/-- The quotient of the split torus by the zero ideal is a split torus. -/
private theorem splitTorus_quotient_bot :
    splitTorusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient (splitTorus F n) ⊥) :=
  (splitTorusCommHopfAlgProperty F).prop_of_iso (FiniteTypeCommHopfAlgCat.quotientBotIso _).symm
    (SplitTorus.splitTorus_coordinateRing F _)

/-- The **absolute root datum** of the split torus: the lattices `ℤⁿ` and `ℤⁿ` with the standard pairing, and no roots.
The maximal torus is the whole group, and the splitting field is `F`. -/
noncomputable def splitTorusRootData :
    AbsoluteRootData (splitTorus F n) PEmpty.{1} (ULift.{0} (Fin n) →₀ ℤ) (ULift.{0} (Fin n) → ℤ) where
  reductive := by exact (SplitTorus.splitTorus_coordinateRing F _).reductive
  torus := ⊥
  isMaximalTorus_baseChange :=
    HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_bot (SplitTorus.splitTorus_coordinateRing F _).torus _
  rootDatum := .ofIsEmpty PEmpty SplitTorus.dotPairing
  isReduced := inferInstance
  base := .ofIsEmpty _
  characterEquiv := (SplitTorus.characterLatticeEquiv F (ULift.{0} (Fin n))).symm.toIntLinearEquiv.trans
    (CommHopfAlgCat.additiveCharacterLinearEquiv (CommHopfAlgCat.quotientBotIso (splitTorus F n).obj).symm)
  image_range_root := by
    rw [HopfIdeal.absoluteRoots_eq_empty_of_isCocomm, Set.range_eq_empty, Set.image_empty]
  exists_reflection := isEmptyElim
  splittingField := ⊥
  split := by exact (splitTorus_quotient_bot F n).baseChange _

/-- The character `m ∈ ℤⁿ` of the split torus is the monomial with the exponents `m`. -/
theorem splitTorusRootData_characterEquiv_val (m : ULift.{0} (Fin n) →₀ ℤ) :
    ((splitTorusRootData F n).characterEquiv m).toMul.val = 1 ⊗ₜ[F]
      (CommHopfAlgCat.mkQuotient (splitTorus F n).obj ⊥).hom (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) := by
  change (CommHopfAlgCat.additiveCharacterLinearEquiv (CommHopfAlgCat.quotientBotIso (splitTorus F n).obj).symm
    ((SplitTorus.characterLatticeEquiv F _).symm m)).toMul.val = _
  rw [CommHopfAlgCat.additiveCharacterLinearEquiv_apply, CommHopfAlgCat.toMul_additiveCharacterMap,
    CommHopfAlgCat.val_geometricCharacterMap, SplitTorus.characterLatticeEquiv_symm_apply_toMul_val,
    CommHopfAlgCat.baseChangeMap_apply_tmul, Iso.symm_hom, CommHopfAlgCat.quotientBotIso_inv]
  rfl

/-- The pairing of characters and cocharacters of the split torus is the standard one, `⟨m, y⟩ = ∑ i, m i * y i`. -/
theorem splitTorusRootData_toLinearMap : (splitTorusRootData F n).rootDatum.toLinearMap = SplitTorus.dotPairing :=
  RootPairing.ofIsEmpty_toLinearMap _

/-- The Galois group acts trivially on the root datum of the split torus. -/
theorem splitTorusRootData_galoisAction : (splitTorusRootData F n).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_eq_one_of_split _ (splitTorus_quotient_bot F n)

/-- The **dual group** of the split torus: the split torus over `ℂ` whose characters are the cocharacters `ℤⁿ` of the
split torus over `F`, with the trivial action of the Galois group. -/
noncomputable def splitTorusDualGroup : DualGroup (splitTorusRootData F n) where
  coord := (splitTorus ℂ n).obj
  rank := n
  pinning := splitTorusPinning ℂ n
  charEquiv := (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm.toAddEquiv
  isSimpleRoot_iff y := iff_of_false (SplitMaximalTorus.not_isSimpleRoot_of_isCocomm _ _ _) fun ⟨i, _⟩ ↦ i.elim
  reflection_mem_weylGroup i := i.elim
  action := 1
  isOpen_ker_action := by simp
  comapOfIso_action σ := by
    rw [splitTorusRootData_galoisAction]
    refine (Pinning.comapOfIso_refl _).trans ((Pinning.reindex_refl _).symm.trans (congrArg _ ?_))
    ext m
    simp

end RootDatum

section PinnedForm

variable (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ)

/-- The isomorphism of the split tori over `k` and over `F`, over the algebraic closure of `F`: it is the identity on
monomials. -/
noncomputable def splitTorusEquiv :
    AlgebraicClosure F ⊗[k] (splitTorus k n).obj ≃ₐc[AlgebraicClosure F] AlgebraicClosure F ⊗[F] (splitTorus F n).obj :=
  (MonoidAlgebra.scalarTensorBialgEquiv k (AlgebraicClosure F)).trans
    (MonoidAlgebra.scalarTensorBialgEquiv F (AlgebraicClosure F)).symm

/-- The isomorphism of the split tori over `k` and over `F` is defined over `F`: it extends the scalars of the
coefficients. -/
theorem splitTorusEquiv_one_tmul (a : (splitTorus k n).obj) :
    splitTorusEquiv k F n (1 ⊗ₜ a) = 1 ⊗ₜ MonoidAlgebra.scalarTensorBialgEquiv k F (1 ⊗ₜ a) :=
  (MonoidAlgebra.scalarTensorBialgEquiv F (AlgebraicClosure F)
    (G := Multiplicative (ULift.{0} (Fin n) →₀ ℤ))).symm_apply_eq.mpr
    (MonoidAlgebra.scalarTensorBialgEquiv_tmul_scalarTensorBialgEquiv_one_tmul F (AlgebraicClosure F) 1 a).symm

/-- The **pinned form** of the split torus: the split torus over the field of constants `k`, with the trivial action of
the Galois group. -/
noncomputable def splitTorusPinnedForm : PinnedForm k (splitTorus F n) where
  split := (splitTorus k n).obj
  rank := n
  pinning := splitTorusPinning k n
  action := 1
  isOpen_ker_action := by simp
  exists_reindex σ := ⟨.refl _, (Pinning.comapOfIso_refl _).trans (Pinning.reindex_refl _).symm⟩
  equiv := splitTorusEquiv k F n
  equiv_mem_range a := ⟨1 ⊗ₜ MonoidAlgebra.scalarTensorBialgEquiv k F (1 ⊗ₜ a), by
    rw [splitTorusEquiv_one_tmul]
    simp⟩
  smul_equiv σ a := by
    change _ = splitTorusEquiv k F n (1 ⊗ₜ a)
    rw [splitTorusEquiv_one_tmul, Field.absoluteGaloisGroup.smul_tmul, smul_one]

end PinnedForm

end Functoriality
