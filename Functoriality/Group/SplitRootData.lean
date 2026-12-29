/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Lattice
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The absolute root datum of a split reductive group

Let `G` be a reductive group over a field `F`. An absolute root datum of `G` refers to characters over the algebraic
closure of `F`. If `T` is a split maximal torus of `G` over `F`, then the characters of `T` are defined over `F`, and
everything can be computed there. This file constructs an absolute root datum from data over `F`.

* `SplitMaximalTorus.characterEquiv T`: the characters of `T` over the algebraic closure of `F` are `ℤʳ`. The character
  `m` is the monomial with the exponents `m`. In terms of functions on `G` this is
  `SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq`.
* `AbsoluteRootData.ofSplit hG T P b hroot hrefl`: the absolute root datum of `G`, for a root datum `P` with the
  character lattice `ℤʳ` and a base `b`. One has to check over `F` that the roots of `P` are the nonzero weights of `T`
  on the Lie algebra of `G`, and that the reflections in the simple roots are given by elements of `G(F)`.
* `AbsoluteRootData.galoisAction_ofSplit`: the Galois group acts trivially on it.

The group `GL_n` is treated in this way in `Functoriality.Examples.GeneralLinear`.

A version of [TauCeti](https://github.com/TauCetiProject/TauCeti) that is newer than the one that this project uses has
the same constructions, in `TauCeti/Algebra/AlgebraicGroup/SplitTorus/AbsoluteRoot.lean` and
`TauCeti/Algebra/AlgebraicGroup/Reductive/AbsoluteRootData/Split.lean`. The names, the arguments and their order are the
same here, and the proofs are different. So when the project moves to such a version, everything in this file except
`SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq` can be deleted.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {r : ℕ}

section Characters

/-! ### The characters over the algebraic closure -/

variable (T : SplitMaximalTorus F G.obj r)

/-- The characters of a split maximal torus over the algebraic closure of `F` are `ℤʳ`: the character `m` is the
monomial with the exponents `m`. -/
noncomputable def SplitMaximalTorus.characterEquiv : (ULift.{0} (Fin r) →₀ ℤ) ≃ₗ[ℤ]
    CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient G.obj T.definingIdeal) :=
  (SplitTorus.characterLatticeEquiv F (ULift.{0} (Fin r))).symm.toIntLinearEquiv.trans
    (CommHopfAlgCat.additiveCharacterLinearEquiv ((ObjectProperty.ι _).mapIso T.coordinateIso)).symm

/-- The character `m` is the monomial with the exponents `m`, as an element of the coordinate ring of the torus over the
algebraic closure. -/
theorem SplitMaximalTorus.val_characterEquiv (m : ULift.{0} (Fin r) →₀ ℤ) :
    (SplitMaximalTorus.characterEquiv T m).toMul.val =
      1 ⊗ₜ[F] T.coordinateIso.inv.hom.hom (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) := by
  rw [SplitMaximalTorus.characterEquiv, LinearEquiv.trans_apply, CommHopfAlgCat.additiveCharacterLinearEquiv_symm_apply,
    CommHopfAlgCat.toMul_additiveCharacterMap, CommHopfAlgCat.val_geometricCharacterMap, AddEquiv.coe_toIntLinearEquiv,
    SplitTorus.characterLatticeEquiv_symm_apply_toMul_val, CommHopfAlgCat.baseChangeMap_apply_tmul]
  rfl

/-- The coordinate isomorphism of the torus identifies the two ways to restrict a function to the torus. -/
private theorem coordinateIso_inv_coordinateMap (h : G.obj) :
    T.coordinateIso.inv.hom.hom (T.coordinateMap.hom h) = (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h := by
  have hh : T.coordinateIso.hom.hom.hom ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h) =
      T.coordinateMap.hom h := congrArg (fun f ↦ f.hom.hom h) T.mkQuotient_comp_coordinateIso_hom
  rw [← hh]
  exact congrArg (fun f ↦ f.hom.hom ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h))
    T.coordinateIso.hom_inv_id

/-- The character `m ∈ ℤʳ` of a split maximal torus is the class of every function on the group whose restriction to the
torus is the monomial with the exponents `m`. -/
theorem SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq {m : ULift.{0} (Fin r) →₀ ℤ} {h : G.obj}
    (hm : T.coordinateMap.hom h = MonoidAlgebra.single (Multiplicative.ofAdd m) 1) :
    (SplitMaximalTorus.characterEquiv T m).toMul.val =
      1 ⊗ₜ[F] (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h := by
  rw [SplitMaximalTorus.val_characterEquiv, ← coordinateIso_inv_coordinateMap, hm]
  rfl

/-- The identification of `ℤʳ` with the characters of the torus, for the characters written multiplicatively. -/
private noncomputable def characterMulEquiv : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T.definingIdeal) :=
  AddEquiv.toMultiplicativeLeft (SplitMaximalTorus.characterEquiv T).toAddEquiv

/-- The two forms of the identification of `ℤʳ` with the characters agree. -/
private theorem characterMulEquiv_ofAdd (m : ULift.{0} (Fin r) →₀ ℤ) :
    characterMulEquiv T (Multiplicative.ofAdd m) = (SplitMaximalTorus.characterEquiv T m).toMul :=
  rfl

/-- A combination of the characters `m ∈ ℤʳ` with coefficients in `F` is the corresponding function on the torus. -/
private theorem liftGroupLike_characterMulEquiv (y : MonoidAlgebra F (Multiplicative (ULift.{0} (Fin r) →₀ ℤ))) :
    MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F)
      (characterMulEquiv T) (MonoidAlgebra.mapAlgHom _ (Algebra.ofId F (AlgebraicClosure F)) y)) =
      1 ⊗ₜ[F] T.coordinateIso.inv.hom.hom y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, tmul_add]
  | single x a =>
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
    have ha : (MonoidAlgebra.single (Multiplicative.ofAdd m) a : MonoidAlgebra F _) =
        a • MonoidAlgebra.single (Multiplicative.ofAdd m) 1 := by simp
    rw [MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.domCongr_single, GroupLike.liftGroupLikeBialgHom_single,
      characterMulEquiv_ofAdd, SplitMaximalTorus.val_characterEquiv, ha, map_smul, tmul_smul, Algebra.ofId_apply,
      algebraMap_smul]
    rfl

variable (hT : Submodule.span (AlgebraicClosure F) (Set.range (GroupLike.val (R := AlgebraicClosure F)
  (A := AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj T.definingIdeal))) = ⊤)

/-- The restriction of a function on `G` to the torus over the algebraic closure, as a combination of characters. -/
private theorem characterRestriction_one_tmul (h : G.obj) :
    (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT (1 ⊗ₜ h) =
      MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F) (characterMulEquiv T)
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId F (AlgebraicClosure F)) (T.coordinateMap.hom h)) := by
  rw [BialgHom.characterRestriction_eq_iff, liftGroupLike_characterMulEquiv, coordinateIso_inv_coordinateMap]
  rfl

/-- Restriction to the torus over the algebraic closure is the base change of the restriction over `F`, up to the names
of the characters. -/
private theorem characterRestriction_eq :
    (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT =
      (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure F) (AlgebraicClosure F)
        (characterMulEquiv T)).toBialgHom.comp (T.baseChange (AlgebraicClosure F)).coordinateMap.hom := by
  refine BialgHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, hy, hz, map_add]
  | tmul c h =>
    have hc : c ⊗ₜ[F] h = c • ((1 : AlgebraicClosure F) ⊗ₜ[F] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, characterRestriction_one_tmul]
    congr 1
    rw [BialgHom.comp_apply, SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul]
    rfl

/-- The roots of the torus over the algebraic closure are its roots over `F`. -/
private theorem characterMulEquiv_mem_iff (x : Multiplicative (ULift.{0} (Fin r) →₀ ℤ)) :
    characterMulEquiv T x ∈ Derivation.nontrivialAdjointWeights
        ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT) ↔
      x ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  rw [← T.nontrivialAdjointWeights_baseChange (AlgebraicClosure F), characterRestriction_eq,
    Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
    Derivation.adjointWeightSpace_domCongr]
  exact and_congr_left' (not_congr (map_eq_one_iff _ (characterMulEquiv T).injective))

/-- Conjugation by a rational point commutes with the extension of scalars to the algebraic closure. -/
private theorem pointConjugationAlgHom_one_tmul (g : WithConv (G.obj →ₐ[F] F)) (h : G.obj) :
    HopfAlgebra.pointConjugationAlgHom (AlgHom.pointsBaseChange (AlgebraicClosure F) g) (1 ⊗ₜ h) =
      1 ⊗ₜ[F] HopfAlgebra.pointConjugationAlgHom g h := by
  have h1 := CommHopfAlgCat.baseChangeMap_smul (S := AlgebraicClosure F) g (𝟙 G.obj)
  rw [(CommHopfAlgCat.smul_hom_def g (𝟙 G.obj)).trans (Category.comp_id _),
    ← CommHopfAlgCat.baseChangeFunctor_map (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id] at h1
  have h2 := congrArg (fun f ↦ f.hom.toAlgHom (1 ⊗ₜ h)) h1
  rw [CommHopfAlgCat.innerConjugationIso_hom_toAlgHom] at h2
  refine h2.symm.trans ((CommHopfAlgCat.baseChangeMap_apply_tmul ..).trans (congrArg _ ?_))
  exact AlgHom.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom G.obj g) h

/-- The Weyl group of the torus over `F` acts on the characters over the algebraic closure by elements of the Weyl group
there. -/
private theorem conj_characterMulEquiv_mem_weylGroup {w : MulAut (Multiplicative (ULift.{0} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    (characterMulEquiv T).symm.trans (MulEquiv.trans w (characterMulEquiv T)) ∈
      BialgHom.weylGroup ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT)
        (BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)) := by
  rw [BialgHom.mem_weylGroup_iff] at hw ⊢
  obtain ⟨g, hg⟩ := hw
  refine ⟨AlgHom.pointsBaseChange (AlgebraicClosure F) g, AlgHom.ext fun x ↦ ?_⟩
  rw [← map_inv]
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, hy, hz, map_add]
  | tmul c h =>
    have hc : c ⊗ₜ[F] h = c • ((1 : AlgebraicClosure F) ⊗ₜ[F] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul]
    congr 1
    have hgh : T.coordinateMap.hom (HopfAlgebra.pointConjugationAlgHom g⁻¹ h) =
        MonoidAlgebra.domCongr F F w (T.coordinateMap.hom h) := AlgHom.congr_fun hg h
    simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    rw [pointConjugationAlgHom_one_tmul, characterRestriction_one_tmul, characterRestriction_one_tmul, hgh]
    generalize T.coordinateMap.hom h = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single x a => simp

end Characters

/-! ### The absolute root datum -/

variable (hG : reductiveCommHopfAlgProperty F G) (T : SplitMaximalTorus F G.obj r) {ι Y : Type} [AddCommGroup Y]
  (P : RootDatum ι (ULift.{0} (Fin r) →₀ ℤ) Y) (b : P.Base)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
    ∀ m, w (Multiplicative.ofAdd m) = Multiplicative.ofAdd (P.reflection i m))

/-- The **absolute root datum of a split reductive group** `G` over `F`, from a split maximal torus `T` over `F` and a
root datum `P` with a base on the characters `ℤʳ` of `T`. The roots have to be the nonzero weights of `T` on the Lie
algebra of `G` (`hroot`), and the reflections in the simple roots have to be given by elements of `G(F)` that normalize
`T` (`hrefl`). The Galois group acts trivially (`AbsoluteRootData.galoisAction_ofSplit`). -/
noncomputable def AbsoluteRootData.ofSplit : AbsoluteRootData G ι (ULift.{0} (Fin r) →₀ ℤ) Y where
  reductive := hG
  torus := T.definingIdeal
  isMaximalTorus_baseChange := T.isMaximalTorus_geometricFiber (AlgebraicClosure F)
  rootDatum := P
  isReduced := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    exact b.isReduced
  base := b
  characterEquiv := SplitMaximalTorus.characterEquiv T
  image_range_root := by
    ext χ
    obtain ⟨m, rfl⟩ := (SplitMaximalTorus.characterEquiv T).surjective χ
    rw [HopfIdeal.mem_absoluteRoots_iff, ← characterMulEquiv_ofAdd, characterMulEquiv_mem_iff, ← hroot,
      (SplitMaximalTorus.characterEquiv T).injective.mem_set_image]
    simp
  exists_reflection i := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    -- the simple reflections generate the Weyl group, which contains the reflection in the root `i`
    obtain ⟨w, hw, hw'⟩ := BialgHom.exists_mem_weylGroup_forall_ofAdd_smul (M := ULift.{0} (Fin r) →₀ ℤ)
      T.coordinateMap.hom T.surjective b hrefl (RootPairing.weylGroup.ofIdx P i)
    have h (m) : w (Multiplicative.ofAdd m) = Multiplicative.ofAdd (P.reflection i m) := by
      rw [hw', RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
    rw [HopfIdeal.absoluteWeylGroup_def]
    exact ⟨_, conj_characterMulEquiv_mem_weylGroup T _ hw, fun m ↦ congrArg (characterMulEquiv T)
      ((h m).symm.trans (congrArg w ((characterMulEquiv T).symm_apply_apply _).symm))⟩
  splittingField := ⊥
  split := by exact T.splitTorus_quotient.baseChange _

/-- The Galois group acts trivially on the root datum of a split group. -/
theorem AbsoluteRootData.galoisAction_ofSplit : (AbsoluteRootData.ofSplit hG T P b hroot hrefl).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_eq_one_of_split _ T.splitTorus_quotient

end Functoriality
