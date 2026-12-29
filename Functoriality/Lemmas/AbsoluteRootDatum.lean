/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ParametrizedTorus
public import Functoriality.Lemmas.TorusRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic

/-!
# The maximal torus of absolute root data over the algebraic closure

Absolute root data `D` of a reductive group `G` over a field `F` (`TauCeti.AbsoluteRootData`) contain a maximal torus
of `G` over `F` and an identification of its characters over the algebraic closure with a lattice `X`. This file turns
them into a parametrized maximal torus `torusCoordinate D` of `G` over the algebraic closure.

* The root datum of `D` is the root datum of this torus (`hasRootDatum_torusCoordinate`).
* The Galois group acts on the characters of this torus by `D.torusGaloisAction` (`actsThrough_torusCoordinate`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

universe u v w

variable {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {ι : Type v} {X : Type u} {Y : Type w}
  [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)

/-- The characters of the maximal torus of absolute root data, in multiplicative notation. -/
noncomputable def torusCharacterMulEquiv :
    GroupLike (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] (CommHopfAlgCat.quotient G.obj D.torus)) ≃*
      Multiplicative X :=
  AddEquiv.toMultiplicativeRight D.characterEquiv.symm.toAddEquiv

/-- The map `torusCharacterMulEquiv D` is inverse to `D.characterEquiv`. -/
@[simp]
theorem torusCharacterMulEquiv_characterEquiv (x : X) :
    torusCharacterMulEquiv D (D.characterEquiv x).toMul = Multiplicative.ofAdd x := by
  simp [torusCharacterMulEquiv]

/-- The coordinate algebra of the torus over the algebraic closure is spanned by characters. -/
theorem span_groupLike_quotient_torus :
    Submodule.span (AlgebraicClosure F) (Set.range (GroupLike.val (R := AlgebraicClosure F)
      (A := AlgebraicClosure F ⊗[F] (CommHopfAlgCat.quotient G.obj D.torus)))) = ⊤ :=
  (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top

/-- **The maximal torus of absolute root data over the algebraic closure, parametrized by the character lattice**: the
restriction of functions from the group to the torus, as a homomorphism to the group algebra of the lattice. -/
noncomputable def torusCoordinate :
    AlgebraicClosure F ⊗[F] G.obj →ₐc[AlgebraicClosure F] MonoidAlgebra (AlgebraicClosure F) (Multiplicative X) :=
  characterCoordinate (CommHopfAlgCat.mkQuotient G.obj D.torus).hom (span_groupLike_quotient_torus D)
    (torusCharacterMulEquiv D)

/-- The parametrized torus is a closed subgroup. -/
theorem torusCoordinate_surjective : Function.Surjective (torusCoordinate D :) :=
  characterCoordinate_surjective (CommHopfAlgCat.mkQuotient_surjective G.obj D.torus)

/-- A function vanishes on the parametrized torus exactly if it belongs to the ideal of the torus of `D`. -/
theorem torusCoordinate_eq_zero_iff (a : AlgebraicClosure F ⊗[F] G.obj) :
    torusCoordinate D a = 0 ↔ a ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) D.torus := by
  rw [torusCoordinate, characterCoordinate_eq_zero_iff, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
    CommHopfAlgCat.hom_baseChangeMap]

/-- **The root datum of absolute root data is the root datum of the maximal torus over the algebraic closure.** -/
theorem hasRootDatum_torusCoordinate : HasRootDatum (torusCoordinate D :) D.rootDatum where
  surjective := torusCoordinate_surjective D
  isMaximalTorus := by
    convert D.isMaximalTorus_baseChange using 1
    exact HopfIdeal.ext fun x ↦ (HopfIdeal.mem_kerOfSurjective ..).trans (torusCoordinate_eq_zero_iff D x)
  nontrivialAdjointWeights_eq := by
    ext m
    obtain ⟨χ, rfl⟩ := (torusCharacterMulEquiv D).surjective m
    refine (mem_nontrivialAdjointWeights_characterCoordinate_iff χ).trans ?_
    refine (D.torus.mem_absoluteRoots_iff D.isTorus (χ := Additive.ofMul χ)).symm.trans ?_
    refine D.mem_absoluteRoots_iff.trans (exists_congr fun i ↦ ?_)
    dsimp only
    rw [← torusCharacterMulEquiv_characterEquiv D, (torusCharacterMulEquiv D).injective.eq_iff]
    exact Additive.toMul.injective.eq_iff.symm
  reflection_mem_weylGroup i := by
    obtain ⟨w, hw, h⟩ := D.exists_reflection i
    rw [HopfIdeal.absoluteWeylGroup_def] at hw
    refine mem_weylGroup_characterCoordinate (CommHopfAlgCat.mkQuotient_surjective G.obj D.torus) hw fun χ ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ := ⟨D.characterEquiv.symm (.ofMul χ), by simp⟩
    rw [← h, torusCharacterMulEquiv_characterEquiv, torusCharacterMulEquiv_characterEquiv]
    rfl

/-- The Galois group acts on the maximal torus of absolute root data over the algebraic closure through its action on
the character lattice. -/
theorem actsThrough_torusCoordinate (σ : Field.absoluteGaloisGroup F) :
    ActsThrough (F := F) (A := G.obj) (Field.absoluteGaloisGroup.toAlgEquiv σ) (torusCoordinate D :)
      (MulDistribMulAction.toMulAut D.rootDatum.Aut (Multiplicative X) (D.torusGaloisAction σ)) := by
  refine actsThrough_characterCoordinate _ fun χ ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ := ⟨D.characterEquiv.symm (.ofMul χ), by simp⟩
  have h : Field.absoluteGaloisGroup.toAlgEquiv σ • (D.characterEquiv x).toMul =
      (D.characterEquiv (D.torusGaloisAction σ • x)).toMul := by
    rw [D.characterEquiv_torusGaloisAction_smul, CommHopfAlgCat.toMul_smul,
      ← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, MulEquiv.symm_apply_apply]
  rw [h, torusCharacterMulEquiv_characterEquiv, torusCharacterMulEquiv_characterEquiv]
  rfl

end Functoriality
