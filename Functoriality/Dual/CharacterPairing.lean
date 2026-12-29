/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.LinearAlgebra.RootSystem.DualAction
import Functoriality.Local.ConjugateCocharacters

/-!
# Characters of a reductive group and the root datum

Let `G` be a connected reductive group over `F` with an absolute root datum `D`. A character `χ` of `G` over `F` is
given by its restriction to the maximal torus. This restriction is fixed by the Weyl group and by the Galois group, so
its pairing with the cocharacters of the torus is zero on the coroots and invariant under the Galois group.

## Main definitions

* `restrictedCharacter D χ`: the restriction of `χ` to the maximal torus of `D`, as an element of `X`.
* `characterPairing D χ y`: the pairing of this restriction with a cocharacter `y ∈ Y` of the torus.

## Main results

* `weylGroup_smul_restrictedCharacter`, `galoisAction_smul_restrictedCharacter`: the restriction is fixed by the Weyl
  group of the root datum and by the Galois group.
* `characterPairing_coroot`: the pairing with a coroot is zero.
* `characterPairing_galoisAction_smul`: the pairing is invariant under the action of the Galois group on `Y`.
-/

@[expose] public section

open TauCeti

namespace Functoriality

/-- Conjugation by a point does not change a character. -/
private theorem pointConjugationAlgHom_apply_groupLike {R A : Type*} [CommRing R] [CommRing A]
    [_root_.HopfAlgebra R A] (g : WithConv (A →ₐ[R] R)) (χ : GroupLike R A) :
    HopfAlgebra.pointConjugationAlgHom g χ.val = χ.val := by
  -- the value of `χ` at a conjugate of a point `x` with values in `A` is the value at `x`, because `A` is commutative
  have h := congrArg (χ.characterValue A) (HopfAlgebra.toConv_pointConjugationAlgHom g)
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h
  simpa using congrArg Units.val h

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)

/-- The **restriction to the maximal torus** of the characters of `G` over `F`. The characters of the torus over the
algebraic closure are identified with `X`. -/
noncomputable def restrictedCharacter : Additive (GroupLike F G.obj) →+ X :=
  D.characterEquiv.symm.toLinearMap.toAddMonoidHom.comp (MonoidHom.toAdditive
    ((groupLikeBaseChange (K := AlgebraicClosure F)).comp
      (CommHopfAlgCat.mkQuotient G.obj D.torus).hom.mapGroupLike))

/-- The restriction of `χ` as a character of the torus over the algebraic closure. -/
theorem characterEquiv_restrictedCharacter (χ : Additive (GroupLike F G.obj)) :
    (D.characterEquiv (restrictedCharacter D χ)).toMul = groupLikeBaseChange (K := AlgebraicClosure F)
      ((CommHopfAlgCat.mkQuotient G.obj D.torus).hom.mapGroupLike χ.toMul) :=
  congrArg Additive.toMul (D.characterEquiv.apply_symm_apply _)

/-- The Weyl group fixes the restriction of a character of `G`: it acts by conjugation with points of `G`. -/
private theorem apply_restrictedCharacter_of_mem_absoluteWeylGroup
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus))}
    (hw : w ∈ D.torus.absoluteWeylGroup D.isTorus) (χ : Additive (GroupLike F G.obj)) :
    w (D.characterEquiv (restrictedCharacter D χ)).toMul = (D.characterEquiv (restrictedCharacter D χ)).toMul := by
  rw [HopfIdeal.absoluteWeylGroup_def] at hw
  obtain ⟨g, u, hu, hg⟩ := (BialgHom.mem_weylGroup_characterRestriction_iff _
    (CommHopfAlgCat.mkQuotient_surjective _ _)).1 hw
  have h := hg (groupLikeBaseChange (K := AlgebraicClosure F) χ.toMul).val
  have hχ : Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure F) (AlgebraicClosure F))
      (CommHopfAlgCat.mkQuotient G.obj D.torus).hom (groupLikeBaseChange (K := AlgebraicClosure F) χ.toMul).val =
        (D.characterEquiv (restrictedCharacter D χ)).toMul.val := by
    rw [characterEquiv_restrictedCharacter]
    simp
  rw [pointConjugationAlgHom_apply_groupLike, hχ, hu] at h
  exact GroupLike.val_injective h.symm

/-- **The Weyl group of the root datum fixes the restrictions of the characters of `G`.** -/
theorem weylGroup_smul_restrictedCharacter {u : D.rootDatum.Aut} (hu : u ∈ D.rootDatum.weylGroup)
    (χ : Additive (GroupLike F G.obj)) : u • restrictedCharacter D χ = restrictedCharacter D χ := by
  obtain ⟨w, hw, h⟩ := exists_mem_absoluteWeylGroup D hu
  exact D.characterEquiv.injective (Additive.toMul.injective
    ((h _).trans (apply_restrictedCharacter_of_mem_absoluteWeylGroup D hw χ)))

/-- **The Galois group fixes the restrictions of the characters of `G` over `F`.** -/
theorem galoisAction_smul_restrictedCharacter (s : Field.absoluteGaloisGroup F) (χ : Additive (GroupLike F G.obj)) :
    D.galoisAction s • restrictedCharacter D χ = restrictedCharacter D χ := by
  -- this holds for the action on the characters of the torus, which is the same up to the Weyl group
  obtain ⟨u, hu, hs⟩ := D.exists_weylGroup_mul_eq_galoisAction s
  have h : D.torusGaloisAction s • restrictedCharacter D χ = restrictedCharacter D χ := by
    refine D.characterEquiv.injective (Additive.toMul.injective ?_)
    rw [D.characterEquiv_torusGaloisAction_smul, CommHopfAlgCat.toMul_smul, characterEquiv_restrictedCharacter,
      CommHopfAlgCat.smul_groupLikeBaseChange]
  rw [← hs, mul_smul, h, weylGroup_smul_restrictedCharacter D hu]

/-- The **pairing** `⟨χ, y⟩ ∈ ℤ` of a character `χ` of `G` over `F` with a cocharacter `y ∈ Y` of the maximal torus. The
composite of `y` and `χ` is the endomorphism `u ↦ u ^ ⟨χ, y⟩` of the multiplicative group. -/
noncomputable def characterPairing : Additive (GroupLike F G.obj) →+ Y →+ ℤ :=
  (LinearMap.toAddMonoidHom'.comp D.rootDatum.toLinearMap.toAddMonoidHom).comp (restrictedCharacter D)

/-- The pairing with a character `χ` is the pairing of the root datum with the restriction of `χ` to the torus. -/
theorem characterPairing_apply (χ : Additive (GroupLike F G.obj)) (y : Y) :
    characterPairing D χ y = D.rootDatum.toLinearMap (restrictedCharacter D χ) y :=
  rfl

/-- **The characters of `G` are orthogonal to the coroots.** -/
@[simp]
theorem characterPairing_coroot (χ : Additive (GroupLike F G.obj)) (i : ι) :
    characterPairing D χ (D.rootDatum.coroot i) = 0 := by
  -- the reflection fixes the restriction `x` of `χ`, so `⟨x, αᵢ^∨⟩ - ⟨x, αᵢ^∨⟩ * 2 = ⟨x, αᵢ^∨⟩`
  obtain ⟨w, hw, h⟩ := D.exists_reflection i
  have h₁ : D.rootDatum.reflection i (restrictedCharacter D χ) = restrictedCharacter D χ :=
    D.characterEquiv.injective (Additive.toMul.injective
      ((h _).trans (apply_restrictedCharacter_of_mem_absoluteWeylGroup D hw χ)))
  have h₂ := congrArg (fun x ↦ D.rootDatum.toLinearMap x (D.rootDatum.coroot i)) h₁
  simp only [RootPairing.reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    RootPairing.root_coroot_two, smul_eq_mul] at h₂
  rw [characterPairing_apply]
  change _ - D.rootDatum.toLinearMap (restrictedCharacter D χ) (D.rootDatum.coroot i) * 2 = _ at h₂
  omega

/-- **The pairing with a character of `G` over `F` is invariant under the action of the Galois group on `Y`.** -/
theorem characterPairing_galoisAction_smul (χ : Additive (GroupLike F G.obj)) (s : Field.absoluteGaloisGroup F)
    (y : Y) : characterPairing D χ (RootPairing.dualGaloisAction D.galoisAction s • y) = characterPairing D χ y := by
  rw [characterPairing_apply, characterPairing_apply, RootPairing.dualGaloisAction_apply,
    ← toLinearMap_smul_autFlip_smul D (D.galoisAction s) _ y, galoisAction_smul_restrictedCharacter]

end Functoriality
