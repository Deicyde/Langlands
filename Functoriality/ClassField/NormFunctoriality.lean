/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Functoriality.FunctionField.IdeleNorm
public import Functoriality.Weil.FiniteExtension
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
import Functoriality.Weil.PlaceExtension
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization

/-!
# Reciprocity and norms

Let `F' / F` be a finite extension of global function fields with an embedding `ι` of `F'` in the separable closure of
`F`. Then the Weil group of `F'` is a subgroup of the Weil group of `F`, by the homomorphism `WeilGroup.extend k k' ι`.
By `ideleCharacter`, a character of the Weil group of `F` has a character of the ideles of `F` that belongs to it.

* `mk_weilTransfer_eq_weilArtinMap`: for a finite extension of local fields, the Artin maps are compatible with the norm
  and the inclusion of the Weil groups.
* `ideleCharacterAt_comp_extend`, `ideleCharacter_comp_extend`: the restriction of characters to the Weil group of `F'`
  corresponds to the composition with the norm, for the characters of `F_vˣ` and for the characters of the ideles.

*Proof.* Let `w` be a place of `F'` above `v`. The inclusion of the Weil group of `F'_w` in the one of `F_v` is
compatible with the inclusion of the global Weil groups (`exists_extend_weilRestriction_eq`). So the local statement
gives the global one at the ideles that are concentrated at `w`, and these ideles determine a character.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

/-- **Local reciprocity and norms**: let `L / K` be a finite extension of nonarchimedean local fields. If an element of
the Weil group of `L` represents the Artin symbol of `y ∈ Lˣ`, then its image in the Weil group of `K` represents the
Artin symbol of the norm of `y`. -/
theorem mk_weilTransfer_eq_weilArtinMap {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] (j : L →ₐ[K] SeparableClosure K)
    {a : ClassFieldTheory.WeilGroup L} {y : Lˣ}
    (h : (a : TopologicalAbelianization (ClassFieldTheory.WeilGroup L)) = ClassFieldTheory.weilArtinMap L y) :
    (ClassFieldTheory.weilTransfer K L j a : TopologicalAbelianization (ClassFieldTheory.WeilGroup K)) =
      ClassFieldTheory.weilArtinMap K (TauCeti.Algebra.normUnits K y) := by
  -- compare the images in the abelianized Galois group, where this is the norm functoriality of the Artin map
  apply ClassFieldTheory.injective_weilToAbsoluteAbelianization K
  rw [ClassFieldTheory.weilToAbsoluteAbelianization_weilArtinMap, ClassFieldTheory.weilToAbsoluteAbelianization_mk,
    ClassFieldTheory.weilToAbsolute_weilTransfer]
  apply ClassFieldTheory.artinMap_norm
  rw [← ClassFieldTheory.weilToAbsoluteAbelianization_weilArtinMap, ← h,
    ClassFieldTheory.weilToAbsoluteAbelianization_mk]

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F'] (ι : F' →ₐ[F] SeparableClosure F)

/-- Reciprocity and norms at one place: if the character `χ` of `F_vˣ` belongs to the character `c` of the Weil group of
`F`, then the character of `F'_wˣ` that belongs to the restriction of `c` to the Weil group of `F'` is `χ ∘ N`. -/
theorem ideleCharacterAt_comp_extend (c : WeilGroup k F →ₜ* ℂˣ) {v : Place k F} {w : Place k' F'}
    (h : w.restrict k F = v) :
    ideleCharacterAt w (c.comp (WeilGroup.extend k k' ι)) = (ideleCharacterAt v c).comp (completionNorm h) := by
  lift w to {w : Place k' F' // w.restrict k F = v} using h
  obtain ⟨i, j, hj⟩ := exists_placeEmbedding_algHom_completion_eq ι w
  obtain ⟨i', hi'⟩ := exists_extend_weilRestriction_eq hj
  ext y : 1
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.weilArtinMap w.val.Completion y)
  have ha' := mk_weilTransfer_eq_weilArtinMap j ha
  rw [ideleCharacterAt_apply _ i' ha]
  change (c (WeilGroup.extend k k' ι (weilRestriction i' a)))⁻¹ = ideleCharacterAt v c (completionNorm h y)
  rw [hi', ideleCharacterAt_apply c i (x := completionNorm h y) ha']

/-- **Reciprocity and norms**: the restriction of a character `c` of the Weil group of `F` to the Weil group of `F'`
belongs to the character of the ideles of `F` that belongs to `c`, composed with the norm. -/
theorem ideleCharacter_comp_extend (c : WeilGroup k F →ₜ* ℂˣ) :
    ideleCharacter (c.comp (WeilGroup.extend k k' ι)) = (ideleCharacter c).comp (Idele.norm k k' F F') := by
  let χ' := ideleCharacter (c.comp (WeilGroup.extend k k' ι))
  let χ := (ideleCharacter c).comp (Idele.norm k k' F F')
  ext x : 1
  -- it is enough to compare the characters at the ideles that are concentrated at one place `w`
  refine Idele.mem_of_forall_ofLocal_toLocal_mem (N := (χ' : Idele k' F' →* ℂˣ).eqLocus χ)
    (isClosed_eq χ'.continuous χ.continuous) fun w ↦ ?_
  change ideleCharacter _ (Idele.ofLocal w _) = ideleCharacter c (Idele.norm k k' F F' (Idele.ofLocal w _))
  rw [ideleCharacter_ofLocal, ideleCharacterAt_comp_extend ι c rfl, Idele.norm_ofLocal rfl, ideleCharacter_ofLocal]
  rfl

end Functoriality
