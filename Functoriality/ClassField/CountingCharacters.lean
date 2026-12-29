/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
import Functoriality.ClassField.Correspondence
import Functoriality.FunctionField.IdeleTopology
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Counting characters

Let `F` be a global function field and `H` a subgroup of finite index `N` in the group of ideles of `F`. There are
exactly `N` characters of the ideles that are trivial on `H`. The map `c ↦ ideleCharacter c` from the characters of the
Weil group to the characters of the ideles is injective. So if `N` different characters `c` of the Weil group are known
such that `ideleCharacter c` is trivial on `H`, then every character of the ideles that is trivial on `H` belongs to one
of them. This is `exists_ideleCharacter_eq_of_index_le`.

This is how the existence theorem is proved for the characters of an order that divides `q - 1`, where `q` is the number
of constants (`Functoriality/ClassField/KummerExistence.lean`), and for the characters whose order is the characteristic
(`Functoriality/ClassField/ArtinSchreierExistence.lean`).
-/

@[expose] public section

namespace Functoriality

/-- Let `H` be a subgroup of finite index in a commutative group `G`, and let `A` be a group of characters of `G` that
are trivial on `H`. If `A` has at least as many elements as `G ⧸ H`, then it contains all characters that are trivial on
`H`. -/
private theorem mem_of_index_le_natCard {G : Type*} [CommGroup G] {H : Subgroup G} [H.FiniteIndex]
    {A : Subgroup (G →* ℂˣ)} (hA : ∀ χ ∈ A, H ≤ χ.ker) (h : H.index ≤ Nat.card A) {χ : G →* ℂˣ} (hχ : H ≤ χ.ker) :
    χ ∈ A := by
  -- the characters that are trivial on `H` are the characters of the finite group `G ⧸ H`
  let B := (MonoidHom.domRestrictHom H ℂˣ).ker
  have hB (ψ : G →* ℂˣ) : ψ ∈ B ↔ H ≤ ψ.ker := MonoidHom.domRestrict_eq_one_iff
  let e : B ≃* (G ⧸ H →* ℂˣ) := MonoidHom.domRestrictHomKerEquiv ℂˣ H
  have : Finite B := .of_equiv _ e.symm.toEquiv
  have hcard : Nat.card B = H.index := by
    rw [Nat.card_congr e.toEquiv, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, H.index_eq_card]
  exact (Subgroup.eq_of_le_of_card_ge (fun ψ hψ ↦ (hB ψ).2 (hA ψ hψ)) (hcard.trans_le h)).ge ((hB χ).2 hχ)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- **Counting characters**: let `H` be a subgroup of finite index in the ideles, and let `C` be a group of characters
`c` of the Weil group such that `ideleCharacter c` is trivial on `H`. If `C` has at least as many elements as the
quotient of the group of ideles by `H`, then every continuous character of the ideles that is trivial on `H` belongs to
an element of `C`. -/
theorem exists_ideleCharacter_eq_of_index_le {H : Subgroup (Idele k F)} [H.FiniteIndex]
    {C : Subgroup (WeilGroup k F →ₜ* ℂˣ)} (hC : ∀ c ∈ C, H ≤ (ideleCharacter c).ker) (h : H.index ≤ Nat.card C)
    {χ : Idele k F →ₜ* ℂˣ} (hχ : H ≤ χ.ker) : ∃ c ∈ C, ideleCharacter c = χ := by
  let f : (WeilGroup k F →ₜ* ℂˣ) →* (Idele k F →* ℂˣ) :=
    .mk' (fun c ↦ (ideleCharacter c).toMonoidHom) fun c c' ↦ by ext; simp
  have hf : Function.Injective f := ContinuousMonoidHom.toMonoidHom_injective.comp ideleCharacter_injective
  obtain ⟨c, hc, h⟩ : χ.toMonoidHom ∈ C.map f := by
    refine mem_of_index_le_natCard ?_ (h.trans_eq (Nat.card_congr (C.equivMapOfInjective f hf).toEquiv)) hχ
    rintro _ ⟨c, hc, rfl⟩
    exact hC c hc
  exact ⟨c, hc, ContinuousMonoidHom.toMonoidHom_injective h⟩

end Functoriality
