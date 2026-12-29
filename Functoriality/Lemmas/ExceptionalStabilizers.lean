/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyTypeFG

/-!
# The stabilizer of the form ξ in the exceptional types

Let `𝔤` be the Chevalley Lie algebra of one of the types G₂, F₄, E₆, E₇, E₈ over a field `K`, in the simply connected
form, and let `n` be the span of the root vectors of the positive roots. The linear form `ξ` is `1` on the root vectors
of the simple roots and `0` on the other basis vectors. This file determines

`s(ξ) = {x ∈ n | ξ ⁅x, y⁆ = 0 for all y in 𝔤}`

(`Functoriality.ChevalleyAlgebra.simpleStabilizer`) with its grading by the height, in all characteristics:

| type | characteristic | dimension | heights       |
|------|----------------|-----------|---------------|
| G₂   | 2              | 1         | 3             |
| F₄   | 2              | 1         | 3             |
| F₄   | 3              | 1         | 4             |
| E₆   | 2              | 1         | 3             |
| E₆   | 3              | 2         | 1, 4          |
| E₇   | 2              | 4         | 1, 3, 5, 9    |
| E₇   | 3              | 1         | 4             |
| E₈   | 2              | 4         | 3, 5, 9, 15   |
| E₈   | 3              | 2         | 4, 10         |
| E₈   | 5              | 1         | 6             |

For each height in the table, the part of `s(ξ)` of this height is a line. In the other characteristics, zero included,
`s(ξ) = 0`; this also holds for the type G₂ in characteristic three. In the height one the equations are given by the
Cartan matrix, because the Cartan part of the simply connected form is spanned by the simple coroots. This matrix is
singular modulo `3` for E₆ and modulo `2` for E₇.

The theorems are stated for an arbitrary table `c` of Chevalley structure constants, so they do not depend on the signs
in the choice of the root vectors. They hold over every field of the given characteristic. The theorem
`Functoriality.CoordinateRootSystem.positivePart_inf_lieAnnihilator_of_ne_zero` covers the linear forms with other
nonzero values on the simple root vectors; the two cases that Theorem 9.4 uses are `G2.stabilizer_char_two` and
`E8.stabilizer_char_five`.

The paper (Jihao Liu, preprint 2612.0205) uses E₈ in characteristic five and G₂ in characteristic two in Theorem 9.4
(page 220), F₄ in characteristic three in Theorem 10.3 (page 279), F₄ in characteristic two and E₇ and E₈ in
characteristic three in Theorem 11.3 (page 306), E₆, E₇ and E₈ in characteristic two in Theorem 19.2 (page 749), and all
pairs of the table in Theorem 10.1 (page 270). There the stabilizer of `ξ` in the unipotent radical is studied as a
group scheme, and `s(ξ)` is the Lie algebra of this group scheme. This relation is not formalized here.

Each proof is a finite computation: `Functoriality.ChevalleyTable.stabilizerSystem` lists the linear equations for each
height, and `decide` evaluates an elimination modulo the characteristic, or over the integers for the characteristics
that do not divide a given number.
-/

@[expose] public section

open Module TauCeti

namespace Functoriality

open ChevalleyAlgebra

variable {K : Type*} [Field K]

namespace F4

variable (c : rootSystem.rootPairing.ChevalleyConstants)

/-- **Type F₄ in characteristic two**: `s(ξ)` is one-dimensional and lies in the height `3`. Used for Theorem 11.3
(page 306). -/
theorem simpleStabilizer_char_two [CharP K 2] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 3 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 2 c {3} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type F₄ in characteristic three**: `s(ξ)` is one-dimensional and lies in the height `4`. Used for Theorem 10.3
(page 279). -/
theorem simpleStabilizer_char_three [CharP K 3] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 4 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 3 c {4} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type F₄ in the other characteristics**: if `6` is not zero in `K`, then `s(ξ) = 0`. -/
theorem simpleStabilizer_eq_bot (h : (6 : K) ≠ 0) : simpleStabilizer c K rootSystem.base = ⊥ :=
  chevalleyTable.simpleStabilizer_eq_bot (N := 6) (by exact_mod_cast h) c (by decide +kernel)

end F4

namespace G2

variable (c : rootSystem.rootPairing.ChevalleyConstants)

/-- **Type G₂ in characteristic two**: `s(ξ)` is one-dimensional and lies in the height `3`. Used for Theorem 9.4
(page 220). -/
theorem simpleStabilizer_char_two [CharP K 2] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 3 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 2 c {3} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type G₂ in characteristic two, arbitrary nonzero values.** Let `ψ` be a linear form that is not zero on the simple
root vectors, and vanishes on the other root vectors and on the Cartan part. Then its stabilizer in the positive part is
one-dimensional and lies in the height `3`. Used for Theorem 9.4 (page 220). -/
theorem stabilizer_char_two [CharP K 2] {ψ : Dual K (ChevalleyAlgebra c K)} (hY : ∀ y, ψ (cartanVector c K y) = 0)
    (h1 : ∀ i, ψ (rootVector c K (rootSystem.simpleRoot i)) ≠ 0)
    (h0 : ∀ v ∉ rootSystem.base.support, ψ (rootVector c K v) = 0) :
    finrank K ↥(positivePart c K rootSystem.base ⊓ lieAnnihilator K _ ψ) = 1 ∧
      (positivePart c K rootSystem.base ⊓ lieAnnihilator K _ ψ).toSubmodule ≤ heightPart c K rootSystem.base 3 := by
  simpa using rootSystem.positivePart_inf_lieAnnihilator_of_ne_zero c hY h1 h0 (s := {3})
    (by simpa using simpleStabilizer_char_two c)

/-- **Type G₂ in the other characteristics**: if `2` is not zero in `K`, then `s(ξ) = 0`. This includes characteristic
three. -/
theorem simpleStabilizer_eq_bot (h : (2 : K) ≠ 0) : simpleStabilizer c K rootSystem.base = ⊥ :=
  chevalleyTable.simpleStabilizer_eq_bot (N := 2) (by exact_mod_cast h) c (by decide +kernel)

end G2

namespace E6

variable (c : rootSystem.rootPairing.ChevalleyConstants)

/-- **Type E₆ in characteristic two**: `s(ξ)` is one-dimensional and lies in the height `3`. Used for Theorem 19.2
(page 749). -/
theorem simpleStabilizer_char_two [CharP K 2] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 3 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 2 c {3} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type E₆ in characteristic three**: `s(ξ)` is the sum of two lines in the heights `1` and `4`. -/
theorem simpleStabilizer_char_three [CharP K 3] :
    finrank K (simpleStabilizer c K rootSystem.base) = 2 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤
        ⨆ h ∈ ({1, 4} : Finset ℕ), heightPart c K rootSystem.base (h : ℕ) ∧
      ∀ h ∈ ({1, 4} : Finset ℕ), finrank K ↥((simpleStabilizer c K rootSystem.base).toSubmodule ⊓
        heightPart c K rootSystem.base (h : ℕ)) = 1 :=
  chevalleyTable.simpleStabilizer_of_nullityMod 3 c {1, 4} (by decide +kernel) (by decide +kernel)

/-- **Type E₆ in the other characteristics**: if `6` is not zero in `K`, then `s(ξ) = 0`. -/
theorem simpleStabilizer_eq_bot (h : (6 : K) ≠ 0) : simpleStabilizer c K rootSystem.base = ⊥ :=
  chevalleyTable.simpleStabilizer_eq_bot (N := 6) (by exact_mod_cast h) c (by decide +kernel)

end E6

namespace E7

variable (c : rootSystem.rootPairing.ChevalleyConstants)

/-- **Type E₇ in characteristic two**: `s(ξ)` is the sum of four lines in the heights `1`, `3`, `5` and `9`. Used for
Theorem 19.2 (page 749). -/
theorem simpleStabilizer_char_two [CharP K 2] :
    finrank K (simpleStabilizer c K rootSystem.base) = 4 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤
        ⨆ h ∈ ({1, 3, 5, 9} : Finset ℕ), heightPart c K rootSystem.base (h : ℕ) ∧
      ∀ h ∈ ({1, 3, 5, 9} : Finset ℕ), finrank K ↥((simpleStabilizer c K rootSystem.base).toSubmodule ⊓
        heightPart c K rootSystem.base (h : ℕ)) = 1 :=
  chevalleyTable.simpleStabilizer_of_nullityMod 2 c {1, 3, 5, 9} (by decide +kernel) (by decide +kernel)

/-- **Type E₇ in characteristic three**: `s(ξ)` is one-dimensional and lies in the height `4`. Used for Theorem 11.3
(page 306). -/
theorem simpleStabilizer_char_three [CharP K 3] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 4 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 3 c {4} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type E₇ in the other characteristics**: if `6` is not zero in `K`, then `s(ξ) = 0`. -/
theorem simpleStabilizer_eq_bot (h : (6 : K) ≠ 0) : simpleStabilizer c K rootSystem.base = ⊥ :=
  chevalleyTable.simpleStabilizer_eq_bot (N := 6) (by exact_mod_cast h) c (by decide +kernel)

end E7

namespace E8

variable (c : rootSystem.rootPairing.ChevalleyConstants)

/-- **Type E₈ in characteristic two**: `s(ξ)` is the sum of four lines in the heights `3`, `5`, `9` and `15`. Used for
Theorem 19.2 (page 749). -/
theorem simpleStabilizer_char_two [CharP K 2] :
    finrank K (simpleStabilizer c K rootSystem.base) = 4 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤
        ⨆ h ∈ ({3, 5, 9, 15} : Finset ℕ), heightPart c K rootSystem.base (h : ℕ) ∧
      ∀ h ∈ ({3, 5, 9, 15} : Finset ℕ), finrank K ↥((simpleStabilizer c K rootSystem.base).toSubmodule ⊓
        heightPart c K rootSystem.base (h : ℕ)) = 1 :=
  chevalleyTable.simpleStabilizer_of_nullityMod 2 c {3, 5, 9, 15} (by decide +kernel) (by decide +kernel)

/-- **Type E₈ in characteristic three**: `s(ξ)` is the sum of two lines in the heights `4` and `10`. Used for
Theorem 11.3 (page 306). -/
theorem simpleStabilizer_char_three [CharP K 3] :
    finrank K (simpleStabilizer c K rootSystem.base) = 2 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤
        ⨆ h ∈ ({4, 10} : Finset ℕ), heightPart c K rootSystem.base (h : ℕ) ∧
      ∀ h ∈ ({4, 10} : Finset ℕ), finrank K ↥((simpleStabilizer c K rootSystem.base).toSubmodule ⊓
        heightPart c K rootSystem.base (h : ℕ)) = 1 :=
  chevalleyTable.simpleStabilizer_of_nullityMod 3 c {4, 10} (by decide +kernel) (by decide +kernel)

/-- **Generators for the type E₈ in characteristic three**: `s(ξ)` is spanned by two nonzero vectors, one in the height
`4` and one in the height `10`. -/
theorem exists_simpleStabilizer_eq_span_char_three [CharP K 3] :
    ∃ x ∈ heightPart c K rootSystem.base 4, ∃ y ∈ heightPart c K rootSystem.base 10, x ≠ 0 ∧ y ≠ 0 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule = Submodule.span K {x, y} := by
  obtain ⟨-, hle, h1⟩ := simpleStabilizer_char_three (K := K) c
  obtain ⟨x, hx, h⟩ := exists_simpleStabilizer_eq_span hle h1
  obtain ⟨⟨h4, h4'⟩, h10, h10'⟩ : _ ∧ _ := ⟨hx 4 (by simp), hx 10 (by simp)⟩
  exact ⟨x 4, h4', x 10, h10', h4, h10, by simpa [Set.image_pair] using h⟩

/-- **Type E₈ in characteristic five**: `s(ξ)` is one-dimensional and lies in the height `6`. Used for Theorem 9.4
(page 220). -/
theorem simpleStabilizer_char_five [CharP K 5] :
    finrank K (simpleStabilizer c K rootSystem.base) = 1 ∧
      (simpleStabilizer c K rootSystem.base).toSubmodule ≤ heightPart c K rootSystem.base 6 := by
  simpa using (chevalleyTable.simpleStabilizer_of_nullityMod 5 c {6} (by decide +kernel) (by decide +kernel)).imp_right
    And.left

/-- **Type E₈ in characteristic five, arbitrary nonzero values.** Let `ψ` be a linear form that is not zero on the
simple root vectors, and vanishes on the other root vectors and on the Cartan part. Then its stabilizer in the positive
part is one-dimensional and lies in the height `6`. Used for Theorem 9.4 (page 220). -/
theorem stabilizer_char_five [CharP K 5] {ψ : Dual K (ChevalleyAlgebra c K)} (hY : ∀ y, ψ (cartanVector c K y) = 0)
    (h1 : ∀ i, ψ (rootVector c K (rootSystem.simpleRoot i)) ≠ 0)
    (h0 : ∀ v ∉ rootSystem.base.support, ψ (rootVector c K v) = 0) :
    finrank K ↥(positivePart c K rootSystem.base ⊓ lieAnnihilator K _ ψ) = 1 ∧
      (positivePart c K rootSystem.base ⊓ lieAnnihilator K _ ψ).toSubmodule ≤ heightPart c K rootSystem.base 6 := by
  simpa using rootSystem.positivePart_inf_lieAnnihilator_of_ne_zero c hY h1 h0 (s := {6})
    (by simpa using simpleStabilizer_char_five c)

/-- **Type E₈ in the other characteristics**: if `30` is not zero in `K`, then `s(ξ) = 0`. -/
theorem simpleStabilizer_eq_bot (h : (30 : K) ≠ 0) : simpleStabilizer c K rootSystem.base = ⊥ :=
  chevalleyTable.simpleStabilizer_eq_bot (N := 30) (by exact_mod_cast h) c (by decide +kernel)

end E8

end Functoriality
