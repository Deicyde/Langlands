/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.LiftTwist
import Functoriality.Dual.CharacterRoots

/-!
# The places where the character `ω ∘ χ` is unramified

Let `χ` be a character of `G` over `F`, and let `c` be a continuous character of the Weil group, which belongs to a
character `ω` of the ideles by class field theory. The central parameter of the character `ω ∘ χ` of `G(𝔸)` is
`w ↦ χ^∨(c(w))`. If `c` is trivial on inertia at a place `v`, then `ω ∘ χ` is unramified at `v` with this parameter
(`isUnramifiedWithParameterOn_automorphicCharacter`). This file proves the same under the weaker hypothesis that
`χ^∨ ∘ c` is trivial on inertia at `v`.

The two hypotheses are different if `χ` is a multiple `m χ₀` of another character. Then `χ^∨ ∘ c = χ₀^∨ ∘ c ^ m`, and
`c ^ m` can be trivial on inertia although `c` is not. For example, let `χ` be the character `x ↦ x ^ 2` of `𝔾ₘ`, and
let `c ^ 2 = 1`. Then `ω ∘ χ` and its parameter are trivial.

## Main results

* `automorphicCharacter_zsmul`, `characterParameter_zsmul`: the pairs `(m χ, c)` and `(χ, c ^ m)` give the same
  character of `G(𝔸)` and the same central parameter.
* `isUnramifiedWithParameterOn_automorphicCharacter_of_characterParameter`: if the central parameter of `χ` and `c` is
  trivial on inertia at the places in `S`, then `ω ∘ χ` is unramified on `S`, and this is its parameter.

The proof uses that every character of `G` over `F` is a multiple of a primitive one
(`exists_eq_characterPairing_smul`).
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {S : Set (Place k F)}

/-- The automorphic character of `m χ` and `c` is the automorphic character of `χ` and `c ^ m`. -/
theorem automorphicCharacter_zsmul (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) (m : ℤ) :
    automorphicCharacter (m • χ) c = automorphicCharacter χ (c ^ m) := by
  rw [map_zpow]
  exact congrArg Additive.toMul (map_zsmul (AddMonoidHom.mk' (fun χ ↦ Additive.ofMul (automorphicCharacter χ c))
    fun χ χ' ↦ congrArg Additive.ofMul (automorphicCharacter_add χ χ' c)) m χ)

variable (D) in
/-- The central parameter of `m χ` and `c` is the central parameter of `χ` and `c ^ m`. -/
theorem characterParameter_zsmul (χ : Additive (GroupLike F G.obj)) (c : WeilGroup k F →ₜ* ℂˣ) (m : ℤ) :
    characterParameter D (m • χ) c = characterParameter D χ (c ^ m) := by
  rw [map_zpow]
  exact congrArg Additive.toMul (map_zsmul (AddMonoidHom.mk' (fun χ ↦ Additive.ofMul (characterParameter D χ c))
    fun χ χ' ↦ congrArg Additive.ofMul (characterParameter_add χ χ' c)) m χ)

/-- **The parameter of an automorphic character.** If the central parameter of `χ` and `c` is trivial on inertia at the
places in `S`, then the automorphic character of `χ` and `c` is unramified on `S`, and this is its parameter. In
`isUnramifiedWithParameterOn_automorphicCharacter` the character `c` itself is trivial on inertia. -/
theorem isUnramifiedWithParameterOn_automorphicCharacter_of_characterParameter (χ : Additive (GroupLike F G.obj))
    {c : WeilGroup k F →ₜ* ℂˣ}
    (hc : ∀ v ∈ S, ∀ w, IsInertiaElement v w → (characterParameter D χ c).1 w = 1) :
    IsUnramifiedWithParameterOn (automorphicCharacter χ c) (characterParameter D χ c) S := by
  -- we write `χ = m χ₀` with `m = ⟨χ, y⟩` and replace `c` by `c ^ m`, which is trivial on inertia
  obtain ⟨χ₀, y, h⟩ := exists_eq_characterPairing_smul D χ
  have hm (v) (hv : v ∈ S) (w) (hw : IsInertiaElement v w) : (c ^ characterPairing D χ y) w = 1 := by
    simpa using DFunLike.congr_fun (hc v hv w hw) (Multiplicative.ofAdd y)
  generalize characterPairing D χ y = m at h hm
  rw [h, automorphicCharacter_zsmul, characterParameter_zsmul]
  exact isUnramifiedWithParameterOn_automorphicCharacter χ₀ hm

end Functoriality
