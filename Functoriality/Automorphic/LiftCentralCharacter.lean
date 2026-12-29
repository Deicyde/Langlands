/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CentralCocharacter
public import Functoriality.ClassField.IdeleCharacter
public import Functoriality.LiftOn
import Functoriality.Weil.Frobenius

/-!
# The central character of a functorial lift

Let `r` be an L-homomorphism from the L-group of `G` to the one of `H`, and let `π` be an automorphic representation of
`G(𝔸)`. A character `χ` of the dual group `Ĥ` that is invariant under the Weil group belongs to a central cocharacter
`z' : 𝔾ₘ → H` over `F`. This file computes the central character of a lift of `π` along `r` on the values of `z'`.

* `hπ.liftCentralCharacter r χ`: a character of the ideles that is constructed from `π`, `r` and `χ`. The character
  `χ ∘ r` of the L-group of `G` is the product of a character of `Ĝ`, which belongs to a central cocharacter `z` of `G`,
  and of a character `c` of the Weil group. The character of the ideles is the product of `ω ∘ z`, for the central
  character `ω` of `π`, and of the character that class field theory attaches to `c`.
* `IsSatakeParameterAt.liftCentralCharacter_ofLocal`: if `x` is a Satake parameter of `π` at `v`, then the component at
  `v` of this character is unramified, and its value at a uniformizer is `χ(r(x))`.
* `MapsParameters.centralCharacterAlong_eq`: let `π'` be an automorphic representation of `H(𝔸)` such that `r` maps the
  Satake parameters of `π` to the ones of `π'` at almost all places. Then `hπ.liftCentralCharacter r χ` is the central
  character of `π'` along `z'`.

If `H` is a split torus, these characters of the ideles are the components of a lift
(`Functoriality.Examples.SplitTorusTarget`), and this lift is the only one
(`Functoriality.Examples.SplitTorusTargetUnique`).
-/

@[expose] public section

open Filter TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {Gd : DualGroup D} {Hd : DualGroup D'} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}

/-- **The central character of a lift of `π` along `r`**, for the character `χ` of `Ĥ`: the product of the central
character of `π` along the central cocharacter that belongs to the pullback of `χ` to `Ĝ`, and of the character of the
ideles that class field theory attaches to the character `w ↦ χ(r(w))` of the Weil group. This character is defined
without a lift. If `π'` is a lift, it is the central character of `π'` along the central cocharacter of `H` that belongs
to `χ`, see `MapsParameters.centralCharacterAlong_eq`. -/
noncomputable def IsAutomorphic.liftCentralCharacter (hπ : IsAutomorphic π) (r : LHom k Gd Hd)
    (χ : Hd.invariantCharacters k) : Idele k F →ₜ* ℂˣ :=
  hπ.centralCharacterAlong (isCentralPoint_centralCocharacter (Gd.centralCoweight (r.comapCharacter χ))) *
    ideleCharacter (r.comapWeilCharacter χ)

/-- The central character of a lift is trivial on `Fˣ`. -/
theorem IsAutomorphic.liftCentralCharacter_rational (hπ : IsAutomorphic π) (r : LHom k Gd Hd)
    (χ : Hd.invariantCharacters k) (a : Fˣ) : hπ.liftCentralCharacter r χ (Idele.rational k a) = 1 := by
  rw [liftCentralCharacter, mul_apply, hπ.centralCharacterAlong_rational, ideleCharacter_rational, one_mul]

/-- **The local components of the central character of a lift**: let `x` be a Satake parameter of `π` at `v`, and let
the character `w ↦ χ(r(w))` of the Weil group be trivial on inertia at `v`. Then the central character of a lift has the
value `χ(r(x)) ^ ord(c)` at `c ∈ F_vˣ`. -/
theorem IsSatakeParameterAt.liftCentralCharacter_ofLocal {v : Place k F} {Φ : GeometricFrobenius v} {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ x) (hπ : IsAutomorphic π) {r : LHom k Gd Hd} {χ : Hd.invariantCharacters k}
    (hr : ∀ w, IsInertiaElement v w → r.comapWeilCharacter χ w = 1) (c : v.Completionˣ) :
    hπ.liftCentralCharacter r χ (Idele.ofLocal v c) =
      Hd.extendCharacter χ (r.toMonoidHom x) ^ v.completionPlace.ord (c : v.Completion) := by
  have hΦ : x.right = Φ.element := by
    obtain ⟨_, _, _, _, -, -, _, _, _, -, -, -, ⟨g, rfl⟩, -⟩ := hx
    simp
  rw [IsAutomorphic.liftCentralCharacter, mul_apply, hx.centralCharacterAlong_ofLocal, ideleCharacter_ofLocal,
    ideleCharacterAt_eq_zpow hr Φ, ← mul_zpow, r.extendCharacter_apply, hΦ]

/-- **The central character of a functorial lift**: let `π` and `π'` be automorphic representations of `G(𝔸)` and of
`H(𝔸)` such that the L-homomorphism `r` maps the Satake parameters of `π` to the ones of `π'` at almost all places. Let
`χ` be a character of `Ĥ` that is invariant under the Weil group. Then the central character of `π'` along the central
cocharacter of `H` that belongs to `χ` is `hπ.liftCentralCharacter r χ`. So it is determined by `π` and `r`. -/
theorem MapsParameters.centralCharacterAlong_eq {r : LHom k Gd Hd} {S : Set (Place k F)}
    (h : MapsParameters Gd Hd r.toMonoidHom π π' S) (hS : Sᶜ.Finite) (hπ : IsAutomorphic π) (hπ' : IsAutomorphic π')
    (χ : Hd.invariantCharacters k) :
    hπ'.centralCharacterAlong (isCentralPoint_centralCocharacter (Hd.centralCoweight χ)) =
      hπ.liftCentralCharacter r χ := by
  refine Idele.character_ext (fun a ↦ ?_) ?_
  · rw [hπ'.centralCharacterAlong_rational, hπ.liftCentralCharacter_rational]
  · filter_upwards [hS.compl_mem_cofinite, WeilGroup.eventually_apply_isInertiaElement_eq_one (r.comapWeilCharacter χ)]
      with v hv hc
    obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    obtain ⟨x, hx⟩ := h.exists_parameter v (not_not.mp hv) Φ
    obtain ⟨ϖ, hϖ, h₁⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    exact ⟨.mk0 ϖ hϖ, h₁, by rw [(h.map_parameter v (not_not.mp hv) Φ x hx).centralCharacterAlong_ofLocal,
      hx.liftCentralCharacter_ofLocal hπ hc]⟩

end Functoriality
