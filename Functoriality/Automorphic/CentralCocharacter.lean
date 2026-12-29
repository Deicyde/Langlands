/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CentralCharacter
public import Functoriality.Dual.Character
public import Functoriality.Group.CocharacterPoints
public import Functoriality.Statement
import Functoriality.Local.CentralCocharacter

/-!
# The central character along a central cocharacter

Let `π` be an automorphic representation of `G(𝔸)` with central character `ω`, and let `l : 𝔾ₘ → G` be a central
cocharacter over `F`. The composition `a ↦ ω(l(a))` is a continuous character of the ideles, and it is trivial on `Fˣ`.

* `IsAutomorphic.centralCharacterAlong hπ hl`: this character of the ideles. Its defining property is that `l(a)` acts
  on `π` by its value at `a` (`IsAutomorphic.apply_pointsHom`).
* `IsAutomorphic.centralCharacterAlong_rational`: it is trivial on `Fˣ`.
* `IsLocalComponent.apply_ofLocal_eq_smul`: the centre of `G(F_v)` acts on `π` through the same scalars as on a local
  component at `v`.
* `IsSatakeParameterAt.centralCharacterAlong_ofLocal`: let `χ` be a character of the dual group that is invariant under
  the Weil group, and let `l` be the central cocharacter that belongs to it. If `π` has the Satake parameter `x` at `v`,
  then the component at `v` of the character is unramified, and its value at a uniformizer is `χ(x)`.
-/

@[expose] public section

open TauCeti WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Points G (Adele k F)) V}

namespace IsAutomorphic

variable (hπ : IsAutomorphic π) {l : G.obj →ₐc[F] LaurentPolynomial F}
  (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))

/-- **The central character along a central cocharacter** `l : 𝔾ₘ → G` over `F`: the character `a ↦ ω(l(a))` of the
ideles, where `ω` is the central character of the automorphic representation `π`. -/
noncomputable def centralCharacterAlong : Idele k F →ₜ* ℂˣ where
  toMonoidHom := hπ.centralCharacter.comp ((Cocharacter.pointsHom (Adele k F) l).codRestrict _ hl.pointsHom_mem_center)
  continuous_toFun := (isSmoothCharacter_iff_isLocallyConstant.mp (hπ.isSmoothCharacter_centralCharacter.comp
    (f := (Cocharacter.pointsHom (Adele k F) l).codRestrict _ hl.pointsHom_mem_center)
      ((continuous_pointsHom l).subtype_mk _))).continuous

/-- The value at the idele `a` is the value of the central character at the point `l(a)`. -/
theorem centralCharacterAlong_apply (a : Idele k F) : hπ.centralCharacterAlong hl a =
    hπ.centralCharacter ⟨Cocharacter.pointsHom (Adele k F) l a, hl.pointsHom_mem_center a⟩ :=
  rfl

/-- The value `l(a)` of the central cocharacter `l` acts on `π` by the value of the character at the idele `a`. -/
theorem apply_pointsHom (a : Idele k F) (w : V) :
    π (Cocharacter.pointsHom (Adele k F) l a) w = (hπ.centralCharacterAlong hl a : ℂ) • w :=
  hπ.apply_eq_centralCharacter_smul ⟨_, hl.pointsHom_mem_center a⟩ w

/-- The central character along a central cocharacter over `F` is trivial on `Fˣ`. -/
theorem centralCharacterAlong_rational (a : Fˣ) : hπ.centralCharacterAlong hl (Idele.rational k a) = 1 := by
  have h := rational_pointsHom k l a
  have h' : Points.rational k G (Cocharacter.pointsHom F l a) ∈ Subgroup.center (Points G (Adele k F)) :=
    h ▸ hl.pointsHom_mem_center _
  rw [← hπ.centralCharacter_rational h', centralCharacterAlong_apply]
  exact congrArg _ (Subtype.ext h.symm)

end IsAutomorphic

variable {v : Place k F}

/-- **The centre of `G(F_v)` on a local component**: if a central element `z` of `G(F_v)` acts by the scalar `a` on a
local component of the automorphic representation `π` at `v`, then it acts on `π` by this scalar. -/
theorem IsLocalComponent.apply_ofLocal_eq_smul {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Points G v.Completion) W} (hσ : IsLocalComponent π v σ) (hπ : IsAutomorphic π)
    {z : Points G v.Completion} (hz : z ∈ Subgroup.center (Points G v.Completion)) {a : ℂ} (h : ∀ w, σ z w = a • w)
    (x : V) : π (Points.ofLocal G v z) x = a • x := by
  have hz' : Points.ofLocal G v z ∈ Subgroup.center (Points G (Adele k F)) :=
    Subgroup.mem_center_iff.mpr fun g ↦ Points.ext_toLocal fun u ↦ by
      rw [map_mul, map_mul]
      obtain rfl | hu := eq_or_ne u v
      · rw [Points.toLocal_ofLocal_same, Subgroup.mem_center_iff.mp hz]
      · rw [Points.toLocal_ofLocal_of_ne _ hu, mul_one, one_mul]
  -- a vector `w` of the local component has a nonzero image in `π`, and both scalars give the action on it
  obtain ⟨f, hf⟩ := hσ.exists_ne_zero
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  have ha := Representation.IntertwiningMap.isIntertwining _ _ f z w
  rw [h, map_smul, MonoidHom.comp_apply, hπ.apply_eq_centralCharacter_smul ⟨_, hz'⟩] at ha
  rw [hπ.apply_eq_centralCharacter_smul ⟨_, hz'⟩, smul_left_injective ℂ hw ha]

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}
  {Φ : GeometricFrobenius v} {x : Gd.LGroup k}

/-- **The central character of an automorphic representation and its Satake parameters**: let `χ` be a character of the
dual group that is invariant under the Weil group, and let `l : 𝔾ₘ → G` be the central cocharacter that belongs to it.
If `x` is a Satake parameter of `π` at the place `v`, then the value of the central character of `π` at `l(c)`, for
`c ∈ F_vˣ`, is `χ(x) ^ ord(c)`. -/
theorem IsSatakeParameterAt.centralCharacterAlong_ofLocal (hx : IsSatakeParameterAt Gd π Φ x) (hπ : IsAutomorphic π)
    (χ : Gd.invariantCharacters k) (c : v.Completionˣ) :
    hπ.centralCharacterAlong (isCentralPoint_centralCocharacter (Gd.centralCoweight χ)) (Idele.ofLocal v c) =
      Gd.extendCharacter χ x ^ v.completionPlace.ord (c : v.Completion) := by
  obtain ⟨W, _, _, σ, hσ, hx⟩ := hx
  have hl := isCentralPoint_centralCocharacter (Gd.centralCoweight χ)
  have := hπ.irreducible.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have h := hσ.apply_ofLocal_eq_smul hπ (hl.pointsHom_mem_center c) (hx.apply_centralCocharacter χ c) w
  rw [ofLocal_pointsHom, hπ.apply_pointsHom hl] at h
  exact Units.ext (smul_left_injective ℂ hw h)

end Functoriality
