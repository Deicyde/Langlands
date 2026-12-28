/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup

/-!
# First properties of L-homomorphisms

* `LHom.id`: the identity of the L-group is an admissible L-homomorphism.
* `LHom.exists_conj`: an L-homomorphism sends elements that are conjugate under `Ĝ(ℂ)` to elements that are conjugate
  under `Ĥ(ℂ)`. So it acts on the classes in which Satake parameters live.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}

/-- The finite group through which the Weil group acts has an order that is invertible in `ℂ`. -/
instance neZero_card_range_weilAction (Gd : DualGroup D) : NeZero (Nat.card (Gd.weilAction k).range : ℂ) :=
  ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

namespace LHom

/-- The identity of an L-group is an admissible L-homomorphism. -/
noncomputable def id (Gd : DualGroup D) : LHom k Gd Gd where
  toMonoidHom := MonoidHom.id _
  continuous_toFun := continuous_id
  right_apply _ := rfl
  exists_bialgHom := ⟨BialgHom.id ℂ Gd.coord, fun g ↦ by
    have h : BialgHom.mapDomain (BialgHom.id ℂ Gd.coord) g = g :=
      WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by simp)
    rw [h]
    rfl⟩
  isSemisimple w := Langlands.LGroup.isSemisimple_inr w

variable {Gd : DualGroup D} {Hd : DualGroup D'}

/-- An L-homomorphism is compatible with conjugation by the dual groups. -/
theorem exists_conj (r : LHom k Gd Hd) {x y : Gd.LGroup k}
    (h : ∃ g : Gd.Points, y = SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹) :
    ∃ g : Hd.Points, r.toMonoidHom y =
      SemidirectProduct.inl g * r.toMonoidHom x * (SemidirectProduct.inl g)⁻¹ := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  have hg : r.toMonoidHom (SemidirectProduct.inl g) = SemidirectProduct.inl (BialgHom.mapDomain f g) := hf g
  exact ⟨BialgHom.mapDomain f g, by rw [map_mul, map_mul, map_inv, hg]⟩

end LHom

end Functoriality
