/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
import Functoriality.Automorphic.Space
import TauCeti.RepresentationTheory.Irreducible

/-!
# Functorial lifts depend only on isomorphism classes

The definitions in the statement of the main theorem do not distinguish isomorphic representations. So in a proof of the
main theorem one may replace `π` by an isomorphic representation, for example a one-dimensional `π` by the
representation through its character.

* `IsSatakeParameter.of_equiv`: isomorphic representations of `G(F_v)` have the same Satake parameters.
* `IsSatakeParameterAt.of_equiv` and `goodPlaces_eq_of_equiv`: isomorphic representations of `G(𝔸)` have the same Satake
  parameters at every place and the same good places.
* `IsFunctorialLift.of_equiv`: if `π'` is a functorial lift of `π`, then every representation that is isomorphic to `π'`
  is a functorial lift of every representation that is isomorphic to `π`.
-/

@[expose] public section

open TauCeti Representation
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

/-- If the elements `a i` with `i ∈ S` have a common nonzero fixed vector in a representation, then they have one in
every isomorphic representation. -/
private theorem exists_fixed_of_equiv {A I : Type*} [Group A] {π : Representation ℂ A V} {ρ : Representation ℂ A W}
    (e : π.Equiv ρ) {a : I → A} {S : Set I} (h : ∃ x ≠ 0, ∀ i ∈ S, π (a i) x = x) :
    ∃ x ≠ 0, ∀ i ∈ S, ρ (a i) x = x :=
  let ⟨x, hx, hfix⟩ := h
  ⟨e x, (map_ne_zero_iff _ e.injective).mpr hx, fun i hi ↦
    (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (a i) x).symm.trans (congrArg e (hfix i hi))⟩

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {v : Place k F}

/-- Isomorphic representations of `G(F_v)` have the same **Satake parameters**. -/
theorem IsSatakeParameter.of_equiv {Φ : GeometricFrobenius v} {x : Gd.LGroup k}
    {σ : Representation ℂ (Points G v.Completion) V} {τ : Representation ℂ (Points G v.Completion) W}
    (hx : IsSatakeParameter Gd Φ σ x) (e : σ.Equiv τ) : IsSatakeParameter Gd Φ τ x := by
  obtain ⟨⟨K, hK, h⟩, B, χ, t, hB, hχ, ⟨S, f, hf⟩, hx⟩ := hx
  exact ⟨⟨K, hK, exists_fixed_of_equiv e (a := _root_.id) h⟩, B, χ, t, hB, hχ,
    ⟨S, e.toIntertwiningMap.comp f, e.surjective.comp hf⟩, hx⟩

variable {π : Representation ℂ (Points G (Adele k F)) V} {ρ : Representation ℂ (Points G (Adele k F)) W}

/-- Isomorphic representations of `G(𝔸)` have the same **Satake parameters** at every place. -/
theorem IsSatakeParameterAt.of_equiv {Φ : GeometricFrobenius v} {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ x) (e : π.Equiv ρ) : IsSatakeParameterAt Gd ρ Φ x := by
  obtain ⟨U, _, _, σ, ⟨h₁, h₂, f, hf⟩, hx⟩ := hx
  refine ⟨U, _, _, σ, ⟨h₁, h₂, ⟨e.toLinearMap ∘ₗ f.toLinearMap, fun g ↦ LinearMap.ext fun u ↦ ?_⟩, fun h ↦ hf ?_⟩, hx⟩
  · exact (congrArg e (IntertwiningMap.isIntertwining _ _ f g u)).trans
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (Points.ofLocal G v g) (f u))
  · exact IntertwiningMap.ext (LinearMap.ext fun u ↦ e.injective ((DFunLike.congr_fun h u).trans (map_zero e).symm))

/-- Isomorphic representations of `G(𝔸)` have the same **good places**. -/
theorem goodPlaces_eq_of_equiv (r : LHom k Gd Hd) (e : π.Equiv ρ) : goodPlaces r π = goodPlaces r ρ := by
  refine Set.ext fun v ↦ ⟨fun h ↦ ⟨h.1, h.2, h.3, ?_⟩, fun h ↦ ⟨h.1, h.2, h.3, ?_⟩⟩
  · exact h.exists_fixed.imp fun _ ↦ And.imp_right (exists_fixed_of_equiv e)
  · exact h.exists_fixed.imp fun _ ↦ And.imp_right (exists_fixed_of_equiv e.symm)

/-- **Functorial lifts depend only on isomorphism classes**: if `π'` is a functorial lift of `π`, then every
representation isomorphic to `π'` is a functorial lift of every representation isomorphic to `π`. -/
theorem IsFunctorialLift.of_equiv {P : PinnedForm k H} {r : LHom k Gd Hd}
    {π' : Representation ℂ (Points H (Adele k F)) V'} {ρ' : Representation ℂ (Points H (Adele k F)) W'}
    (h : IsFunctorialLift P r π π') (e : π.Equiv ρ) (e' : π'.Equiv ρ') : IsFunctorialLift P r ρ ρ' where
  isAutomorphic := h.isAutomorphic.of_equiv e'
  isAdmissible := e'.isAdmissible_iff.mp h.isAdmissible
  exists_fixed := goodPlaces_eq_of_equiv r e ▸ exists_fixed_of_equiv e' (a := _root_.id) h.exists_fixed
  exists_parameter v hv Φ := (h.exists_parameter v (goodPlaces_eq_of_equiv r e ▸ hv) Φ).imp fun _ hx ↦ hx.of_equiv e
  map_parameter v hv Φ x hx :=
    (h.map_parameter v (goodPlaces_eq_of_equiv r e ▸ hv) Φ x (hx.of_equiv e.symm)).of_equiv e'

end Functoriality
