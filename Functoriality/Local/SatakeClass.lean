/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ChangeOfFrobenius
public import Functoriality.Statement
import Functoriality.Dual.PinnedAction
import Functoriality.Local.SatakeExistence.Main
import Functoriality.Local.SatakeUniqueness.Main

/-!
# The Satake parameter is a well-defined conjugacy class

`IsSatakeParameter Gd Φ σ x` is a relation between a representation `σ` of `G(F_v)` and an element `x` of the L-group.
The statements in this file show that, for an irreducible representation with a vector fixed by a hyperspecial subgroup,
the elements `x` form exactly one conjugacy class under the dual group, and that the last condition of the main theorem
does not depend on the choice of the Frobenius element.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {v : Place k F} {Φ : GeometricFrobenius v}
  {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points G v.Completion) W}

/-- An element that is conjugate to a Satake parameter under the dual group is a Satake parameter. -/
theorem IsSatakeParameter.conj {x : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x) (g : Gd.Points) :
    IsSatakeParameter Gd Φ σ (SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹) := by
  obtain ⟨hfix, B, χ, τ, hB, hχ, hS, ⟨g', rfl⟩, h⟩ := hx
  exact ⟨hfix, B, χ, τ, hB, hχ, hS, ⟨g * g', by simp only [map_mul, mul_inv_rev, mul_assoc]⟩, h⟩

/-- **Uniqueness of the Satake parameter**: two Satake parameters of the same irreducible representation are conjugate
under the dual group.

*Proof.* Both parameters are described with the same hyperspecial subgroup `K` and the same Borel subgroup. The
functions in the Hecke algebra of `K` act on a vector fixed by `K` by scalars, the values of the unramified character on
their Satake transforms. By the Satake isomorphism every invariant of the relative Weyl group is such a transform, so
the two characters are conjugate under this group. Its elements come from the Weyl group of the root datum, and they
preserve the cocharacters that are fixed by Frobenius. The element that conjugates the parameters is a product of
elements of the dual torus and of representatives of reflections. These come from homomorphisms from `SL₂` to the dual
group, one for every Frobenius orbit of simple roots. The module docstring of
`Functoriality.Local.SatakeUniqueness.Main` has an outline of all steps. The hypothesis `hσ` is not used.

*References.* P. Cartier, *Representations of `p`-adic groups: a survey*, §3.6 and Theorem 4.1; A. Borel, *Automorphic
L-functions*, §§6.4–6.7 and Proposition 6.7. -/
theorem IsSatakeParameter.exists_conj (hσ : σ.IsIrreducible) {x y : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x)
    (hy : IsSatakeParameter Gd Φ σ y) :
    ∃ g : Gd.Points, y = SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹ := by
  have _ := hσ -- not needed
  exact exists_conj_of_isSatakeParameter hx hy

/-- **Existence of the Satake parameter** of an irreducible smooth representation with a vector fixed by a hyperspecial
subgroup, at a place where the group is unramified.

*Proof.* The representation embeds in the normalized induction of an unramified character of a Borel subgroup, because
the fixed vector has a nonzero image in the Jacquet module for a suitable Borel subgroup. The values of the character at
the images of a uniformizer under the cocharacters over `F_v` give a homomorphism from a group of cocharacters to `ℂˣ`,
and this homomorphism extends to all cocharacters, because `ℂˣ` is divisible. The module docstring of
`Functoriality.Local.SatakeExistence.Main` has an outline of all steps. The hypothesis `hv` is not used.

*Reference.* P. Cartier, *Representations of `p`-adic groups: a survey*, §§3–4. -/
theorem exists_isSatakeParameter (Gd : DualGroup D) (Φ : GeometricFrobenius v) (hv : IsUnramifiedAt D v)
    (hσ : σ.IsIrreducible) (hs : σ.IsSmooth)
    (h : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ x, IsSatakeParameter Gd Φ σ x := by
  have _ := hv -- not needed
  exact exists_isSatakeParameter_of_isHyperspecial Gd Φ hσ hs h

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {r : LHom k Gd Hd}

/-- At a good place the matching of Satake parameters does not depend on the Frobenius element, **if the inertia
elements at `v` act trivially on the dual groups**. -/
theorem IsGoodPlace.map_parameter_of_weilAction_eq_one (hv : IsGoodPlace r π v)
    (hG : ∀ u, IsInertiaElement v u → Gd.weilAction k u = 1) (hH : ∀ u, IsInertiaElement v u → Hd.weilAction k u = 1)
    {Φ Φ' : GeometricFrobenius v}
    (h : ∀ x, IsSatakeParameterAt Gd π Φ x → IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x)) {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ' x) : IsSatakeParameterAt Hd π' Φ' (r.toMonoidHom x) := by
  obtain ⟨w, u, g, hi, hu, hΦ⟩ := Φ.exists_conj Φ'
  obtain ⟨W, _, _, σ, hσ, hx⟩ := hx
  -- the parameter over `Φ`, and its image
  obtain ⟨W', _, _, σ', hσ', hx'⟩ := h _ ⟨W, _, _, σ, hσ, hx.change hi (hG u hu) hΦ⟩
  refine ⟨W', _, _, σ', hσ', ?_⟩
  -- back to `Φ'`
  have hi' (y : AlgebraicClosure F) :
      Φ.embedding y = g⁻¹ • Φ'.embedding (WeilGroup.toGalois k F w⁻¹ • y) := by
    rw [hi, inv_smul_smul, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hu' : Hd.weilAction k (w⁻¹ * u⁻¹ * w) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hH u hu, inv_one, mul_one, inv_mul_cancel]
  have hΦ' : Φ.element = w⁻¹⁻¹ * (Φ'.element * (w⁻¹ * u⁻¹ * w)) * w⁻¹ := by
    rw [hΦ]
    group
  have h₁ := hx'.change hi' hu' hΦ'
  -- `r` sends `w` to `b * w` for a point `b` of the dual group, and `u` to `u`
  obtain ⟨b, hb⟩ : ∃ b : Hd.Points,
      r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inl b * SemidirectProduct.inr w := by
    refine ⟨(r.toMonoidHom (SemidirectProduct.inr w)).left, ?_⟩
    have hr : (r.toMonoidHom (SemidirectProduct.inr w)).right = w := r.right_apply (SemidirectProduct.inr w)
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (r.toMonoidHom (SemidirectProduct.inr w)), hr]
  have h₂ := h₁.conj (CommHopfAlgCat.pointsAction (Hd.weilAction k) ℂ w⁻¹ b)⁻¹
  convert h₂ using 1
  rw [map_inv SemidirectProduct.inl, SemidirectProduct.inl_aut]
  simp only [map_mul, map_inv, hb, hv.lHom u hu]
  group

/-- At a good place the matching of Satake parameters **does not depend on the Frobenius element**: if it holds for one
geometric Frobenius element, then it holds for all.

*Proof idea.* Two geometric Frobenius elements `Φ` and `Φ'` at `v` satisfy `Φ' = w * Φ * u * w⁻¹` for an element `w` of
the Weil group and an element `u` of an inertia group at `v`. Conjugation by `w` carries the Satake parameters over
`Φ * u` to the ones over `Φ'`, and `u` acts trivially on both dual groups and is sent to itself by `r`. -/
theorem IsGoodPlace.map_parameter_of_geometricFrobenius (hv : IsGoodPlace r π v) {Φ Φ' : GeometricFrobenius v}
    (h : ∀ x, IsSatakeParameterAt Gd π Φ x → IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x)) {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ' x) : IsSatakeParameterAt Hd π' Φ' (r.toMonoidHom x) :=
  hv.map_parameter_of_weilAction_eq_one (fun u hu ↦ Gd.weilAction_eq_one (hv.source.galoisAction_eq_one u hu))
    (fun u hu ↦ Hd.weilAction_eq_one (hv.target.galoisAction_eq_one u hu)) h hx

end Functoriality
