/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement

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

*Proof idea.* Two unramified principal series with a common irreducible constituent come from characters that are
conjugate under the relative Weyl group. The dominant cocharacters over `F_v` generate the cocharacters of a maximal
split torus, so the defining condition determines the point `τ` of the dual torus up to elements `t * Φ(t)⁻¹` and up to
the part of the Weyl group that commutes with Frobenius.

*References.* P. Cartier, *Representations of `p`-adic groups: a survey*, §3.6 and Theorem 4.1; A. Borel, *Automorphic
L-functions*, §§6.4–6.7 and Proposition 6.7. -/
theorem IsSatakeParameter.exists_conj (hσ : σ.IsIrreducible) {x y : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x)
    (hy : IsSatakeParameter Gd Φ σ y) :
    ∃ g : Gd.Points, y = SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹ := by
  sorry

/-- **Existence of the Satake parameter** of an irreducible smooth representation with a vector fixed by a hyperspecial
subgroup, at a place where the group is unramified.

*Proof idea.* The representation embeds in the normalized induction of an unramified character of a Borel subgroup,
because its Jacquet module has a vector fixed by the maximal compact subgroup of the torus. The character gives a
homomorphism from the cocharacters that are fixed by Frobenius to `ℂˣ`, and this homomorphism extends to all
cocharacters, because `ℂˣ` is divisible.

*Reference.* P. Cartier, *Representations of `p`-adic groups: a survey*, §§3–4. -/
theorem exists_isSatakeParameter (Gd : DualGroup D) (Φ : GeometricFrobenius v) (hv : IsUnramifiedAt D v)
    (hσ : σ.IsIrreducible) (hs : σ.IsSmooth)
    (h : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ x, IsSatakeParameter Gd Φ σ x := by
  sorry

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}
  {r : LHom k Gd Hd}

/-- At a good place the matching of Satake parameters **does not depend on the Frobenius element**: if it holds for one
geometric Frobenius element, then it holds for all.

*Proof idea.* Two geometric Frobenius elements `Φ` and `Φ'` at `v` satisfy `Φ' = w * Φ * u * w⁻¹` for an element `w` of
the Weil group and an element `u` of an inertia group at `v`. Conjugation by `w` carries the Satake parameters over
`Φ * u` to the ones over `Φ'`, and `u` acts trivially on both dual groups and is sent to itself by `r`. -/
theorem IsGoodPlace.map_parameter_of_geometricFrobenius (hv : IsGoodPlace r π v) {Φ Φ' : GeometricFrobenius v}
    (h : ∀ x, IsSatakeParameterAt Gd π Φ x → IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x)) {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ' x) : IsSatakeParameterAt Hd π' Φ' (r.toMonoidHom x) := by
  sorry

end Functoriality
