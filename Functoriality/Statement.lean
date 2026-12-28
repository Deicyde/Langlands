/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import Functoriality.Local.Satake

/-!
# Global Langlands functoriality over function fields: the statement

The data are two connected reductive groups `G` and `H` over a global function field `F`, where `H` is quasi-split, an
admissible L-homomorphism `r : ^LG → ^LH` between the Weil forms of the L-groups, and an automorphic representation `π`
of `G(𝔸)`.

`goodPlaces r π` is the set of places at which `G`, `H`, `r` and `π` are all unramified. The complement is finite
(`Functoriality.finite_compl_goodPlaces`), so these are the closed points of a nonempty open subscheme `U` of the curve.

`IsFunctorialLift P r π π'` says that `π'` is an automorphic representation of `H(𝔸)` such that

* `π'` has a nonzero vector fixed by `∏_{v ∈ U} H(𝒪_v)`, and
* at every place `v ∈ U` the Satake parameter of `π'` is the image under `r` of the Satake parameter of `π`.

The main theorem `Functoriality.langlands_functoriality` says that such a representation exists. The set `U` may be the
whole curve, and no condition is imposed on `r` or `π` at the other places.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- An element of the Weil group of `F` belongs to an **inertia group** at the place `v`: it is the restriction of an
element of the inertia group of `F_v`, along some embedding of the algebraic closures. -/
def IsInertiaElement (v : Place k F) (w : WeilGroup k F) : Prop :=
  ∃ (i : PlaceEmbedding v) (w' : ClassFieldTheory.WeilGroup v.Completion),
    ClassFieldTheory.weilDegree v.Completion w' = 1 ∧ IsWeilRestriction i w' w

variable {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']

/-- The connected reductive group with absolute root datum `D` is **unramified** at `v`: it is quasi-split over `F_v`,
and inertia acts trivially on the based root datum, so that it splits over an unramified extension of `F_v`. -/
structure IsUnramifiedAt (D : AbsoluteRootData G ι X Y) (v : Place k F) : Prop where
  /-- The group has a Borel subgroup over `F_v`. -/
  exists_isBorelOver : ∃ B : HopfIdeal v.Completion (localGroup G v).obj,
    B.IsBorelOver v.Completion (localGroup G v).obj
  /-- Inertia acts trivially on the based root datum. -/
  galoisAction_eq_one (w : WeilGroup k F) (hw : IsInertiaElement v w) :
    D.galoisAction (WeilGroup.toGalois k F w) = 1

variable {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The **good places** of the functoriality problem: the groups `G` and `H` are unramified at `v`, the L-homomorphism
is trivial on inertia at `v`, and `π` has a nonzero vector fixed by a hyperspecial subgroup of `G(F_v)`. -/
structure IsGoodPlace (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) (v : Place k F) : Prop where
  /-- The source group is unramified at `v`. -/
  source : IsUnramifiedAt D v
  /-- The target group is unramified at `v`. -/
  target : IsUnramifiedAt D' v
  /-- The L-homomorphism is unramified at `v`. -/
  lHom (w : WeilGroup k F) (hw : IsInertiaElement v w) :
    r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w
  /-- The automorphic representation is unramified at `v`. -/
  exists_fixed : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
    ∃ x ≠ 0, ∀ g ∈ K, π (Points.ofLocal G v g) x = x

/-- The set of good places. -/
def goodPlaces (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) : Set (Place k F) :=
  {v | IsGoodPlace r π v}

/-- The element `x` of the L-group belongs to the Satake parameter of a **local component** of the representation `π` of
`G(𝔸)` at the place `v`, over the geometric Frobenius `Φ`. -/
def IsSatakeParameterAt (Gd : DualGroup D) (π : Representation ℂ (Points G (Adele k F)) V) {v : Place k F}
    (Φ : GeometricFrobenius v) (x : Gd.LGroup k) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (Points G v.Completion) W),
    IsLocalComponent π v σ ∧ IsSatakeParameter Gd Φ σ x

/-- The representation `π'` of `H(𝔸)` is a **functorial lift** of the representation `π` of `G(𝔸)` along the
L-homomorphism `r`, with full level at all good places. -/
structure IsFunctorialLift (P : PinnedForm k H) (r : LHom k Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V)
    {V' : Type} [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (Points H (Adele k F)) V') : Prop where
  /-- The lift is automorphic, in particular irreducible. -/
  isAutomorphic : IsAutomorphic π'
  /-- The lift is admissible. -/
  isAdmissible : π'.IsAdmissible
  /-- The lift has a nonzero vector fixed by the standard hyperspecial subgroups at all good places together. -/
  exists_fixed : ∃ x ≠ 0, ∀ h ∈ P.level (goodPlaces r π), π' h x = x
  /-- At a good place `π` has a Satake parameter. -/
  exists_parameter (v : Place k F) (hv : v ∈ goodPlaces r π) (Φ : GeometricFrobenius v) :
    ∃ x, IsSatakeParameterAt Gd π Φ x
  /-- At a good place the Satake parameter of `π'` is the image of the Satake parameter of `π`. -/
  map_parameter (v : Place k F) (hv : v ∈ goodPlaces r π) (Φ : GeometricFrobenius v) (x : Gd.LGroup k)
    (hx : IsSatakeParameterAt Gd π Φ x) : IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x)

end Functoriality
