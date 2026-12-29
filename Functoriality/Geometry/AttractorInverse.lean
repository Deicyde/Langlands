/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.Attractor
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Attractors of the inverse action

Let `𝔾ₘ` act on a scheme `X` over `S`. In the inverse action a point `λ` acts as `λ⁻¹` does in the given action. The
attractor of the inverse action is the repeller of the given action, and conversely. For spaces that are given by a
functor this is the content of `attractor_inverse` and `repeller_inverse` in `Functoriality.Geometry.Attractor`. This
file contains the version for schemes with Mathlib's actions `ModObj`, and for the diagrams of representing schemes:
the schemes `X⁺` and `X⁻` change places, and so do the morphisms `p⁺` and `p⁻`, `q⁺` and `q⁻`, and `s⁺` and `s⁻`. So
a theorem on the attractors of all schemes with an action of `𝔾ₘ` gives the corresponding theorem on the repellers.

## Main definitions

* `inverseSpace X`: the scheme `X` with the inverse action.
* `HyperbolicDiagram.inverse`: the diagram of `inverseSpace X` that a diagram of `X` defines.

## Main results

* `inverseSpace_smul`: a point `λ` acts as `λ⁻¹` does on `X`.
* `isModHom_inverseSpace`: an equivariant morphism is also equivariant for the inverse actions.
* `fixedPoints_inverseSpace`, `attractor_inverseSpace`, `repeller_inverseSpace`: the three functors of the inverse
  action.
* `HyperbolicDiagram.inverse_incl`, `inverse_pPlus`, `inverse_qPlus`, `inverse_sPlus`, `inverse_pMinus`,
  `inverse_qMinus`, `inverse_sMinus`: the morphisms of the diagram of the inverse action.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.GroupScheme

universe u

namespace Functoriality

open PresheafAction

noncomputable section

variable {S : Scheme.{u}}

/-! ### The inverse action on a scheme -/

/-- The scheme `X` with the inverse action of `𝔾ₘ`: a point `λ` acts as `λ⁻¹` does on `X`. -/
@[implicit_reducible]
def inverseSpace (X : Over S) : Over S :=
  X

/-- The space `inverseSpace X` is separated if `X` is separated. -/
instance (X : Over S) [IsSeparated X.hom] : IsSeparated (inverseSpace X).hom :=
  inferInstanceAs (IsSeparated X.hom)

/-- The space `inverseSpace X` is quasi-separated over `S` if `X` is quasi-separated over `S`. -/
instance (X : Over S) [QuasiSeparated X.hom] : QuasiSeparated (inverseSpace X).hom :=
  inferInstanceAs (QuasiSeparated X.hom)

/-- The space `inverseSpace X` is affine if `X` is affine. -/
instance (X : Over S) [IsAffine X.left] : IsAffine (inverseSpace X).left :=
  inferInstanceAs (IsAffine X.left)

/-- The space `inverseSpace X` is affine over `S` if `X` is affine over `S`. -/
instance (X : Over S) [IsAffineHom X.hom] : IsAffineHom (inverseSpace X).hom :=
  inferInstanceAs (IsAffineHom X.hom)

/-- The space `inverseSpace X` is quasi-compact over `S` if `X` is quasi-compact over `S`. -/
instance (X : Over S) [QuasiCompact X.hom] : QuasiCompact (inverseSpace X).hom :=
  inferInstanceAs (QuasiCompact X.hom)

/-- The space `inverseSpace X` is locally of finite type over `S` if `X` is locally of finite type over `S`. -/
instance (X : Over S) [LocallyOfFiniteType X.hom] : LocallyOfFiniteType (inverseSpace X).hom :=
  inferInstanceAs (LocallyOfFiniteType X.hom)

section Functors

variable (X : Over S) [ModObj (Gm S).X X]

/-- The inverse action is the restriction of the action along the inversion of `𝔾ₘ`. -/
instance : ModObj (Gm S).X (inverseSpace X) :=
  Mod.scalarRestriction ι[(Gm S).X] X

/-- The inverse action on the functor of points of a scheme `X` is `PresheafAction.inverse`. -/
theorem ofModObj_inverseSpace :
    ofModObj (Gm S).X (inverseSpace X) = inverse (Gm S).X (yoneda.obj X) :=
  ofModObj_scalarRestriction ι[(Gm S).X] X

variable {X} in
/-- For the inverse action a point `g` of `𝔾ₘ` acts as `g⁻¹` does on `X`. -/
theorem inverseSpace_smul {T : Over S} (g : T ⟶ (Gm S).X) (x : T ⟶ inverseSpace X) :
    g • x = HSMul.hSMul (β := T ⟶ X) g⁻¹ x := by
  refine Eq.trans ?_ (lift_whiskerRight_assoc g x ι[(Gm S).X] γ[(Gm S).X, X])
  rfl

/-- An equivariant morphism `f : X ⟶ Y` is also equivariant for the inverse actions. -/
theorem isModHom_inverseSpace {Y : Over S} [ModObj (Gm S).X Y] (f : X ⟶ Y) [IsModHom (Gm S).X f] :
    IsModHom (M := inverseSpace X) (N := inverseSpace Y) (Gm S).X f :=
  Mod.scalarRestriction_hom ι[(Gm S).X] X Y f

/-- The inverse action has the same fixed points. -/
theorem fixedPoints_inverseSpace :
    fixedPoints (Gm S).X (yoneda.obj (inverseSpace X)) = fixedPoints (Gm S).X (yoneda.obj X) :=
  (congrArg (fun A : PresheafAction (Gm S).X (yoneda.obj X) ↦ @fixedPoints _ _ _ (Gm S).X _ _ A)
    (ofModObj_inverseSpace X)).trans (fixedPoints_inverse _ _)

/-- **The attractor of the inverse action on a scheme is the repeller.** -/
theorem attractor_inverseSpace : attractor (yoneda.obj (inverseSpace X)) = repeller (yoneda.obj X) :=
  (congrArg (fun A : PresheafAction (Gm S).X (yoneda.obj X) ↦ @attractor S _ A)
    (ofModObj_inverseSpace X)).trans (attractor_inverse _)

/-- **The repeller of the inverse action on a scheme is the attractor.** -/
theorem repeller_inverseSpace : repeller (yoneda.obj (inverseSpace X)) = attractor (yoneda.obj X) :=
  (congrArg (fun A : PresheafAction (Gm S).X (yoneda.obj X) ↦ @repeller S _ A)
    (ofModObj_inverseSpace X)).trans (repeller_inverse _)

end Functors

/-! ### The diagram of the inverse action -/

section Transport

variable {F F' : (Over S)ᵒᵖ ⥤ Type u} {A A' : Subfunctor F} (h : A = A') {Z Z' : Over S}
  (r : A'.toFunctor.RepresentableBy Z)

/-- Maps from equal subfunctors with the same values define the same morphism. -/
private theorem homOfNatTrans_ofEq (r' : F'.RepresentableBy Z') {α : A.toFunctor ⟶ F'} {α' : A'.toFunctor ⟶ F'}
    (hα : ∀ T x hx hx', α.app T ⟨x, hx⟩ = α'.app T ⟨x, hx'⟩) :
    (representableByOfEq h r).homOfNatTrans r' α = r.homOfNatTrans r' α' := by
  subst h
  obtain rfl : α = α' := by
    ext T x
    exact hα T x.1 x.2 x.2
  rfl

/-- Maps between equal subfunctors with the same values define the same morphism. -/
private theorem homOfNatTrans_ofEq_ofEq {B B' : Subfunctor F'} (h' : B = B') (r' : B'.toFunctor.RepresentableBy Z')
    {α : A.toFunctor ⟶ B.toFunctor} {α' : A'.toFunctor ⟶ B'.toFunctor}
    (hα : ∀ T x hx hx', (α.app T ⟨x, hx⟩).1 = (α'.app T ⟨x, hx'⟩).1) :
    (representableByOfEq h r).homOfNatTrans (representableByOfEq h' r') α = r.homOfNatTrans r' α' := by
  subst h h'
  obtain rfl : α = α' := by
    ext T x
    exact Subtype.ext (hα T x.1 x.2 x.2)
  rfl

end Transport

section Values

variable {F : (Over S)ᵒᵖ ⥤ Type u} [PresheafAction (Gm S).X F] {χ : (Gm S).X ⟶ affineLine S} {T : (Over S)ᵒᵖ}

/-- The value at `1` of the equivariant map that a section `x` defines. -/
private theorem evalOne_app_mk {x : F.obj (op (affineLine S ⊗ T.unop))} (hx : x ∈ (equivariantMaps F χ).obj T) :
    (equivariantMaps.evalOne F χ).app T ⟨x, hx⟩ = F.map (lift (1 : T.unop ⟶ affineLine S) (𝟙 T.unop)).op x :=
  rfl

/-- The value at `0` of the equivariant map that a section `x` defines. -/
private theorem evalZero_app_mk {x : F.obj (op (affineLine S ⊗ T.unop))} (hx : x ∈ (equivariantMaps F χ).obj T) :
    ((equivariantMaps.evalZero F χ).app T ⟨x, hx⟩).1 = F.map (lift (0 : T.unop ⟶ affineLine S) (𝟙 T.unop)).op x :=
  rfl

/-- The constant map with a fixed point `x` as its value. -/
private theorem const_app_mk {x : F.obj T} (hx : x ∈ (fixedPoints (Gm S).X F).obj T) :
    ((equivariantMaps.const F χ).app T ⟨x, hx⟩).1 = F.map (snd (affineLine S) T.unop).op x :=
  rfl

end Values

namespace HyperbolicDiagram

variable {X : Over S} [ModObj (Gm S).X X] (D : HyperbolicDiagram X)

/-- **The diagram of the inverse action**: the attractor and the repeller change places. -/
def inverse : HyperbolicDiagram (inverseSpace X) where
  fixed := D.fixed
  attr := D.rep
  rep := D.attr
  fixedRepr := representableByOfEq (fixedPoints_inverseSpace X) D.fixedRepr
  attrRepr := representableByOfEq (attractor_inverseSpace X) D.repRepr
  repRepr := representableByOfEq (repeller_inverseSpace X) D.attrRepr

/-- The inclusion of the fixed points is the same for the inverse action. -/
theorem inverse_incl : D.inverse.incl = D.incl :=
  homOfNatTrans_ofEq (fixedPoints_inverseSpace X) D.fixedRepr (.yoneda X) fun _ _ _ _ ↦ rfl

/-- The morphism `p⁺` for the inverse action is the morphism `p⁻`. -/
theorem inverse_pPlus : D.inverse.pPlus = D.pMinus :=
  homOfNatTrans_ofEq (attractor_inverseSpace X) D.repRepr (.yoneda X)
    fun _ _ hx hx' ↦ (evalOne_app_mk hx).trans (evalOne_app_mk hx').symm

/-- The morphism `q⁺` for the inverse action is the morphism `q⁻`. -/
theorem inverse_qPlus : D.inverse.qPlus = D.qMinus :=
  homOfNatTrans_ofEq_ofEq (attractor_inverseSpace X) D.repRepr (fixedPoints_inverseSpace X) D.fixedRepr
    fun _ _ hx hx' ↦ (evalZero_app_mk hx).trans (evalZero_app_mk hx').symm

/-- The section `s⁺` for the inverse action is the section `s⁻`. -/
theorem inverse_sPlus : D.inverse.sPlus = D.sMinus :=
  homOfNatTrans_ofEq_ofEq (fixedPoints_inverseSpace X) D.fixedRepr (attractor_inverseSpace X) D.repRepr
    fun _ _ hx hx' ↦ (const_app_mk hx).trans (const_app_mk (F := yoneda.obj X) hx').symm

/-- The morphism `p⁻` for the inverse action is the morphism `p⁺`. -/
theorem inverse_pMinus : D.inverse.pMinus = D.pPlus :=
  homOfNatTrans_ofEq (repeller_inverseSpace X) D.attrRepr (.yoneda X)
    fun _ _ hx hx' ↦ (evalOne_app_mk hx).trans (evalOne_app_mk hx').symm

/-- The morphism `q⁻` for the inverse action is the morphism `q⁺`. -/
theorem inverse_qMinus : D.inverse.qMinus = D.qPlus :=
  homOfNatTrans_ofEq_ofEq (repeller_inverseSpace X) D.attrRepr (fixedPoints_inverseSpace X) D.fixedRepr
    fun _ _ hx hx' ↦ (evalZero_app_mk hx).trans (evalZero_app_mk hx').symm

/-- The section `s⁻` for the inverse action is the section `s⁺`. -/
theorem inverse_sMinus : D.inverse.sMinus = D.sPlus :=
  homOfNatTrans_ofEq_ofEq (fixedPoints_inverseSpace X) D.fixedRepr (repeller_inverseSpace X) D.attrRepr
    fun _ _ hx hx' ↦ (const_app_mk hx).trans (const_app_mk (F := yoneda.obj X) hx').symm

end HyperbolicDiagram

end

end Functoriality
