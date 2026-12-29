/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.PresheafAction
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
public import TauCeti.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Yoneda
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Attractors of an action of the multiplicative group

Let the multiplicative group `𝔾ₘ` act on a space `X` over a scheme `S`. Following T. Richarz, this file defines three
functors of a scheme `T` over `S`:

* the fixed points `X⁰`: the points of `X⁰` over `T` are the equivariant maps `T → X` for the trivial action on `T`;
* the attractor `X⁺`: the points of `X⁺` over `T` are the equivariant maps `𝔸¹ × T → X` for the action
  `λ · (a, t) = (λ a, t)`;
* the repeller `X⁻`: the points of `X⁻` over `T` are the equivariant maps `𝔸¹ × T → X` for the action
  `λ · (a, t) = (λ⁻¹ a, t)`.

They come with the maps `p⁺ : X⁺ → X` (the value of an equivariant map at `1`), `q⁺ : X⁺ → X⁰` (the value at `0`) and
`s⁺ : X⁰ → X⁺` (the constant map), and likewise `p⁻`, `q⁻` and `s⁻` for `X⁻`. The section `s⁺` satisfies
`q⁺ ∘ s⁺ = 1`, and `p⁺ ∘ s⁺` is the inclusion of `X⁰` in `X`. The diagram `X⁰ ← X⁺ → X` with its counterpart for `X⁻`
is the one in which hyperbolic localization is stated.

## The form of the definitions

A space over `S` is here a presheaf `F` on the category `Over S` of all schemes over `S`, and an action of `𝔾ₘ` on it
is a structure `PresheafAction (Gm S).X F`, for the group scheme `Gm S` of TauCeti. This covers the cases that occur
in applications:

* a scheme `X` over `S` with an action `ModObj (Gm S).X X` is the case `F = yoneda.obj X`. There is no condition on
  `X`: it need not be affine, separated or of finite type;
* algebraic spaces, ind-schemes and other spaces that are given by their functor of points on schemes over `S` are
  included as well. The definitions do not use that the functor is a sheaf. If it is a sheaf for some topology, then so
  are `X⁰`, `X⁺` and `X⁻` (`PresheafAction.isSheaf_fixedPoints`, `PresheafAction.isSheaf_equivariantMaps`).

The test objects `T` are all schemes over `S` and not only the affine ones. So the base `S` can be an arbitrary
scheme, `𝔸¹ × T` is again a test object, and the definitions can use the group scheme `𝔾ₘ` of TauCeti and Mathlib's
actions `ModObj` directly. By the Yoneda lemma a map `𝔸¹ × T → F` is an element of `F(𝔸¹ × T)`. So `X⁰` is a
subfunctor of `F`, and `X⁺` and `X⁻` are subfunctors of `T ↦ F(𝔸¹ × T)`. That a map is equivariant is a condition on
points over all schemes `T'` over `T`, see `mem_attractor_iff` and `mem_repeller_iff`. This general part does not
depend on schemes; it is in `Functoriality.Geometry.PresheafAction`. For a scheme `X` the points of `X⁰` and `X⁺` are
the equivariant morphisms in the sense of Mathlib's `IsModHom`, by `PresheafAction.mem_fixedPoints_iff_isModHom` and
`PresheafAction.mem_equivariantMaps_iff_isModHom`.

## Signs

A point `x` of `X` lies in the image of `X⁺` if `λ · x` has a limit for `λ → 0`, and in the image of `X⁻` if it has a
limit for `λ → ∞`; for separated `X` this is a theorem in `Functoriality.Geometry.AttractorSeparated`. So on an affine
scheme the functions `f` with `f(λ · x) = λ ^ i f(x)` vanish on `X⁺` for `i < 0` and on `X⁻` for `i > 0`.

## Main definitions

* `affineLine S` and `gmInclusion S`: the affine line over `S`, as a ring object, and the inclusion of `𝔾ₘ` in it.
* `attractor F`, `repeller F`: the functors `X⁺` and `X⁻`. The functor `X⁰` is
  `PresheafAction.fixedPoints (Gm S).X F`.
* `attractor.toSpace`, `attractor.toFixedPoints`, `attractor.ofFixedPoints`: the maps `p⁺`, `q⁺` and `s⁺`. The maps
  for the repeller have the corresponding names.
* `attractor.map`, `repeller.map`: the maps `X⁺ → Y⁺` and `X⁻ → Y⁻` that an equivariant map `X → Y` induces. The map
  `X⁰ → Y⁰` is `PresheafAction.fixedPoints.map`.
* `HyperbolicDiagram X`: schemes `X⁰`, `X⁺` and `X⁻` over `S` that represent the three functors of a scheme `X`. Its
  morphisms are `HyperbolicDiagram.incl`, `pPlus`, `qPlus`, `sPlus`, `pMinus`, `qMinus` and `sMinus`.
* `HyperbolicDiagram.mapFixed`, `mapAttr`, `mapRep`: the morphisms that an equivariant morphism `X ⟶ Y` induces.
* `HyperbolicDiagram.toPullback`: the map `j : X⁰ ⟶ X⁺ ×_X X⁻` with the components `s⁺` and `s⁻`. Hyperbolic
  localization is a statement on two functors from sheaves on `X` to sheaves on `X⁰`, and the natural transformation
  between them is constructed from `j`, which has to be an open immersion for this.
* `HyperbolicDiagram.ofMono`: a diagram for `X`, if the maps `X⁺ → X` and `X⁻ → X` are monomorphisms, from three
  monomorphisms to `X` with the right points.

That schemes represent the three functors is a theorem under suitable hypotheses, see §1 of Richarz's article and
`Functoriality.Geometry.AttractorLocal`. In a `HyperbolicDiagram` the schemes are data. They are unique up to
isomorphism (`HyperbolicDiagram.fixedIso`, `attrIso`, `repIso`), and the isomorphisms are compatible with the morphisms
(`HyperbolicDiagram.mapFixed_incl`, `mapAttr_pPlus` and so on).

## Main results

* `attractor_inverse`, `repeller_inverse`: the repeller is the attractor of the inverse action, and conversely.
* `HyperbolicDiagram.sPlus_qPlus`, `sPlus_pPlus`, `sMinus_qMinus`, `sMinus_pMinus`: the identities between the maps.
  For the functors they are `PresheafAction.equivariantMaps.const_comp_evalZero` and `const_comp_evalOne`.
* `HyperbolicDiagram.isIso_toPullback_iff`: the map `j` is an isomorphism if and only if `X⁰` is the fibre product of
  `X⁺` and `X⁻` over `X`. For affine schemes this is the case (`Functoriality.Geometry.AttractorAffineAction`).

The other files on attractors contain the case of affine schemes (`Functoriality.Geometry.AttractorAffine`,
`AttractorAffineAction` and `AttractorCoaction`) and more generally of schemes that are covered by stable affine open
subschemes (`AttractorLocal`). In these cases the diagram exists. There are also files on separated schemes
(`AttractorSeparated`), on the inverse action on a scheme (`AttractorInverse`), and on examples: trivial actions
(`AttractorTrivial`), affine spaces with weights (`AttractorAffineSpace`), and a group on which `𝔾ₘ` acts by
conjugation (`AttractorConjugation`).

## References

* T. Richarz, *Spaces with `𝔾ₘ`-action, hyperbolic localization and nearby cycles*, §1,
  [arXiv:1611.01669](https://arxiv.org/abs/1611.01669).
* V. Drinfeld, *On algebraic spaces with an action of `𝔾ₘ`*, [arXiv:1308.2604](https://arxiv.org/abs/1308.2604).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.GroupScheme

universe w u

namespace Functoriality

open PresheafAction

noncomputable section

variable {S : Scheme.{u}}

/-! ### The affine line and the multiplicative group -/

variable (S) in
/-- The affine line over `S`, as a commutative ring object of the category of schemes over `S`. -/
abbrev affineLine : Over S := 𝔸(PUnit.{u + 1}; S).asOver S

/-- The affine line is affine over `S`. -/
instance : IsAffineHom (affineLine S).hom :=
  inferInstanceAs (IsAffineHom (𝔸(PUnit.{u + 1}; S) ↘ S))

/-- The points of the affine line over a scheme `T` are the global functions on `T`. -/
def affineLine.pointsEquiv (T : Over S) : (T ⟶ affineLine S) ≃+* Γ(T.left, ⊤) :=
  (AffineSpace.homAsOverRingEquiv T).trans (RingEquiv.piUnique _)

/-- The function on `T` of a point `a` of the affine line is the coordinate of `a`. -/
theorem affineLine.pointsEquiv_apply {T : Over S} (a : T ⟶ affineLine S) :
    pointsEquiv T a = AffineSpace.homAsOverEquiv T a PUnit.unit :=
  congrFun (AffineSpace.homAsOverRingEquiv_apply T a) _

/-- The composite of a point of the affine line with `f : T' ⟶ T` corresponds to the pullback of the function along
`f`. -/
theorem affineLine.pointsEquiv_comp {T T' : Over S} (f : T' ⟶ T) (a : T ⟶ affineLine S) :
    pointsEquiv T' (f ≫ a) = f.left.appTop (pointsEquiv T a) := by
  simp only [pointsEquiv_apply, AffineSpace.homAsOverEquiv_comp f a]

/-- The coordinate function `a` on `𝔸¹ × T`. -/
abbrev affineLine.coord (T : Over S) : Γ((affineLine S ⊗ T).left, ⊤) :=
  pointsEquiv _ (fst (affineLine S) T)

/-- The value of the coordinate function on `𝔸¹ × T` at a point `(a, t)` is `a`. -/
theorem affineLine.appTop_coord {T T' : Over S} (a : T' ⟶ affineLine S) (t : T' ⟶ T) :
    (lift a t).left.appTop (coord T) = pointsEquiv T' a := by
  rw [← pointsEquiv_comp, lift_fst]

variable (S) in
/-- The inclusion of the multiplicative group in the affine line over `S`. -/
def gmInclusion : (Gm S).X ⟶ affineLine S :=
  (affineLine.pointsEquiv _).symm (Gm.pointsMulEquiv _ (𝟙 (Gm S).X) : Γ((Gm S).X.left, ⊤))

/-- On points the inclusion of the multiplicative group in the affine line sends a unit to itself. -/
@[simp]
theorem affineLine.pointsEquiv_comp_gmInclusion {T : Over S} (g : T ⟶ (Gm S).X) :
    affineLine.pointsEquiv T (g ≫ gmInclusion S) = Gm.pointsMulEquiv T g := by
  have := Gm.pointsMulEquiv_naturality g (𝟙 (Gm S).X)
  rw [Category.comp_id] at this
  rw [affineLine.pointsEquiv_comp, gmInclusion, RingEquiv.apply_symm_apply, this]
  rfl

/-- The inclusion of the multiplicative group in the affine line is multiplicative. -/
instance : IsMonHom (gmInclusion S) where
  one_hom := (affineLine.pointsEquiv _).injective <| by
    rw [affineLine.pointsEquiv_comp_gmInclusion, one_eq_one, one_eq_one, map_one, map_one, Units.val_one]
  mul_hom := (affineLine.pointsEquiv _).injective <| by
    rw [affineLine.pointsEquiv_comp_gmInclusion, mul_eq_mul, mul_eq_mul, map_mul, Units.val_mul,
      ← affineLine.pointsEquiv_comp_gmInclusion, ← affineLine.pointsEquiv_comp_gmInclusion, comp_mul, map_mul,
      tensorHom_fst, tensorHom_snd]

/-! ### The attractor and the repeller -/

section Definitions

variable (F : (Over S)ᵒᵖ ⥤ Type w) [PresheafAction (Gm S).X F]

/-- **The attractor `X⁺`** of an action of `𝔾ₘ` on a space `F` over `S`. Its points over `T` are the maps
`φ : 𝔸¹ × T → F` with `φ(λ a, t) = λ · φ(a, t)`, that is, the equivariant maps for the action `λ · (a, t) = (λ a, t)`
on `𝔸¹ × T`. -/
abbrev attractor : Subfunctor ((tensorLeft (affineLine S)).op ⋙ F) :=
  equivariantMaps F (gmInclusion S)

/-- **The repeller `X⁻`** of an action of `𝔾ₘ` on a space `F` over `S`. Its points over `T` are the maps
`φ : 𝔸¹ × T → F` with `φ(λ⁻¹ a, t) = λ · φ(a, t)`, that is, the equivariant maps for the action
`λ · (a, t) = (λ⁻¹ a, t)` on `𝔸¹ × T`. -/
abbrev repeller : Subfunctor ((tensorLeft (affineLine S)).op ⋙ F) :=
  equivariantMaps F (ι[(Gm S).X] ≫ gmInclusion S)

/-- The map `p⁺ : X⁺ → X`, evaluation at `1`. -/
abbrev attractor.toSpace : (attractor F).toFunctor ⟶ F :=
  equivariantMaps.evalOne F (gmInclusion S)

/-- The map `q⁺ : X⁺ → X⁰`, evaluation at `0`. -/
abbrev attractor.toFixedPoints : (attractor F).toFunctor ⟶ (fixedPoints (Gm S).X F).toFunctor :=
  equivariantMaps.evalZero F (gmInclusion S)

/-- The section `s⁺ : X⁰ → X⁺` of `q⁺`, which sends a fixed point to the constant map. -/
abbrev attractor.ofFixedPoints : (fixedPoints (Gm S).X F).toFunctor ⟶ (attractor F).toFunctor :=
  equivariantMaps.const F (gmInclusion S)

/-- The map `p⁻ : X⁻ → X`, evaluation at `1`. -/
abbrev repeller.toSpace : (repeller F).toFunctor ⟶ F :=
  equivariantMaps.evalOne F (ι[(Gm S).X] ≫ gmInclusion S)

/-- The map `q⁻ : X⁻ → X⁰`, evaluation at `0`. -/
abbrev repeller.toFixedPoints : (repeller F).toFunctor ⟶ (fixedPoints (Gm S).X F).toFunctor :=
  equivariantMaps.evalZero F (ι[(Gm S).X] ≫ gmInclusion S)

/-- The section `s⁻ : X⁰ → X⁻` of `q⁻`, which sends a fixed point to the constant map. -/
abbrev repeller.ofFixedPoints : (fixedPoints (Gm S).X F).toFunctor ⟶ (repeller F).toFunctor :=
  equivariantMaps.const F (ι[(Gm S).X] ≫ gmInclusion S)

variable {F} {F' : (Over S)ᵒᵖ ⥤ Type w} [PresheafAction (Gm S).X F'] (α : F ⟶ F') [IsEquivariant (Gm S).X α]

/-- The map `X⁺ → Y⁺` that an equivariant map `α : X → Y` induces. -/
abbrev attractor.map : (attractor F).toFunctor ⟶ (attractor F').toFunctor :=
  equivariantMaps.map (gmInclusion S) α

/-- The map `X⁻ → Y⁻` that an equivariant map `α : X → Y` induces. -/
abbrev repeller.map : (repeller F).toFunctor ⟶ (repeller F').toFunctor :=
  equivariantMaps.map (ι[(Gm S).X] ≫ gmInclusion S) α

variable (F)

/-- **The repeller is the attractor of the inverse action.** -/
theorem attractor_inverse : (letI := inverse (Gm S).X F; attractor F) = repeller F :=
  equivariantMaps_inverse _ F _

/-- The attractor is the repeller of the inverse action. -/
theorem repeller_inverse : (letI := inverse (Gm S).X F; repeller F) = attractor F := by
  rw [repeller, equivariantMaps_inverse, GrpObj.inv_comp_inv_assoc]

end Definitions

/-! ### Schemes -/

section Schemes

variable {X T : Over S} [ModObj (Gm S).X X] {φ : affineLine S ⊗ T ⟶ X}

/-- The points of the attractor of a scheme `X` over `T` are the morphisms `φ : 𝔸¹ × T ⟶ X` with
`φ(λ a, t) = λ · φ(a, t)`. -/
theorem mem_attractor_iff : φ ∈ (attractor (yoneda.obj X)).obj (op T) ↔
    ∀ ⦃T' : Over S⦄ (g : T' ⟶ (Gm S).X) (a : T' ⟶ affineLine S) (t : T' ⟶ T),
      lift ((g ≫ gmInclusion S) * a) t ≫ φ = g • (lift a t ≫ φ) :=
  Iff.rfl

/-- The points of the repeller of a scheme `X` over `T` are the morphisms `φ : 𝔸¹ × T ⟶ X` with
`φ(λ⁻¹ a, t) = λ · φ(a, t)`. -/
theorem mem_repeller_iff : φ ∈ (repeller (yoneda.obj X)).obj (op T) ↔
    ∀ ⦃T' : Over S⦄ (g : T' ⟶ (Gm S).X) (a : T' ⟶ affineLine S) (t : T' ⟶ T),
      lift ((g⁻¹ ≫ gmInclusion S) * a) t ≫ φ = g • (lift a t ≫ φ) := by
  simp only [Hom.inv_def, Category.assoc]
  exact Iff.rfl

end Schemes

/-! ### Representing schemes -/

section Representable

variable {C : Type*} [Category.{w} C] {F : Cᵒᵖ ⥤ Type w} {X Z : C} (α : F ⟶ yoneda.obj X) (i : Z ⟶ X) [Mono α] [Mono i]
  (h : ∀ ⦃T : C⦄ (x : T ⟶ X), x ∈ Set.range (α.app (op T)) ↔ ∃ y, y ≫ i = x)

/-- If the points of `F` are those that factor through `i`, then `F` is isomorphic to the functor of points of `Z`. -/
def yonedaIsoOfRange : yoneda.obj Z ≅ F :=
  Subfunctor.isoOfRangeEq (yoneda.map i) (G := Subfunctor.range α)
    (Subfunctor.ext <| funext fun T ↦ Set.ext fun x ↦ (h (T := T.unop) x).symm) ≪≫
  (Subfunctor.isoOfRangeEq α rfl).symm

/-- The isomorphism `yonedaIsoOfRange` is compatible with the maps to the functor of points of `X`. -/
@[reassoc (attr := simp)]
theorem yonedaIsoOfRange_hom_comp : (yonedaIsoOfRange α i h).hom ≫ α = yoneda.map i := by
  rw [yonedaIsoOfRange, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  conv_lhs => enter [2, 2]; rw [← Subfunctor.isoOfRangeEq_hom_ι α rfl]
  rw [Iso.inv_hom_id_assoc, Subfunctor.isoOfRangeEq_hom_ι]

/-- Let `F` be a subfunctor of the functor of points of `X`, given by a monomorphism `α`. If the points of `F` are those
that factor through a monomorphism `i : Z ⟶ X`, then `Z` represents `F`. -/
def representableByOfRange : F.RepresentableBy Z :=
  (Functor.RepresentableBy.yoneda Z).ofIso (yonedaIsoOfRange α i h)

/-- For the representation of `representableByOfRange` the morphism `i` corresponds to the monomorphism `α`. -/
theorem homOfNatTrans_representableByOfRange :
    (representableByOfRange α i h).homOfNatTrans (.yoneda X) α = i := by
  apply (Functor.RepresentableBy.yoneda X).homEquiv.injective
  rw [Functor.RepresentableBy.homEquiv_homOfNatTrans]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaIsoOfRange_hom_comp α i h) (op Z)) (𝟙 Z)).trans
    (Category.id_comp i)

/-- Equal subfunctors have the same representing objects. -/
def representableByOfEq {G : Cᵒᵖ ⥤ Type w} {A A' : Subfunctor G} (hA : A = A') (r : A'.toFunctor.RepresentableBy Z) :
    A.toFunctor.RepresentableBy Z where
  homEquiv := r.homEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hA])
  homEquiv_comp f g := Subtype.ext (congrArg Subtype.val (r.homEquiv_comp f g) :)

end Representable

/-- The hyperbolic localization diagram of a scheme `X` over `S` with an action of `𝔾ₘ`: schemes `X⁰`, `X⁺` and `X⁻`
that represent the fixed points, the attractor and the repeller. -/
structure HyperbolicDiagram (X : Over S) [ModObj (Gm S).X X] where
  /-- The scheme `X⁰` of fixed points. -/
  fixed : Over S
  /-- The attractor `X⁺`. -/
  attr : Over S
  /-- The repeller `X⁻`. -/
  rep : Over S
  /-- `X⁰` represents the fixed points. -/
  fixedRepr : (fixedPoints (Gm S).X (yoneda.obj X)).toFunctor.RepresentableBy fixed
  /-- `X⁺` represents the attractor. -/
  attrRepr : (attractor (yoneda.obj X)).toFunctor.RepresentableBy attr
  /-- `X⁻` represents the repeller. -/
  repRepr : (repeller (yoneda.obj X)).toFunctor.RepresentableBy rep

namespace HyperbolicDiagram

variable {X : Over S} [ModObj (Gm S).X X] (D : HyperbolicDiagram X)

/-- The inclusion `i : X⁰ ⟶ X` of the fixed points. -/
def incl : D.fixed ⟶ X :=
  D.fixedRepr.homOfNatTrans (.yoneda X) (fixedPoints (Gm S).X (yoneda.obj X)).ι

/-- The map `p⁺ : X⁺ ⟶ X`. -/
def pPlus : D.attr ⟶ X :=
  D.attrRepr.homOfNatTrans (.yoneda X) (attractor.toSpace (yoneda.obj X))

/-- The map `q⁺ : X⁺ ⟶ X⁰`. -/
def qPlus : D.attr ⟶ D.fixed :=
  D.attrRepr.homOfNatTrans D.fixedRepr (attractor.toFixedPoints (yoneda.obj X))

/-- The section `s⁺ : X⁰ ⟶ X⁺` of `q⁺`. -/
def sPlus : D.fixed ⟶ D.attr :=
  D.fixedRepr.homOfNatTrans D.attrRepr (attractor.ofFixedPoints (yoneda.obj X))

/-- The map `p⁻ : X⁻ ⟶ X`. -/
def pMinus : D.rep ⟶ X :=
  D.repRepr.homOfNatTrans (.yoneda X) (repeller.toSpace (yoneda.obj X))

/-- The map `q⁻ : X⁻ ⟶ X⁰`. -/
def qMinus : D.rep ⟶ D.fixed :=
  D.repRepr.homOfNatTrans D.fixedRepr (repeller.toFixedPoints (yoneda.obj X))

/-- The section `s⁻ : X⁰ ⟶ X⁻` of `q⁻`. -/
def sMinus : D.fixed ⟶ D.rep :=
  D.fixedRepr.homOfNatTrans D.repRepr (repeller.ofFixedPoints (yoneda.obj X))

/-- **The morphism `s⁺` is a section of `q⁺ : X⁺ ⟶ X⁰`.** -/
@[reassoc (attr := simp)]
theorem sPlus_qPlus : D.sPlus ≫ D.qPlus = 𝟙 D.fixed := by
  rw [sPlus, qPlus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_evalZero,
    Functor.RepresentableBy.homOfNatTrans_id]

/-- The composite of `X⁰ ⟶ X⁺ ⟶ X` is the inclusion of the fixed points. -/
@[reassoc (attr := simp)]
theorem sPlus_pPlus : D.sPlus ≫ D.pPlus = D.incl := by
  rw [sPlus, pPlus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_evalOne, incl]

/-- **The morphism `s⁻` is a section of `q⁻ : X⁻ ⟶ X⁰`.** -/
@[reassoc (attr := simp)]
theorem sMinus_qMinus : D.sMinus ≫ D.qMinus = 𝟙 D.fixed := by
  rw [sMinus, qMinus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_evalZero,
    Functor.RepresentableBy.homOfNatTrans_id]

/-- The composite of `X⁰ ⟶ X⁻ ⟶ X` is the inclusion of the fixed points. -/
@[reassoc (attr := simp)]
theorem sMinus_pMinus : D.sMinus ≫ D.pMinus = D.incl := by
  rw [sMinus, pMinus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_evalOne, incl]

/-! #### Points of the diagram -/

section Points

variable {T : Over S}

/-- The point of `X` that a point `y` of `X⁰` defines is the fixed point that corresponds to `y`. -/
theorem comp_incl (y : T ⟶ D.fixed) : y ≫ D.incl = (D.fixedRepr.homEquiv y).1 :=
  Functor.RepresentableBy.homEquiv_comp_homOfNatTrans _ (.yoneda X) _ y

/-- The morphism `p⁺` maps a point `y` of `X⁺` to the value at `1` of the equivariant map that corresponds to `y`. -/
theorem comp_pPlus (y : T ⟶ D.attr) :
    y ≫ D.pPlus = (attractor.toSpace (yoneda.obj X)).app (op T) (D.attrRepr.homEquiv y) :=
  Functor.RepresentableBy.homEquiv_comp_homOfNatTrans _ (.yoneda X) _ y

/-- The morphism `p⁻` maps a point `y` of `X⁻` to the value at `1` of the equivariant map that corresponds to `y`. -/
theorem comp_pMinus (y : T ⟶ D.rep) :
    y ≫ D.pMinus = (repeller.toSpace (yoneda.obj X)).app (op T) (D.repRepr.homEquiv y) :=
  Functor.RepresentableBy.homEquiv_comp_homOfNatTrans _ (.yoneda X) _ y

/-- The morphism `q⁺` maps a point `y` of `X⁺` to the value at `0` of the equivariant map that corresponds to `y`. -/
theorem comp_qPlus_incl (y : T ⟶ D.attr) :
    y ≫ D.qPlus ≫ D.incl = ((attractor.toFixedPoints (yoneda.obj X)).app (op T) (D.attrRepr.homEquiv y)).1 := by
  rw [← Category.assoc, comp_incl, qPlus, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans]

/-- The morphism `q⁻` maps a point `y` of `X⁻` to the value at `0` of the equivariant map that corresponds to `y`. -/
theorem comp_qMinus_incl (y : T ⟶ D.rep) :
    y ≫ D.qMinus ≫ D.incl = ((repeller.toFixedPoints (yoneda.obj X)).app (op T) (D.repRepr.homEquiv y)).1 := by
  rw [← Category.assoc, comp_incl, qMinus, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans]

/-- The inclusion `X⁰ ⟶ X` of the fixed points is a monomorphism. -/
instance : Mono D.incl where
  right_cancellation f g h := D.fixedRepr.homEquiv.injective <| Subtype.ext <| by
    rwa [comp_incl, comp_incl] at h

/-- If the map of functors `X⁺ → X` is a monomorphism, for instance for a separated scheme `X`, then so is the morphism
`p⁺` of schemes. -/
instance mono_pPlus [Mono (attractor.toSpace (yoneda.obj X))] : Mono D.pPlus where
  right_cancellation {T} f g h := D.attrRepr.homEquiv.injective <| by
    rw [comp_pPlus, comp_pPlus] at h
    exact (mono_iff_injective ((attractor.toSpace (yoneda.obj X)).app (op T))).1 inferInstance h

/-- If the map of functors `X⁻ → X` is a monomorphism, for instance for a separated scheme `X`, then so is the morphism
`p⁻` of schemes. -/
instance mono_pMinus [Mono (repeller.toSpace (yoneda.obj X))] : Mono D.pMinus where
  right_cancellation {T} f g h := D.repRepr.homEquiv.injective <| by
    rw [comp_pMinus, comp_pMinus] at h
    exact (mono_iff_injective ((repeller.toSpace (yoneda.obj X)).app (op T))).1 inferInstance h

/-- A point of `X` factors through `X⁰` if and only if it is a fixed point. -/
theorem exists_comp_incl_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.incl = x) ↔ x ∈ (fixedPoints (Gm S).X (yoneda.obj X)).obj (op T) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨D.fixedRepr.homEquiv.symm ⟨x, hx⟩, ?_⟩⟩
  · rw [← hy, comp_incl]
    exact (D.fixedRepr.homEquiv y).2
  · rw [comp_incl, Equiv.apply_symm_apply]

/-- A point `x` of `X` factors through `p⁺ : X⁺ ⟶ X` if and only if there is an equivariant map from the affine line to
`X` with the value `x` at `1`. -/
theorem exists_comp_pPlus_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.pPlus = x) ↔ x ∈ Set.range ((attractor.toSpace (yoneda.obj X)).app (op T)) :=
  D.attrRepr.exists_comp_eq_iff_of_homEquiv_comp (.yoneda X) _ _ D.comp_pPlus x

/-- A point `x` of `X` factors through `p⁻ : X⁻ ⟶ X` if and only if there is an equivariant map from the affine line
with the inverse action to `X` with the value `x` at `1`. -/
theorem exists_comp_pMinus_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.pMinus = x) ↔ x ∈ Set.range ((repeller.toSpace (yoneda.obj X)).app (op T)) :=
  D.repRepr.exists_comp_eq_iff_of_homEquiv_comp (.yoneda X) _ _ D.comp_pMinus x

end Points

/-! #### Functoriality -/

section Functoriality

/-- The morphism that the transformation `yoneda.map f` induces is `f`. -/
private theorem homOfNatTrans_yoneda_map {X Y : Over S} (f : X ⟶ Y) :
    (Functor.RepresentableBy.yoneda X).homOfNatTrans (.yoneda Y) (yoneda.map f) = f :=
  (Functor.RepresentableBy.yoneda Y).homEquiv.injective <| by
    rw [Functor.RepresentableBy.homEquiv_homOfNatTrans]
    exact Category.id_comp f

variable {Y Z : Over S} [ModObj (Gm S).X Y] [ModObj (Gm S).X Z] (E : HyperbolicDiagram Y) (E' : HyperbolicDiagram Z)
  (f : X ⟶ Y) [IsModHom (Gm S).X f] (g : Y ⟶ Z) [IsModHom (Gm S).X g]

/-- The morphism `X⁰ ⟶ Y⁰` that an equivariant morphism `f : X ⟶ Y` induces. -/
def mapFixed : D.fixed ⟶ E.fixed :=
  D.fixedRepr.homOfNatTrans E.fixedRepr (fixedPoints.map _ (yoneda.map f))

/-- The morphism `X⁺ ⟶ Y⁺` that an equivariant morphism `f : X ⟶ Y` induces. -/
def mapAttr : D.attr ⟶ E.attr :=
  D.attrRepr.homOfNatTrans E.attrRepr (equivariantMaps.map _ (yoneda.map f))

/-- The morphism `X⁻ ⟶ Y⁻` that an equivariant morphism `f : X ⟶ Y` induces. -/
def mapRep : D.rep ⟶ E.rep :=
  D.repRepr.homOfNatTrans E.repRepr (equivariantMaps.map _ (yoneda.map f))

/-- The morphism `X⁰ ⟶ Y⁰` is compatible with the inclusions of the fixed points. -/
@[reassoc (attr := simp)]
theorem mapFixed_incl : D.mapFixed E f ≫ E.incl = D.incl ≫ f := by
  rw [mapFixed, incl, ← Functor.RepresentableBy.homOfNatTrans_comp, fixedPoints.map_ι,
    Functor.RepresentableBy.homOfNatTrans_comp _ (.yoneda X), homOfNatTrans_yoneda_map, incl]

/-- The morphism `X⁺ ⟶ Y⁺` is compatible with the morphisms `p⁺`. -/
@[reassoc (attr := simp)]
theorem mapAttr_pPlus : D.mapAttr E f ≫ E.pPlus = D.pPlus ≫ f := by
  rw [mapAttr, pPlus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.map_comp_evalOne,
    Functor.RepresentableBy.homOfNatTrans_comp _ (.yoneda X), homOfNatTrans_yoneda_map, pPlus]

/-- The morphism `X⁻ ⟶ Y⁻` is compatible with the morphisms `p⁻`. -/
@[reassoc (attr := simp)]
theorem mapRep_pMinus : D.mapRep E f ≫ E.pMinus = D.pMinus ≫ f := by
  rw [mapRep, pMinus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.map_comp_evalOne,
    Functor.RepresentableBy.homOfNatTrans_comp _ (.yoneda X), homOfNatTrans_yoneda_map, pMinus]

/-- The morphisms `X⁺ ⟶ Y⁺` and `X⁰ ⟶ Y⁰` are compatible with the morphisms `q⁺`. -/
@[reassoc]
theorem mapAttr_qPlus : D.mapAttr E f ≫ E.qPlus = D.qPlus ≫ D.mapFixed E f := by
  rw [mapAttr, qPlus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.map_comp_evalZero, qPlus, mapFixed,
    ← Functor.RepresentableBy.homOfNatTrans_comp]

/-- The morphisms `X⁻ ⟶ Y⁻` and `X⁰ ⟶ Y⁰` are compatible with the morphisms `q⁻`. -/
@[reassoc]
theorem mapRep_qMinus : D.mapRep E f ≫ E.qMinus = D.qMinus ≫ D.mapFixed E f := by
  rw [mapRep, qMinus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.map_comp_evalZero, qMinus, mapFixed,
    ← Functor.RepresentableBy.homOfNatTrans_comp]

/-- The morphisms `X⁰ ⟶ Y⁰` and `X⁺ ⟶ Y⁺` are compatible with the sections `s⁺`. -/
@[reassoc]
theorem sPlus_mapAttr : D.sPlus ≫ D.mapAttr E f = D.mapFixed E f ≫ E.sPlus := by
  rw [mapAttr, sPlus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_map, sPlus, mapFixed,
    ← Functor.RepresentableBy.homOfNatTrans_comp]

/-- The morphisms `X⁰ ⟶ Y⁰` and `X⁻ ⟶ Y⁻` are compatible with the sections `s⁻`. -/
@[reassoc]
theorem sMinus_mapRep : D.sMinus ≫ D.mapRep E f = D.mapFixed E f ≫ E.sMinus := by
  rw [mapRep, sMinus, ← Functor.RepresentableBy.homOfNatTrans_comp, equivariantMaps.const_comp_map, sMinus, mapFixed,
    ← Functor.RepresentableBy.homOfNatTrans_comp]

/-- The identity of `X` induces the identity of `X⁰`. -/
@[simp]
theorem mapFixed_id : D.mapFixed D (𝟙 X) = 𝟙 _ := by
  simp only [mapFixed, CategoryTheory.Functor.map_id, fixedPoints.map_id, Functor.RepresentableBy.homOfNatTrans_id]

/-- The identity of `X` induces the identity of `X⁺`. -/
@[simp]
theorem mapAttr_id : D.mapAttr D (𝟙 X) = 𝟙 _ := by
  simp only [mapAttr, CategoryTheory.Functor.map_id, equivariantMaps.map_id, Functor.RepresentableBy.homOfNatTrans_id]

/-- The identity of `X` induces the identity of `X⁻`. -/
@[simp]
theorem mapRep_id : D.mapRep D (𝟙 X) = 𝟙 _ := by
  simp only [mapRep, CategoryTheory.Functor.map_id, equivariantMaps.map_id, Functor.RepresentableBy.homOfNatTrans_id]

/-- The morphism of fixed points of a composite is the composite. -/
@[reassoc]
theorem mapFixed_comp : D.mapFixed E' (f ≫ g) = D.mapFixed E f ≫ E.mapFixed E' g := by
  simp only [mapFixed, Functor.map_comp, fixedPoints.map_comp, Functor.RepresentableBy.homOfNatTrans_comp _ E.fixedRepr]

/-- The morphism of attractors of a composite is the composite. -/
@[reassoc]
theorem mapAttr_comp : D.mapAttr E' (f ≫ g) = D.mapAttr E f ≫ E.mapAttr E' g := by
  simp only [mapAttr, Functor.map_comp, equivariantMaps.map_comp,
    Functor.RepresentableBy.homOfNatTrans_comp _ E.attrRepr]

/-- The morphism of repellers of a composite is the composite. -/
@[reassoc]
theorem mapRep_comp : D.mapRep E' (f ≫ g) = D.mapRep E f ≫ E.mapRep E' g := by
  simp only [mapRep, Functor.map_comp, equivariantMaps.map_comp, Functor.RepresentableBy.homOfNatTrans_comp _ E.repRepr]

/-- The scheme `X⁰` is unique up to isomorphism. -/
@[simps]
def fixedIso (D D' : HyperbolicDiagram X) : D.fixed ≅ D'.fixed where
  hom := D.mapFixed D' (𝟙 X)
  inv := D'.mapFixed D (𝟙 X)
  hom_inv_id := by simp only [← mapFixed_comp, Category.comp_id, mapFixed_id]
  inv_hom_id := by simp only [← mapFixed_comp, Category.comp_id, mapFixed_id]

/-- The scheme `X⁺` is unique up to isomorphism. -/
@[simps]
def attrIso (D D' : HyperbolicDiagram X) : D.attr ≅ D'.attr where
  hom := D.mapAttr D' (𝟙 X)
  inv := D'.mapAttr D (𝟙 X)
  hom_inv_id := by simp only [← mapAttr_comp, Category.comp_id, mapAttr_id]
  inv_hom_id := by simp only [← mapAttr_comp, Category.comp_id, mapAttr_id]

/-- The scheme `X⁻` is unique up to isomorphism. -/
@[simps]
def repIso (D D' : HyperbolicDiagram X) : D.rep ≅ D'.rep where
  hom := D.mapRep D' (𝟙 X)
  inv := D'.mapRep D (𝟙 X)
  hom_inv_id := by simp only [← mapRep_comp, Category.comp_id, mapRep_id]
  inv_hom_id := by simp only [← mapRep_comp, Category.comp_id, mapRep_id]

end Functoriality

/-! #### The map to the fibre product of the attractor and the repeller -/

section FibreProduct

open Limits

/-- **The map `j : X⁰ ⟶ X⁺ ×_X X⁻`** with the components `s⁺` and `s⁻`. If `j` is an open immersion, then the functors
`j^*` and `j^!` on étale sheaves agree, and the natural transformation of hyperbolic localization is constructed from
this. The map `j` is a monomorphism. It is an isomorphism for affine schemes (`HyperbolicDiagram.isIso_toPullback`), and
an open immersion if `X` has a cover by stable affine open subschemes
(`IsZariskiLocallyLinearizable.isOpenImmersion_toPullback`). It need not be an isomorphism: for the projective line with
the action `λ · [x : y] = [λ x : y]` the fibre product also contains the open orbit. -/
def toPullback : D.fixed ⟶ pullback D.pPlus D.pMinus :=
  pullback.lift D.sPlus D.sMinus (D.sPlus_pPlus.trans D.sMinus_pMinus.symm)

/-- The first component of `j : X⁰ ⟶ X⁺ ×_X X⁻` is `s⁺`. -/
@[reassoc (attr := simp)]
theorem toPullback_fst : D.toPullback ≫ pullback.fst D.pPlus D.pMinus = D.sPlus :=
  pullback.lift_fst _ _ _

/-- The second component of `j : X⁰ ⟶ X⁺ ×_X X⁻` is `s⁻`. -/
@[reassoc (attr := simp)]
theorem toPullback_snd : D.toPullback ≫ pullback.snd D.pPlus D.pMinus = D.sMinus :=
  pullback.lift_snd _ _ _

/-- The map `j : X⁰ ⟶ X⁺ ×_X X⁻` is a monomorphism, because its composite with the map to `X` is the inclusion of the
fixed points. -/
instance mono_toPullback : Mono D.toPullback :=
  have : Mono (D.toPullback ≫ pullback.fst D.pPlus D.pMinus ≫ D.pPlus) := by
    rw [toPullback_fst_assoc, sPlus_pPlus]
    infer_instance
  mono_of_mono _ (pullback.fst D.pPlus D.pMinus ≫ D.pPlus)

/-- The map `j` is an isomorphism if and only if the fixed points are the fibre product of the attractor and the
repeller over `X`. -/
theorem isIso_toPullback_iff : IsIso D.toPullback ↔ IsPullback D.sPlus D.sMinus D.pPlus D.pMinus :=
  ⟨fun _ ↦ .of_iso_pullback ⟨D.sPlus_pPlus.trans D.sMinus_pMinus.symm⟩ (asIso D.toPullback) D.toPullback_fst
    D.toPullback_snd, fun h ↦ h.isIso_pullbackLift⟩

/-- The map `j` is compatible with the morphisms that an equivariant morphism `f : X ⟶ Y` induces. -/
@[reassoc]
theorem toPullback_map {Y : Over S} [ModObj (Gm S).X Y] (E : HyperbolicDiagram Y) (f : X ⟶ Y) [IsModHom (Gm S).X f] :
    D.toPullback ≫ pullback.map D.pPlus D.pMinus E.pPlus E.pMinus (D.mapAttr E f) (D.mapRep E f) f
      (D.mapAttr_pPlus E f).symm (D.mapRep_pMinus E f).symm = D.mapFixed E f ≫ E.toPullback := by
  ext1 <;> simp [sPlus_mapAttr, sMinus_mapRep]

end FibreProduct

/-! #### Construction of diagrams -/

section Construction

variable {Y : Over S} [ModObj (Gm S).X Y] (e : X ≅ Y) [IsModHom (Gm S).X e.hom]

/-- The diagram of `X` is also a diagram of a scheme `Y` that is equivariantly isomorphic to `X`. -/
def ofIso : HyperbolicDiagram Y where
  fixed := D.fixed
  attr := D.attr
  rep := D.rep
  fixedRepr :=
    have : IsEquivariant (Gm S).X (yoneda.mapIso e).hom := inferInstanceAs (IsEquivariant _ (yoneda.map e.hom))
    D.fixedRepr.ofIso (fixedPoints.mapIso _ (yoneda.mapIso e))
  attrRepr :=
    have : IsEquivariant (Gm S).X (yoneda.mapIso e).hom := inferInstanceAs (IsEquivariant _ (yoneda.map e.hom))
    D.attrRepr.ofIso (equivariantMaps.mapIso _ (yoneda.mapIso e))
  repRepr :=
    have : IsEquivariant (Gm S).X (yoneda.mapIso e).hom := inferInstanceAs (IsEquivariant _ (yoneda.map e.hom))
    D.repRepr.ofIso (equivariantMaps.mapIso _ (yoneda.mapIso e))

/-- The isomorphism `e : X ≅ Y` induces the identity of the scheme `X⁰`, which represents the fixed points of `X` and
of `Y`. -/
theorem mapFixed_ofIso : D.mapFixed (D.ofIso e) e.hom = 𝟙 _ :=
  (D.ofIso e).fixedRepr.homEquiv.injective <| by
    rw [mapFixed, Functor.RepresentableBy.homEquiv_homOfNatTrans]
    rfl

/-- The isomorphism `e : X ≅ Y` induces the identity of the scheme `X⁺`, which represents the attractors of `X` and of
`Y`. -/
theorem mapAttr_ofIso : D.mapAttr (D.ofIso e) e.hom = 𝟙 _ :=
  (D.ofIso e).attrRepr.homEquiv.injective <| by
    rw [mapAttr, Functor.RepresentableBy.homEquiv_homOfNatTrans]
    rfl

/-- The isomorphism `e : X ≅ Y` induces the identity of the scheme `X⁻`, which represents the repellers of `X` and of
`Y`. -/
theorem mapRep_ofIso : D.mapRep (D.ofIso e) e.hom = 𝟙 _ :=
  (D.ofIso e).repRepr.homEquiv.injective <| by
    rw [mapRep, Functor.RepresentableBy.homEquiv_homOfNatTrans]
    rfl

/-- The inclusion `X⁰ ⟶ Y` in the diagram `D.ofIso e` is the composite of the inclusion in `X` with `e`. -/
theorem ofIso_incl : (D.ofIso e).incl = D.incl ≫ e.hom := by
  rw [← mapFixed_incl, mapFixed_ofIso]
  exact (Category.id_comp _).symm

/-- The morphism `p⁺ : X⁺ ⟶ Y` in the diagram `D.ofIso e` is the composite of the one to `X` with `e`. -/
theorem ofIso_pPlus : (D.ofIso e).pPlus = D.pPlus ≫ e.hom := by
  rw [← mapAttr_pPlus, mapAttr_ofIso]
  exact (Category.id_comp _).symm

/-- The morphism `p⁻ : X⁻ ⟶ Y` in the diagram `D.ofIso e` is the composite of the one to `X` with `e`. -/
theorem ofIso_pMinus : (D.ofIso e).pMinus = D.pMinus ≫ e.hom := by
  rw [← mapRep_pMinus, mapRep_ofIso]
  exact (Category.id_comp _).symm

/-- The diagram `D.ofIso e` has the same morphism `q⁺ : X⁺ ⟶ X⁰` as `D`. -/
theorem ofIso_qPlus : (D.ofIso e).qPlus = D.qPlus := by
  have := D.mapAttr_qPlus (D.ofIso e) e.hom
  rw [mapAttr_ofIso, mapFixed_ofIso] at this
  exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))

/-- The diagram `D.ofIso e` has the same morphism `q⁻ : X⁻ ⟶ X⁰` as `D`. -/
theorem ofIso_qMinus : (D.ofIso e).qMinus = D.qMinus := by
  have := D.mapRep_qMinus (D.ofIso e) e.hom
  rw [mapRep_ofIso, mapFixed_ofIso] at this
  exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))

/-- The diagram `D.ofIso e` has the same section `s⁺ : X⁰ ⟶ X⁺` as `D`. -/
theorem ofIso_sPlus : (D.ofIso e).sPlus = D.sPlus := by
  have := D.sPlus_mapAttr (D.ofIso e) e.hom
  rw [mapAttr_ofIso, mapFixed_ofIso] at this
  exact (Category.id_comp _).symm.trans (this.symm.trans (Category.comp_id _))

/-- The diagram `D.ofIso e` has the same section `s⁻ : X⁰ ⟶ X⁻` as `D`. -/
theorem ofIso_sMinus : (D.ofIso e).sMinus = D.sMinus := by
  have := D.sMinus_mapRep (D.ofIso e) e.hom
  rw [mapRep_ofIso, mapFixed_ofIso] at this
  exact (Category.id_comp _).symm.trans (this.symm.trans (Category.comp_id _))

variable {Z₀ Z₁ Z₂ : Over S} (i : Z₀ ⟶ X) (p : Z₁ ⟶ X) (q : Z₂ ⟶ X) [Mono i] [Mono p] [Mono q]
  [Mono (attractor.toSpace (yoneda.obj X))] [Mono (repeller.toSpace (yoneda.obj X))]
  (hi : ∀ ⦃T : Over S⦄ (x : T ⟶ X), x ∈ (fixedPoints (Gm S).X (yoneda.obj X)).obj (op T) ↔ ∃ y, y ≫ i = x)
  (hp : ∀ ⦃T : Over S⦄ (x : T ⟶ X), x ∈ Set.range ((attractor.toSpace (yoneda.obj X)).app (op T)) ↔ ∃ y, y ≫ p = x)
  (hq : ∀ ⦃T : Over S⦄ (x : T ⟶ X), x ∈ Set.range ((repeller.toSpace (yoneda.obj X)).app (op T)) ↔ ∃ y, y ≫ q = x)

/-- The diagram that monomorphisms to `X` give whose points are the fixed points of `X` and the images of the attractor
and of the repeller. This needs that the maps `X⁺ → X` and `X⁻ → X` are monomorphisms, for instance `X` separated. -/
def ofMono : HyperbolicDiagram X where
  fixed := Z₀
  attr := Z₁
  rep := Z₂
  fixedRepr := representableByOfRange (fixedPoints (Gm S).X (yoneda.obj X)).ι i fun _ x ↦
    Iff.trans ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩ (hi x)
  attrRepr := representableByOfRange (attractor.toSpace (yoneda.obj X)) p hp
  repRepr := representableByOfRange (repeller.toSpace (yoneda.obj X)) q hq

/-- In the diagram `ofMono` the inclusion of the fixed points is the given monomorphism `i`. -/
theorem ofMono_incl : (ofMono i p q hi hp hq).incl = i :=
  homOfNatTrans_representableByOfRange (Z := Z₀) _ i _

/-- In the diagram `ofMono` the morphism `p⁺` is the given monomorphism `p`. -/
theorem ofMono_pPlus : (ofMono i p q hi hp hq).pPlus = p :=
  homOfNatTrans_representableByOfRange (Z := Z₁) _ p _

/-- In the diagram `ofMono` the morphism `p⁻` is the given monomorphism `q`. -/
theorem ofMono_pMinus : (ofMono i p q hi hp hq).pMinus = q :=
  homOfNatTrans_representableByOfRange (Z := Z₂) _ q _

end Construction

end HyperbolicDiagram

end

end Functoriality
