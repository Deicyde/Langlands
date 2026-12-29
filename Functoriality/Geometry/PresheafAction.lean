/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FixedPoint
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Fixed points and equivariant maps for an action on a presheaf

Let `G` be a monoid object of a category `C` with finite products, for instance a group scheme in the category of
schemes over a base. This file defines actions of `G` on a presheaf `F` on `C` and two functors for such an action:

* the fixed points of `G` on `F`, whose sections over `T` are the equivariant maps `T → F` for the trivial action of
  `G` on `T`;
* for a morphism `χ` from `G` to a monoid object `A`, the functor whose sections over `T` are the equivariant maps
  `A × T → F` for the action `g · (a, t) = (χ(g) a, t)` of `G` on `A × T`.

For `G = 𝔾ₘ` and the affine line `A` the second functor is the attractor for the inclusion `χ` of `𝔾ₘ` in the affine
line, and the repeller for `χ(λ) = λ⁻¹`. See `Functoriality.Geometry.Attractor`.

A presheaf is the most general kind of space that the definitions need. An object `X` of `C` with an action of `G` is
the case `F = yoneda.obj X`. By the Yoneda lemma the maps `A × T → F` are the elements of `F(A × T)`, so both functors
are subfunctors of simple ones: of `F`, and of `T ↦ F(A × T)`. That a map is equivariant is a condition on generalized
points, that is, on the elements `g`, `a` and `t` over all objects `T'` of `C`.

## Main definitions

* `PresheafAction G F`: an action of the monoid object `G` on the presheaf `F`.
* `PresheafAction.IsEquivariant G α`: the map `α` of presheaves commutes with the actions of `G`.
* `PresheafAction.fixedPoints G F`: the functor of fixed points.
* `PresheafAction.equivariantMaps F χ`: the functor of equivariant maps `A × T → F`.
* `PresheafAction.equivariantMaps.evalOne`, `evalZero` and `const`: evaluation of equivariant maps at `1`, evaluation
  at `0` with values in the fixed points, and the constant maps with values in the fixed points.
* `PresheafAction.fixedPoints.map`, `PresheafAction.equivariantMaps.map`: the maps that an equivariant map `F → F'`
  induces.
* `PresheafAction.inverse G F`: the inverse action of a commutative group object.

## Main results

* `PresheafAction.mem_fixedPoints_iff_isModHom`, `PresheafAction.mem_equivariantMaps_iff_isModHom`: for an object `X`
  of `C` the sections of the two functors are the equivariant morphisms `T ⟶ X` and `A ⊗ T ⟶ X`.
* `PresheafAction.equivariantMaps.const_comp_evalZero`, `PresheafAction.equivariantMaps.const_comp_evalOne`: the
  constant map with value `x` has the values `x` at `0` and at `1`.
* `PresheafAction.equivariantMaps.evalOne_injective`, `PresheafAction.equivariantMaps.mem_range_evalOne_iff`: if `G`
  is dense in `A`, in the sense that maps `A × T → F` are determined by their restriction to `G × T`, then an
  equivariant map is determined by its value at `1`, and the values at `1` are the `x` for which the orbit map
  `(g, t) ↦ g · x(t)` extends to `A × T`.
* `PresheafAction.equivariantMaps_inverse`: the equivariant maps for the inverse action are those for the inverse of
  `χ`.
* `PresheafAction.isSheaf_fixedPoints`, `PresheafAction.isSheaf_equivariantMaps`: if `F` is a sheaf for a Grothendieck
  topology on `C`, then the two functors are sheaves.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open scoped AddMonObj CommRingObj

universe w v u

namespace Functoriality

variable {C : Type u} [Category.{v} C]

/-- Two restrictions of a section of a presheaf compose. -/
private theorem map_op_map_op (F : Cᵒᵖ ⥤ Type w) {T T' T'' : C} (f : T' ⟶ T) (g : T'' ⟶ T') (x : F.obj (op T)) :
    F.map g.op (F.map f.op x) = F.map (g ≫ f).op x := by
  rw [op_comp, Functor.map_comp_apply]

variable [CartesianMonoidalCategory C]

/-! ### Actions on presheaves -/

/-- An action of a monoid object `G` on a presheaf `F`: the monoid of morphisms `T ⟶ G` acts on the sections of `F` over
`T`, for every object `T`, and these actions are compatible with restriction. -/
class PresheafAction (G : C) [MonObj G] (F : Cᵒᵖ ⥤ Type w) where
  /-- The action of the `T`-points of `G` on the sections over `T`. -/
  [mulAction (T : C) : MulAction (T ⟶ G) (F.obj (op T))]
  /-- The action is compatible with restriction. -/
  protected map_smul ⦃T T' : C⦄ (f : T' ⟶ T) (g : T ⟶ G) (x : F.obj (op T)) :
    F.map f.op (g • x) = (f ≫ g) • F.map f.op x

namespace PresheafAction

attribute [instance_reducible, instance] mulAction

section Action

variable (G : C) [MonObj G]

/-- An action of `G` on an object `X` is an action on the functor of points of `X`. -/
instance ofModObj (X : C) [ModObj G X] : PresheafAction G (yoneda.obj X) where
  mulAction T := Hom.mulAction (M := G) (X := X) T
  map_smul _ _ f g x := ModObj.comp_smul f g x

variable {G} {H : C} [MonObj H] (ψ : H ⟶ G) [IsMonHom ψ] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F]

/-- The restriction of an action of `G` along a homomorphism `ψ : H ⟶ G`, for instance along a cocharacter `𝔾ₘ ⟶ G`. -/
@[instance_reducible]
def compHom : PresheafAction H F where
  mulAction T := MulAction.compHom _ (IsMonHom.monoidHom ψ T)
  map_smul _ _ f h x := by
    refine (PresheafAction.map_smul f (h ≫ ψ) x).trans ?_
    rw [← Category.assoc]
    rfl

/-- In the restriction of an action along `ψ` a point `h` acts as `ψ(h)`. -/
theorem compHom_smul {T : C} (h : T ⟶ H) (x : F.obj (op T)) :
    letI := compHom ψ F
    h • x = (h ≫ ψ) • x :=
  rfl

/-- Two actions of `G` on `F` are equal if the points of `G` act in the same way. -/
theorem ext_smul {F : Cᵒᵖ ⥤ Type w} {A A' : PresheafAction G F}
    (h : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : F.obj (op T)), (letI := A; g • x) = (letI := A'; g • x)) : A = A' := by
  obtain @⟨m, _⟩ := A
  obtain @⟨m', _⟩ := A'
  obtain rfl : m = m' := funext fun T ↦ MulAction.ext (funext fun g ↦ funext fun x ↦ h g x)
  rfl

/-- For an object `X` the restriction of an action along `ψ` is Mathlib's `Mod.scalarRestriction ψ X`. -/
theorem ofModObj_scalarRestriction (X : C) [ModObj G X] :
    (letI := Mod.scalarRestriction ψ X; ofModObj H X) = compHom ψ (yoneda.obj X) :=
  ext_smul fun T h x ↦ by
    refine Eq.trans ?_ (lift_whiskerRight_assoc h x ψ γ[G, X])
    rfl

variable (G) in
/-- A map of presheaves with an action of `G` is equivariant if it commutes with the action. -/
class IsEquivariant {F F' : Cᵒᵖ ⥤ Type w} [PresheafAction G F] [PresheafAction G F'] (α : F ⟶ F') : Prop where
  /-- The map commutes with the action. -/
  app_smul ⦃T : C⦄ (g : T ⟶ G) (x : F.obj (op T)) : α.app (op T) (g • x) = g • α.app (op T) x

variable (G)

/-- An equivariant morphism of objects is an equivariant map of the functors of points. -/
instance {X Y : C} [ModObj G X] [ModObj G Y] (f : X ⟶ Y) [IsModHom G f] : IsEquivariant G (yoneda.map f) :=
  ⟨fun _ g x ↦ IsModHom.map_smul f g x⟩

/-- The identity is equivariant. -/
instance : IsEquivariant G (𝟙 F) :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- A composite of equivariant maps is equivariant. -/
instance {F F' F'' : Cᵒᵖ ⥤ Type w} [PresheafAction G F] [PresheafAction G F'] [PresheafAction G F''] (α : F ⟶ F')
    (β : F' ⟶ F'') [IsEquivariant G α] [IsEquivariant G β] : IsEquivariant G (α ≫ β) :=
  ⟨fun _ g x ↦ (congrArg _ (IsEquivariant.app_smul g x)).trans (IsEquivariant.app_smul g _)⟩

/-- The inverse of an equivariant isomorphism is equivariant. -/
instance IsEquivariant.inv {F F' : Cᵒᵖ ⥤ Type w} [PresheafAction G F] [PresheafAction G F'] (α : F ≅ F')
    [IsEquivariant G α.hom] : IsEquivariant G α.inv :=
  ⟨fun T g x ↦ by
    have h (y : F.obj (op T)) : α.inv.app (op T) (α.hom.app (op T) y) = y := Iso.hom_inv_id_app_apply α _ y
    have h' : α.hom.app (op T) (α.inv.app (op T) x) = x := Iso.inv_hom_id_app_apply α _ x
    conv_lhs => rw [← h', ← IsEquivariant.app_smul, h]⟩

end Action

/-! ### Fixed points -/

section FixedPoints

variable (G : C) [MonObj G] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F]

/-- The functor of fixed points of an action of `G` on `F`. A section `x` over `T` is a fixed point if every point of
`G` over every object `T'` over `T` fixes the restriction of `x` to `T'`. -/
def fixedPoints : Subfunctor F where
  obj T := {x | ∀ ⦃T' : C⦄ (t : T' ⟶ T.unop) (g : T' ⟶ G), g • F.map t.op x = F.map t.op x}
  map f x hx T' t g := by simpa using hx (t ≫ f.unop) g

variable {G F}

/-- A section is a fixed point if all points of `G` fix its restrictions. -/
theorem mem_fixedPoints_iff {T : C} {x : F.obj (op T)} : x ∈ (fixedPoints G F).obj (op T) ↔
    ∀ ⦃T' : C⦄ (t : T' ⟶ T) (g : T' ⟶ G), g • F.map t.op x = F.map t.op x :=
  Iff.rfl

/-- A section over `T` is a fixed point if the universal point of `G` over `G × T` fixes it. -/
theorem mem_fixedPoints_iff_universal {T : C} {x : F.obj (op T)} :
    x ∈ (fixedPoints G F).obj (op T) ↔ fst G T • F.map (snd G T).op x = F.map (snd G T).op x := by
  refine ⟨fun h ↦ h _ _, fun h T' t g ↦ ?_⟩
  have := congrArg (F.map (lift g t).op) h
  rwa [PresheafAction.map_smul, map_op_map_op, lift_fst, lift_snd] at this

/-- The fixed points of `G` on an object `X` are the equivariant morphisms `T ⟶ X` for the trivial action on `T`. -/
theorem mem_fixedPoints_iff_isModHom {X T : C} [ModObj G X] {x : T ⟶ X} :
    x ∈ (fixedPoints G (yoneda.obj X)).obj (op T) ↔
      letI := ModObj.trivialAction G T
      IsModHom G x := by
  let := ModObj.trivialAction G T
  rw [TauCeti.isModHom_iff_map_smul]
  have h {T' : C} (g : T' ⟶ G) (t : T' ⟶ T) : g • t = t := by
    rw [Hom.smul_def]
    exact lift_snd g t
  exact forall_congr' fun T' ↦ ⟨fun H g t ↦ by rw [h]; exact (H t g).symm, fun H t g ↦ by
    have := H g t
    rw [h] at this
    exact this.symm⟩

/-- The global sections of the fixed points are the fixed global points of TauCeti. -/
theorem mem_fixedPoints_iff_isFixedPoint {X : C} [ModObj G X] {x : 𝟙_ C ⟶ X} :
    x ∈ (fixedPoints G (yoneda.obj X)).obj (op (𝟙_ C)) ↔ TauCeti.IsFixedPoint G x := by
  rw [TauCeti.isFixedPoint_iff_forall_smul]
  exact ⟨fun h T g ↦ h _ g, fun h T t g ↦ toUnit_unique t (toUnit T) ▸ h g⟩

variable (G) {F' F'' : Cᵒᵖ ⥤ Type w} [PresheafAction G F'] [PresheafAction G F'']

/-- An equivariant map maps fixed points to fixed points. -/
def fixedPoints.map (α : F ⟶ F') [IsEquivariant G α] :
    (fixedPoints G F).toFunctor ⟶ (fixedPoints G F').toFunctor :=
  Subfunctor.lift ((fixedPoints G F).ι ≫ α) <| (Subfunctor.le_def _ _).2 <| by
    rintro T _ ⟨x, rfl⟩ T' t g
    change g • F'.map _ (α.app _ x.1) = F'.map _ (α.app _ x.1)
    rw [← NatTrans.naturality_apply, ← IsEquivariant.app_smul, x.2 t g]

/-- The map of fixed points is the restriction of the given map. -/
@[reassoc (attr := simp)]
theorem fixedPoints.map_ι (α : F ⟶ F') [IsEquivariant G α] :
    fixedPoints.map G α ≫ (fixedPoints G F').ι = (fixedPoints G F).ι ≫ α :=
  rfl

/-- The identity induces the identity of the fixed points. -/
@[simp]
theorem fixedPoints.map_id : fixedPoints.map G (𝟙 F) = 𝟙 _ :=
  rfl

/-- The map of fixed points of a composite is the composite. -/
@[reassoc]
theorem fixedPoints.map_comp (α : F ⟶ F') [IsEquivariant G α] (β : F' ⟶ F'') [IsEquivariant G β] :
    fixedPoints.map G (α ≫ β) = fixedPoints.map G α ≫ fixedPoints.map G β :=
  rfl

/-- An equivariant isomorphism identifies the fixed points. -/
@[simps]
def fixedPoints.mapIso (α : F ≅ F') [IsEquivariant G α.hom] :
    (fixedPoints G F).toFunctor ≅ (fixedPoints G F').toFunctor where
  hom := fixedPoints.map G α.hom
  inv := fixedPoints.map G α.inv
  hom_inv_id := by simp only [← fixedPoints.map_comp, α.hom_inv_id, fixedPoints.map_id]
  inv_hom_id := by simp only [← fixedPoints.map_comp, α.inv_hom_id, fixedPoints.map_id]

end FixedPoints

/-! ### Equivariant maps -/

section EquivariantMaps

variable {G : C} [MonObj G] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F] {A : C} [MonObj A] (χ : G ⟶ A)

/-- The functor of equivariant maps from `A` to `F`, where `G` acts on `A` through `χ : G ⟶ A` by multiplication: its
sections over `T` are the maps `φ : A × T → F` with `φ(χ(g) a, t) = g · φ(a, t)` for all points `g`, `a` and `t` over
all objects `T'`. By the Yoneda lemma `φ` is a section of `F` over `A ⊗ T`, and `φ(a, t)` is its restriction along
`lift a t : T' ⟶ A ⊗ T`. The formula makes sense for every morphism `χ`; it describes equivariant maps if `χ` is a
homomorphism, as in all applications. -/
def equivariantMaps : Subfunctor ((tensorLeft A).op ⋙ F) where
  obj T := {φ | ∀ ⦃T' : C⦄ (g : T' ⟶ G) (a : T' ⟶ A) (t : T' ⟶ T.unop),
    F.map (lift ((g ≫ χ) * a) t).op φ = g • F.map (lift a t).op φ}
  map f φ hφ T' g a t := by
    have := hφ g a (t ≫ f.unop)
    rw [← lift_whiskerLeft, ← lift_whiskerLeft, ← map_op_map_op, ← map_op_map_op] at this
    exact this

variable {F χ}

/-- A map `φ : A × T → F` is equivariant if `φ(χ(g) a, t) = g · φ(a, t)` for all points `g`, `a` and `t`. -/
theorem mem_equivariantMaps_iff {T : C} {φ : F.obj (op (A ⊗ T))} :
    φ ∈ (equivariantMaps F χ).obj (op T) ↔ ∀ ⦃T' : C⦄ (g : T' ⟶ G) (a : T' ⟶ A) (t : T' ⟶ T),
      F.map (lift ((g ≫ χ) * a) t).op φ = g • F.map (lift a t).op φ :=
  Iff.rfl

/-- A map `A × T → F` is equivariant if it is so on the universal points of `G`, `A` and `T` over `G × (A × T)`. -/
theorem mem_equivariantMaps_iff_universal {T : C} {φ : F.obj (op (A ⊗ T))} :
    φ ∈ (equivariantMaps F χ).obj (op T) ↔
      F.map (lift ((fst G (A ⊗ T) ≫ χ) * (snd G (A ⊗ T) ≫ fst A T)) (snd G (A ⊗ T) ≫ snd A T)).op φ =
        fst G (A ⊗ T) • F.map (snd G (A ⊗ T)).op φ := by
  have hs : snd G (A ⊗ T) = lift (snd G (A ⊗ T) ≫ fst A T) (snd G (A ⊗ T) ≫ snd A T) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine ⟨fun h ↦ (h _ _ _).trans (by rw [← hs]), fun h T' g a t ↦ ?_⟩
  have := congrArg (F.map (lift g (lift a t)).op) h
  rwa [PresheafAction.map_smul, map_op_map_op, map_op_map_op, comp_lift, comp_mul, lift_fst_assoc, lift_snd_assoc,
    lift_snd_assoc, lift_fst, lift_snd, lift_fst, lift_snd] at this

/-- The equivariant maps to an object `X` are given by one equation for morphisms `T' ⟶ X`. -/
theorem mem_equivariantMaps_yoneda_iff {X T : C} [ModObj G X] {φ : A ⊗ T ⟶ X} :
    φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T) ↔
      ∀ ⦃T' : C⦄ (g : T' ⟶ G) (a : T' ⟶ A) (t : T' ⟶ T), lift ((g ≫ χ) * a) t ≫ φ = g • (lift a t ≫ φ) :=
  Iff.rfl

/-- The equivariant maps from `A` to an object `X` are the equivariant morphisms `A ⊗ T ⟶ X`, where `G` acts on `A ⊗ T`
through `χ` and the multiplication on the first factor. -/
theorem mem_equivariantMaps_iff_isModHom [IsMonHom χ] {X T : C} [ModObj G X] {φ : A ⊗ T ⟶ X} :
    φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T) ↔
      letI := TauCeti.freeModObj A T
      letI := Mod.scalarRestriction χ (A ⊗ T)
      IsModHom G φ := by
  let := TauCeti.freeModObj A T
  let := Mod.scalarRestriction χ (A ⊗ T)
  have h {T' : C} (g : T' ⟶ G) (a : T' ⟶ A) (t : T' ⟶ T) : g • lift a t = lift ((g ≫ χ) * a) t := by
    rw [Hom.smul_def, Mod.scalarRestriction_smul, show γ[A, A ⊗ T] = _ from TauCeti.freeMod_smul A T]
    ext <;> simp [Hom.mul_def]
  rw [mem_equivariantMaps_yoneda_iff, TauCeti.isModHom_iff_map_smul]
  refine ⟨fun H T' g x ↦ ?_, fun H T' g a t ↦ ?_⟩
  · have := H g (x ≫ fst A T) (x ≫ snd A T)
    rwa [← h, ← comp_lift, lift_fst_snd, Category.comp_id] at this
  · rw [← h, H]

end EquivariantMaps

/-! ### The maps between the functors -/

section Maps

variable (F : Cᵒᵖ ⥤ Type w)

/-- Evaluation at a point `a` of `A`: a map `φ : A × T → F` gives the map `t ↦ φ(a, t)` from `T` to `F`. -/
def evalAt {A : C} (a : 𝟙_ C ⟶ A) : (tensorLeft A).op ⋙ F ⟶ F where
  app T := F.map (lift (toUnit T.unop ≫ a) (𝟙 T.unop)).op
  naturality T T' f := by
    ext φ
    change F.map _ (F.map (A ◁ f.unop).op φ) = F.map f.unop.op (F.map _ φ)
    rw [map_op_map_op, map_op_map_op]
    congr 3
    ext <;> simp

/-- The maps `A × T → F` that do not depend on `A`: a section `x` over `T` gives the map `(a, t) ↦ x(t)`. -/
def constMaps (A : C) : F ⟶ (tensorLeft A).op ⋙ F where
  app T := F.map (snd A T.unop).op
  naturality T T' f := by
    ext x
    change F.map _ (F.map f.unop.op x) = F.map (A ◁ f.unop).op (F.map _ x)
    rw [map_op_map_op, map_op_map_op, whiskerLeft_snd]

/-- The value of a constant map at a point is the constant. -/
@[reassoc (attr := simp)]
theorem constMaps_comp_evalAt {A : C} (a : 𝟙_ C ⟶ A) : constMaps F A ≫ evalAt F a = 𝟙 F := by
  ext T x
  change F.map _ (F.map _ x) = x
  rw [map_op_map_op, lift_snd, op_id, Functor.map_id_apply]

end Maps

namespace equivariantMaps

section One

variable {G : C} [MonObj G] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F] {A : C} [MonObj A] (χ : G ⟶ A)

/-- Evaluation of equivariant maps at the point `1` of `A`. -/
def evalOne : (equivariantMaps F χ).toFunctor ⟶ F :=
  (equivariantMaps F χ).ι ≫ evalAt F η[A]

/-- The value of an equivariant map at `1` is its restriction along `t ↦ (1, t)`. -/
theorem evalOne_app {T : C} (φ : (equivariantMaps F χ).toFunctor.obj (op T)) :
    (evalOne F χ).app (op T) φ = F.map (lift (1 : T ⟶ A) (𝟙 T)).op φ.1 :=
  rfl

/-- The value of an equivariant map at `1` determines its values on the image of `χ`: `φ(χ(g), t) = g · φ(1, t)`. -/
theorem map_lift_comp {T : C} (φ : (equivariantMaps F χ).toFunctor.obj (op T)) {T' : C} (g : T' ⟶ G) (t : T' ⟶ T) :
    F.map (lift (g ≫ χ) t).op φ.1 = g • F.map t.op ((evalOne F χ).app (op T) φ) := by
  have := φ.2 g 1 t
  rw [_root_.mul_one] at this
  rw [this, evalOne_app, map_op_map_op, comp_lift, comp_one, Category.comp_id]

/-- An equivariant map `A × T → F` is determined by its value at `1`, if every map `A × T → F` is determined by its
restriction to `G × T` along `χ`. -/
theorem evalOne_injective {T : C} (h : Function.Injective (F.map (χ ▷ T).op)) :
    Function.Injective ((evalOne F χ).app (op T)) := by
  have key (φ : (equivariantMaps F χ).toFunctor.obj (op T)) :
      F.map (χ ▷ T).op φ.1 = fst G T • F.map (snd G T).op ((evalOne F χ).app (op T) φ) := by
    rw [← map_lift_comp, show χ ▷ T = lift (fst G T ≫ χ) (snd G T) by ext <;> simp]
  exact fun φ ψ hφ ↦ Subtype.ext (h (by rw [key, key, hφ]))

/-- Let every map `A × T → F` be determined by its restriction to `G × T` along `χ`. Then a section `x` of `F` over
`T` is the value at `1` of an equivariant map if and only if the orbit map `G × T → F`, `(g, t) ↦ g · x(t)`, extends
to a map `A × T → F`. -/
theorem mem_range_evalOne_iff [IsMonHom χ] (h : ∀ T : C, Function.Injective (F.map (χ ▷ T).op)) {T : C}
    {x : F.obj (op T)} : x ∈ Set.range ((evalOne F χ).app (op T)) ↔
      ∃ φ : F.obj (op (A ⊗ T)), F.map (χ ▷ T).op φ = fst G T • F.map (snd G T).op x := by
  refine ⟨?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.1, ?_⟩
    rw [← map_lift_comp, show χ ▷ T = lift (fst G T ≫ χ) (snd G T) by ext <;> simp]
  -- the values of `φ` on the image of `χ`
  have key {T' : C} (g : T' ⟶ G) (t : T' ⟶ T) : F.map (lift (g ≫ χ) t).op φ = g • F.map t.op x := by
    have := congrArg (F.map (lift g t).op) hφ
    rwa [PresheafAction.map_smul, map_op_map_op, map_op_map_op, lift_fst, lift_snd, lift_whiskerRight] at this
  refine ⟨⟨φ, fun T' g a t ↦ ?_⟩, ?_⟩
  · -- the two sides of the equation as maps `A × T' → F` agree on `G × T'`
    have hg : F.map (lift ((snd A T' ≫ g ≫ χ) * fst A T') (snd A T' ≫ t)).op φ =
        (snd A T' ≫ g) • F.map (A ◁ t).op φ := h T' <| by
      rw [PresheafAction.map_smul, map_op_map_op, map_op_map_op, comp_lift, comp_mul, whiskerRight_snd_assoc,
        whiskerRight_snd_assoc, whiskerRight_snd_assoc, whiskerRight_fst,
        show χ ▷ T' ≫ A ◁ t = lift (fst G T' ≫ χ) (snd G T' ≫ t) by ext <;> simp, key, ← Category.assoc, ← mul_comp,
        key, mul_smul]
    have := congrArg (F.map (lift a (𝟙 T')).op) hg
    rwa [PresheafAction.map_smul, map_op_map_op, map_op_map_op, comp_lift, comp_mul, lift_snd_assoc, lift_snd_assoc,
      lift_snd_assoc, lift_fst, Category.id_comp, Category.id_comp, Category.id_comp, lift_whiskerLeft,
      Category.id_comp] at this
  · rw [evalOne_app, ← one_comp χ, key, one_smul, op_id, Functor.map_id_apply]

/-- The constant maps with values in the fixed points are equivariant. -/
def const : (fixedPoints G F).toFunctor ⟶ (equivariantMaps F χ).toFunctor :=
  Subfunctor.lift ((fixedPoints G F).ι ≫ constMaps F A) <| (Subfunctor.le_def _ _).2 <| by
    rintro T _ ⟨x, rfl⟩ T' g a t
    change F.map _ (F.map _ x.1) = g • F.map _ (F.map _ x.1)
    rw [map_op_map_op, map_op_map_op, lift_snd, lift_snd]
    exact (x.2 t g).symm

/-- The constant map with value `x` is the restriction of `x` along the projection `A × T → T`. -/
theorem const_app {T : C} (x : (fixedPoints G F).toFunctor.obj (op T)) :
    ((const F χ).app (op T) x).1 = F.map (snd A T).op x.1 :=
  rfl

/-- The constant map with value `x` has the value `x` at `1`. -/
@[reassoc (attr := simp)]
theorem const_comp_evalOne : const F χ ≫ evalOne F χ = (fixedPoints G F).ι := by
  rw [const, evalOne, Subfunctor.lift_ι_assoc, Category.assoc, constMaps_comp_evalAt, Category.comp_id]

end One

section Zero

variable [BraidedCategory C] {G : C} [MonObj G] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F] {A : C} [CommRingObj A]
  (χ : G ⟶ A)

/-- Evaluation of equivariant maps at the point `0` of a ring object `A`. The value at `0` is a fixed point, because `G`
acts on `A` by multiplication and fixes `0`. -/
def evalZero : (equivariantMaps F χ).toFunctor ⟶ (fixedPoints G F).toFunctor :=
  Subfunctor.lift ((equivariantMaps F χ).ι ≫ evalAt F ζ[A]) <| (Subfunctor.le_def _ _).2 <| by
    rintro T _ ⟨φ, rfl⟩ T' t g
    change g • F.map _ (F.map _ φ.1) = F.map _ (F.map _ φ.1)
    have := φ.2 g 0 t
    rw [mul_zero] at this
    rw [map_op_map_op, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
    exact this.symm

/-- The value of an equivariant map at `0` is its restriction along `t ↦ (0, t)`. -/
theorem evalZero_app {T : C} (φ : (equivariantMaps F χ).toFunctor.obj (op T)) :
    ((evalZero F χ).app (op T) φ).1 = F.map (lift (0 : T ⟶ A) (𝟙 T)).op φ.1 :=
  rfl

/-- The constant map with value `x` has the value `x` at `0`. -/
@[reassoc (attr := simp)]
theorem const_comp_evalZero : const F χ ≫ evalZero F χ = 𝟙 _ := by
  rw [← cancel_mono (fixedPoints G F).ι, evalZero, Category.assoc, Subfunctor.lift_ι, const,
    Subfunctor.lift_ι_assoc, Category.assoc, constMaps_comp_evalAt, Category.comp_id, Category.id_comp]

end Zero

/-! ### Functoriality -/

section Map

variable {G : C} [MonObj G] {F F' F'' : Cᵒᵖ ⥤ Type w} [PresheafAction G F] [PresheafAction G F'] [PresheafAction G F'']

section

variable {A : C} [MonObj A] (χ : G ⟶ A)

/-- The composite of an equivariant map `A × T → F` with an equivariant map `F → F'`. -/
def map (α : F ⟶ F') [IsEquivariant G α] : (equivariantMaps F χ).toFunctor ⟶ (equivariantMaps F' χ).toFunctor :=
  Subfunctor.lift ((equivariantMaps F χ).ι ≫ Functor.whiskerLeft (tensorLeft A).op α) <|
    (Subfunctor.le_def _ _).2 <| by
      rintro T _ ⟨φ, rfl⟩ T' g a t
      change F'.map _ (α.app _ φ.1) = g • F'.map _ (α.app _ φ.1)
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, φ.2 g a t, IsEquivariant.app_smul]

/-- The composite of a map `A × T → F` with `α` is the image under `α` of the section that defines it. -/
theorem map_app (α : F ⟶ F') [IsEquivariant G α] {T : C} (φ : (equivariantMaps F χ).toFunctor.obj (op T)) :
    ((map χ α).app (op T) φ).1 = α.app (op (A ⊗ T)) φ.1 :=
  rfl

/-- The identity of `F` induces the identity. -/
@[simp]
theorem map_id : map χ (𝟙 F) = 𝟙 _ :=
  rfl

/-- The map that a composite induces is the composite. -/
@[reassoc]
theorem map_comp (α : F ⟶ F') [IsEquivariant G α] (β : F' ⟶ F'') [IsEquivariant G β] :
    map χ (α ≫ β) = map χ α ≫ map χ β :=
  rfl

/-- An equivariant isomorphism `F ≅ F'` identifies the equivariant maps to `F` and to `F'`. -/
@[simps]
def mapIso (α : F ≅ F') [IsEquivariant G α.hom] :
    (equivariantMaps F χ).toFunctor ≅ (equivariantMaps F' χ).toFunctor where
  hom := map χ α.hom
  inv := map χ α.inv
  hom_inv_id := by simp only [← map_comp, α.hom_inv_id, map_id]
  inv_hom_id := by simp only [← map_comp, α.inv_hom_id, map_id]

/-- Evaluation at `1` is natural in `F`. -/
@[reassoc (attr := simp)]
theorem map_comp_evalOne (α : F ⟶ F') [IsEquivariant G α] : map χ α ≫ evalOne F' χ = evalOne F χ ≫ α := by
  ext T φ
  exact (NatTrans.naturality_apply α _ φ.1).symm

/-- The constant maps are natural in `F`. -/
@[reassoc (attr := simp)]
theorem const_comp_map (α : F ⟶ F') [IsEquivariant G α] :
    const F χ ≫ map χ α = fixedPoints.map G α ≫ const F' χ := by
  ext T x
  refine Subtype.ext ?_
  exact NatTrans.naturality_apply α (snd A T.unop).op x.1

end

/-- Evaluation at `0` is natural in `F`. -/
@[reassoc (attr := simp)]
theorem map_comp_evalZero [BraidedCategory C] {A : C} [CommRingObj A] (χ : G ⟶ A) (α : F ⟶ F') [IsEquivariant G α] :
    map χ α ≫ evalZero F' χ = evalZero F χ ≫ fixedPoints.map G α := by
  ext T φ
  refine Subtype.ext ?_
  exact (NatTrans.naturality_apply α (lift (toUnit T.unop ≫ ζ[A]) (𝟙 T.unop)).op φ.1).symm

end Map

end equivariantMaps

/-! ### The inverse action -/

section Inverse

variable [BraidedCategory C] (G : C) [GrpObj G] [IsCommMonObj G] (F : Cᵒᵖ ⥤ Type w) [PresheafAction G F]

/-- The inverse of an action of a commutative group object: a point `g` acts as `g⁻¹` does in the given action. -/
@[instance_reducible]
def inverse : PresheafAction G F :=
  compHom ι[G] F

/-- For the inverse action a point `g` acts as `g⁻¹` does in the given action. -/
theorem inverse_smul {T : C} (g : T ⟶ G) (x : F.obj (op T)) : (letI := inverse G F; g • x) = g⁻¹ • x :=
  rfl

/-- The inverse action has the same fixed points. -/
theorem fixedPoints_inverse : (letI := inverse G F; fixedPoints G F) = fixedPoints G F := by
  ext T x
  refine ⟨fun h T' t g ↦ ?_, fun h T' t g ↦ h t g⁻¹⟩
  have : g⁻¹⁻¹ • F.map t.op x = F.map t.op x := h t g⁻¹
  rwa [inv_inv] at this

/-- The equivariant maps for the inverse action are those for the inverse of `χ`. -/
theorem equivariantMaps_inverse {A : C} [MonObj A] (χ : G ⟶ A) :
    (letI := inverse G F; equivariantMaps F χ) = equivariantMaps F (ι[G] ≫ χ) := by
  ext T φ
  refine ⟨fun h T' g a t ↦ ?_, fun h T' g a t ↦ ?_⟩
  · have : F.map (lift ((g⁻¹ ≫ χ) * a) t).op φ = g⁻¹⁻¹ • F.map (lift a t).op φ := h g⁻¹ a t
    rwa [inv_inv, Hom.inv_def, Category.assoc] at this
  · have : F.map (lift ((g⁻¹ ≫ ι[G] ≫ χ) * a) t).op φ = g⁻¹ • F.map (lift a t).op φ := h g⁻¹ a t
    rwa [← Category.assoc, ← Hom.inv_def, inv_inv] at this

end Inverse

/-! ### Actions on sheaves -/

section Sheaf

variable {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type w}

/-- If `F` is a sheaf, then so is the functor `T ↦ F(A × T)` of maps `A × T → F`. -/
theorem isSheaf_tensorLeft_op_comp (hF : Presieve.IsSheaf J F) (A : C) :
    Presieve.IsSheaf J ((tensorLeft A).op ⋙ F) := by
  intro T R hR x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  have key {Z Z' : C} {f : Z ⟶ T} (hf : R f) (a : Z' ⟶ A) (h : Z' ⟶ Z) {g : Z' ⟶ T} (hg : R g) (e : h ≫ f = g) :
      F.map (lift a (𝟙 Z')).op (x g hg) = F.map (lift a h).op (x f hf) := by
    subst e
    rw [hx f h hf]
    exact (map_op_map_op F (A ◁ h) (lift a (𝟙 Z')) _).trans (by rw [lift_whiskerLeft, Category.id_comp])
  -- the pullback of the covering of `T` to `A × T`, and the values of the given maps on its members
  let y : Presieve.FamilyOfElements F (R.pullback (snd A T)).arrows :=
    fun Z g hg ↦ F.map (lift (g ≫ fst A T) (𝟙 Z)).op (x (g ≫ snd A T) hg)
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Z Z' g h hg
    refine (key hg _ h _ (Category.assoc _ _ _).symm).trans ?_
    rw [map_op_map_op, comp_lift, Category.comp_id, Category.assoc]
  obtain ⟨φ, hφ, hu⟩ := hF _ (J.pullback_stable (snd A T) hR) y hy
  refine ⟨φ, fun Z f hf ↦ ?_, fun φ' hφ' ↦ hu φ' fun Z g hg ↦ ?_⟩
  · have h : R (A ◁ f ≫ snd A T) := by
      rw [whiskerLeft_snd]
      exact R.downward_closed hf _
    refine (hφ (A ◁ f) h).trans ((key hf _ (snd A Z) h (whiskerLeft_snd _ _).symm).trans ?_)
    rw [whiskerLeft_fst, lift_fst_snd, op_id, Functor.map_id_apply]
  · change _ = F.map _ (x _ hg)
    rw [← hφ' _ hg]
    refine Eq.trans ?_ (map_op_map_op F (A ◁ (g ≫ snd A T)) _ φ').symm
    rw [lift_whiskerLeft, Category.id_comp, lift_comp_fst_snd]

variable {G : C} [MonObj G] [PresheafAction G F]

/-- **The fixed points of an action on a sheaf are a sheaf.** -/
theorem isSheaf_fixedPoints (hF : Presieve.IsSheaf J F) : Presieve.IsSheaf J (fixedPoints G F).toFunctor := by
  refine (Subfunctor.isSheaf_iff _ hF).2 fun U x hx T' t g ↦ ?_
  refine (hF _ (J.pullback_stable t hx)).isSeparatedFor.ext fun Z h hh ↦ ?_
  have := hh (𝟙 Z) (h ≫ g)
  rw [op_id, Functor.map_id_apply] at this
  rwa [PresheafAction.map_smul, map_op_map_op]

/-- **The equivariant maps from `A` to a sheaf are a sheaf.** In particular the attractor and the repeller of an action
of `𝔾ₘ` on a sheaf are sheaves. -/
theorem isSheaf_equivariantMaps (hF : Presieve.IsSheaf J F) {A : C} [MonObj A] (χ : G ⟶ A) :
    Presieve.IsSheaf J (equivariantMaps F χ).toFunctor := by
  refine (Subfunctor.isSheaf_iff _ (isSheaf_tensorLeft_op_comp hF A)).2 fun U φ hφ T' g a t ↦ ?_
  refine (hF _ (J.pullback_stable t hφ)).isSeparatedFor.ext fun Z h hh ↦ ?_
  have (a' : Z ⟶ A) : F.map (lift a' (𝟙 Z)).op (F.map (A ◁ (h ≫ t)).op φ) = F.map (lift a' (h ≫ t)).op φ := by
    rw [map_op_map_op, lift_whiskerLeft, Category.id_comp]
  have := (this _).symm.trans ((hh (h ≫ g) (h ≫ a) (𝟙 Z)).trans (congrArg _ (this _)))
  rw [PresheafAction.map_smul, map_op_map_op, map_op_map_op, comp_lift, comp_lift, comp_mul, ← Category.assoc]
  exact this

end Sheaf

end PresheafAction

end Functoriality
