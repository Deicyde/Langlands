/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.AttractorInverse
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Functoriality.Geometry.AttractorAffineAction
import Functoriality.Geometry.AttractorSeparated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability

/-!
# Attractors and stable open subschemes

Let `i : U ⟶ X` be an equivariant open immersion of schemes over `S` with an action of `𝔾ₘ`. This file shows that the
fixed points, the attractor and the repeller of `U` are the parts of those of `X` over the open subscheme `U⁰` of `X⁰`:

* `U⁰ = X⁰ ×_X U`,
* `U⁺ = X⁺ ×_{X⁰} U⁰`, for the map `q⁺ : X⁺ ⟶ X⁰`,
* `U⁻ = X⁻ ×_{X⁰} U⁰`, for the map `q⁻ : X⁻ ⟶ X⁰`.

So an equivariant map `φ : 𝔸¹ × T ⟶ X` factors through `U` as soon as `φ(0, t)` lies in `U` for all `t`. It follows
that many questions on `X⁰`, `X⁺`, `X⁻` and the maps between them can be answered on a cover of `X` by stable open
subschemes.

The action on `X` is called *Zariski-locally linearizable* if `X` has a cover by affine open subschemes that are stable
under `𝔾ₘ` (`IsZariskiLocallyLinearizable`). This holds if `X` is affine, or if `X` has a cover by stable open
subschemes that are affine over `S`. For separated `S` the second condition is equivalent, because every morphism from
an affine scheme to `S` is then affine. The condition is inherited by the inverse action and by closed subschemes that
are stable under `𝔾ₘ`. For such an action the results on affine schemes in
`Functoriality.Geometry.AttractorAffineAction` show:

* the three functors are representable, so the schemes `X⁰`, `X⁺` and `X⁻` exist;
* the map `j : X⁰ ⟶ X⁺ ×_X X⁻` is an open immersion;
* `X⁰` is a closed subscheme of `X`, and the maps `q⁺ : X⁺ ⟶ X⁰` and `q⁻ : X⁻ ⟶ X⁰` are affine;
* the maps `p⁺ : X⁺ ⟶ X` and `p⁻ : X⁻ ⟶ X` are locally of finite type, and so are `q⁺` and `q⁻` if `X` is locally of
  finite type over `S`;
* `p⁺` and `p⁻` are quasi-compact, if `X` is quasi-compact and quasi-separated over `S`.

Hyperbolic localization uses these properties. The direct image with compact support along `q⁺` and the exceptional
inverse image along `p⁻` need separated morphisms of finite type, and the natural transformation between the two
functors of hyperbolic localization is constructed from `j`. For separated `X` the maps `p⁺` and `p⁻` are monomorphisms
(`Functoriality.Geometry.AttractorSeparated`) and hence separated.

Richarz treats more general actions, for which a cover as above exists only locally in the étale topology. This file
does not contain that case.

*Proof of the formulas for `U⁺` and `U⁻`.* Let `V ⊆ 𝔸¹ × T` be the preimage of `U` under an equivariant map `φ`. It is
open and stable under `𝔾ₘ`. If it contains the point `(0, t)`, then it contains all points over `t`, see
`affineLine.mem_of_zero_mem`.

*Proof of representability.* The functors `X⁰`, `X⁺` and `X⁻` are sheaves for the Zariski topology
(`PresheafAction.isSheaf_fixedPoints`, `PresheafAction.isSheaf_equivariantMaps`). For the stable affine open subschemes
`U` of `X` the functors `U⁰`, `U⁺` and `U⁻` are representable open subfunctors, and they cover `X⁰`, `X⁺` and `X⁻`.

## Main results

* `attractor.exists_comp_eq_of_zero`, `repeller.exists_comp_eq_of_zero`: a point of `X⁺` or `X⁻` comes from `U` if its
  value at `0` does.
* `HyperbolicDiagram.isPullback_mapFixed`, `isPullback_mapAttr`, `isPullback_mapRep`: the three cartesian squares.
* `HyperbolicDiagram.isOpenImmersion_mapFixed`, `isOpenImmersion_mapAttr`, `isOpenImmersion_mapRep`: the morphisms from
  `U⁰`, `U⁺` and `U⁻` to `X⁰`, `X⁺` and `X⁻` are open immersions.
* `isZariskiLocallyLinearizable_iff`: the condition in terms of equivariant open immersions from affine schemes.
* `IsZariskiLocallyLinearizable.of_isAffineHom`, `IsZariskiLocallyLinearizable.of_forall_exists_isOpenImmersion`: the
  condition is inherited along equivariant affine morphisms, and it can be checked on a cover.
* `IsZariskiLocallyLinearizable.isRepresentable_fixedPoints`, `isRepresentable_attractor`, `isRepresentable_repeller`,
  `nonempty_hyperbolicDiagram`: the schemes `X⁰`, `X⁺` and `X⁻` exist for a Zariski-locally linearizable action.
* `IsZariskiLocallyLinearizable.isOpenImmersion_toPullback`, `isClosedImmersion_incl`, `isAffineHom_qPlus`,
  `isAffineHom_qMinus`, `locallyOfFiniteType_pPlus`, `quasiCompact_pPlus` and so on: the properties of the diagram.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

universe u

namespace Functoriality

open PresheafAction

variable {S : Scheme.{u}} {X U T : Over S}

/-- A cartesian square of schemes over `S` is a cartesian square of schemes. -/
private theorem isPullback_left {A B C D : Over S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}
    (sq : IsPullback f g h k) : IsPullback f.left g.left h.left k.left :=
  sq.map (Over.forget S)

/-! ### Points of a stable open subscheme -/

section Points

/-- A morphism whose values lie in the image of an open immersion factors through it. -/
private theorem exists_comp_eq (i : U ⟶ X) [IsOpenImmersion i.left] (x : T ⟶ X)
    (h : ∀ t, x.left t ∈ Set.range i.left) : ∃ y, y ≫ i = x :=
  ⟨_, overHomEquivOfIsOpenImmersion_symm_comp i ⟨x, Set.range_subset_iff.2 h⟩⟩

variable [ModObj (Gm S).X X] [ModObj (Gm S).X U] (i : U ⟶ X) [IsModHom (Gm S).X i]

/-- Let `i : U ⟶ X` be an equivariant monomorphism. A point of `U` is a fixed point if its image in `X` is one. -/
private theorem comp_mem_fixedPoints_iff [Mono i] {x : T ⟶ U} :
    x ≫ i ∈ (fixedPoints (Gm S).X (yoneda.obj X)).obj (op T) ↔
      x ∈ (fixedPoints (Gm S).X (yoneda.obj U)).obj (op T) := by
  refine forall_congr' fun T' ↦ forall_congr' fun t ↦ forall_congr' fun g ↦ ?_
  change g • (t ≫ x ≫ i) = t ≫ x ≫ i ↔ g • (t ≫ x) = t ≫ x
  rw [← Category.assoc, ← IsModHom.map_smul, cancel_mono]

/-- Let `i : U ⟶ X` be an equivariant monomorphism. A map from `𝔸¹ × T` to `U` is equivariant if the composite with `i`
is so. -/
private theorem comp_mem_equivariantMaps_iff [Mono i] {χ : (Gm S).X ⟶ affineLine S} {φ : affineLine S ⊗ T ⟶ U} :
    φ ≫ i ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T) ↔
      φ ∈ (equivariantMaps (yoneda.obj U) χ).obj (op T) := by
  refine forall_congr' fun T' ↦ forall_congr' fun g ↦ forall_congr' fun a ↦ forall_congr' fun t ↦ ?_
  change lift ((g ≫ χ) * a) t ≫ φ ≫ i = g • (lift a t ≫ φ ≫ i) ↔ lift ((g ≫ χ) * a) t ≫ φ = g • (lift a t ≫ φ)
  rw [← Category.assoc, ← Category.assoc, ← IsModHom.map_smul, cancel_mono]

variable [IsOpenImmersion i.left]

/-- The image of an equivariant open immersion is stable under `𝔾ₘ`. -/
private theorem smul_mem_range (g : T ⟶ (Gm S).X) (x : T ⟶ X) {t : T.left} (h : x.left t ∈ Set.range i.left) :
    (g • x).left t ∈ Set.range i.left := by
  -- the point `x` factors through `U` on the open subscheme `V` of `T` where its values lie in `U`
  let V : T.left.Opens := x.left ⁻¹ᵁ i.left.opensRange
  let v : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι
  obtain ⟨y, hy⟩ := exists_comp_eq i (v ≫ x) fun t ↦ t.2
  have : v ≫ (g • x) = ((v ≫ g) • y) ≫ i := by rw [ModObj.comp_smul, IsModHom.map_smul, hy]
  exact ⟨((v ≫ g) • y).left ⟨t, h⟩, congr(($this).left ⟨t, h⟩).symm⟩

/-- An equivariant map `φ : 𝔸¹ × T ⟶ X` factors through a stable open subscheme `U` if its value at `0` does. Here
`𝔾ₘ` acts on the affine line through an automorphism `e`. -/
private theorem exists_comp_eq_of_zero {χ : (Gm S).X ⟶ affineLine S} (e : (Gm S).X ⟶ (Gm S).X) [IsIso e]
    (hχ : e ≫ gmInclusion S = χ) {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T))
    {y : T ⟶ U} (hy : y ≫ i = lift 0 (𝟙 T) ≫ φ) :
    ∃ ψ ∈ (equivariantMaps (yoneda.obj U) χ).obj (op T), ψ ≫ i = φ := by
  have : Mono i := Over.mono_of_mono_left _
  suffices ∃ ψ : affineLine S ⊗ T ⟶ U, ψ ≫ i = φ by
    obtain ⟨ψ, rfl⟩ := this
    exact ⟨ψ, (comp_mem_equivariantMaps_iff i).1 hφ, rfl⟩
  refine exists_comp_eq i φ fun p ↦ affineLine.mem_of_zero_mem (V := φ.left ⁻¹ᵁ i.left.opensRange)
    (fun P g g' t o h ↦ ?_) ?_
  · -- the values of `φ` on `𝔾ₘ × T` differ by the action
    have key (g : P ⟶ (Gm S).X) : lift (g ≫ gmInclusion S) t ≫ φ = (g ≫ inv e) • (t ≫ lift 1 (𝟙 T) ≫ φ) := by
      rw [show g ≫ gmInclusion S = (g ≫ inv e) ≫ χ by rw [← hχ, Category.assoc, IsIso.inv_hom_id_assoc]]
      exact equivariantMaps.map_lift_comp (yoneda.obj X) χ ⟨φ, hφ⟩ (g ≫ inv e) t
    change (lift (g' ≫ gmInclusion S) t ≫ φ).left o ∈ Set.range i.left
    change (lift (g ≫ gmInclusion S) t ≫ φ).left o ∈ Set.range i.left at h
    rw [key] at h ⊢
    rw [← inv_mul_cancel_right (g' ≫ inv e) (g ≫ inv e), mul_smul]
    exact smul_mem_range i _ _ h
  · change (lift 0 (𝟙 T) ≫ φ).left _ ∈ Set.range i.left
    rw [← hy]
    exact ⟨_, rfl⟩

/-- **The attractor of a stable open subscheme.** Let `i : U ⟶ X` be an equivariant open immersion. A point `φ` of the
attractor of `X` comes from the attractor of `U` if its value at `0` lies in `U`. -/
theorem attractor.exists_comp_eq_of_zero {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (attractor (yoneda.obj X)).obj (op T))
    {y : T ⟶ U} (hy : y ≫ i = lift 0 (𝟙 T) ≫ φ) : ∃ ψ ∈ (attractor (yoneda.obj U)).obj (op T), ψ ≫ i = φ :=
  Functoriality.exists_comp_eq_of_zero i (𝟙 _) (Category.id_comp _) hφ hy

/-- **The repeller of a stable open subscheme.** Let `i : U ⟶ X` be an equivariant open immersion. A point `φ` of the
repeller of `X` comes from the repeller of `U` if its value at `0` lies in `U`. -/
theorem repeller.exists_comp_eq_of_zero {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (repeller (yoneda.obj X)).obj (op T))
    {y : T ⟶ U} (hy : y ≫ i = lift 0 (𝟙 T) ≫ φ) : ∃ ψ ∈ (repeller (yoneda.obj U)).obj (op T), ψ ≫ i = φ :=
  Functoriality.exists_comp_eq_of_zero i ι[(Gm S).X] rfl hφ hy

end Points

/-! ### The diagram of a stable open subscheme -/

namespace HyperbolicDiagram

section Open

variable [ModObj (Gm S).X X] [ModObj (Gm S).X U] (E : HyperbolicDiagram U) (D : HyperbolicDiagram X) (i : U ⟶ X)
  [IsModHom (Gm S).X i]

/-- For an equivariant monomorphism `U ⟶ X` the morphism `U⁰ ⟶ X⁰` is a monomorphism. -/
instance mono_mapFixed [Mono i] : Mono (E.mapFixed D i) :=
  have : Mono (E.mapFixed D i ≫ D.incl) := E.mapFixed_incl D i ▸ mono_comp _ _
  mono_of_mono _ D.incl

/-- **The fixed points of a subscheme**: `U⁰ = X⁰ ×_X U` for an equivariant monomorphism `i : U ⟶ X`. -/
theorem isPullback_mapFixed [Mono i] : IsPullback (E.mapFixed D i) E.incl D.incl i := by
  have key (s : PullbackCone D.incl i) : ∃ y, y ≫ E.incl = s.snd :=
    E.exists_comp_incl_eq_iff.2 <| (comp_mem_fixedPoints_iff i).1 <|
      s.condition ▸ D.exists_comp_incl_eq_iff.1 ⟨s.fst, rfl⟩
  refine ⟨⟨E.mapFixed_incl D i⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (key s).choose) (fun s ↦ ?_)
    (fun s ↦ (key s).choose_spec) fun s m _ h ↦ ?_⟩⟩
  · rw [← cancel_mono D.incl, Category.assoc, mapFixed_incl, reassoc_of% (key s).choose_spec, s.condition]
  · rw [← cancel_mono E.incl, h, (key s).choose_spec]

variable [IsOpenImmersion i.left]

/-- The common argument for the attractor and the repeller of a stable open subscheme. Here `A` and `B` represent the
equivariant maps from the affine line to `X` and to `U`, for the action of `𝔾ₘ` on the affine line through an
automorphism `e`. -/
private theorem isPullback_map {χ : (Gm S).X ⟶ affineLine S} (e : (Gm S).X ⟶ (Gm S).X) [IsIso e]
    (hχ : e ≫ gmInclusion S = χ) {A B : Over S} (rA : (equivariantMaps (yoneda.obj X) χ).toFunctor.RepresentableBy A)
    (rB : (equivariantMaps (yoneda.obj U) χ).toFunctor.RepresentableBy B) :
    IsPullback (rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i)))
      (rB.homOfNatTrans E.fixedRepr (equivariantMaps.evalZero (yoneda.obj U) χ))
      (rA.homOfNatTrans D.fixedRepr (equivariantMaps.evalZero (yoneda.obj X) χ)) (E.mapFixed D i) := by
  have : Mono i := Over.mono_of_mono_left _
  -- the equivariant map to `X` of a point of `B`, and the value at `0` of a point of `A`
  have hmap {Z : Over S} (b : Z ⟶ B) :
      (rA.homEquiv (b ≫ rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i)))).1 = (rB.homEquiv b).1 ≫ i := by
    rw [Functor.RepresentableBy.homEquiv_comp_homOfNatTrans]
    rfl
  have hzero {Z : Over S} (a : Z ⟶ A) :
      (a ≫ rA.homOfNatTrans D.fixedRepr (equivariantMaps.evalZero (yoneda.obj X) χ)) ≫ D.incl =
        lift 0 (𝟙 Z) ≫ (rA.homEquiv a).1 := by
    rw [comp_incl, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans]
    rfl
  have : Mono (rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i))) :=
    ⟨fun b b' h ↦ rB.homEquiv.injective <| Subtype.ext <| by rw [← cancel_mono i, ← hmap, ← hmap, h]⟩
  have key (s : PullbackCone (rA.homOfNatTrans D.fixedRepr (equivariantMaps.evalZero (yoneda.obj X) χ))
      (E.mapFixed D i)) : ∃ b, b ≫ rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i)) = s.fst := by
    obtain ⟨ψ, hψ, h⟩ := exists_comp_eq_of_zero i e hχ (rA.homEquiv s.fst).2 (y := s.snd ≫ E.incl) (by
      rw [← hzero, s.condition, Category.assoc, Category.assoc, mapFixed_incl])
    exact ⟨rB.homEquiv.symm ⟨ψ, hψ⟩, rA.homEquiv.injective <| Subtype.ext <| by rw [hmap, Equiv.apply_symm_apply, h]⟩
  have w : rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i)) ≫
      rA.homOfNatTrans D.fixedRepr (equivariantMaps.evalZero (yoneda.obj X) χ) =
        rB.homOfNatTrans E.fixedRepr (equivariantMaps.evalZero (yoneda.obj U) χ) ≫ E.mapFixed D i := by
    rw [mapFixed, ← Functor.RepresentableBy.homOfNatTrans_comp, ← Functor.RepresentableBy.homOfNatTrans_comp,
      equivariantMaps.map_comp_evalZero]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (key s).choose) (fun s ↦ (key s).choose_spec) (fun s ↦ ?_)
    fun s m h _ ↦ ?_⟩⟩
  · rw [← cancel_mono (E.mapFixed D i), Category.assoc, ← w, reassoc_of% (key s).choose_spec, s.condition]
  · rw [← cancel_mono (rB.homOfNatTrans rA (equivariantMaps.map χ (yoneda.map i))), h, (key s).choose_spec]

/-- **The attractor of a stable open subscheme**: `U⁺ = X⁺ ×_{X⁰} U⁰` for an equivariant open immersion
`i : U ⟶ X`. -/
theorem isPullback_mapAttr : IsPullback (E.mapAttr D i) E.qPlus D.qPlus (E.mapFixed D i) :=
  isPullback_map E D i (𝟙 _) (Category.id_comp _) D.attrRepr E.attrRepr

/-- **The repeller of a stable open subscheme**: `U⁻ = X⁻ ×_{X⁰} U⁰` for an equivariant open immersion
`i : U ⟶ X`. -/
theorem isPullback_mapRep : IsPullback (E.mapRep D i) E.qMinus D.qMinus (E.mapFixed D i) :=
  isPullback_map E D i ι[(Gm S).X] rfl D.repRepr E.repRepr

/-- For an equivariant open immersion `U ⟶ X` the morphism `U⁰ ⟶ X⁰` is an open immersion. -/
instance isOpenImmersion_mapFixed : IsOpenImmersion (E.mapFixed D i).left :=
  have : Mono i := Over.mono_of_mono_left _
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_left (E.isPullback_mapFixed D i)).flip ‹_›

/-- For an equivariant open immersion `U ⟶ X` the morphism `U⁺ ⟶ X⁺` is an open immersion. -/
instance isOpenImmersion_mapAttr : IsOpenImmersion (E.mapAttr D i).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_left (E.isPullback_mapAttr D i)).flip
    (E.isOpenImmersion_mapFixed D i)

/-- For an equivariant open immersion `U ⟶ X` the morphism `U⁻ ⟶ X⁻` is an open immersion. -/
instance isOpenImmersion_mapRep : IsOpenImmersion (E.mapRep D i).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_left (E.isPullback_mapRep D i)).flip
    (E.isOpenImmersion_mapFixed D i)

/-- The restriction of `j : X⁰ ⟶ X⁺ ×_X X⁻` to the open subscheme `U⁰` of `X⁰` is an open immersion, if the
corresponding map of `U` is an isomorphism. -/
private theorem isOpenImmersion_mapFixed_toPullback [IsIso E.toPullback] :
    IsOpenImmersion ((E.mapFixed D i).left ≫ D.toPullback.left) := by
  have : Mono i := Over.mono_of_mono_left _
  have : Mono i.left := inferInstance
  let sqD := isPullback_left (IsPullback.of_hasPullback D.pPlus D.pMinus)
  let sqE := isPullback_left (IsPullback.of_hasPullback E.pPlus E.pMinus)
  let m := pullback.map E.pPlus E.pMinus D.pPlus D.pMinus (E.mapAttr D i) (E.mapRep D i) i
    (E.mapAttr_pPlus D i).symm (E.mapRep_pMinus D i).symm
  let m' := pullback.map E.pPlus.left E.pMinus.left D.pPlus.left D.pMinus.left (E.mapAttr D i).left (E.mapRep D i).left
    i.left congr(($(E.mapAttr_pPlus D i)).left).symm congr(($(E.mapRep_pMinus D i)).left).symm
  have h1 : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ E.mapAttr D i := pullback.lift_fst _ _ _
  have h2 : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ E.mapRep D i := pullback.lift_snd _ _ _
  have h1' : m' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (E.mapAttr D i).left := pullback.lift_fst _ _ _
  have h2' : m' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (E.mapRep D i).left := pullback.lift_snd _ _ _
  have hm : m.left ≫ sqD.isoPullback.hom = sqE.isoPullback.hom ≫ m' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, sqD.isoPullback_hom_fst, h1', sqE.isoPullback_hom_fst_assoc]
      exact congr(($h1).left)
    · rw [Category.assoc, Category.assoc, sqD.isoPullback_hom_snd, h2', sqE.isoPullback_hom_snd_assoc]
      exact congr(($h2).left)
  have : IsOpenImmersion m.left :=
    (MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion m.left sqD.isoPullback.hom).1 (hm ▸ inferInstance)
  rw [← Over.comp_left, ← E.toPullback_map D i, Over.comp_left]
  infer_instance

/-- A point of `X⁰` lies in `U⁰` if its image in `X` lies in `U`. -/
private theorem mem_range_mapFixed {p : D.fixed.left} (hp : D.incl.left p ∈ Set.range i.left) :
    p ∈ Set.range (E.mapFixed D i).left := by
  have : Mono i := Over.mono_of_mono_left _
  exact (Scheme.preimage_opensRange_of_isPullback (isPullback_left (E.isPullback_mapFixed D i)).flip).le hp

/-- A point of `X⁺` lies in `U⁺` if its value at `0` lies in `U`. -/
private theorem mem_range_mapAttr {y : D.attr.left} (hy : D.incl.left (D.qPlus.left y) ∈ Set.range i.left) :
    y ∈ Set.range (E.mapAttr D i).left :=
  (Scheme.preimage_opensRange_of_isPullback (isPullback_left (E.isPullback_mapAttr D i)).flip).le
    (E.mem_range_mapFixed D i hy)

end Open

end HyperbolicDiagram

/-! ### Zariski-locally linearizable actions -/

/-- **Zariski-locally linearizable actions.** The action of `𝔾ₘ` on a scheme `X` over `S` is Zariski-locally
linearizable if every point of `X` has an affine open neighbourhood `U` that is stable under `𝔾ₘ`: for all points `λ` of
`𝔾ₘ` and `y` of `X` over `T` and all `t` in `T`, if `y(t)` lies in `U` then so does `λ(t) · y(t)`. -/
class IsZariskiLocallyLinearizable (X : Over S) [ModObj (Gm S).X X] : Prop where
  /-- Every point of `X` has an affine open neighbourhood that is stable under `𝔾ₘ`. -/
  exists_isAffineOpen (x : X.left) : ∃ U : X.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
    ∀ ⦃T : Over S⦄ (g : T ⟶ (Gm S).X) (y : T ⟶ X) (t : T.left), y.left t ∈ U → (g • y).left t ∈ U

variable (X) [ModObj (Gm S).X X]

/-- An action is Zariski-locally linearizable if and only if `X` is covered by the images of equivariant open immersions
from affine schemes with an action of `𝔾ₘ`. -/
theorem isZariskiLocallyLinearizable_iff : IsZariskiLocallyLinearizable X ↔
    ∀ x : X.left, ∃ (U : Over S) (_ : ModObj (Gm S).X U) (i : U ⟶ X),
      IsModHom (Gm S).X i ∧ IsOpenImmersion i.left ∧ IsAffine U.left ∧ x ∈ Set.range i.left := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨V, hx, hV, hs⟩ := h.exists_isAffineOpen x
    let U : Over S := Over.mk (V.ι ≫ X.hom)
    let i : U ⟶ X := Over.homMk V.ι
    have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion V.ι)
    have : Mono i := Over.mono_of_mono_left _
    obtain ⟨v, hv⟩ := exists_comp_eq i ((Gm S).X ◁ i ≫ γ[(Gm S).X, X]) fun t ↦ by
      have : (Gm S).X ◁ i ≫ γ[(Gm S).X, X] = fst (Gm S).X U • (snd (Gm S).X U ≫ i) := by
        rw [Hom.smul_def, show (Gm S).X ◁ i = lift (fst (Gm S).X U) (snd (Gm S).X U ≫ i) by ext <;> simp]
      rw [this]
      exact ⟨⟨_, hs (fst _ U) (snd _ U ≫ i) t ((snd (Gm S).X U).left t).2⟩, rfl⟩
    exact ⟨U, TauCeti.CategoryTheory.ModObj.ofMono (M := (Gm S).X) i v hv, i,
      TauCeti.CategoryTheory.ModObj.isModHom_ofMono (M := (Gm S).X) i v hv, inferInstance, hV, ⟨x, hx⟩, rfl⟩
  · obtain ⟨U, _, i, _, _, _, hx⟩ := h x
    exact ⟨i.left.opensRange, hx, isAffineOpen_opensRange i.left, fun T g y t ↦ smul_mem_range i g y⟩

namespace IsZariskiLocallyLinearizable

variable {X}

/-- An action on an affine scheme is Zariski-locally linearizable. -/
instance [IsAffine X.left] : IsZariskiLocallyLinearizable X where
  exists_isAffineOpen _ := ⟨⊤, trivial, isAffineOpen_top _, fun _ _ _ _ _ ↦ trivial⟩

/-- An action on a scheme that is affine over the base `S` is Zariski-locally linearizable. -/
instance [IsAffineHom X.hom] : IsZariskiLocallyLinearizable X where
  exists_isAffineOpen x := by
    obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := X.hom x) (U := ⊤) trivial
    refine ⟨X.hom ⁻¹ᵁ V, hx, hV.preimage X.hom, fun T g y t h ↦ ?_⟩
    have key (y : T ⟶ X) : X.hom (y.left t) = T.hom t := by
      rw [← Scheme.Hom.comp_apply, Over.w]
    change X.hom ((g • y).left t) ∈ V
    rwa [key, ← key y]

/-- If the action on `X` is Zariski-locally linearizable, then so is the inverse action. -/
instance [IsZariskiLocallyLinearizable X] : IsZariskiLocallyLinearizable (inverseSpace X) where
  exists_isAffineOpen x := by
    obtain ⟨V, hx, hV, hs⟩ := exists_isAffineOpen (X := X) x
    refine ⟨V, hx, hV, fun T g y t h ↦ ?_⟩
    rw [inverseSpace_smul]
    exact hs g⁻¹ y t h

/-- Let `f : Y ⟶ X` be an equivariant morphism that is affine, for instance a closed immersion. If the action on `X` is
Zariski-locally linearizable, then so is the action on `Y`. -/
theorem of_isAffineHom {Y : Over S} [ModObj (Gm S).X Y] (f : Y ⟶ X) [IsModHom (Gm S).X f] [IsAffineHom f.left]
    [IsZariskiLocallyLinearizable X] : IsZariskiLocallyLinearizable Y where
  exists_isAffineOpen y := by
    obtain ⟨V, hy, hV, hs⟩ := exists_isAffineOpen (f.left y)
    refine ⟨f.left ⁻¹ᵁ V, hy, hV.preimage f.left, fun T g y t h ↦ ?_⟩
    change ((g • y) ≫ f).left t ∈ V
    rw [IsModHom.map_smul]
    exact hs g (y ≫ f) t h

/-- The action on `X` is Zariski-locally linearizable, if `X` is covered by the images of equivariant open immersions
from schemes with this property. For instance these schemes can be affine over `S`. -/
theorem of_forall_exists_isOpenImmersion (h : ∀ x : X.left, ∃ (U : Over S) (_ : ModObj (Gm S).X U) (i : U ⟶ X),
    IsModHom (Gm S).X i ∧ IsOpenImmersion i.left ∧ IsZariskiLocallyLinearizable U ∧ x ∈ Set.range i.left) :
    IsZariskiLocallyLinearizable X := by
  refine (isZariskiLocallyLinearizable_iff X).2 fun x ↦ ?_
  obtain ⟨U, _, i, _, _, _, u, rfl⟩ := h x
  obtain ⟨V, _, j, _, _, _, v, rfl⟩ := (isZariskiLocallyLinearizable_iff U).1 ‹_› u
  exact ⟨V, _, j ≫ i, inferInstance, inferInstanceAs (IsOpenImmersion (j.left ≫ i.left)), inferInstance, v, rfl⟩

/-! #### Representability -/

section Representable

omit [ModObj (Gm S).X X] in
/-- Let `P` be a Zariski sheaf on the schemes over `S` with a map `v` to a scheme `X`. If `X` is covered by open subsets
`O` such that a scheme `A` represents the part of `P` over `O`, then `P` is representable. -/
private theorem isRepresentable_of_cover {P : (Over S)ᵒᵖ ⥤ Type u}
    (hP : Presieve.IsSheaf (Scheme.zariskiTopology.over S) P) (v : P ⟶ yoneda.obj X)
    (h : ∀ x : X.left, ∃ (O : X.left.Opens) (A : Over S) (ξ : P.obj (op A)), x ∈ O ∧
      (∀ ⦃T : Over S⦄ (a b : T ⟶ A), P.map a.op ξ = P.map b.op ξ → a = b) ∧
      ∀ ⦃T : Over S⦄ (φ : P.obj (op T)), (∃ b : T ⟶ A, P.map b.op ξ = φ) ↔ ∀ t, (v.app (op T) φ).left t ∈ O) :
    P.IsRepresentable := by
  choose O A ξ hx hinj hO using h
  have hv {T W : Over S} (a : W ⟶ T) (φ : P.obj (op T)) (w : W.left) :
      (v.app (op W) (P.map a.op φ)).left w = (v.app (op T) φ).left (a.left w) :=
    congr(($(NatTrans.naturality_apply v a.op φ)).left w)
  refine Scheme.LocalRepresentability.isRepresentable_of_isSheaf_over P ((isSheaf_iff_isSheaf_of_type _ _).2 hP) A ξ
    (fun x ↦ @hinj x) (fun x T φ ↦ ⟨(v.app (op T) φ).left ⁻¹ᵁ O x, fun W a ↦ ?_⟩) fun T φ t ↦ ?_
  · simp_rw [eq_comm (a := P.map a.op φ), hO, hv, Set.range_subset_iff]
    rfl
  · let V : T.left.Opens := (v.app (op T) φ).left ⁻¹ᵁ O ((v.app (op T) φ).left t)
    let j : Over.mk (V.ι ≫ T.hom) ⟶ T := Over.homMk V.ι
    obtain ⟨b, hb⟩ := (hO ((v.app (op T) φ).left t) (P.map j.op φ)).2 fun w ↦ (hv j φ w).symm ▸ w.2
    exact ⟨_, _, j, b, ⟨⟨t, hx _⟩, rfl⟩, hb.symm⟩

omit [ModObj (Gm S).X X] in
variable (X) in
/-- The functor of points of a scheme over `S` is a sheaf for the Zariski topology. -/
private theorem isSheaf_yoneda : Presieve.IsSheaf (Scheme.zariskiTopology.over S) (yoneda.obj X) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

variable [IsZariskiLocallyLinearizable X]

/-- The equivariant maps from the affine line to `X` are representable, if they are for affine schemes instead of `X`.
Here `𝔾ₘ` acts on the affine line through an automorphism `e`. -/
private theorem isRepresentable_equivariantMaps {χ : (Gm S).X ⟶ affineLine S} (e : (Gm S).X ⟶ (Gm S).X) [IsIso e]
    (hχ : e ≫ gmInclusion S = χ) (h : ∀ (U : Over S) [ModObj (Gm S).X U] [IsAffine U.left],
      (equivariantMaps (yoneda.obj U) χ).toFunctor.IsRepresentable) :
    (equivariantMaps (yoneda.obj X) χ).toFunctor.IsRepresentable := by
  refine isRepresentable_of_cover (isSheaf_equivariantMaps (isSheaf_yoneda X) χ)
    (equivariantMaps.evalZero (yoneda.obj X) χ ≫ (fixedPoints (Gm S).X (yoneda.obj X)).ι) fun x ↦ ?_
  obtain ⟨U, _, i, _, _, _, hx⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› x
  have : Mono i := Over.mono_of_mono_left _
  obtain ⟨A, ⟨r⟩⟩ := h U
  -- the universal equivariant map to `U`, as a map to `X`
  let ξ := (equivariantMaps.map χ (yoneda.map i)).app (op A) (r.homEquiv (𝟙 A))
  have hξ {T : Over S} (a : T ⟶ A) :
      ((equivariantMaps (yoneda.obj X) χ).toFunctor.map a.op ξ).1 = (r.homEquiv a).1 ≫ i := by
    rw [r.homEquiv_eq a]
    exact (Category.assoc (affineLine S ◁ a) (r.homEquiv (𝟙 A)).1 i).symm
  refine ⟨i.left.opensRange, A, ξ, hx, fun T a b hab ↦ r.homEquiv.injective <| Subtype.ext ?_,
    fun T φ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rw [← cancel_mono i, ← hξ, ← hξ, hab]
  · rintro ⟨b, rfl⟩ t
    refine ⟨(lift 0 (𝟙 T) ≫ (r.homEquiv b).1).left t, ?_⟩
    change _ = (lift 0 (𝟙 T) ≫ ((equivariantMaps (yoneda.obj X) χ).toFunctor.map b.op ξ).1).left t
    rw [hξ, ← Category.assoc]
    rfl
  · obtain ⟨y, hy⟩ := exists_comp_eq i (lift 0 (𝟙 T) ≫ φ.1) h
    obtain ⟨ψ, hψ, hψi⟩ := exists_comp_eq_of_zero i e hχ φ.2 hy
    exact ⟨r.homEquiv.symm ⟨ψ, hψ⟩, Subtype.ext <| by rw [hξ, Equiv.apply_symm_apply, hψi]⟩

variable (X)

/-- **The functor of fixed points of a Zariski-locally linearizable action is representable.** -/
theorem isRepresentable_fixedPoints : (fixedPoints (Gm S).X (yoneda.obj X)).toFunctor.IsRepresentable := by
  refine isRepresentable_of_cover (isSheaf_fixedPoints (isSheaf_yoneda X)) (fixedPoints (Gm S).X (yoneda.obj X)).ι
    fun x ↦ ?_
  obtain ⟨U, _, i, _, _, _, hx⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› x
  have : Mono i := Over.mono_of_mono_left _
  let E := affineDiagram U
  refine ⟨i.left.opensRange, E.fixed, ⟨E.incl ≫ i, (comp_mem_fixedPoints_iff i).2 (E.exists_comp_incl_eq_iff.1
    ⟨𝟙 _, Category.id_comp _⟩)⟩, hx, fun T a b h ↦ ?_, fun T φ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · have : a ≫ E.incl ≫ i = b ≫ E.incl ≫ i := congrArg Subtype.val h
    rwa [← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono] at this
  · rintro ⟨b, rfl⟩ t
    exact ⟨(b ≫ E.incl).left t, rfl⟩
  · obtain ⟨y, hy⟩ := exists_comp_eq i φ.1 h
    obtain ⟨b, hb⟩ := E.exists_comp_incl_eq_iff.2 ((comp_mem_fixedPoints_iff i).1 (hy ▸ φ.2))
    exact ⟨b, Subtype.ext <| (Category.assoc _ _ _).symm.trans (by rw [hb, hy])⟩

/-- **The attractor of a Zariski-locally linearizable action is representable.** -/
theorem isRepresentable_attractor : (attractor (yoneda.obj X)).toFunctor.IsRepresentable :=
  isRepresentable_equivariantMaps (𝟙 _) (Category.id_comp _) fun _ ↦ Functoriality.isRepresentable_attractor

/-- **The repeller of a Zariski-locally linearizable action is representable.** -/
theorem isRepresentable_repeller : (repeller (yoneda.obj X)).toFunctor.IsRepresentable :=
  isRepresentable_equivariantMaps ι[(Gm S).X] rfl fun _ ↦ Functoriality.isRepresentable_repeller

/-- **The schemes `X⁰`, `X⁺` and `X⁻` exist for every Zariski-locally linearizable action.** -/
instance nonempty_hyperbolicDiagram : Nonempty (HyperbolicDiagram X) := by
  obtain ⟨_, ⟨r⟩⟩ := isRepresentable_fixedPoints X
  obtain ⟨_, ⟨r'⟩⟩ := isRepresentable_attractor X
  obtain ⟨_, ⟨r''⟩⟩ := isRepresentable_repeller X
  exact ⟨⟨_, _, _, r, r', r''⟩⟩

end Representable

/-! #### Properties of the diagram -/

section Diagram

variable [IsZariskiLocallyLinearizable X] (D : HyperbolicDiagram X)

/-- **For a Zariski-locally linearizable action the map `j : X⁰ ⟶ X⁺ ×_X X⁻` is an open immersion.** The transformation
of hyperbolic localization is constructed from this. -/
instance isOpenImmersion_toPullback : IsOpenImmersion D.toPullback.left := by
  have : Mono D.toPullback.left := inferInstance
  refine .of_forall_source_exists _ D.toPullback.left.injective fun p ↦ ?_
  obtain ⟨U, _, i, _, _, _, hp⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› (D.incl.left p)
  exact ⟨_, _, (affineDiagram U).isOpenImmersion_mapFixed D i, (affineDiagram U).mem_range_mapFixed D i hp,
    (affineDiagram U).isOpenImmersion_mapFixed_toPullback D i⟩

/-- **For a Zariski-locally linearizable action the fixed points are a closed subscheme.** -/
instance isClosedImmersion_incl : IsClosedImmersion D.incl.left := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨U, _, i, _, _, _, hx⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› x
  have : Mono i := Over.mono_of_mono_left _
  have sq := isPullback_left ((affineDiagram U).isPullback_mapFixed D i)
  refine ⟨i.left.opensRange, hx,
    (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictOpensRange D.incl.left i.left)).2 ?_⟩
  refine (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion sq.isoPullback.hom _).1 ?_
  rw [sq.isoPullback_hom_snd]
  exact (affineDiagram U).isClosedImmersion_incl

/-- **For a Zariski-locally linearizable action the map `q⁺ : X⁺ ⟶ X⁰` is affine.** -/
instance isAffineHom_qPlus : IsAffineHom D.qPlus.left := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨U, _, i, _, _, _, hx⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› (D.incl.left x)
  refine ⟨((affineDiagram U).mapFixed D i).left.opensRange, (affineDiagram U).mem_range_mapFixed D i hx,
    isAffineOpen_opensRange _, ?_⟩
  rw [Scheme.preimage_opensRange_of_isPullback (isPullback_left ((affineDiagram U).isPullback_mapAttr D i)).flip]
  exact isAffineOpen_opensRange _

/-- **For a Zariski-locally linearizable action the map `q⁻ : X⁻ ⟶ X⁰` is affine.** -/
instance isAffineHom_qMinus : IsAffineHom D.qMinus.left := by
  -- the repeller is the attractor of the inverse action
  have := isAffineHom_qPlus D.inverse
  rwa [D.inverse_qPlus] at this

omit [ModObj (Gm S).X X] [IsZariskiLocallyLinearizable X] in
/-- A morphism is locally of finite type if every point has an open neighbourhood on which it is. -/
private theorem locallyOfFiniteType_of_forall_exists {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (h : ∀ y : Y, ∃ (V : Scheme.{u}) (g : V ⟶ Y) (_ : IsOpenImmersion g), y ∈ Set.range g ∧
      LocallyOfFiniteType (g ≫ f)) : LocallyOfFiniteType f := by
  choose V g hg hy hf using h
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  exact IsZariskiLocalAtSource.of_openCover (.mkOfCovers Y V g (fun y ↦ ⟨y, hy y⟩) hg) hf

/-- For a Zariski-locally linearizable action the map `p⁺ : X⁺ ⟶ X` is locally of finite type. -/
instance locallyOfFiniteType_pPlus : LocallyOfFiniteType D.pPlus.left :=
  locallyOfFiniteType_of_forall_exists _ fun y ↦ by
    obtain ⟨U, _, i, _, _, _, hy⟩ := (isZariskiLocallyLinearizable_iff X).1 ‹_› (D.incl.left (D.qPlus.left y))
    refine ⟨_, _, (affineDiagram U).isOpenImmersion_mapAttr D i, (affineDiagram U).mem_range_mapAttr D i hy, ?_⟩
    rw [← Over.comp_left, HyperbolicDiagram.mapAttr_pPlus, Over.comp_left]
    infer_instance

/-- For a Zariski-locally linearizable action the map `p⁻ : X⁻ ⟶ X` is locally of finite type. -/
instance locallyOfFiniteType_pMinus : LocallyOfFiniteType D.pMinus.left := by
  have := locallyOfFiniteType_pPlus D.inverse
  rwa [D.inverse_pPlus] at this

/-- For a Zariski-locally linearizable action on a scheme `X` that is locally of finite type over `S`, the map
`q⁺ : X⁺ ⟶ X⁰` is locally of finite type. -/
instance locallyOfFiniteType_qPlus [LocallyOfFiniteType X.hom] : LocallyOfFiniteType D.qPlus.left :=
  have : LocallyOfFiniteType (D.qPlus.left ≫ D.fixed.hom) := by
    rw [Over.w, ← Over.w D.pPlus]
    infer_instance
  locallyOfFiniteType_of_comp _ D.fixed.hom

/-- For a Zariski-locally linearizable action on a scheme `X` that is locally of finite type over `S`, the map
`q⁻ : X⁻ ⟶ X⁰` is locally of finite type. -/
instance locallyOfFiniteType_qMinus [LocallyOfFiniteType X.hom] : LocallyOfFiniteType D.qMinus.left := by
  have := locallyOfFiniteType_qPlus D.inverse
  rwa [D.inverse_qPlus] at this

/-- For a Zariski-locally linearizable action on a scheme `X` that is quasi-compact and quasi-separated over `S`, the
map `p⁺ : X⁺ ⟶ X` is quasi-compact. -/
instance quasiCompact_pPlus [QuasiCompact X.hom] [QuasiSeparated X.hom] : QuasiCompact D.pPlus.left :=
  have : QuasiCompact (D.pPlus.left ≫ X.hom) := by
    rw [Over.w, ← Over.w D.qPlus, ← Over.w D.incl]
    infer_instance
  .of_comp _ X.hom

/-- For a Zariski-locally linearizable action on a scheme `X` that is quasi-compact and quasi-separated over `S`, the
map `p⁻ : X⁻ ⟶ X` is quasi-compact. -/
instance quasiCompact_pMinus [QuasiCompact X.hom] [QuasiSeparated X.hom] : QuasiCompact D.pMinus.left := by
  have := quasiCompact_pPlus D.inverse
  rwa [D.inverse_pPlus] at this

end Diagram

end IsZariskiLocallyLinearizable

end Functoriality
