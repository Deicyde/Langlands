/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.Attractor
import Functoriality.Geometry.AttractorSeparated
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Attractors of the trivial action

If `𝔾ₘ` acts trivially on a scheme `X` over `S`, then the fixed points, the attractor and the repeller of `X` are `X`
itself, and all maps between them are isomorphisms. The scheme `X` can be arbitrary; it need not be separated.

An equivariant map `φ : 𝔸¹ × T ⟶ X` for the trivial action on `X` is constant on `𝔾ₘ × T`, and so the statement
follows from `affineLine.eq_snd_comp`: a morphism `𝔸¹ × T ⟶ X` that is constant on `𝔾ₘ × T` is constant. For separated
`X` this holds because `𝔾ₘ × T` is dense in `𝔸¹ × T` in the sense of schemes.

*Proof in general.* Let `W` be an affine open neighbourhood of the value `φ(0, t)`. For the points `t'` in a
neighbourhood `V` of `t` the value `φ(0, t')` also lies in `W`. The preimage of `W` in `𝔸¹ × T` is stable under `𝔾ₘ` on
`𝔾ₘ × T`, where `φ` is constant. So it contains `𝔸¹ × V` by `affineLine.mem_of_zero_mem`. Therefore `φ` maps `𝔸¹ × V`
to the affine scheme `W`, which is separated.

## Main results

* `affineLine.eq_snd_comp`: a morphism `𝔸¹ × T ⟶ X` that is constant on `𝔾ₘ × T` is constant.
  `affineLine.left_eq_snd_comp` is the same statement for morphisms of schemes that need not be morphisms over `S`.
* `fixedPoints_eq_top_of_smul_eq`, `attractor.toSpace_bijective_of_smul_eq`, `repeller.toSpace_bijective_of_smul_eq`:
  for the trivial action the maps from `X⁰`, `X⁺` and `X⁻` to `X` are bijective on points.
* `HyperbolicDiagram.ofSMulEq`: for the trivial action `X` represents `X⁰`, `X⁺` and `X⁻`.
* `HyperbolicDiagram.isIso_incl_of_smul_eq`, `isIso_pPlus_of_smul_eq`, `isIso_sPlus_of_smul_eq`,
  `isIso_qPlus_of_smul_eq`, `isIso_pMinus_of_smul_eq`, `isIso_sMinus_of_smul_eq`, `isIso_qMinus_of_smul_eq`: for the
  trivial action the morphisms of every diagram are isomorphisms.
* `HyperbolicDiagram.isIso_toPullback_of_smul_eq`: for the trivial action the map `j : X⁰ ⟶ X⁺ ×_X X⁻` is an
  isomorphism.

The hypothesis in these results is that `λ · x = x` for all points. It holds for Mathlib's `ModObj.trivialAction`, see
`trivialAction_smul_eq`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.GroupScheme

universe u

namespace Functoriality

open PresheafAction

variable {S : Scheme.{u}}

section Density

variable {X T : Over S} {φ : affineLine S ⊗ T ⟶ X} {x : T ⟶ X}

/-- An open subscheme `V` of a scheme `Y` over `S`. -/
private abbrev opensOver {Y : Over S} (V : Y.left.Opens) : Over S :=
  Over.mk (V.ι ≫ Y.hom)

/-- The inclusion of an open subscheme. -/
private abbrev opensOverι {Y : Over S} (V : Y.left.Opens) : opensOver V ⟶ Y :=
  Over.homMk V.ι

/-- A morphism whose values lie in an open subscheme `V` factors through `V`. -/
private theorem exists_comp_opensOverι_eq {Y Z : Over S} (V : Y.left.Opens) (f : Z ⟶ Y) (hf : ∀ z, f.left z ∈ V) :
    ∃ l : Z ⟶ opensOver V, l ≫ opensOverι V = f :=
  have : IsOpenImmersion (opensOverι V).left := inferInstanceAs (IsOpenImmersion V.ι)
  ⟨_, TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion_symm_comp (opensOverι V)
    ⟨f, (Set.range_subset_iff.2 hf).trans (Scheme.Opens.range_ι V).ge⟩⟩

/-- If a morphism `φ` on `𝔸¹ × T` is constant on `𝔾ₘ × T`, then an open subset that contains its value at `(0, t)`
contains its values at all points over `t`. -/
private theorem mem_of_mem (h : gmInclusion S ▷ T ≫ φ = snd (Gm S).X T ≫ x) {W : X.left.Opens}
    {p : (affineLine S ⊗ T).left} (hp : (lift 0 (𝟙 T) ≫ φ).left ((snd _ T).left p) ∈ W) : φ.left p ∈ W := by
  refine affineLine.mem_of_zero_mem (V := φ.left ⁻¹ᵁ W) (fun P g g' t o ho ↦ ?_) hp
  have key (g : P ⟶ (Gm S).X) : lift (g ≫ gmInclusion S) t ≫ φ = t ≫ x := by
    rw [← lift_whiskerRight_assoc, h, lift_snd_assoc]
  change (lift (g' ≫ gmInclusion S) t ≫ φ).left o ∈ W
  rwa [key, ← key g]

/-- **A morphism on `𝔸¹ × T` that is constant on `𝔾ₘ × T` is constant.** The target `X` need not be separated: the
constant value on `𝔾ₘ` specializes to the value at `0`, so locally on `T` the image lies in an affine open subscheme. -/
theorem affineLine.eq_snd_comp (h : gmInclusion S ▷ T ≫ φ = snd (Gm S).X T ≫ x) : φ = snd _ T ≫ x := by
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun p ↦ ?_
  -- an affine open neighbourhood `W` of the value at `(0, t)`, and the open set `V` of the `t` with this value in `W`
  obtain ⟨W, hW, hpW, -⟩ := exists_isAffineOpen_mem_and_subset (X := X.left)
    (x := (lift 0 (𝟙 T) ≫ φ).left ((snd _ T).left p)) (U := ⊤) trivial
  let V : T.left.Opens := (lift 0 (𝟙 T) ≫ φ).left ⁻¹ᵁ W
  refine ⟨(snd _ T).left ⁻¹ᵁ V, hpW, ?_⟩
  -- the preimage of `V` in `𝔸¹ × T` is `𝔸¹ × V`
  obtain ⟨l, hl⟩ := exists_comp_opensOverι_eq V (opensOverι ((snd _ T).left ⁻¹ᵁ V) ≫ snd (affineLine S) T) fun q ↦ q.2
  have hk : lift (opensOverι ((snd _ T).left ⁻¹ᵁ V) ≫ fst (affineLine S) T) l ≫ affineLine S ◁ opensOverι V =
      opensOverι ((snd _ T).left ⁻¹ᵁ V) := by
    rw [lift_whiskerLeft, hl]
    ext <;> simp
  -- on `𝔸¹ × V` both morphisms factor through `W`
  obtain ⟨w, hw⟩ := exists_comp_opensOverι_eq W (affineLine S ◁ opensOverι V ≫ φ) fun q ↦ mem_of_mem h <| by
    change (affineLine S ◁ opensOverι V ≫ snd _ T).left q ∈ V
    rw [whiskerLeft_snd]
    exact ((snd _ (opensOver V)).left q).2
  obtain ⟨w', hw'⟩ := exists_comp_opensOverι_eq W (opensOverι V ≫ x) fun q ↦ by
    have hx : x = lift 1 (𝟙 T) ≫ φ := by
      rw [← one_comp (gmInclusion S), ← lift_whiskerRight_assoc, h, lift_snd_assoc, Category.id_comp]
    have hq : (lift (1 : T ⟶ affineLine S) (𝟙 T) ≫ snd _ T).left q.1 ∈ V := by
      rw [lift_snd]
      exact q.2
    rw [hx]
    exact mem_of_mem h hq
  have : Mono (opensOverι W) := Over.mono_of_mono_left _
  have : IsAffine W := hW
  have : IsSeparated (opensOver W).hom := inferInstanceAs (IsSeparated (W.ι ≫ X.hom))
  have hww' : w = snd _ _ ≫ w' := affineLine.hom_ext <| by
    rw [← cancel_mono (opensOverι W), Category.assoc, Category.assoc, Category.assoc, hw, hw', ← whisker_exchange_assoc,
      h]
    simp
  have key : opensOverι ((snd _ T).left ⁻¹ᵁ V) ≫ φ = opensOverι ((snd _ T).left ⁻¹ᵁ V) ≫ snd _ T ≫ x := by
    rw [← hk, Category.assoc, Category.assoc, ← hw, hww', whiskerLeft_snd_assoc, Category.assoc, hw']
  exact congr(($key).left)

/-- A morphism of schemes `ψ : 𝔸¹ × T ⟶ Y` that is constant on `𝔾ₘ × T` is constant. In contrast to
`affineLine.eq_snd_comp` the scheme `Y` need not be a scheme over `S`. -/
theorem affineLine.left_eq_snd_comp {Y : Scheme.{u}} {ψ : (affineLine S ⊗ T).left ⟶ Y} {y : T.left ⟶ Y}
    (h : (gmInclusion S ▷ T).left ≫ ψ = (snd (Gm S).X T).left ≫ y) : ψ = (snd _ T).left ≫ y := by
  -- `ψ` and `y` define morphisms over `S` to the product `Y × S`
  let φ : affineLine S ⊗ T ⟶ Over.mk (prod.snd : Y ⨯ S ⟶ S) :=
    Over.homMk (prod.lift ψ (affineLine S ⊗ T).hom) (prod.lift_snd _ _)
  let x : T ⟶ Over.mk (prod.snd : Y ⨯ S ⟶ S) := Over.homMk (prod.lift y T.hom) (prod.lift_snd _ _)
  have : φ = snd _ T ≫ x := affineLine.eq_snd_comp <| Over.OverMorphism.ext <| Limits.prod.hom_ext
    (by simpa only [φ, x, Over.comp_left, Over.homMk_left, Category.assoc, prod.lift_fst] using h)
    (by simp only [φ, x, Over.comp_left, Over.homMk_left, Category.assoc, prod.lift_snd, Over.w])
  simpa only [φ, x, Over.comp_left, Over.homMk_left, Category.assoc, prod.lift_fst] using congr(($this).left ≫ prod.fst)

end Density

/-! ### The trivial action -/

section Trivial

variable {X : Over S} [ModObj (Gm S).X X]
  (h : ∀ ⦃T : Over S⦄ (g : T ⟶ (Gm S).X) (x : T ⟶ X), g • x = x)

include h

/-- For the trivial action every point is a fixed point. -/
theorem fixedPoints_eq_top_of_smul_eq : fixedPoints (Gm S).X (yoneda.obj X) = ⊤ :=
  Subfunctor.ext <| funext fun _ ↦ Set.eq_univ_of_forall fun x _ t g ↦ h g (t ≫ x)

/-- For the trivial action the evaluation of equivariant maps from the affine line to `X` at `1` is bijective, because
all these maps are constant. Here `𝔾ₘ` acts on the affine line through an automorphism `e`. -/
private theorem evalOne_bijective {χ : (Gm S).X ⟶ affineLine S} (e : (Gm S).X ⟶ (Gm S).X) [IsIso e]
    (hχ : e ≫ gmInclusion S = χ) (T : Over S) :
    Function.Bijective ((equivariantMaps.evalOne (yoneda.obj X) χ).app (op T)) := by
  have key (φ : (equivariantMaps (yoneda.obj X) χ).toFunctor.obj (op T)) :
      φ.1 = snd (affineLine S) T ≫ (equivariantMaps.evalOne (yoneda.obj X) χ).app (op T) φ := by
    refine affineLine.eq_snd_comp ?_
    have : χ ▷ T ≫ φ.1 =
        fst (Gm S).X T • (snd (Gm S).X T ≫ (equivariantMaps.evalOne (yoneda.obj X) χ).app (op T) φ) := by
      rw [show χ ▷ T = lift (fst _ T ≫ χ) (snd _ T) by ext <;> simp]
      exact equivariantMaps.map_lift_comp (yoneda.obj X) χ φ (fst _ T) (snd _ T)
    rw [h] at this
    rw [← cancel_epi (e ▷ T), ← comp_whiskerRight_assoc, hχ, whiskerRight_snd_assoc]
    exact this
  refine ⟨fun φ ψ hφ ↦ Subtype.ext ?_, fun x ↦ ?_⟩
  · rw [key φ, key ψ, hφ]
  · have hx : x ∈ (fixedPoints (Gm S).X (yoneda.obj X)).obj (op T) := fun _ t g ↦ h g (t ≫ x)
    exact ⟨(equivariantMaps.const (yoneda.obj X) χ).app (op T) ⟨x, hx⟩,
      (lift_snd_assoc 1 (𝟙 T) x).trans (Category.id_comp x)⟩

/-- **For the trivial action the map `X⁺ → X` is bijective on points.** -/
theorem attractor.toSpace_bijective_of_smul_eq (T : Over S) :
    Function.Bijective ((attractor.toSpace (yoneda.obj X)).app (op T)) :=
  evalOne_bijective h (𝟙 _) (Category.id_comp _) T

/-- **For the trivial action the map `X⁻ → X` is bijective on points.** -/
theorem repeller.toSpace_bijective_of_smul_eq (T : Over S) :
    Function.Bijective ((repeller.toSpace (yoneda.obj X)).app (op T)) :=
  evalOne_bijective h ι[(Gm S).X] rfl T

/-- For the trivial action the map `X⁺ → X` is a monomorphism of functors. -/
theorem attractor.mono_toSpace_of_smul_eq : Mono (attractor.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((attractor.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (toSpace_bijective_of_smul_eq h T.unop).1
  NatTrans.mono_of_mono_app _

/-- For the trivial action the map `X⁻ → X` is a monomorphism of functors. -/
theorem repeller.mono_toSpace_of_smul_eq : Mono (repeller.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((repeller.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (toSpace_bijective_of_smul_eq h T.unop).1
  NatTrans.mono_of_mono_app _

namespace HyperbolicDiagram

/-- **For the trivial action the schemes `X⁰`, `X⁺` and `X⁻` are `X`.** The scheme `X` need not be separated. -/
noncomputable def ofSMulEq : HyperbolicDiagram X :=
  haveI := attractor.mono_toSpace_of_smul_eq h
  haveI := repeller.mono_toSpace_of_smul_eq h
  ofMono (𝟙 X) (𝟙 X) (𝟙 X)
    (fun _ x ↦ iff_of_true (fun _ t g ↦ h g (t ≫ x)) ⟨x, Category.comp_id x⟩)
    (fun T x ↦ iff_of_true ((attractor.toSpace_bijective_of_smul_eq h T).2 x) ⟨x, Category.comp_id x⟩)
    (fun T x ↦ iff_of_true ((repeller.toSpace_bijective_of_smul_eq h T).2 x) ⟨x, Category.comp_id x⟩)

variable (D : HyperbolicDiagram X)

/-- For the trivial action `X⁰ ⟶ X` is an isomorphism. -/
theorem isIso_incl_of_smul_eq : IsIso D.incl :=
  have : IsSplitEpi D.incl := .mk' <| Classical.choice <| by
    obtain ⟨y, hy⟩ := D.exists_comp_incl_eq_iff.2 fun _ t g ↦ h g (t ≫ 𝟙 X)
    exact ⟨⟨y, hy⟩⟩
  isIso_of_mono_of_isSplitEpi _

/-- For the trivial action `p⁺ : X⁺ ⟶ X` is an isomorphism. -/
theorem isIso_pPlus_of_smul_eq : IsIso D.pPlus :=
  have := attractor.mono_toSpace_of_smul_eq h
  have : IsSplitEpi D.pPlus := .mk' <| Classical.choice <| by
    obtain ⟨y, hy⟩ := D.exists_comp_pPlus_eq_iff.2 ((attractor.toSpace_bijective_of_smul_eq h X).2 (𝟙 X))
    exact ⟨⟨y, hy⟩⟩
  isIso_of_mono_of_isSplitEpi _

/-- For the trivial action `p⁻ : X⁻ ⟶ X` is an isomorphism. -/
theorem isIso_pMinus_of_smul_eq : IsIso D.pMinus :=
  have := repeller.mono_toSpace_of_smul_eq h
  have : IsSplitEpi D.pMinus := .mk' <| Classical.choice <| by
    obtain ⟨y, hy⟩ := D.exists_comp_pMinus_eq_iff.2 ((repeller.toSpace_bijective_of_smul_eq h X).2 (𝟙 X))
    exact ⟨⟨y, hy⟩⟩
  isIso_of_mono_of_isSplitEpi _

/-- For the trivial action `s⁺ : X⁰ ⟶ X⁺` is an isomorphism. -/
theorem isIso_sPlus_of_smul_eq : IsIso D.sPlus :=
  have := D.isIso_pPlus_of_smul_eq h
  have : IsIso (D.sPlus ≫ D.pPlus) := D.sPlus_pPlus ▸ D.isIso_incl_of_smul_eq h
  .of_isIso_comp_right _ D.pPlus

/-- For the trivial action `s⁻ : X⁰ ⟶ X⁻` is an isomorphism. -/
theorem isIso_sMinus_of_smul_eq : IsIso D.sMinus :=
  have := D.isIso_pMinus_of_smul_eq h
  have : IsIso (D.sMinus ≫ D.pMinus) := D.sMinus_pMinus ▸ D.isIso_incl_of_smul_eq h
  .of_isIso_comp_right _ D.pMinus

/-- For the trivial action `q⁺ : X⁺ ⟶ X⁰` is an isomorphism. -/
theorem isIso_qPlus_of_smul_eq : IsIso D.qPlus :=
  have := D.isIso_sPlus_of_smul_eq h
  have : IsIso (D.sPlus ≫ D.qPlus) := D.sPlus_qPlus ▸ inferInstance
  .of_isIso_comp_left D.sPlus _

/-- For the trivial action `q⁻ : X⁻ ⟶ X⁰` is an isomorphism. -/
theorem isIso_qMinus_of_smul_eq : IsIso D.qMinus :=
  have := D.isIso_sMinus_of_smul_eq h
  have : IsIso (D.sMinus ≫ D.qMinus) := D.sMinus_qMinus ▸ inferInstance
  .of_isIso_comp_left D.sMinus _

/-- For the trivial action the map `j : X⁰ ⟶ X⁺ ×_X X⁻` is an isomorphism. -/
theorem isIso_toPullback_of_smul_eq : IsIso D.toPullback :=
  have := D.isIso_sPlus_of_smul_eq h
  have := D.isIso_pMinus_of_smul_eq h
  D.isIso_toPullback_iff.2 (.of_horiz_isIso ⟨D.sPlus_pPlus.trans D.sMinus_pMinus.symm⟩)

end HyperbolicDiagram

omit h in
/-- The action `ModObj.trivialAction` of `𝔾ₘ` on a scheme is trivial on points. So the theorems of this section apply to
it. -/
theorem trivialAction_smul_eq (X : Over S) {T : Over S} (g : T ⟶ (Gm S).X) (x : T ⟶ X) :
    letI := ModObj.trivialAction (Gm S).X X
    g • x = x := by
  let := ModObj.trivialAction (Gm S).X X
  rw [Hom.smul_def]
  exact lift_snd g x

end Trivial

end Functoriality
