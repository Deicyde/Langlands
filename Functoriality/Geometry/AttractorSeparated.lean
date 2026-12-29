/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.Attractor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Attractors of separated schemes

Let `𝔾ₘ` act on a separated scheme `X` over `S`. A point of the attractor `X⁺` is an equivariant morphism from the
affine line to `X`. It is determined by its value `x` at `1`: this value determines the morphism on `𝔾ₘ`, namely
`λ ↦ λ · x`, and `𝔾ₘ` is schematically dense in the affine line. So the map `X⁺ → X` is a monomorphism, and its image
consists of the points `x` for which `λ · x` has a limit for `λ → 0`, that is, for which `λ ↦ λ · x` extends to the
affine line. The same holds for the repeller `X⁻` and the limit for `λ → ∞`.

## Main results

* `affineLine.hom_ext`: two morphisms from `𝔸¹ × T` to a separated scheme are equal if they agree on `𝔾ₘ × T`.
* `affineLine.mem_of_zero_mem`: an open subset of `𝔸¹ × T` whose intersection with `𝔾ₘ × T` is stable under `𝔾ₘ`
  contains all points over a point `t` of `T`, if it contains `(0, t)`. This is the topological side of the density.
* `attractor.toSpace_injective`, `repeller.toSpace_injective`: the maps `X⁺ → X` and `X⁻ → X` are injective on points.
* `attractor.mono_toSpace`, `repeller.mono_toSpace`: so they are monomorphisms of functors. If schemes represent `X⁺`
  and `X⁻`, then the morphisms `p⁺ : X⁺ ⟶ X` and `p⁻ : X⁻ ⟶ X` of schemes are monomorphisms, by the instances
  `HyperbolicDiagram.mono_pPlus` and `HyperbolicDiagram.mono_pMinus`.
* `attractor.mem_range_toSpace_iff`, `repeller.mem_range_toSpace_iff`: the images of `X⁺` and `X⁻` in `X` consist of
  the points with a limit.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.GroupScheme

universe u

namespace Functoriality

open PresheafAction

variable {S : Scheme.{u}}

/-! ### Density of the multiplicative group in the affine line -/

/-- A morphism to an affine scheme is given by the homomorphism on global functions. -/
private theorem toSpecΓ_comp_specMap {T : Scheme.{u}} {A : CommRingCat.{u}} (g : T ⟶ Spec A) :
    T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ g.appTop) = g := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The morphism to an affine scheme that a homomorphism `φ` defines pulls back a function `b` to `φ b`. -/
private theorem appTop_toSpecΓ_comp_specMap {T : Scheme.{u}} {B : CommRingCat.{u}} (φ : B ⟶ Γ(T, ⊤)) (b : B) :
    (T.toSpecΓ ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso B).inv b) = φ b := by
  have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) b
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  simp only [ConcreteCategory.comp_apply] at this ⊢
  rw [← this, Iso.inv_hom_id_apply]

/-- The case of an affine scheme `T` in `affineLine.hom_ext`. -/
private theorem hom_ext_of_affine {A : CommRingCat.{u}} (f : Spec A ⟶ S) {X : Over S} [IsSeparated X.hom]
    {φ ψ : affineLine S ⊗ Over.mk f ⟶ X} (h : gmInclusion S ▷ Over.mk f ≫ φ = gmInclusion S ▷ Over.mk f ≫ ψ) :
    φ = ψ := by
  -- the affine line `P` over `A`, with its map `π` to the product
  let P : Over S := Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C (R := A))) ≫ f)
  let p : P ⟶ Over.mk f := Over.homMk (Spec.map (CommRingCat.ofHom Polynomial.C))
  let x : Γ(P.left, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial A))).inv (Polynomial.X)
  let π : P ⟶ affineLine S ⊗ Over.mk f := lift ((affineLine.pointsEquiv P).symm x) p
  -- the multiplicative group `W` over `A` is schematically dense in `P`, because `A[X] → A[X, X⁻¹]` is injective
  let W : Over S := Over.mk (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := A))) ≫ f)
  let j : CommRingCat.of (Polynomial A) ⟶ .of (LaurentPolynomial A) := CommRingCat.ofHom Polynomial.toLaurent
  let d : W ⟶ P := Over.homMk (Spec.map j) (by
    have : CommRingCat.ofHom (Polynomial.C (R := A)) ≫ j = CommRingCat.ofHom LaurentPolynomial.C :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.toLaurent_C a)
    simp only [P, W, Over.mk_hom, ← this, Spec.map_comp, Category.assoc])
  have : IsSchemeTheoreticallyDominant d.left :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).2 Polynomial.toLaurent_injective
  -- the map `W ⟶ P ⟶ 𝔸¹ × Spec A` factors through `𝔾ₘ × Spec A`
  obtain ⟨w, hw⟩ : ∃ w : W ⟶ (Gm S).X ⊗ Over.mk f, d ≫ π = w ≫ gmInclusion S ▷ Over.mk f := by
    let u : Γ(W.left, ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso (.of (LaurentPolynomial A))).inv.hom.toMonoidHom (LaurentPolynomial.isUnit_T 1).unit
    refine ⟨lift ((Gm.pointsMulEquiv W).symm u) (d ≫ p), ?_⟩
    rw [lift_whiskerRight, comp_lift]
    congr 1
    apply (affineLine.pointsEquiv _).injective
    rw [affineLine.pointsEquiv_comp, affineLine.pointsEquiv_comp_gmInclusion, RingEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality j) Polynomial.X).symm.trans
      (congrArg (Scheme.ΓSpecIso (.of (LaurentPolynomial A))).inv Polynomial.toLaurent_X)
  have hπ : π ≫ φ = π ≫ ψ := by
    have : d ≫ π ≫ φ = d ≫ π ≫ ψ := by
      rw [← Category.assoc, hw, Category.assoc, h, ← Category.assoc, ← hw, Category.assoc]
    ext1
    exact TauCeti.ext_of_isSchemeTheoreticallyDominant d.left X.hom (by rw [Over.w, Over.w]) congr(($this).left)
  -- the map `π` has a section
  let e := (Scheme.ΓSpecIso A).inv ≫ (snd (affineLine S) (Over.mk f)).left.appTop
  let ev : CommRingCat.of (Polynomial A) ⟶ Γ((affineLine S ⊗ Over.mk f).left, ⊤) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom e.hom (affineLine.pointsEquiv _ (fst (affineLine S) (Over.mk f))))
  have hev : (Scheme.toSpecΓ _ ≫ Spec.map ev) ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
      (snd (affineLine S) (Over.mk f)).left := by
    have : CommRingCat.ofHom (Polynomial.C (R := A)) ≫ ev = e :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ Polynomial.eval₂_C _ _)
    rw [Category.assoc, ← Spec.map_comp, this]
    exact toSpecΓ_comp_specMap _
  let r : affineLine S ⊗ Over.mk f ⟶ P := Over.homMk (Scheme.toSpecΓ _ ≫ Spec.map ev) (by
    rw [show P.hom = Spec.map (CommRingCat.ofHom Polynomial.C) ≫ f from rfl, ← Category.assoc, hev]
    exact Over.w (snd (affineLine S) (Over.mk f)))
  have hr : r ≫ π = 𝟙 _ := by
    ext1
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply (affineLine.pointsEquiv _).injective
      rw [affineLine.pointsEquiv_comp, RingEquiv.apply_symm_apply]
      exact (appTop_toSpecΓ_comp_specMap ev Polynomial.X).trans (Polynomial.eval₂_X _ _)
    · rw [Category.assoc, lift_snd, Category.id_comp]
      exact Over.OverMorphism.ext hev
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← hr, Category.assoc, Category.assoc, hπ]

/-- **The multiplicative group is schematically dense in the affine line**: two morphisms from `𝔸¹ × T` to a separated
scheme are equal if they agree on `𝔾ₘ × T`. -/
theorem affineLine.hom_ext {X T : Over S} [IsSeparated X.hom] {φ ψ : affineLine S ⊗ T ⟶ X}
    (h : gmInclusion S ▷ T ≫ φ = gmInclusion S ▷ T ≫ ψ) : φ = ψ := by
  -- the two maps agree on `𝔸¹ × T'` for every affine scheme `T'` over `T`
  have key {A : CommRingCat.{u}} (f : Spec A ⟶ S) (t : Over.mk f ⟶ T) :
      affineLine S ◁ t ≫ φ = affineLine S ◁ t ≫ ψ :=
    hom_ext_of_affine f <| by rw [← whisker_exchange_assoc, h, whisker_exchange_assoc]
  -- the products `𝔸¹ × Tᵢ` for the members `Tᵢ` of an affine open cover of `T` cover `𝔸¹ × T`
  let 𝒰 := T.left.affineOpenCover
  ext1
  refine Scheme.Cover.hom_ext (𝒰.openCover.pullback₁ (snd (affineLine S) T).left) _ _ fun (i : 𝒰.I₀) ↦ ?_
  let t : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i)
  let W : Over S := Over.mk (pullback.fst (snd (affineLine S) T).left (𝒰.f i) ≫ (affineLine S ⊗ T).hom)
  let j : W ⟶ affineLine S ⊗ T := Over.homMk (pullback.fst _ _)
  let k : W ⟶ Over.mk (𝒰.f i ≫ T.hom) := Over.homMk (pullback.snd _ _) (by
    simp only [W, Over.mk_hom, ← pullback.condition_assoc, Over.w])
  have hj : lift (j ≫ fst _ _) k ≫ affineLine S ◁ t = j := by
    rw [lift_whiskerLeft]
    ext1
    · rw [lift_fst]
    · rw [lift_snd]
      exact Over.OverMorphism.ext pullback.condition.symm
  have : j ≫ φ = j ≫ ψ := by rw [← hj, Category.assoc, key, Category.assoc]
  exact congr(($this).left)

/-- Two functions on `𝔸¹ × T` are equal if they agree on `𝔾ₘ × T`. -/
theorem affineLine.function_ext {T : Over S} {f f' : Γ((affineLine S ⊗ T).left, ⊤)}
    (h : (gmInclusion S ▷ T).left.appTop f = (gmInclusion S ▷ T).left.appTop f') : f = f' := by
  apply (pointsEquiv _).symm.injective
  apply hom_ext
  apply (pointsEquiv _).injective
  rwa [pointsEquiv_comp, pointsEquiv_comp, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-! ### Stable open subsets of the affine line -/

section StableOpen

/-- The product of an affine scheme `P` with a scheme that is affine over `S` is affine. -/
private theorem isAffine_tensor_left (Y P : Over S) [IsAffineHom Y.hom] [IsAffine P.left] : IsAffine (Y ⊗ P).left :=
  inferInstanceAs (IsAffine (pullback Y.hom P.hom))

/-- The multiplicative group is dense in the affine line over an affine scheme `P`. -/
private theorem isDominant_whiskerRight (P : Over S) [IsAffine P.left] : IsDominant (gmInclusion S ▷ P).left :=
  have := isAffine_tensor_left (affineLine S) P
  have := isAffine_tensor_left (Gm S).X P
  have : IsSchemeTheoreticallyDominant (gmInclusion S ▷ P).left :=
    (isSchemeTheoreticallyDominant_iff_appTop_injective _).2 fun _ _ ↦ affineLine.function_ext
  inferInstance

/-- A composite maps the points of the underlying spaces in two steps. -/
private theorem comp_left_apply {A B C : Over S} (f : A ⟶ B) (g : B ⟶ C) (a : A.left) :
    (f ≫ g).left a = g.left (f.left a) :=
  rfl

/-- A point `p` of the underlying space of a scheme over `S` is the image of a morphism from the spectrum of a field. -/
private theorem exists_field_point {Y : Over S} (p : Y.left) :
    ∃ (P : Over S) (_ : IsAffine P.left) (_ : Nonempty P.left) (s : P ⟶ Y), (∀ o, s.left o = p) ∧
      IsField Γ(P.left, ⊤) :=
  ⟨Over.mk (Y.left.fromSpecResidueField p ≫ Y.hom), inferInstanceAs (IsAffine (Spec _)),
    ⟨IsLocalRing.closedPoint (Y.left.residueField p)⟩, Over.homMk (Y.left.fromSpecResidueField p),
    Y.left.fromSpecResidueField_apply p,
    (Scheme.ΓSpecIso (Y.left.residueField p)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField _)⟩

/-- A point of the affine line over the spectrum of a field is `0` or a point of `𝔾ₘ`. -/
private theorem eq_zero_or_exists {P : Over S} (hP : IsField Γ(P.left, ⊤)) (a : P ⟶ affineLine S) :
    a = 0 ∨ ∃ g : P ⟶ (Gm S).X, g ≫ gmInclusion S = a := by
  obtain ha | ha := eq_or_ne (affineLine.pointsEquiv P a) 0
  · exact .inl ((affineLine.pointsEquiv P).injective (ha.trans (map_zero _).symm))
  · obtain ⟨b, hb⟩ := hP.mul_inv_cancel ha
    exact .inr ⟨(Gm.pointsMulEquiv P).symm (IsUnit.of_mul_eq_one b hb).unit, (affineLine.pointsEquiv P).injective <| by
      rw [affineLine.pointsEquiv_comp_gmInclusion, MulEquiv.apply_symm_apply, IsUnit.unit_spec]⟩

/-- **Stable open subsets of `𝔸¹ × T`.** Let `V` be an open subset of `𝔸¹ × T` whose intersection with `𝔾ₘ × T` is
stable under `𝔾ₘ`: if it contains the image of a point under `(λ, t)`, then also under `(λ', t)`. If `V` contains the
point `(0, t)`, then it contains all points over `t`. -/
theorem affineLine.mem_of_zero_mem {T : Over S} {V : (affineLine S ⊗ T).left.Opens}
    (hV : ∀ ⦃P : Over S⦄ (g g' : P ⟶ (Gm S).X) (t : P ⟶ T) (o : P.left),
      (lift (g ≫ gmInclusion S) t).left o ∈ V → (lift (g' ≫ gmInclusion S) t).left o ∈ V)
    {p : (affineLine S ⊗ T).left} (hp : (lift 0 (𝟙 T)).left ((snd _ T).left p) ∈ V) : p ∈ V := by
  -- the point `p` is a morphism `s` from the spectrum `P` of a field, and its first coordinate is `0` or a unit
  obtain ⟨P, _, ⟨o⟩, s, hs, hP⟩ := exists_field_point p
  have h0 : (lift 0 (s ≫ snd _ T)).left o ∈ V := by
    rw [show lift 0 (s ≫ snd _ T) = s ≫ snd (affineLine S) T ≫ lift 0 (𝟙 T) by
      rw [comp_lift, AddMonObj.comp_zero, Category.comp_id, comp_lift, AddMonObj.comp_zero], comp_left_apply, hs]
    exact hp
  obtain ha | ⟨g, hg⟩ := eq_zero_or_exists hP (s ≫ fst _ T)
  · rwa [← ha, lift_comp_fst_snd, hs] at h0
  -- the preimage of `V` in the affine line over `P` contains the origin, so it meets `𝔾ₘ` in a point `q`
  · obtain ⟨q, hq⟩ := (isDominant_whiskerRight P).denseRange.exists_mem_open
      (s := (affineLine S ◁ (s ≫ snd _ T)).left ⁻¹ᵁ V) (TopologicalSpace.Opens.isOpen _) ⟨(lift 0 (𝟙 P)).left o, by
        change (lift 0 (𝟙 P) ≫ affineLine S ◁ (s ≫ snd _ T)).left o ∈ V
        rwa [lift_whiskerLeft, Category.id_comp]⟩
    obtain ⟨Q, _, ⟨o'⟩, r, hr, -⟩ := exists_field_point q
    have h1 : (lift ((r ≫ fst _ P) ≫ gmInclusion S) (r ≫ snd _ P ≫ s ≫ snd _ T)).left o' ∈ V := by
      rw [show lift ((r ≫ fst _ P) ≫ gmInclusion S) (r ≫ snd _ P ≫ s ≫ snd _ T) =
        r ≫ gmInclusion S ▷ P ≫ affineLine S ◁ (s ≫ snd _ T) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), comp_left_apply, hr]
      exact hq
    -- `𝔾ₘ` moves `q` to `p`
    have h2 := hV _ ((r ≫ snd _ P) ≫ g) _ o' h1
    rwa [show lift (((r ≫ snd _ P) ≫ g) ≫ gmInclusion S) (r ≫ snd _ P ≫ s ≫ snd _ T) = (r ≫ snd _ P) ≫ s from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [hg]) (by simp), comp_left_apply, hs] at h2

end StableOpen

/-! ### Equivariant maps to a separated scheme -/

variable {X : Over S} [ModObj (Gm S).X X] [IsSeparated X.hom]

omit [ModObj (Gm S).X X] in
/-- Morphisms from `𝔸¹ × T` to `X` are determined by their restriction to `𝔾ₘ × T`, also along `λ ↦ λ⁻¹`. -/
private theorem injective_inv_whiskerRight (T : Over S) :
    Function.Injective ((yoneda.obj X).map ((ι[(Gm S).X] ≫ gmInclusion S) ▷ T).op) := fun φ ψ h ↦
  affineLine.hom_ext <| by
    change (ι[(Gm S).X] ≫ gmInclusion S) ▷ T ≫ φ = (ι[(Gm S).X] ≫ gmInclusion S) ▷ T ≫ ψ at h
    rwa [comp_whiskerRight, Category.assoc, Category.assoc, cancel_epi] at h

/-- **For a separated scheme `X` the map `X⁺ → X` is injective.** -/
theorem attractor.toSpace_injective (T : Over S) :
    Function.Injective ((attractor.toSpace (yoneda.obj X)).app (op T)) :=
  equivariantMaps.evalOne_injective _ _ fun _ _ ↦ affineLine.hom_ext

/-- **For a separated scheme `X` the map `X⁻ → X` is injective.** -/
theorem repeller.toSpace_injective (T : Over S) :
    Function.Injective ((repeller.toSpace (yoneda.obj X)).app (op T)) :=
  equivariantMaps.evalOne_injective _ _ (injective_inv_whiskerRight T)

/-- **The attractor consists of the points with a limit.** For a separated scheme `X` a point `x` over `T` lies in the
image of `X⁺ → X` if and only if `λ · x` has a limit for `λ → 0`: the morphism `𝔾ₘ × T ⟶ X`, `(λ, t) ↦ λ · x(t)`,
extends to a morphism `𝔸¹ × T ⟶ X`. -/
theorem attractor.mem_range_toSpace_iff {T : Over S} {x : T ⟶ X} :
    x ∈ Set.range ((attractor.toSpace (yoneda.obj X)).app (op T)) ↔
      ∃ φ : affineLine S ⊗ T ⟶ X, gmInclusion S ▷ T ≫ φ = fst (Gm S).X T • (snd (Gm S).X T ≫ x) :=
  equivariantMaps.mem_range_evalOne_iff _ _ fun _ _ _ ↦ affineLine.hom_ext

/-- **The repeller consists of the points with a limit for the inverse action.** For a separated scheme `X` a point `x`
over `T` lies in the image of `X⁻ → X` if and only if `λ⁻¹ · x` has a limit for `λ → 0`: the morphism `𝔾ₘ × T ⟶ X`,
`(λ, t) ↦ λ⁻¹ · x(t)`, extends to a morphism `𝔸¹ × T ⟶ X`. -/
theorem repeller.mem_range_toSpace_iff {T : Over S} {x : T ⟶ X} :
    x ∈ Set.range ((repeller.toSpace (yoneda.obj X)).app (op T)) ↔
      ∃ φ : affineLine S ⊗ T ⟶ X, gmInclusion S ▷ T ≫ φ = (fst (Gm S).X T)⁻¹ • (snd (Gm S).X T ≫ x) := by
  refine (equivariantMaps.mem_range_evalOne_iff _ _ injective_inv_whiskerRight).trans (exists_congr fun φ ↦ ?_)
  change (ι[(Gm S).X] ≫ gmInclusion S) ▷ T ≫ φ = fst (Gm S).X T • (snd (Gm S).X T ≫ x) ↔ _
  have : ι[(Gm S).X] ▷ T ≫ ((fst (Gm S).X T)⁻¹ • (snd (Gm S).X T ≫ x)) = fst (Gm S).X T • (snd (Gm S).X T ≫ x) := by
    rw [ModObj.comp_smul, GrpObj.comp_inv, whiskerRight_fst, ← Hom.inv_def, inv_inv, whiskerRight_snd_assoc]
  rw [← this, comp_whiskerRight, Category.assoc, cancel_epi]

/-- For a separated scheme `X` the map `X⁺ → X` is a monomorphism of functors. -/
instance attractor.mono_toSpace : Mono (attractor.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((attractor.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (toSpace_injective T.unop)
  NatTrans.mono_of_mono_app _

/-- For a separated scheme `X` the map `X⁻ → X` is a monomorphism of functors. -/
instance repeller.mono_toSpace : Mono (repeller.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((repeller.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (toSpace_injective T.unop)
  NatTrans.mono_of_mono_app _

end Functoriality
