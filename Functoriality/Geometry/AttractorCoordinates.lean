/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.Attractor
import Functoriality.Geometry.AttractorSeparated

/-!
# Attractors in homogeneous coordinates

Let `𝔾ₘ` act on a scheme `X` over `S`. This file describes the fixed points, the attractor and the repeller of `X` by
equations, if `X` has homogeneous coordinates. These are functions `f_j` on `X` with `f_j(λ · x) = λ ^ (d j) f_j(x)`
for integers `d j`, such that

* the functions `f_j` separate the points of `X`;
* if `f_j(x) = 0` for all `j` with `d j < 0`, then for every function `a` on `T` there is a point `y` over `T` with
  `f_j(y) = a ^ (d j) f_j(x)` for all `j`, and the same holds for the opposite signs.

The structure `HomogeneousCoordinates` contains these conditions. For the spectrum of a `ℤ`-graded algebra `B` the
homogeneous elements of `B` are homogeneous coordinates (`Functoriality.Geometry.AttractorAffine`), and more generally
the homogeneous functions on every affine scheme with an action of `𝔾ₘ`, over an arbitrary base
(`Functoriality.Geometry.AttractorAffineAction`). For an affine space with a linear diagonal action the coordinate
functions are homogeneous coordinates (`Functoriality.Geometry.AttractorAffineSpace`). For an affine group scheme on
which `𝔾ₘ` acts by conjugation they come from the coefficients of the universal conjugation
(`Functoriality.Geometry.AttractorConjugation`). So the argument is needed only once.

## Main results

* `HomogeneousCoordinates.mem_fixedPoints_iff`, `mem_range_attractor_iff`, `mem_range_repeller_iff`: a point lies in
  `X⁰`, in the image of `X⁺` and in the image of `X⁻` if and only if its coordinates of degree `≠ 0`, `< 0` and `> 0`
  vanish.
* `HomogeneousCoordinates.mono_attractor_toSpace`, `mono_repeller_toSpace`: the maps from `X⁺` and `X⁻` to `X` are
  monomorphisms.
* `HomogeneousCoordinates.attractor_appTop_zero`, `repeller_appTop_zero`: the maps from `X⁺` and `X⁻` to `X⁰` keep the
  coordinates of degree `0` and replace the others by `0`.
* `HomogeneousCoordinates.diagram`: monomorphisms to `X` whose points satisfy these equations represent the three
  functors.
* `HomogeneousCoordinates.isPullback`: the fixed points are the intersection of the attractor and the repeller.

*Proof.* Let `φ : 𝔸¹ × T ⟶ X` be equivariant. On `𝔾ₘ × T` we have `f_j(φ(λ, t)) = λ ^ (d j) f_j(φ(1, t))`. For
`d j = -n < 0` this says that `aⁿ f_j(φ(a, t)) = f_j(φ(1, t))` on `𝔾ₘ × T`, hence on `𝔸¹ × T`, because functions on
`𝔸¹ × T` are determined by their restriction to `𝔾ₘ × T`. For `a = 0` we get `f_j(φ(1, t)) = 0`. Conversely, the
second condition gives the extension of the map `(λ, t) ↦ λ · x(t)` to `𝔸¹ × T`, for `a` the coordinate function of
the affine line. The repeller is treated at the same time, with the inclusion `λ ↦ λ⁻¹` of `𝔾ₘ` in the affine line.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.GroupScheme
open scoped MonObj

universe u

namespace Functoriality

open PresheafAction

variable {S : Scheme.{u}}

/-- **Homogeneous coordinates** of degrees `d j` on a scheme `X` with an action of `𝔾ₘ`: homogeneous functions `f j`
on `X` that separate the points, such that a point whose coordinates of negative degree vanish can be multiplied by
every function `a`, also if `a` is not a unit, and likewise for the opposite signs. -/
structure HomogeneousCoordinates (X : Over S) [ModObj (Gm S).X X] {J : Type*} (f : J → Γ(X.left, ⊤)) (d : J → ℤ) :
    Prop where
  /-- The function `f j` is homogeneous of degree `d j`. -/
  smul ⦃T : Over S⦄ (g : T ⟶ (Gm S).X) (x : T ⟶ X) (j : J) :
    (g • x).left.appTop (f j) = ↑(Gm.pointsMulEquiv T g ^ d j) * x.left.appTop (f j)
  /-- The functions separate the points of `X`. -/
  ext ⦃T : Over S⦄ {x y : T ⟶ X} (h : ∀ j, x.left.appTop (f j) = y.left.appTop (f j)) : x = y
  /-- A point `x` whose coordinates of degree `< 0` vanish can be multiplied by a function `a`: there is a point with
  the coordinates `a ^ (d j) * f j (x)`. -/
  exists_pow ⦃T : Over S⦄ (a : Γ(T.left, ⊤)) (x : T ⟶ X) (hx : ∀ j, d j < 0 → x.left.appTop (f j) = 0) :
    ∃ y : T ⟶ X, ∀ j, y.left.appTop (f j) = a ^ (d j).toNat * x.left.appTop (f j)
  /-- A point `x` whose coordinates of degree `> 0` vanish can be multiplied by the inverse of a function `a`: there
  is a point with the coordinates `a ^ (-d j) * f j (x)`. -/
  exists_pow_neg ⦃T : Over S⦄ (a : Γ(T.left, ⊤)) (x : T ⟶ X) (hx : ∀ j, 0 < d j → x.left.appTop (f j) = 0) :
    ∃ y : T ⟶ X, ∀ j, y.left.appTop (f j) = a ^ (-d j).toNat * x.left.appTop (f j)

/-- Functions pull back along a composite in two steps. -/
private theorem appTop_comp {X T T' : Over S} (t : T' ⟶ T) (x : T ⟶ X) (b : Γ(X.left, ⊤)) :
    (t ≫ x).left.appTop b = t.left.appTop (x.left.appTop b) :=
  rfl

/-- The two cases `χ(λ) = λ ^ ε` of an embedding `χ` of `𝔾ₘ` in the affine line, for a sign `ε`: `ε = 1` for the
attractor and `ε = -1` for the repeller. Functions on `𝔸¹ × T` are determined by their pullback to `𝔾ₘ × T` along
`χ`. -/
private structure IsSign (χ : (Gm S).X ⟶ affineLine S) (ε : ℤ) : Prop where
  /-- The number `ε` is a sign. -/
  mul_self : ε * ε = 1
  /-- On points the map `χ` is `λ ↦ λ ^ ε`. -/
  pointsEquiv_comp ⦃T : Over S⦄ (g : T ⟶ (Gm S).X) :
    affineLine.pointsEquiv T (g ≫ χ) = ↑(Gm.pointsMulEquiv T g ^ ε)
  /-- Functions on `𝔸¹ × T` are determined by their pullback along `χ`. -/
  function_ext ⦃T : Over S⦄ {F F' : Γ((affineLine S ⊗ T).left, ⊤)}
    (h : (χ ▷ T).left.appTop F = (χ ▷ T).left.appTop F') : F = F'

/-- The inclusion of `𝔾ₘ` in the affine line has the sign `1`. -/
private theorem isSign_one : IsSign (gmInclusion S) 1 where
  mul_self := by simp
  pointsEquiv_comp T g := by rw [affineLine.pointsEquiv_comp_gmInclusion, zpow_one]
  function_ext _ _ _ := affineLine.function_ext

/-- The map `λ ↦ λ⁻¹` from `𝔾ₘ` to the affine line has the sign `-1`. -/
private theorem isSign_neg_one : IsSign (ι[(Gm S).X] ≫ gmInclusion S) (-1) where
  mul_self := by simp
  pointsEquiv_comp T g := by
    rw [← Category.assoc, ← Hom.inv_def, affineLine.pointsEquiv_comp_gmInclusion, map_inv, zpow_neg_one]
  function_ext T F F' h := affineLine.function_ext <| by
    have := congrArg (ι[(Gm S).X] ▷ T).left.appTop h
    simpa only [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← comp_whiskerRight,
      GrpObj.inv_comp_inv_assoc] using this

namespace IsSign

variable {X T : Over S} [ModObj (Gm S).X X] {J : Type*} {f : J → Γ(X.left, ⊤)} {d : J → ℤ}
  {χ : (Gm S).X ⟶ affineLine S} {ε : ℤ} {φ : affineLine S ⊗ T ⟶ X}

/-- The values of an equivariant map on `𝔾ₘ × T`: `f_j(φ(χ(λ), t)) = λ ^ (d j) f_j(φ(1, t))`. -/
private theorem appTop_whiskerRight (hf : HomogeneousCoordinates X f d)
    (hφ : φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T)) (j : J) :
    (χ ▷ T).left.appTop (φ.left.appTop (f j)) =
      ↑(Gm.pointsMulEquiv _ (fst (Gm S).X T) ^ d j) * (snd (Gm S).X T ≫ lift 1 (𝟙 T) ≫ φ).left.appTop (f j) := by
  have : χ ▷ T ≫ φ = fst (Gm S).X T • (snd (Gm S).X T ≫ lift 1 (𝟙 T) ≫ φ) := by
    rw [show χ ▷ T = lift (fst _ T ≫ χ) (snd _ T) by ext <;> simp]
    exact equivariantMaps.map_lift_comp (yoneda.obj X) χ ⟨φ, hφ⟩ (fst _ T) (snd _ T)
  rw [← hf.smul, ← this]
  rfl

/-- The coordinate `f_j` of `φ(1, t)` vanishes, if its degree does not allow it to extend from `𝔾ₘ` to `𝔸¹`. -/
private theorem appTop_one (hχ : IsSign χ ε) (hf : HomogeneousCoordinates X f d)
    (hφ : φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T)) {j : J} (hj : ε * d j < 0) :
    (lift 1 (𝟙 T) ≫ φ).left.appTop (f j) = 0 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hj.le)
  -- `aⁿ f_j(φ(a, t)) = f_j(φ(1, t))` on `𝔾ₘ × T`, hence on `𝔸¹ × T`
  have key : affineLine.coord T ^ n * φ.left.appTop (f j) =
      (snd (affineLine S) T).left.appTop ((lift 1 (𝟙 T) ≫ φ).left.appTop (f j)) := by
    refine hχ.function_ext ?_
    rw [map_mul, map_pow, ← affineLine.pointsEquiv_comp, whiskerRight_fst, hχ.pointsEquiv_comp,
      appTop_whiskerRight hf hφ, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add, show ε * n + d j = 0 by linear_combination (-ε) * hn - d j * hχ.mul_self, zpow_zero, Units.val_one,
      one_mul, ← appTop_comp, ← appTop_comp, whiskerRight_snd]
  -- evaluate at `a = 0`
  have := congrArg (lift (0 : T ⟶ affineLine S) (𝟙 T)).left.appTop key
  rw [map_mul, map_pow, affineLine.appTop_coord, map_zero, zero_pow (by omega), zero_mul, ← appTop_comp, ← appTop_comp,
    lift_snd, Category.id_comp] at this
  exact this.symm

/-- The coordinates of an equivariant map: `f_j(φ(a, t)) = a ^ (ε * d j) f_j(φ(1, t))`. -/
private theorem appTop_eq (hχ : IsSign χ ε) (hf : HomogeneousCoordinates X f d)
    (hφ : φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T)) (j : J) :
    φ.left.appTop (f j) = affineLine.coord T ^ (ε * d j).toNat *
      (snd (affineLine S) T ≫ lift 1 (𝟙 T) ≫ φ).left.appTop (f j) := by
  refine hχ.function_ext ?_
  rw [map_mul, map_pow, ← affineLine.pointsEquiv_comp, whiskerRight_fst, hχ.pointsEquiv_comp,
    appTop_whiskerRight hf hφ, ← appTop_comp, whiskerRight_snd_assoc]
  obtain hj | hj := lt_or_ge (ε * d j) 0
  · rw [appTop_comp, hχ.appTop_one hf hφ hj, map_zero, mul_zero, mul_zero]
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg hj, ← mul_assoc ε ε, hχ.mul_self,
      one_mul]

/-- The coordinates of the value of an equivariant map at `0`. -/
private theorem appTop_zero (hχ : IsSign χ ε) (hf : HomogeneousCoordinates X f d)
    (hφ : φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T)) (j : J) :
    (lift 0 (𝟙 T) ≫ φ).left.appTop (f j) = if d j = 0 then (lift 1 (𝟙 T) ≫ φ).left.appTop (f j) else 0 := by
  rw [appTop_comp, hχ.appTop_eq hf hφ, map_mul, map_pow, affineLine.appTop_coord, map_zero, ← appTop_comp,
    lift_snd_assoc, Category.id_comp]
  split_ifs with hj
  · rw [hj, mul_zero, Int.toNat_zero, pow_zero, one_mul]
  · obtain h | h := lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul_eq_one hχ.mul_self) hj)
    · rw [hχ.appTop_one hf hφ h, mul_zero]
    · rw [zero_pow (by omega), zero_mul]

/-- A point whose coordinates of the wrong sign vanish extends to an equivariant map. -/
private theorem exists_mem (hχ : IsSign χ ε) (hf : HomogeneousCoordinates X f d) (x : T ⟶ X)
    (hx : ∀ j, ε * d j < 0 → x.left.appTop (f j) = 0) :
    ∃ φ ∈ (equivariantMaps (yoneda.obj X) χ).obj (op T), lift 1 (𝟙 T) ≫ φ = x := by
  have hx' {T' : Over S} (t : T' ⟶ T) (j : J) (hj : ε * d j < 0) : (t ≫ x).left.appTop (f j) = 0 := by
    rw [appTop_comp, hx j hj, map_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : affineLine S ⊗ T ⟶ X, ∀ j, φ.left.appTop (f j) =
      affineLine.coord T ^ (ε * d j).toNat * (snd (affineLine S) T ≫ x).left.appTop (f j) := by
    obtain rfl | rfl := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one ε hχ.mul_self)
    · simpa only [one_mul] using hf.exists_pow (affineLine.coord T) (snd _ T ≫ x) fun j hj ↦ hx' _ j (by omega)
    · simpa only [neg_one_mul] using hf.exists_pow_neg (affineLine.coord T) (snd _ T ≫ x) fun j hj ↦ hx' _ j (by omega)
  -- the coordinates of `φ(a, t)`
  have key {T' : Over S} (a : T' ⟶ affineLine S) (t : T' ⟶ T) (j : J) : (lift a t ≫ φ).left.appTop (f j) =
      affineLine.pointsEquiv _ a ^ (ε * d j).toNat * (t ≫ x).left.appTop (f j) := by
    rw [appTop_comp, hφ, map_mul, map_pow, affineLine.appTop_coord, ← appTop_comp, lift_snd_assoc]
  refine ⟨φ, fun T' g a t ↦ hf.ext fun j ↦ ?_, hf.ext fun j ↦ ?_⟩
  · refine (key _ _ j).trans (Eq.trans ?_ (hf.smul g _ j).symm)
    refine Eq.trans ?_ (congrArg _ (key a t j).symm)
    obtain hj | hj := lt_or_ge (ε * d j) 0
    · rw [hx' _ j hj, mul_zero, mul_zero, mul_zero]
    · rw [map_mul, hχ.pointsEquiv_comp, mul_pow, mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
        Int.toNat_of_nonneg hj, ← mul_assoc ε ε, hχ.mul_self, one_mul]
  · rw [key, map_one, one_pow, one_mul, Category.id_comp]

end IsSign

namespace HomogeneousCoordinates

variable {X : Over S} [ModObj (Gm S).X X] {J : Type*} {f : J → Γ(X.left, ⊤)} {d : J → ℤ}
  (hf : HomogeneousCoordinates X f d) {T : Over S}

include hf

/-- **The fixed points in homogeneous coordinates**: all coordinates of degree `≠ 0` vanish. -/
theorem mem_fixedPoints_iff {x : T ⟶ X} :
    x ∈ (fixedPoints (Gm S).X (yoneda.obj X)).obj (op T) ↔ ∀ j, d j ≠ 0 → x.left.appTop (f j) = 0 := by
  refine ⟨fun h j hj ↦ ?_, fun h T' t g ↦ hf.ext fun j ↦ (hf.smul g (t ≫ x) j).trans ?_⟩
  · -- the constant map with value `x` is equivariant, and its values at `0` and `1` agree
    have h0 := isSign_one.appTop_zero hf ((equivariantMaps.const (yoneda.obj X) (gmInclusion S)).app (op T) ⟨x, h⟩).2 j
    have key (a : T ⟶ affineLine S) : lift a (𝟙 T) ≫ (yoneda.obj X).map (snd (affineLine S) T).op x = x :=
      (lift_snd_assoc _ _ x).trans (Category.id_comp x)
    simpa only [equivariantMaps.const_app, key, hj, ite_false] using h0
  · obtain hj | hj := eq_or_ne (d j) 0
    · rw [hj, zpow_zero, Units.val_one, one_mul]
      rfl
    · change _ = (t ≫ x).left.appTop (f j)
      rw [appTop_comp, h j hj, map_zero, mul_zero]

/-- **The attractor in homogeneous coordinates**: a point `x` lies in the image of `X⁺ → X` if and only if its
coordinates of degree `< 0` vanish. -/
theorem mem_range_attractor_iff {x : T ⟶ X} :
    x ∈ Set.range ((attractor.toSpace (yoneda.obj X)).app (op T)) ↔ ∀ j, d j < 0 → x.left.appTop (f j) = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, rfl⟩ j hj
    exact isSign_one.appTop_one hf φ.2 (by omega)
  · obtain ⟨φ, hφ, h1⟩ := isSign_one.exists_mem hf x fun j hj ↦ h j (by omega)
    exact ⟨⟨φ, hφ⟩, h1⟩

/-- **The repeller in homogeneous coordinates**: a point `x` lies in the image of `X⁻ → X` if and only if its
coordinates of degree `> 0` vanish. -/
theorem mem_range_repeller_iff {x : T ⟶ X} :
    x ∈ Set.range ((repeller.toSpace (yoneda.obj X)).app (op T)) ↔ ∀ j, 0 < d j → x.left.appTop (f j) = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, rfl⟩ j hj
    exact isSign_neg_one.appTop_one hf φ.2 (by omega)
  · obtain ⟨φ, hφ, h1⟩ := isSign_neg_one.exists_mem hf x fun j hj ↦ h j (by omega)
    exact ⟨⟨φ, hφ⟩, h1⟩

/-- The coordinates of a point of the attractor, that is, of an equivariant map `φ : 𝔸¹ × T ⟶ X`:
`f_j(φ(a, t)) = a ^ (d j) f_j(φ(1, t))`. -/
theorem attractor_appTop {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (attractor (yoneda.obj X)).obj (op T)) (j : J) :
    φ.left.appTop (f j) =
      affineLine.coord T ^ (d j).toNat * (snd (affineLine S) T ≫ lift 1 (𝟙 T) ≫ φ).left.appTop (f j) :=
  (isSign_one.appTop_eq hf hφ j).trans <| by rw [one_mul]

/-- The coordinates of a point of the repeller, that is, of an equivariant map `φ : 𝔸¹ × T ⟶ X` for the inverse action
on the affine line: `f_j(φ(a, t)) = a ^ (-d j) f_j(φ(1, t))`. -/
theorem repeller_appTop {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (repeller (yoneda.obj X)).obj (op T)) (j : J) :
    φ.left.appTop (f j) =
      affineLine.coord T ^ (-d j).toNat * (snd (affineLine S) T ≫ lift 1 (𝟙 T) ≫ φ).left.appTop (f j) :=
  (isSign_neg_one.appTop_eq hf hφ j).trans <| by rw [neg_one_mul]

/-- **The map `q⁺ : X⁺ → X⁰` in homogeneous coordinates.** For a point `φ : 𝔸¹ × T ⟶ X` of the attractor the value at
`0` has the same coordinates of degree `0` as the value at `1`, and its other coordinates vanish. -/
theorem attractor_appTop_zero {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (attractor (yoneda.obj X)).obj (op T)) (j : J) :
    (lift 0 (𝟙 T) ≫ φ).left.appTop (f j) = if d j = 0 then (lift 1 (𝟙 T) ≫ φ).left.appTop (f j) else 0 :=
  isSign_one.appTop_zero hf hφ j

/-- **The map `q⁻ : X⁻ → X⁰` in homogeneous coordinates.** For a point `φ : 𝔸¹ × T ⟶ X` of the repeller the value at
`0` has the same coordinates of degree `0` as the value at `1`, and its other coordinates vanish. -/
theorem repeller_appTop_zero {φ : affineLine S ⊗ T ⟶ X} (hφ : φ ∈ (repeller (yoneda.obj X)).obj (op T)) (j : J) :
    (lift 0 (𝟙 T) ≫ φ).left.appTop (f j) = if d j = 0 then (lift 1 (𝟙 T) ≫ φ).left.appTop (f j) else 0 :=
  isSign_neg_one.appTop_zero hf hφ j

/-- The map `X⁺ → X` is injective. -/
theorem attractor_toSpace_injective (T : Over S) :
    Function.Injective ((attractor.toSpace (yoneda.obj X)).app (op T)) := fun φ ψ h ↦
  Subtype.ext <| hf.ext fun j ↦ (hf.attractor_appTop φ.2 j).trans <| Eq.trans (by
    rw [show lift 1 (𝟙 T) ≫ φ.1 = lift 1 (𝟙 T) ≫ ψ.1 from h]) (hf.attractor_appTop ψ.2 j).symm

/-- The map `X⁻ → X` is injective. -/
theorem repeller_toSpace_injective (T : Over S) :
    Function.Injective ((repeller.toSpace (yoneda.obj X)).app (op T)) := fun φ ψ h ↦
  Subtype.ext <| hf.ext fun j ↦ (hf.repeller_appTop φ.2 j).trans <| Eq.trans (by
    rw [show lift 1 (𝟙 T) ≫ φ.1 = lift 1 (𝟙 T) ≫ ψ.1 from h]) (hf.repeller_appTop ψ.2 j).symm

/-- The map `X⁺ → X` is a monomorphism of functors. -/
theorem mono_attractor_toSpace : Mono (attractor.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((attractor.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (hf.attractor_toSpace_injective T.unop)
  NatTrans.mono_of_mono_app _

/-- The map `X⁻ → X` is a monomorphism of functors. -/
theorem mono_repeller_toSpace : Mono (repeller.toSpace (yoneda.obj X)) :=
  have (T : (Over S)ᵒᵖ) : Mono ((repeller.toSpace (yoneda.obj X)).app T) :=
    (mono_iff_injective _).2 (hf.repeller_toSpace_injective T.unop)
  NatTrans.mono_of_mono_app _

/-! ### Representing schemes -/

section Diagram

variable (D : HyperbolicDiagram X)

/-- A point of `X` factors through `X⁰` if and only if its coordinates of degree `≠ 0` vanish. -/
theorem exists_comp_incl_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.incl = x) ↔ ∀ j, d j ≠ 0 → x.left.appTop (f j) = 0 :=
  D.exists_comp_incl_eq_iff.trans hf.mem_fixedPoints_iff

/-- A point of `X` factors through `X⁺` if and only if its coordinates of degree `< 0` vanish. -/
theorem exists_comp_pPlus_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.pPlus = x) ↔ ∀ j, d j < 0 → x.left.appTop (f j) = 0 :=
  D.exists_comp_pPlus_eq_iff.trans hf.mem_range_attractor_iff

/-- A point of `X` factors through `X⁻` if and only if its coordinates of degree `> 0` vanish. -/
theorem exists_comp_pMinus_eq_iff {x : T ⟶ X} :
    (∃ y, y ≫ D.pMinus = x) ↔ ∀ j, 0 < d j → x.left.appTop (f j) = 0 :=
  D.exists_comp_pMinus_eq_iff.trans hf.mem_range_repeller_iff

/-- The morphism `q⁺ : X⁺ ⟶ X⁰` keeps the coordinates of degree `0` and replaces the others by `0`. -/
theorem comp_qPlus_incl_appTop (y : T ⟶ D.attr) (j : J) :
    (y ≫ D.qPlus ≫ D.incl).left.appTop (f j) = if d j = 0 then (y ≫ D.pPlus).left.appTop (f j) else 0 := by
  rw [D.comp_qPlus_incl, D.comp_pPlus]
  exact hf.attractor_appTop_zero (D.attrRepr.homEquiv y).2 j

/-- The morphism `q⁻ : X⁻ ⟶ X⁰` keeps the coordinates of degree `0` and replaces the others by `0`. -/
theorem comp_qMinus_incl_appTop (y : T ⟶ D.rep) (j : J) :
    (y ≫ D.qMinus ≫ D.incl).left.appTop (f j) = if d j = 0 then (y ≫ D.pMinus).left.appTop (f j) else 0 := by
  rw [D.comp_qMinus_incl, D.comp_pMinus]
  exact hf.repeller_appTop_zero (D.repRepr.homEquiv y).2 j

/-- **The fixed points are the intersection of the attractor and the repeller** for a scheme with homogeneous
coordinates. -/
theorem isPullback : IsPullback D.sPlus D.sMinus D.pPlus D.pMinus := by
  have := hf.mono_attractor_toSpace
  have := hf.mono_repeller_toSpace
  have w : D.sPlus ≫ D.pPlus = D.sMinus ≫ D.pMinus := by rw [D.sPlus_pPlus, D.sMinus_pMinus]
  have key (s : PullbackCone D.pPlus D.pMinus) : ∃ y, y ≫ D.incl = s.fst ≫ D.pPlus :=
    (hf.exists_comp_incl_eq_iff D).2 fun j hj ↦ (lt_or_gt_of_ne hj).elim
      ((hf.exists_comp_pPlus_eq_iff D).1 ⟨_, rfl⟩ j) ((hf.exists_comp_pMinus_eq_iff D).1 ⟨_, s.condition.symm⟩ j)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s ↦ (key s).choose) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h _ ↦ ?_⟩⟩
  · rw [← cancel_mono D.pPlus, Category.assoc, D.sPlus_pPlus, (key s).choose_spec]
  · rw [← cancel_mono D.pMinus, Category.assoc, D.sMinus_pMinus, (key s).choose_spec, s.condition]
  · rw [← cancel_mono D.incl, (key s).choose_spec, ← D.sPlus_pPlus, reassoc_of% h]

end Diagram

section OfMono

variable {Z₀ Z₁ Z₂ : Over S} (i : Z₀ ⟶ X) (p : Z₁ ⟶ X) (q : Z₂ ⟶ X) [Mono i] [Mono p] [Mono q]
  (hi : ∀ ⦃T : Over S⦄ (x : T ⟶ X), (∃ y, y ≫ i = x) ↔ ∀ j, d j ≠ 0 → x.left.appTop (f j) = 0)
  (hp : ∀ ⦃T : Over S⦄ (x : T ⟶ X), (∃ y, y ≫ p = x) ↔ ∀ j, d j < 0 → x.left.appTop (f j) = 0)
  (hq : ∀ ⦃T : Over S⦄ (x : T ⟶ X), (∃ y, y ≫ q = x) ↔ ∀ j, 0 < d j → x.left.appTop (f j) = 0)

include hi hp hq

/-- **Representing schemes in homogeneous coordinates.** Three monomorphisms to `X` represent the fixed points, the
attractor and the repeller, if their points are those whose coordinates of degree `≠ 0`, `< 0` and `> 0` vanish. -/
noncomputable def diagram : HyperbolicDiagram X :=
  haveI := hf.mono_attractor_toSpace
  haveI := hf.mono_repeller_toSpace
  .ofMono i p q (fun _ x ↦ hf.mem_fixedPoints_iff.trans (hi x).symm)
    (fun _ x ↦ hf.mem_range_attractor_iff.trans (hp x).symm) (fun _ x ↦ hf.mem_range_repeller_iff.trans (hq x).symm)

/-- In the diagram `HomogeneousCoordinates.diagram` the inclusion of the fixed points is the given morphism `i`. -/
theorem diagram_incl : (hf.diagram i p q hi hp hq).incl = i :=
  have := hf.mono_attractor_toSpace
  have := hf.mono_repeller_toSpace
  HyperbolicDiagram.ofMono_incl i p q _ _ _

/-- In the diagram `HomogeneousCoordinates.diagram` the morphism `p⁺` is the given morphism `p`. -/
theorem diagram_pPlus : (hf.diagram i p q hi hp hq).pPlus = p :=
  have := hf.mono_attractor_toSpace
  have := hf.mono_repeller_toSpace
  HyperbolicDiagram.ofMono_pPlus i p q _ _ _

/-- In the diagram `HomogeneousCoordinates.diagram` the morphism `p⁻` is the given morphism `q`. -/
theorem diagram_pMinus : (hf.diagram i p q hi hp hq).pMinus = q :=
  have := hf.mono_attractor_toSpace
  have := hf.mono_repeller_toSpace
  HyperbolicDiagram.ofMono_pMinus i p q _ _ _

end OfMono

end HomogeneousCoordinates

end Functoriality
