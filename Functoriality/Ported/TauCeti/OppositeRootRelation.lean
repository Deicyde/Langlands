/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
import TauCeti.Algebra.Group.OneParameterGauss

/-!
# The relation of `SL₂` on points

For two homomorphisms `x`, `y : 𝔾ₐ → G` and a cocharacter `l` of an affine group (or monoid) `G`, the predicate
`BialgHom.HasOppositeRootRelation x y l a` asks for the relation with constant `a`

`x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + a u v` is a unit,

on points with values in the ring of `a`. For the two root groups of `SL₂` and the diagonal cocharacter this is the
product of two elementary matrices, and the constant is `1`. The relation with constant `1` is the last field of
`TauCeti.SplitMaximalTorus.RootGroups`.

`BialgHom.OppositeRootRelationAt` allows an extra factor on the last parameter, for a single triple `(u, v, p)`. The
equations make sense over commutative semirings of values.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`58c8fb57844d6e72b242340b412a83c4f991e3bb`, files `TauCeti/Algebra/AlgebraicGroup/OppositeRootRelation.lean` and
`TauCeti/Algebra/AlgebraicGroup/AdditiveGroup/Map.lean`. These files are newer than the version of TauCeti that this
project uses. The statements and proofs are the original ones, in the namespace of this project; lemmas that the project
does not need are left out. This file can be deleted when the project moves to a version of TauCeti with
`BialgHom.HasOppositeRootRelation`.

## Main results

* `BialgHom.hasOppositeRootRelation_one_iff`: the relation with constant `1`, as in `SL₂`.
* `BialgHom.HasOppositeRootRelation.symm`: over a commutative ring of values, the relation with `x` and `y` exchanged
  and `l` replaced by its opposite.
* `BialgHom.OppositeRootRelationAt.of_localizationAway`: the equation for the variables over
  `B[U, V][(1 + a U V)⁻¹]` gives it for all parameters in every `B`-algebra.
-/

public section

open TauCeti TauCeti.AdditiveGroup TauCeti.Cocharacter WithConv

universe u v

namespace Functoriality

/-- A homomorphism from the additive group is natural in the ring of values: a homomorphism `f` of rings of values takes
the point with parameter `a` to the point with parameter `f a`. -/
theorem BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm {R H A B : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (φ : H →ₐc[R] SymmetricAlgebra R R) (f : A →ₐ[R] B) (a : A) :
    AlgHom.mapValue f (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd a))) =
      BialgHom.mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (f a))) := by
  rw [← BialgHom.mapDomain_mapValue_apply, mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd]

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

section Relation

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
variable {A B : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

/-- The relation of `SL₂` between two homomorphisms `x`, `y : 𝔾ₐ → G` and a cocharacter `l`, with constant `a`: on
points with values in the ring of `a`, `x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + a u v` is a unit. -/
def BialgHom.HasOppositeRootRelation (x y : H →ₐc[R] SymmetricAlgebra R R)
    (l : H →ₐc[R] LaurentPolynomial R) (a : A) : Prop :=
  ∀ (u v : A) (p : Aˣ), (p : A) = 1 + a * (u * v) →
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u)))

/-- The relation of `SL₂` with constant `a`, spelled out on points. -/
theorem BialgHom.hasOppositeRootRelation_iff {a : A} :
    BialgHom.HasOppositeRootRelation x y l a ↔ ∀ (u v : A) (p : Aˣ), (p : A) = 1 + a * (u * v) →
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
          y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u))) :=
  .rfl

/-- The relation with constant `1` is the one between the two root groups of `SL₂`: `x(u) y(v) = y(v / p) l(p) x(u / p)`
whenever `p = 1 + u v` is a unit. -/
theorem BialgHom.hasOppositeRootRelation_one_iff :
    BialgHom.HasOppositeRootRelation x y l (1 : A) ↔ ∀ (u v : A) (p : Aˣ), (p : A) = 1 + u * v →
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
          y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u))) := by
  simp only [BialgHom.hasOppositeRootRelation_iff, one_mul]

/-- The relation of `SL₂` is preserved by homomorphisms of monoids. -/
theorem BialgHom.HasOppositeRootRelation.comp {H' : Type*} [Semiring H'] [Bialgebra R H'] {a : A}
    (h : BialgHom.HasOppositeRootRelation x y l a) (f : H' →ₐc[R] H) :
    BialgHom.HasOppositeRootRelation (x.comp f) (y.comp f) (l.comp f) a := by
  rw [BialgHom.hasOppositeRootRelation_iff] at h ⊢
  intro u v p hp
  simpa only [BialgHom.mapDomain_comp, pointsHom_apply, MonoidHom.comp_apply, map_mul] using
    congrArg f.mapDomain (h u v p hp)

/-- The equation `x(u) y(v) = y(v / p) l(p) x(ρ u / p)` for a single unit `p`. -/
def BialgHom.OppositeRootRelationAt (x y : H →ₐc[R] SymmetricAlgebra R R)
    (l : H →ₐc[R] LaurentPolynomial R) (ρ u v : A) (p : Aˣ) : Prop :=
  x⟪u⟫ * y⟪v⟫ = y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫

/-- The pointwise relation with scalar `ρ`, spelled out on points. -/
theorem BialgHom.oppositeRootRelationAt_iff {ρ u v : A} {p : Aˣ} :
    BialgHom.OppositeRootRelationAt x y l ρ u v p ↔
      x⟪u⟫ * y⟪v⟫ = y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫ :=
  .rfl

/-- The right-hand side of `OppositeRootRelationAt` is natural in the ring of values. -/
private theorem mapValue_rel_right (χ : A →ₐ[R] B) (ρ u v : A) (p : Aˣ) :
    AlgHom.mapValue χ (y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫) =
      y⟪↑(Units.map χ.toMonoidHom p)⁻¹ * χ v⟫ * pointsHom B l (Units.map χ.toMonoidHom p) *
        x⟪χ ρ * (↑(Units.map χ.toMonoidHom p)⁻¹ * χ u)⟫ := by
  have hp : χ ↑p⁻¹ = ↑(Units.map χ.toMonoidHom p)⁻¹ := by simp [Units.coe_map_inv]
  simp only [map_mul, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, mapValue_pointsHom, hp]

/-- The equation holds after every change of the ring of values. -/
theorem BialgHom.OppositeRootRelationAt.map {ρ u v : A} {p : Aˣ}
    (h : BialgHom.OppositeRootRelationAt x y l ρ u v p) (χ : A →ₐ[R] B) :
    BialgHom.OppositeRootRelationAt x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p) := by
  rw [BialgHom.OppositeRootRelationAt] at h ⊢
  have h' := congrArg (AlgHom.mapValue χ) h
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm] at h'

/-- The equation can be checked after an injective change of the ring of values. -/
theorem BialgHom.OppositeRootRelationAt.of_map {ρ u v : A} {p : Aˣ} {χ : A →ₐ[R] B} (hχ : Function.Injective χ)
    (h : BialgHom.OppositeRootRelationAt x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p)) :
    BialgHom.OppositeRootRelationAt x y l ρ u v p := by
  rw [BialgHom.OppositeRootRelationAt] at h ⊢
  apply AlgHom.mapValue_injective hχ
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm]

/-- The equation for the variables `U`, `V` over `B[U, V][(1 + a U V)⁻¹]` gives it for all parameters in every
`B`-algebra. -/
theorem BialgHom.OppositeRootRelationAt.of_localizationAway {a ρ : B}
    (h : let s : MvPolynomial (Fin 2) B := 1 + .C a * (.X 0 * .X 1)
      BialgHom.OppositeRootRelationAt x y l (algebraMap B (Localization.Away s) ρ)
        (algebraMap _ _ (.X 0 : MvPolynomial (Fin 2) B))
        (algebraMap _ _ (.X 1 : MvPolynomial (Fin 2) B))
        (IsLocalization.Away.algebraMap_isUnit s).unit)
    (φ : B →ₐ[R] A) {u v : A} {p : Aˣ} (hp : (p : A) = 1 + φ a * (u * v)) :
    BialgHom.OppositeRootRelationAt x y l (φ ρ) u v p := by
  extract_lets s at h
  have hs : MvPolynomial.aevalTower φ ![u, v] s = (p : A) := by simp [s, hp]
  -- Specialize `(U, V)` to `(u, v)`.
  let χ : Localization.Away s →ₐ[R] A := IsLocalization.Away.liftAlgHom s
    (f := MvPolynomial.aevalTower φ ![u, v]) (hs ▸ p.isUnit)
  have hχ (q : MvPolynomial (Fin 2) B) :
      χ (algebraMap _ _ q) = MvPolynomial.aevalTower φ ![u, v] q := by simp [χ]
  convert h.map χ
  · rw [IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away s),
      hχ, MvPolynomial.aevalTower_algebraMap]
  iterate 2 · simp [hχ]
  · ext
    rw [Units.coe_map, IsUnit.unit_spec, ← hs, ← hχ]
    simp

end Relation

section Symm

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The relation of `SL₂` with `x` and `y` exchanged: `y(u) x(v) = x(v / p) l(p)⁻¹ y(u / p)`. -/
theorem BialgHom.HasOppositeRootRelation.symm {a : A} (h : BialgHom.HasOppositeRootRelation x y l a) :
    BialgHom.HasOppositeRootRelation y x l.oppositeCocharacter a := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  let f (z : H →ₐc[R] SymmetricAlgebra R R) : Multiplicative A →* WithConv (H →ₐ[R] A) :=
    z.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom
  have key := map_ofAdd_mul_map_ofAdd_eq_of_map_ofAdd_neg_mul_map_ofAdd_neg_eq
    (x := (f x).toHomUnits) (y := (f y).toHomUnits) (t := (pointsHom A l).toHomUnits)
    (r := v) (s := u) (v := ↑p⁻¹) (m := p) (by
      apply Units.ext
      simpa only [Units.val_mul, MonoidHom.coe_toHomUnits, f, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, mul_comm _ (↑p⁻¹ : A)] using
          BialgHom.hasOppositeRootRelation_iff.mp h (-v) (-u) p (by rw [hp]; ring))
  simpa only [Units.val_mul, MonoidHom.coe_toHomUnits, f, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, mul_comm _ (↑p⁻¹ : A), pointsHom_oppositeCocharacter] using
      congrArg Units.val key

end Symm

end Functoriality
