/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.AttractorAffine
public import Functoriality.Geometry.AttractorCoordinates
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Conjugation
import Functoriality.Geometry.AttractorSeparated
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite

/-!
# Attractors for the conjugation by a cocharacter

Let `G` be a group scheme over `S` and `l : 𝔾ₘ ⟶ G` a homomorphism. Then `𝔾ₘ` acts on the scheme `G` by
`λ · x = l(λ) x l(λ)⁻¹`. This is the action in the dynamic method: the attractor is the subgroup `P(l)` of the `x` for
which `l(λ) x l(λ)⁻¹` has a limit for `λ → 0`, the fixed points are the centralizer `Z(l)` of `l`, the map `q⁺` is the
limit, and its fibre over `1` is the subgroup `U(l)`. This file proves these statements on points, and so compares the
general definitions with TauCeti's dynamic method for affine group schemes. In the affine case it also shows that
TauCeti's closed subgroups `Z(l)` and `P(l)` of `G` represent the fixed points and the attractor.

* For an arbitrary group scheme `G` over a scheme `S` the points of `Z(l)` are described by the condition that they
  commute with `l`, and for separated `G` the points of `P(l)` by the existence of the limit. If `G` is affine over
  `S`, for instance a reductive group scheme over a curve, then the three functors are representable by
  `IsZariskiLocallyLinearizable.nonempty_hyperbolicDiagram` in `Functoriality.Geometry.AttractorLocal`.
* For an affine group scheme `G = Spec H` over `Spec R` TauCeti describes a cocharacter by a homomorphism
  `l : H → R[T;T⁻¹]` of bialgebras, and `P(l)`, `Z(l)` and `U(l)` by subgroups `Cocharacter.parabolic A l`,
  `Cocharacter.levi A l` and `Cocharacter.unipotent A l` of the group `G(A)`, for commutative `R`-algebras `A`. The
  comparison is stated for points over all schemes `T` over `Spec R`, with the algebra `A` of global functions on `T`,
  and also directly for the points with values in an algebra `A`.

*Proof in the affine case.* The function `x ↦ h(l(λ) x l(λ)⁻¹)` on `G` is a Laurent polynomial in `λ` for every
function `h` on `G`. Its coefficients at `λ ^ n`, for all `h` and `n`, are homogeneous coordinates of degree `n` on
`G`, in the sense of `Functoriality.Geometry.AttractorCoordinates`, and TauCeti describes `P(l)` and `Z(l)` by the
vanishing of these coefficients.

## Main definitions

* `conjugationSpace l`: the scheme `G` with the action of `𝔾ₘ` by conjugation through `l`.
* `conjugationSpace.pointsEquiv l T`: the points of `G` as points of `conjugationSpace l`.
* `cocharacterHom l`: the homomorphism `𝔾ₘ ⟶ Spec H` of group schemes of a cocharacter `l : H → R[T;T⁻¹]`.
* `cocharacterHom.diagram l`: the closed subschemes of `Spec H` for TauCeti's Hopf ideals of `Z(l)`, `P(l)` and
  `P(l⁻¹)`, which represent the fixed points, the attractor and the repeller.

## Main results

* `conjugationSpace.smul_pointsEquiv`: the formula `λ · x = l(λ) x l(λ)⁻¹`.
* `conjugationSpace.mem_fixedPoints_iff`, `conjugationSpace.mem_range_attractor_iff`: the fixed points and the
  attractor for an arbitrary and for a separated group scheme.
* `cocharacterHom.mem_fixedPoints_iff`, `cocharacterHom.mem_range_attractor_iff`,
  `cocharacterHom.mem_range_repeller_iff`: the fixed points are `Z(l)`, the attractor is `P(l)`, and the repeller is
  `P(l⁻¹)`, for the opposite cocharacter `l⁻¹`. The versions with the prefix `mapMulEquiv` are for points with values
  in an algebra.
* `cocharacterHom.toFixedPoints_attractor`: the map `q⁺` is TauCeti's `Cocharacter.limit`.
* `cocharacterHom.mem_unipotent_iff`: the fibre of `q⁺` over `1` is `U(l)`.
* `cocharacterHom.diagram_incl`, `cocharacterHom.diagram_pPlus`, `cocharacterHom.diagram_pMinus`: the morphisms from
  the representing schemes to `Spec H` are the closed immersions of the three ideals.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti TauCeti.GroupScheme

universe u

namespace Functoriality

open PresheafAction

noncomputable section

/-! ### Group schemes -/

section GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] (l : (Gm S).X ⟶ G)

/-- The group scheme `G` with the action of `𝔾ₘ` by conjugation through a homomorphism `l : 𝔾ₘ ⟶ G`, that is
`λ · x = l(λ) x l(λ)⁻¹`. The homomorphism is an argument, because it defines the action. The underlying scheme is
`TauCeti.ConjSpace G`, the copy of `G` on which `G` acts by conjugation. -/
@[implicit_reducible]
def conjugationSpace (_ : (Gm S).X ⟶ G) : Over S :=
  ConjSpace G

/-- The action of `𝔾ₘ` is the restriction of the conjugation action of `G` along `l`. -/
instance [IsMonHom l] : ModObj (Gm S).X (conjugationSpace l) :=
  Mod.scalarRestriction l (ConjSpace G)

namespace conjugationSpace

omit [GrpObj G] in
/-- The space `conjugationSpace l` is separated if `G` is separated. -/
instance [IsSeparated G.hom] : IsSeparated (conjugationSpace l).hom := by
  have : IsSeparated (ConjSpace G).hom := by
    rw [← Over.w (ConjSpace.iso G).hom]
    infer_instance
  exact this

omit [GrpObj G] in
/-- The space `conjugationSpace l` is affine if `G` is affine. -/
instance [IsAffine G.left] : IsAffine (conjugationSpace l).left :=
  .of_isIso (ConjSpace.iso G).hom.left

omit [GrpObj G] in
/-- The space `conjugationSpace l` is affine over `S` if `G` is affine over `S`. -/
instance [IsAffineHom G.hom] : IsAffineHom (conjugationSpace l).hom := by
  have : IsAffineHom (ConjSpace G).hom := by
    rw [← Over.w (ConjSpace.iso G).hom]
    infer_instance
  exact this

omit [GrpObj G] in
/-- The space `conjugationSpace l` is locally of finite type over `S` if `G` is locally of finite type over `S`. -/
instance [LocallyOfFiniteType G.hom] : LocallyOfFiniteType (conjugationSpace l).hom := by
  have : LocallyOfFiniteType (ConjSpace G).hom := by
    rw [← Over.w (ConjSpace.iso G).hom]
    infer_instance
  exact this

/-- The points of `G` as points of the space on which `𝔾ₘ` acts by conjugation. -/
def pointsEquiv (T : Over S) : (T ⟶ G) ≃ (T ⟶ conjugationSpace l) :=
  (ConjSpace.iso G).symm.homToEquiv

variable {T : Over S}

omit [GrpObj G] in
/-- The points of `G` are compatible with the change of `T`. -/
theorem comp_pointsEquiv {T' : Over S} (t : T' ⟶ T) (x : T ⟶ G) :
    t ≫ pointsEquiv l T x = pointsEquiv l T' (t ≫ x) :=
  (Category.assoc _ _ _).symm

variable [IsMonHom l]

/-- **The action on points is conjugation**: `λ · x = l(λ) x l(λ)⁻¹`. -/
theorem smul_pointsEquiv (g : T ⟶ (Gm S).X) (x : T ⟶ G) :
    g • pointsEquiv l T x = pointsEquiv l T ((g ≫ l) * x * (g ≫ l)⁻¹) := by
  refine Eq.trans ?_ (ConjSpace.smul_iso_inv (g ≫ l) x)
  rw [Hom.smul_def, Hom.smul_def]
  refine (congrArg _ (Mod.scalarRestriction_smul l (ConjSpace G))).trans ?_
  exact lift_whiskerRight_assoc g _ l _

/-- **The fixed points are the centralizer of `l`**: a point `x` of `G` over `T` is a fixed point if and only if it
commutes with the points `l(λ)` over all `T'` over `T`. -/
theorem mem_fixedPoints_iff {x : T ⟶ G} :
    pointsEquiv l T x ∈ (fixedPoints (Gm S).X (yoneda.obj (conjugationSpace l))).obj (op T) ↔
      ∀ ⦃T' : Over S⦄ (t : T' ⟶ T) (g : T' ⟶ (Gm S).X), Commute (g ≫ l) (t ≫ x) := by
  refine forall_congr' fun T' ↦ forall_congr' fun t ↦ forall_congr' fun g ↦ ?_
  change g • (t ≫ pointsEquiv l T x) = t ≫ pointsEquiv l T x ↔ _
  rw [comp_pointsEquiv, smul_pointsEquiv, (pointsEquiv l T').apply_eq_iff_eq, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- **The attractor is `P(l)`**: for a separated group scheme `G` a point `x` of `G` over `T` lies in the image of the
attractor if and only if `l(λ) x l(λ)⁻¹` has a limit for `λ → 0`, that is, extends from `𝔾ₘ × T` to `𝔸¹ × T`. -/
theorem mem_range_attractor_iff [IsSeparated G.hom] {x : T ⟶ G} :
    pointsEquiv l T x ∈ Set.range ((attractor.toSpace (yoneda.obj (conjugationSpace l))).app (op T)) ↔
      ∃ φ : affineLine S ⊗ T ⟶ G,
        gmInclusion S ▷ T ≫ φ = (fst (Gm S).X T ≫ l) * (snd (Gm S).X T ≫ x) * (fst (Gm S).X T ≫ l)⁻¹ := by
  rw [attractor.mem_range_toSpace_iff, ← (pointsEquiv l _).exists_congr_right]
  refine exists_congr fun φ ↦ ?_
  rw [comp_pointsEquiv, comp_pointsEquiv, smul_pointsEquiv, (pointsEquiv l _).apply_eq_iff_eq]

end conjugationSpace

end GroupScheme

/-! ### Affine group schemes and the dynamic method -/

section Affine

open Cocharacter

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R)
  {T : Over (Spec (.of R))}

/-- The homomorphism `𝔾ₘ ⟶ Spec H` of group schemes over `Spec R` of a cocharacter, which TauCeti describes by a
homomorphism `l : H → R[T;T⁻¹]` of bialgebras. -/
@[no_expose]
def cocharacterHom : (Gm (Spec (.of R))).X ⟶ (Spec (.of H)).asOver (Spec (.of R)) :=
  letI := (Gm (Spec (.of R))).X.hom.sectionsAlgebra ⊤
  (CommHopfAlgCat.schemePointsSectionsMulEquiv H _).symm (pointsHom _ l (Gm.pointsMulEquiv _ (𝟙 _)))

/-- **The homomorphism `cocharacterHom l` on points** is TauCeti's homomorphism `Cocharacter.pointsHom`: a unit `u`
goes to the point `l(u)`. -/
theorem schemePointsSectionsMulEquiv_comp_cocharacterHom (g : T ⟶ (Gm (Spec (.of R))).X) :
    letI := T.hom.sectionsAlgebra ⊤
    CommHopfAlgCat.schemePointsSectionsMulEquiv H T (g ≫ cocharacterHom l) =
      pointsHom Γ(T.left, ⊤) l (Gm.pointsMulEquiv T g) := by
  let := T.hom.sectionsAlgebra ⊤
  let := (Gm (Spec (.of R))).X.hom.sectionsAlgebra ⊤
  have h := CommHopfAlgCat.schemePointsSectionsMulEquiv_precomp g (cocharacterHom l)
  rw [cocharacterHom, MulEquiv.apply_symm_apply] at h
  rw [cocharacterHom]
  refine WithConv.ofConv_injective (h.trans ?_)
  have := congrArg WithConv.ofConv (mapValue_pointsHom
    (Scheme.Hom.appLEₐ (U := ⊤) (V := ⊤) g.left (Over.w g) le_top) l (Gm.pointsMulEquiv _ (𝟙 _)))
  rw [AlgHom.mapValue_apply] at this
  refine this.trans (congrArg (fun u ↦ (pointsHom Γ(T.left, ⊤) l u).ofConv) (Units.ext ?_))
  -- the unit of `g` is the pullback of the universal unit
  have hu := congrArg Units.val (Gm.pointsMulEquiv_naturality g (𝟙 _))
  rw [Category.comp_id] at hu
  exact ((Scheme.Hom.appLEₐ_apply g.left (Over.w g) le_top _).trans
    congr($(g.left.appLE_eq_app (U := ⊤)) _)).trans hu.symm

/-- The morphism `cocharacterHom l` is a homomorphism of group schemes. -/
instance : IsMonHom (cocharacterHom l) where
  one_hom := by
    let := (𝟙_ (Over (Spec (.of R)))).hom.sectionsAlgebra ⊤
    refine (CommHopfAlgCat.schemePointsSectionsMulEquiv H _).injective ?_
    rw [schemePointsSectionsMulEquiv_comp_cocharacterHom, one_eq_one, one_eq_one, map_one, map_one, map_one]
  mul_hom := by
    let := ((Gm (Spec (.of R))).X ⊗ (Gm (Spec (.of R))).X).hom.sectionsAlgebra ⊤
    refine (CommHopfAlgCat.schemePointsSectionsMulEquiv H _).injective ?_
    rw [schemePointsSectionsMulEquiv_comp_cocharacterHom, mul_eq_mul, mul_eq_mul, map_mul, map_mul, comp_mul, map_mul,
      tensorHom_fst, tensorHom_snd, schemePointsSectionsMulEquiv_comp_cocharacterHom,
      schemePointsSectionsMulEquiv_comp_cocharacterHom]

/-- The space on which `𝔾ₘ` acts by conjugation is affine for `G = Spec H`. -/
instance : IsAffine (conjugationSpace (cocharacterHom l)).left :=
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of R))).left := inferInstanceAs (IsAffine (Spec (.of H)))
  inferInstance

variable (H T) in
/-- The points of the group scheme `Spec H` over `T`, as points of the dynamic method: TauCeti defines the dynamic
subgroups as subgroups of the group of homomorphisms from `H` to a commutative `R`-algebra, here the global functions
on `T`. -/
private abbrev toConvPoint (x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI := T.hom.sectionsAlgebra ⊤; WithConv (H →ₐ[R] Γ(T.left, ⊤)) :=
  letI := T.hom.sectionsAlgebra ⊤
  CommHopfAlgCat.schemePointsSectionsMulEquiv H T x

/-- The coordinate of `Spec H` of degree `n` that a function `h` on `Spec H` defines: the coefficient of `λ ^ n` in the
function `h(l(λ) x l(λ)⁻¹)` of `x`. -/
private def coordinate (p : H × ℤ) : Γ((conjugationSpace (cocharacterHom l)).left, ⊤) :=
  (ConjSpace.iso ((Spec (.of H)).asOver (Spec (.of R)))).hom.left.appTop
    ((Scheme.ΓSpecIso (.of H)).inv ((conjugationAlgHom l p.1).coeff p.2))

/-- The coordinates of a point. -/
private theorem appTop_coordinate (x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) (p : H × ℤ) :
    (conjugationSpace.pointsEquiv (cocharacterHom l) T x).left.appTop (coordinate l p) =
      (toConvPoint H T x).ofConv ((conjugationAlgHom l p.1).coeff p.2) := by
  let := T.hom.sectionsAlgebra ⊤
  refine Eq.trans ?_ (CommHopfAlgCat.schemePointsSectionsMulEquiv_apply x _).symm
  change ((x ≫ (ConjSpace.iso _).inv) ≫ (ConjSpace.iso _).hom).left.appTop _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Coefficients

variable {A : Type*} [CommRing A] [Algebra R A] {l}

/-- The universal conjugation by the opposite cocharacter has the opposite coefficients. -/
private theorem coeff_conjugationAlgHom_oppositeCocharacter (h : H) (n : ℤ) :
    (conjugationAlgHom l.oppositeCocharacter h).coeff n = (conjugationAlgHom l h).coeff (-n) := by
  have key (l' : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
      (conjugationAlgHom l' h).coeff m = ((conjugate H l' (.toConv (AlgHom.id R H))).ofConv h).coeff m :=
    (coeff_conjugate l' (.toConv (AlgHom.id R H)) h m).symm
  rw [key, key, conjugate_oppositeCocharacter]
  simp [AlgHom.mapValue_apply]

/-- A point lies in the dynamic Levi subgroup if and only if its coordinates of degree `≠ 0` vanish. -/
private theorem mem_levi_iff_coordinates {g : WithConv (H →ₐ[R] A)} :
    g ∈ levi A l ↔ ∀ p : H × ℤ, p.2 ≠ 0 → g.ofConv ((conjugationAlgHom l p.1).coeff p.2) = 0 := by
  simp only [mem_levi_iff_forall_coeff_conjugate_eq_zero, coeff_conjugate, Prod.forall]

/-- A point lies in the dynamic parabolic subgroup if and only if its coordinates of negative degree vanish. -/
private theorem mem_parabolic_iff_coordinates {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A l ↔ ∀ p : H × ℤ, p.2 < 0 → g.ofConv ((conjugationAlgHom l p.1).coeff p.2) = 0 := by
  simp only [mem_parabolic_iff_forall_coeff_conjugate_eq_zero, coeff_conjugate, Prod.forall]

/-- A point lies in the opposite dynamic parabolic subgroup if and only if its coordinates of positive degree vanish. -/
private theorem mem_parabolic_oppositeCocharacter_iff_coordinates {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A l.oppositeCocharacter ↔
      ∀ p : H × ℤ, 0 < p.2 → g.ofConv ((conjugationAlgHom l p.1).coeff p.2) = 0 := by
  rw [mem_parabolic_iff_coordinates]
  simp only [coeff_conjugationAlgHom_oppositeCocharacter]
  exact ⟨fun hg p hp ↦ by simpa using hg (p.1, -p.2) (by simpa using hp),
    fun hg p hp ↦ hg (p.1, -p.2) (by simpa using hp)⟩

/-- The coordinates of degree `n ≥ 0` of a point of the dynamic parabolic subgroup can be multiplied by `a ^ n`. -/
private theorem exists_pow_mul {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) (a : A) :
    ∃ y : WithConv (H →ₐ[R] A), ∀ (h : H) (n : ℤ), y.ofConv ((conjugationAlgHom l h).coeff n) =
      a ^ n.toNat * g.ofConv ((conjugationAlgHom l h).coeff n) := by
  refine ⟨.toConv (((Polynomial.aeval a).restrictScalars R).comp (extend A l ⟨g, hg⟩).ofConv), fun h n ↦ ?_⟩
  set c := (conjugationAlgHom l h).coeff n with hc
  -- the extension over the affine line has the value `g(c) Xⁿ` at `c`
  have key : (extend A l ⟨g, hg⟩).ofConv c = Polynomial.C (g.ofConv c) * Polynomial.X ^ n.toNat := by
    ext m
    rw [coeff_extend, conjugationCoeff_apply, hc, coeff_conjugationAlgHom_coeff, Polynomial.coeff_C_mul_X_pow]
    rcases lt_or_ge n 0 with hn | hn
    · rw [mem_parabolic_iff_coordinates.1 hg (h, n) hn, ite_self, ite_eq_right (by omega), map_zero]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      simp only [Nat.cast_inj, Int.toNat_natCast]
      split_ifs <;> simp
  change Polynomial.aeval a ((extend A l ⟨g, hg⟩).ofConv c) = _
  rw [key, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self_apply, mul_comm]

/-- The value of a Laurent monomial at a unit. -/
private theorem laurentEval_C_mul_T (u : Aˣ) (a : A) (n : ℤ) :
    laurentEval (R := A) u (LaurentPolynomial.C a * LaurentPolynomial.T n) = ↑(u ^ n) * a := by
  rw [map_mul, laurentEval_T, AlgHom.apply_laurentPolynomial_C, Algebra.algebraMap_self_apply, mul_comm]

/-- A point is determined by its coordinates. -/
private theorem ext_of_coordinates {g g' : WithConv (H →ₐ[R] A)}
    (h : ∀ p : H × ℤ, g.ofConv ((conjugationAlgHom l p.1).coeff p.2) =
      g'.ofConv ((conjugationAlgHom l p.1).coeff p.2)) : g = g' := by
  rw [← mapValue_laurentEval_one_conjugate l g, ← mapValue_laurentEval_one_conjugate l g']
  congr 1
  refine WithConv.ofConv_injective (AlgHom.ext fun b ↦ AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n ↦ ?_))
  rw [coeff_conjugate, coeff_conjugate]
  exact h (b, n)

end Coefficients

/-- The functions `coordinate l` are homogeneous coordinates for the action of `𝔾ₘ` by conjugation. -/
private theorem homogeneousCoordinates : HomogeneousCoordinates (conjugationSpace (cocharacterHom l))
    (coordinate l) Prod.snd where
  smul T g x p := by
    let := T.hom.sectionsAlgebra ⊤
    obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
    rw [conjugationSpace.smul_pointsEquiv, appTop_coordinate, appTop_coordinate, toConvPoint, map_mul, map_mul,
      map_inv, schemePointsSectionsMulEquiv_comp_cocharacterHom, ← BialgHom.mapValue_laurentEval_conjugate,
      AlgHom.mapValue_apply]
    change laurentEval _ ((conjugate _ l _).ofConv _) = _
    rw [conjugate_ofConv_coeff_conjugationAlgHom, laurentEval_C_mul_T]
  ext T x y h := by
    let := T.hom.sectionsAlgebra ⊤
    obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
    obtain ⟨y, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective y
    simp only [appTop_coordinate] at h
    exact congrArg _ ((CommHopfAlgCat.schemePointsSectionsMulEquiv H T).injective (ext_of_coordinates h))
  exists_pow T a x hx := by
    let := T.hom.sectionsAlgebra ⊤
    obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
    simp only [appTop_coordinate] at hx ⊢
    obtain ⟨y, hy⟩ := exists_pow_mul (mem_parabolic_iff_coordinates.2 hx) a
    refine ⟨conjugationSpace.pointsEquiv _ T ((CommHopfAlgCat.schemePointsSectionsMulEquiv H T).symm y), fun p ↦ ?_⟩
    rw [appTop_coordinate, toConvPoint, MulEquiv.apply_symm_apply, hy]
  exists_pow_neg T a x hx := by
    let := T.hom.sectionsAlgebra ⊤
    obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
    simp only [appTop_coordinate] at hx ⊢
    obtain ⟨y, hy⟩ := exists_pow_mul (mem_parabolic_oppositeCocharacter_iff_coordinates.2 hx) a
    refine ⟨conjugationSpace.pointsEquiv _ T ((CommHopfAlgCat.schemePointsSectionsMulEquiv H T).symm y), fun p ↦ ?_⟩
    rw [appTop_coordinate, toConvPoint, MulEquiv.apply_symm_apply]
    simpa only [coeff_conjugationAlgHom_oppositeCocharacter, neg_neg] using hy p.1 (-p.2)

namespace cocharacterHom

/-- **The fixed points are `Z(l)`.** For the action of `𝔾ₘ` on `G = Spec H` by conjugation through a cocharacter `l`, a
point `x : T ⟶ G` is a fixed point if and only if it lies in TauCeti's dynamic Levi subgroup, the centralizer of `l`. -/
theorem mem_fixedPoints_iff {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    conjugationSpace.pointsEquiv (cocharacterHom l) T x ∈
        (fixedPoints (Gm _).X (yoneda.obj (conjugationSpace (cocharacterHom l)))).obj (op T) ↔
      CommHopfAlgCat.schemePointsSectionsMulEquiv H T x ∈ levi Γ(T.left, ⊤) l := by
  let := T.hom.sectionsAlgebra ⊤
  rw [(homogeneousCoordinates l).mem_fixedPoints_iff, mem_levi_iff_coordinates]
  simp only [appTop_coordinate]

/-- **The attractor is `P(l)`.** For the action of `𝔾ₘ` on `G = Spec H` by conjugation through a cocharacter `l`, a
point `x : T ⟶ G` lies in the image of the attractor if and only if it lies in TauCeti's dynamic parabolic
subgroup. -/
theorem mem_range_attractor_iff {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    conjugationSpace.pointsEquiv (cocharacterHom l) T x ∈
        Set.range ((attractor.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))).app (op T)) ↔
      CommHopfAlgCat.schemePointsSectionsMulEquiv H T x ∈ parabolic Γ(T.left, ⊤) l := by
  let := T.hom.sectionsAlgebra ⊤
  rw [(homogeneousCoordinates l).mem_range_attractor_iff, mem_parabolic_iff_coordinates]
  simp only [appTop_coordinate]

/-- **The repeller is the opposite `P(l⁻¹)`.** For the action of `𝔾ₘ` on `G = Spec H` by conjugation through a
cocharacter `l`, a point `x : T ⟶ G` lies in the image of the repeller if and only if it lies in TauCeti's dynamic
parabolic subgroup of the opposite cocharacter. -/
theorem mem_range_repeller_iff {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    conjugationSpace.pointsEquiv (cocharacterHom l) T x ∈
        Set.range ((repeller.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))).app (op T)) ↔
      CommHopfAlgCat.schemePointsSectionsMulEquiv H T x ∈ parabolic Γ(T.left, ⊤) l.oppositeCocharacter := by
  let := T.hom.sectionsAlgebra ⊤
  rw [(homogeneousCoordinates l).mem_range_repeller_iff, mem_parabolic_oppositeCocharacter_iff_coordinates]
  simp only [appTop_coordinate]

/-- **The map `q⁺` is the limit.** Let `φ` be a point of the attractor over `T`, and `x : T ⟶ G` its image in
`G = Spec H`. Then the image of `φ` in the fixed points is TauCeti's limit of `l(λ) x l(λ)⁻¹` for `λ → 0`. -/
theorem toFixedPoints_attractor
    (φ : (attractor (yoneda.obj (conjugationSpace (cocharacterHom l)))).toFunctor.obj (op T))
    {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))}
    (hφ : (attractor.toSpace (yoneda.obj _)).app (op T) φ = conjugationSpace.pointsEquiv (cocharacterHom l) T x) :
    letI := T.hom.sectionsAlgebra ⊤
    ((attractor.toFixedPoints (yoneda.obj _)).app (op T) φ).1 =
      conjugationSpace.pointsEquiv (cocharacterHom l) T ((CommHopfAlgCat.schemePointsSectionsMulEquiv H T).symm
        (limit Γ(T.left, ⊤) l ⟨_, (mem_range_attractor_iff l).1 ⟨φ, hφ⟩⟩)) := by
  let := T.hom.sectionsAlgebra ⊤
  refine (homogeneousCoordinates l).ext fun p ↦ ((homogeneousCoordinates l).attractor_appTop_zero φ.2 p).trans ?_
  rw [show lift 1 (𝟙 T) ≫ φ.1 = _ from hφ, appTop_coordinate, appTop_coordinate, toConvPoint, toConvPoint,
    MulEquiv.apply_symm_apply, limit_apply_eq_coeff_conjugate, coeff_conjugate, coeff_conjugationAlgHom_coeff]
  obtain hp | hp := eq_or_ne p.2 0
  · rw [ite_eq_left hp, ite_eq_left hp.symm]
  · rw [ite_eq_right hp, ite_eq_right hp.symm, map_zero]

/-- **The fibre of `q⁺` over the unit is `U(l)`.** Let `φ` be a point of the attractor over `T`, and `x : T ⟶ G` its
image in `G = Spec H`. Then `x` lies in TauCeti's dynamic unipotent subgroup if and only if `q⁺(φ) = 1`. -/
theorem mem_unipotent_iff
    (φ : (attractor (yoneda.obj (conjugationSpace (cocharacterHom l)))).toFunctor.obj (op T))
    {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))}
    (hφ : (attractor.toSpace (yoneda.obj _)).app (op T) φ = conjugationSpace.pointsEquiv (cocharacterHom l) T x) :
    letI := T.hom.sectionsAlgebra ⊤
    CommHopfAlgCat.schemePointsSectionsMulEquiv H T x ∈ unipotent Γ(T.left, ⊤) l ↔
      ((attractor.toFixedPoints (yoneda.obj _)).app (op T) φ).1 =
        conjugationSpace.pointsEquiv (cocharacterHom l) T 1 := by
  let := T.hom.sectionsAlgebra ⊤
  rw [toFixedPoints_attractor l φ hφ, Cocharacter.mem_unipotent_iff,
    (conjugationSpace.pointsEquiv (cocharacterHom l) T).apply_eq_iff_eq, MulEquiv.symm_apply_eq, map_one]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩

section AlgebraPoints

variable {A : Type u} [CommRing A] [Algebra R A]

/-- The point of `Spec H` over `Spec A` that a homomorphism `g : H → A` defines corresponds to `g`, for the
identification of `A` with the global functions on `Spec A`. -/
private theorem exists_algEquiv : letI := ((Spec (.of A)).asOver (Spec (.of R))).hom.sectionsAlgebra ⊤
    ∃ e : A ≃ₐ[R] Γ(((Spec (.of A)).asOver (Spec (.of R))).left, ⊤), ∀ g : WithConv (H →ₐ[R] A),
      CommHopfAlgCat.schemePointsSectionsMulEquiv H _ (Spec.mapMulEquiv g) = AlgHom.mapValue e.toAlgHom g := by
  let := ((Spec (.of A)).asOver (Spec (.of R))).hom.sectionsAlgebra ⊤
  have h (a : A) : schemePointsSectionsEquiv A _ (𝟙 ((Spec (.of A)).asOver (Spec (.of R)))) a =
      (Scheme.ΓSpecIso (.of A)).inv a :=
    (schemePointsSectionsEquiv_apply _ a).trans <| by rw [Over.id_left, Scheme.Hom.id_appTop]; rfl
  refine ⟨.ofBijective (schemePointsSectionsEquiv A _ (𝟙 _)) ?_, fun g ↦ ?_⟩
  · exact (funext h : ⇑(schemePointsSectionsEquiv A _ (𝟙 _)) = _) ▸
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv
  · rw [CommHopfAlgCat.schemePointsSectionsMulEquiv_eq_toConv, AlgHom.mapValue_apply]
    refine congrArg WithConv.toConv (Eq.trans ?_ (schemePointsSectionsEquiv_comp_specMap g.ofConv (𝟙 _)))
    rw [Category.id_comp]
    rfl

/-- Membership in a family of subgroups of points that is functorial in the algebra does not change under an isomorphism
of algebras. -/
private theorem mapValue_mem_iff {P : ∀ (A : Type u) [CommRing A] [Algebra R A], Subgroup (WithConv (H →ₐ[R] A))}
    (hP : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
      P A ≤ (P B).comap (AlgHom.mapValue φ)) {B : Type u} [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B)
    {g : WithConv (H →ₐ[R] A)} : AlgHom.mapValue e.toAlgHom g ∈ P B ↔ g ∈ P A := by
  refine ⟨fun h ↦ ?_, fun h ↦ hP e.toAlgHom h⟩
  have := hP e.symm.toAlgHom h
  rw [Subgroup.mem_comap, AlgHom.mapValue_apply, AlgHom.mapValue_apply] at this
  convert this
  ext h
  simp

variable {g : WithConv (H →ₐ[R] A)}

/-- **The fixed points are `Z(l)`**, for points with values in an `R`-algebra `A`: a homomorphism `g : H → A` defines a
fixed point over `Spec A` if and only if it lies in TauCeti's dynamic Levi subgroup of `G(A)`. -/
theorem mapMulEquiv_mem_fixedPoints_iff :
    conjugationSpace.pointsEquiv (cocharacterHom l) _ (Spec.mapMulEquiv g) ∈
        (fixedPoints (Gm _).X (yoneda.obj (conjugationSpace (cocharacterHom l)))).obj
          (op ((Spec (.of A)).asOver (Spec (.of R)))) ↔
      g ∈ levi A l := by
  let := ((Spec (.of A)).asOver (Spec (.of R))).hom.sectionsAlgebra ⊤
  obtain ⟨e, he⟩ := exists_algEquiv (R := R) (H := H) (A := A)
  rw [mem_fixedPoints_iff, he]
  exact mapValue_mem_iff (P := fun A ↦ levi A l) (fun φ ↦ levi_le_comap φ) e

/-- **The attractor is `P(l)`**, for points with values in an `R`-algebra `A`: a homomorphism `g : H → A` defines a
point of the attractor over `Spec A` if and only if it lies in TauCeti's dynamic parabolic subgroup of `G(A)`. -/
theorem mapMulEquiv_mem_range_attractor_iff :
    conjugationSpace.pointsEquiv (cocharacterHom l) _ (Spec.mapMulEquiv g) ∈
        Set.range ((attractor.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))).app
          (op ((Spec (.of A)).asOver (Spec (.of R))))) ↔
      g ∈ parabolic A l := by
  let := ((Spec (.of A)).asOver (Spec (.of R))).hom.sectionsAlgebra ⊤
  obtain ⟨e, he⟩ := exists_algEquiv (R := R) (H := H) (A := A)
  rw [mem_range_attractor_iff, he]
  exact mapValue_mem_iff (P := fun A ↦ parabolic A l) (fun φ ↦ parabolic_le_comap φ) e

/-- **The repeller is the opposite `P(l⁻¹)`**, for points with values in an `R`-algebra `A`: a homomorphism
`g : H → A` defines a point of the repeller over `Spec A` if and only if it lies in TauCeti's dynamic parabolic
subgroup of `G(A)` for the opposite cocharacter. -/
theorem mapMulEquiv_mem_range_repeller_iff :
    conjugationSpace.pointsEquiv (cocharacterHom l) _ (Spec.mapMulEquiv g) ∈
        Set.range ((repeller.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))).app
          (op ((Spec (.of A)).asOver (Spec (.of R))))) ↔
      g ∈ parabolic A l.oppositeCocharacter := by
  let := ((Spec (.of A)).asOver (Spec (.of R))).hom.sectionsAlgebra ⊤
  obtain ⟨e, he⟩ := exists_algEquiv (R := R) (H := H) (A := A)
  rw [mem_range_repeller_iff, he]
  exact mapValue_mem_iff (P := fun A ↦ parabolic A l.oppositeCocharacter) (fun φ ↦ parabolic_le_comap φ) e

end AlgebraPoints

/-! ### The dynamic subgroups as closed subschemes -/

section Diagram

/-- The closed subscheme of `G = Spec H` that an ideal `I` of `H` defines, as a subscheme of the space on which `𝔾ₘ`
acts by conjugation through `l`. -/
def closedSubschemeι (I : Ideal H) :
    (Spec (.of (H ⧸ I))).asOver (Spec (.of R)) ⟶ conjugationSpace (cocharacterHom l) :=
  conjugationSpace.pointsEquiv (cocharacterHom l) _ (specMap (Ideal.Quotient.mkₐ R I))

/-- The morphism `closedSubschemeι l I` is a closed immersion. -/
instance (I : Ideal H) : IsClosedImmersion (closedSubschemeι l I).left :=
  inferInstanceAs (IsClosedImmersion ((specMap (Ideal.Quotient.mkₐ R I)).left ≫
    (ConjSpace.iso ((Spec (.of H)).asOver (Spec (.of R)))).inv.left))

/-- The morphism `closedSubschemeι l I` is a monomorphism. -/
instance (I : Ideal H) : Mono (closedSubschemeι l I) :=
  Over.mono_of_mono_left _

/-- A point of `G = Spec H` factors through the closed subscheme of a Hopf ideal `I` if and only if it lies in the
subgroup of points that TauCeti assigns to `I`. -/
private theorem exists_comp_closedSubschemeι_eq_iff (I : HopfIdeal R H)
    {x : T ⟶ (Spec (.of H)).asOver (Spec (.of R))} :
    letI := T.hom.sectionsAlgebra ⊤
    (∃ y, y ≫ closedSubschemeι l I.toIdeal = conjugationSpace.pointsEquiv (cocharacterHom l) T x) ↔
      CommHopfAlgCat.schemePointsSectionsMulEquiv H T x ∈
        CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R Γ(T.left, ⊤)) := by
  let := T.hom.sectionsAlgebra ⊤
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [closedSubschemeι, conjugationSpace.comp_pointsEquiv,
    (conjugationSpace.pointsEquiv (cocharacterHom l) T).apply_eq_iff_eq]
  refine exists_comp_specMap_mkₐ_eq_iff.trans (forall₂_congr fun h _ ↦ ?_)
  rw [specEval_eq_schemePointsSectionsEquiv, CommHopfAlgCat.schemePointsSectionsMulEquiv_eq_toConv]

/-- **The dynamic subgroups represent the fixed points, the attractor and the repeller.** For the action of `𝔾ₘ` on
`G = Spec H` by conjugation through a cocharacter `l` the representing schemes are the closed subschemes of `G` that
TauCeti's Hopf ideals of `Z(l)`, of `P(l)` and of `P(l⁻¹)` define. -/
def diagram : HyperbolicDiagram (conjugationSpace (cocharacterHom l)) :=
  haveI : Mono (attractor.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))) := by
    exact (homogeneousCoordinates l).mono_attractor_toSpace
  haveI : Mono (repeller.toSpace (yoneda.obj (conjugationSpace (cocharacterHom l)))) := by
    exact (homogeneousCoordinates l).mono_repeller_toSpace
  .ofMono (closedSubschemeι l (leviDefiningHopfIdeal l).toIdeal)
    (closedSubschemeι l (parabolicDefiningHopfIdeal l).toIdeal)
    (closedSubschemeι l (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
    (fun T x ↦ by
      obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
      rw [mem_fixedPoints_iff, exists_comp_closedSubschemeι_eq_iff, quotientPointsSubgroup_leviDefiningHopfIdeal])
    (fun T x ↦ by
      let := T.hom.sectionsAlgebra ⊤
      obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
      rw [mem_range_attractor_iff, exists_comp_closedSubschemeι_eq_iff,
        quotientPointsSubgroup_parabolicDefiningHopfIdeal])
    (fun T x ↦ by
      let := T.hom.sectionsAlgebra ⊤
      obtain ⟨x, rfl⟩ := (conjugationSpace.pointsEquiv (cocharacterHom l) T).surjective x
      rw [mem_range_repeller_iff, exists_comp_closedSubschemeι_eq_iff,
        quotientPointsSubgroup_parabolicDefiningHopfIdeal])

/-- The inclusion of the fixed points is the closed immersion of TauCeti's ideal of `Z(l)`. -/
theorem diagram_incl : (diagram l).incl = closedSubschemeι l (leviDefiningHopfIdeal l).toIdeal :=
  have := (homogeneousCoordinates l).mono_attractor_toSpace
  have := (homogeneousCoordinates l).mono_repeller_toSpace
  HyperbolicDiagram.ofMono_incl _ _ _ _ _ _

/-- The morphism `p⁺` is the closed immersion of TauCeti's ideal of `P(l)`. -/
theorem diagram_pPlus : (diagram l).pPlus = closedSubschemeι l (parabolicDefiningHopfIdeal l).toIdeal :=
  have := (homogeneousCoordinates l).mono_attractor_toSpace
  have := (homogeneousCoordinates l).mono_repeller_toSpace
  HyperbolicDiagram.ofMono_pPlus _ _ _ _ _ _

/-- The morphism `p⁻` is the closed immersion of TauCeti's ideal of `P(l⁻¹)`. -/
theorem diagram_pMinus :
    (diagram l).pMinus = closedSubschemeι l (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal :=
  have := (homogeneousCoordinates l).mono_attractor_toSpace
  have := (homogeneousCoordinates l).mono_repeller_toSpace
  HyperbolicDiagram.ofMono_pMinus _ _ _ _ _ _

end Diagram

end cocharacterHom

end Affine

end

end Functoriality
