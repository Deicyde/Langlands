/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Geometry.AttractorCoordinates
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.AffineSpace.CoordinateHyperplane
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Attractors of an affine space with weights

Let `𝔾ₘ` act on the affine space `𝔸^σ` over a scheme `S` with the weights `a : σ → ℤ`, that is, by
`(λ · v)_i = λ ^ (a i) v_i`. The attractor is the coordinate subspace of the weights `≥ 0`: the points `v` with
`v_i = 0` for all `i` with `a i < 0`. The repeller is the coordinate subspace of the weights `≤ 0`, and the fixed
points are the coordinate subspace of the weights `0`. The maps `q⁺` and `q⁻` are the projections to the coordinates
of the weights `0`.

The base `S` is an arbitrary scheme here. The proof uses that the coordinates are homogeneous coordinates, see
`Functoriality.Geometry.AttractorCoordinates`.

## Main definitions

* `weightedAffineSpace S a`: the affine space `𝔸^σ` with the action of `𝔾ₘ` with the weights `a`.
* `weightedAffineSpace.coordSubspace a J`: the coordinate subspace on which the coordinates in `J` vanish.
* `weightedAffineSpace.diagram a`: the diagram of the three coordinate subspaces, for a finite set `σ`.

## Main results

* `weightedAffineSpace.homAsOverEquiv_smul`: the formula `(λ · v)_i = λ ^ (a i) v_i`.
* `weightedAffineSpace.diagram_incl`, `diagram_pPlus`, `diagram_pMinus`: the fixed points, the attractor and the
  repeller are the coordinate subspaces of the weights `0`, `≥ 0` and `≤ 0`.
* `weightedAffineSpace.diagram_qPlus_appTop_coord`, `diagram_qMinus_appTop_coord`: the maps `q⁺` and `q⁻` are the
  projections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.GroupScheme
open scoped MonObj

universe u

namespace Functoriality

noncomputable section

variable {S : Scheme.{u}} {σ : Type u} (a : σ → ℤ)

variable (S) in
/-- The affine space `𝔸^σ` over `S` on which `𝔾ₘ` acts with the weights `a : σ → ℤ`. The weights are an argument,
because they define the action. -/
@[implicit_reducible]
def weightedAffineSpace (_ : σ → ℤ) : Over S :=
  𝔸(σ; S).asOver S

namespace weightedAffineSpace

/-- The affine space is affine over `S`. -/
instance : IsAffineHom (weightedAffineSpace S a).hom :=
  inferInstanceAs (IsAffineHom (𝔸(σ; S) ↘ S))

/-- The affine space over an affine scheme is affine. -/
instance [IsAffine S] : IsAffine (weightedAffineSpace S a).left :=
  inferInstanceAs (IsAffine 𝔸(σ; S))

/-- The affine space is locally of finite type over `S` for a finite set `σ`. -/
instance [Finite σ] : LocallyOfFiniteType (weightedAffineSpace S a).hom :=
  inferInstanceAs (LocallyOfFiniteType (𝔸(σ; S) ↘ S))

variable {T : Over S}

/-- The action of the points of `𝔾ₘ` over `T` on the points of `𝔸^σ` over `T`. -/
@[instance_reducible]
private def mulAction (T : Over S) : MulAction (T ⟶ (Gm S).X) (T ⟶ weightedAffineSpace S a) where
  smul g x := (AffineSpace.homAsOverEquiv T).symm fun i ↦
    ↑(Gm.pointsMulEquiv T g ^ a i) * AffineSpace.homAsOverEquiv T x i
  one_smul x := (AffineSpace.homAsOverEquiv T).injective <| funext fun i ↦ by
    refine (congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) _) i).trans ?_
    rw [map_one, one_zpow, Units.val_one, one_mul]
  mul_smul g g' x := (AffineSpace.homAsOverEquiv T).injective <| funext fun i ↦ by
    refine (congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) _) i).trans ?_
    refine Eq.trans ?_ (congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) _) i).symm
    refine Eq.trans ?_ (congrArg _ (congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) _) i).symm)
    rw [map_mul, mul_zpow, Units.val_mul, mul_assoc]

/-- The coordinates of `λ · v` for the action on points. -/
private theorem homAsOverEquiv_mulAction (g : T ⟶ (Gm S).X) (x : T ⟶ weightedAffineSpace S a) (i : σ) :
    letI := mulAction a T
    AffineSpace.homAsOverEquiv T (g • x) i = ↑(Gm.pointsMulEquiv T g ^ a i) * AffineSpace.homAsOverEquiv T x i :=
  congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) _) i

/-- The action on points is compatible with the change of `T`. -/
private theorem comp_smul {T T' : Over S} (t : T' ⟶ T) (g : T ⟶ (Gm S).X) (x : T ⟶ weightedAffineSpace S a) :
    letI := mulAction (S := S) a; t ≫ (g • x) = (t ≫ g) • (t ≫ x) := by
  let := mulAction (S := S) a
  refine (AffineSpace.homAsOverEquiv T').injective <| funext fun i ↦ ?_
  have h (u : Γ(T.left, ⊤)ˣ) :
      t.left.appTop (↑(u ^ a i) : Γ(T.left, ⊤)) = ↑(Units.map t.left.appTop.hom.toMonoidHom u ^ a i) := by
    rw [← map_zpow]
    rfl
  rw [homAsOverEquiv_mulAction, AffineSpace.homAsOverEquiv_comp, AffineSpace.homAsOverEquiv_comp,
    homAsOverEquiv_mulAction, map_mul, h, Gm.pointsMulEquiv_naturality]

/-- **The action of `𝔾ₘ` on `𝔸^σ` with the weights `a`**: `(λ · v)_i = λ ^ (a i) * v_i`, see
`weightedAffineSpace.homAsOverEquiv_smul`. -/
@[no_expose]
instance : ModObj (Gm S).X (weightedAffineSpace S a) :=
  letI := mulAction (S := S) a
  TauCeti.ModObj.ofRepresentableBy (F := yoneda.obj (weightedAffineSpace S a)) _ (fun _ _ ↦ comp_smul a) (.yoneda _)

/-- The coordinates of `λ · v` are `(λ · v)_i = λ ^ (a i) * v_i`. -/
theorem homAsOverEquiv_smul (g : T ⟶ (Gm S).X) (x : T ⟶ weightedAffineSpace S a) (i : σ) :
    AffineSpace.homAsOverEquiv T (g • x) i = ↑(Gm.pointsMulEquiv T g ^ a i) * AffineSpace.homAsOverEquiv T x i := by
  let := mulAction (S := S) a
  refine Eq.trans ?_ (homAsOverEquiv_mulAction a g x i)
  exact congr(AffineSpace.homAsOverEquiv T $(TauCeti.ModObj.homEquiv_smul_ofRepresentableBy
    (F := yoneda.obj (weightedAffineSpace S a)) (fun _ _ ↦ comp_smul a) (.yoneda _) g x) i)

/-- The points of `𝔸^σ` with given coordinates. -/
private theorem exists_appTop_coord_eq (v : σ → Γ(T.left, ⊤)) :
    ∃ x : T ⟶ weightedAffineSpace S a, ∀ i, x.left.appTop (AffineSpace.coord S i) = v i :=
  ⟨(AffineSpace.homAsOverEquiv T).symm v, fun i ↦ (AffineSpace.homAsOverEquiv_apply T _ i).symm.trans <|
    congrFun (Equiv.apply_symm_apply (AffineSpace.homAsOverEquiv T) v) i⟩

/-- The coordinates of the affine space are homogeneous coordinates of the degrees `a`. -/
theorem homogeneousCoordinates : HomogeneousCoordinates (weightedAffineSpace S a) (AffineSpace.coord S) a where
  smul T g x i := by
    have := homAsOverEquiv_smul a g x i
    rwa [AffineSpace.homAsOverEquiv_apply, AffineSpace.homAsOverEquiv_apply] at this
  ext T x y h := (AffineSpace.homAsOverEquiv T).injective <| funext fun i ↦ by
    rw [AffineSpace.homAsOverEquiv_apply, AffineSpace.homAsOverEquiv_apply, h]
  exists_pow _ _ _ _ := exists_appTop_coord_eq a _
  exists_pow_neg _ _ _ _ := exists_appTop_coord_eq a _

/-! ### The coordinate subspaces -/

/-- The coordinate subspace of `𝔸^σ` on which the coordinates in `J` vanish. This is `AffineSpace.coordStratumι` of
TauCeti as a morphism over `S`; the remaining coordinates identify the subspace with `𝔸({i // i ∉ J}; S)`. -/
def coordSubspace (J : Finset σ) : 𝔸({i // i ∉ J}; S).asOver S ⟶ weightedAffineSpace S a :=
  Over.homMk (AffineSpace.coordStratumι S J) (AffineSpace.coordStratumι_over S J)

/-- The coordinate subspaces are closed. -/
instance (J : Finset σ) : IsClosedImmersion (coordSubspace (S := S) a J).left :=
  AffineSpace.isClosedImmersion_coordStratumι S J

/-- The inclusions of the coordinate subspaces are monomorphisms. -/
instance (J : Finset σ) : Mono (coordSubspace (S := S) a J) :=
  Over.mono_of_mono_left _

/-- The coordinates in `J` vanish on the coordinate subspace. -/
theorem comp_coordSubspace_appTop_of_mem {J : Finset σ} (y : T ⟶ 𝔸({i // i ∉ J}; S).asOver S) {i : σ} (hi : i ∈ J) :
    (y ≫ coordSubspace a J).left.appTop (AffineSpace.coord S i) = 0 := by
  refine (congrArg y.left.appTop (AffineSpace.coordStratumι_appTop_coord S J i)).trans ?_
  rw [dite_eq_left hi]
  exact map_zero _

/-- The coordinates outside `J` restrict to the coordinates of the coordinate subspace. -/
theorem comp_coordSubspace_appTop_of_notMem {J : Finset σ} (y : T ⟶ 𝔸({i // i ∉ J}; S).asOver S) {i : σ}
    (hi : i ∉ J) :
    (y ≫ coordSubspace a J).left.appTop (AffineSpace.coord S i) = y.left.appTop (AffineSpace.coord S ⟨i, hi⟩) := by
  refine (congrArg y.left.appTop (AffineSpace.coordStratumι_appTop_coord S J i)).trans ?_
  rw [dite_eq_right hi]

/-- A point of `𝔸^σ` lies in the coordinate subspace of `J` if and only if its coordinates in `J` vanish. -/
theorem exists_comp_coordSubspace_eq_iff {J : Finset σ} {x : T ⟶ weightedAffineSpace S a} :
    (∃ y, y ≫ coordSubspace a J = x) ↔ ∀ i ∈ J, x.left.appTop (AffineSpace.coord S i) = 0 := by
  refine ⟨fun ⟨y, hy⟩ i hi ↦ hy ▸ comp_coordSubspace_appTop_of_mem a y hi, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_appTop_coord_eq (S := S) (T := T) (fun i : {i // i ∉ J} ↦ a i)
    fun i ↦ x.left.appTop (AffineSpace.coord S i.1)
  refine ⟨y, (homogeneousCoordinates a).ext fun i ↦ ?_⟩
  by_cases hi : i ∈ J
  · rw [h i hi]
    exact comp_coordSubspace_appTop_of_mem a y hi
  · exact (comp_coordSubspace_appTop_of_notMem a y hi).trans (hy ⟨i, hi⟩)

section Diagram

variable [Fintype σ]

/-- **The attractor of `𝔸ⁿ` with weights.** For the action of `𝔾ₘ` on `𝔸^σ` with the weights `a` the fixed points are
the coordinate subspace of the weights `0`, the attractor is the coordinate subspace of the weights `≥ 0`, and the
repeller is the coordinate subspace of the weights `≤ 0`: the coordinates of the other weights vanish. -/
def diagram : HyperbolicDiagram (weightedAffineSpace S a) :=
  (homogeneousCoordinates a).diagram (coordSubspace a {i | a i ≠ 0}) (coordSubspace a {i | a i < 0})
    (coordSubspace a {i | 0 < a i}) (fun _ _ ↦ (exists_comp_coordSubspace_eq_iff a).trans (by simp))
    (fun _ _ ↦ (exists_comp_coordSubspace_eq_iff a).trans (by simp))
    (fun _ _ ↦ (exists_comp_coordSubspace_eq_iff a).trans (by simp))

/-- The fixed points of `𝔸^σ` are the coordinate subspace of the weights `0`. -/
theorem diagram_incl : (diagram (S := S) a).incl = coordSubspace a {i | a i ≠ 0} :=
  (homogeneousCoordinates a).diagram_incl _ _ _ _ _ _

/-- The attractor of `𝔸^σ` is the coordinate subspace of the weights `≥ 0`. -/
theorem diagram_pPlus : (diagram (S := S) a).pPlus = coordSubspace a {i | a i < 0} :=
  (homogeneousCoordinates a).diagram_pPlus _ _ _ _ _ _

/-- The repeller of `𝔸^σ` is the coordinate subspace of the weights `≤ 0`. -/
theorem diagram_pMinus : (diagram (S := S) a).pMinus = coordSubspace a {i | 0 < a i} :=
  (homogeneousCoordinates a).diagram_pMinus _ _ _ _ _ _

/-- **The map `q⁺ : X⁺ ⟶ X⁰` for `X = 𝔸^σ` is the projection** to the coordinates of the weights `0`: the pullback of
such a coordinate is the coordinate of the same index. -/
theorem diagram_qPlus_appTop_coord {i : σ} (h₀ : i ∉ ({i | a i ≠ 0} : Finset σ)) (h : i ∉ ({i | a i < 0} : Finset σ)) :
    (diagram (S := S) a).qPlus.left.appTop (AffineSpace.coord S ⟨i, h₀⟩) = AffineSpace.coord S ⟨i, h⟩ := by
  have := (homogeneousCoordinates a).comp_qPlus_incl_appTop (diagram (S := S) a) (𝟙 _) i
  rw [Category.id_comp, Category.id_comp, diagram_incl, diagram_pPlus, ite_eq_left (by simpa using h₀)] at this
  refine (comp_coordSubspace_appTop_of_notMem a _ h₀).symm.trans (this.trans ?_)
  exact comp_coordSubspace_appTop_of_notMem a (𝟙 _) h

/-- **The map `q⁻ : X⁻ ⟶ X⁰` for `X = 𝔸^σ` is the projection** to the coordinates of the weights `0`: the pullback of
such a coordinate is the coordinate of the same index. -/
theorem diagram_qMinus_appTop_coord {i : σ} (h₀ : i ∉ ({i | a i ≠ 0} : Finset σ)) (h : i ∉ ({i | 0 < a i} : Finset σ)) :
    (diagram (S := S) a).qMinus.left.appTop (AffineSpace.coord S ⟨i, h₀⟩) = AffineSpace.coord S ⟨i, h⟩ := by
  have := (homogeneousCoordinates a).comp_qMinus_incl_appTop (diagram (S := S) a) (𝟙 _) i
  rw [Category.id_comp, Category.id_comp, diagram_incl, diagram_pMinus, ite_eq_left (by simpa using h₀)] at this
  refine (comp_coordSubspace_appTop_of_notMem a _ h₀).symm.trans (this.trans ?_)
  exact comp_coordSubspace_appTop_of_notMem a (𝟙 _) h

end Diagram

end weightedAffineSpace

end

end Functoriality
