/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Functoriality.Examples.SplitTorusLift
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import Functoriality.Automorphic.Character
import Functoriality.ChoiceOfDualGroups
import Functoriality.Examples.SplitTorusPinnedForm
import Functoriality.Group.PointsMap
import Functoriality.IsomorphismInvariance
import Functoriality.Local.ChangeOfFrobenius
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# Functoriality for split tori

Let `T = 𝔾ₘⁿ` and `T' = 𝔾ₘᵐ` be split tori over a global function field `F`. This file proves the main theorem
`langlands_functoriality` for `T` and `T'`: every automorphic representation of `T(𝔸)` has a functorial lift to `T'(𝔸)`
along every L-homomorphism `r` (`langlands_functoriality_splitTorus`).

The representation is given by a character `χ` of `T(𝔸)` that is trivial on `T(F)`. The L-homomorphism `r` is given by
an integer matrix `y` and by characters `c₁, …, cₘ` of the Weil group:

* On the dual torus of `T`, the homomorphism `r` is `splitTorusHom ℂ y` (`splitTorusHom_surjective`). The transposed
  matrix gives a homomorphism `g : T' → T`, and `r` sends the parameter of a character of `T(F_v)` to the parameter of
  its composition with `g` (`mapDomain_splitTorusHom_torusPoint`).
* On the Weil group, `r` sends `w` to `(c₁(w), …, cₘ(w)) ⋊ w` (`LHom.weilCharacter`). By class field theory each `cⱼ`
  belongs to a character `ωⱼ` of the ideles that is trivial on `Fˣ` (`ideleCharacter`). At a place where `cⱼ` is
  unramified, `ωⱼ` sends a uniformizer to the value of `cⱼ` at a geometric Frobenius element.

The lift is the character `x ↦ χ(g(x)) * ∏ⱼ ωⱼ(xⱼ)` of `T'(𝔸)` (`isFunctorialLift_splitTorusCharacter`). The rows `yⱼ`
of the matrix are cocharacters of `T`, and in coordinates the lift is `(x₁, …, xₘ) ↦ ∏ⱼ χ(yⱼ(xⱼ)) * ωⱼ(xⱼ)`.

The results on the characters `cⱼ` hold for the L-homomorphisms from the L-group of any group to the one of a split
torus, and those on the characters of `T'(𝔸)` (`splitTorusCharacter`) do not use the source at all.
-/

@[expose] public section

open TauCeti SemidirectProduct
open scoped Matrix PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m n : ℕ}

section SplitTorus

variable {K : Type} [Field K]

variable (K) in
/-- The **homomorphism of split tori** `𝔾ₘⁿ → 𝔾ₘᵐ` over `K` that is given by an `m × n` matrix `y` of integers: it maps
`x` to the point with the coordinates `∏ᵢ xᵢ ^ yⱼᵢ`. -/
noncomputable def splitTorusHom (y : Matrix (ULift.{0} (Fin m)) (ULift.{0} (Fin n)) ℤ) :
    (splitTorus K m).obj →ₐc[K] (splitTorus K n).obj :=
  MonoidAlgebra.mapDomainBialgHom K (SplitTorus.characterMapOfLinearMap y.vecMulLinear)

/-- The coordinates of the image of a point `x` under the homomorphism with the matrix `y` are `∏ᵢ xᵢ ^ yⱼᵢ`. -/
theorem pointsMulEquiv_mapDomain_splitTorusHom {A : Type} [CommRing A] [Algebra K A]
    (y : Matrix (ULift.{0} (Fin m)) (ULift.{0} (Fin n)) ℤ) (x : Points (splitTorus K n) A) (j : ULift.{0} (Fin m)) :
    SplitTorus.pointsMulEquiv (R := K) (BialgHom.mapDomain (splitTorusHom K y) x) j =
      ∏ i, SplitTorus.pointsMulEquiv (R := K) x i ^ y j i := by
  -- the points of a split torus are the homomorphisms from its character lattice to the units
  have hx : DiagonalizableGroup.pointsMulEquiv (R := K) x =
      freeAbelianCharEquiv.symm (SplitTorus.pointsMulEquiv (R := K) x) :=
    (MulEquiv.eq_symm_apply _).mpr (SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv x).symm
  have h := DiagonalizableGroup.pointsMulEquiv_pointsMap (SplitTorus.characterMapOfLinearMap y.vecMulLinear) x
  rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply]
  refine (DFunLike.congr_fun h _).trans ?_
  rw [hx, MonoidHom.comp_apply, SplitTorus.characterMapOfLinearMap_ofAdd, freeAbelianCharEquiv_symm_apply_ofAdd,
    Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
  simp

/-- Every homomorphism between split tori over a field is given by an integer matrix. -/
theorem splitTorusHom_surjective : Function.Surjective (splitTorusHom (m := m) (n := n) K) := fun f ↦ by
  obtain ⟨φ, rfl⟩ : ∃ φ : Multiplicative (ULift.{0} (Fin m) →₀ ℤ) →* Multiplicative (ULift.{0} (Fin n) →₀ ℤ),
    MonoidAlgebra.mapDomainBialgHom K φ = f := TauCeti.MonoidAlgebra.mapDomainBialgHom_surjective K f
  exact ⟨.of fun j ↦ (φ (.ofAdd (Finsupp.single j 1))).toAdd, congrArg (MonoidAlgebra.mapDomainBialgHom K)
    (MonoidHom.ext_finsupp_mint fun j ↦ Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ by simp))⟩

variable (F m) in
/-- The **coordinates on the dual torus** of the split torus `𝔾ₘᵐ` over `F`: its points over `ℂ` are the families of `m`
elements of `ℂˣ`. -/
noncomputable def splitTorusDualPointsEquiv : (splitTorusDualGroup F m).Points ≃* (ULift.{0} (Fin m) → ℂˣ) :=
  SplitTorus.pointsMulEquiv (R := ℂ)

/-- The coordinates of the point with the parameter `τ ∈ Hom(ℤᵐ, ℂˣ)` are the values of `τ` at the unit vectors. -/
theorem splitTorusDualPointsEquiv_torusPoint (τ : Multiplicative (ULift.{0} (Fin m) → ℤ) →* ℂˣ)
    (j : ULift.{0} (Fin m)) :
    splitTorusDualPointsEquiv F m ((splitTorusDualGroup F m).torusPoint τ) j = τ (.ofAdd (Pi.single j 1)) := by
  rw [splitTorusDualGroup_torusPoint]
  exact congrFun ((SplitTorus.pointsMulEquiv (R := ℂ)).apply_symm_apply _) j

/-- **The dual homomorphism**: let `T` and `T'` be split tori over `F`. The homomorphism between their dual groups with
the matrix `y` is dual to the homomorphism `g : T' → T` with the transposed matrix. It sends the parameter of a
character `χ` of `T(F_v)` to the parameter of the character `χ ∘ g` of `T'(F_v)`. -/
theorem mapDomain_splitTorusHom_torusPoint {v : Place k F} (y : Matrix (ULift.{0} (Fin m)) (ULift.{0} (Fin n)) ℤ)
    (χ : Points (splitTorus F n) v.Completion →* ℂˣ) (ϖ : v.Completionˣ) :
    BialgHom.mapDomain (splitTorusHom ℂ y) ((splitTorusDualGroup F n).torusPoint (splitTorusParameter χ ϖ)) =
      (splitTorusDualGroup F m).torusPoint
        (splitTorusParameter (χ.comp (BialgHom.mapDomain (splitTorusHom F yᵀ))) ϖ) := by
  -- the coordinates `j` of both sides are the values of `χ` at the two sides of the following equation
  have h (j) : BialgHom.mapDomain (splitTorusHom F yᵀ) ((splitTorusCocharacter v (Pi.single j 1)).eval _ ϖ) =
      ∏ i, (splitTorusCocharacter v (Pi.single i 1)).eval v.Completion ϖ ^ y j i := by
    refine (SplitTorus.pointsMulEquiv (R := F)).injective (funext fun i ↦
      (pointsMulEquiv_mapDomain_splitTorusHom _ _ i).trans ?_)
    simp [splitTorusCocharacter_eval, -SplitTorus.pointsMulEquiv_symm_apply, Pi.single_apply, ite_pow, pow_ite]
  refine (splitTorusDualPointsEquiv F m).injective (funext fun j ↦ ?_)
  refine (pointsMulEquiv_mapDomain_splitTorusHom y _ j).trans ((Finset.prod_congr rfl fun i _ ↦
    congrArg (· ^ y j i) (splitTorusDualPointsEquiv_torusPoint _ i)).trans ?_)
  rw [splitTorusDualPointsEquiv_torusPoint]
  exact ((congrArg χ (h j)).trans ((map_prod χ _ _).trans (Finset.prod_congr rfl fun i _ ↦ map_zpow χ _ _))).symm

/-- The coordinates of a point of a split torus depend continuously on the point. -/
private theorem continuous_pointsMulEquiv_apply {A : Type} [CommRing A] [Algebra K A] [TopologicalSpace A]
    (j : ULift.{0} (Fin m)) : Continuous fun x : Points (splitTorus K m) A ↦ SplitTorus.pointsMulEquiv (R := K) x j :=
  (GroupLike.continuous_characterValue (A := A) (TauCeti.MonoidAlgebra.groupLikeOf K
    (Multiplicative (ULift.{0} (Fin m) →₀ ℤ)) (.ofAdd (Finsupp.single j 1)))).congr fun x ↦ Units.ext (by simp)

end SplitTorus

/-- If `χ` and `ω` are unramified characters and `f` is a continuous homomorphism, then `χ ∘ f * ω` is unramified. -/
private theorem isUnramifiedCharacter_comp_mul {A B : Type} [Group A] [TopologicalSpace A] [Group B]
    [TopologicalSpace B] {χ : A →* ℂˣ} (hχ : IsUnramifiedCharacter χ) {f : B →* A} (hf : Continuous f) {ω : B →* ℂˣ}
    (hω : IsUnramifiedCharacter ω) : IsUnramifiedCharacter (χ.comp f * ω) := fun K hK b hb ↦ by
  rw [mul_apply, hω K hK b hb, mul_one]
  exact hχ (K.map f) (hK.image hf) _ ⟨b, hb, rfl⟩

variable [IsGlobalFunctionField k F]

section Characters

/-! ### Characters of the adelic points of a split torus -/

/-- The coordinates of a rational point of a split torus, as an adelic point, are the ideles of its coordinates. -/
theorem pointsMulEquiv_rational (γ : Points (splitTorus F m) F) (j : ULift.{0} (Fin m)) :
    SplitTorus.pointsMulEquiv (R := F) (Points.rational k _ γ) j =
      Idele.rational k (SplitTorus.pointsMulEquiv (R := F) γ j) :=
  SplitTorus.pointsMulEquiv_mapValue _ γ j

/-- The coordinates of the component at `v` are the components of the coordinates. -/
theorem pointsMulEquiv_toLocal (v : Place k F) (x : Points (splitTorus F m) (Adele k F)) (j : ULift.{0} (Fin m)) :
    SplitTorus.pointsMulEquiv (R := F) (Points.toLocal _ v x) j =
      Idele.toLocal v (SplitTorus.pointsMulEquiv (R := F) x j) :=
  SplitTorus.pointsMulEquiv_mapValue _ x j

/-- The coordinates of an adelic point of a split torus that is concentrated at `v` are concentrated at `v`. -/
theorem pointsMulEquiv_ofLocal (v : Place k F) (g : Points (splitTorus F m) v.Completion) (j : ULift.{0} (Fin m)) :
    SplitTorus.pointsMulEquiv (R := F) (Points.ofLocal _ v g) j =
      Idele.ofLocal v (SplitTorus.pointsMulEquiv (R := F) g j) := by
  refine Idele.ext_toLocal fun u ↦ ?_
  rw [← pointsMulEquiv_toLocal]
  obtain rfl | hu := eq_or_ne u v
  · rw [Points.toLocal_ofLocal_same, Idele.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne _ hu, Idele.toLocal_ofLocal_of_ne hu, map_one, Pi.one_apply]

/-- The **character of `T'(𝔸)`**, for the split torus `T' = 𝔾ₘᵐ`, that is given by characters `χ₁, …, χₘ` of the
ideles: it sends `x` to `∏ⱼ χⱼ(xⱼ)`. -/
noncomputable def splitTorusCharacter (χ : ULift.{0} (Fin m) → Idele k F →ₜ* ℂˣ) :
    Points (splitTorus F m) (Adele k F) →* ℂˣ :=
  ∏ j, (χ j : Idele k F →* ℂˣ).comp ((Pi.evalMonoidHom _ j).comp (SplitTorus.pointsMulEquiv (R := F)).toMonoidHom)

variable (χ : ULift.{0} (Fin m) → Idele k F →ₜ* ℂˣ)

/-- The value of the character of `T'(𝔸)` at a point `x` is the product of the values `χⱼ(xⱼ)`. -/
theorem splitTorusCharacter_apply (x : Points (splitTorus F m) (Adele k F)) :
    splitTorusCharacter χ x = ∏ j, χ j (SplitTorus.pointsMulEquiv (R := F) x j) :=
  prod_apply _ _ _

/-- The character of `T'(𝔸)` that is given by continuous characters of the ideles has an open kernel. -/
theorem isSmoothCharacter_splitTorusCharacter : IsSmoothCharacter (splitTorusCharacter χ) :=
  Finset.prod_induction _ IsSmoothCharacter (fun _ _ ↦ .mul) isSmoothCharacter_one fun j _ ↦
    (χ j).isSmoothCharacter.comp (continuous_pointsMulEquiv_apply j)

variable {χ}

/-- If the characters `χⱼ` are trivial on `Fˣ`, then the character of `T'(𝔸)` is trivial on `T'(F)`. -/
theorem splitTorusCharacter_rational (h : ∀ j a, χ j (Idele.rational k a) = 1) (γ : Points (splitTorus F m) F) :
    splitTorusCharacter χ (Points.rational k _ γ) = 1 := by
  simp [splitTorusCharacter_apply, pointsMulEquiv_rational, h]

/-- If the characters `χⱼ` are trivial on the units of the ring of integers at `v`, then the component at `v` of the
character of `T'(𝔸)` is unramified. -/
theorem isUnramifiedCharacter_splitTorusCharacter {v : Place k F}
    (h : ∀ j (x : v.Completionˣ), v.completionPlace.ord (x : v.Completion) = 0 → χ j (Idele.ofLocal v x) = 1) :
    IsUnramifiedCharacter ((splitTorusCharacter χ).comp (Points.ofLocal _ v)) := by
  refine isUnramifiedCharacter_splitTorus_iff.mpr fun g hg ↦ ?_
  rw [MonoidHom.comp_apply, splitTorusCharacter_apply]
  exact Finset.prod_eq_one fun j _ ↦ by rw [pointsMulEquiv_ofLocal, h j _ (mem_splitTorusIntegralPoints_iff.mp hg j)]

/-- The parameter at `v` of the character of `T'(𝔸)`, with respect to `ϖ`, has the coordinates `χⱼ(ϖ)`. -/
theorem torusPoint_splitTorusParameter_splitTorusCharacter (χ : ULift.{0} (Fin m) → Idele k F →ₜ* ℂˣ) {v : Place k F}
    (ϖ : v.Completionˣ) : (splitTorusDualGroup F m).torusPoint
      (splitTorusParameter ((splitTorusCharacter χ).comp (Points.ofLocal _ v)) ϖ) =
        (splitTorusDualPointsEquiv F m).symm fun j ↦ χ j (Idele.ofLocal v ϖ) := by
  refine (MulEquiv.eq_symm_apply _).mpr (funext fun j ↦ (splitTorusDualPointsEquiv_torusPoint _ j).trans ?_)
  -- the cocharacter `eⱼ` puts `ϖ` in the coordinate `j` and `1` in the other coordinates
  refine (splitTorusCharacter_apply χ _).trans ((Finset.prod_eq_single j (fun i _ hi ↦ ?_) (by simp)).trans ?_) <;>
    rw [pointsMulEquiv_ofLocal, toAdd_ofAdd, splitTorusCocharacter_eval, MulEquiv.apply_symm_apply]
  · rw [Pi.single_eq_of_ne hi, zpow_zero, map_one, map_one]
  · rw [Pi.single_eq_same, zpow_one]

end Characters

section LHom

/-! ### L-homomorphisms to the L-group of a split torus -/

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}

/-- An L-homomorphism sends an element `w` of the Weil group to an element over `w`. -/
private theorem LHom.apply_inr_eq (r : LHom k Gd (splitTorusDualGroup F m)) (w : WeilGroup k F) :
    r.toMonoidHom (inr w) = inl (r.toMonoidHom (inr w)).left * inr w :=
  SemidirectProduct.ext (by simp) ((r.right_apply (inr w)).trans (by simp))

/-- The component of an L-homomorphism in the dual torus, as a homomorphism on the Weil group. It is a homomorphism
because the Weil group acts trivially on the dual torus. -/
private noncomputable def LHom.weilHom (r : LHom k Gd (splitTorusDualGroup F m)) :
    WeilGroup k F →ₜ* (splitTorusDualGroup F m).Points where
  __ := MonoidHom.mk' (fun w ↦ (r.toMonoidHom (inr w)).left) fun w w' ↦ by
    rw [map_mul, map_mul, r.apply_inr_eq w, r.apply_inr_eq w', mul_assoc, ← mul_assoc (inr w),
      DualGroup.inr_mul_inl_of_weilAction_eq_one _ rfl]
    simp
  continuous_toFun := continuous_left.comp (r.continuous_toFun.comp continuous_inr)

/-- The **characters of the Weil group** that belong to an L-homomorphism `r` from the L-group of any group to the one
of the split torus `𝔾ₘᵐ`: `r` sends `w` to `(c₁(w), …, cₘ(w)) ⋊ w`, see `LHom.apply_inr_splitTorus`. -/
noncomputable def LHom.weilCharacter (r : LHom k Gd (splitTorusDualGroup F m)) (j : ULift.{0} (Fin m)) :
    WeilGroup k F →ₜ* ℂˣ where
  toFun w := splitTorusDualPointsEquiv F m (r.toMonoidHom (inr w)).left j
  map_one' := by exact congrFun ((congrArg _ r.weilHom.map_one).trans (map_one (splitTorusDualPointsEquiv F m))) j
  map_mul' w w' := by
    exact congrFun ((congrArg _ (r.weilHom.map_mul w w')).trans (map_mul (splitTorusDualPointsEquiv F m) _ _)) j
  continuous_toFun := by exact (continuous_pointsMulEquiv_apply j).comp r.weilHom.continuous

/-- **The restriction of an L-homomorphism to the Weil group**, for a split torus as the target group. -/
theorem LHom.apply_inr_splitTorus (r : LHom k Gd (splitTorusDualGroup F m)) (w : WeilGroup k F) :
    r.toMonoidHom (inr w) = inl ((splitTorusDualPointsEquiv F m).symm fun j ↦ r.weilCharacter j w) * inr w :=
  (r.apply_inr_eq w).trans (congrArg (inl · * inr w) ((splitTorusDualPointsEquiv F m).symm_apply_apply _).symm)

/-- An L-homomorphism `r` to the L-group of a split torus sends `w` to `w` exactly if its characters are trivial at
`w`. -/
theorem LHom.apply_inr_eq_inr_iff_splitTorus (r : LHom k Gd (splitTorusDualGroup F m)) {w : WeilGroup k F} :
    r.toMonoidHom (inr w) = inr w ↔ ∀ j, r.weilCharacter j w = 1 := by
  rw [r.apply_inr_splitTorus, mul_eq_right, map_eq_one_iff _ inl_injective, MulEquiv.map_eq_one_iff, funext_iff]
  rfl

end LHom

section Lift

/-! ### The lift -/

/-- **The lift between split tori**: let `r` be an L-homomorphism from the L-group of `T` to the one of `T'` that is
given by the matrix `y` on the dual torus of `T`, and let `χ` be a character of `T(𝔸)` with open kernel that is trivial
on `T(F)`. Then the character `x ↦ χ(g(x)) * ∏ⱼ ωⱼ(xⱼ)` of `T'(𝔸)` is a functorial lift of `χ` along `r`. Here
`g : T' → T` is the homomorphism with the transposed matrix, and `ωⱼ` is the character of the ideles that belongs to the
character `r.weilCharacter j` of the Weil group. -/
theorem isFunctorialLift_splitTorusCharacter {r : LHom k (splitTorusDualGroup F n) (splitTorusDualGroup F m)}
    {y : Matrix (ULift.{0} (Fin m)) (ULift.{0} (Fin n)) ℤ}
    (hy : ∀ t, r.toMonoidHom (inl t) = inl (BialgHom.mapDomain (splitTorusHom ℂ y) t))
    {χ : Points (splitTorus F n) (Adele k F) →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (hχF : ∀ γ, χ (Points.rational k _ γ) = 1) (P : PinnedForm k (splitTorus F m)) :
    IsFunctorialLift P r (.ofLinearCharacter χ) (.ofLinearCharacter
      (χ.comp (BialgHom.mapDomain (splitTorusHom F yᵀ)) * splitTorusCharacter fun j ↦
        ideleCharacter (r.weilCharacter j))) := by
  let g := splitTorusHom F yᵀ
  let ω := splitTorusCharacter fun j ↦ ideleCharacter (r.weilCharacter j)
  refine (isFunctorialLift_iff_of_splitTorus_target P (splitTorusPinnedForm k F m)).mpr
    (isFunctorialLift_splitTorus_iff.mpr ⟨isAutomorphic_splitTorus_iff.mpr ⟨(hχ.comp
      (BialgHom.continuous_mapDomain g)).mul (isSmoothCharacter_splitTorusCharacter _), fun γ ↦ ?_⟩, fun v hv ↦ ?_⟩)
  · rw [mul_apply, splitTorusCharacter_rational fun j ↦ ideleCharacter_rational _, mul_one, MonoidHom.comp_apply,
      Points.mapDomain_rational, hχF]
  -- the component of the character at a good place `v`
  obtain ⟨-, hr, hχv⟩ := isGoodPlace_splitTorus_iff.mp hv
  have h : (χ.comp (BialgHom.mapDomain g) * ω).comp (Points.ofLocal _ v) =
      (χ.comp (Points.ofLocal _ v)).comp (BialgHom.mapDomain g) * ω.comp (Points.ofLocal _ v) :=
    MonoidHom.ext fun x ↦ congrArg (fun y ↦ χ y * ω (Points.ofLocal _ v x)) (Points.mapDomain_ofLocal g v x)
  -- the characters of the Weil group are trivial on inertia at `v`
  have hc (j) (w) (hw : IsInertiaElement v w) : r.weilCharacter j w = 1 :=
    r.apply_inr_eq_inr_iff_splitTorus.mp (hr w hw) j
  rw [h]
  refine ⟨isUnramifiedCharacter_comp_mul hχv (BialgHom.continuous_mapDomain g)
    (isUnramifiedCharacter_splitTorusCharacter fun j x hx ↦ ?_), fun Φ ϖ hϖ ↦ ?_⟩
  · rw [ideleCharacter_ofLocal, forall_ideleCharacterAt_eq_one_iff.mpr (hc j) x hx]
  -- its parameter is the product of the parameters of the two factors
  have h₁ : r.toMonoidHom (inl ((splitTorusDualGroup F n).torusPoint (splitTorusParameter
      (χ.comp (Points.ofLocal _ v)) ϖ))) = inl ((splitTorusDualGroup F m).torusPoint (splitTorusParameter
        ((χ.comp (Points.ofLocal _ v)).comp (BialgHom.mapDomain g)) ϖ)) :=
    (hy _).trans (congrArg inl (mapDomain_splitTorusHom_torusPoint y _ ϖ))
  have h₂ : r.toMonoidHom (inr Φ.element) = inl ((splitTorusDualGroup F m).torusPoint
      (splitTorusParameter (ω.comp (Points.ofLocal _ v)) ϖ)) * inr Φ.element := by
    rw [r.apply_inr_splitTorus, torusPoint_splitTorusParameter_splitTorusCharacter]
    simp only [ideleCharacter_ofLocal, ideleCharacterAt_eq_zpow (hc _) Φ, hϖ, zpow_one]
  rw [map_mul, h₁, h₂, ← mul_assoc, ← map_mul, ← map_mul]
  rfl

/-- **Langlands functoriality for split tori** over a global function field: every automorphic representation of a split
torus has a functorial lift to every other split torus, along every L-homomorphism. This is the statement of the main
theorem for two split tori, with their standard root data and with all choices of the dual groups and of the pinned
form. -/
theorem langlands_functoriality_splitTorus {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    {n m : ℕ} {Gd : DualGroup (splitTorusRootData F n)} {Hd : DualGroup (splitTorusRootData F m)}
    (P : PinnedForm k (splitTorus F m)) (r : LHom k Gd Hd) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Points (splitTorus F n) (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
      (π' : Representation ℂ (Points (splitTorus F m) (Adele k F)) V'), IsFunctorialLift P r π π' := by
  -- the choice of the dual groups does not matter
  obtain ⟨Θ, hΘ⟩ := exists_lHom_equiv_isFunctorialLift_iff P (splitTorusDualGroup F n) Gd (splitTorusDualGroup F m) Hd
  obtain ⟨r, rfl⟩ := Θ.surjective r
  -- the representation is given by a character `χ`, and `r` is given by a matrix `y` on the dual torus
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hπ.exists_equiv_ofLinearCharacter
  obtain ⟨hχs, hχF⟩ := isAutomorphic_splitTorus_iff.mp hχ
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  obtain ⟨y, rfl⟩ := splitTorusHom_surjective (K := ℂ) f
  exact ⟨ℂ, _, _, _, (hΘ r _ _).mpr ((isFunctorialLift_splitTorusCharacter hf hχs hχF P).of_equiv e.symm (.refl _))⟩

end Lift

end Functoriality
