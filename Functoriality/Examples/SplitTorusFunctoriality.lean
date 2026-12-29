/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorusLift
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import Functoriality.Automorphic.Character
import Functoriality.ClassField.IdeleCharacter
import Functoriality.IsomorphismInvariance
import Functoriality.Local.ChangeOfFrobenius

/-!
# Functoriality for split tori

Let `T = 𝔾ₘⁿ` and `T' = 𝔾ₘᵐ` be split tori over a global function field `F`. This file proves the main theorem
`langlands_functoriality` for `T` and `T'`: every automorphic representation of `T(𝔸)` has a functorial lift to `T'(𝔸)`
along every L-homomorphism `r` (`langlands_functoriality_splitTorus`).

*Proof.* The representation is given by a character `χ` of `T(𝔸)` that is trivial on `T(F)`. The L-homomorphism `r` is
given by an integer matrix `y` and characters `c₁, …, cₘ` of the Weil group (`LHom.exists_matrix_weilCharacters`).

* On the dual torus of `T`, the homomorphism `r` is `splitTorusHom ℂ y`. The transposed matrix gives a homomorphism
  `g : T' → T`, and `r` sends the parameter of a character of `T(F_v)` to the parameter of its composition with `g`
  (`mapDomain_splitTorusHom_torusPoint`).
* On the Weil group, `r` sends `w` to `(c₁(w), …, cₘ(w)) ⋊ w`. By class field theory (`ideleCharacter`) each `cⱼ`
  belongs to a character `ωⱼ` of the ideles that is trivial on `Fˣ`. The character `ω(x) = ∏ⱼ ωⱼ(xⱼ)` of `T'(𝔸)` has the
  parameter `r(Φ)` at every place where `r` is unramified (`LHom.exists_character_splitTorus`).

The lift is the character `x ↦ χ(g(x)) * ω(x)` of `T'(𝔸)`. The rows `yⱼ` of the matrix are cocharacters of `T`, and in
coordinates the lift is `(x₁, …, xₘ) ↦ ∏ⱼ χ(yⱼ(xⱼ)) * ωⱼ(xⱼ)`.

The results on the Weil group hold for the L-homomorphisms from the L-group of any group to the one of a split torus.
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
  refine (SplitTorus.pointsMulEquiv (R := ℂ)).injective (funext fun j ↦
    (pointsMulEquiv_mapDomain_splitTorusHom y _ j).trans ?_)
  rw [splitTorusDualGroup_torusPoint, splitTorusDualGroup_torusPoint, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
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

section Points

variable {G H : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- A homomorphism of algebraic groups over `F` commutes with the diagonal embeddings of the rational points. -/
theorem Points.mapDomain_rational (f : G.obj →ₐc[F] H.obj) (x : Points H F) :
    BialgHom.mapDomain f (Points.rational k H x) = Points.rational k G (BialgHom.mapDomain f x) :=
  BialgHom.mapDomain_mapValue_apply f _ x

/-- A homomorphism of algebraic groups over `F` commutes with the components of the adelic points at a place. -/
theorem Points.mapDomain_toLocal (f : G.obj →ₐc[F] H.obj) (v : Place k F) (x : Points H (Adele k F)) :
    BialgHom.mapDomain f (Points.toLocal H v x) = Points.toLocal G v (BialgHom.mapDomain f x) :=
  BialgHom.mapDomain_mapValue_apply f _ x

/-- A homomorphism of algebraic groups over `F` commutes with the embeddings of the local points at a place. -/
theorem Points.mapDomain_ofLocal (f : G.obj →ₐc[F] H.obj) (v : Place k F) (x : Points H v.Completion) :
    BialgHom.mapDomain f (Points.ofLocal H v x) = Points.ofLocal G v (BialgHom.mapDomain f x) := by
  refine Points.ext_toLocal fun u ↦ ?_
  rw [← Points.mapDomain_toLocal]
  obtain rfl | hu := eq_or_ne u v
  · rw [Points.toLocal_ofLocal_same, Points.toLocal_ofLocal_same]
  · rw [Points.toLocal_ofLocal_of_ne _ hu, Points.toLocal_ofLocal_of_ne _ hu, map_one]

/-- The components of the coordinates of an adelic point of a split torus are the coordinates of its components. -/
private theorem eval_pointsMulEquiv (u : Place k F) (x : Points (splitTorus F m) (Adele k F)) (j : ULift.{0} (Fin m)) :
    Adele.eval u (SplitTorus.pointsMulEquiv (R := F) x j : Adele k F) =
      SplitTorus.pointsMulEquiv (R := F) (Points.toLocal _ u x) j :=
  (congrArg Units.val (SplitTorus.pointsMulEquiv_mapValue (Adele.eval u) x j)).symm

end Points

section LHom

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}

/-- **The restriction of an L-homomorphism to the Weil group**, for a split torus as the target group: there are
continuous characters `c₁, …, cₘ` of the Weil group such that `r` sends `w` to `(c₁(w), …, cₘ(w)) ⋊ w`. -/
theorem LHom.exists_weilCharacters (r : LHom k Gd (splitTorusDualGroup F m)) :
    ∃ c : ULift.{0} (Fin m) → WeilGroup k F →* ℂˣ, (∀ j, Continuous (c j)) ∧ ∀ w, r.toMonoidHom (inr w) =
      inl (N := (splitTorusDualGroup F m).Points) ((SplitTorus.pointsMulEquiv (R := ℂ)).symm fun j ↦ c j w) *
        inr w := by
  have h (w : WeilGroup k F) : r.toMonoidHom (inr w) = inl (r.toMonoidHom (inr w)).left * inr w :=
    SemidirectProduct.ext (by simp) ((r.right_apply (inr w)).trans (by simp))
  -- the Weil group acts trivially on the dual torus, so the component of `r` in the dual torus is a homomorphism
  let a : WeilGroup k F →* (splitTorusDualGroup F m).Points :=
    MonoidHom.mk' (fun w ↦ (r.toMonoidHom (inr w)).left) fun w w' ↦ by
      rw [map_mul, map_mul, h w, h w', mul_assoc, ← mul_assoc (inr w), DualGroup.inr_mul_inl_of_weilAction_eq_one _ rfl]
      simp
  have ha : Continuous a := continuous_left.comp (r.continuous_toFun.comp continuous_inr)
  exact ⟨fun j ↦ (Pi.evalMonoidHom _ j).comp ((SplitTorus.pointsMulEquiv (R := ℂ)).toMonoidHom.comp a),
    fun j ↦ (continuous_pointsMulEquiv_apply j).comp ha, fun w ↦ (h w).trans (congrArg (inl · * inr w)
      ((SplitTorus.pointsMulEquiv (R := ℂ)).symm_apply_apply (a w)).symm)⟩

/-- **L-homomorphisms between split tori**: every L-homomorphism `r` between the L-groups of two split tori is given by
a matrix `y` of integers and continuous characters `c₁, …, cₘ` of the Weil group. It sends `(t₁, …, tₙ) ⋊ w` to
`(s₁, …, sₘ) ⋊ w` with `sⱼ = (∏ᵢ tᵢ ^ yⱼᵢ) * cⱼ(w)`. -/
theorem LHom.exists_matrix_weilCharacters (r : LHom k (splitTorusDualGroup F n) (splitTorusDualGroup F m)) :
    ∃ (y : Matrix (ULift.{0} (Fin m)) (ULift.{0} (Fin n)) ℤ) (c : ULift.{0} (Fin m) → WeilGroup k F →* ℂˣ),
      (∀ j, Continuous (c j)) ∧ ∀ (t : ULift.{0} (Fin n) → ℂˣ) (w : WeilGroup k F),
        r.toMonoidHom (inl (N := (splitTorusDualGroup F n).Points) ((SplitTorus.pointsMulEquiv (R := ℂ)).symm t) *
          inr w) = inl (N := (splitTorusDualGroup F m).Points) ((SplitTorus.pointsMulEquiv (R := ℂ)).symm fun j ↦
            (∏ i, t i ^ y j i) * c j w) * inr w := by
  obtain ⟨c, hc, hr⟩ := r.exists_weilCharacters
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  obtain ⟨y, rfl⟩ := splitTorusHom_surjective (K := ℂ) f
  refine ⟨y, c, hc, fun t w ↦ ?_⟩
  have ht : BialgHom.mapDomain (splitTorusHom ℂ y) ((SplitTorus.pointsMulEquiv (R := ℂ)).symm t) =
      (SplitTorus.pointsMulEquiv (R := ℂ)).symm fun j ↦ ∏ i, t i ^ y j i :=
    (MulEquiv.eq_symm_apply _).mpr (funext fun j ↦ (pointsMulEquiv_mapDomain_splitTorusHom y _ j).trans
      (by rw [MulEquiv.apply_symm_apply]))
  rw [map_mul, hr, ← mul_assoc]
  exact congrArg (· * inr w) ((congrArg (· * _) ((hf _).trans (congrArg inl ht))).trans
    ((map_mul inl _ _).symm.trans (congrArg inl (map_mul (SplitTorus.pointsMulEquiv (R := ℂ)).symm _ _).symm)))

/-- **Class field theory for split tori**: every L-homomorphism `r` to the L-group of a split torus `T'` gives a
character `ω` of `T'(𝔸)` that has an open kernel and is trivial on `T'(F)`. If `r` is trivial on inertia at a place `v`,
then `ω` is unramified there, and its parameter `t ⋊ Φ` at `v` is `r(Φ)`. -/
theorem LHom.exists_character_splitTorus (r : LHom k Gd (splitTorusDualGroup F m)) :
    ∃ ω : Points (splitTorus F m) (Adele k F) →* ℂˣ, IsSmoothCharacter ω ∧ (∀ γ, ω (Points.rational k _ γ) = 1) ∧
      ∀ v : Place k F, (∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w) →
        IsUnramifiedCharacter (ω.comp (Points.ofLocal _ v)) ∧
          ∀ (Φ : GeometricFrobenius v) (ϖ : v.Completionˣ), v.completionPlace.ord (ϖ : v.Completion) = 1 →
            r.toMonoidHom (inr Φ.element) = inl ((splitTorusDualGroup F m).torusPoint
              (splitTorusParameter (ω.comp (Points.ofLocal _ v)) ϖ)) * inr Φ.element := by
  obtain ⟨c, hc, hr⟩ := r.exists_weilCharacters
  -- `ω` is the product of the characters of the ideles that belong to the characters `c j`
  let ω : Points (splitTorus F m) (Adele k F) →* ℂˣ := ∏ j, (ideleCharacter (c j) (hc j)).comp
    ((Pi.evalMonoidHom _ j).comp (SplitTorus.pointsMulEquiv (R := F)).toMonoidHom)
  have hω (x) : ω x = ∏ j, ideleCharacter (c j) (hc j) (SplitTorus.pointsMulEquiv (R := F) x j) :=
    prod_apply _ _ _
  refine ⟨ω, Finset.prod_induction _ IsSmoothCharacter (fun _ _ ↦ .mul) isSmoothCharacter_one fun j _ ↦
    .comp (isSmoothCharacter_iff.mpr (isOpen_ker_ideleCharacter (hc j))) (continuous_pointsMulEquiv_apply j),
    fun γ ↦ (hω _).trans (Finset.prod_eq_one fun j _ ↦ ?_), fun v hv ↦ ?_⟩
  · rw [Points.rational, SplitTorus.pointsMulEquiv_mapValue]
    exact ideleCharacter_algebraMap (hc j) _
  have hcv (j) (w) (hw : IsInertiaElement v w) : c j w = 1 :=
    congrFun ((MulEquiv.map_eq_one_iff _).mp ((map_eq_one_iff _ inl_injective).mp
      (mul_eq_right.mp ((hr w).symm.trans (hv w hw))))) j
  -- the coordinates of a point of `T'(F_v)`, as a point of `T'(𝔸)`, are concentrated at `v`
  have hne (g : Points (splitTorus F m) v.Completion) (j) (u) (hu : u ≠ v) :
      Adele.eval u (SplitTorus.pointsMulEquiv (R := F) (Points.ofLocal _ v g) j : Adele k F) = 1 := by
    rw [eval_pointsMulEquiv, Points.toLocal_ofLocal_of_ne _ hu, map_one]
    rfl
  refine ⟨isUnramifiedCharacter_splitTorus_iff.mpr fun g hg ↦ (hω _).trans (Finset.prod_eq_one fun j _ ↦
    ideleCharacter_eq_one_of_ord_eq_zero (hc j) (hcv j) (hne g j) ?_), fun Φ ϖ hϖ ↦ ?_⟩
  · rw [eval_pointsMulEquiv, Points.toLocal_ofLocal_same]
    exact mem_splitTorusIntegralPoints_iff.mp hg j
  -- the cocharacter `eⱼ` of `T'` puts `ϖ` in the coordinate `j` and `1` in the other coordinates
  have hϖ' (i j : ULift.{0} (Fin m)) : v.completionPlace.ord (Adele.eval v (SplitTorus.pointsMulEquiv (R := F)
      (Points.ofLocal _ v ((splitTorusCocharacter v (Pi.single j 1)).eval v.Completion ϖ)) i : Adele k F)) =
        if i = j then 1 else 0 := by
    rw [eval_pointsMulEquiv, Points.toLocal_ofLocal_same, splitTorusCocharacter_eval, MulEquiv.apply_symm_apply,
      Units.val_zpow_eq_zpow_val, Place.ord_zpow, hϖ, mul_one, Pi.single_apply]
  rw [hr, splitTorusDualGroup_torusPoint]
  congr 3
  funext j
  refine ((hω _).trans ((Finset.prod_eq_single j (fun i _ hi ↦ ?_) fun h ↦ (h (Finset.mem_univ j)).elim).trans ?_)).symm
  · exact ideleCharacter_eq_one_of_ord_eq_zero (hc i) (hcv i) (hne _ i) ((hϖ' i j).trans (ite_eq_right hi))
  · exact ideleCharacter_eq_apply_geometricFrobenius (hc j) (hcv j) (hne _ j) ((hϖ' j j).trans (ite_eq_left rfl)) Φ

end LHom

/-- **Langlands functoriality for split tori** over a global function field: every automorphic representation of a split
torus has a functorial lift to every other split torus, along every L-homomorphism. -/
theorem langlands_functoriality_splitTorus {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
    {n m : ℕ} (r : LHom k (splitTorusDualGroup F n) (splitTorusDualGroup F m)) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Points (splitTorus F n) (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
      (π' : Representation ℂ (Points (splitTorus F m) (Adele k F)) V'),
      IsFunctorialLift (splitTorusPinnedForm k F m) r π π' := by
  -- the representation is given by a character `χ`
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hπ.exists_equiv_ofLinearCharacter
  obtain ⟨hχs, hχF⟩ := isAutomorphic_splitTorus_iff.mp hχ
  -- `r` gives an integer matrix `y` and, by class field theory, a character `ω`
  obtain ⟨f, hf⟩ := r.exists_bialgHom
  obtain ⟨y, rfl⟩ := splitTorusHom_surjective (K := ℂ) f
  obtain ⟨ω, hωs, hωF, hω⟩ := r.exists_character_splitTorus
  -- the lift is the character `x ↦ χ(g(x)) * ω(x)` for the homomorphism `g` with the transposed matrix
  let g := splitTorusHom F yᵀ
  refine ⟨ℂ, _, _, .ofLinearCharacter (χ.comp (BialgHom.mapDomain g) * ω), .of_equiv
    (isFunctorialLift_splitTorus_iff.mpr ⟨isAutomorphic_splitTorus_iff.mpr
      ⟨(hχs.comp (BialgHom.continuous_mapDomain g)).mul hωs, fun γ ↦ ?_⟩, fun v hv ↦ ?_⟩) e.symm (.refl _)⟩
  · rw [mul_apply, hωF, mul_one, MonoidHom.comp_apply, Points.mapDomain_rational, hχF]
  -- its component at a good place `v`
  obtain ⟨-, hr, hχv⟩ := isGoodPlace_splitTorus_iff.mp hv
  obtain ⟨hωv, hωΦ⟩ := hω v hr
  have h : (χ.comp (BialgHom.mapDomain g) * ω).comp (Points.ofLocal _ v) =
      (χ.comp (Points.ofLocal _ v)).comp (BialgHom.mapDomain g) * ω.comp (Points.ofLocal _ v) :=
    MonoidHom.ext fun x ↦ congrArg (fun y ↦ χ y * ω (Points.ofLocal _ v x)) (Points.mapDomain_ofLocal g v x)
  rw [h]
  refine ⟨isUnramifiedCharacter_comp_mul hχv (BialgHom.continuous_mapDomain g) hωv, fun Φ ϖ hϖ ↦ ?_⟩
  have ht : r.toMonoidHom (inl ((splitTorusDualGroup F n).torusPoint (splitTorusParameter
      (χ.comp (Points.ofLocal _ v)) ϖ))) = inl ((splitTorusDualGroup F m).torusPoint (splitTorusParameter
        ((χ.comp (Points.ofLocal _ v)).comp (BialgHom.mapDomain g)) ϖ)) :=
    (hf _).trans (congrArg inl (mapDomain_splitTorusHom_torusPoint y _ ϖ))
  rw [map_mul, ht, hωΦ Φ ϖ hϖ, ← mul_assoc, ← map_mul, ← map_mul]
  rfl

end Functoriality
