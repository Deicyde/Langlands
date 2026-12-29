/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.LiftTwist
public import Functoriality.Examples.SplitTorusFunctoriality

/-!
# Twists for the split torus

This file computes the objects of `Functoriality.Automorphic.LiftTwist` for the first example, the split torus `𝔾ₘᵐ`.
Its characters over `F` are the monomials `x ↦ ∏ⱼ xⱼ ^ aⱼ` with exponents `a ∈ ℤᵐ` (`splitTorusMonomial`). For such a
character and a character `c` of the Weil group:

* The pairing with a cocharacter `y ∈ ℤᵐ` is `∑ⱼ aⱼ yⱼ` (`characterPairing_splitTorusMonomial`).
* The automorphic character is `x ↦ ∏ⱼ ω(xⱼ) ^ aⱼ`, where the character `ω` of the ideles belongs to `c`
  (`automorphicCharacter_splitTorusMonomial`).
* An L-homomorphism `r` from the L-group of any group to the L-group of `𝔾ₘᵐ` is given on the Weil group by characters
  `c₁, …, cₘ` (`LHom.weilCharacter`). The twist of `r` replaces `cⱼ` by `c ^ aⱼ cⱼ` (`LHom.weilCharacter_twist`).

In `isFunctorialLift_splitTorusCharacter`, the lift along `r` has the factor `x ↦ ∏ⱼ ωⱼ(xⱼ)`, where `ωⱼ` belongs to
`cⱼ`. So the lift along the twist of `r` is the product of the lift along `r` and the automorphic character
(`splitTorusCharacter_weilCharacter_twist`). This agrees with `isLiftOn_twist_characterParameter_iff`.
-/

@[expose] public section

open TauCeti SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}

variable (F) in
/-- The characters of the split torus `𝔾ₘᵐ` over `F`: the **monomial** `x ↦ ∏ⱼ xⱼ ^ aⱼ` with the exponents `a ∈ ℤᵐ`. -/
noncomputable def splitTorusMonomial : (ULift.{0} (Fin m) →₀ ℤ) →+ Additive (GroupLike F (splitTorus F m).obj) :=
  MonoidHom.toAdditiveRight (TauCeti.MonoidAlgebra.groupLikeOf F (Multiplicative (ULift.{0} (Fin m) →₀ ℤ)))

/-- The monomial with the exponents `a` as an element of the coordinate ring. -/
theorem val_splitTorusMonomial (a : ULift.{0} (Fin m) →₀ ℤ) :
    (splitTorusMonomial F a).toMul.val = MonoidAlgebra.single (.ofAdd a) 1 :=
  TauCeti.MonoidAlgebra.val_groupLikeOf F _

/-- The value of a monomial at a point is the monomial in the coordinates of the point. -/
theorem characterValue_splitTorusMonomial (a : ULift.{0} (Fin m) →₀ ℤ) {A : Type} [CommRing A] [Algebra F A]
    (x : Points (splitTorus F m) A) : (splitTorusMonomial F a).toMul.characterValue A x =
      ∏ j, SplitTorus.pointsMulEquiv (R := F) x j ^ a j := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, zpow_add, Finset.prod_mul_distrib]
  | single i n =>
    have h : splitTorusMonomial F (Finsupp.single i n) = n • splitTorusMonomial F (Finsupp.single i 1) := by
      refine Eq.trans ?_ (map_zsmul (splitTorusMonomial F) n _)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, toMul_zsmul, GroupLike.characterValue_zpow, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (by simp), Finsupp.single_eq_same]
    exact congrArg (· ^ n) (Units.ext ((GroupLike.val_characterValue _ x).trans
      ((congrArg x.ofConv (val_splitTorusMonomial _)).trans (SplitTorus.pointsMulEquiv_apply_coe x i).symm)))

/-- The restriction of a monomial to the maximal torus, which is the whole group, is the vector of its exponents. -/
theorem restrictedCharacter_splitTorusMonomial (a : ULift.{0} (Fin m) →₀ ℤ) :
    restrictedCharacter (splitTorusRootData F m) (splitTorusMonomial F a) = a := by
  refine (splitTorusRootData F m).characterEquiv.injective (Additive.toMul.injective (GroupLike.val_injective ?_))
  rw [characterEquiv_restrictedCharacter, splitTorusRootData_characterEquiv_val, val_groupLikeBaseChange,
    ← val_splitTorusMonomial, BialgHom.val_mapGroupLike]
  rfl

/-- The **pairing** of a monomial with the cocharacter `y ∈ ℤᵐ` is `∑ⱼ aⱼ yⱼ`. -/
theorem characterPairing_splitTorusMonomial (a : ULift.{0} (Fin m) →₀ ℤ) (y : ULift.{0} (Fin m) → ℤ) :
    characterPairing (splitTorusRootData F m) (splitTorusMonomial F a) y = ∑ j, a j * y j := by
  rw [characterPairing_apply, restrictedCharacter_splitTorusMonomial, splitTorusRootData_toLinearMap,
    SplitTorus.dotPairing_apply]
  exact Finsupp.sum_fintype _ _ (by simp)

variable [IsGlobalFunctionField k F]

/-- The **automorphic character** of a monomial and a character `c` of the Weil group is `x ↦ ∏ⱼ ω(xⱼ) ^ aⱼ`, where the
character `ω` of the ideles belongs to `c`. -/
theorem automorphicCharacter_splitTorusMonomial (a : ULift.{0} (Fin m) →₀ ℤ) (c : WeilGroup k F →ₜ* ℂˣ) :
    automorphicCharacter (splitTorusMonomial F a) c = splitTorusCharacter fun j ↦ ideleCharacter (c ^ a j) := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [automorphicCharacter_apply, characterValue_splitTorusMonomial, splitTorusCharacter_apply, map_prod]
  simp

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}

/-- An L-homomorphism `r` from any L-group to the L-group of the split torus `𝔾ₘᵐ` is given on the Weil group by
characters `c₁, …, cₘ`. The **twist** of `r` by the central parameter of a monomial and a character `c` replaces `cⱼ` by
`c ^ aⱼ cⱼ`. -/
theorem LHom.weilCharacter_twist (r : LHom k Gd (splitTorusDualGroup F m)) (a : ULift.{0} (Fin m) →₀ ℤ)
    (c : WeilGroup k F →ₜ* ℂˣ) (j : ULift.{0} (Fin m)) :
    (r.twist (characterParameter (splitTorusRootData F m) (splitTorusMonomial F a) c)).weilCharacter j =
      c ^ a j * r.weilCharacter j := by
  ext w : 1
  have h : ((r.twist (characterParameter (splitTorusRootData F m) (splitTorusMonomial F a) c)).toMonoidHom
      (inr w)).left = (splitTorusDualGroup F m).torusPoint
        (dualCocharacter (splitTorusRootData F m) (splitTorusMonomial F a) (c w)) * (r.toMonoidHom (inr w)).left := by
    rw [LHom.twist_apply]
    simp
  change splitTorusDualPointsEquiv F m (_ : (splitTorusDualGroup F m).Points) j = _
  rw [h, map_mul, Pi.mul_apply, splitTorusDualPointsEquiv_torusPoint, dualCocharacter_apply,
    characterPairing_splitTorusMonomial, toAdd_ofAdd, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp),
    Pi.single_eq_same, mul_one]
  simp [LHom.weilCharacter]

/-- The characters of `𝔾ₘᵐ(𝔸)` that belong to the twist of `r` and to `r`, as in `isFunctorialLift_splitTorusCharacter`,
differ by the automorphic character of the monomial and `c`. -/
theorem splitTorusCharacter_weilCharacter_twist (r : LHom k Gd (splitTorusDualGroup F m))
    (a : ULift.{0} (Fin m) →₀ ℤ) (c : WeilGroup k F →ₜ* ℂˣ) :
    (splitTorusCharacter fun j ↦ ideleCharacter
      ((r.twist (characterParameter (splitTorusRootData F m) (splitTorusMonomial F a) c)).weilCharacter j)) =
        automorphicCharacter (splitTorusMonomial F a) c *
          splitTorusCharacter fun j ↦ ideleCharacter (r.weilCharacter j) := by
  rw [automorphicCharacter_splitTorusMonomial]
  refine MonoidHom.ext fun x ↦ ?_
  simp only [r.weilCharacter_twist, map_mul, mul_apply, splitTorusCharacter_apply, Finset.prod_mul_distrib]

end Functoriality
