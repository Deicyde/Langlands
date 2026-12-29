/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
import Functoriality.Local.ChangeOfFrobenius

/-!
# L-homomorphisms for trivial actions on the dual groups

Let the Weil group act trivially on the dual groups of `G` and `H`, for example because both groups are split. Then the
L-groups are direct products, `Ĝ(ℂ) × W_F` and `Ĥ(ℂ) × W_F`, and an admissible L-homomorphism is given by two
homomorphisms to `Ĥ(ℂ)`: an algebraic one on `Ĝ(ℂ)` and a continuous one on `W_F`, with values that commute. The file
gives the construction in this direction.

* `LHom.ofTrivialAction`: a homomorphism `f : Ĝ → Ĥ` of algebraic groups and a continuous homomorphism `c` from the Weil
  group to `Ĥ(ℂ)` give the L-homomorphism `g ⋊ w ↦ f(g) c(w) ⋊ w`, if the values of `c` are semisimple and commute with
  the image of `f`. For `c = 1` this is the usual way to regard `f` as an L-homomorphism.
* `LHom.ofTrivialAction_apply` and `LHom.ofTrivialAction_inr` are its values.

The assumption is about the dual groups only. It holds for all inner forms of split groups, and not only for split
groups.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {Gd : DualGroup D} {Hd : DualGroup D'}

/-- **L-homomorphisms for trivial actions on the dual groups.** Let the Weil group act trivially on the dual groups of
`G` and `H`. A homomorphism `f : Ĝ → Ĥ` of algebraic groups and a continuous homomorphism `c` from the Weil group to
`Ĥ(ℂ)` with semisimple values that commute with the image of `f` give the L-homomorphism `g ⋊ w ↦ f(g) c(w) ⋊ w`. -/
noncomputable def LHom.ofTrivialAction (hG : ∀ w, Gd.weilAction k w = 1) (hH : ∀ w, Hd.weilAction k w = 1)
    (f : Hd.coord →ₐc[ℂ] Gd.coord) (c : WeilGroup k F →ₜ* Hd.Points)
    (hc : ∀ g w, Commute (BialgHom.mapDomain f g) (c w))
    (hss : ∀ w, HopfAlgebra.IsSemisimplePoint (c w)) : LHom k Gd Hd where
  toMonoidHom := SemidirectProduct.lift (inl.comp (BialgHom.mapDomain f))
    (MonoidHom.mk' (fun w ↦ inl (c w) * inr w) fun a b ↦ by
      rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (inr a),
        Hd.inr_mul_inl_of_weilAction_eq_one (hH _), mul_assoc]) fun w ↦ by
    refine MonoidHom.ext fun g ↦ ?_
    have h : CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w g = g :=
      WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp [hG])
    refine (congrArg (fun x ↦ inl (BialgHom.mapDomain f x)) h).trans (eq_mul_inv_of_mul_eq ?_)
    change inl _ * (inl (c w) * inr w) = inl (c w) * inr w * inl _
    rw [mul_assoc, Hd.inr_mul_inl_of_weilAction_eq_one (hH _), ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, (hc g w).eq]
  continuous_toFun := (SemidirectProduct.continuous_inl.comp ((BialgHom.continuous_mapDomain f).comp
    SemidirectProduct.continuous_left)).mul ((SemidirectProduct.continuous_inl.comp ((map_continuous c).comp
      SemidirectProduct.continuous_right)).mul
        (SemidirectProduct.continuous_inr.comp SemidirectProduct.continuous_right))
  right_apply x := by
    change (inl (BialgHom.mapDomain f x.left) * (inl (c x.right) * inr x.right) : Hd.LGroup k).right = _
    simp
  exists_bialgHom := ⟨f, fun g ↦ SemidirectProduct.lift_inl _ _ _ g⟩
  isSemisimple w := by
    refine (congrArg Langlands.LGroup.IsSemisimple (SemidirectProduct.lift_inr _ _ _ w)).mpr ?_
    change Langlands.LGroup.IsSemisimple (inl (c w) * inr w : Hd.LGroup k)
    rw [Langlands.LGroup.isSemisimple_iff_of_map_right_eq_one (hH _)]
    simpa using hss w

variable (hG : ∀ w, Gd.weilAction k w = 1) (hH : ∀ w, Hd.weilAction k w = 1) (f : Hd.coord →ₐc[ℂ] Gd.coord)
  (c : WeilGroup k F →ₜ* Hd.Points) (hc : ∀ g w, Commute (BialgHom.mapDomain f g) (c w))
  (hss : ∀ w, HopfAlgebra.IsSemisimplePoint (c w))

/-- The L-homomorphism `LHom.ofTrivialAction` sends `g ⋊ w` to `f(g) c(w) ⋊ w`. -/
theorem LHom.ofTrivialAction_apply (g : Gd.Points) (w : WeilGroup k F) :
    (LHom.ofTrivialAction hG hH f c hc hss).toMonoidHom (inl g * inr w) =
      inl (BialgHom.mapDomain f g * c w) * inr w := by
  change inl (BialgHom.mapDomain f (inl g * inr w : Gd.LGroup k).left) *
    (inl (c (inl g * inr w : Gd.LGroup k).right) * inr (inl g * inr w : Gd.LGroup k).right) = _
  simp [mul_assoc]

/-- The L-homomorphism `LHom.ofTrivialAction` sends the element `w` of the Weil group to `c(w) ⋊ w`. -/
theorem LHom.ofTrivialAction_inr (w : WeilGroup k F) :
    (LHom.ofTrivialAction hG hH f c hc hss).toMonoidHom (inr w) = inl (c w) * inr w := by
  have h := LHom.ofTrivialAction_apply hG hH f c hc hss 1 w
  rwa [map_one, map_one, one_mul, one_mul] at h

end Functoriality
