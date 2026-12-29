/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
import Functoriality.Weil.Frobenius
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.FixedField

/-!
# The constants of the completions

Let `v` be a place of a global function field `F` with field of constants `k`. The **constants** of the completion `F_v`
are the elements that are algebraic over `k`. They form a finite field `κ` inside the ring of integers of `F_v`. The
absolute Galois group of `F_v` acts on the algebraic closure of `κ` in the algebraic closure of `F_v`. This gives a
homomorphism to the Galois group of `κ`, the *Galois group of the constants*.

* `ker_localConstantAction`: its kernel is the inertia group, because the algebraic closure of `κ` generates the maximal
  unramified extension of `F_v`.
* `surjective_localConstantAction`: it is surjective, because `κ` is algebraically closed in `F_v`.
* `exists_comp_localConstantAction_eq`: so a homomorphism from the absolute Galois group of `F_v` that is trivial on
  inertia factors through the Galois group of the constants.
-/

@[expose] public section

open TauCeti ValuativeRel
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The field of **constants of `F_v`**: the elements of `F_v` that are algebraic over the field `k` of constants
of `F`. -/
abbrev LocalConstants (v : Place k F) : Type := algebraicClosure k v.Completion

/-- The algebraic closure of the constants of `F_v` inside the algebraic closure of `F_v`. -/
abbrev ClosedConstants (v : Place k F) : Type :=
  algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion)

/-- The inclusion of the algebraic closure of the constants in the algebraic closure of `F_v`. -/
noncomputable abbrev closedConstantsVal (v : Place k F) : ClosedConstants v →ₐ[k] AlgebraicClosure v.Completion :=
  (algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion)).val.restrictScalars k

private theorem isIntegral_closedConstants {v : Place k F} (x : ClosedConstants v) :
    IsIntegral k (x : AlgebraicClosure v.Completion) :=
  (isIntegral_trans (A := LocalConstants v) x (Algebra.IsIntegral.isIntegral x)).map (closedConstantsVal v)

/-- The elements of the algebraic closure of the constants are integral. -/
theorem ClosedConstants.mem_closureIntegers {v : Place k F} (x : ClosedConstants v) :
    (x : AlgebraicClosure v.Completion) ∈ PinnedForm.closureIntegers v :=
  (isIntegral_closedConstants x).tower_top (A := v.completionPlace.integers)

/-- The algebraic closure of the constants is normal over the constants. -/
instance normal_closedConstants (v : Place k F) : Normal (LocalConstants v) (ClosedConstants v) :=
  IsAlgClosure.normal _ _

/-- The action of the absolute Galois group of `F_v` on the algebraic closure of the constants. -/
noncomputable def localConstantAction (v : Place k F) :
    Field.absoluteGaloisGroup v.Completion →* Gal(ClosedConstants v/LocalConstants v) :=
  (AlgEquiv.restrictNormalHom (algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion))).comp
    (AlgEquiv.restrictScalarsHom (LocalConstants v) :
      Gal(AlgebraicClosure v.Completion/v.Completion) →* Gal(AlgebraicClosure v.Completion/LocalConstants v))

/-- The action on the constants is the restriction of the action on the algebraic closure of `F_v`. -/
theorem coe_localConstantAction_apply (v : Place k F) (g : Field.absoluteGaloisGroup v.Completion)
    (x : ClosedConstants v) :
    (localConstantAction v g x : AlgebraicClosure v.Completion) = g • (x : AlgebraicClosure v.Completion) :=
  AlgEquiv.restrictNormal_commutes _ _ x

/-- The absolute Galois group of `F_v` acts continuously on the algebraic closure of the constants. -/
theorem continuous_localConstantAction (v : Place k F) : Continuous (localConstantAction v) := by
  have h₁ := InfiniteGalois.restrictNormalHom_continuous (k := LocalConstants v) (K := AlgebraicClosure v.Completion)
    (algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion))
  have h₂ := AlgEquiv.continuous_restrictScalarsHom (LocalConstants v) v.Completion (AlgebraicClosure v.Completion)
  exact h₁.comp h₂

variable [IsGlobalFunctionField k F]

/-- The algebraic closure of the constants is Galois over the constants, since these are algebraic over the finite
field `k` and so a perfect field. -/
instance isGalois_closedConstants (v : Place k F) : IsGalois (LocalConstants v) (ClosedConstants v) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : PerfectField (LocalConstants v) := Algebra.IsAlgebraic.perfectField k
  exact ⟨⟩

/-- The elements of the algebraic closure of the constants are separable over `F_v`. -/
theorem ClosedConstants.isSeparable {v : Place k F} (x : ClosedConstants v) :
    IsSeparable v.Completion (x : AlgebraicClosure v.Completion) :=
  ((Algebra.IsSeparable.isSeparable (LocalConstants v) x).map
    (algebraicClosure (LocalConstants v) (AlgebraicClosure v.Completion)).val Subtype.val_injective).tower_top _

/-- **The inertia group is the kernel of the action on the constants.** -/
theorem ker_localConstantAction (v : Place k F) : (localConstantAction v).ker = inertiaSubgroup v.Completion := by
  ext g
  -- the elements of the inertia group are those that fix the roots of the polynomials `X ^ q ^ r - X`
  rw [MonoidHom.mem_ker, mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
  refine ⟨fun hg x r hr hx ↦ ?_, fun hg ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · -- the roots are algebraic over the constants
    have hx' : IsAlgebraic (LocalConstants v) x :=
      ⟨Polynomial.X ^ Nat.card 𝓀[v.Completion] ^ r - Polynomial.X,
        Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hr Finite.one_lt_card), by simp [hx]⟩
    have h := coe_localConstantAction_apply v g ⟨x, mem_algebraicClosure_iff.2 hx'⟩
    rw [hg] at h
    exact h.symm
  · -- conversely, an element that is algebraic over the constants is such a root
    have := Algebra.IsAlgebraic.trans k (LocalConstants v) (ClosedConstants v)
    let f : ClosedConstants v →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
    obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v
      ⟨f x, mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral x).map f)⟩
    rw [coe_localConstantAction_apply]
    exact hg x r hr (congrArg Subtype.val (f.injective ((map_pow f x _).trans hx)))

/-- Every element of the Galois group of the constants comes from the absolute Galois group of `F_v`. -/
theorem surjective_localConstantAction (v : Place k F) : Function.Surjective (localConstantAction v) := by
  -- the image is closed, so by Galois theory it is enough that it fixes only the constants of `F_v`
  have hc : IsClosed ((localConstantAction v).range : Set Gal(ClosedConstants v/LocalConstants v)) := by
    have : T2Space Gal(ClosedConstants v/LocalConstants v) := krullTopology_t2
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_localConstantAction v)).isClosed
  have h : IntermediateField.fixedField (localConstantAction v).range = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    have hx' (g : Field.absoluteGaloisGroup v.Completion) : g • (x : AlgebraicClosure v.Completion) = x := by
      rw [← coe_localConstantAction_apply, (IntermediateField.mem_fixedField_iff _ _).1 hx _ ⟨g, rfl⟩]
    -- a fixed element is separable over `F_v`, so it belongs to `F_v`
    obtain ⟨y, hy⟩ := mem_range_algebraMap_of_isSeparable_of_fixed x.isSeparable hx'
    have hy' : IsIntegral k (algebraMap v.Completion (AlgebraicClosure v.Completion) y) :=
      hy ▸ isIntegral_closedConstants x
    exact IntermediateField.mem_bot.2
      ⟨⟨y, mem_algebraicClosure_iff'.2 (isIntegral_algebraMap_iff.1 hy')⟩, Subtype.ext hy⟩
  have h' := InfiniteGalois.fixingSubgroup_fixedField ⟨(localConstantAction v).range, hc⟩
  rw [h, IntermediateField.fixingSubgroup_bot] at h'
  exact MonoidHom.range_eq_top.1 h'.symm

/-- **A homomorphism that is trivial on inertia factors through the Galois group of the constants**, and the factor has
an open kernel if the homomorphism has one. -/
theorem exists_comp_localConstantAction_eq {A : Type*} [Group A] {v : Place k F}
    (f : Field.absoluteGaloisGroup v.Completion →* A)
    (hf : IsOpen (f.ker : Set (Field.absoluteGaloisGroup v.Completion)))
    (hI : ∀ g ∈ inertiaSubgroup v.Completion, f g = 1) :
    ∃ ρ : Gal(ClosedConstants v/LocalConstants v) →* A,
      IsOpen (ρ.ker : Set Gal(ClosedConstants v/LocalConstants v)) ∧ ρ.comp (localConstantAction v) = f := by
  have h : (localConstantAction v).ker ≤ f.ker := (ker_localConstantAction v).trans_le hI
  let ρ := (localConstantAction v).liftOfSurjective (surjective_localConstantAction v) ⟨f, h⟩
  have hρ : ρ.comp (localConstantAction v) = f := MonoidHom.liftOfRightInverse_comp _ _ _ ⟨f, h⟩
  -- the action on the constants is a quotient map, because the Galois groups are compact and Hausdorff
  have : T2Space Gal(ClosedConstants v/LocalConstants v) := krullTopology_t2
  have hq : Topology.IsQuotientMap (localConstantAction v) :=
    .of_surjective_continuous (surjective_localConstantAction v) (continuous_localConstantAction v)
  refine ⟨ρ, hq.isOpen_preimage.1 ?_, hρ⟩
  rwa [← Subgroup.coe_comap, MonoidHom.comap_ker, hρ]

end Functoriality
