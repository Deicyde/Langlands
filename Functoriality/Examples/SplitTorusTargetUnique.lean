/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.SplitTorusTarget
import Functoriality.ChoiceOfDualGroups
import Functoriality.Dual.PinnedIsoExistence

/-!
# Uniqueness of the lift to a split torus

Let `π` be an automorphic representation of `G(𝔸)`, let `T = 𝔾ₘᵐ` be a split torus, and let `r` be an L-homomorphism
from the L-group of `G` to the one of `T`. The file `Functoriality.Examples.SplitTorusTarget` constructs the character
`hπ.splitTorusLift r` of `T(𝔸)`, which is a lift of `π` along `r`. This file shows that there is no other lift.

* `MapsParameters.apply_eq_splitTorusLift_smul`: let `π'` be an automorphic representation of `T(𝔸)` such that `r` maps
  the Satake parameters of `π` to the ones of `π'` at almost all places. Then `T(𝔸)` acts on `π'` through the character
  `hπ.splitTorusLift r`.
* `existsUnique_isLiftOn_splitTorus`: so on a set of places with a finite complement, where `π` has Satake parameters
  and `r` is trivial on inertia, exactly one character of `T(𝔸)` is a lift of `π`.

The proof uses the formula for the central character of a lift (`MapsParameters.centralCharacterAlong_eq`) for the
coordinate characters of the dual group. They belong to the coordinate cocharacters of `T`
(`centralCoweight_splitTorusDualCharacter` and `pointsMulEquiv_pointsHom_centralCocharacter`), and the values of these
generate `T(𝔸)`.
-/

public section

open TauCeti WithConv SemidirectProduct TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}

section Cocharacters

/-- The central cocharacter of the split torus `𝔾ₘᵐ` that belongs to `y ∈ ℤᵐ` takes the monomial with the exponents `n`
to the monomial with the exponent `⟨n, y⟩`. -/
theorem centralCocharacter_splitTorus_single (y : centralCoweights (splitTorusRootData F m))
    (n : ULift.{0} (Fin m) →₀ ℤ) : centralCocharacter y (MonoidAlgebra.single (Multiplicative.ofAdd n) 1) =
      LaurentPolynomial.T (SplitTorus.dotPairing n y) := by
  have h := isTorusCocharacter_centralTorusCocharacter y n
  rw [splitTorusRootData_characterEquiv_val, splitTorusRootData_toLinearMap] at h
  have h₁ := (BialgHom.baseChangeCocharacter_tmul (AlgebraicClosure F) (centralTorusCocharacter y) 1 _).symm.trans h
  rw [one_smul, ← LaurentPolynomial.mapAlgHom_T (Algebra.ofId F (AlgebraicClosure F))] at h₁
  exact AddMonoidAlgebra.mapAlgHom_injective (FaithfulSMul.algebraMap_injective F (AlgebraicClosure F)) h₁

/-- The coordinates of the values of the central cocharacter of `𝔾ₘᵐ` that belongs to `y ∈ ℤᵐ` are the powers
`u ^ yᵢ`. -/
theorem pointsMulEquiv_pointsHom_centralCocharacter (y : centralCoweights (splitTorusRootData F m)) {A : Type}
    [CommRing A] [Algebra F A] (u : Aˣ) (i : ULift.{0} (Fin m)) :
    SplitTorus.pointsMulEquiv (R := F) (Cocharacter.pointsHom A (centralCocharacter y) u) i =
      u ^ (y : ULift.{0} (Fin m) → ℤ) i := by
  refine Units.ext ((SplitTorus.pointsMulEquiv_apply_coe _ i).trans ?_)
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply]
  refine (congrArg (laurentEval (R := F) u) (centralCocharacter_splitTorus_single y _)).trans ?_
  simp [SplitTorus.dotPairing_apply]

variable [IsGlobalFunctionField k F]

/-- The central coweight that belongs to the `j`-th coordinate character of the dual group of `𝔾ₘᵐ` is the `j`-th unit
vector of `ℤᵐ`. -/
theorem centralCoweight_splitTorusDualCharacter (j : ULift.{0} (Fin m)) :
    ((splitTorusDualGroup F m).centralCoweight (splitTorusDualCharacter k F j) : ULift.{0} (Fin m) → ℤ) =
      Pi.single j 1 := by
  have h : (splitTorusDualGroup F m).torusRestriction (splitTorusDualCharacter k F j).1.val =
      MonoidAlgebra.single (Multiplicative.ofAdd ⇑(Finsupp.single j (1 : ℤ))) 1 :=
    (congrArg _ (TauCeti.MonoidAlgebra.val_groupLikeOf ℂ _)).trans (MonoidAlgebra.mapDomainBialgHom_single ..)
  exact (congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective (R := ℂ)
    (((splitTorusDualGroup F m).torusRestriction_groupLike _).symm.trans h))).trans (Finsupp.coe_single j 1)

end Cocharacters

variable [IsGlobalFunctionField k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X]
  [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D} {V V' : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ (Points G (Adele k F)) V}
  {π' : Representation ℂ (Points (splitTorus F m) (Adele k F)) V'} {r : LHom k Gd (splitTorusDualGroup F m)}
  {S : Set (Place k F)}

/-- **The lift to a split torus is unique**: let `π'` be an automorphic representation of `T(𝔸)`, for a split torus `T`,
such that `r` maps the Satake parameters of `π` to the ones of `π'` at almost all places. Then `T(𝔸)` acts on `π'`
through the character `hπ.splitTorusLift r`. -/
theorem MapsParameters.apply_eq_splitTorusLift_smul
    (h : MapsParameters Gd (splitTorusDualGroup F m) r.toMonoidHom π π' S) (hS : Sᶜ.Finite) (hπ : IsAutomorphic π)
    (hπ' : IsAutomorphic π') (g : Points (splitTorus F m) (Adele k F)) (w : V') :
    π' g w = (hπ.splitTorusLift r g : ℂ) • w := by
  let z (j) := (splitTorusDualGroup F m).centralCoweight (splitTorusDualCharacter k F j)
  have hz (j) := isCentralPoint_centralCocharacter (z j)
  have hp (j) (u : Idele k F) (i) : SplitTorus.pointsMulEquiv (R := F)
      (Cocharacter.pointsHom (Adele k F) (centralCocharacter (z j)) u) i = if i = j then u else 1 := by
    rw [pointsMulEquiv_pointsHom_centralCocharacter, centralCoweight_splitTorusDualCharacter, Pi.single_apply]
    split_ifs <;> simp
  -- the points `g` with the asserted property form a submonoid, which contains the values of these cocharacters
  let N : Submonoid (Points (splitTorus F m) (Adele k F)) :=
    { carrier := {g | ∀ w, π' g w = (hπ.splitTorusLift r g : ℂ) • w}
      one_mem' w := by simp
      mul_mem' {g g'} hg hg' w := by
        rw [map_mul, mul_apply_eq_comp, hg' w, map_smul, hg w, map_mul, Units.val_mul, mul_smul, smul_comm] }
  have hN (j) (u : Idele k F) : Cocharacter.pointsHom (Adele k F) (centralCocharacter (z j)) u ∈ N := fun w ↦ by
    rw [hπ'.apply_pointsHom (hz j), h.centralCharacterAlong_eq hS hπ hπ', IsAutomorphic.splitTorusLift,
      splitTorusCharacter_apply]
    simp [hp, apply_ite]
  -- each point `g` is the product of the values of the coordinate cocharacters at its coordinates
  have hg : g = ∏ j, Cocharacter.pointsHom (Adele k F) (centralCocharacter (z j))
      (SplitTorus.pointsMulEquiv (R := F) g j) := by
    refine (SplitTorus.pointsMulEquiv (R := F)).injective (funext fun i ↦ ?_)
    rw [map_prod, Finset.prod_apply]
    simp [hp]
  exact (hg ▸ N.prod_mem fun j _ ↦ hN j _ : g ∈ N) w

/-- **Functoriality to a split torus, with uniqueness**: let `r` be an L-homomorphism to the L-group of a split torus
`T`, for some choice of the dual group of `T`. Let `S` be a set of places with a finite complement such that `r` is
trivial on inertia at the places of `S`, and `π` has a Satake parameter at each of them. Then exactly one character of
`T(𝔸)` is a functorial lift of `π` along `r` on `S`. -/
theorem existsUnique_isLiftOn_splitTorus (P : PinnedForm k (splitTorus F m)) {Hd : DualGroup (splitTorusRootData F m)}
    (r : LHom k Gd Hd) (hπ : IsAutomorphic π) (hS : Sᶜ.Finite)
    (hr : ∀ v ∈ S, ∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w)
    (hx : ∀ v ∈ S, ∀ Φ : GeometricFrobenius v, ∃ x, IsSatakeParameterAt Gd π Φ x) :
    ∃! χ : Points (splitTorus F m) (Adele k F) →* ℂˣ, IsLiftOn P r π (Representation.ofLinearCharacter χ) S := by
  -- the pinned isomorphism `e` to the standard dual group takes every lift to a lift along `e ∘ r`
  let e := DualGroup.pinnedIso Hd (splitTorusDualGroup F m)
  have h (χ) (hχ : IsLiftOn P r π (Representation.ofLinearCharacter χ) S) :
      χ = hπ.splitTorusLift ((e.toLHom k).comp r) := by
    have h' : MapsParameters Gd (splitTorusDualGroup F m) ((e.toLHom k).comp r).toMonoidHom π
        (Representation.ofLinearCharacter χ) S := ⟨hx, fun v hv Φ x hx ↦ (hχ.map_parameter v hv Φ x hx).toLHom e⟩
    refine MonoidHom.ext fun g ↦ Units.ext ?_
    simpa using h'.apply_eq_splitTorusLift_smul hS hπ hχ.isAutomorphic g 1
  exact existsUnique_of_exists_of_unique (exists_isLiftOn_splitTorus P r hπ hr hx) fun χ χ' hχ hχ' ↦
    (h χ hχ).trans (h χ' hχ').symm

end Functoriality
