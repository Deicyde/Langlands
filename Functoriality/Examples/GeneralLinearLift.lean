/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearDeterminant
public import Functoriality.Examples.GeneralLinearPrincipalHom
public import Functoriality.FunctionField.Idele
public import Functoriality.Statement
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Functoriality.Automorphic.Admissible
import Functoriality.Automorphic.Character
import Functoriality.Automorphic.LocalCharacter
import Functoriality.Examples.GeneralLinearGlobal
import Functoriality.Examples.GeneralLinearSatake
import Functoriality.Examples.MultiplicativeGroup
import Functoriality.Group.CharacterPoints
import Functoriality.Group.Density
import Functoriality.Group.StandardSubgroup.Bounded
import Functoriality.IsomorphismInvariance

/-!
# The one-dimensional automorphic representations of `GL_n` as functorial lifts

Let `F` be a global function field and `ω` a character of the ideles of `F` that has an open kernel and is trivial on
`Fˣ`. This file proves the statement of the main theorem of the project for the groups `𝔾ₘ` and `GL_n` and the
L-homomorphism `principalLHom`, which is

`z ⋊ w ↦ diag(z |w| ^ ((n - 1) / 2), z |w| ^ ((n - 3) / 2), …, z |w| ^ ((1 - n) / 2)) ⋊ w`.

A functorial lift of `ω` is the one-dimensional representation `ω ∘ det` of `GL_n(𝔸)`. The proof does not use the
theorem `langlands_functoriality`, which is an open goal. This is a test of the definitions in its statement in a case
where the target group has roots: the Satake parameters contain powers of `q_v ^ (1/2)`, which come from the modulus
character on the side of the representations and from the norm of the Weil group on the side of the L-groups.

* `isAutomorphic_comp_generalLinearDet`: the representation `ω ∘ det` is automorphic.
* `isGoodPlace_principalLHom_iff`: a place is good for `ω` and `principalLHom` exactly if `ω` is unramified there.
* `isSatakeParameterAt_comp_generalLinearDet`: at such a place `ω ∘ det` has the Satake parameter
  `diag(ω(ϖ) |Φ| ^ ((n + 1) / 2 - i))_i ⋊ Φ`, for `i = 1, …, n`.
* `isFunctorialLift_comp_generalLinearDet`: the representation `ω ∘ det` is a functorial lift of `ω`.
* `exists_isFunctorialLift_principalLHom`: every automorphic representation of `𝔾ₘ(𝔸)` belongs to a character `ω`, so it
  has a lift of this form.

The facts about `ω` as an automorphic representation of `𝔾ₘ(𝔸)` are in `Functoriality.Examples.MultiplicativeGroup`.

The main theorem is stated for every pinned form of the target group, and the last two statements are proved in the same
generality. A functorial lift has a nonzero vector that is fixed by the standard subgroups at the good places. For
`ω ∘ det` this means that `ω ∘ det` is trivial on them. This holds for every pinned form of `GL_n`, because the values
of the determinant on a standard subgroup are units (`PinnedForm.ord_characterValue_of_mem_standardSubgroup`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F} {n : ℕ}
  {ω : Idele k F →* ℂˣ}

/-- The local component of the character `ω ∘ det` is `ω_v ∘ det`. -/
private theorem comp_generalLinearDet_comp_ofLocal (ω : Idele k F →* ℂˣ) (v : Place k F) :
    (ω.comp (generalLinearDet F n (Adele k F))).comp (Points.ofLocal _ v) =
      (ω.comp (Idele.ofLocal v).toMonoidHom).comp (generalLinearDet F n v.Completion) :=
  MonoidHom.ext fun g ↦ congrArg ω (characterValue_ofLocal _ v g)

/-- If a character `ω` of the ideles has an open kernel and is trivial on `Fˣ`, then the one-dimensional representation
`ω ∘ det` of `GL_n(𝔸)` is **automorphic**. -/
theorem isAutomorphic_comp_generalLinearDet (hω : IsSmoothCharacter ω) (h : ∀ a : Fˣ, ω (Idele.rational k a) = 1)
    (n : ℕ) : IsAutomorphic (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n (Adele k F)))) :=
  isAutomorphic_ofLinearCharacter (hω.comp (GroupLike.continuous_characterValue _)) fun γ ↦
    (congrArg ω (characterValue_rational _ γ)).trans (h _)

/-- **The Satake parameter of `ω ∘ det`**, for a character `ω` that is unramified at `v`, is
`diag(ω(ϖ) |Φ| ^ ((n + 1) / 2 - i))_i ⋊ Φ`, for `i = 1, …, n`, where `|Φ| = q_v⁻¹` is the norm of the geometric
Frobenius element. -/
theorem isSatakeParameterAt_comp_generalLinearDet (hω : IsSmoothCharacter ω)
    (hv : IsUnramifiedCharacter (ω.comp (Idele.ofLocal v).toMonoidHom)) {Φ : GeometricFrobenius v} {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    IsSatakeParameterAt (generalLinearDualGroup F n)
      (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n (Adele k F)))) Φ
      (generalLinearParameter
        (fun i ↦ ω (Idele.ofLocal v ϖ) * WeilGroup.sqrtNorm k F Φ.element ^ ((n : ℤ) - 1 - 2 * i)) Φ.element) := by
  rw [isSatakeParameterAt_ofLinearCharacter_iff (hω.comp (GroupLike.continuous_characterValue _)),
    comp_generalLinearDet_comp_ofLocal]
  -- the norm of the Frobenius element is `1 / q`, so the entries come in the opposite order
  have h := (isSatakeParameter_comp_generalLinearDet (n := n) hv (Φ := Φ) hϖ).generalLinearParameter_comp_perm
    Fin.revPerm
  convert h using 3 with i
  rw [Function.comp_apply, Φ.sqrtNorm_element, inv_zpow', Fin.revPerm_apply, Fin.val_rev]
  congr 2
  have := i.2
  omega

/-- For the L-homomorphism `principalLHom` and a character `ω` of the ideles, a place is **good** exactly if `ω` is
unramified there. -/
theorem isGoodPlace_principalLHom_iff : IsGoodPlace (principalLHom k F n)
    (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom)) v ↔
      IsUnramifiedCharacter (ω.comp (Idele.ofLocal v).toMonoidHom) :=
  isGoodPlace_gm_iff.trans ⟨fun h ↦ h.2.2, fun h ↦
    ⟨isUnramifiedAt_generalLinear n v, fun _ hw ↦ principalLHom_inr_of_isInertiaElement k F n hw, h⟩⟩

/-- **A functorial lift of a character**: let `ω` be a character of the ideles with open kernel that is trivial on `Fˣ`.
The one-dimensional automorphic representation `ω ∘ det` of `GL_n(𝔸)` is a functorial lift of `ω` along the
L-homomorphism `z ⋊ w ↦ diag(z |w| ^ ((n + 1) / 2 - i))_i ⋊ w`, for every pinned form of `GL_n`. -/
theorem isFunctorialLift_comp_generalLinearDet (P : PinnedForm k (generalLinear F n)) (hω : IsSmoothCharacter ω)
    (h : ∀ a : Fˣ, ω (Idele.rational k a) = 1) :
    IsFunctorialLift P (principalLHom k F n)
      (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom))
      (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n (Adele k F)))) := by
  have h' := isAutomorphic_comp_generalLinearDet hω h n
  refine ⟨h', h'.isAdmissible, ⟨1, one_ne_zero, fun g hg ↦ ?_⟩, fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩
  · -- the kernel of `ω ∘ det` is closed, and it contains all local components of an element of the level subgroup
    rw [Representation.ofLinearCharacter_apply, mul_one, Units.val_eq_one]
    refine MonoidHom.mem_ker.mp (Points.mem_of_forall_ofLocal_toLocal_mem
      (Subgroup.isClosed_of_isOpen _ (isSmoothCharacter_iff.mp (hω.comp (GroupLike.continuous_characterValue _))))
      fun v ↦ ?_)
    by_cases hv : v ∈ goodPlaces (principalLHom k F n)
      (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom))
    · exact (DFunLike.congr_fun (comp_generalLinearDet_comp_ofLocal ω v) (Points.toLocal _ v g)).trans
        (isUnramifiedCharacter_units_iff.mp (isGoodPlace_principalLHom_iff.mp hv) _
          (P.ord_characterValue_of_mem_standardSubgroup _ (hg.1 v hv)))
    · rw [hg.2 v hv, map_one]
      exact one_mem _
  · obtain ⟨ϖ, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    exact ⟨_, (isSatakeParameterAt_gm_iff (ϖ := .mk0 ϖ hϖ.1) hω hϖ.2).mpr ⟨isGoodPlace_principalLHom_iff.mp hv, rfl⟩⟩
  · obtain ⟨ϖ, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    obtain ⟨hv', rfl⟩ := (isSatakeParameterAt_gm_iff (ϖ := .mk0 ϖ hϖ.1) hω hϖ.2).mp hx
    exact (principalLHom_apply k F n _ _) ▸ isSatakeParameterAt_comp_generalLinearDet hω hv' hϖ.2

/-- **The main theorem for `𝔾ₘ`, `GL_n` and the L-homomorphism `principalLHom`**: every automorphic representation `π`
of `𝔾ₘ(𝔸)` is given by a character `ω` of the ideles, and `ω ∘ det` is a functorial lift of `π`. -/
theorem exists_isFunctorialLift_principalLHom (P : PinnedForm k (generalLinear F n)) {V : Type} [AddCommGroup V]
    [Module ℂ V] {π : Representation ℂ (Points (splitTorus F 1) (Adele k F)) V} (hπ : IsAutomorphic π) :
    ∃ ω : Idele k F →* ℂˣ,
      Nonempty (π.Equiv (Representation.ofLinearCharacter (ω.comp (gmPointsEquiv F (Adele k F)).toMonoidHom))) ∧
        IsFunctorialLift P (principalLHom k F n) π
          (Representation.ofLinearCharacter (ω.comp (generalLinearDet F n (Adele k F)))) := by
  obtain ⟨ω, hω, h, ⟨e⟩⟩ := hπ.exists_equiv_gm
  exact ⟨ω, ⟨e⟩, (isFunctorialLift_comp_generalLinearDet P hω h).of_equiv e.symm (.refl _)⟩

end Functoriality
