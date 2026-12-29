/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearDual
public import Functoriality.Examples.GeneralLinearPinnedForm
public import Functoriality.Statement
import Functoriality.Automorphic.Admissible
import Functoriality.Automorphic.LocalComponent
import Functoriality.Dual.Hom
import Functoriality.Examples.GeneralLinearHyperspecial
import Functoriality.Examples.GeneralLinearSatake
import Functoriality.Examples.GeneralLinearSpherical
import Functoriality.IsomorphismInvariance
import Functoriality.Local.Hyperspecial
import Functoriality.Local.SatakeClass

/-!
# Automorphic representations of `GL_n`: good places and Satake parameters

Let `π` be an irreducible admissible representation of `GL_n(𝔸)`, for example an automorphic one. This file describes
the good places and the Satake parameters in the statement of the main theorem for such a `π`. The local theory is in
`Functoriality.Examples.GeneralLinearSpherical`: a spherical representation of `GL_n(F_v)` has exactly one conjugacy
class of Satake parameters.

* `isUnramifiedAt_generalLinear`: the group `GL_n` is unramified at every place.
* `isGoodPlace_generalLinear_iff`: for an L-homomorphism `r` from the L-group of `GL_n` to the one of `GL_m`, a place
  `v` is good exactly if `r` is trivial on inertia at `v` and `π` has a nonzero vector that is fixed by `GL_n(𝒪_v)`.
* `exists_forall_isSatakeParameterAt_generalLinear_iff`: if a hyperspecial subgroup at `v` fixes a nonzero vector of
  `π`, then the Satake parameters of `π` at `v` are the elements of one conjugacy class, and this class contains an
  element `diag(x₁, …, xₙ) ⋊ Φ`.
* `IsSatakeParameterAt.generalLinearParameter_iff`: the numbers `x₁, …, xₙ` are unique up to their order.
* `isFunctorialLift_generalLinear_iff`: functorial lifts from `GL_n` to an arbitrary group `H`. For an automorphic `π`
  it is enough to compare one Satake parameter at every good place `v`, for every geometric Frobenius `Φ`: there is a
  Satake parameter `diag(x₁, …, xₙ) ⋊ Φ` of `π` whose image under `r` is a Satake parameter of `π'`.
-/

@[expose] public section

open TauCeti Representation
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ### Good places -/

/-- The group `GL_n` is **unramified** at every place. -/
theorem isUnramifiedAt_generalLinear (n : ℕ) (v : Place k F) : IsUnramifiedAt (generalLinearRootData F n) v where
  exists_isBorelOver := ⟨_, isBorelOver_generalLinearBorel⟩
  galoisAction_eq_one w _ := by rw [generalLinearRootData_galoisAction, one_apply]

variable {n : ℕ} {π : Representation ℂ (Points (generalLinear F n) (Adele k F)) V} {Φ : GeometricFrobenius v}

/-- **Good places for `GL_n` and `GL_m`.** For an L-homomorphism `r` from the L-group of `GL_n` to the L-group of `GL_m`
and a representation `π` of `GL_n(𝔸)`, the place `v` is good exactly if `r` is trivial on inertia at `v` and `π` has a
nonzero vector that is fixed by `GL_n(𝒪_v)`. -/
theorem isGoodPlace_generalLinear_iff {m : ℕ} {r : LHom k (generalLinearDualGroup F n) (generalLinearDualGroup F m)} :
    IsGoodPlace r π v ↔
      (∀ w : WeilGroup k F, IsInertiaElement v w →
        r.toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w) ∧
      ∃ x ≠ 0, ∀ g ∈ generalLinearIntegralPoints n v, π (Points.ofLocal _ v g) x = x :=
  ⟨fun h ↦ ⟨h.lHom, exists_forall_mem_generalLinearIntegralPoints_apply_eq (σ := π.comp (Points.ofLocal _ v))
      h.exists_fixed⟩,
    fun h ↦ ⟨isUnramifiedAt_generalLinear n v, isUnramifiedAt_generalLinear m v, h.1, _,
      isHyperspecial_generalLinearIntegralPoints, h.2⟩⟩

/-! ### Satake parameters -/

/-- **The Satake parameters of a representation of `GL_n(𝔸)`.** Let `π` be an irreducible admissible representation of
`GL_n(𝔸)`, and `v` a place at which a hyperspecial subgroup fixes a nonzero vector of `π`. Then there is an element
`diag(x₁, …, xₙ) ⋊ Φ` such that the Satake parameters of `π` at `v` are its conjugates under the dual group. -/
theorem exists_forall_isSatakeParameterAt_generalLinear_iff (Φ : GeometricFrobenius v) (hπ : π.IsIrreducible)
    (ha : π.IsAdmissible)
    (h : ∃ K, IsHyperspecial (generalLinear F n) v K ∧ ∃ w ≠ 0, ∀ g ∈ K, π (Points.ofLocal _ v g) w = w) :
    ∃ x : Fin n → ℂˣ, ∀ y : (generalLinearDualGroup F n).LGroup k,
      IsSatakeParameterAt (generalLinearDualGroup F n) π Φ y ↔ ∃ g : (generalLinearDualGroup F n).Points,
        y = SemidirectProduct.inl g * generalLinearParameter x Φ.element * (SemidirectProduct.inl g)⁻¹ := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨W, _, _, σ, hσ⟩ := exists_isLocalComponent hπ ha v
  obtain ⟨x, hx⟩ := exists_forall_isSatakeParameter_generalLinear_iff Φ hσ.irreducible hσ.smooth
    ⟨K, hK, hσ.exists_ne_zero_forall_apply_eq hπ inferInstance hK.isCompact h⟩
  refine ⟨x, fun y ↦ ⟨fun ⟨W', _, _, σ', hσ', hy⟩ ↦ ?_, fun hy ↦ ⟨W, _, _, σ, hσ, (hx y).mpr hy⟩⟩⟩
  -- the local component is unique up to isomorphism
  obtain ⟨e⟩ := hσ'.nonempty_equiv hπ ha hσ
  exact (hx y).mp (hy.of_equiv e)

/-- **Uniqueness up to the order.** If `diag(x₁, …, xₙ) ⋊ Φ` is a Satake parameter of an irreducible admissible
representation of `GL_n(𝔸)`, then `diag(y₁, …, yₙ) ⋊ Φ` is one as well exactly if the `yᵢ` are a permutation of the
`xᵢ`. -/
theorem IsSatakeParameterAt.generalLinearParameter_iff (hπ : π.IsIrreducible) (ha : π.IsAdmissible)
    {x y : Fin n → ℂˣ}
    (hx : IsSatakeParameterAt (generalLinearDualGroup F n) π Φ (generalLinearParameter x Φ.element)) :
    IsSatakeParameterAt (generalLinearDualGroup F n) π Φ (generalLinearParameter y Φ.element) ↔
      ∃ s : Equiv.Perm (Fin n), y = x ∘ s := by
  obtain ⟨W, _, _, σ, hσ, hx⟩ := hx
  refine ⟨fun ⟨W', _, _, σ', hσ', hy⟩ ↦ ?_, fun ⟨s, hs⟩ ↦
    ⟨W, _, _, σ, hσ, hs ▸ hx.generalLinearParameter_comp_perm s⟩⟩
  obtain ⟨e⟩ := hσ'.nonempty_equiv hπ ha hσ
  exact hx.exists_perm_generalLinear (hy.of_equiv e)

variable {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData H ι X Y} {Hd : DualGroup D} {P : PinnedForm k H}
  {r : LHom k (generalLinearDualGroup F n) Hd} {V' : Type} [AddCommGroup V'] [Module ℂ V']
  {π' : Representation ℂ (Points H (Adele k F)) V'}

/-- **Functorial lifts from `GL_n`.** Let `π` be an automorphic representation of `GL_n(𝔸)`, and `r` an L-homomorphism
to the L-group of a group `H`. A representation `π'` of `H(𝔸)` is a functorial lift of `π` along `r` exactly if it is
automorphic, has a nonzero vector that is fixed by the standard subgroups at the good places, and at every good place,
for every geometric Frobenius `Φ`, there is a Satake parameter `diag(x₁, …, xₙ) ⋊ Φ` of `π` whose image under `r` is a
Satake parameter of `π'`. -/
theorem isFunctorialLift_generalLinear_iff (hπ : IsAutomorphic π) :
    IsFunctorialLift P r π π' ↔ IsAutomorphic π' ∧ (∃ w ≠ 0, ∀ h ∈ P.level (goodPlaces r π), π' h w = w) ∧
      ∀ v ∈ goodPlaces r π, ∀ Φ : GeometricFrobenius v, ∃ x : Fin n → ℂˣ,
        IsSatakeParameterAt (generalLinearDualGroup F n) π Φ (generalLinearParameter x Φ.element) ∧
          IsSatakeParameterAt Hd π' Φ (r.toMonoidHom (generalLinearParameter x Φ.element)) := by
  have key (v : Place k F) (hv : v ∈ goodPlaces r π) (Φ : GeometricFrobenius v) :=
    exists_forall_isSatakeParameterAt_generalLinear_iff Φ hπ.irreducible hπ.isAdmissible hv.exists_fixed
  refine ⟨fun h ↦ ⟨h.isAutomorphic, h.exists_fixed, fun v hv Φ ↦ ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦
    ⟨h₁, h₁.isAdmissible, h₂, fun v hv Φ ↦ ?_, fun v hv Φ y hy ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := key v hv Φ
    have hx' := (hx (generalLinearParameter x Φ.element)).mpr ⟨1, by rw [map_one, one_mul, inv_one, mul_one]⟩
    exact ⟨x, hx', h.map_parameter v hv Φ _ hx'⟩
  · obtain ⟨x, hx, -⟩ := h₃ v hv Φ
    exact ⟨_, hx⟩
  · -- `y` is conjugate to the given parameter, so the image of `y` is conjugate to its image
    obtain ⟨x, hx, W, _, _, σ, hσ, hx'⟩ := h₃ v hv Φ
    obtain ⟨z, hz⟩ := key v hv Φ
    obtain ⟨g, hg⟩ := (hz _).mp hx
    obtain ⟨g', hg'⟩ := (hz _).mp hy
    obtain ⟨c, hc⟩ := r.exists_conj (x := generalLinearParameter x Φ.element) (y := y) ⟨g' * g⁻¹, by
      rw [hg, hg']
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]⟩
    exact ⟨W, _, _, σ, hσ, hc ▸ hx'.conj c⟩

end Functoriality
