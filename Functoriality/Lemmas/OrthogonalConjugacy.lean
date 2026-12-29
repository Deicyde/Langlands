/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner
import TauCeti.LinearAlgebra.Reflection

/-!
# Representations with values in orthogonal and symplectic groups

Let `k` be an algebraically closed field of characteristic different from two, `V` a
finite-dimensional space with a nondegenerate form that is symmetric or alternating, and `Γ` a
group. Two representations of `Γ` on `V` that preserve the form are conjugate under the isometry
group `O(V)` or `Sp(V)` as soon as they are isomorphic as representations. Nothing else is needed:
the representations need not be semisimple, `Γ` carries no topology, and the characteristic may be
positive. The same holds for representations that multiply the form by scalars, provided that both
have the same multiplier.

The proof is TauCeti's `LinearMap.BilinForm.exists_isometryEquiv_of_intertwine`: if `u` intertwines
the two representations, the two forms differ by the operator `u* u`, which commutes with the first
representation; its square root `b` can be taken to be a polynomial in it, and `u b⁻¹` is an
isometry that still intertwines.

For a symmetric form an isometry has determinant `1` or `-1`. So two representations with values in
`SO(V)`, or in `O(V)`, that are isomorphic on `V` are conjugate under `SO(V)`, possibly after one of
them is conjugated by an isometry `τ` of determinant `-1` that is fixed once and for all. A
reflection is such a `τ`.

These statements are used for Theorems 5.5 and 5.6: a parameter with values in an even special
orthogonal group, or in a group of even orthogonal similitudes, extended by the exchange of the two
ends of the Dynkin diagram, is determined by its standard representation and its multiplier, up to
conjugacy and that exchange.

## Main results

* `exists_equiv_isometry`: isomorphic representations that preserve nondegenerate symmetric (or
  alternating) forms up to the same multiplier are isomorphic by an isometry.
* `exists_specialIsometryGroup_intertwining`: for symmetric forms, the isometry can be taken of
  determinant one, up to the twist by `τ`.
* `exists_isometryGroup_conj`, `exists_specialIsometryGroup_conj`: the same for homomorphisms to
  `O(V)`, `Sp(V)` and `SO(V)`.
* `exists_mem_isometryGroup_det_eq_neg_one`: a `τ` as above exists if `V ≠ 0`.
-/

@[expose] public section

open LinearMap (BilinForm isometryGroup)
open LinearMap.BilinForm (specialIsometryGroup)

namespace Functoriality

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Over a field of characteristic different from two, every nondegenerate symmetric form on a
nonzero finite-dimensional space has an isometry of order two and determinant `-1`, namely a
reflection. -/
theorem exists_mem_isometryGroup_det_eq_neg_one (h2 : (2 : k) ≠ 0) {B : BilinForm k V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) [Nontrivial V] :
    ∃ τ ∈ isometryGroup B, τ * τ = 1 ∧ LinearEquiv.det τ = -1 := by
  have := invertibleOfNonzero h2
  -- the reflection in a vector `v` with `B v v ≠ 0`
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero hB.ne_zero
    ⟨fun x y ↦ hs.eq x y⟩
  have hf : ((2 / B v v) • B v) v = 2 := by simp [hv]
  refine ⟨Module.reflection hf, LinearMap.mem_isometryGroup_iff.2 fun x y ↦ ?_,
    LinearEquiv.ext (Module.involutive_reflection hf), Module.det_reflection hf⟩
  simp only [Module.reflection_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul,
    LinearMap.sub_apply, hs.eq x v]
  field_simp
  ring

/-- An isometry of a nondegenerate form has determinant `1` or `-1`. -/
private theorem det_eq_one_or_eq_neg_one {B : BilinForm k V} (hB : B.Nondegenerate)
    {g : V ≃ₗ[k] V} (hg : g ∈ isometryGroup B) :
    LinearEquiv.det g = 1 ∨ LinearEquiv.det g = -1 := by
  have h := (LinearMap.BilinForm.mem_isometryGroup.1 hg).det_sq_eq_one (Module.finBasis k V)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).1 hB))
  rw [sq] at h
  exact (mul_self_eq_one_iff.1 h).imp (fun h ↦ Units.ext (by simpa using h))
    fun h ↦ Units.ext (by simpa using h)

variable [IsAlgClosed k] {Γ : Type*} [Group Γ]

/-- **Isomorphic orthogonal (or symplectic) representations are isometric.** Let `ρ₁` and `ρ₂` be
finite-dimensional representations of a group `Γ` over an algebraically closed field of
characteristic different from two, which multiply nondegenerate forms `B₁` and `B₂`, both symmetric
or both alternating, by the same function `μ` on `Γ`. If `ρ₁` and `ρ₂` are isomorphic, then there
is an isomorphism between them that carries `B₁` to `B₂`. -/
theorem exists_equiv_isometry {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [FiniteDimensional k V₁] [AddCommGroup V₂] [Module k V₂] (h2 : (2 : k) ≠ 0)
    {B₁ : BilinForm k V₁} {B₂ : BilinForm k V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (hB : B₁.IsSymm ∧ B₂.IsSymm ∨ B₁.IsAlt ∧ B₂.IsAlt)
    {ρ₁ : Representation k Γ V₁} {ρ₂ : Representation k Γ V₂} {μ : Γ → k}
    (h₁ : ∀ γ x y, B₁ (ρ₁ γ x) (ρ₁ γ y) = μ γ * B₁ x y)
    (h₂ : ∀ γ x y, B₂ (ρ₂ γ x) (ρ₂ γ y) = μ γ * B₂ x y) (e : ρ₁.Equiv ρ₂) :
    ∃ h : ρ₁.Equiv ρ₂, ∀ x y, B₂ (h x) (h y) = B₁ x y := by
  obtain ⟨ε, hε₁, hε₂⟩ : ∃ ε : k, (∀ x y, B₁ y x = ε * B₁ x y) ∧ ∀ x y, B₂ y x = ε * B₂ x y := by
    rcases hB with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨1, fun x y ↦ by rw [one_mul, h.eq], fun x y ↦ by rw [one_mul, h'.eq]⟩
    · exact ⟨-1, fun x y ↦ by rw [neg_one_mul, h.neg_eq], fun x y ↦ by rw [neg_one_mul, h'.neg_eq]⟩
  have he (γ : Γ) (x : V₁) : e.toLinearEquiv (ρ₁ γ x) = ρ₂ γ (e.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap γ x
  -- the adjoint of `ρ₁ γ` is `μ γ • ρ₁ γ⁻¹`, and `e` respects these adjoints
  obtain ⟨g, hg⟩ := LinearMap.BilinForm.exists_isometryEquiv_of_intertwine h2 hB₁ hB₂ hε₁ hε₂
    (X := fun γ ↦ ρ₁ γ) (X' := fun γ ↦ μ γ • ρ₁ γ⁻¹) (Y := fun γ ↦ ρ₂ γ)
    (Y' := fun γ ↦ μ γ • ρ₂ γ⁻¹) (fun γ x y ↦ by simpa using h₁ γ x (ρ₁ γ⁻¹ y))
    (fun γ x y ↦ by simpa using h₂ γ x (ρ₂ γ⁻¹ y)) e.toLinearEquiv he fun γ x ↦ by simp [he]
  exact ⟨.mk g.toLinearEquiv fun γ ↦ LinearMap.ext (hg γ), fun x y ↦ g.map_app' x y⟩

/-- **Isomorphic even orthogonal representations are conjugate under `SO(V)` up to one exchange.**
Let `ρ₁` and `ρ₂` be isomorphic representations of `Γ` on `V` that multiply a nondegenerate
symmetric form by the same function `μ` on `Γ`, and let `τ` be an isometry of determinant `-1`.
Then some isometry `h` of determinant one satisfies `h ρ₁ h⁻¹ = ρ₂` or `h (τ ρ₁ τ⁻¹) h⁻¹ = ρ₂`. -/
theorem exists_specialIsometryGroup_intertwining (h2 : (2 : k) ≠ 0) {B : BilinForm k V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) {ρ₁ ρ₂ : Representation k Γ V} {μ : Γ → k}
    (h₁ : ∀ γ x y, B (ρ₁ γ x) (ρ₁ γ y) = μ γ * B x y)
    (h₂ : ∀ γ x y, B (ρ₂ γ x) (ρ₂ γ y) = μ γ * B x y) (e : ρ₁.Equiv ρ₂)
    {τ : V ≃ₗ[k] V} (hτ : τ ∈ isometryGroup B) (hdet : LinearEquiv.det τ = -1) :
    ∃ h ∈ specialIsometryGroup B,
      (∀ γ x, h (ρ₁ γ x) = ρ₂ γ (h x)) ∨ ∀ γ x, h (τ (ρ₁ γ (τ.symm x))) = ρ₂ γ (h x) := by
  obtain ⟨g, hg⟩ := exists_equiv_isometry h2 hB hB (.inl ⟨hs, hs⟩) h₁ h₂ e
  have hmem : g.toLinearEquiv ∈ isometryGroup B := LinearMap.mem_isometryGroup_iff.2 hg
  have hint (γ : Γ) (x : V) : g.toLinearEquiv (ρ₁ γ x) = ρ₂ γ (g.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ g.toIntertwiningMap γ x
  rcases det_eq_one_or_eq_neg_one hB hmem with h | h
  · exact ⟨g.toLinearEquiv, LinearMap.BilinForm.mem_specialIsometryGroup_iff.2 ⟨hmem, h⟩, .inl hint⟩
  · refine ⟨g.toLinearEquiv * τ⁻¹, LinearMap.BilinForm.mem_specialIsometryGroup_iff.2
      ⟨mul_mem hmem (inv_mem hτ), ?_⟩, .inr fun γ x ↦ ?_⟩
    · rw [map_mul, map_inv, h, hdet, mul_inv_cancel]
    · have hτ' (y : V) : τ⁻¹ (τ y) = y := τ.symm_apply_apply y
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hτ', hint]
      rfl

/-- **Homomorphisms to `O(V)` or `Sp(V)` that are conjugate under `GL(V)` are conjugate under
`O(V)` or `Sp(V)`**: here `B` is a nondegenerate symmetric or alternating form on the
finite-dimensional space `V`, over an algebraically closed field of characteristic different from
two, and `isometryGroup B` is its group of isometries. -/
theorem exists_isometryGroup_conj (h2 : (2 : k) ≠ 0) {B : BilinForm k V} (hB : B.Nondegenerate)
    (hs : B.IsSymm ∨ B.IsAlt) {f₁ f₂ : Γ →* isometryGroup B} {g : V ≃ₗ[k] V}
    (hg : ∀ γ, g * f₁ γ * g⁻¹ = f₂ γ) : ∃ h : isometryGroup B, ∀ γ, h * f₁ γ * h⁻¹ = f₂ γ := by
  let ρ (f : Γ →* isometryGroup B) : Representation k Γ V :=
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (isometryGroup B).subtype).comp f
  have hρ (f : Γ →* isometryGroup B) (γ : Γ) (x y : V) :
      B (ρ f γ x) (ρ f γ y) = (1 : Γ → k) γ * B x y := by
    rw [Pi.one_apply, one_mul]
    exact LinearMap.mem_isometryGroup_iff.1 (f γ).2 x y
  obtain ⟨h, hh⟩ := exists_equiv_isometry h2 hB hB (hs.imp (fun h ↦ ⟨h, h⟩) fun h ↦ ⟨h, h⟩)
    (hρ f₁) (hρ f₂) (.mk g fun γ ↦ LinearMap.ext fun x ↦
      LinearEquiv.congr_fun (mul_inv_eq_iff_eq_mul.1 (hg γ)) x)
  refine ⟨⟨h.toLinearEquiv, LinearMap.mem_isometryGroup_iff.2 hh⟩, fun γ ↦
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (LinearEquiv.ext ?_))⟩
  exact Representation.IntertwiningMap.isIntertwining _ _ h.toIntertwiningMap γ

/-- **Homomorphisms to `SO(V)` that are conjugate under `GL(V)` are conjugate under `SO(V)` up to
one exchange**: here `B` is a nondegenerate symmetric form on the finite-dimensional space `V`,
over an algebraically closed field of characteristic different from two, `specialIsometryGroup B`
is its group of isometries of determinant one, and `τ` is any fixed isometry of determinant `-1`,
for example a reflection. -/
theorem exists_specialIsometryGroup_conj (h2 : (2 : k) ≠ 0) {B : BilinForm k V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) {f₁ f₂ : Γ →* specialIsometryGroup B} {g : V ≃ₗ[k] V}
    (hg : ∀ γ, g * f₁ γ * g⁻¹ = f₂ γ) {τ : V ≃ₗ[k] V} (hτ : τ ∈ isometryGroup B)
    (hdet : LinearEquiv.det τ = -1) :
    ∃ h : specialIsometryGroup B, (∀ γ, h * f₁ γ * h⁻¹ = f₂ γ) ∨
      ∀ γ, h * (τ * f₁ γ * τ⁻¹) * (h : V ≃ₗ[k] V)⁻¹ = f₂ γ := by
  let ρ (f : Γ →* specialIsometryGroup B) : Representation k Γ V :=
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (specialIsometryGroup B).subtype).comp
      f
  have hρ (f : Γ →* specialIsometryGroup B) (γ : Γ) (x y : V) :
      B (ρ f γ x) (ρ f γ y) = (1 : Γ → k) γ * B x y := by
    rw [Pi.one_apply, one_mul]
    exact LinearMap.mem_isometryGroup_iff.1
      (LinearMap.BilinForm.mem_specialIsometryGroup_iff.1 (f γ).2).1 x y
  obtain ⟨h, hmem, hh⟩ := exists_specialIsometryGroup_intertwining h2 hB hs (hρ f₁) (hρ f₂)
    (.mk g fun γ ↦ LinearMap.ext fun x ↦
      LinearEquiv.congr_fun (mul_inv_eq_iff_eq_mul.1 (hg γ)) x) hτ hdet
  refine ⟨⟨h, hmem⟩, hh.imp (fun hh γ ↦ ?_) fun hh γ ↦ ?_⟩
  · exact mul_inv_eq_iff_eq_mul.2 (Subtype.ext (LinearEquiv.ext (hh γ)))
  · exact mul_inv_eq_iff_eq_mul.2 (LinearEquiv.ext (hh γ))

end Functoriality
