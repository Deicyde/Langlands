/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.MonodromyGroup

/-!
# Twists of parameters by central elements

Let `φ` be a parameter of a topological group `Γ` with values in `D ⋊ Δ`, and let `deg : Γ → ℤ` be a homomorphism. In
the main example `Γ` is the Weil group of an open curve over a finite field, and `deg` is the degree. This file has the
definitions for the decomposition `φ γ = s ^ deg γ * φ' γ` of Theorem 3.4 of the paper.

* `LParameter.twist φ deg hdeg s hs`: the parameter `γ ↦ s ^ deg γ * φ γ`, for a point `s` of `D` that commutes with the
  image of `φ`.
* `LParameter.IsNormalization φ deg s φ'`: the statement that `φ γ = s ^ deg γ * φ' γ` with a point `s` of
  `connectedCenter φ`, and that the Zariski closure of the image of `φ'` has the same identity component as the Zariski
  closure of the image of the elements of degree zero. For `s = 1` see `LParameter.isNormalization_one_iff`.

*The sign.* For Weil groups, `deg` is the degree of this project, which is positive on arithmetic Frobenius elements. In
the paper it is positive on geometric Frobenius elements, so the element `s` of the paper is the inverse of the element
`s` here.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open TauCeti CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (semidirectPoint)

namespace Functoriality.LParameter

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}

/-! ### Twists -/

section Twist

variable [IsTopologicalRing K] [DiscreteTopology Q]

/-- Conjugation by `s` fixes `φ` if and only if `s` commutes with the elements `(φ γ, η γ)` of `D(K) ⋊ Δ`. -/
theorem smul_eq_self_iff {φ : LParameter ρ η K} {s : WithConv (H →ₐ[K] K)} :
    s • φ = φ ↔ ∀ γ, s * φ γ = φ γ * pointsAction ρ K (η γ) s :=
  LParameter.ext_iff.trans <| forall_congr' fun γ ↦ by rw [LParameter.smul_apply, mul_inv_eq_iff_eq_mul]

/-- Conjugation by `s` fixes `φ` if and only if `s` commutes with the points `(φ γ, η γ)` of the group `D ⋊ Δ`. -/
theorem smul_eq_self_iff_commute [Finite Q] {φ : LParameter ρ η K} {s : WithConv (H →ₐ[K] K)} :
    s • φ = φ ↔ ∀ γ, Commute (semidirectPoint ρ K (inl s)) (semidirectPointHom φ γ) := by
  refine smul_eq_self_iff.trans (forall_congr' fun γ ↦ ?_)
  rw [semidirectPointHom_apply, commute_iff_eq, ← map_mul, ← map_mul,
    (ConstantGroup.semidirectPoint_injective ρ).eq_iff, SemidirectProduct.ext_iff]
  simp

/-- The **twist** of a parameter `φ` by an element `s` of `D(K)` with `s • φ = φ`, that is, by an element that commutes
with the image of `φ`: the parameter `γ ↦ s ^ deg γ * φ γ`, for a continuous homomorphism `deg : Γ → ℤ`. -/
noncomputable def twist (φ : LParameter ρ η K) (deg : Γ →* Multiplicative ℤ) (hdeg : Continuous deg)
    (s : WithConv (H →ₐ[K] K)) (hs : s • φ = φ) : LParameter ρ η K where
  toCrossedCocycle := ⟨fun γ ↦ s ^ (deg γ).toAdd * φ γ, fun γ δ ↦ by
    have h := smul_eq_self_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 hs) (deg δ).toAdd :
      s ^ (deg δ).toAdd ∈ MulAction.stabilizer _ φ) γ
    rw [map_mul, toAdd_mul, zpow_add, φ.apply_mul, map_mul, mul_assoc, ← mul_assoc (s ^ (deg δ).toAdd), h]
    simp only [mul_assoc]
    rfl⟩
  isCondensedFamily' := .mul (.of_isLocallyConstant <|
    ((IsLocallyConstant.iff_continuous _).2 hdeg).comp fun n ↦ s ^ n.toAdd) φ.isCondensedFamily

/-- The value of a twist. -/
@[simp]
theorem twist_apply (φ : LParameter ρ η K) (deg : Γ →* Multiplicative ℤ) (hdeg : Continuous deg)
    (s : WithConv (H →ₐ[K] K)) (hs : s • φ = φ) (γ : Γ) :
    twist φ deg hdeg s hs γ = s ^ (deg γ).toAdd * φ γ := by
  rw [twist, LParameter.mk_apply]
  rfl

end Twist

/-! ### Normalizations -/

variable [Finite Q] [PerfectField K]

/-- Let `deg : Γ → ℤ` be a homomorphism with the kernel `P`. A **normalization** of a parameter `φ` with respect to
`deg` is a pair of a point `s` of the connected centre of the Zariski closure of the image of `φ` and a parameter `φ'`
with `φ γ = s ^ deg γ * φ' γ`, such that the Zariski closure of the image of `φ'` has the same identity component as the
Zariski closure of `φ(P)`. -/
structure IsNormalization (φ : LParameter ρ η K) (deg : Γ →* Multiplicative ℤ) (s : WithConv (H →ₐ[K] K))
    (φ' : LParameter ρ η K) : Prop where
  /-- The element `s` is a point of the connected centre. -/
  mem_connectedCenter : s ∈ subgroupPoints (connectedCenter φ)
  /-- The parameter `φ` is the product of the powers of `s` and of `φ'`. -/
  apply_eq (γ : Γ) : φ γ = s ^ (deg γ).toAdd * φ' γ
  /-- The Zariski closures of `φ'(Γ)` and of `φ(P)` have the same identity component. -/
  identityComponent_eq : (zariskiClosure φ').identityComponent = (zariskiClosureOn φ deg.ker).identityComponent

/-- A parameter and its normalization agree on the elements of degree zero. -/
theorem IsNormalization.apply_eq_of_mem_ker {φ φ' : LParameter ρ η K} {deg : Γ →* Multiplicative ℤ}
    {s : WithConv (H →ₐ[K] K)} (h : IsNormalization φ deg s φ') {γ : Γ} (hγ : γ ∈ deg.ker) : φ' γ = φ γ := by
  rw [h.apply_eq γ, MonoidHom.mem_ker.1 hγ, toAdd_one, zpow_zero, one_mul]

/-- A parameter `φ` is its own normalization, with `s = 1`, if and only if the Zariski closures of `φ(P)` and of `φ(Γ)`
have the same identity component. -/
theorem isNormalization_one_iff {φ φ' : LParameter ρ η K} {deg : Γ →* Multiplicative ℤ} :
    IsNormalization φ deg 1 φ' ↔
      φ' = φ ∧ (zariskiClosureOn φ deg.ker).identityComponent = (zariskiClosure φ).identityComponent := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain rfl : φ' = φ := LParameter.ext fun γ ↦ by rw [h.apply_eq, one_zpow, one_mul]
    exact ⟨rfl, h.identityComponent_eq.symm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨one_mem _, fun γ ↦ by rw [one_zpow, one_mul], h.symm⟩

end Functoriality.LParameter
