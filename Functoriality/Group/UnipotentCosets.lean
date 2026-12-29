/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character

/-!
# Cosets of unipotent subgroups

Let `G` be an affine algebraic group over a field `F` and `U` a closed subgroup that consists of unipotent elements, for
example the group `N` of a parabolic subgroup. This file proves that finitely many functions on `G` separate the cosets
of `U`: there are functions `c 1, …, c r` such that for every reduced `F`-algebra `A`, two points `x` and `y` of `G(A)`
have the same values at all `c i` exactly when `x⁻¹ y` lies in `U(A)`.

By Chevalley's theorem `U` is the stabilizer of a line in a representation of `G`. A unipotent element that preserves a
line fixes the vectors of the line. So `U` is the stabilizer of a vector `v`, and for the functions `c i` one can take
the coordinates of `x v`. The second step uses that `A` is reduced: over a ring with a nilpotent element `ε ≠ 0`, the
multiplication by `1 + ε` is unipotent, but it does not fix all vectors.

* `Points.exists_inv_mul_mem_iff_forall_ofConv_eq` is the statement for a closed subgroup `U`. The subgroup is given by
  the Hopf ideal `I` of the functions that vanish on it, so the condition `x ∈ U(A)` reads `∀ h ∈ I, x.ofConv h = 0`.
* `ParabolicSubgroup.exists_inv_mul_mem_unipotentPoints_iff_forall_ofConv_eq` is the statement for the group `N` of a
  parabolic subgroup.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Theorem 4.27 (Chevalley's theorem).
-/

@[expose] public section

open TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

variable {F : Type} [Field F]

section Comodule

variable {H M A : Type} [CommRing H] [HopfAlgebra F H] [AddCommGroup M] [Module F M] [Comodule F H M] [CommRing A]
  [Algebra F A]

/-- Two points move a vector `v` to the same vector exactly when they have the same values at the coordinates of the
orbit map of `v`. -/
private theorem endOfPoint_one_tmul_eq_iff {r : ℕ} (b : Module.Basis (Fin r) F M) (v : M)
    (x y : WithConv (H →ₐ[F] A)) :
    Comodule.endOfPoint M x.ofConv (1 ⊗ₜ[F] v) = Comodule.endOfPoint M y.ofConv (1 ⊗ₜ[F] v) ↔
      ∀ i, x.ofConv (Comodule.matrixCoefficient (C := H) (b.coord i) v) =
        y.ofConv (Comodule.matrixCoefficient (C := H) (b.coord i) v) := by
  simp only [← Comodule.baseChange_endOfPoint_one_tmul]
  refine ⟨fun h i ↦ by rw [h], fun h ↦ (b.baseChange A).ext_elem fun i ↦ ?_⟩
  have h1 : (b.baseChange A).coord i = Module.Dual.baseChange A (b.coord i) :=
    (b.baseChange A).ext fun j ↦ by simp [Finsupp.single_apply]
  exact (LinearMap.congr_fun h1 _).trans ((h i).trans (LinearMap.congr_fun h1 _).symm)

/-- A unipotent point with values in a reduced algebra that preserves the line of a vector fixes the vector. -/
private theorem endOfPoint_one_tmul_eq_of_mem_span [Module.Finite F M] [IsReduced A] {x : WithConv (H →ₐ[F] A)}
    (hx : HopfAlgebra.IsUnipotentPoint x) {v : M}
    (h : Comodule.endOfPoint M x.ofConv (1 ⊗ₜ[F] v) ∈ Submodule.span A {(1 : A) ⊗ₜ[F] v}) :
    Comodule.endOfPoint M x.ofConv (1 ⊗ₜ[F] v) = 1 ⊗ₜ[F] v := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  obtain ⟨m, hm⟩ := hx.isNilpotent_endOfPoint_sub_one M
  -- the point multiplies `v` by `a`, so `a - 1` is nilpotent
  have h1 (l : ℕ) : ((Comodule.endOfPoint M x.ofConv - 1) ^ l) (1 ⊗ₜ[F] v) = (a - 1) ^ l • (1 ⊗ₜ[F] v) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, ← ha, one_apply_eq_self, pow_succ,
        mul_smul, sub_smul, one_smul]
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff F v).1 hv)
    have h2 : (a - 1) ^ m = 0 := by
      have h3 := congrArg (Module.Dual.baseChange A φ) (h1 m)
      rw [hm] at h3
      simpa [hφ] using h3.symm
    rw [← ha, sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2), one_smul]

/-- A subgroup that consists of unipotent points and is the stabilizer of a line in a representation `M` is the
stabilizer of a vector of the line. So the coordinates of its orbit map separate the cosets. -/
private theorem exists_inv_mul_mem_iff_of_line [Module.Finite F M] {I : HopfIdeal F H}
    (hI : ∀ (A : Type) [CommRing A] [Algebra F A] [IsReduced A] (x : WithConv (H →ₐ[F] A)),
      (∀ h ∈ I, x.ofConv h = 0) → HopfAlgebra.IsUnipotentPoint x)
    {L : Submodule F M} (hL : Module.finrank F L = 1)
    (hIL : ∀ (A : Type) [CommRing A] [Algebra F A] (x : WithConv (H →ₐ[F] A)), (∀ h ∈ I, x.ofConv h = 0) ↔
      (L.baseChange A).map (Comodule.endOfPoint M x.ofConv) = L.baseChange A) :
    ∃ (r : ℕ) (c : Fin r → H), ∀ (A : Type) [CommRing A] [Algebra F A] [IsReduced A] (x y : WithConv (H →ₐ[F] A)),
      (∀ h ∈ I, (x⁻¹ * y).ofConv h = 0) ↔ ∀ i, x.ofConv (c i) = y.ofConv (c i) := by
  obtain ⟨v, rfl⟩ := ((Submodule.finrank_le_one_iff_isPrincipal L).1 hL.le).principal
  refine ⟨_, fun i ↦ Comodule.matrixCoefficient (C := H) ((Module.finBasis F M).coord i) v, fun A _ _ _ x y ↦ ?_⟩
  have key (z : WithConv (H →ₐ[F] A)) :
      (∀ h ∈ I, z.ofConv h = 0) ↔ Comodule.endOfPoint M z.ofConv (1 ⊗ₜ[F] v) = 1 ⊗ₜ[F] v := by
    have h1 := hIL A z
    simp only [Submodule.baseChange_span, Submodule.map_span, Set.image_singleton, TensorProduct.mk_apply] at h1
    refine ⟨fun hz ↦ endOfPoint_one_tmul_eq_of_mem_span (hI A z hz) ?_, fun hz ↦ h1.2 (by rw [hz])⟩
    exact h1.1 hz ▸ Submodule.mem_span_singleton_self _
  rw [← endOfPoint_one_tmul_eq_iff, key]
  simp only [← Comodule.pointsAction_toLinearMap, LinearEquiv.coe_toLinearMap, map_mul, map_inv, mul_apply_eq_comp]
  exact (Comodule.pointsAction M x).symm_apply_eq.trans eq_comm

end Comodule

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

attribute [local instance] Comodule.exteriorPower in
/-- **Finitely many functions separate the cosets of a unipotent subgroup.** Let `U` be the closed subgroup of `G` with
the Hopf ideal `I`, and suppose that its points with values in reduced `F`-algebras are unipotent. Then there are
functions `c 1, …, c r` on `G` such that for every reduced `F`-algebra `A`, two points `x` and `y` of `G(A)` have the
same values at all `c i` exactly when `x⁻¹ y ∈ U(A)`. -/
theorem Points.exists_inv_mul_mem_iff_forall_ofConv_eq (I : HopfIdeal F G.obj)
    (hI : ∀ (A : Type) [CommRing A] [Algebra F A] [IsReduced A] (x : Points G A),
      (∀ h ∈ I, x.ofConv h = 0) → HopfAlgebra.IsUnipotentPoint x) :
    ∃ (r : ℕ) (c : Fin r → G.obj), ∀ (A : Type) [CommRing A] [Algebra F A] [IsReduced A] (x y : Points G A),
      (∀ h ∈ I, (x⁻¹ * y).ofConv h = 0) ↔ ∀ i, x.ofConv (c i) = y.ofConv (c i) := by
  have : IsNoetherianRing G.obj := Algebra.FiniteType.isNoetherianRing F _
  -- by Chevalley's theorem `U` is the stabilizer of a line in an exterior power of a representation `V`
  obtain ⟨V, n, hV, L, hL, -, hstab⟩ :=
    HopfIdeal.exists_finite_subcomodule_exteriorPower_line_stabilizer.{0, 0, 0} I (IsNoetherian.noetherian _)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup F
  have : Module.Finite F V := hV
  exact exists_inv_mul_mem_iff_of_line hI hL fun A _ _ x ↦
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj I (CommAlgCat.of F A) x).symm.trans (hstab (.of F A) x)

/-- **Finitely many functions separate the cosets of `N`**: there are functions `c 1, …, c r` on `G` such that for every
reduced `F`-algebra `A`, for example for an extension field of `F` and for the adeles, two points `x` and `y` of `G(A)`
have the same values at all `c i` exactly when `x⁻¹ y ∈ N(A)`. -/
theorem ParabolicSubgroup.exists_inv_mul_mem_unipotentPoints_iff_forall_ofConv_eq (P : ParabolicSubgroup G) :
    ∃ (r : ℕ) (c : Fin r → G.obj), ∀ (A : Type) [CommRing A] [Algebra F A] [IsReduced A] (x y : Points G A),
      x⁻¹ * y ∈ P.unipotentPoints A ↔ ∀ i, x.ofConv (c i) = y.ofConv (c i) := by
  obtain ⟨r, c, h⟩ := Points.exists_inv_mul_mem_iff_forall_ofConv_eq P.unipotentIdeal fun A _ _ _ x hx ↦
    Cocharacter.isUnipotentPoint_of_mem_unipotent P.cocharacter (P.mem_unipotentPoints_iff.2 hx)
  exact ⟨r, c, fun A _ _ _ x y ↦ P.mem_unipotentPoints_iff.trans (h A x y)⟩

end Functoriality
