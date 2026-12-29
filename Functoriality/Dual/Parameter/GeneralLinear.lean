/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.LinearAlgebra.Matrix.Swap
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Irreducible parameters with values in `GL_n`

Let `K` be a field with a topology and let the finite group `Δ` act trivially on `GL_n`. A parameter with values in
`GL_n(K)` (`Functoriality.Dual.Parameter`) is then a homomorphism `r : Γ → GL_n(K)`, that is, a representation of `Γ`
on `K ^ n`. This file proves for `n ≥ 1` that the parameter is irreducible, in the sense of the subgroups `P_λ`, if and
only if the representation is irreducible (`LParameter.isIrreducible_iff_isIrreducible_ofGL`). The field is arbitrary.
For `n = 0` every parameter is irreducible, but the zero representation is not. For a locally compact group `Γ` every
continuous homomorphism `r` gives a parameter, by `LParameter.equivContinuousMonoidHom` and TauCeti's
`GeneralLinear.pointsContinuousMulEquiv`.

The corresponding theorem for semisimple parameters is TauCeti's
`CrossedCocycle.isSemisimple_iff_isSemisimpleRepresentation_ofGL`.

*Proof.* Every cocharacter of `GL_n` is given by a basis of `K ^ n` and an integral weight for each basis vector, and
`P_λ` is the stabilizer of the filtration by the weights. If the representation is irreducible and stabilizes the
filtration, then the vectors of the largest weight span everything, so that there is only one weight. Conversely, a
proper nonzero subrepresentation is a step of a filtration with the weights `0` and `1`, and the subgroup `P_λ` is
proper.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004), §3.
-/

@[expose] public section

open TauCeti CategoryTheory TauCeti.Cocharacter TauCeti.GeneralLinear Matrix

namespace Functoriality

universe u

/-- A representation of a group on `K ^ n`, `n ≥ 1`, is irreducible if and only if no proper subgroup `P_λ` of
`GL_n(K)` contains the image. -/
private theorem isIrreducible_ofGL_iff {K : Type u} [Field K] {Γ : Type*} [Group Γ] {n : ℕ} [NeZero n]
    (r : Γ →* GL (Fin n) K) : (Representation.ofGL r).IsIrreducible ↔
      ∀ l : coordinateHopfAlgebra K n →ₐc[K] LaurentPolynomial K,
        (∀ γ, (pointsMulEquiv n).symm (r γ) ∈ parabolic K l) → parabolic K l = ⊤ := by
  have hr (γ : Γ) (v : Fin n → K) : Representation.ofGL r γ v = (r γ).val.mulVec v := by
    rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  constructor
  · intro h l hl
    -- the cocharacter `λ` is given by the basis `b` and the weights `w`
    obtain ⟨g, w, rfl⟩ := l.exists_eq_conjCocharacter_weightCocharacter
    obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := K) (A := K) n).symm.surjective g
    simp only [Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff_repr] at hl
    let b := P • Pi.basisFun K (Fin n)
    -- the vectors of the largest weight `w m` span a subrepresentation, so they span everything
    obtain ⟨m, hm⟩ := Finite.exists_max w
    let W : Subrepresentation (Representation.ofGL r) :=
      { toSubmodule := Submodule.span K (b '' {j | w m ≤ w j})
        apply_mem_toSubmodule γ v hv := by
          refine (Submodule.map_span_le (Representation.ofGL r γ) _ _).2 ?_ (Submodule.mem_map_of_mem hv)
          rintro _ ⟨j, hj, rfl⟩
          rw [hr, b.mem_span_image_iff_repr_eq_zero]
          exact fun i hi ↦ hl γ i j ((not_le.1 hi).trans_le hj) }
    have hW : W.toSubmodule = ⊤ := congrArg _ <| (eq_bot_or_eq_top W).resolve_left fun hW ↦
      b.ne_zero m <| (congrArg Subrepresentation.toSubmodule hW).le (Submodule.subset_span ⟨m, le_refl (w m), rfl⟩)
    have hw (j : Fin n) : w m ≤ w j := by
      by_contra hj
      simpa using b.mem_span_image_iff_repr_eq_zero.1 (hW.ge (Submodule.mem_top (x := b j))) j hj
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨A, rfl⟩ := (pointsMulEquiv (R := K) (A := K) n).symm.surjective x
    exact (Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P A).2
      fun i j hij ↦ (hij.not_ge ((hm j).trans (hw i))).elim
  · intro h
    have : Nontrivial (Subrepresentation (Representation.ofGL r)) :=
      ⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Submodule K (Fin n → K)) (congrArg Subrepresentation.toSubmodule h)⟩
    refine ⟨fun W ↦ ?_⟩
    -- choose a basis such that the vectors with index in `s` span `W`, and give these the weight `1`
    obtain ⟨b, s, hs, -⟩ := W.toSubmodule.exists_basis_mem_iff_forall_repr_eq_zero (ι := Fin n) (by simp)
    obtain ⟨P, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective b
    let w (i : Fin n) : ℤ := if i ∈ s then 1 else 0
    have hw (i j : Fin n) : w i < w j ↔ j ∈ s ∧ i ∉ s := by
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [w, hi, hj]
    have hP := h ((weightCocharacter (R := K) w).conjCocharacter ((pointsMulEquiv n).symm P)) fun γ ↦
      (Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P _).2 fun i j hij ↦ by
        obtain ⟨hj, hi⟩ := (hw i j).1 hij
        refine hr γ _ ▸ (hs _).1 (W.apply_mem_toSubmodule γ ((hs _).2 fun i hi ↦ ?_)) i hi
        simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
    -- if `j` lies in `s` and `i` does not, then the matrix that exchanges two basis vectors does not lie in `P_λ`
    have hij (i j : Fin n) (hj : j ∈ s) : i ∈ s := by
      by_contra hi
      have h₁ := (Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P
        (P * GeneralLinearGroup.swap K i j * P⁻¹)).1 (hP.ge (Subgroup.mem_top _)) i j ((hw i j).2 ⟨hj, hi⟩)
      rw [GeneralLinearGroup.smul_basisFun_repr_mulVec, ← Units.val_mul, ← Units.val_mul] at h₁
      simp [mul_assoc, Matrix.swap] at h₁
    by_cases hj : ∃ j, j ∈ s
    · obtain ⟨j, hj⟩ := hj
      exact .inr <| Subrepresentation.toSubmodule_injective <| eq_top_iff.2 fun v _ ↦
        (hs v).2 fun i hi ↦ (hi (hij i j hj)).elim
    · refine .inl <| Subrepresentation.toSubmodule_injective <| eq_bot_iff.2 fun v hv ↦ ?_
      refine (P • Pi.basisFun K (Fin n)).repr.injective (Finsupp.ext fun i ↦ ?_)
      simpa using (hs v).1 hv i fun hi ↦ hj ⟨i, hi⟩

namespace LParameter

/-- **Irreducible parameters with values in `GL_n` are irreducible representations.** Let `Δ` act trivially on `GL_n`
over a field `K`, with `n ≥ 1`, and let the parameter `φ` be given by the homomorphism `r : Γ → GL_n(K)`. Then `φ` is
irreducible if and only if the representation `r` of `Γ` on `K ^ n` is irreducible. -/
theorem isIrreducible_iff_isIrreducible_ofGL {K : Type u} [Field K] [TopologicalSpace K] {Q : Type u} [Group Q]
    [Finite Q] [TopologicalSpace Q] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {n : ℕ} [NeZero n]
    {φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra K n)) η K} {r : Γ →* GL (Fin n) K}
    (hr : ∀ γ, φ γ = (pointsMulEquiv n).symm (r γ)) :
    IsIrreducible φ ↔ (Representation.ofGL r).IsIrreducible := by
  rw [isIrreducible_iff_forall_mem_parabolic, isIrreducible_ofGL_iff]
  simp only [hr]

end LParameter

end Functoriality
