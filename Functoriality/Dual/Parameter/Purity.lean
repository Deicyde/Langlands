/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.AlgebraicRepresentation
public import Functoriality.Weil.Inertia
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.RepresentationTheory.Irreducible

/-!
# Purity of parameters of the fundamental group

Let `U` be an open curve over a finite field `k` of characteristic `p`, with the function field `F` and the closed
points outside a finite set `S`, and let `ℓ ≠ p` be a prime number. L. Lafforgue proved, as a consequence of the global
Langlands correspondence for `GL_n`: for an irreducible continuous representation of `π₁(U)` over `ℚ̄_ℓ` whose
determinant has finite order, the eigenvalues of the Frobenius elements at the points of `U` are algebraic numbers that
have the absolute value `1` at all complex places and are units at all finite places that do not lie over `p`.

This project has no proof of this theorem. Here it is the proposition `LafforguePurity k F ℓ`, and the results that use
it have it as an explicit hypothesis.

* `IsPureUnit p α`: the property of the eigenvalues.
* `LParameter.IsPure ψ`: a parameter `ψ` of `π₁(U)` with values in `D ⋊ Δ` is pure if the eigenvalues of the Frobenius
  elements in all algebraic representations of `D ⋊ Δ` have this property.
* `LParameter.isPure_of_semisimple`: a parameter of `π₁(U)` with a semisimple connected monodromy group is pure, if
  `LafforguePurity k F ℓ` holds.

*Proof.* In an algebraic representation of `D ⋊ Δ` the parameter is a direct sum of irreducible representations of
`π₁(U)`, whose determinants have finite order (`LParameter.isSemisimpleRepresentation_toGL`,
`LParameter.exists_det_pow_eq_one`). An eigenvalue of an element of `π₁(U)` on the sum is an eigenvalue on one of them.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002), 1–241, Théorème VII.6.
* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open TauCeti CategoryTheory
open TauCeti.ConstantGroup (action)
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace Functoriality

/-- Let `p` be a prime number. An element `α` of a field of characteristic zero is a **pure unit outside `p`** if it is
algebraic over `ℚ`, has the absolute value `1` at all complex places of `ℚ(α)`, and is a unit at all finite places of
`ℚ(α)` that do not lie over `p`. The last condition says that `p ^ i * α` and `p ^ i * α⁻¹` are algebraic integers for
some `i`. For example, roots of unity are pure units outside `p`. -/
def IsPureUnit {K : Type*} [Field K] [Algebra ℚ K] (p : ℕ) (α : K) : Prop :=
  IsWeilNumber p 0 α ∧ ∃ i : ℕ, IsIntegral ℤ (p ^ i * α) ∧ IsIntegral ℤ (p ^ i * α⁻¹)

section Curve

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **L. Lafforgue's purity theorem**, as a hypothesis; it is not proved in this project. Let `ℓ` be invertible in the
finite field `k`, and let `r` be an irreducible continuous representation over `ℚ̄_ℓ` of the fundamental group of an
open curve with the function field `F`. If the determinant of `r` has finite order, then the eigenvalues of the
Frobenius elements at all closed points of the curve are pure units outside the characteristic of `k`.

The Frobenius elements are those of the class `WeilGroupOutside.frobeniusClass S v`, the geometric ones. For the
arithmetic ones the statement is equivalent, because the inverse of a pure unit is a pure unit. -/
def LafforguePurity : Prop :=
  (ℓ : k) ≠ 0 → ∀ S : Set (Place k F), S.Finite → ∀ (n : ℕ) (r : GaloisGroupOutside S →ₜ* GL (Fin n) (PadicAlgCl ℓ)),
    (Representation.ofGL (r : GaloisGroupOutside S →* GL (Fin n) (PadicAlgCl ℓ))).IsIrreducible →
    (∃ m, 0 < m ∧ ∀ γ, (r γ).det ^ m = 1) →
    ∀ v ∉ S, ∀ w ∈ (WeilGroupOutside.frobeniusClass S v).carrier, ∀ α,
      Module.End.HasEigenvalue (Representation.ofGL (r : GaloisGroupOutside S →* GL (Fin n) (PadicAlgCl ℓ))
        (WeilGroupOutside.toGalois S w)) α → IsPureUnit (ringChar k) α

end Curve

namespace LParameter

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {S : Set (Place k F)}
  {ℓ : ℕ} [Fact ℓ.Prime] {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q]
  [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {η : GaloisGroupOutside S →ₜ* Q}

/-- A parameter `ψ` over `ℚ̄_ℓ` of the fundamental group of an open curve is **pure of weight zero** if for every
algebraic representation of `D ⋊ Δ` the eigenvalues of the Frobenius elements at all closed points of the curve are
algebraic numbers of absolute value `1` at all complex places, and units at all finite places that do not lie over the
characteristic of `k`. -/
def IsPure (ψ : LParameter ρ η (PadicAlgCl ℓ)) : Prop :=
  ∀ (n : ℕ) (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra),
    ∀ v ∉ S, ∀ w ∈ (WeilGroupOutside.frobeniusClass S v).carrier, ∀ α,
      Module.End.HasEigenvalue (Representation.ofGL (toGL ψ r) (WeilGroupOutside.toGalois S w)) α →
        IsPureUnit (ringChar k) α

/-- **Subrepresentations as matrices.** Let `r` be a continuous homomorphism from `Γ` to `GL_n(K)`, and let `W` be a
subspace of `K ^ n` that is stable under `Γ`. In a basis of `W` the representation of `Γ` on `W` is a continuous
homomorphism to `GL_m(K)`. -/
private theorem exists_equiv_ofGL {K Γ : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [Group Γ]
    [TopologicalSpace Γ] [ContinuousInv Γ] {n : ℕ} {r : Γ →* GL (Fin n) K} (hr : Continuous r)
    (W : Subrepresentation (Representation.ofGL r)) :
    ∃ (m : ℕ) (r' : Γ →ₜ* GL (Fin m) K),
      Nonempty (W.toRepresentation.Equiv (Representation.ofGL (r' : Γ →* GL (Fin m) K))) := by
  let b := Module.finBasis K W.toSubmodule
  let r' : Γ →* GL (Fin (Module.finrank K W.toSubmodule)) K :=
    (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp W.toRepresentation.asGroupHom
  have hr' (γ : Γ) : (r' γ).val = LinearMap.toMatrix b b (W.toRepresentation γ) := rfl
  have hcont : Continuous r' := by
    refine (MonoidHom.continuous_iff_continuous_val r').2 (continuous_matrix fun i j ↦ ?_)
    -- the coordinate `i` on `W` extends to a linear function `L` on `K ^ n`
    obtain ⟨L, hL⟩ := (b.coord i).exists_extend
    have h (γ : Γ) : (r' γ).val i j = L ((r γ).val.mulVec (b j)) := by
      rw [hr', LinearMap.toMatrix_apply, ← b.coord_apply, ← hL, LinearMap.comp_apply, Submodule.subtype_apply,
        Subrepresentation.toRepresentation_apply]
      simp
    simp only [h]
    exact L.continuous_on_pi.comp ((Units.continuous_val.comp hr).matrix_mulVec continuous_const)
  refine ⟨_, ⟨r', hcont⟩, ⟨.mk b.equivFun fun γ ↦ LinearMap.ext fun w ↦ ?_⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.ofGL_apply, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply]
  exact (LinearMap.toMatrix_mulVec_repr b b (W.toRepresentation γ) w).symm

/-- **Parameters with a semisimple connected monodromy group are pure**, if L. Lafforgue's theorem holds: let `ψ` be a
parameter over `ℚ̄_ℓ` of the fundamental group of an open curve over `k`, with `ℓ` invertible in `k`. If the Zariski
closure of its image has a semisimple identity component, then `ψ` is pure of weight zero. -/
theorem isPure_of_semisimple [DiscreteTopology Q] (hL : LafforguePurity k F ℓ) (hℓ : (ℓ : k) ≠ 0) (hS : S.Finite)
    {ψ : LParameter ρ η (PadicAlgCl ℓ)}
    (hψ : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup ψ)) : IsPure ψ := by
  intro n r v hv w hw α hα
  have := isSemisimpleRepresentation_toGL hψ.reductive r
  -- an irreducible subrepresentation `W` contains an eigenvector `u` for `α`
  obtain ⟨⟨W, hW⟩, u, hu, hα⟩ := exists_hasEigenvector_mem_of_iSup_eq_top
    (Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top.1 this)
    (fun W _ hu ↦ W.1.apply_mem_toSubmodule _ hu) hα
  obtain ⟨m, r', ⟨e⟩⟩ := exists_equiv_ofGL (continuous_toGL ψ r) W
  have hr' := e.isIrreducible (Representation.isIrreducible_toRepresentation_of_isAtom hW)
  refine hL hℓ S hS m r' hr' ?_ v hv w hw α ?_
  · obtain ⟨d, hd, h⟩ := exists_det_pow_eq_one hψ r W
    refine ⟨d, hd, fun γ ↦ Units.ext ?_⟩
    have he : e.toLinearEquiv.conj (W.toRepresentation γ) = (r' γ).val.mulVecLin :=
      (e.conj_apply_self γ).trans ((Representation.ofGL_apply _ γ).trans (Matrix.toLin'_apply' _))
    rw [Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.det_mulVecLin, ← he,
      LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, h, Units.val_one]
  · have h : W.toRepresentation (WeilGroupOutside.toGalois S w) ⟨u, hu⟩ = α • ⟨u, hu⟩ := Subtype.ext hα.apply_eq_smul
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e ⟨u, hu⟩) ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · exact (e.toIntertwiningMap.isIntertwining _ _ _ _).symm.trans
        ((congrArg e h).trans (map_smul e.toLinearEquiv α _))
    · exact e.toLinearEquiv.map_ne_zero_iff.2 fun h₀ ↦ hα.2 (congrArg Subtype.val h₀)

end LParameter

end Functoriality
