/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability

/-!
# Cocharacters and their dynamic subgroups under a change of the ring

Let `l` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`. This file has general facts about
the base change of `l` to an `R`-algebra, and about the points of the subgroups `P(l)` and `U(l)` in `R`-algebras.

* `baseChangeCocharacter_oppositeCocharacter`: the base change of the opposite cocharacter `-l` is the opposite of the
  base change of `l`.
* `cocharacter_monoidAlgebraBaseChange`: if `l` is given by a homomorphism from a diagonalizable group `D(X)` to `G` and
  by a homomorphism `X → ℤ`, then so is its base change.
* `mapValue_mem_parabolic_iff`, `mapValue_mem_unipotent_iff`: for `R`-algebras `A ⊆ B` a point of `G` over `A` lies in
  `P(l)` or in `U(l)` if and only if it does so as a point over `B`.
-/

@[expose] public section

open TauCeti TensorProduct

namespace Functoriality

section BaseChange

variable {R H : Type*} [CommRing R] [CommRing H]

/-- The base change of the opposite of a cocharacter is the opposite of its base change. -/
theorem baseChangeCocharacter_oppositeCocharacter [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (S : Type*)
    [CommRing S] [Algebra R S] :
    l.oppositeCocharacter.baseChangeCocharacter S = (l.baseChangeCocharacter S).oppositeCocharacter := by
  refine Cocharacter.genericPoint_injective ?_
  rw [Cocharacter.genericPoint_oppositeCocharacter, ← Cocharacter.baseChangePointsMulEquiv_genericPoint,
    ← Cocharacter.baseChangePointsMulEquiv_genericPoint, Cocharacter.genericPoint_oppositeCocharacter, map_inv]

/-- The cocharacters of a diagonalizable group commute with base change. -/
theorem cocharacter_monoidAlgebraBaseChange [Bialgebra R H] {X : Type*} [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)
    (S : Type*) [CommRing S] [Algebra R S] (ψ : X →* Multiplicative ℤ) :
    (π.monoidAlgebraBaseChange S).cocharacter ψ = (π.cocharacter ψ).baseChangeCocharacter S := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  refine Eq.trans ?_ (BialgHom.baseChangeCocharacter_tmul _ _ _ _).symm
  rw [← BialgHom.cocharacter_id_comp, ← BialgHom.cocharacter_id_comp (π := π)]
  have h₁ : (((BialgHom.id S (MonoidAlgebra S X)).cocharacter ψ).comp (π.monoidAlgebraBaseChange S)) (1 ⊗ₜ h) =
      ((BialgHom.id S (MonoidAlgebra S X)).cocharacter ψ) (MonoidAlgebra.mapAlgHom X (Algebra.ofId R S) (π h)) := by
    rw [BialgHom.comp_apply, BialgHom.monoidAlgebraBaseChange_tmul, one_smul]
  refine Eq.trans h₁ ?_
  rw [one_smul, BialgHom.comp_apply]
  generalize π h = p
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single χ r => simp

end BaseChange

section Points

variable {R H A B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] {l : H →ₐc[R] LaurentPolynomial R} {φ : A →ₐ[R] B} {g : WithConv (H →ₐ[R] A)}

/-- A point over a subalgebra lies in `P(l)` if and only if it does so over the larger algebra. -/
theorem mapValue_mem_parabolic_iff (hφ : Function.Injective φ) :
    AlgHom.mapValue φ g ∈ Cocharacter.parabolic B l ↔ g ∈ Cocharacter.parabolic A l := by
  refine ⟨fun h ↦ ?_, fun h ↦ Cocharacter.parabolic_le_comap φ h⟩
  rw [Cocharacter.mem_parabolic_iff_forall_coeff_conjugate_eq_zero] at h ⊢
  intro a n hn
  have h₁ := h a n hn
  rw [Cocharacter.coeff_conjugate] at h₁ ⊢
  rw [AlgHom.mapValue_apply] at h₁
  exact hφ (h₁.trans (map_zero φ).symm)

/-- A point over a subalgebra lies in `U(l)` if and only if it does so over the larger algebra. -/
theorem mapValue_mem_unipotent_iff (hφ : Function.Injective φ) :
    AlgHom.mapValue φ g ∈ Cocharacter.unipotent B l ↔ g ∈ Cocharacter.unipotent A l := by
  refine ⟨fun h ↦ ?_, fun h ↦ Cocharacter.unipotent_le_comap φ h⟩
  obtain ⟨hP, hlim⟩ := Cocharacter.mem_unipotent_iff.mp h
  have hP' := (mapValue_mem_parabolic_iff hφ).mp hP
  refine Cocharacter.mem_unipotent_iff.mpr ⟨hP', WithConv.ofConv_injective (AlgHom.ext fun a ↦ hφ ?_)⟩
  rw [← Cocharacter.mapValue_limit φ ⟨g, hP'⟩, AlgHom.mapValue_apply] at hlim
  simpa using congr(($hlim).ofConv a)

end Points

end Functoriality
