/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Eigenspaces of the adjoint action

Let `H` be an affine algebraic group over a field `K`. A diagonalizable subgroup, for example a torus or the image of a
cocharacter, decomposes the Lie algebra of `H` into weight spaces. This file compares the dimensions of the weight
spaces with the dimensions of the eigenspaces of the adjoint action of single points, with values in an extension `Ω`
of `K`. Eigenspaces are easier to compare: conjugate points have eigenspaces of the same dimension, and the points can
have values in a large field while the weight spaces are defined over a small one.

* `finrank_eigenspace_adjointRepresentation_mapDomain`: for a point `t` of a diagonalizable subgroup, the eigenspace for
  `μ` is the sum of the weight spaces of the characters `α` with `α(t) = μ`, extended to `Ω`.
* `finrank_eigenspace_adjointRepresentation_pointsHom`: for the value of a cocharacter at a unit `c` whose powers are
  pairwise different, the eigenspace for `c ^ n` is the weight space of the weight `n`.
* `finrank_eigenspace_conj`: eigenspaces of conjugate elements have the same dimension.
* `finrank_eigenspace_adjointRepresentation_baseChange`: eigenspaces do not change under extensions of `K`.
-/

@[expose] public section

open Module TauCeti TensorProduct WithConv
open scoped LaurentPolynomial

namespace Functoriality

/-! ### Linear algebra -/

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The number of elements of a family of finite types over a subset of the index set. -/
private theorem card_sigma_fin {M : Type*} (d : M → ℕ) [Finite (Σ α, Fin (d α))] (p : M → Prop) :
    Nat.card {i : Σ α, Fin (d α) // p i.1} = ∑ᶠ (α) (_ : p α), d α := by
  classical
  -- almost all of the types are empty
  have hs : (Function.support d).Finite := (Set.finite_range fun i : Σ α, Fin (d α) ↦ i.1).subset fun α hα ↦
    ⟨⟨α, ⟨0, Nat.pos_of_ne_zero hα⟩⟩, rfl⟩
  let e : {i : Σ α, Fin (d α) // p i.1} ≃ Σ α : hs.toFinset.filter p, Fin (d α) :=
    { toFun i := ⟨⟨i.1.1, by simpa using ⟨(Nat.pos_of_ne_zero fun h ↦ (Fin.cast h i.1.2).elim0).ne', i.2⟩⟩, i.1.2⟩
      invFun i := ⟨⟨i.1, i.2⟩, (Finset.mem_filter.1 i.1.2).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_sigma, finsum_cond_eq_sum_of_cond_iff (t := hs.toFinset.filter p) d fun {α} hα ↦ by
    simp [hα]]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Finset.sum_coe_sort _ d

/-- Eigenspaces of endomorphisms that correspond to each other under an isomorphism have the same dimension. -/
private theorem finrank_eigenspace_congr {V' : Type*} [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V') {f : End K V}
    {f' : End K V'} (h : ∀ x, e (f x) = f' (e x)) (μ : K) :
    finrank K (f'.eigenspace μ) = finrank K (f.eigenspace μ) := by
  rw [eigenspace_eq_comap_of_intertwine h μ, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- Conjugate elements of a group have eigenspaces of the same dimension in every representation. -/
theorem finrank_eigenspace_conj {Γ : Type*} [Group Γ] (ρ : Representation K Γ V) (g p : Γ) (μ : K) :
    finrank K (End.eigenspace (ρ (g * p * g⁻¹)) μ) = finrank K (End.eigenspace (ρ p) μ) := by
  let e : V ≃ₗ[K] V := .ofLinearMap (ρ g) (ρ g⁻¹) (by rw [← End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  refine finrank_eigenspace_congr e (fun x ↦ ?_) μ
  change (ρ g * ρ p) x = (ρ (g * p * g⁻¹) * ρ g) x
  rw [← map_mul, ← map_mul, inv_mul_cancel_right]

end LinearAlgebra

/-! ### Points of a diagonalizable subgroup -/

section Diagonalizable

variable {K H Ω M : Type} [Field K] [CommRing H] [HopfAlgebra K H] [Module.Finite K (Bialgebra.CotangentSpace K H)]
  [Field Ω] [Algebra K Ω] [CommGroup M]

/-- **The adjoint action of a point `t` of a diagonalizable group** on the tangent vectors with coefficients in an
extension `Ω`: it is multiplication by `α(t)` on the weight space of the character `α`. -/
theorem adjointRepresentation_mapDomain_tangentScalarExtensionEquiv (π : H →ₐc[K] MonoidAlgebra K M)
    (t : WithConv (MonoidAlgebra K M →ₐ[K] Ω)) {α : M} {x : Dual K (Bialgebra.CotangentSpace K H)}
    (hx : x ∈ Derivation.adjointWeightSpace π α) :
    Derivation.adjointRepresentation K H Ω (BialgHom.mapDomain π t)
        (Derivation.tangentScalarExtensionEquiv ((1 : Ω) ⊗ₜ[K] x)) =
      (DiagonalizableGroup.charOfPoint t.ofConv α : Ω) •
        Derivation.tangentScalarExtensionEquiv ((1 : Ω) ⊗ₜ[K] x) := by
  have h₁ := Derivation.endOfPoint_tmul_of_mem_adjointWeightSpace π t.ofConv (1 : Ω) hx
  have h₂ := Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of K Ω)
    (BialgHom.mapDomain π t) ((1 : Ω) ⊗ₜ[K] x)
  rw [Derivation.adjointRepresentation_apply]
  refine h₂.symm.trans ?_
  rw [BialgHom.mapDomain_apply, ofConv_toConv, h₁, one_mul, ← map_smul, smul_tmul', smul_eq_mul, mul_one,
    DiagonalizableGroup.charOfPoint_apply_coe]

/-- The weight space of the character `α` lies in the eigenspace for `α(t)` of the adjoint action of a rational point
`t` of a diagonalizable group. -/
theorem cotangentLinearEquiv_mem_eigenspace_adjointRepresentation (π : H →ₐc[K] MonoidAlgebra K M)
    (t : WithConv (MonoidAlgebra K M →ₐ[K] K)) {α : M} {x : Dual K (Bialgebra.CotangentSpace K H)}
    (hx : x ∈ Derivation.adjointWeightSpace π α) : Derivation.cotangentLinearEquiv x ∈
      End.eigenspace (Derivation.adjointRepresentation K H K (BialgHom.mapDomain π t))
        (DiagonalizableGroup.charOfPoint t.ofConv α : K) := by
  have h : Derivation.tangentScalarExtensionEquiv ((1 : K) ⊗ₜ[K] x) = Derivation.cotangentLinearEquiv (B := K) x := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf K H K).injective
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply]
    simp
  exact End.mem_eigenspace_iff.2 (h ▸ adjointRepresentation_mapDomain_tangentScalarExtensionEquiv π t hx)

/-- **The eigenspaces of the adjoint action of a point `t` of a diagonalizable group**: the dimension of the eigenspace
for `μ` is the sum of the dimensions of the weight spaces of the characters `α` with `α(t) = μ`. -/
theorem finrank_eigenspace_adjointRepresentation_mapDomain (π : H →ₐc[K] MonoidAlgebra K M)
    (t : WithConv (MonoidAlgebra K M →ₐ[K] Ω)) (μ : Ω) :
    finrank Ω (End.eigenspace (Derivation.adjointRepresentation K H Ω (BialgHom.mapDomain π t)) μ) =
      ∑ᶠ (α : M) (_ : (DiagonalizableGroup.charOfPoint t.ofConv α : Ω) = μ),
        finrank K (Derivation.adjointWeightSpace π α) := by
  classical
  -- a basis of the Lie algebra that consists of weight vectors
  have hI := Derivation.isInternal_adjointWeightSpace π
  let b := hI.collectedBasis fun α ↦ finBasis K (Derivation.adjointWeightSpace π α)
  let b' := (b.baseChange Ω).map (Derivation.tangentScalarExtensionEquiv (R := K) (A := H) (B := Ω))
  have : Finite (Σ α, Fin (finrank K (Derivation.adjointWeightSpace π α))) := Module.Finite.finite_basis b
  rw [b'.finrank_eigenspace_eq_card (a := fun i ↦ (DiagonalizableGroup.charOfPoint t.ofConv i.1 : Ω)) ?_ μ,
    card_sigma_fin _ fun α ↦ (DiagonalizableGroup.charOfPoint t.ofConv α : Ω) = μ]
  intro i
  have h₁ : b' i = Derivation.tangentScalarExtensionEquiv (R := K) (A := H) (B := Ω) ((1 : Ω) ⊗ₜ[K] b i) := by
    simp [b']
  rw [h₁, adjointRepresentation_mapDomain_tangentScalarExtensionEquiv π t (hI.collectedBasis_mem _ i)]

omit [Module.Finite K (Bialgebra.CotangentSpace K H)] in
/-- The value of a cocharacter at a unit `c` is the image of the point of the diagonalizable group with the characters
`ℤ` at which the character `n` has the value `c ^ n`. -/
theorem exists_pointsHom_eq_mapDomain (c : Ωˣ) : ∃ t : WithConv (MonoidAlgebra K (Multiplicative ℤ) →ₐ[K] Ω),
    (∀ n : ℤ, DiagonalizableGroup.charOfPoint t.ofConv (.ofAdd n) = c ^ n) ∧ ∀ l : H →ₐc[K] K[T;T⁻¹],
      Cocharacter.pointsHom Ω l c =
        BialgHom.mapDomain ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l) t := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ
  refine ⟨Cocharacter.pointsHom Ω e.symm.toBialgHom c, fun n ↦ ?_, fun l ↦ ?_⟩
  · exact DFunLike.congr_fun
      (DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm (R := K) c) (.ofAdd n)
  · rw [Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
    congr 1
    ext x
    simp [e]

/-- The value of a cocharacter `l` at a unit `c` acts on the weight space of the weight `n` by `c ^ n`. If the powers of
`c` are pairwise different, then this weight space has the dimension of the eigenspace for `c ^ n`. -/
theorem finrank_eigenspace_adjointRepresentation_pointsHom (l : H →ₐc[K] K[T;T⁻¹]) {c : Ωˣ}
    (hc : Function.Injective fun n : ℤ ↦ c ^ n) (n : ℤ) :
    finrank Ω (End.eigenspace (Derivation.adjointRepresentation K H Ω (Cocharacter.pointsHom Ω l c))
        ((c ^ n : Ωˣ) : Ω)) =
      finrank K (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l) (.ofAdd n)) := by
  obtain ⟨t, ht, h⟩ := exists_pointsHom_eq_mapDomain (K := K) (H := H) c
  rw [h, finrank_eigenspace_adjointRepresentation_mapDomain]
  refine (finsum_congr fun α ↦ ?_).trans (finsum_cond_eq_left
    (f := fun α ↦ finrank K (Derivation.adjointWeightSpace _ α)) (a := Multiplicative.ofAdd n))
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective α
  rw [ht, Units.val_inj, hc.eq_iff, Multiplicative.ofAdd.injective.eq_iff]

end Diagonalizable

/-! ### Extension of the base field -/

section BaseChange

variable {F K H Ω : Type} [Field F] [Field K] [Algebra F K] [CommRing H] [HopfAlgebra F H]
  [Module.Finite F (Bialgebra.CotangentSpace F H)] [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]

variable (F K H Ω) in
/-- The tangent vectors with coefficients in `Ω` of a group over `F` are those of its base change to `K`. -/
private theorem exists_tangentEquiv : ∃ e : Derivation F H (Bialgebra.CounitAlgebra F H Ω) ≃ₗ[Ω]
      Derivation K (K ⊗[F] H) (Bialgebra.CounitAlgebra K (K ⊗[F] H) Ω),
    ∀ d h, Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[F] H) Ω (e d (1 ⊗ₜ h)) =
      Bialgebra.CounitAlgebra.algEquivSelf F H Ω (d h) := by
  let E := Derivation.tangentScalarExtensionEquiv (R := F) (A := H) (B := Ω)
  refine ⟨E.symm.trans ((AlgebraTensorModule.cancelBaseChange F K Ω Ω _).symm.trans
    (((Derivation.cotangentDualBaseChangeEquiv F K H).baseChange K Ω _ _).trans
      (Derivation.tangentScalarExtensionEquiv (R := K) (A := K ⊗[F] H) (B := Ω)))), fun d h ↦ ?_⟩
  obtain ⟨z, rfl⟩ := E.surjective d
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, _root_.add_apply, hx, hy]
  | tmul a x =>
    rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
      Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
      Derivation.cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap,
      Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, one_mul, ← IsScalarTower.algebraMap_apply]

/-- **The eigenspaces of the adjoint action do not change under extension of the base field**: a point of a group `G`
over `F` with values in `Ω` and the corresponding point of the base change of `G` to a field `K` between `F` and `Ω`
have eigenspaces of the same dimension. -/
theorem finrank_eigenspace_adjointRepresentation_baseChange (p : WithConv (H →ₐ[F] Ω)) (μ : Ω) :
    finrank Ω (End.eigenspace (Derivation.adjointRepresentation K (K ⊗[F] H) Ω
        (AlgHom.baseChangePointsMulEquiv (A := H) (K := K) p)) μ) =
      finrank Ω (End.eigenspace (Derivation.adjointRepresentation F H Ω p) μ) := by
  obtain ⟨e, he⟩ := exists_tangentEquiv F K H Ω
  refine finrank_eigenspace_congr e (fun d ↦ ?_) μ
  -- a tangent vector of the base change is determined by its restriction
  have hext {D D' : Derivation K (K ⊗[F] H) (Bialgebra.CounitAlgebra K (K ⊗[F] H) Ω)}
      (h : ∀ x, D (1 ⊗ₜ x) = D' (1 ⊗ₜ x)) : D = D' :=
    Derivation.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul a x =>
        have ha : a ⊗ₜ[F] x = a • (1 : K) ⊗ₜ[F] x := by rw [smul_tmul', smul_eq_mul, mul_one]
        rw [ha, D.map_smul, D'.map_smul, h]
  refine hext fun x ↦ (Bialgebra.CounitAlgebra.algEquivSelf K (K ⊗[F] H) Ω).injective ?_
  rw [he, Derivation.adjointRepresentation_apply, Derivation.adjointRepresentation_apply]
  refine (Derivation.adDerivation_apply_one_tmul _ _ _ _ (fun h ↦ ?_) (fun h ↦ (he d h).symm) x).symm
  rw [Bialgebra.CounitAlgebra.algEquivSelf_apply, Bialgebra.CounitAlgebra.algEquivSelf_apply]
  simp

end BaseChange

end Functoriality
