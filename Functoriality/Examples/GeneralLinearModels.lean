/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicGL
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
import Functoriality.Examples.GeneralLinear
import Functoriality.Local.HyperspecialConjugate
import Functoriality.Local.ReductiveModelMaximal
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GeneralLinear
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.RestrictScalars

/-!
# The reductive models of `GL_n` over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K`, and suppose that the residue field is perfect and has a
positive characteristic. The group `GL_n` over `O` is a reductive model of `GL_n` over `K`.

* `exists_forall_mem_integralPoints_generalLinear_iff`: the integral points of every reductive model of `GL_n` over `O`
  are a conjugate of `GL_n(O)` by a matrix in `GL_n(K)`.

In `Functoriality.Examples.GeneralLinearHyperspecial` this gives the hyperspecial subgroups of `GL_n(F_v)`.

*Proof.* Let `𝒢` be a smooth model of `GL_n`. The space `Kⁿ` contains a lattice that is stable under `𝒢`, in the sense
of comodules. In a basis of this lattice the action gives a homomorphism from `𝒢` to the group `GL_n` over `O`, and on
the generic fibres it is a conjugation. So a conjugate of `𝒢`, in the sense of `conjugateModel`, has a homomorphism to
`GL_n` that is the identity on the generic fibre. If `𝒢` is reductive, then the two models have the same integral
points, because a reductive model cannot be enlarged (`Functoriality.Local.ReductiveModelMaximal`).
-/

@[expose] public section

open TauCeti CategoryTheory IntegralModel IsLocalRing TensorProduct WithConv

namespace Functoriality

/-- **A stable lattice.** Let `A` be a flat Hopf algebra over a principal ideal domain `O` with the fraction field `K`,
and let the group with the coordinate algebra `K ⊗ A` act on `Kⁿ`. In a suitable basis of `Kⁿ` the matrix coefficients
come from a homomorphism from the group with the coordinate algebra `A` to `GL_n` over `O`. -/
private theorem exists_basis_coact {O K A : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] [CommRing A] [HopfAlgebra O A] [Module.Flat O A] {n : ℕ}
    [Comodule K (K ⊗[O] A) (Fin n → K)] :
    ∃ (b : Module.Basis (Fin n) K (Fin n → K)) (f : GeneralLinear.coordinateHopfAlgebra O n →ₐc[O] A), ∀ j,
      Comodule.coact (R := K) (C := K ⊗[O] A) (b j) =
        ∑ i, b i ⊗ₜ[K] ((1 : K) ⊗ₜ[O] f (GeneralLinear.genericMatrix O n i j)) := by
  -- a finitely generated stable `O`-module that spans the space
  let := Comodule.restrictScalars (R := O) (A := K) (C := A) (M := Fin n → K)
  obtain ⟨V, hV, p, hp, hpV⟩ := Comodule.exists_finite_subcomodule_surjective_baseChange_of_exists_mem
    (R := O) (A := K) (H := A) (M := Fin n → K) fun m ↦ Subcomodule.exists_finite_subcomodule_mem_of_flat m
  have : Module.Finite O V := hV
  have : Module.IsTorsionFree O V := inferInstanceAs (Module.IsTorsionFree O V.toSubmodule)
  -- it is free, and a basis is a basis of the vector space
  let b₀ := Module.finBasis O V
  have hli : LinearIndependent K fun i ↦ (b₀ i : Fin n → K) :=
    (LinearIndependent.iff_fractionRing (R := O) (K := K)).mp
      (b₀.linearIndependent.map' V.toSubmodule.subtype (Submodule.ker_subtype _))
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun i ↦ (b₀ i : Fin n → K)) := by
    rintro m -
    obtain ⟨t, rfl⟩ := hp m
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a w =>
      rw [hpV, ← b₀.sum_repr w, AddSubmonoidClass.coe_finsetSum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      rw [SetLike.val_smul, ← algebraMap_smul K]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₁ : Module.Basis _ K (Fin n → K) := .mk hli hspan
  have hn : Module.finrank O V = n := by simpa using (Module.finrank_eq_card_basis b₁).symm
  let b₂ : Module.Basis (Fin n) O V := b₀.reindex (finCongr hn)
  let b : Module.Basis (Fin n) K (Fin n → K) := b₁.reindex (finCongr hn)
  have hb (i : Fin n) : b i = b₂ i := by simp [b, b₁, b₂]
  -- compare the two coactions
  refine ⟨b, Comodule.coordinateBialgHom (H := A) b₂, fun j ↦ ?_⟩
  have h : Comodule.coact (R := O) (C := A) (b₂ j : Fin n → K) =
      ∑ i, (b₂ i : Fin n → K) ⊗ₜ[O] Comodule.coefficientMatrix (C := A) b₂ i j := by
    rw [← Subcomodule.subtype_rTensor_coact, Comodule.coact_basis_eq_sum_coefficientMatrix, map_sum]
    rfl
  rw [Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply, ← LinearEquiv.eq_symm_apply, map_sum] at h
  simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul] at h
  rw [hb, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb, GeneralLinear.genericMatrix_apply, Comodule.coordinateBialgHom_X]

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {n : ℕ}

/-- For every smooth model of `GL_n` there are a matrix `P` in `GL_n(K)` and a homomorphism from the model to `GL_n`
over `O` that is the conjugation `X ↦ P⁻¹ X P` on the generic fibres. -/
private theorem exists_genericMatrix_mul_eq (𝒢 : SmoothModel O K (generalLinear K n)) :
    ∃ (P : GL (Fin n) K) (f : GeneralLinear.coordinateHopfAlgebra O n →ₐc[O] 𝒢.coord),
      GeneralLinear.genericMatrix K n * P.val.map (algebraMap K _) = P.val.map (algebraMap K _) *
        (GeneralLinear.genericMatrix O n).map fun a ↦
          FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] f a) := by
  let e : K ⊗[O] 𝒢.coord →ₐc[K] GeneralLinear.coordinateHopfAlgebra K n :=
    FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
  let e' : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] K ⊗[O] 𝒢.coord :=
    FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv
  have hee' (x) : e (e' x) = x := FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso x
  -- the standard representation of `GL_n` on `Kⁿ`, for the generic fibre of the model
  let := GeneralLinear.standardComodule K n
  let ρ : Comodule K (K ⊗[O] 𝒢.coord) (Fin n → K) :=
    Comodule.Corestrict (C := GeneralLinear.coordinateHopfAlgebra K n) e'.toCoalgHom
  obtain ⟨b, f, hf⟩ := @exists_basis_coact O K 𝒢.coord _ _ _ _ _ _ _ _ _ n ρ
  let P : GL (Fin n) K := ⟨(Pi.basisFun K (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hP (l j : Fin n) : P.val l j = b j l := by simp [P, Module.Basis.toMatrix_apply]
  refine ⟨P, f, ?_⟩
  ext k j
  -- the `k`-th coordinate of an element of the tensor product
  let ψ : (Fin n → K) ⊗[K] (K ⊗[O] 𝒢.coord) →ₗ[K] GeneralLinear.coordinateHopfAlgebra K n :=
    TensorProduct.lift ((LinearMap.lsmul K (GeneralLinear.coordinateHopfAlgebra K n)).flip.compl₁₂
      e.toCoalgHom.toLinearMap (LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) k)).flip
  have hψ (w : Fin n → K) (x : K ⊗[O] 𝒢.coord) : ψ (w ⊗ₜ x) = w k • e x := by simp [ψ]
  have h₁ (w : Fin n → K) : ψ (TensorProduct.map LinearMap.id e'.toCoalgHom.toLinearMap
      (GeneralLinear.standardCoact K n w)) = ∑ l, w l • GeneralLinear.genericMatrix K n k l := by
    conv_lhs => rw [← (Pi.basisFun K (Fin n)).sum_repr w]
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (w l • ·) ?_
    rw [GeneralLinear.standardCoact_apply_basisFun, map_sum, map_sum]
    simp only [TensorProduct.map_tmul, hψ, LinearMap.id_apply]
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp), Pi.single_eq_same,
      one_smul, GeneralLinear.genericMatrix_apply]
    exact hee' _
  have h₂ := congrArg ψ (hf j)
  rw [Comodule.corestrict_coact_apply, map_sum, GeneralLinear.standardComodule_coact, h₁] at h₂
  simp only [hψ] at h₂
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (h₂.trans (Finset.sum_congr rfl fun l _ ↦ ?_))
  · rw [Matrix.map_apply, hP, Algebra.smul_def, mul_comm]
  · rw [Matrix.map_apply, hP, Algebra.smul_def, Matrix.map_apply]

/-- The group `GL_n` over `O` as a smooth model of `GL_n` over `K`. -/
private noncomputable def standardModel (O K : Type) [CommRing O] [Field K] [Algebra O K] (n : ℕ) :
    SmoothModel O K (generalLinear K n) where
  coord := .of O (GeneralLinear.coordinateHopfAlgebra O n)
  smooth := inferInstanceAs (Algebra.Smooth O (GeneralLinear.coordinateHopfAlgebra O n))
  genericFiberIso := ObjectProperty.isoMk _ (GeneralLinear.coordinateHopfAlgebraBaseChangeIso O K n)

omit [IsFractionRing O K] in
/-- The fibres of `GL_n` over `O` are connected. -/
private theorem hasConnectedFibers_standardModel : (standardModel O K n).HasConnectedFibers :=
  (SmoothModel.hasConnectedFibers_iff _).mpr ⟨(reductive_generalLinear K n).geometricallyConnected,
    (geometricallyConnectedCommHopfAlgProperty (ResidueField O)).prop_of_iso
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso O (ResidueField O) n).symm
      (reductive_generalLinear (ResidueField O) n).geometricallyConnected⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
/-- The integral points of `GL_n` over `O` are the matrices in `GL_n(O)`. -/
private theorem mem_integralPoints_standardModel_iff {x : WithConv ((generalLinear K n).obj →ₐ[K] K)} :
    x ∈ (standardModel O K n).integralPoints ↔ ∃ u : GL (Fin n) O,
      Matrix.GeneralLinearGroup.map (algebraMap O K) u = GeneralLinear.pointsMulEquiv n x := by
  rw [SmoothModel.mem_integralPoints_iff_mapDomain]
  refine (mem_integralPoints_generalLinear_iff n _).trans (exists_congr fun u ↦ iff_of_eq (congrArg (_ = ·) ?_))
  rw [GeneralLinear.pointsMulEquiv_apply]
  refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun a ↦ (BialgHom.mapDomain_apply_apply _ _ _).trans ?_))
  exact congrArg (fun φ ↦ x.ofConv (φ.hom a)) (GeneralLinear.coordinateHopfAlgebraBaseChangeIso O K n).inv_hom_id

/-- Every smooth model of `GL_n` has a conjugate with a homomorphism to `GL_n` over `O` that is the identity on the
generic fibre. -/
private theorem exists_nonempty_hom_standardModel (𝒢 : SmoothModel O K (generalLinear K n)) :
    ∃ g : WithConv ((generalLinear K n).obj →ₐ[K] K),
      Nonempty (SmoothModel.Hom (standardModel O K n) (conjugateModel 𝒢 g)) := by
  obtain ⟨P, f, hf⟩ := exists_genericMatrix_mul_eq 𝒢
  let e : K ⊗[O] 𝒢.coord →ₐc[K] GeneralLinear.coordinateHopfAlgebra K n :=
    FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
  let γ : GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] GeneralLinear.coordinateHopfAlgebra K n :=
    HopfAlgebra.pointConjugationAlgHom ((GeneralLinear.pointsMulEquiv n).symm P)
  let Q := Matrix.GeneralLinearGroup.map (algebraMap K (GeneralLinear.coordinateHopfAlgebra K n)) P
  let C : Matrix (Fin n) (Fin n) (GeneralLinear.coordinateHopfAlgebra K n) :=
    (GeneralLinear.genericMatrix O n).map fun a ↦ e (1 ⊗ₜ[O] f a)
  -- the conjugation by `P` maps the matrix `C = P⁻¹ X P` to the generic matrix `X`
  have hC : C.map γ = GeneralLinear.genericMatrix K n := by
    have hQ : Q.val.map γ = Q.val := by
      ext i j
      exact γ.commutes _
    have h₁ : (GeneralLinear.genericMatrix K n).map γ = Q.val * GeneralLinear.genericMatrix K n * Q⁻¹.val :=
      GeneralLinear.map_genericMatrix_comp_pointConjugationAlgHom P (.id K (GeneralLinear.coordinateHopfAlgebra K n))
    have h₂ := congrArg (fun M ↦ M.map γ) (show GeneralLinear.genericMatrix K n * Q.val = Q.val * C from hf)
    simp only [Matrix.map_mul, hQ] at h₂
    refine Q.isUnit.mul_left_cancel (h₂.symm.trans ?_)
    rw [h₁, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  refine ⟨((GeneralLinear.pointsMulEquiv n).symm P)⁻¹,
    ⟨CostructuredArrow.homMk (ObjectProperty.homMk (CommHopfAlgCat.ofHom f)) ?_⟩⟩
  refine ObjectProperty.hom_ext _ (CommHopfAlgCat.hom_ext (BialgHom.coe_toAlgHom_injective ?_))
  refine GeneralLinear.coordinateHopfAlgebra_baseChange_algHom_ext O K n fun i j ↦ ?_
  refine Eq.trans ?_ ((congrFun₂ hC i j).trans ?_)
  · refine (DFunLike.congr_fun (toBialgHom_genericFiberIso_conjugateModel 𝒢 _) _).trans ?_
    rw [inv_inv]
    refine (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom _) _).trans (congrArg γ (congrArg e ?_))
    rw [GeneralLinear.genericMatrix_apply]
    exact CommHopfAlgCat.baseChangeMap_apply_tmul (CommHopfAlgCat.ofHom f) 1 _
  · rw [GeneralLinear.genericMatrix_apply]
    exact (GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X O K n i j).symm

/-- **The reductive models of `GL_n`.** Let `O` be a discrete valuation ring with fraction field `K` and with a perfect
residue field of positive characteristic. The integral points of a reductive model of `GL_n` over `O` are a conjugate of
`GL_n(O)` by a matrix `P` in `GL_n(K)`. -/
theorem exists_forall_mem_integralPoints_generalLinear_iff [PerfectField (ResidueField O)] (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField O) p] {𝒢 : SmoothModel O K (generalLinear K n)} (h : 𝒢.IsReductive) :
    ∃ P : GL (Fin n) K, ∀ x : WithConv ((generalLinear K n).obj →ₐ[K] K), x ∈ 𝒢.integralPoints ↔
      ∃ u : GL (Fin n) O,
        GeneralLinear.pointsMulEquiv n x = P * Matrix.GeneralLinearGroup.map (algebraMap O K) u * P⁻¹ := by
  obtain ⟨g, ⟨φ⟩⟩ := exists_nonempty_hom_standardModel 𝒢
  have h₁ := smoothModelHom_integralPoints_eq_of_isReductive p φ (isReductive_conjugateModel h g)
    hasConnectedFibers_standardModel
  refine ⟨(GeneralLinear.pointsMulEquiv n g)⁻¹, fun x ↦ ?_⟩
  have h₂ : x ∈ 𝒢.integralPoints ↔ g * x * g⁻¹ ∈ (conjugateModel 𝒢 g).integralPoints := by
    rw [mem_integralPoints_conjugateModel_iff]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [h₂, h₁, mem_integralPoints_standardModel_iff]
  refine exists_congr fun u ↦ ?_
  rw [map_mul, map_mul, map_inv, inv_inv]
  exact ⟨fun hu ↦ by rw [hu]; group, fun hx ↦ by rw [hx]; group⟩

end Functoriality
