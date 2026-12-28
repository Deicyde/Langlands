/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent

/-!
# A finite cover of a reductive group to which a maximal torus lifts is trivial

Let `G` be a connected reductive group over a field of characteristic zero with a split maximal torus `T`, and let
`f : Q → G` be a homomorphism from a connected group whose differential is an isomorphism of Lie algebras. The theorem
`isIso_of_bijective_derivationCompLieHom` says that `f` is an isomorphism if `T` lifts to `Q`, that is, if the inclusion
of `T` into `G` factors through `f`. In the example `SL₂ → PGL₂` a maximal torus of `PGL₂` does not lift.

*Proof.* Since the differential is bijective and the characteristic is zero, `f` is surjective with a finite kernel. The
kernel is central because `Q` is connected. The lift of `T` is a torus `T'` of `Q`, and `f` maps `T'` isomorphically to
`T`. Choose a cocharacter `ψ` of `T` that has a nonzero pairing with every root. The centralizer of `ψ` in `Q` is
connected, and its Lie algebra is contained in the Lie algebra of `T'`. So the centralizer is contained in `T'`. It
contains the kernel of `f`, since the kernel is central. But `f` is injective on `T'`, so the kernel is trivial.
-/

@[expose] public section

open CategoryTheory Module TauCeti TensorProduct

universe u v w

namespace Functoriality

/-- A central subgroup centralizes the image of every homomorphism. -/
theorem centralizerHopfIdeal_le_of_isCentral {R : Type u} {H : Type v} {C : Type w} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommRing C] [Bialgebra R C] [Module.Projective R C] (π : H →ₐc[R] C) {I : HopfIdeal R H}
    (hI : I.IsCentral) : π.centralizerHopfIdeal ≤ I := by
  have h := (π.centralizerHopfIdeal_le_ker_iff_map_centralizerDefect_eq_zero
    (Ideal.Quotient.mkₐ R I.toIdeal)).mpr fun x ↦ ?_
  · rw [← HopfIdeal.toIdeal_le_toIdeal]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h hx)
  · have h₀ : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R H)
        (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x - Algebra.TensorProduct.includeRight x) = 0 := by
      have hx := (HopfIdeal.isCentral_iff_conjugation_sub_mem I).mp hI x
      rwa [← Ideal.ker_tensorProduct_map_quotient_id, RingHom.mem_ker] at hx
    have hcomp : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R C)).comp
        (Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom) =
        (Algebra.TensorProduct.map (AlgHom.id R (H ⧸ I.toIdeal)) π.toAlgHom).comp
          (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R H)) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp
    have hdef : π.centralizerDefect x = Algebra.TensorProduct.map (AlgHom.id R H) π.toAlgHom
        (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x - Algebra.TensorProduct.includeRight x) := by
      rw [BialgHom.centralizerDefect_def, map_sub]
      simp
    rw [hdef]
    refine (DFunLike.congr_fun hcomp _).trans ?_
    rw [AlgHom.comp_apply, h₀, map_zero]

variable {k : Type u} [Field k] [CharZero k] {A Q : CommHopfAlgCat.{u} k} [Algebra.FiniteType k A]
  [Algebra.FiniteType k Q] {r : ℕ}

/-- A homomorphism `Q → G` of connected groups in characteristic zero, with `G` reductive, whose differential is an
isomorphism, is itself an isomorphism as soon as a maximal torus of `G` lifts to `Q`. -/
theorem isIso_of_bijective_derivationCompLieHom (hA : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k A))
    (hQ : geometricallyConnectedCommHopfAlgProperty k Q) (T : SplitMaximalTorus k A r) (f : A ⟶ Q)
    (hf : Function.Bijective (derivationCompLieHom (B := k) f.hom))
    (τ : Q →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    (hτ : τ.comp f.hom = T.coordinateMap.hom) : IsIso f := by
  classical
  have hτs : Function.Surjective τ := by
    intro y
    obtain ⟨a, ha⟩ := T.surjective y
    exact ⟨f.hom a, by rw [← BialgHom.comp_apply, hτ, ha]⟩
  -- `f` is an isogeny, and its kernel is central.
  have hfi : Function.Injective f.hom :=
    TauCeti.CommHopfAlgCat.injective_of_surjective_differential hA.geometricallyConnected f.hom hf.2
  have hff := f.faithfullyFlat_of_injective hfi
  have hfin := TauCeti.CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal_of_derivationCompLieHom_injective hf.1
  have hiso : TauCeti.CommHopfAlgCat.IsIsogeny f :=
    (TauCeti.CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal f hff).isIsogeny_iff_moduleFinite.mpr hfin
  have hcent := (hiso.isCentralIsogeny_of_charZero hQ).isCentral_kernelHopfIdeal
  -- The differential of `f` in the model of the Lie algebra by functionals on the cotangent space.
  have hd : Function.Injective (Derivation.dualCotangentMap f.hom) := by
    intro x y hxy
    apply (Derivation.cotangentLinearEquiv (R := k) (A := Q) (B := k)).injective
    apply hf.1
    rw [derivationCompLieHom_apply, derivationCompLieHom_apply]
    simpa only [Derivation.cotangentLinearEquiv_dualCotangentMap] using
      congrArg (Derivation.cotangentLinearEquiv (R := k) (A := A) (B := k)) hxy
  -- The centralizer in `Q` of a regular cocharacter of the torus is contained in the torus.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    (fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl)
  have hsmooth : Algebra.Smooth k Q :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k Q)
  have hconn : ConnectedSpace (PrimeSpectrum Q) := hQ.connectedSpace
  have hle : HopfIdeal.kerOfSurjective τ hτs ≤ Cocharacter.leviDefiningHopfIdeal (τ.cocharacter ψ) := by
    refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
      (τ.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal ?_
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule, Submodule.map_le_iff_le_comap, iSup₂_le_iff]
    intro χ hχ y hy
    rw [Submodule.mem_comap]
    have hy' : Derivation.dualCotangentMap f.hom y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
      rw [← hτ]
      exact BialgHom.dualCotangentMap_mem_adjointWeightSpace f.hom τ χ hy
    by_cases h₁ : χ = 1
    · subst h₁
      rw [T.mem_adjointWeightSpace_one_iff hA, T.lieSubalgebra_definingIdeal, LieHom.mem_range] at hy'
      obtain ⟨z, hz⟩ := hy'
      have hyz : Derivation.cotangentLinearEquiv (B := k) y = derivationCompLieHom (B := k) τ z := by
        apply hf.1
        rw [derivationCompLieHom_apply, ← Derivation.cotangentLinearEquiv_dualCotangentMap, ← hz, ← hτ,
          derivationCompLieHom_comp]
        rfl
      change Derivation.cotangentLinearEquiv (B := k) y ∈ HopfIdeal.lieSubalgebra (B := k) _
      rw [hyz, HopfIdeal.mem_lieSubalgebra_iff]
      intro x hx
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_kerOfSurjective] at hx
      rw [derivationCompLieHom_apply, derivationComp_apply]
      exact (congrArg z hx).trans (map_zero z)
    · have hbot : Derivation.adjointWeightSpace T.coordinateMap.hom χ = ⊥ := by
        by_contra h
        exact hψ χ (Derivation.mem_nontrivialAdjointWeights.mpr ⟨h₁, h⟩) hχ
      rw [hbot, Submodule.mem_bot] at hy'
      rw [hd (hy'.trans (map_zero _).symm), map_zero]
      exact zero_mem _
  -- So the torus of `Q` contains the kernel of `f`. But `f` maps it isomorphically to the torus of `G`.
  have hcen : Cocharacter.leviDefiningHopfIdeal (τ.cocharacter ψ) ≤ TauCeti.CommHopfAlgCat.kernelHopfIdeal f := by
    rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal]
    exact centralizerHopfIdeal_le_of_isCentral _ hcent
  rw [hiso.isIso_iff_kernelHopfIdeal_eq_augmentation]
  refine le_antisymm (HopfIdeal.le_augmentation _ _ _) fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := T.surjective (τ x)
  have h₁ : x - f.hom a ∈ HopfIdeal.kerOfSurjective τ hτs := by
    rw [HopfIdeal.mem_kerOfSurjective, map_sub, ← BialgHom.comp_apply, hτ, ha, sub_self]
  have h₂ : f.hom a ∈ TauCeti.CommHopfAlgCat.kernelHopfIdeal f := by
    rw [← HopfIdeal.mem_toIdeal, TauCeti.CommHopfAlgCat.kernelHopfIdeal_toIdeal]
    refine Ideal.mem_map_of_mem _ ?_
    rw [HopfIdeal.mem_augmentation] at hx
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation, ← CoalgHomClass.counit_comp_apply T.coordinateMap.hom a, ha,
      CoalgHomClass.counit_comp_apply, hx]
  simpa using add_mem (hcen (hle h₁)) h₂

end Functoriality
