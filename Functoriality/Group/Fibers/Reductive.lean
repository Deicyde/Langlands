/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Fibers.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Group.Fibers.Connected
import Functoriality.Group.Fibers.FiniteKernel
import Functoriality.Group.Fibers.Smooth
import Functoriality.Group.Fibers.Ultraproduct
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Reductivity of almost all fibres

An affine group scheme of finite type over a noetherian domain whose generic fibre is connected reductive has connected
reductive fibres over a nonempty open subset of the base.

Smoothness and connectedness of almost all fibres are known. For the unipotent radical we do not use the structure
theory of reductive groups, but the criterion of `Functoriality.Group.Fibers.FiniteKernel`: over an algebraically closed
field, the unipotent radical is trivial if and only if there are finitely many simple representations with finite common
kernel. Suppose that for every `s ≠ 0` there is an algebraically closed field `B s` over `O` in which `s` is not zero,
such that the fibre over `B s` has a nontrivial unipotent radical. An ultraproduct `F` of these fields
(`Functoriality.Group.Fibers.Ultraproduct`) is an extension of the fraction field of `O`, so the group over `F` is
reductive and has representations as in the criterion. Their matrices come from matrices over the product of the fields
`B s`, and these give representations as in the criterion over almost all `B s`, a contradiction.
-/

@[expose] public section

open Filter TauCeti
open Algebra.TensorProduct (map)
open scoped TensorProduct

namespace Functoriality

universe u

section Ultraproduct

variable {O : Type u} [CommRing O] {A : Type u} [CommRing A] [Bialgebra O A]

/-- The equation `Δ y = ∑ r, u r ⊗ v r` in the bialgebra `R ⊗[O] A` over `R` is the vanishing of one element of
`R ⊗[O] (A ⊗[O] A)`, and this is compatible with changes of `R`. -/
private theorem exists_forall_comul_eq_iff {R T : Type*} [CommRing R] [Algebra O R] [Fintype T] (y : R ⊗[O] A)
    (u v : T → R ⊗[O] A) :
    ∃ z : R ⊗[O] (A ⊗[O] A), ∀ (R' : Type u) [CommRing R'] [Algebra O R'] (f : R →ₐ[O] R'),
      Coalgebra.comul (R := R') (map f (.id O A) y) = ∑ r, map f (.id O A) (u r) ⊗ₜ[R'] map f (.id O A) (v r) ↔
        map f (.id O (A ⊗[O] A)) z = 0 := by
  refine ⟨map (.id O R) (Bialgebra.comulAlgHom O A) y - ∑ r, TauCeti.Algebra.mulBaseChange O R A A (u r ⊗ₜ v r),
    fun R' _ _ f ↦ ?_⟩
  have h₁ : map f (.id O (A ⊗[O] A)) (map (.id O R) (Bialgebra.comulAlgHom O A) y) =
      map (.id O R') (Bialgebra.comulAlgHom O A) (map f (.id O A) y) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
    simp
  have h₂ (r) := DFunLike.congr_fun (AlgHom.map_comp_mulBaseChange f) (u r ⊗ₜ[O] v r)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.map_tmul] at h₂
  simp only [map_sub, map_sum, h₁, h₂, sub_eq_zero]
  rw [← (TensorProduct.AlgebraTensorModule.distribBaseChange O R' A A).injective.eq_iff,
    ← TensorProduct.comulAlgHom_baseChange, map_sum]
  simp [TensorProduct.mulBaseChange_tmul_eq_distribBaseChange_symm]

variable {ι κ : Type u} {U : Ultrafilter ι} {B : ι → Type u} [∀ s, Field (B s)] [∀ s, Algebra O (B s)] {F : Type u}
  [Field F] [Algebra O F] {π : (∀ s, B s) →ₐ[O] F}

/-- If the group `F ⊗[O] A` over an ultraproduct `F` has simple representations with finite common kernel, then so do
the groups over almost all factors. -/
private theorem IsSimpleWithFiniteKernel.eventually [IsNoetherianRing O] [Algebra.FiniteType O A] [IsAlgClosed F]
    [IsReduced (F ⊗[O] A)] (hπ : IsUltraproduct U π) [Finite κ] {n : κ → ℕ}
    {Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ((∀ s, B s) ⊗[O] A)}
    (h : IsSimpleWithFiniteKernel F fun i ↦ (Y i).map (map π (.id O A))) :
    ∀ᶠ s in U, IsSimpleWithFiniteKernel (B s) fun i ↦ (Y i).map (map (Pi.evalAlgHom O B s) (.id O A)) := by
  have : Algebra.FinitePresentation O A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have h₁ (i p q) : ∀ᶠ s in U, Coalgebra.comul (R := B s) (map (Pi.evalAlgHom O B s) (.id O A) (Y i p q)) =
      ∑ r, map (Pi.evalAlgHom O B s) (.id O A) (Y i p r) ⊗ₜ map (Pi.evalAlgHom O B s) (.id O A) (Y i r q) := by
    obtain ⟨z, hz⟩ := exists_forall_comul_eq_iff (Y i p q) (Y i p) fun r ↦ Y i r q
    exact (hπ.eventually_map_eq_zero ((hz F π).mp (h.comul i p q))).mono fun s ↦ (hz _ _).mpr
  have h₂ (i) := hπ.eventually_linearIndependent (Bialgebra.counitAlgHom O A) (h.linearIndependent i)
  have hY {R : Type u} [CommRing R] [Algebra O R] (f : (∀ s, B s) →ₐ[O] R) :
      (fun x : Σ i, Fin (n i) × Fin (n i) ↦ ((Y x.1).map (map f (.id O A)) - 1) x.2.1 x.2.2) =
        fun x ↦ map f (.id O A) ((Y x.1 - 1) x.2.1 x.2.2) := by
    ext ⟨i, p, q⟩
    obtain rfl | hpq := eq_or_ne p q
    · simp
    · simp [hpq]
  have h₃ := hπ.eventually_finite_quotient (hY π ▸ h.finite)
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun p ↦ eventually_all.mpr (h₁ i p),
    eventually_all.mpr h₂, h₃] with s h₁ h₂ h₃
  exact ⟨h₁, h₂, hY (Pi.evalAlgHom O B s) ▸ h₃⟩

end Ultraproduct

variable {O : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O] (K : Type u) [Field K] [Algebra O K]
  [IsFractionRing O K] (A : FiniteTypeCommHopfAlgCat.{u, u} O)

/-- If the generic fibre is connected reductive, then the unipotent radical is trivial in almost all fibres over
algebraically closed fields. -/
private theorem exists_forall_unipotentRadicalDefiningIdeal_eq_augmentation
    (hA : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) A)) :
    ∃ s : O, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra O L], algebraMap O L s ≠ 0 →
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.baseChange (K := L) A) =
        HopfIdeal.augmentation L (FiniteTypeCommHopfAlgCat.baseChange (K := L) A) := by
  obtain ⟨s₀, hs₀, hsm⟩ := exists_forall_smooth_baseChange K A hA.smooth
  by_contra! h
  -- a counterexample `B s` for every `s ≠ 0`; the group over it is smooth
  choose B _ _ _ hB hB' using fun s : {s : O // s ≠ 0} ↦ h (s₀ * s) (mul_ne_zero hs₀ s.2)
  simp only [map_mul, mul_ne_zero_iff] at hB
  -- the ultraproduct of the counterexamples is an extension of `K`
  obtain ⟨U, F, _, _, π, hπ, _, _⟩ := exists_isUltraproduct B fun s ↦ (hB s).2
  let _ : Algebra K F := (IsFractionRing.lift (FaithfulSMul.algebraMap_injective O F)).toAlgebra
  have : IsScalarTower O K F := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap _ x).symm
  have hF : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.baseChange (K := F) A) :=
    (reductiveCommHopfAlgProperty F).prop_of_iso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) O F A)
      hA.baseChange
  have : Algebra.Smooth F (F ⊗[O] A) := hF.smooth
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := F) A) := isReduced_of_smooth F _
  -- the group over `F` has simple representations with finite common kernel, so some counterexample has them as well
  obtain ⟨κ, _, n, Y, hY⟩ := exists_isSimpleWithFiniteKernel (H := FiniteTypeCommHopfAlgCat.baseChange (K := F) A)
    ((FiniteTypeCommHopfAlgCat.isRadicalFamily_unipotentRadicalDefiningIdeal
      |>.baseChange_eq_augmentation_iff_of_perfectField _).mp
        ((reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation _ _).mp hF).2.2)
  choose Y' hY' using fun i p q ↦
    Algebra.TensorProduct.map_surjective π (.id O A) hπ.surjective Function.surjective_id (Y i p q)
  obtain rfl : (fun i ↦ Matrix.map (Y' i) (map π (.id O A))) = Y := by
    ext i p q
    exact hY' i p q
  obtain ⟨s, hs⟩ := (hY.eventually hπ).exists
  have := hsm (B s) (hB s).1.isUnit
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := B s) A) := isReduced_of_smooth (B s) _
  exact hB' s hs.unipotentRadicalDefiningIdeal_eq_augmentation

/-- If the generic fibre is connected reductive, then almost all geometric fibres have no nontrivial connected normal
smooth unipotent subgroup. -/
theorem forAlmostAllFibers_eq_augmentation
    (hA : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) A)) :
    ForAlmostAllFibers O fun L _ _ ↦
      ∀ I : HopfIdeal (AlgebraicClosure L) (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure L)
          (FiniteTypeCommHopfAlgCat.baseChange (K := L) A)), I.IsNormal →
        geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure L) (FiniteTypeCommHopfAlgCat.quotient _ I).obj →
          smoothUnipotentCommHopfAlgProperty (AlgebraicClosure L) (FiniteTypeCommHopfAlgCat.quotient _ I) →
            I = HopfIdeal.augmentation _ _ := by
  obtain ⟨s, hs, h⟩ := exists_forall_unipotentRadicalDefiningIdeal_eq_augmentation K A hA
  refine ⟨s, hs, fun L _ _ hL I hI hc hu ↦ ?_⟩
  have := h (AlgebraicClosure L) (by rwa [IsScalarTower.algebraMap_apply O L, map_ne_zero])
  rw [← FiniteTypeCommHopfAlgCat.isRadicalFamily_unipotentRadicalDefiningIdeal.eq_augmentation_iff_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L) O (AlgebraicClosure L) A),
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff] at this
  exact this I (.mk hI hc hu)

/-- **Almost all fibres are reductive.** If the generic fibre of an affine group scheme of finite type over a noetherian
domain is connected reductive, then almost all fibres are connected reductive. -/
theorem forAlmostAllFibers_reductive
    (hA : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) A)) :
    ForAlmostAllFibers O fun L _ _ ↦
      reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) A) := by
  have hsm : ForAlmostAllFibers O fun L _ _ ↦ Algebra.Smooth L (L ⊗[O] A) :=
    let ⟨s, hs, h⟩ := exists_forall_smooth_baseChange K A hA.smooth
    ⟨s, hs, fun L _ _ hL ↦ h L hL.isUnit⟩
  exact ((hsm.and (forAlmostAllFibers_geometricallyConnected K A.obj hA.smooth hA.geometricallyConnected)).and
    (forAlmostAllFibers_eq_augmentation K A hA)).mono fun L _ _ ⟨⟨h₁, h₂⟩, h₃⟩ ↦
      (reductiveCommHopfAlgProperty_iff L _).mpr ⟨h₁, h₂, h₃⟩

end Functoriality
