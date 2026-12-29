/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import Functoriality.Group.DescentCocharacter
import Functoriality.Group.LiftCocharacter
import Functoriality.Group.MaximalTorus.CentralizerCocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Reduction

/-!
# The torus of a regular cocharacter splits over an unramified extension

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field `F`, and let `ψ` be a regular cocharacter
of `𝒢`. The centralizer `Z(ψ)` is a torus on every geometric fibre of `𝒢`.

* `IsRegularCocharacter.exists_splitTorus_unramifiedExtension`: the torus `Z(ψ)` over `F` splits over a finite
  unramified extension of `F`.
* `IsRegularCocharacter.exists_baseChangeCocharacter_eq`: so a cocharacter of `Z(ψ)` over the algebraic closure of `F`
  is defined over `F` if it is fixed by one Frobenius element.

The file `Functoriality.Local.ReductiveModel.Torus` shows that `Z(ψ)` splits over the completion of the maximal
unramified extension. For the descent of cocharacters we need an extension of finite degree.

## The proof

The torus `Z(ψ)` over the residue field of `F` splits over a finite extension `κ` of the residue field. There is a
finite unramified extension `L` of `F` in the algebraic closure with the residue field `κ`. Its valuation ring is a
complete local ring. So `Z(ψ)` is a split torus over the valuation ring of `L`, because its special fibre is a split
torus (`splitTorusCommHopfAlgProperty_quotient_leviDefiningHopfIdeal`), and in particular it is a split torus over `L`.

A Frobenius element generates the Galois group of `L` over `F`. So the second statement is the descent along a cyclic
extension (`exists_comp_baseChangeCocharacter_eq`). It uses the Frobenius element as in the definition of the Satake
parameter, a geometric one: its inverse is a lift of the arithmetic Frobenius.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti TensorProduct ValuativeRel

namespace Functoriality

section BaseChange

universe u

variable {O : Type u} [CommRing O] {A : FiniteTypeCommHopfAlgCat.{u, u} O}

/-- The centralizer of a cocharacter commutes with base change. -/
private theorem nonempty_quotient_levi_iso (ψ : A.obj →ₐc[O] LaurentPolynomial O) (S : Type u) [CommRing S]
    [Algebra O S] :
    Nonempty (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := S) A)
        (Cocharacter.leviDefiningHopfIdeal (ψ.baseChangeCocharacter S)) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := S)
        (FiniteTypeCommHopfAlgCat.quotient A (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  rw [← Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal]
  exact ⟨ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := S) _)⟩

/-- Let `R` be a complete noetherian local ring over `O` in a field `L`, and let `κ` be a field between `O` and the
residue field of `R`. Let `ψ` be a cocharacter of a smooth group over `O` whose fibre over `L` is geometrically
connected. If the centralizer of `ψ` is a split torus over `κ`, it is a split torus over `L`. -/
private theorem splitTorus_baseChange_quotient_levi (κ R : Type u) {L : Type u} [Field κ] [Algebra O κ]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Algebra O R] [Algebra κ (ResidueField R)] [IsScalarTower O κ (ResidueField R)] [Field L] [Algebra R L]
    [Algebra O L] [IsScalarTower O R L] [Algebra.Smooth O A.obj] (hRL : Function.Injective (algebraMap R L))
    (hA : geometricallyConnectedCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) A).obj)
    {ψ : A.obj →ₐc[O] LaurentPolynomial O}
    (hψ : splitTorusCommHopfAlgProperty κ (FiniteTypeCommHopfAlgCat.baseChange (K := κ)
      (FiniteTypeCommHopfAlgCat.quotient A (Cocharacter.leviDefiningHopfIdeal ψ)))) :
    splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L)
      (FiniteTypeCommHopfAlgCat.quotient A (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hRL
  obtain ⟨j⟩ := nonempty_quotient_levi_iso ψ R
  obtain ⟨j'⟩ := nonempty_quotient_levi_iso (A := FiniteTypeCommHopfAlgCat.baseChange (K := R) A)
    (ψ.baseChangeCocharacter R) (ResidueField R)
  -- the centralizer is a split torus over the residue field of `R`
  have h₁ := (splitTorusCommHopfAlgProperty (ResidueField R)).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := κ) O (ResidueField R) _ ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := R) O (ResidueField R) _).symm ≪≫
      ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := ResidueField R)).mapIso j).symm ≪≫ j'.symm)
    (hψ.baseChange (ResidueField R))
  -- so it is a split torus over the complete local ring `R`
  have h₂ := (splitTorusCommHopfAlgProperty R).prop_of_iso j
    (splitTorusCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (F := L)
      ((geometricallyConnectedCommHopfAlgProperty L).prop_of_iso
        (CommHopfAlgCat.baseChangeTowerIso (E := R) O L A.obj).symm hA) h₁)
  exact (splitTorusCommHopfAlgProperty L).prop_of_iso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := R) O L _)
    (h₂.baseChange L)

end BaseChange

section LocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}
  {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}

/-- The centralizer of a regular cocharacter is a torus over the residue field. -/
private theorem torus_residueField (hψ : IsRegularCocharacter 𝒢 ψ) :
    torusCommHopfAlgProperty 𝓀[F] (FiniteTypeCommHopfAlgCat.baseChange (K := 𝓀[F])
      (FiniteTypeCommHopfAlgCat.quotient 𝒢.coord (Cocharacter.leviDefiningHopfIdeal ψ))) := by
  refine torusCommHopfAlgProperty.of_torus_baseChange 𝓀[F] (AlgebraicClosure 𝓀[F]) _ ?_
  exact (torusCommHopfAlgProperty _).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := AlgebraicClosure 𝓀[F]) _) ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := 𝓀[F]) 𝒪[F] (AlgebraicClosure 𝓀[F]) _).symm)
    (hψ (AlgebraicClosure 𝓀[F])).torus

/-- **The torus of a regular cocharacter splits over an unramified extension.** Let `ψ` be a regular cocharacter of a
reductive model over the valuation ring of a local field `F`. Then the centralizer `Z(ψ)` of `ψ` in the group over `F`
is a split torus over a finite unramified extension of `F`. -/
theorem IsRegularCocharacter.exists_splitTorus_unramifiedExtension (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 ψ) :
    ∃ f : ℕ, splitTorusCommHopfAlgProperty (unramifiedExtension F (AlgebraicClosure F) f)
      (FiniteTypeCommHopfAlgCat.baseChange (K := unramifiedExtension F (AlgebraicClosure F) f)
        (FiniteTypeCommHopfAlgCat.quotient H (Cocharacter.leviDefiningHopfIdeal (genericCocharacter 𝒢 ψ)))) := by
  -- the torus over the residue field splits over a finite extension `κ`, the residue field of an unramified extension
  obtain ⟨κ, hκ⟩ := (torus_residueField hψ).exists_finiteGalois_split
  let L := unramifiedExtension F (AlgebraicClosure F) (Module.finrank 𝓀[F] κ)
  let _ := finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) L
  let _ := finiteIntermediateFieldTopology F (AlgebraicClosure F) L
  have _ := finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F) L
  have _ := finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) L
  obtain ⟨e⟩ : Nonempty (𝓀[L] ≃ₐ[𝓀[F]] κ) :=
    nonempty_residueFieldAlgEquiv_unramifiedExtension F (AlgebraicClosure F) κ
  let _ : Algebra κ 𝓀[L] := e.symm.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower 𝒪[F] κ 𝓀[L] := by
    refine .of_algebraMap_eq fun x ↦ ?_
    rw [IsScalarTower.algebraMap_apply 𝒪[F] 𝓀[F] κ, IsScalarTower.algebraMap_apply 𝒪[F] 𝓀[F] 𝓀[L]]
    exact (e.symm.commutes _).symm
  have : IsScalarTower 𝒪[F] 𝒪[L] L := .of_algebraMap_eq fun _ ↦ rfl
  have := 𝒢.smooth
  -- the generic fibre is geometrically connected
  have hA : geometricallyConnectedCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) 𝒢.coord).obj := by
    have h := (reductiveCommHopfAlgProperty F).prop_of_iso 𝒢.genericFiberIso.symm h𝒢.genericFiber
    exact ((reductiveCommHopfAlgProperty L).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := F) 𝒪[F] L 𝒢.coord) h.baseChange).geometricallyConnected
  have h₁ := splitTorus_baseChange_quotient_levi κ 𝒪[L] (L := L) Subtype.val_injective hA
    ((splitTorusCommHopfAlgProperty κ).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := 𝓀[F]) 𝒪[F] κ _) hκ)
  refine ⟨Module.finrank 𝓀[F] κ, ?_⟩
  -- the centralizer in the group over `F` is the generic fibre of the centralizer in the model
  rw [leviDefiningHopfIdeal_genericCocharacter]
  exact (splitTorusCommHopfAlgProperty L).prop_of_iso
    ((FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := F) 𝒪[F] L _).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := L)).mapIso
        (FiniteTypeCommHopfAlgCat.quotientIsoOfIso 𝒢.genericFiberIso.symm _ ≪≫
          ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := F) _)).symm) h₁

/-- **Descent for the cocharacters of `Z(ψ)`.** Let `ψ` be a regular cocharacter of a reductive model over the valuation
ring of a local field `F`, and let `l` be a cocharacter of the torus `Z(ψ)` over the algebraic closure of `F`. If `l` is
fixed by an element of the absolute Galois group of `F` whose inverse is an arithmetic Frobenius lift, then `l` is
defined over `F`. -/
theorem IsRegularCocharacter.exists_baseChangeCocharacter_eq (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ⁻¹)
    {l : (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) H).obj →ₐc[AlgebraicClosure F]
      LaurentPolynomial (AlgebraicClosure F)}
    (hl : ∀ c : (AlgebraicClosure F)ˣ, Cocharacter.pointsHom (AlgebraicClosure F) l c ∈
      Cocharacter.levi (AlgebraicClosure F) ((genericCocharacter 𝒢 ψ).baseChangeCocharacter (AlgebraicClosure F)))
    (hlσ : l.scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv σ) = l) :
    ∃ l₀ : H →ₐc[F] LaurentPolynomial F,
      (∀ c : Fˣ, Cocharacter.pointsHom F l₀ c ∈ Cocharacter.levi F (genericCocharacter 𝒢 ψ)) ∧
        l₀.baseChangeCocharacter (AlgebraicClosure F) = l := by
  let E := AlgebraicClosure F
  obtain ⟨f, hf⟩ := hψ.exists_splitTorus_unramifiedExtension h𝒢
  let L := unramifiedExtension F E f
  let I := Cocharacter.leviDefiningHopfIdeal (genericCocharacter 𝒢 ψ)
  let p : H →ₐc[F] H ⧸ I.toIdeal := Bialgebra.Quotient.mkBialgHom I.toIdeal
  have hp : Function.Surjective p := Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  -- the torus `Z(ψ)` is diagonalizable over `L`
  have hQ : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[F] (H ⧸ I.toIdeal)))) = ⊤ := by
    have h := congrArg Subcoalgebra.toSubmodule
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp (hf.groupLikeSpanned L _))
    rwa [Subcoalgebra.groupLikeSetSpan_toSubmodule, Set.image_univ] at h
  -- the restriction of `σ` generates the Galois group of `L`
  have hτ : Subgroup.zpowers (AlgEquiv.restrictNormalHom L (Field.absoluteGaloisGroup.toAlgEquiv σ)) = ⊤ := by
    rw [← Subgroup.zpowers_inv, ← map_inv]
    exact hσ.zpowers_restrictNormalHom_unramifiedExtension
  -- the functions that vanish on `Z(ψ)` are in the kernel of `l`
  have hlI (x : H) (hx : p x = 0) : l (1 ⊗ₜ x) = 0 := by
    have hx' : x ∈ I.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have h₁ : CommHopfAlgCat.baseChangeHopfIdeal (K := E) I = _ :=
      Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal _
    refine RingHom.mem_ker.mp (toIdeal_le_ker_of_forall_pointsHom_mem
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := E) H) (I := CommHopfAlgCat.baseChangeHopfIdeal (K := E) I)
      (l := l) (fun c ↦ ?_) (CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal hx'))
    rw [h₁, Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact hl c
  obtain ⟨l₀, hl₀⟩ := exists_comp_baseChangeCocharacter_eq (K := F) (L := L) (E := E) hp hQ
    (fun x ↦ (AlgEquiv.restrictNormalHom_apply L _ x).symm) hτ hlσ hlI
  refine ⟨l₀.comp p, fun c ↦ ?_, hl₀⟩
  rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ (CommAlgCat.of F F),
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  have : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, BialgHom.comp_apply, this, map_zero, map_zero]

end LocalField

end Functoriality
