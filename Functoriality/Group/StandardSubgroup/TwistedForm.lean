/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Ported.TauCeti.HopfAlgebraGaloisDescent
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Twisted forms of a reductive group

Let `C / κ` be a Galois extension and let `A` be a reductive group over a subfield `k` of `κ`, given by its coordinate
ring. An action `ρ` of `Gal(C/κ)` on `A` with an open kernel gives a form of `A` over `κ`: the group over `κ` whose
functions are the elements of `C ⊗[k] A` that are fixed by the twisted action `τ (c ⊗ a) = τ c ⊗ ρ(τ) a`.

*Proof.* The twisted action is semilinear and compatible with the Hopf operations, and every element has an open
stabilizer, because `C / κ` is algebraic and the kernel of `ρ` is open. So Galois descent (`galois_descent_hopfAlgebra`)
gives a Hopf algebra `B` over `κ` with `C ⊗[κ] B = C ⊗[k] A`. It is of finite type and reductive, because both
properties descend from `C` to `κ`.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct

namespace Functoriality

variable {k κ C : Type} [Field k] [Field κ] [Field C] [Algebra k κ] [Algebra κ C] [Algebra k C] [IsScalarTower k κ C]

section TwistedAction

variable {A : _root_.CommHopfAlgCat.{0} k} (ρ : Gal(C/κ) →* Aut A)

/-- The semilinear automorphism `c ⊗ a ↦ τ c ⊗ ρ(τ) a` of the Hopf algebra `C ⊗ A`. -/
private noncomputable def twistedAut (τ : Gal(C/κ)) : SemilinearAut (C ⊗[k] A) τ.toRingEquiv :=
  ((SemilinearAut.equivBialgEquiv.symm (BialgEquiv.baseChange C (_root_.CommHopfAlgCat.ofIso (ρ τ).asIso))).comp
    (SemilinearAut.standard A (τ.restrictScalars k))).cast (by ext; simp)

private theorem twistedAut_tmul (τ : Gal(C/κ)) (c : C) (a : A) :
    twistedAut ρ τ (c ⊗ₜ a) = τ c ⊗ₜ (ρ τ).asIso.hom.hom a := by
  refine (congrFun (SemilinearAut.coe_cast _ _) _).trans ?_
  rw [SemilinearAut.comp_apply, SemilinearAut.standard_apply, ScalarAut.smul_tmul]
  exact (SemilinearAut.equivBialgEquiv_symm_apply _ _).trans (BialgEquiv.baseChange_tmul ..)

/-- The twisted action `τ (c ⊗ a) = τ c ⊗ ρ(τ) a` of `Gal(C/κ)` on `C ⊗ A`. -/
private noncomputable def twistedAction [Algebra.IsIntegral κ C] (hρ : IsOpen (ρ.ker : Set Gal(C/κ))) :
    ContinuousSemilinearAction κ C (C ⊗[k] A) where
  ρ := .mk' (fun τ ↦ .ofClass (twistedAut ρ τ)) fun σ τ ↦ RingEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul c a => simp [twistedAut_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  semilinear τ c x := (twistedAut ρ τ).apply_smul c x
  open_stabilizer x := by
    -- `τ c ⊗ ρ(τ) a` is locally constant in `τ`, since `c` has an open stabilizer and `ρ` an open kernel
    refine (?_ : IsLocallyConstant fun τ ↦ twistedAut ρ τ x).isOpen_fiber x
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      simp only [twistedAut_tmul]
      exact (isLocallyConstant_smul_of_isOpen_stabilizer (stabilizer_isOpen_of_isIntegral c)).comp₂
        (ρ.isLocallyConstant_of_isOpen_ker hρ) fun c f ↦ c ⊗ₜ f.asIso.hom.hom a
    | add x y hx hy =>
      simp only [map_add]
      exact hx.add hy

end TwistedAction

/-- **The twisted form.** Let `Gal(C/κ)` act on the reductive group `A` over `k` with an open kernel. Then there is a
reductive group `B` over `κ` with an isomorphism `C ⊗ B ≃ C ⊗ A` such that the image of `B` is fixed by the twisted
action `τ (c ⊗ a) = τ c ⊗ ρ(τ) a`. -/
theorem exists_twistedForm [IsGalois κ C] (A : FiniteTypeCommHopfAlgCat.{0, 0} k)
    (hA : reductiveCommHopfAlgProperty k A) (ρ : Gal(C/κ) →* Aut A.obj) (hρ : IsOpen (ρ.ker : Set Gal(C/κ))) :
    ∃ (B : FiniteTypeCommHopfAlgCat.{0, 0} κ) (e : C ⊗[κ] B.obj ≃ₐc[C] C ⊗[k] A.obj),
      reductiveCommHopfAlgProperty κ B ∧ ∀ (τ : Gal(C/κ)) (b : B.obj),
        Algebra.TensorProduct.map ((τ : C →ₐ[κ] C).restrictScalars k) ((ρ τ).asIso.hom.hom : A.obj →ₐ[k] A.obj)
          (e (1 ⊗ₜ b)) = e (1 ⊗ₜ b) := by
  obtain ⟨B, _, _, e, he⟩ :=
    galois_descent_hopfAlgebra κ C _ (twistedAction ρ hρ) fun τ ↦ ⟨twistedAut ρ τ, fun _ ↦ rfl⟩
  -- `C ⊗ B ≃ C ⊗ A` is of finite type and reductive, so `B` is
  have : Algebra.FiniteType k A.obj := A.property
  have : Algebra.FiniteType C (C ⊗[κ] B) := .equiv inferInstance e.symm.toAlgEquiv
  have : Algebra.FiniteType κ B := .of_finiteType_tensorProduct_of_faithfullyFlat C
  refine ⟨.of κ B, e, .of_baseChange (K := C) ((reductiveCommHopfAlgProperty C).prop_of_iso
    (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk e.symm)) hA.baseChange), fun τ b ↦ ?_⟩
  -- the twisted action carries `e (1 ⊗ b)` to `e (τ 1 ⊗ b)`
  have h : twistedAut ρ τ (e (1 ⊗ₜ b)) = e (1 ⊗ₜ b) := (he τ _).trans (by rw [ScalarAut.smul_tmul, map_one])
  refine Eq.trans ?_ h
  induction e (1 ⊗ₜ b) using TensorProduct.inductionOn with
  | tmul c a => exact (twistedAut_tmul ρ τ c a).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Functoriality
