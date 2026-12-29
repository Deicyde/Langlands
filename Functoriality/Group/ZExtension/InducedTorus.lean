/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
public import TauCeti.Algebra.AlgebraicGroup.Torus.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Equivalence
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Etale.Galois

/-!
# Induced tori are Weil restrictions of the multiplicative group

A torus over a field `F` is *induced* if the absolute Galois group permutes a basis of its character lattice
(`TauCeti.TorusCommHopfAlgCat.IsInduced`). This file shows that these are the Weil restrictions `R_{B/F} 𝔾ₘ` of the
multiplicative group along finite étale `F`-algebras `B` (`isInduced_iff_exists_iso_multiplicativeGroupTorus`). As `B`
is a finite product of finite separable extensions `K_i` of `F`, the induced tori are the products of the tori
`R_{K_i/F} 𝔾ₘ`.

The proof uses that tori are determined by their character lattices, and that every finite set with a continuous
action of the absolute Galois group is the set of geometric points of a finite étale algebra
(`exists_etale_equivariant`). TauCeti has the latter for the separable closure; here the values are taken in the
algebraic closure, as for characters.

Split tori are induced (`isInduced_of_split`). The trivial group is the induced torus of rank zero
(`isInduced_quotient_augmentation`).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Algebra.WeilRestriction

namespace Functoriality

universe u

variable {F : Type u} [Field F]

/-- The Weil restriction `R_{B/F} 𝔾ₘ` along a finite étale algebra `B` is an induced torus: its characters have the
geometric points of `B` as a basis. -/
theorem isInduced_multiplicativeGroupTorus (B : Type u) [CommRing B] [Algebra F B] [Module.Finite F B]
    [Algebra.FormallyEtale F B] : (multiplicativeGroupTorus F B).IsInduced :=
  TorusCommHopfAlgCat.isInduced_iff.2 <| (Representation.isPermutation_ofMulAction _).of_equiv
    (multiplicativeGroupGeometricCharacterRepresentationEquiv F B)

/-- **Split tori are induced**: the absolute Galois group acts trivially on the characters. -/
theorem isInduced_of_split {T : TorusCommHopfAlgCat F} (h : splitTorusCommHopfAlgProperty F T.obj) : T.IsInduced :=
  TorusCommHopfAlgCat.isInduced_of_forall_smul_eq
    (T.property.splitTorusCommHopfAlgProperty_iff_forall_smul_eq.1 h)

/-- **Finite sets with a Galois action are the geometric points of finite étale algebras.** Let the absolute Galois
group of `F` act on a finite set `X` with open stabilizers. Then there is a finite étale `F`-algebra `B` with an
equivariant bijection between `X` and the homomorphisms from `B` to the algebraic closure. -/
theorem exists_etale_equivariant {X : Type u} [Finite X] [MulAction (Field.absoluteGaloisGroup F) X]
    (hX : ∀ x : X, IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup F) x : Set (Field.absoluteGaloisGroup F))) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra F B) (_ : Algebra.Etale F B) (_ : Module.Finite F B)
      (f : X ≃ (B →ₐ[F] AlgebraicClosure F)), ∀ (σ : Field.absoluteGaloisGroup F) (x : X), f (σ • x) = σ • f x := by
  -- let the automorphisms of the separable closure act
  let e := absoluteGaloisGroupRestrictEquiv F
  let _ : MulAction Gal(SeparableClosure F/F) X := .compHom X e.symm.toMulEquiv.toMonoidHom
  have hsmul (σ : Field.absoluteGaloisGroup F) (x : X) : e σ • x = σ • x :=
    congrArg (· • x) (e.symm_apply_apply σ)
  obtain ⟨B, _, _, _, _, f, hf⟩ := exists_mulActionHom_algHom_bijective (K := F) (Ω := SeparableClosure F) (X := X)
    fun x ↦ (hX x).preimage e.symm.continuous
  -- the values of the geometric points of `B` are separable
  have := Algebra.FormallyUnramified.isSeparable' F B
  have hsep (φ : B →ₐ[F] AlgebraicClosure F) (b : B) : IsSeparable F (φ b) :=
    Polynomial.Separable.of_dvd (Algebra.IsSeparable.isSeparable F b) <| minpoly.dvd F _ <| by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let i : SeparableClosure F →ₐ[F] AlgebraicClosure F := (separableClosure F (AlgebraicClosure F)).val
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    .ofBijective (fun x ↦ i.comp (f x)) ⟨fun x y hxy ↦ hf.1 ?_, fun φ ↦ ?_⟩, fun σ x ↦ ?_⟩
  · exact AlgHom.ext fun b ↦ i.injective congr($hxy b)
  · let ψ : B →ₐ[F] SeparableClosure F :=
      φ.codRestrict (separableClosure F (AlgebraicClosure F)).toSubalgebra fun b ↦
        mem_separableClosure_iff.2 (hsep φ b)
    obtain ⟨x, hx⟩ := hf.2 ψ
    exact ⟨x, by simp only [hx]; rfl⟩
  · ext b
    have h : f (σ • x) = e σ • f x := by rw [← hsmul, map_smul]
    exact (congrArg (fun φ : B →ₐ[F] SeparableClosure F ↦ i (φ b)) h).trans
      (coe_absoluteGaloisGroupRestrictEquiv_apply F σ (f x b))

/-- An equivariant bijection of sets gives an isomorphism of permutation representations. -/
private noncomputable def ofMulActionEquiv {G X Y : Type*} [Monoid G] [MulAction G X] [MulAction G Y] (f : X ≃ Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    (Representation.ofMulAction ℤ G X).Equiv (Representation.ofMulAction ℤ G Y) :=
  .mk ((MonoidAlgebra.basis X ℤ).equiv (MonoidAlgebra.basis Y ℤ) f) fun g ↦ by
    refine (MonoidAlgebra.basis X ℤ).ext fun x ↦ ?_
    have h (x : X) := (MonoidAlgebra.basis X ℤ).equiv_apply x (MonoidAlgebra.basis Y ℤ) f
    simp only [MonoidAlgebra.basis_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidAlgebra.basis_apply,
      Representation.ofMulAction_single, h, hf]

/-- **Induced tori are the Weil restrictions of the multiplicative group along finite étale algebras.** -/
theorem isInduced_iff_exists_iso_multiplicativeGroupTorus (T : TorusCommHopfAlgCat F) :
    T.IsInduced ↔ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra F B) (_ : Algebra.Etale F B) (_ : Module.Finite F B),
      Nonempty (T ≅ multiplicativeGroupTorus F B) := by
  refine ⟨fun h ↦ ?_, fun ⟨B, _, _, _, _, ⟨e⟩⟩ ↦ (isInduced_multiplicativeGroupTorus B).of_iso e.symm⟩
  -- the character lattice is the permutation representation on a finite set `X` with open stabilizers
  obtain ⟨X, _, ⟨e⟩⟩ := Representation.isPermutation_iff_exists_equiv_ofMulAction.1
    (TorusCommHopfAlgCat.isInduced_iff.1 h)
  have := Module.Finite.equiv e.symm.toLinearEquiv
  have : Finite X := Module.Finite.finite_basis (MonoidAlgebra.basis X ℤ)
  have hX (x : X) : IsOpen (MulAction.stabilizer (Field.absoluteGaloisGroup F) x :
      Set (Field.absoluteGaloisGroup F)) := by
    refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_)
      (CommHopfAlgCat.stabilizer_groupLike_isOpen (e (.single x 1)).toMul)
    rw [MulAction.mem_stabilizer_iff] at hσ ⊢
    have h₁ : e (Representation.ofMulAction ℤ _ X σ (.single x 1)) = e (.single x 1) := by
      refine (e.toIntertwiningMap.isIntertwining _ _ σ (.single x 1)).trans ?_
      exact (Representation.ofMulDistribMulAction_apply_apply _ _ σ _).trans (congrArg Additive.ofMul hσ)
    have h₂ := e.toLinearEquiv.injective h₁
    rw [Representation.ofMulAction_single] at h₂
    exact MonoidAlgebra.single_left_injective one_ne_zero h₂
  -- `X` is the set of geometric points of `B`, so the character lattices are isomorphic
  obtain ⟨B, _, _, _, _, f, hf⟩ := exists_etale_equivariant hX
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let j : CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj ≅
      CommHopfAlgCat.geometricCharacterRepresentation (multiplicativeGroupTorus F B).obj.obj :=
    Rep.mkIso ((e.symm.trans (ofMulActionEquiv f hf)).trans
      (multiplicativeGroupGeometricCharacterRepresentationEquiv F B))
  let l : TorusCommHopfAlgCat.characterLatticeFunctor.obj T ≅
      TorusCommHopfAlgCat.characterLatticeFunctor.obj (multiplicativeGroupTorus F B) :=
    ObjectProperty.isoMk _ (eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj T) ≪≫ j ≪≫
      eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj _).symm)
  exact ⟨TorusCommHopfAlgCat.characterLatticeFunctor.preimageIso l⟩

/-! ### The trivial torus -/

/-- The functions on the trivial subgroup are constant. -/
private theorem algebraMap_quotient_augmentation_surjective (H : _root_.CommHopfAlgCat.{u} F) :
    Function.Surjective (algebraMap F (CommHopfAlgCat.quotient H (HopfIdeal.augmentation F H))) := fun x ↦ by
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ _ x
  refine ⟨Coalgebra.counit x, Ideal.Quotient.eq.2 ?_⟩
  rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation, map_sub, Bialgebra.counit_algebraMap, sub_self]

/-- The trivial group has only the trivial character. The trivial group is given here as the trivial subgroup of an
affine group. -/
theorem subsingleton_additiveCharacterGroup_quotient_augmentation (H : _root_.CommHopfAlgCat.{u} F) :
    Subsingleton (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H (HopfIdeal.augmentation F H))) := by
  have hsurj := Algebra.TensorProduct.includeLeft_surjective (AlgebraicClosure F) (AlgebraicClosure F)
    (algebraMap_quotient_augmentation_surjective H)
  have hone (χ : CommHopfAlgCat.geometricCharacterGroup
      (CommHopfAlgCat.quotient H (HopfIdeal.augmentation F H))) : χ = 1 := by
    obtain ⟨a, ha⟩ := hsurj χ.val
    have h := χ.isGroupLikeElem_val.counit_eq_one
    rw [← ha] at h
    obtain rfl : a = 1 := (Bialgebra.counit_algebraMap a).symm.trans h
    exact GroupLike.val_injective (by rw [← ha, map_one, GroupLike.val_one])
  exact ⟨fun χ χ' ↦ Additive.toMul.injective ((hone _).trans (hone _).symm)⟩

/-- The trivial group is an induced torus. The trivial group is given here as the trivial subgroup of an affine group.
-/
theorem isInduced_quotient_augmentation (H : FiniteTypeCommHopfAlgCat.{u, u} F) :
    TorusCommHopfAlgCat.IsInduced ⟨_, HopfIdeal.torusCommHopfAlgProperty_quotient_augmentation H⟩ :=
  have := subsingleton_additiveCharacterGroup_quotient_augmentation H.obj
  TorusCommHopfAlgCat.isInduced_of_forall_smul_eq fun _ _ ↦ Additive.ofMul.injective (Subsingleton.elim _ _)

end Functoriality
