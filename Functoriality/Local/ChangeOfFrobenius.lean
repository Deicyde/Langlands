/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ConjugateCocharacters
public import Functoriality.Weil.Decomposition

/-!
# Satake parameters over two geometric Frobenius elements

A Satake parameter is an element of the L-group over a geometric Frobenius element `Φ` at the place `v`. Two geometric
Frobenius elements at `v` satisfy `Φ' = w⁻¹ * (Φ * u) * w` for an element `w` of the Weil group and an element `u` of an
inertia group (`GeometricFrobenius.exists_conj`). This file compares the parameters over them.

* `DualGroup.mapDomain_action_torusPoint`: the Galois group acts on the points of the dual torus by its action on the
  cocharacters of the torus of `G`.
* `IsSatakeParameter.change`: if `x` is a Satake parameter over `Φ'`, then `w * x * w⁻¹ * u⁻¹` is one over `Φ`,
  provided that `u` acts trivially on the dual group.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

/-- The action of the Galois group on the cocharacters preserves dominant cocharacters. -/
theorem IsDominantCoweight.galoisAction_smul {y : Y} (hy : IsDominantCoweight D y)
    (s : Field.absoluteGaloisGroup F) :
    IsDominantCoweight D (RootPairing.dualGaloisAction D.galoisAction s • y) := fun j hj ↦ by
  have hs : (D.galoisAction s)⁻¹ ∈ D.base.basedAut := inv_mem (D.galoisAction_mem_basedAut s)
  have h₁ : D.rootDatum.root j = D.galoisAction s • ((D.galoisAction s)⁻¹ • D.rootDatum.root j) :=
    (smul_inv_smul _ _).symm
  rw [RootPairing.dualGaloisAction_apply, h₁, toLinearMap_smul_autFlip_smul,
    ← RootPairing.Equiv.root_indexEquiv_eq_smul]
  refine hy _ ?_
  have := RootPairing.Base.mem_basedAut_iff.1 hs
  exact this.subset ⟨j, hj, rfl⟩

/-- The action of the Galois group on the points of the dual torus is the action on the cocharacters of the torus of
`G`. -/
theorem DualGroup.mapDomain_action_torusPoint (Gd : DualGroup D) (s : Field.absoluteGaloisGroup F)
    (τ : Multiplicative Y →* ℂˣ) :
    BialgHom.mapDomain (Gd.action s).asIso.hom.hom (Gd.torusPoint τ) =
      Gd.torusPoint (τ.comp (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y
        (RootPairing.dualGaloisAction D.galoisAction s))).toMonoidHom) := by
  have h := congrArg (fun P ↦ P.torus.coordinateMap) (Gd.comapOfIso_action s)
  simp only [Pinning.comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, Pinning.reindex_torus,
    SplitMaximalTorus.reindex_coordinateMap] at h
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  have ha := congrArg (fun f ↦ f.hom a) h
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at ha
  -- the point of a character of the torus, as an algebra homomorphism
  have hp (τ : Multiplicative Y →* ℂˣ) (a : Gd.coord) : (Gd.torusPoint τ).ofConv a =
      DiagonalizableGroup.point (R := ℂ) (τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom)
        (Gd.pinning.torus.coordinateMap.hom a) := by
    simp only [DualGroup.torusPoint, MonoidHom.comp_apply, BialgHom.mapDomain_apply]
    rfl
  have hφ (φ : Y ≃+ Y) (b : MonoidAlgebra ℂ (Multiplicative (ULift.{0} (Fin Gd.rank) →₀ ℤ))) :
      DiagonalizableGroup.point (R := ℂ) (τ.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom)
        ((SplitTorus.characterCoordinateRingIso ℂ (Gd.charEquiv.symm.trans (φ.trans Gd.charEquiv))).hom.hom b) =
      DiagonalizableGroup.point (R := ℂ) ((τ.comp (AddEquiv.toMultiplicative φ).toMonoidHom).comp
        (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom) b := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
    | single χ c =>
      rw [SplitTorus.characterCoordinateRingIso_hom_single]
      simp [DiagonalizableGroup.point_single]
  rw [hp, ← hφ, ← ha, ← hp, BialgHom.mapDomain_apply]
  rfl

/-- An element of the Weil group that acts trivially on the dual group commutes with it in the L-group. -/
theorem DualGroup.inr_mul_inl_of_weilAction_eq_one [IsGlobalFunctionField k F] (Gd : DualGroup D) {u : WeilGroup k F}
    (hu : Gd.weilAction k u = 1) (g : Gd.Points) :
    (inr u * inl g : Gd.LGroup k) = inl g * inr u := by
  have h : CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ u g = g := by
    rw [CommHopfAlgCat.pointsAction_apply, hu]
    exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by simp)
  rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← SemidirectProduct.inl_aut, h]

/-- Conjugation by an element of the Weil group on the points of the dual torus. -/
theorem DualGroup.inr_mul_inl_torusPoint_mul_inv [IsGlobalFunctionField k F] (Gd : DualGroup D) (w : WeilGroup k F)
    (τ : Multiplicative Y →* ℂˣ) :
    (inr w * inl (Gd.torusPoint τ) * (inr w)⁻¹ : Gd.LGroup k) =
      inl (Gd.torusPoint (τ.comp (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y
        (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹))).toMonoidHom)) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut, ← Gd.mapDomain_action_torusPoint, CommHopfAlgCat.pointsAction_apply,
    map_inv]
  rfl

variable [IsGlobalFunctionField k F] {Gd : DualGroup D} {v : Place k F}
  {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points G v.Completion) W}

/-- **Change of the Frobenius element.** Let two geometric Frobenius elements at `v` satisfy `Φ' = w⁻¹ * (Φ * u) * w`,
where `w` also relates the embeddings, and let `u` act trivially on the dual group. If `x` is a Satake parameter over
`Φ'`, then `w * x * w⁻¹ * u⁻¹` is a Satake parameter over `Φ`. -/
theorem IsSatakeParameter.change {Φ Φ' : GeometricFrobenius v} {w u : WeilGroup k F}
    {g : Field.absoluteGaloisGroup v.Completion}
    (h : ∀ x : AlgebraicClosure F, Φ'.embedding x = g • Φ.embedding (WeilGroup.toGalois k F w • x))
    (hu : Gd.weilAction k u = 1) (hΦ : Φ'.element = w⁻¹ * (Φ.element * u) * w) {x : Gd.LGroup k}
    (hx : IsSatakeParameter Gd Φ' σ x) : IsSatakeParameter Gd Φ σ (inr w * x * (inr w)⁻¹ * (inr u)⁻¹) := by
  obtain ⟨hfix, B, χ, τ, hB, hχ, hS, ⟨a, rfl⟩, hτ⟩ := hx
  refine ⟨hfix, B, χ, τ.comp (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y
    (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹))).toMonoidHom, hB, hχ, hS,
    ⟨CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w a, ?_⟩, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
  · rw [← Gd.inr_mul_inl_torusPoint_mul_inv, SemidirectProduct.inl_aut, hΦ]
    have hc : (inr u * inl (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w a)⁻¹ : Gd.LGroup k) =
        inl (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w a)⁻¹ * inr u :=
      Gd.inr_mul_inl_of_weilAction_eq_one hu _
    rw [map_inv, SemidirectProduct.inl_aut] at hc
    simp only [map_mul, map_inv] at hc ⊢
    calc _ = inr w * inl a * inl (Gd.torusPoint τ) * (inr w)⁻¹ * inr Φ.element *
          (inr u * (inr w * inl a * (inr w)⁻¹)⁻¹) * (inr u)⁻¹ := by group
      _ = _ := by rw [hc]; group
  · have hy' := hy.galoisAction_smul (WeilGroup.toGalois k F w)⁻¹
    have hly' : l.IsConjugateTo D Φ'.embedding
        (RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F w)⁻¹ • y) := by
      rw [l.isConjugateTo_iff h, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      exact hly
    exact hτ l _ hl hy' hly' ϖ b hϖ hb

end Functoriality
