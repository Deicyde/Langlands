/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.RootDataIso
public import Functoriality.Dual.Transport

/-!
# Transport of dual groups along isomorphisms of based root data

A dual group is attached to absolute root data of a group. Let `e : RootDataIso D₁ D₂` be an isomorphism of the based
root data with their Galois actions, for two groups that may be different.

* `DualGroup.transport Gd e` is the dual group `Gd` of `D₁` as a dual group of `D₂`. The complex group, its pinning and
  the action of the Galois group stay the same. Only the identification of the characters of the maximal torus changes.
* The L-group does not change. The identity is an L-homomorphism in both directions, `DualGroup.toTransport` and
  `DualGroup.ofTransport`.
* `LHom.transport e e'` is the bijection between the L-homomorphisms before and after the transport on both sides.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TauCeti.PointTopology SemidirectProduct

namespace Functoriality

/-- Two automorphisms that correspond to each other give the same automorphism of a third group. -/
private theorem symm_trans_trans_eq {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (e : A ≃+ B)
    (c : A ≃+ C) {f : A ≃+ A} {f' : B ≃+ B} (h : ∀ a, e (f a) = f' (e a)) :
    (e.symm.trans c).symm.trans (f'.trans (e.symm.trans c)) = c.symm.trans (f.trans c) := by
  refine AddEquiv.ext fun x ↦ ?_
  simp [← h]

variable {k F ι₁ X₁ Y₁ ι₂ X₂ Y₂ ι₁' X₁' Y₁' ι₂' X₂' Y₂' : Type} [Field k] [Field F] [Algebra k F]
  {G₁ G₂ H₁ H₂ : FiniteTypeCommHopfAlgCat.{0, 0} F} [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂]
  [AddCommGroup Y₂] [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂'] [AddCommGroup Y₂']
  {D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁} {D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂}
  {D₁' : AbsoluteRootData H₁ ι₁' X₁' Y₁'} {D₂' : AbsoluteRootData H₂ ι₂' X₂' Y₂'}

namespace DualGroup

/-- **Transport of a dual group** along an isomorphism `e` of based root data with Galois action. The pinned group and
the action of the Galois group stay the same, and the characters of its torus are identified with the cocharacters of
the other root datum along `e`. -/
noncomputable def transport (Gd : DualGroup D₁) (e : RootDataIso D₁ D₂) : DualGroup D₂ where
  coord := Gd.coord
  finiteType := Gd.finiteType
  smooth := Gd.smooth
  rank := Gd.rank
  pinning := Gd.pinning
  charEquiv := e.cocharacterEquiv.symm.trans Gd.charEquiv
  isSimpleRoot_iff y := (Gd.isSimpleRoot_iff _).trans (e.exists_mem_support_coroot_eq_iff y).symm
  reflection_mem_weylGroup i hi := by
    obtain ⟨i, rfl⟩ := e.equiv.indexEquiv.surjective i
    rw [symm_trans_trans_eq e.cocharacterEquiv Gd.charEquiv (f := (D₁.rootDatum.coreflection i).toAddEquiv)
      (e.cocharacterEquiv_coreflection i)]
    exact Gd.reflection_mem_weylGroup i ((e.mem_support_iff i).mp hi)
  action := Gd.action
  isOpen_ker_action := Gd.isOpen_ker_action
  comapOfIso_action σ := by
    rw [symm_trans_trans_eq e.cocharacterEquiv Gd.charEquiv
      (f := DistribMulAction.toAddEquiv Y₁ (RootPairing.dualGaloisAction D₁.galoisAction σ))
      (f' := DistribMulAction.toAddEquiv Y₂ (RootPairing.dualGaloisAction D₂.galoisAction σ))
      (e.cocharacterEquiv_dualGaloisAction_smul σ)]
    exact Gd.comapOfIso_action σ

variable [IsGlobalFunctionField k F]

variable (k) in
/-- The L-group does not change under transport of the dual group: the identity is an L-homomorphism. -/
noncomputable def toTransport (Gd : DualGroup D₁) (e : RootDataIso D₁ D₂) : LHom k Gd (Gd.transport e) where
  toMonoidHom := MonoidHom.id (Gd.LGroup k)
  continuous_toFun := (LHom.id (k := k) Gd).continuous_toFun
  right_apply := (LHom.id (k := k) Gd).right_apply
  exists_bialgHom := (LHom.id (k := k) Gd).exists_bialgHom
  isSemisimple := (LHom.id (k := k) Gd).isSemisimple

variable (k) in
/-- The identity as an L-homomorphism in the other direction, the inverse of `DualGroup.toTransport`. -/
noncomputable def ofTransport (Gd : DualGroup D₁) (e : RootDataIso D₁ D₂) : LHom k (Gd.transport e) Gd where
  toMonoidHom := MonoidHom.id (Gd.LGroup k)
  continuous_toFun := (LHom.id (k := k) Gd).continuous_toFun
  right_apply := (LHom.id (k := k) Gd).right_apply
  exists_bialgHom := (LHom.id (k := k) Gd).exists_bialgHom
  isSemisimple := (LHom.id (k := k) Gd).isSemisimple

variable (Gd : DualGroup D₁) (e : RootDataIso D₁ D₂)

/-- The two L-homomorphisms between a dual group and its transport are inverse to each other. -/
@[simp]
theorem ofTransport_toTransport (x : Gd.LGroup k) :
    (Gd.ofTransport k e).toMonoidHom ((Gd.toTransport k e).toMonoidHom x) = x := rfl

/-- The two L-homomorphisms between a dual group and its transport are inverse to each other. -/
@[simp]
theorem toTransport_ofTransport (x : (Gd.transport e).LGroup k) :
    (Gd.toTransport k e).toMonoidHom ((Gd.ofTransport k e).toMonoidHom x) = x := rfl

/-- The L-homomorphism to the transported dual group is the identity on the Weil group. -/
@[simp]
theorem toTransport_inr (w : WeilGroup k F) :
    (Gd.toTransport k e).toMonoidHom (SemidirectProduct.inr w) = SemidirectProduct.inr w := rfl

/-- The points of the maximal torus of the transported dual group, given by characters of the cocharacter lattice. -/
theorem torusPoint_transport (τ : Multiplicative Y₂ →* ℂˣ) : (Gd.transport e).torusPoint τ =
    Gd.torusPoint (τ.comp (AddEquiv.toMultiplicative e.cocharacterEquiv).toMonoidHom) :=
  rfl

/-- The isomorphism of the L-groups on points of the maximal torus, given by characters of the cocharacter lattice. -/
theorem toTransport_inl_torusPoint (τ : Multiplicative Y₁ →* ℂˣ) :
    (Gd.toTransport k e).toMonoidHom (SemidirectProduct.inl (Gd.torusPoint τ)) =
      SemidirectProduct.inl ((Gd.transport e).torusPoint
        (τ.comp (AddEquiv.toMultiplicative e.cocharacterEquiv.symm).toMonoidHom)) := by
  have h : (τ.comp (AddEquiv.toMultiplicative e.cocharacterEquiv.symm).toMonoidHom).comp
      (AddEquiv.toMultiplicative e.cocharacterEquiv).toMonoidHom = τ :=
    MonoidHom.ext fun y ↦ congrArg τ (congrArg Multiplicative.ofAdd (e.cocharacterEquiv.symm_apply_apply y.toAdd))
  rw [torusPoint_transport, h]
  rfl

end DualGroup

variable [IsGlobalFunctionField k F] {Gd : DualGroup D₁} {Hd : DualGroup D₁'}

/-- **Transport of L-homomorphisms**: the bijection between the L-homomorphisms before and after the transport of the
dual groups on both sides. -/
noncomputable def LHom.transport (e : RootDataIso D₁ D₂) (e' : RootDataIso D₁' D₂') :
    LHom k Gd Hd ≃ LHom k (Gd.transport e) (Hd.transport e') where
  toFun r := ((Hd.toTransport k e').comp r).comp (Gd.ofTransport k e)
  invFun r := ((Hd.ofTransport k e').comp r).comp (Gd.toTransport k e)
  left_inv r := LHom.ext fun x ↦ by simp
  right_inv r := LHom.ext fun x ↦ by simp

/-- The values of a transported L-homomorphism. -/
@[simp]
theorem LHom.transport_apply (e : RootDataIso D₁ D₂) (e' : RootDataIso D₁' D₂') (r : LHom k Gd Hd)
    (x : (Gd.transport e).LGroup k) : (LHom.transport e e' r).toMonoidHom x =
      (Hd.toTransport k e').toMonoidHom (r.toMonoidHom ((Gd.ofTransport k e).toMonoidHom x)) :=
  rfl

end Functoriality
