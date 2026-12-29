/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange

/-!
# Centralizers and identity components under extension of the base field

Let `K` be an extension of a field `k`, and let `G` be an affine algebraic group over `k`.

* The base change to `K` of the identity component of a closed subgroup of `G` is the identity component of the base
  change (`baseChangeHopfIdeal_identityComponent`). This holds because the identity component is geometrically
  connected.
* Let `v` be an element of the Lie algebra of `G`. The base change to `K` of the centralizer of `v` in `G` is the
  centralizer of `v` in the base change of `G` (`baseChangeHopfIdeal_centralizerHopfIdeal`). Here the centralizer is the
  stabilizer of `v` for the adjoint representation, as a group scheme. It need not be smooth.

The Lie algebra of `G` is the dual of the cotangent space at the identity. TauCeti's equivalence
`Derivation.cotangentDualBaseChangeEquiv` identifies the Lie algebra of `G` over `K` with the base change of the Lie
algebra of `G`.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TensorProduct

namespace Functoriality

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **The identity component commutes with extension of the base field.** For a closed subgroup of an affine group over
`k`, the base change to `K` of its identity component is the identity component of its base change. -/
theorem baseChangeHopfIdeal_identityComponent {H : FiniteTypeCommHopfAlgCat.{u, u} k} (I : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) I.identityComponent =
      HopfIdeal.identityComponent (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  set J := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  let H' := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  have hJ := HopfIdeal.geometricallyConnected_identityComponent (H := H') J
  refine le_antisymm ?_ (HopfIdeal.identityComponent_le_of_le (H := H')
    (CommHopfAlgCat.baseChangeHopfIdeal_mono I.le_identityComponent) ?_)
  · -- The identity component over `K` is connected, so it maps into the identity component over `k`.
    let g : CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H.obj I) ⟶
        CommHopfAlgCat.quotient H'.obj (HopfIdeal.identityComponent (H := H') J) :=
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) I).inv ≫
        CommHopfAlgCat.quotientMapOfLe H'.obj (HopfIdeal.le_identityComponent (H := H') J)
    have hg : CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient H.obj I) ≫ g =
        CommHopfAlgCat.mkQuotient H'.obj (HopfIdeal.identityComponent (H := H') J) := by
      rw [← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
      exact CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe _ _
    rw [← HopfIdeal.toIdeal_le_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    refine (CommHopfAlgCat.mkQuotient_eq_zero_iff H'.obj _ _).mp ?_
    rw [← hg]
    refine Eq.trans ?_ (CommHopfAlgCat.apply_one_tmul_eq_zero_of_mem_identityComponentHopfIdeal hJ g
      ((HopfIdeal.mem_identityComponent I x).mp hx))
    exact congrArg g.hom (CommHopfAlgCat.baseChangeMap_apply_tmul (CommHopfAlgCat.mkQuotient H.obj I) (1 : K) x)
  · exact (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) I.identityComponent).symm
      (I.geometricallyConnected_identityComponent.baseChange k K _)

attribute [local instance] Derivation.adjointComodule in
/-- **The centralizer of an element of the Lie algebra commutes with extension of the base field.** The centralizer is
the stabilizer of the element for the adjoint representation. -/
theorem baseChangeHopfIdeal_centralizerHopfIdeal {B : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k B]
    (v : Module.Dual k (Bialgebra.CotangentSpace k B)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (centralizerHopfIdeal B v) =
      centralizerHopfIdeal (CommHopfAlgCat.baseChange (K := K) B)
        (Derivation.cotangentDualBaseChangeEquiv k K B (1 ⊗ₜ v)) := by
  let e := Derivation.cotangentDualBaseChangeEquiv k K B
  let _ := Comodule.baseChange (R := k) (H := B) (M := Module.Dual k (Bialgebra.CotangentSpace k B)) K
  -- The identification `e` of the Lie algebras is a morphism of representations, so it preserves stabilizers.
  let Φ : Comodule.Hom K (K ⊗[k] B) (K ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k B))
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[k] B))) :=
    ⟨e.toLinearMap, Derivation.map_coact_cotangentDualBaseChangeEquiv⟩
  have h1 : centralizerHopfIdeal (K ⊗[k] B) (e (1 ⊗ₜ v)) =
      Comodule.stabilizerHopfIdeal K (K ⊗[k] B) ((1 : K) ⊗ₜ[k] v) :=
    (centralizerHopfIdeal_def ..).trans (Comodule.stabilizerHopfIdeal_map_of_injective Φ e.injective _)
  have h2 (J : HopfIdeal K (K ⊗[k] B)) : Comodule.stabilizerHopfIdeal K (K ⊗[k] B) ((1 : K) ⊗ₜ[k] v) ≤ J ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := K) (centralizerHopfIdeal B v) ≤ J := by
    have h := Comodule.stabilizerHopfIdeal_baseChange_le_ker_iff (K := K) v (Ideal.Quotient.mkₐ K J.toIdeal)
    rw [← centralizerHopfIdeal_def] at h
    rw [← HopfIdeal.toIdeal_le_toIdeal, ← HopfIdeal.toIdeal_le_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal,
      Ideal.map_le_iff_le_comap]
    refine (Eq.to_iff ?_).trans (h.trans (Eq.to_iff ?_))
    · rw [Ideal.Quotient.mkₐ_ker]
    · congr 1
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem
  exact le_antisymm ((h2 _).mp h1.ge) (h1.le.trans ((h2 _).mpr le_rfl))

end Functoriality
