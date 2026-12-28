/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The L-group and admissible L-homomorphisms

For a dual group `Gd : DualGroup D` of a connected reductive group over a global function field `F`:

* `Gd.Points` is the group `Ĝ(ℂ)`, with the topology of pointwise convergence on coordinate functions;
* `Gd.LGroup k` is the **L-group** `Ĝ(ℂ) ⋊ W_F` in its Weil form;
* `Gd.torusPoint τ` is the point of the maximal torus `T̂(ℂ) = Hom(Y, ℂˣ)` given by a character `τ` of the cocharacters
  of `G`.

`LHom k Gd Hd` is the type of **admissible L-homomorphisms** `Ĝ(ℂ) ⋊ W_F → Ĥ(ℂ) ⋊ W_F`: continuous homomorphisms over
`W_F` that are algebraic on `Ĝ(ℂ)` and send every element of `W_F` to a semisimple element. An element of
`Ĥ(ℂ) ⋊ W_F` is semisimple when its image in the complex algebraic group `Ĥ ⋊ Δ` is, where `Δ` is the finite group of
automorphisms through which the Weil group acts.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}

namespace DualGroup

attribute [instance] DualGroup.finiteType DualGroup.smooth

variable (Gd : DualGroup D)

/-- The group `Ĝ(ℂ)` of complex points of the dual group. -/
abbrev Points : Type :=
  WithConv (Gd.coord →ₐ[ℂ] ℂ)

/-- The point of the maximal torus `T̂(ℂ) ⊆ Ĝ(ℂ)` with prescribed values on the characters of `T̂`, which are the
cocharacters `Y` of the torus of `G`. -/
noncomputable def torusPoint : (Multiplicative Y →* ℂˣ) →* Gd.Points :=
  (BialgHom.mapDomain Gd.pinning.torus.coordinateMap.hom).comp
    ((DiagonalizableGroup.pointsMulEquiv (R := ℂ) (A := ℂ)).symm.toMonoidHom.comp
      (MonoidHom.compHom' (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom))

variable (k : Type) [Field k] [Algebra k F] [IsGlobalFunctionField k F]

/-- The action of the Weil group on the dual group. -/
noncomputable def weilAction : WeilGroup k F →* Aut Gd.coord :=
  Gd.action.comp (WeilGroup.toGalois k F)

/-- An open subgroup of the Weil group acts trivially on the dual group. -/
theorem isOpen_ker_weilAction : IsOpen ((Gd.weilAction k).ker : Set (WeilGroup k F)) := by
  have h := Gd.isOpen_ker_action.preimage (WeilGroup.continuous_toGalois k F)
  exact h

/-- The Galois group acts on the dual group through a finite quotient. -/
instance finite_range_action : Finite Gd.action.range := by
  have := Subgroup.quotient_finite_of_isOpen _ Gd.isOpen_ker_action
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange Gd.action).toEquiv

/-- The Weil group acts on the dual group through a finite quotient. -/
instance finite_range_weilAction : Finite (Gd.weilAction k).range :=
  have h : (Gd.weilAction k).range ≤ Gd.action.range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, rfl⟩
  Finite.of_injective _ (Subgroup.inclusion_injective h)

/-- The **L-group** `Ĝ(ℂ) ⋊ W_F` in its Weil form. -/
abbrev LGroup : Type :=
  Langlands.LGroup (Gd.weilAction k) ℂ

instance isTopologicalGroup_LGroup : IsTopologicalGroup (Gd.LGroup k) :=
  Langlands.LGroup.isTopologicalGroup (Gd.isOpen_ker_weilAction k) ℂ

end DualGroup

variable (k : Type) [Field k] [Algebra k F] [IsGlobalFunctionField k F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι' X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y']
  {D' : AbsoluteRootData H ι' X' Y'}

/-- An **admissible L-homomorphism** `r : ^LG → ^LH` between the Weil forms of the L-groups. -/
structure LHom (Gd : DualGroup D) (Hd : DualGroup D') extends Gd.LGroup k →* Hd.LGroup k where
  /-- The homomorphism is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The homomorphism is over the Weil group. -/
  right_apply (x : Gd.LGroup k) : (toFun x).right = x.right
  /-- The restriction to the dual group is algebraic. -/
  exists_bialgHom : ∃ f : Hd.coord →ₐc[ℂ] Gd.coord, ∀ g : Gd.Points,
    toFun (SemidirectProduct.inl g) = SemidirectProduct.inl (BialgHom.mapDomain f g)
  /-- The images of the elements of the Weil group are semisimple. -/
  isSemisimple (w : WeilGroup k F) : Langlands.LGroup.IsSemisimple (toFun (SemidirectProduct.inr w))

end Functoriality
