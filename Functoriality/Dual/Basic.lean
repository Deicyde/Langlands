/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple

/-!
# The complex dual group and the L-group

Let `G` be a connected reductive group over a global function field `F` with an absolute root datum
`D : TauCeti.AbsoluteRootData G ι X Y`: `X` and `Y` are the characters and cocharacters of a maximal torus over `F̄`,
and `D.galoisAction` is the action of the absolute Galois group on the based root datum.

`DualGroup D` is the data of a **dual group** of `G`: a pinned connected reductive group `Ĝ` over `ℂ` whose based root
datum is dual to the one of `G`, with the action of the Galois group by pinned automorphisms that is dual to
`D.galoisAction`. The group `Ĝ` is a variable, not a construction. By the existence and isomorphism theorems for split
reductive groups a dual group exists and is unique up to a unique isomorphism of the data, so a statement for every
`DualGroup D` is a statement about *the* dual group. That at most one isomorphism respects the data follows from
`comapOfIso_injective` in `Functoriality.Lemmas.PinnedAutomorphisms`.

`DualGroup.LGroup` is the **L-group** `Ĝ(ℂ) ⋊ W_F` in its Weil form.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33 (1979), Part 2, §§1–2.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- A **complex dual group** of a connected reductive group with absolute root datum `D`. -/
structure DualGroup (D : AbsoluteRootData G ι X Y) where
  /-- The coordinate ring of the dual group `Ĝ` over `ℂ`. -/
  coord : _root_.CommHopfAlgCat.{0} ℂ
  /-- The dual group is of finite type. -/
  [finiteType : Algebra.FiniteType ℂ coord]
  /-- The dual group is smooth. -/
  [smooth : Algebra.Smooth ℂ coord]
  /-- The rank of the dual group. -/
  rank : ℕ
  /-- A pinning of the dual group: a maximal torus `T̂`, a Borel subgroup containing it, and simple root vectors. -/
  pinning : Pinning ℂ coord rank
  /-- The characters of `T̂` are the cocharacters of the torus of `G`. -/
  charEquiv : Y ≃+ (ULift.{0} (Fin rank) →₀ ℤ)
  /-- The simple roots of the dual group are the simple coroots of `G`. -/
  isSimpleRoot_iff (y : Y) :
    pinning.torus.IsSimpleRoot pinning.borel (charEquiv y) ↔ ∃ i ∈ D.base.support, D.rootDatum.coroot i = y
  /-- The simple coreflections of `G` belong to the Weyl group of `T̂`. So the simple coroots of the dual group are the
  simple roots of `G`. -/
  reflection_mem_weylGroup (i : ι) (hi : i ∈ D.base.support) :
    AddEquiv.toMultiplicative
        (charEquiv.symm.trans ((D.rootDatum.coreflection i).toAddEquiv.trans charEquiv)) ∈
      BialgHom.weylGroup pinning.torus.coordinateMap.hom pinning.torus.surjective
  /-- The action of the absolute Galois group on the dual group. -/
  action : Field.absoluteGaloisGroup F →* Aut coord
  /-- An open subgroup of the Galois group acts trivially. -/
  isOpen_ker_action : IsOpen (action.ker : Set (Field.absoluteGaloisGroup F))
  /-- The Galois group acts by pinned automorphisms, and on the characters of `T̂` by its action on the cocharacters
  of `G`. -/
  comapOfIso_action (σ : Field.absoluteGaloisGroup F) :
    pinning.comapOfIso (action σ).asIso =
      pinning.reindex (charEquiv.symm.trans
        ((DistribMulAction.toAddEquiv Y (RootPairing.dualGaloisAction D.galoisAction σ)).trans charEquiv))

end Functoriality
