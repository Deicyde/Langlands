/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Fibers.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Functoriality.Group.Fibers.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Connectedness of almost all fibres

An affine group scheme of finite type over a noetherian domain whose generic fibre is smooth and geometrically connected
has geometrically connected fibres over a nonempty open subset of the base.
-/

@[expose] public section

open TauCeti
open scoped TensorProduct

namespace Functoriality

universe u

/-- **Almost all fibres are connected.** Let `A` be a commutative Hopf algebra of finite type over a noetherian domain
`O` whose generic fibre is smooth and geometrically connected. Then almost all fibres are geometrically connected. -/
theorem forAlmostAllFibers_geometricallyConnected {O : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] (A : _root_.CommHopfAlgCat.{u} O) [Algebra.FiniteType O A]
    (hs : Algebra.Smooth K (K ⊗[O] A))
    (hA : geometricallyConnectedCommHopfAlgProperty K (CommHopfAlgCat.baseChange (K := K) A)) :
    ForAlmostAllFibers O fun L _ _ ↦
      geometricallyConnectedCommHopfAlgProperty L (CommHopfAlgCat.baseChange (K := L) A) := by
  -- The geometric generic fibre is smooth and connected. So its coordinate ring is a domain.
  let Ω := AlgebraicClosure K
  let H := CommHopfAlgCat.baseChange (K := Ω) (CommHopfAlgCat.baseChange (K := K) A)
  have : ConnectedSpace (PrimeSpectrum H) := (hA.baseChange K Ω _).connectedSpace
  have : IsReduced H := isReduced_of_smooth Ω (Ω ⊗[K] (K ⊗[O] A))
  have : IsDomain H := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace Ω H
  have : IsDomain (Ω ⊗[O] A) := (Algebra.TensorProduct.cancelBaseChange O K Ω Ω A).symm.toMulEquiv.isDomain
  -- So almost all fibres are irreducible, and a connected group is geometrically connected.
  have : FaithfulSMul O Ω := .trans O K Ω
  refine (forAlmostAllFibers_irreducibleSpace Ω A).mono fun L _ _ _ ↦ ?_
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := L) A)) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (L ⊗[O] A)))
  exact .of_connectedSpace L _

end Functoriality
