/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Points

/-!
# Homomorphisms of algebraic groups on adelic points

A homomorphism `H → G` of affine algebraic groups over a global function field `F` is a homomorphism `f` from the
coordinate ring of `G` to the one of `H`. It gives the homomorphisms `BialgHom.mapDomain f : H(A) → G(A)` on points,
for every `F`-algebra `A`. They commute with the embedding of the rational points in the adelic points
(`Points.mapDomain_rational`), with the components of the adelic points at the places (`Points.mapDomain_toLocal`) and
with the embeddings of the local points (`Points.mapDomain_ofLocal`). They are continuous for the topologies on the
points by `TauCeti.BialgHom.continuous_mapDomain`.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality.Points

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- A homomorphism of algebraic groups commutes with the diagonal embeddings of the rational points. -/
theorem mapDomain_rational (f : G.obj →ₐc[F] H.obj) (x : Points H F) :
    BialgHom.mapDomain f (rational k H x) = rational k G (BialgHom.mapDomain f x) :=
  BialgHom.mapDomain_mapValue_apply f _ x

/-- A homomorphism of algebraic groups commutes with the components at a place. -/
theorem mapDomain_toLocal (f : G.obj →ₐc[F] H.obj) (v : Place k F) (x : Points H (Adele k F)) :
    BialgHom.mapDomain f (toLocal H v x) = toLocal G v (BialgHom.mapDomain f x) :=
  BialgHom.mapDomain_mapValue_apply f _ x

/-- A homomorphism of algebraic groups commutes with the embeddings of the local points. -/
theorem mapDomain_ofLocal (f : G.obj →ₐc[F] H.obj) (v : Place k F) (x : Points H v.Completion) :
    BialgHom.mapDomain f (ofLocal H v x) = ofLocal G v (BialgHom.mapDomain f x) := by
  refine ext_toLocal fun u ↦ ?_
  rw [← mapDomain_toLocal]
  obtain rfl | hu := eq_or_ne u v
  · rw [toLocal_ofLocal_same, toLocal_ofLocal_same]
  · rw [toLocal_ofLocal_of_ne _ hu, toLocal_ofLocal_of_ne _ hu, map_one]

end Functoriality.Points
