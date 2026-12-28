/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic

/-!
# Local components of irreducible admissible representations

The group `G(𝔸)` is the product of `G(F_v)` and the group of points over the adeles without the component at `v`. An
irreducible admissible representation of a product of two locally profinite groups is a tensor product, and so its
restriction to `G(F_v)` is a sum of copies of one irreducible representation. This is the part of Flath's theorem that
the statement of the main theorem uses.

TauCeti has the algebraic ingredients: restricted tensor products of representations
(`TauCeti.RepresentationTheory.Tensor.Restricted`) and the factorization of simple modules over a tensor product
(`TauCeti.RepresentationTheory.Irreducible.ExternalTensor`).

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33 (1979), Part 1,
  179–183.
-/

@[expose] public section

open TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Points G (Adele k F)) V}

/-- **Standard result.** An irreducible admissible representation of `G(𝔸)` has a local component at every place. -/
theorem exists_isLocalComponent (hπ : π.IsIrreducible) (h : π.IsAdmissible) (v : Place k F) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (Points G v.Completion) W),
      IsLocalComponent π v σ := by
  sorry

/-- **Standard result.** The local component of an irreducible admissible representation of `G(𝔸)` at a place is unique
up to isomorphism. -/
theorem IsLocalComponent.nonempty_equiv (hπ : π.IsIrreducible) (h : π.IsAdmissible) {v : Place k F}
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {σ : Representation ℂ (Points G v.Completion) W} {σ' : Representation ℂ (Points G v.Completion) W'}
    (hσ : IsLocalComponent π v σ) (hσ' : IsLocalComponent π v σ') : Nonempty (σ.Equiv σ') := by
  sorry

end Functoriality
