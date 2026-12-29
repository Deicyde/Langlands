/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# The weight space decomposition of the Lie algebra

Let a diagonalizable group `D(X)` act on the Lie algebra of an affine group `G` of finite type over a field through a
homomorphism `D(X) → G`. The Lie algebra is the direct sum of the weight spaces `Derivation.adjointWeightSpace` of the
characters in `X`. In TauCeti this is `Derivation.isInternal_adjointWeightSpace`, a statement that depends on a decision
procedure for equality in `X`. The two halves of this statement that are used in the project do not depend on one:

* `iSupIndep_adjointWeightSpace`: the weight spaces are independent.
* `iSup_adjointWeightSpace_eq_top`: the weight spaces span the Lie algebra.

The weight spaces are subspaces of the dual of the cotangent space of `G`. The Lie algebra of a closed subgroup of `G`
is given in this space by the differential of the inclusion:

* `mem_range_dualCotangentMap_iff`: the image of this differential is the Lie algebra of the subgroup, which TauCeti
  defines by derivations.
* `dualCotangentMap_mem_adjointWeightSpace_one`: a diagonalizable group acts trivially on its own Lie algebra. So for a
  homomorphism `D(X) → G`, the image of the Lie algebra of `D(X)` lies in the weight space of the trivial character.
-/

@[expose] public section

open TauCeti

namespace Functoriality

universe u

section Decomposition

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommGroup X]

/-- The weight spaces of a diagonalizable group on the Lie algebra are independent. -/
theorem iSupIndep_adjointWeightSpace (π : H →ₐc[k] MonoidAlgebra k X) :
    iSupIndep (Derivation.adjointWeightSpace π) := by
  classical
  exact (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep

/-- The weight spaces of a diagonalizable group on the Lie algebra span the Lie algebra. -/
theorem iSup_adjointWeightSpace_eq_top (π : H →ₐc[k] MonoidAlgebra k X) :
    ⨆ χ, Derivation.adjointWeightSpace π χ = ⊤ := by
  classical
  exact (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top

end Decomposition

section Subgroup

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The Lie algebra of a closed subgroup is the image of the differential of its inclusion. -/
theorem mem_range_dualCotangentMap_iff {L : Type u} [CommRing L] [HopfAlgebra k L] {π : H →ₐc[k] L}
    (hπ : Function.Surjective π) {x : Module.Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ LinearMap.range (Derivation.dualCotangentMap π) ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈ (HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k) := by
  rw [BialgHom.lieSubalgebra_kerOfSurjective, LieHom.mem_range, LinearMap.mem_range,
    ← (Derivation.cotangentLinearEquiv (R := k) (A := L) (B := k)).toEquiv.exists_congr_right]
  refine exists_congr fun z ↦ ?_
  rw [LinearEquiv.coe_toEquiv, derivationCompLieHom_apply, ← Derivation.cotangentLinearEquiv_dualCotangentMap,
    EmbeddingLike.apply_eq_iff_eq]

/-- A diagonalizable group acts trivially on its own Lie algebra. -/
theorem dualCotangentMap_mem_adjointWeightSpace_one [Algebra.FiniteType k H] {M : Type u} [CommGroup M]
    (π : H →ₐc[k] MonoidAlgebra k M) [Module.Finite k (Bialgebra.CotangentSpace k (MonoidAlgebra k M))]
    (z : Module.Dual k (Bialgebra.CotangentSpace k (MonoidAlgebra k M))) :
    Derivation.dualCotangentMap π z ∈ Derivation.adjointWeightSpace π 1 := by
  have hz : z ∈ Derivation.adjointWeightSpace (BialgHom.id k (MonoidAlgebra k M)) 1 := by
    have h := Derivation.sup_iSup_adjointWeightSpace_eq_top (BialgHom.id k (MonoidAlgebra k M))
    simp only [Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm, Set.mem_empty_iff_false, iSup_false,
      iSup_bot, sup_bot_eq] at h
    exact h ▸ Submodule.mem_top
  exact BialgHom.dualCotangentMap_mem_adjointWeightSpace π (BialgHom.id k _) (1 : M) hz

end Subgroup

end Functoriality
