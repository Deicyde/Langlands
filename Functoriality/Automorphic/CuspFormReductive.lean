/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import Functoriality.Group.ParabolicReductive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# Cusp forms of a connected reductive group and maximal parabolic subgroups

Let `G` be a connected reductive group over a global function field `F`. An automorphic form is a cusp form if its
constant terms along all proper parabolic subgroups vanish. It is enough to test the maximal proper parabolic subgroups
(`isCuspForm_iff_forall_maximal_of_reductive`).

`Functoriality.Automorphic.CuspForm` has this criterion for general `G` with two hypotheses on parabolic subgroups. For
connected reductive `G` they are theorems, see `Functoriality.Group.ParabolicReductive`. The theorem is in a file of its
own, because its proof depends on the structure theory of reductive groups and the basic facts on cusp forms do not.
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {φ : Points G (Adele k F) → ℂ}

/-- **Cusp forms and maximal parabolic subgroups.** An automorphic form of a connected reductive group over a global
function field is a cusp form exactly when its constant terms along all maximal proper parabolic subgroups vanish. -/
theorem isCuspForm_iff_forall_maximal_of_reductive (hG : reductiveCommHopfAlgProperty F G) :
    IsCuspForm φ ↔ IsAutomorphicForm φ ∧ ∀ P : ParabolicSubgroup G, Maximal (· < ⊤) P → P.constantTerm φ = 0 :=
  have := hG.smooth
  have := hG.geometricallyConnected.connectedSpace
  isCuspForm_iff_forall_maximal (ParabolicSubgroup.isParabolicOver_ideal hG)
    fun P ↦ (ParabolicSubgroup.reductive_levi hG P).unipotentRadicalDefiningIdeal_eq_augmentation

end Functoriality
