/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import Functoriality.Local.PrincipalSeries
public import Functoriality.Statement
public import Functoriality.Weil.Decomposition
import Functoriality.Group.StandardSubgroup.Comparison
import Functoriality.Group.StandardSubgroup.Points
import Functoriality.Group.StandardSubgroup.TwistedForm
import Functoriality.Ramification

/-!
# The standard subgroup of a pinned form is hyperspecial if inertia acts trivially

Let `P` be a pinned form of a quasi-split group `H` over a global function field `F`: the split group `H₀` over the
field of constants `k` with an action of the Galois group of `F`.

* `PinnedForm.isHyperspecial_standardSubgroup_of_action_decompositionHom_eq_one`: let `v` be a place. If the inertia
  group of `F_v` acts trivially on `H₀`, for one embedding of the algebraic closure of `F` in the one of `F_v`, then the
  standard subgroup of `H(F_v)` is hyperspecial.
* `PinnedForm.isHyperspecial_standardSubgroup_of_action_eq_one`: the same with the inertia elements of the Weil group
  of `F`, as in the definition of `IsUnramifiedAt`.
* `PinnedForm.eventually_isHyperspecial_standardSubgroup`: so the standard subgroup is hyperspecial at all but finitely
  many places.

*Proof.* The Galois group of `F_v` acts on `H₀` through the Galois group of the constants `κ` of `F_v`, a finite field.
By Galois descent the twist of `H₀` by this action is a reductive group `B` over `κ`. Over `F_v` it is isomorphic to
`H`, and over the ring of integers `𝒪_v`, which contains `κ`, it gives a reductive model of `H`. The integral points of
the model are the elements of `H(F_v)` whose image in `H₀` has values that are integral over `𝒪_v`.

`PinnedForm.isHyperspecial_standardSubgroup` in `Functoriality/Group/QuasiSplit.lean` uses this. There inertia is only
assumed to act trivially on the based root datum of `H`.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}

/-- The restriction to `F` of an element of the inertia group of `F_v` comes from an inertia element of the Weil group
of `F`. -/
private theorem exists_isInertiaElement_toGalois_eq (i : PlaceEmbedding v)
    {g : Field.absoluteGaloisGroup v.Completion} (hg : g ∈ inertiaSubgroup v.Completion) :
    ∃ w : WeilGroup k F, IsInertiaElement v w ∧ WeilGroup.toGalois k F w = decompositionHom i g := by
  -- the restriction acts trivially on the constants, so it is an element of degree `0` of the Weil group
  have hc : constantAction k F (decompositionHom i g) = 1 := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext (i.injective ?_)
    obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v x
    refine (congrArg i (AlgEquiv.restrictNormal_commutes _ _ x)).trans ((apply_decompositionHom_smul i g x).trans ?_)
    exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hg (i x) r hr (by rw [← map_pow, hx])
  refine ⟨⟨(decompositionHom i g, 1), hc⟩, ⟨i, ClassFieldTheory.inertiaToWeil _ ⟨g, hg⟩,
    ClassFieldTheory.weilDegree_inertiaToWeil _, fun x ↦ ?_⟩, rfl⟩
  rw [ClassFieldTheory.weilToAbsolute_inertiaToWeil]
  exact apply_decompositionHom_smul i g x

namespace PinnedForm

variable (P : PinnedForm k H)

/-- If the inertia group of `F_v` acts trivially on the split group of a pinned form of `H`, then the standard subgroup
of `H(F_v)` is **hyperspecial**. The inertia group acts through an embedding `i` of the algebraic closure of `F` in the
one of `F_v`. It is enough to know the condition for one embedding. -/
theorem isHyperspecial_standardSubgroup_of_action_decompositionHom_eq_one (i : PlaceEmbedding v)
    (hi : ∀ g ∈ inertiaSubgroup v.Completion, P.action (decompositionHom i g) = 1) :
    IsHyperspecial H v (P.standardSubgroup v) := by
  -- the action of the Galois group of `F_v` factors through the Galois group of the constants
  obtain ⟨ρ, hρ, hρ'⟩ := exists_comp_localConstantAction_eq (P.action.comp (decompositionHom i).toMonoidHom)
    (P.isOpen_ker_action.preimage (map_continuous (decompositionHom i))) hi
  -- the twist of the split group over the constants
  obtain ⟨B, e, hB, he⟩ := exists_twistedForm (.of k P.split)
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.1 P.pinning.reductive) ρ hρ
  -- it is isomorphic to `H` over `F_v`
  obtain ⟨ψ, hψ⟩ := P.exists_bialgEquiv_localGroup i e fun g b ↦ by
    have := he (localConstantAction v g) b
    rwa [← MonoidHom.comp_apply, hρ'] at this
  exact P.isHyperspecial_standardSubgroup_of_bialgEquiv i hB e ψ hψ

/-- If the inertia groups at `v` act trivially on the split group of a pinned form of `H`, then the standard subgroup of
`H(F_v)` is **hyperspecial**. -/
theorem isHyperspecial_standardSubgroup_of_action_eq_one
    (hv : ∀ w : WeilGroup k F, IsInertiaElement v w → P.action (WeilGroup.toGalois k F w) = 1) :
    IsHyperspecial H v (P.standardSubgroup v) := by
  refine P.isHyperspecial_standardSubgroup_of_action_decompositionHom_eq_one IsAlgClosed.lift fun g hg ↦ ?_
  obtain ⟨w, hw, h⟩ := exists_isInertiaElement_toGalois_eq _ hg
  rw [← h, hv w hw]

/-- The standard subgroup of a pinned form is hyperspecial at all but finitely many places. -/
theorem eventually_isHyperspecial_standardSubgroup :
    ∀ᶠ v : Place k F in cofinite, IsHyperspecial H v (P.standardSubgroup v) := by
  -- a finite extension of `F` splits the action, and it is unramified at almost all places
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).1
    (P.isOpen_ker_action.mem_nhds (one_mem P.action.ker))
  filter_upwards [eventually_mem_fixingSubgroup (k := k) E] with v hv
  exact P.isHyperspecial_standardSubgroup_of_action_eq_one fun w hw ↦ hE (hv w hw)

end PinnedForm

end Functoriality
