/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.SupIndep
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Decomposition of admissible semisimple representations

Let `T` be a locally compact totally disconnected group. An admissible semisimple representation of `T` over the complex
numbers is a direct sum of irreducible representations. The number of summands may be infinite, but for every open
subgroup `K` only finitely many of them have a vector different from `0` that is fixed by `K`. In particular every
irreducible representation occurs with finite multiplicity.

This is stated for a subrepresentation `S` of a representation `ρ`: `IsIrreducibleDecomposition S W` says that `S` is
the direct sum of the irreducible subrepresentations `W i` of `ρ`, with the finiteness property for every open subgroup
`K`. The direct sum is expressed by the independence of the subspaces `W i` (`iSupIndep`) and by their sum.

* `exists_isIrreducibleDecomposition`: every admissible semisimple `S` has such a decomposition.
* `IsIrreducibleDecomposition.of_isAdmissible`: if `S` is admissible, then the finiteness property holds for every
  decomposition of `S` into irreducible subrepresentations.
* `IsIrreducibleDecomposition.finite_setOf_nonempty_equiv`: the multiplicities are finite.
* `IsIrreducibleDecomposition.exists_nonempty_equiv`: every irreducible representation that occurs in `S` is isomorphic
  to one of the `W i`. If it has a vector different from `0` that is fixed by `K`, then only finitely many of the `W i`
  are possible (`IsIrreducibleDecomposition.exists_finset_forall_nonempty_equiv`).
* `IsIrreducibleDecomposition.exists_finset_forall_mem_iSup`: all vectors of `S` that are fixed by `K` lie in the sum of
  finitely many of the `W i`.
-/

@[expose] public section

open Representation TauCeti

namespace Functoriality

universe u

variable {T : Type*} {V : Type u} {ι : Type*} [Group T] [TopologicalSpace T] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ T V} {S : Subrepresentation ρ} {W : ι → Subrepresentation ρ}

/-- The subrepresentation `S` of `ρ` is the **direct sum of the irreducible subrepresentations** `W i`, and for every
open subgroup `K` only finitely many of the `W i` have a vector different from `0` that is fixed by `K`. The second
property follows from the first one if `S` is admissible (`IsIrreducibleDecomposition.of_isAdmissible`). -/
structure IsIrreducibleDecomposition (S : Subrepresentation ρ) (W : ι → Subrepresentation ρ) : Prop where
  /-- The summands are irreducible. -/
  isIrreducible (i : ι) : (W i).toRepresentation.IsIrreducible
  /-- The sum of the summands is direct. -/
  independent : iSupIndep fun i ↦ (W i).toSubmodule
  /-- The sum of the summands is `S`. -/
  iSup_eq : ⨆ i, (W i).toSubmodule = S.toSubmodule
  /-- For every open subgroup only finitely many summands have a fixed vector different from `0`. -/
  finite_setOf_exists_fixed (K : OpenSubgroup T) : {i | ∃ v ∈ W i, v ≠ 0 ∧ ∀ u ∈ K, ρ u v = v}.Finite

namespace IsIrreducibleDecomposition

/-- **The finiteness property is automatic for admissible representations**: if an admissible `S` is the direct sum of
irreducible subrepresentations `W i`, then for every open subgroup `K` only finitely many of the `W i` have a vector
different from `0` that is fixed by `K`. -/
theorem of_isAdmissible [IsTopologicalGroup T] [LocallyCompactSpace T] [TotallyDisconnectedSpace T]
    (h : S.toRepresentation.IsAdmissible) (hW : ∀ i, (W i).toRepresentation.IsIrreducible)
    (hind : iSupIndep fun i ↦ (W i).toSubmodule) (hsup : ⨆ i, (W i).toSubmodule = S.toSubmodule) :
    IsIrreducibleDecomposition S W := by
  refine ⟨hW, hind, hsup, fun K ↦ ?_⟩
  -- the vectors of `S` that are fixed by a compact open subgroup `U` of `K` form a space `I` of finite dimension
  obtain ⟨U, hU, hUK⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := T)).mem_iff.1 K.mem_nhds_one
  have := IsAdmissible.finite_invariants (ρ := S.toRepresentation) U hU
  let I : Submodule ℂ V := S.toSubmodule ⊓ invariants (ρ.comp U.toSubgroup.subtype)
  have : FiniteDimensional ℂ I := Module.Finite.equiv (S.infInvariantsEquiv _).symm
  -- because the sum is direct, only finitely many of the summands have a vector different from `0` in `I`
  refine (Submodule.finite_ne_bot_of_iSupIndep (hind.comap_subtype (S := I))).subset ?_
  rintro i ⟨v, hv, hv0, hvK⟩ h0
  have hvI : v ∈ I := ⟨hsup.le (Submodule.mem_iSup_of_mem i hv), fun u ↦ hvK u (hUK u.2)⟩
  exact hv0 (congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h0 ⟨v, hvI⟩ hv))

/-- The summands are contained in the sum. -/
theorem le (h : IsIrreducibleDecomposition S W) (i : ι) : W i ≤ S :=
  Subrepresentation.toSubmodule_le_toSubmodule.1 (h.iSup_eq ▸ le_iSup (fun i ↦ (W i).toSubmodule) i)

omit [TopologicalSpace T] in
/-- If `π` is isomorphic to `P` and has a vector different from `0` that is fixed by `K`, then so has `P`. -/
private theorem exists_fixed_of_equiv {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ T V'}
    {P : Subrepresentation ρ} (e : π.Equiv P.toRepresentation) {K : Set T} {v : V'} (hv : v ≠ 0)
    (hvK : ∀ u ∈ K, π u v = v) : ∃ w ∈ P, w ≠ 0 ∧ ∀ u ∈ K, ρ u w = w := by
  refine ⟨e v, (e v).2, fun h0 ↦ hv (e.injective ((Subtype.ext h0).trans (map_zero e).symm)), fun u hu ↦ ?_⟩
  have h := e.toIntertwiningMap.isIntertwining _ _ u v
  rw [hvK u hu] at h
  exact congrArg Subtype.val h.symm

/-- **The multiplicities are finite**: only finitely many summands are isomorphic to a given irreducible smooth
representation `π`. -/
theorem finite_setOf_nonempty_equiv (h : IsIrreducibleDecomposition S W) {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ T V'} (hπ : π.IsIrreducible) (hπ' : π.IsSmooth) :
    {i | Nonempty (π.Equiv (W i).toRepresentation)}.Finite := by
  -- a vector `v ≠ 0` is fixed by an open subgroup, and so are its images in the summands that are isomorphic to `π`
  have := hπ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V')
  exact (h.finite_setOf_exists_fixed ⟨π.stabilizer v, IsSmooth.isOpen_stabilizer v⟩).subset fun i ⟨e⟩ ↦
    exists_fixed_of_equiv e hv fun u hu ↦ mem_stabilizer.1 hu

/-- All vectors of `S` that are fixed by the open subgroup `K` lie in the sum of finitely many summands. -/
theorem exists_finset_forall_mem_iSup (h : IsIrreducibleDecomposition S W) (K : OpenSubgroup T) :
    ∃ s : Finset ι, ∀ v ∈ S, (∀ u ∈ K, ρ u v = v) → v ∈ ⨆ i ∈ s, (W i).toSubmodule := by
  refine ⟨(h.finite_setOf_exists_fixed K).toFinset, fun v hv hvK ↦ ?_⟩
  rw [← Subrepresentation.mem_toSubmodule, ← h.iSup_eq] at hv
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  -- the components of a vector that is fixed by `K` are fixed by `K`, because the sum is direct
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem ?_ (hf i)
  refine (Set.Finite.mem_toFinset _).2 ⟨f i, hf i, Finsupp.mem_support_iff.1 hi, fun u hu ↦ ?_⟩
  refine (iSupIndep_iff_finsetSum_eq_imp_eq _).1 h.independent f.support (fun j ↦ ρ u (f j)) f
    (fun j _ ↦ ⟨(W j).apply_mem_toSubmodule u (hf j), hf j⟩) ?_ i hi
  simpa [Finsupp.sum] using hvK u hu

/-- **Every irreducible representation that occurs in `S` is isomorphic to one of the summands.** That `π` occurs in `S`
means that there is an intertwining map from `π` to `S` that is not `0`. -/
theorem exists_nonempty_equiv (h : IsIrreducibleDecomposition S W) {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ T V'} (hπ : π.IsIrreducible) {f : π.IntertwiningMap ρ} (hf : f ≠ 0) (hfS : ∀ v, f v ∈ S) :
    ∃ i, Nonempty (π.Equiv (W i).toRepresentation) := by
  let e : π.Equiv f.range.toRepresentation :=
    f.equivOfRange ((IsIrreducible.injective_or_eq_zero f).resolve_right hf) rfl
  -- irreducible subrepresentations are simple submodules of a module over the group algebra
  have hs {P : Subrepresentation ρ} (hP : P.toRepresentation.IsIrreducible) :
      IsSimpleModule (MonoidAlgebra ℂ T) P.asSubmodule :=
    have := (irreducible_iff_isSimpleModule_asModule P.toRepresentation).1 hP
    .congr P.asModuleEquivAsSubmodule.symm
  have := hs (e.isIrreducible hπ)
  have (m : Set.range fun i ↦ (W i).asSubmodule) : IsSimpleModule (MonoidAlgebra ℂ T) m := by
    obtain ⟨_, i, rfl⟩ := m
    exact hs (h.isIrreducible i)
  -- the image of `f` is contained in the sum of the `W i`, so it is isomorphic to one of them
  obtain ⟨_, ⟨i, rfl⟩, ⟨g⟩⟩ := f.range.asSubmodule.linearEquiv_of_le_sSup (Set.range fun i ↦ (W i).asSubmodule) <| by
    rintro _ ⟨v, rfl⟩
    have hv := hfS v
    rw [← Subrepresentation.mem_toSubmodule, ← h.iSup_eq] at hv
    exact Subrepresentation.mem_iSup_asSubmodule_iff.2 hv
  exact ⟨i, ⟨e.trans (TauCeti.Representation.equivOfAsModuleLinearEquiv
    (f.range.asModuleEquivAsSubmodule.trans (g.trans (W i).asModuleEquivAsSubmodule.symm)))⟩⟩

/-- **Only finitely many irreducible representations with a fixed vector occur in `S`**: for every open subgroup `K`
there is a finite set of summands such that every irreducible representation that occurs in `S` and has a vector
different from `0` that is fixed by `K` is isomorphic to one of them. -/
theorem exists_finset_forall_nonempty_equiv (h : IsIrreducibleDecomposition S W) (K : OpenSubgroup T) :
    ∃ s : Finset ι, ∀ (V' : Type*) [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ T V'), π.IsIrreducible →
      (∃ v ≠ 0, ∀ u ∈ K, π u v = v) → ∀ f : π.IntertwiningMap ρ, f ≠ 0 → (∀ v, f v ∈ S) →
        ∃ i ∈ s, Nonempty (π.Equiv (W i).toRepresentation) := by
  refine ⟨(h.finite_setOf_exists_fixed K).toFinset, fun V' _ _ π hπ ⟨v, hv, hvK⟩ f hf hfS ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h.exists_nonempty_equiv hπ hf hfS
  exact ⟨i, (Set.Finite.mem_toFinset _).2 (exists_fixed_of_equiv e hv hvK), ⟨e⟩⟩

end IsIrreducibleDecomposition

omit [TopologicalSpace T] in
/-- A semisimple representation is the direct sum of a family of minimal subrepresentations. -/
private theorem exists_isAtom_iSupIndep_iSup_eq_top (hρ : ρ.IsSemisimpleRepresentation) :
    ∃ (ι : Type u) (P : ι → Subrepresentation ρ), (∀ i, IsAtom (P i)) ∧ (iSupIndep fun i ↦ (P i).toSubmodule) ∧
      ⨆ i, (P i).toSubmodule = ⊤ := by
  -- this is the decomposition of a semisimple module over the group algebra
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 hρ
  obtain ⟨s, hind, hsup, hs⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ T) ρ.asModule
  let P (m : s) : Subrepresentation ρ := Subrepresentation.subrepresentationSubmoduleOrderIso.symm m
  have hP : ⨆ m, (P m).asSubmodule = ⊤ := (sSup_eq_iSup' s).symm.trans hsup
  refine ⟨s, P, fun m ↦ Subrepresentation.isSimpleModule_asSubmodule_iff.1 (hs m m.2),
    (Submodule.iSupIndep_restrictScalars_iff (X := ρ.asModule) ℂ).2 ((sSupIndep_iff s).1 hind),
    Submodule.eq_top_iff'.2 fun v ↦ ?_⟩
  rw [← Subrepresentation.mem_iSup_asSubmodule_iff, hP]
  exact Submodule.mem_top

/-- **Admissible semisimple representations are direct sums of irreducible representations**, and for every open
subgroup only finitely many summands have a fixed vector different from `0`. -/
theorem exists_isIrreducibleDecomposition [IsTopologicalGroup T] [LocallyCompactSpace T] [TotallyDisconnectedSpace T]
    (h : S.toRepresentation.IsAdmissible) (hS : S.toRepresentation.IsSemisimpleRepresentation) :
    ∃ (ι : Type u) (W : ι → Subrepresentation ρ), IsIrreducibleDecomposition S W := by
  obtain ⟨ι, P, hP, hind, hsup⟩ := exists_isAtom_iSupIndep_iSup_eq_top hS
  -- the summands `P i` of `S` as subrepresentations of `ρ`
  let f (i : ι) := S.subtype.comp (P i).subtype
  have hf (i : ι) : Function.Injective (f i) := S.subtype_injective.comp (P i).subtype_injective
  have hW (i : ι) : (f i).range.toSubmodule = (P i).toSubmodule.map S.toSubmodule.subtype := by
    ext v
    simp [f, IntertwiningMap.range_toSubmodule]
  have hind' : iSupIndep fun i ↦ (f i).range.toSubmodule := by
    simp only [hW]
    exact LinearMap.iSupIndep_map _ S.toSubmodule.injective_subtype hind
  refine ⟨ι, fun i ↦ (f i).range, .of_isAdmissible h (fun i ↦ ?_) hind' ?_⟩
  · exact ((f i).equivOfRange (hf i) (IntertwiningMap.range_toSubmodule _ _ _).symm).isIrreducible
      (isIrreducible_toRepresentation_of_isAtom (hP i))
  · simp only [hW]
    rw [← Submodule.map_iSup, hsup, Submodule.map_subtype_top]

end Functoriality
