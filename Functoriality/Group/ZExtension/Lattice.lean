/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RepresentationTheory.IsPermutation
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.GroupTheory.Index.Map
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Comap
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Extensions of lattices by permutation lattices

A lattice is a finitely generated free abelian group. Let a group `Γ` act on lattices through finite quotients. A
*permutation lattice* is one that has a basis which `Γ` permutes (`Representation.IsPermutation`); for a Galois group
these are the character lattices, and equally the cocharacter lattices, of the induced tori.

* Every lattice is a quotient of a permutation lattice (`Functoriality.exists_isPermutation_surjective`), and, dually,
  a subgroup of a permutation lattice with torsion-free quotient (`Functoriality.exists_isPermutation_injective`).
* Let `Q` be a stable subgroup of a lattice `Y`. The quotient `Y ⧸ Q` can have torsion. But `Y` is a quotient `E → Y`
  of a lattice `E` such that the kernel is a permutation lattice, and such that `Q` lifts to `E` with torsion-free
  quotient (`Functoriality.exists_isPermutation_extension`). The action on `E` has the same kernel as the one on `Y`.

The last statement is the part of the construction of central extensions with simply connected derived group
(`Functoriality.IsRootZExtension`) that does not involve roots: there `Y` is the lattice of cocharacters and `Q` the
subgroup that the coroots generate.

The assumption that `Γ` acts through a finite quotient is `[ρ.ker.FiniteIndex]`. It holds for every action of a
profinite group with open kernel.

## Construction

Take a permutation lattice `P` with a surjection `f : P → Y`, let `N` be the preimage of `Q`, and embed `N` by `j` in a
permutation lattice `P'` with torsion-free quotient. Then `E` is the quotient of `Q × P × P'` by the image of `N` under
`n ↦ (-f n, n, j n)`, and `E → Y` maps the class of `(q, p, p')` to `q + f p`. The kernel is the image of `P'`, and the
quotient of `E` by `Q` is an extension of `P' ⧸ N` by `P`.
-/

@[expose] public section

open Module Representation

namespace Functoriality

universe u

variable {Γ : Type*} [Group Γ]

/-- A finitely generated abelian group on which a group acts through a finite quotient has a finite set of generators
that the group permutes. -/
private theorem exists_finite_span_eq_top {V : Type u} [AddCommGroup V] [Module.Finite ℤ V]
    (ρ : Representation ℤ Γ V) [ρ.ker.FiniteIndex] :
    ∃ T : Set V, T.Finite ∧ (∀ σ, ∀ v ∈ T, ρ σ v ∈ T) ∧ Submodule.span ℤ T = ⊤ := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := V)
  refine ⟨Set.image2 (fun f v ↦ f v) (Set.range ρ) S,
    (MonoidHom.finite_range_of_le_ker ρ le_rfl).image2 _ S.finite_toSet, ?_, ?_⟩
  · rintro σ _ ⟨_, ⟨τ, rfl⟩, v, hv, rfl⟩
    exact ⟨_, ⟨σ * τ, rfl⟩, v, hv, by simp⟩
  · exact top_unique (hS ▸ Submodule.span_mono fun v hv ↦ ⟨_, ⟨1, rfl⟩, v, hv, by simp⟩)

/-- **Every lattice is a quotient of a permutation lattice.** Elements of the group that act trivially on the given
lattice act trivially on the permutation lattice. The statement holds for every finitely generated abelian group `V`,
also if it has torsion. -/
theorem exists_isPermutation_surjective {V : Type u} [AddCommGroup V] [Module.Finite ℤ V]
    (ρ : Representation ℤ Γ V) [ρ.ker.FiniteIndex] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module.Finite ℤ P) (π : Representation ℤ Γ P) (f : π.IntertwiningMap ρ),
      π.IsPermutation ∧ ρ.ker ≤ π.ker ∧ Function.Surjective f := by
  obtain ⟨T, hT, hρT, hspan⟩ := exists_finite_span_eq_top ρ
  have := hT.to_subtype
  let a (σ : Γ) (t : T) : T := ⟨ρ σ t, hρT σ t t.2⟩
  let π : Representation ℤ Γ (T →₀ ℤ) :=
    { toFun σ := Finsupp.lmapDomain ℤ ℤ (a σ)
      map_one' := by
        ext t
        simp [a]
      map_mul' σ τ := by
        ext t
        simp [a] }
  refine ⟨T →₀ ℤ, inferInstance, inferInstance, π, ⟨Finsupp.linearCombination ℤ Subtype.val, fun σ ↦ ?_⟩, ?_, ?_, ?_⟩
  · ext t
    simp [π, a]
  · refine .of_basis Finsupp.basisSingleOne fun σ t ↦ ⟨a σ t, ?_⟩
    simp [π]
  · intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    ext t
    simp [π, a, hσ]
  · refine LinearMap.range_eq_top.1 ?_
    rw [Finsupp.range_linearCombination, Subtype.range_coe, hspan]

/-- The kernel of a representation lies in the kernel of the dual one. -/
private theorem ker_le_ker_dual {V : Type*} [AddCommGroup V] (ρ : Representation ℤ Γ V) :
    ρ.ker ≤ ρ.dual.ker := fun σ hσ ↦ by
  have hσ' : ρ σ⁻¹ = 1 := MonoidHom.mem_ker.1 (inv_mem hσ)
  exact MonoidHom.mem_ker.2 (LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
    simp [Module.Dual.transpose_apply, hσ'])

/-- **Every lattice is a subgroup of a permutation lattice with torsion-free quotient.** Elements of the group that act
trivially on the given lattice act trivially on the permutation lattice. This is
`Functoriality.exists_isPermutation_surjective` for the dual lattice, dualized. -/
theorem exists_isPermutation_injective {V : Type u} [AddCommGroup V] [Module.Finite ℤ V] [Module.Free ℤ V]
    (ρ : Representation ℤ Γ V) [ρ.ker.FiniteIndex] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module.Finite ℤ P) (π : Representation ℤ Γ P) (j : ρ.IntertwiningMap π),
      π.IsPermutation ∧ ρ.ker ≤ π.ker ∧ Function.Injective j ∧
        IsTorsionFree ℤ (P ⧸ LinearMap.range j.toLinearMap) := by
  have : ρ.dual.ker.FiniteIndex := Subgroup.finiteIndex_of_le (ker_le_ker_dual ρ)
  obtain ⟨P, _, _, π, g, hπ, hker, hg⟩ := exists_isPermutation_surjective ρ.dual
  have := hπ.free
  -- the dual of the surjection `g`, composed with the evaluation
  let j : ρ.IntertwiningMap π.dual := g.dualMap.comp (dualDualEquiv ρ).toIntertwiningMap
  have hj (v : V) (p : P) : j v p = g p v := by
    simp [j]
  have hrange : LinearMap.range j.toLinearMap = (LinearMap.ker g.toLinearMap).dualAnnihilator := by
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hg, ← g.toLinearMap_dualMap]
    exact LinearMap.range_comp_of_range_eq_top g.dualMap.toLinearMap (dualDualEquiv ρ).toLinearEquiv.range
  refine ⟨Dual ℤ P, inferInstance, inferInstance, π.dual, j, hπ.dual,
    (ker_le_ker_dual ρ).trans (hker.trans (ker_le_ker_dual π)), ?_, ?_⟩
  · refine (injective_iff_map_eq_zero j).2 fun v hv ↦ (forall_dual_apply_eq_zero_iff ℤ v).1 fun φ ↦ ?_
    obtain ⟨p, rfl⟩ := hg φ
    exact (hj v p).symm.trans (LinearMap.congr_fun hv p)
  · rw [hrange, Submodule.isTorsionFree_quotient_iff]
    intro c φ hc h
    rw [Submodule.mem_dualAnnihilator] at h ⊢
    exact fun p hp ↦ (mul_eq_zero.1 (h p hp)).resolve_left hc.ne_zero

/-- **Extensions by permutation lattices that make a subgroup saturated.** Let `Q` be a stable subgroup of a lattice
`Y`. There are a lattice `E` with an action of the group, an equivariant surjection `π : E → Y` whose kernel is a
permutation lattice, and an equivariant lift `s : Q → E` of the inclusion of `Q` such that `E ⧸ s(Q)` is torsion-free.
The same elements act trivially on `E` and on `Y`. -/
theorem exists_isPermutation_extension {Y : Type u} [AddCommGroup Y] [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (ρ : Representation ℤ Γ Y) [ρ.ker.FiniteIndex] (Q : Subrepresentation ρ) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module.Finite ℤ E) (_ : Module.Free ℤ E) (ρE : Representation ℤ Γ E)
      (π : ρE.IntertwiningMap ρ) (s : Q.toRepresentation.IntertwiningMap ρE),
      ρE.ker = ρ.ker ∧ Function.Surjective π ∧ (∀ q, π (s q) = q) ∧ π.ker.toRepresentation.IsPermutation ∧
        IsTorsionFree ℤ (E ⧸ LinearMap.range s.toLinearMap) := by
  -- a permutation lattice `P` with a surjection `f` onto `Y`, and the preimage `N` of `Q`
  obtain ⟨P, _, _, ρP, f, hP, hPker, hf⟩ := exists_isPermutation_surjective ρ
  have := hP.free
  let N : Subrepresentation ρP := Q.comap f
  have hNker : ρ.ker ≤ N.toRepresentation.ker := hPker.trans (N.subtype.ker_le_ker_of_injective N.subtype_injective)
  have : N.toRepresentation.ker.FiniteIndex := Subgroup.finiteIndex_of_le hNker
  -- an embedding `j` of `N` in a permutation lattice `P'` with torsion-free quotient
  obtain ⟨P', _, _, ρP', j, hP', hP'ker, hj, hjsat⟩ := exists_isPermutation_injective N.toRepresentation
  have := hP'.free
  rw [Submodule.isTorsionFree_quotient_iff] at hjsat
  -- the quotient of `Q × P × P'` by the image of `N` under `n ↦ (-f n, n, j n)`
  have hsub (n : N.toSubmodule) : N.subtype n = n := by
    rw [Subrepresentation.coe_subtype]
  let fN : N.toRepresentation.IntertwiningMap Q.toRepresentation :=
    (f.comp N.subtype).codRestrict Q fun n ↦ by
      simpa [hsub] using Subrepresentation.mem_comap.1 (show (n : P) ∈ Q.comap f from n.2)
  let k : N.toRepresentation.IntertwiningMap (Q.toRepresentation.prod (ρP.prod ρP')) :=
    (-fN).prod (N.subtype.prod j)
  have hk (n : N.toSubmodule) : k n = (-fN n, (n : P), j n) := by
    rw [← hsub]
    rfl
  have hfN (n : N.toSubmodule) : (fN n : Y) = f n :=
    (IntertwiningMap.codRestrict_apply_coe _ Q _ n).trans (congrArg f (hsub n))
  let mk : (Q.toRepresentation.prod (ρP.prod ρP')).IntertwiningMap k.range.quotient := k.range.mkQ
  have hmks : Function.Surjective mk := k.range.mkQ_surjective
  have hmkQ (x) : mk x = Submodule.Quotient.mk x := by
    rw [Subrepresentation.coe_mkQ, Submodule.mkQ_apply]
  have hmk (x) : mk x = 0 ↔ ∃ n, k n = x := by
    rw [hmkQ, Submodule.Quotient.mk_eq_zero, Subrepresentation.mem_toSubmodule, IntertwiningMap.mem_range]
  let π₀ : (Q.toRepresentation.prod (ρP.prod ρP')).IntertwiningMap ρ :=
    Q.subtype.comp (.fst ℤ _ _) + f.comp ((IntertwiningMap.fst ℤ _ _).comp (.snd ℤ _ _))
  have hπ₀ (q : Q.toSubmodule) (p : P) (p' : P') : π₀ (q, p, p') = q + f p := by
    simp [π₀]
  have hπk : k.range.toSubmodule ≤ LinearMap.ker π₀.toLinearMap := by
    rintro _ ⟨n, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    change π₀ (k n) = 0
    rw [hk, hπ₀]
    simp [hfN]
  let π : k.range.quotient.IntertwiningMap ρ := k.range.liftQ π₀ hπk
  have hπ (q : Q.toSubmodule) (p : P) (p' : P') : π (mk (q, p, p')) = q + f p := by
    rw [hmkQ, Subrepresentation.liftQ_mk, hπ₀]
  let s : Q.toRepresentation.IntertwiningMap k.range.quotient := mk.comp (.inl ℤ _ _)
  have hs (q) : s q = mk (q, 0, 0) := rfl
  -- a class with a multiple in the image of `Q` is in the image of `Q`
  have hsat (c : ℤ) (z) (hc : IsRegular c) (h : c • z ∈ LinearMap.range s.toLinearMap) :
      z ∈ LinearMap.range s.toLinearMap := by
    obtain ⟨⟨q, p, p'⟩, rfl⟩ := hmks z
    obtain ⟨q₀, hq₀⟩ := h
    obtain ⟨n, hn⟩ := (hmk (c • (q, p, p') - (q₀, 0, 0))).1 (by
      rw [map_sub, map_zsmul, ← hs, sub_eq_zero]
      exact hq₀.symm)
    simp only [hk, Prod.smul_mk, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq] at hn
    obtain ⟨-, hn₁, hn₂⟩ := hn
    obtain ⟨n', rfl⟩ := hjsat c p' hc ⟨n, hn₂⟩
    have hn' : n = c • n' := hj (hn₂.trans (map_zsmul j c n').symm)
    have hp : p = n' := hc.isSMulRegular (by simpa [hn'] using hn₁.symm)
    refine ⟨q + fN n', ?_⟩
    change s _ = _
    rw [hs, ← sub_eq_zero, ← map_sub, hmk]
    exact ⟨-n', by simp [hk, hp]⟩
  -- the lift `s` is injective, so the whole quotient is torsion-free
  have hπs (q) : π (s q) = q := by
    simp [hs, hπ]
  have hfree : IsTorsionFree ℤ (_ ⧸ k.range.toSubmodule) := .of_smul_eq_zero fun c z hz ↦ by
    refine or_iff_not_imp_left.2 fun hc ↦ ?_
    obtain ⟨q, rfl⟩ := hsat c z (isRegular_iff_ne_zero.2 hc) (hz ▸ zero_mem _)
    have h : c • (q : Y) = 0 := by
      rw [← hπs, ← map_zsmul]
      exact (congrArg π hz).trans (map_zero π)
    have hq : q = 0 := Subtype.ext ((smul_eq_zero.1 h).resolve_left hc)
    exact (congrArg s hq).trans (map_zero s)
  -- the kernel of `π` is the image of `P'`
  let i : ρP'.IntertwiningMap k.range.quotient := mk.comp ((IntertwiningMap.inr ℤ _ _).comp (.inr ℤ _ _))
  have hi (p') : i p' = mk (0, 0, p') := rfl
  have hinj : Function.Injective i := (injective_iff_map_eq_zero i).2 fun p' hp' ↦ by
    rw [hi, hmk] at hp'
    obtain ⟨n, hn⟩ := hp'
    rw [hk, Prod.mk.injEq, Prod.mk.injEq] at hn
    have hn0 : n = 0 := Subtype.ext hn.2.1
    rw [← hn.2.2, hn0, map_zero]
  have hrange : LinearMap.range i.toLinearMap = π.ker.toSubmodule := by
    refine le_antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨p', rfl⟩
      exact (hπ 0 0 p').trans (by simp)
    · obtain ⟨⟨q, p, p'⟩, rfl⟩ := hmks z
      have hqp : (q : Y) + f p = 0 := (hπ q p p').symm.trans hz
      have hp : p ∈ N := by
        rw [Subrepresentation.mem_comap, eq_neg_of_add_eq_zero_right hqp]
        exact Q.toSubmodule.neg_mem q.2
      have hfp : fN ⟨p, hp⟩ = -q := Subtype.ext ((hfN _).trans (eq_neg_of_add_eq_zero_right hqp))
      refine ⟨p' - j ⟨p, hp⟩, ?_⟩
      change i _ = _
      rw [hi, ← sub_eq_zero, ← map_sub, hmk]
      exact ⟨-⟨p, hp⟩, by simp [hk, hfp]⟩
  have hπ_surj : Function.Surjective π := fun y ↦ by
    obtain ⟨p, rfl⟩ := hf y
    exact ⟨mk (0, p, 0), by simp [hπ]⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, k.range.quotient, π, s,
    (π.ker_le_ker_of_surjective hπ_surj).antisymm (le_trans ?_ k.range.ker_le_ker_quotient), hπ_surj, hπs,
    hP'.of_equiv (i.equivOfRange hinj hrange), Submodule.isTorsionFree_quotient_iff.2 hsat⟩
  -- an element that acts trivially on `Y` acts trivially on `Q`, `P` and `P'`
  rw [ker_prod, ker_prod]
  exact le_inf (Q.subtype.ker_le_ker_of_injective Q.subtype_injective) (le_inf hPker (hNker.trans hP'ker))

end Functoriality
