/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.SpectralSequence
public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing

/-!
# Filtered complexes with induced graded pieces

Let `K` be a complex of representations of a group `Γ` with a finite decreasing filtration `F`. If the cohomology of the
graded pieces has the form that Theorem 24.14 requires, then the spectral sequence of the filtration is an example of
the spectral sequences with induced columns of `Functoriality.Lemmas.BoundedWidth.SpectralSequence`.

* `filteredCohomology F hF j` is the cohomology of `K` in degree `j` with the filtration that `F` induces, and
  `filteredCohomologyIso` identifies the object underlying it with `K.homology j`.
* `InducedSpectralSequence.ofFiltration`: suppose that the cohomology of `F 0 / F 1` contains the representations
  `τ n j`, and that the cohomology of all other graded pieces `F p / F (p + 1)` consists of induced entries. Then the
  spectral sequence of the filtration is an `InducedSpectralSequence` with the limit `filteredCohomology F hF`.
* `isSubquotientOf_homology_of_filtration`: the resulting statement about the cohomology of `K`, which does not mention
  spectral sequences.

An increasing filtration `F'` becomes a decreasing one by `F p = F' (-p)`. Then `F 0 / F 1` is `F' 0 / F' (-1)`, which
is `F' 0` if the steps with negative numbers are zero.

The spectral sequence, its first page and its convergence are taken from TauCeti. There the entry of the first page at
the position `(a, q)` is the cohomology in degree `a + q` of `F p / F (p + 1)` for `p = - q - 1`, and the filtration of
the cohomology in degree `j` is numbered such that the step with number `p` is the image of the cohomology of
`F (p - j - 1)`. This is the reason why `InducedSpectralSequence` has a separate field for the filtration index of the
entries. The numbers do not matter in the results.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open CategoryTheory Limits Function TauCeti

universe u v v' w

namespace Functoriality

variable {k : Type u} [Field k] {Γ : Type*} [Group Γ] {K : CochainComplex (Rep.{w} k Γ) ℤ}

/-- The cohomology in degree `j` of a complex `K` of representations with a decreasing filtration `F`, together with the
filtration by the images of the cohomology of the steps `F p`. This is TauCeti's filtered abutment. The step with
number `p` in it is the image of the cohomology of `F (p - j - 1)`. -/
noncomputable abbrev filteredCohomology (F : ℤ → Subobject K) (hF : Antitone F) (j : ℤ) :
    FilteredObject (Rep.{w} k Γ) ℤᵒᵖ :=
  (CochainComplex.spectralObject (CochainComplex.filtrationFunctor (F ∘ Neg.neg)
    (hF.comp fun _ _ h ↦ neg_le_neg h))).filteredAbutment j

/-- The object underlying `filteredCohomology F hF j` is the cohomology of the complex. -/
noncomputable def filteredCohomologyIso (F : ℤ → Subobject K) (hF : Antitone F) (j : ℤ) :
    (filteredCohomology F hF j).X ≅ K.homology j :=
  CochainComplex.filtrationAbutmentIso (F ∘ Neg.neg) (hF.comp fun _ _ h ↦ neg_le_neg h) j

/-- The entries of the first page of the spectral sequence of a decreasing filtration `F` are the cohomology of the
graded pieces: the entry at `(a, q)` belongs to `F p / F (p + 1)` for `p = - q - 1`. -/
private theorem nonempty_firstPage_iso (F : ℤ → Subobject K) (hF : Antitone F) (pq : ℤ × ℤ) (p j : ℤ)
    (hp : p = -pq.2 - 1) (hj : j = pq.1 + pq.2) :
    Nonempty (((CochainComplex.spectralSequence (CochainComplex.filtrationFunctor (F ∘ Neg.neg)
      (hF.comp fun _ _ h ↦ neg_le_neg h))).page 2).X pq ≅
        (cokernel (Subobject.ofLE (F (p + 1)) (F p) (hF (by lia)))).homology j) :=
  ⟨CochainComplex.spectralSequenceFirstPageXIsoCokernel _ pq (-(p + 1)) (-p) (by lia) (by lia) j hj ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso (CochainComplex.decreasingFiltrationGradedIso F hF p)⟩

/-- The entries of the first page of the spectral sequence of a filtration vanish where the filtration does not jump. -/
private theorem isZero_firstPage (F : ℤ → Subobject K) (hF : Antitone F) (pq : ℤ × ℤ)
    (h : F (-pq.2 - 1) = F (-pq.2)) :
    IsZero (((CochainComplex.spectralSequence (CochainComplex.filtrationFunctor (F ∘ Neg.neg)
      (hF.comp fun _ _ h ↦ neg_le_neg h))).page 2).X pq) :=
  CochainComplex.isZero_spectralSequence_page_X_of_eq _ _ 2 le_rfl pq <| by
    rw [comp_apply, comp_apply, neg_add', h]

/-- A representation that is isomorphic to `ρ` is a subquotient of `ρ`. -/
private theorem isSubquotientOf_of_iso {X Y : Rep.{w} k Γ} (e : X ≅ Y) : IsSubquotientOf X.ρ Y.ρ :=
  .of_injective (f := e.hom.hom) ((Rep.mono_iff_injective e.hom).1 inferInstance)

variable {τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))} {n : ℕ} {π : Γ →* Equiv.Perm (Fin n)}

/-- **The spectral sequence of a filtered complex.** Let `K` be a complex of representations of `Γ` with a finite
decreasing filtration `F`. Suppose that the cohomology of `F 0 / F 1` contains the inflations of the representations
`τ n j`, and that the cohomology of the other graded pieces `F p / F (p + 1)` is induced in the sense of
`IsInducedEntry`. Then the spectral sequence of the filtration, which converges to the cohomology of `K`, is a spectral
sequence with induced columns. -/
noncomputable def InducedSpectralSequence.ofFiltration (F : ℤ → Subobject K) (hF : Antitone F) {a b : ℤ} (ha : F a = ⊥)
    (hb : F b = ⊤)
    (hzero : ∀ j, IsSubquotientOf (W := τ n j) ((τ n j).ρ.comp π)
      ((cokernel (Subobject.ofLE (F (0 + 1)) (F 0) (hF (by lia)))).homology j).ρ)
    (hinduced : ∀ p ≠ 0, ∀ j, IsInducedEntry.{u, v, v'} τ π j
      ((cokernel (Subobject.ofLE (F (p + 1)) (F p) (hF (by lia)))).homology j).ρ) :
    InducedSpectralSequence.{w, u, v, v'} τ π (filteredCohomology F hF) where
  E := CochainComplex.spectralSequence (CochainComplex.filtrationFunctor (F ∘ Neg.neg)
    (hF.comp fun _ _ h ↦ neg_le_neg h))
  A := .cohomological 2
  col pq := -pq.2 - 1
  col_ne r hr pq pq' h := by
    have h1 := congrArg Prod.snd (show pq + (r, 1 - r) = pq' from h)
    rw [Prod.snd_add] at h1
    lia
  convergence := (Abelian.SpectralObject.strongConvergenceOfHasConvergenceBounds _ Set.univ fun j _ ↦
    ⟨-a, -b, CochainComplex.hasConvergenceBounds_spectralObject _ _ (by simpa using ha) (by simpa using hb)
      j⟩).toWeakConvergence
  bounded := by
    -- the steps up to `b` are the whole complex, the steps from `a` on are zero
    have h1 (p : ℤ) (hp : p ≤ b) : F p = ⊤ := top_le_iff.1 (hb.symm.le.trans (hF hp))
    have h2 (p : ℤ) (hp : a ≤ p) : F p = ⊥ := le_bot_iff.1 ((hF hp).trans ha.le)
    refine ⟨fun j ↦ b + j, fun j ↦ a + j + 1, fun pq h ↦ isZero_firstPage F hF pq ?_⟩
    simp only [BidegreeAssignment.cohomological_fil, BidegreeAssignment.cohomological_deg] at h
    rcases h with h | h
    · rw [h1 _ (by lia), h1 _ (by lia)]
    · rw [h2 _ (by lia), h2 _ (by lia)]
  zero j _ := by
    obtain ⟨e⟩ := nonempty_firstPage_iso F hF (j + 1, -1) 0 j (by simp) (by simp)
    exact ⟨(j + 1, -1), by simp, by simp, (hzero j).trans (isSubquotientOf_of_iso e.symm)⟩
  induced pq hpq := by
    obtain ⟨e⟩ := nonempty_firstPage_iso F hF pq (-pq.2 - 1) _ rfl rfl
    exact (hinduced _ hpq (pq.1 + pq.2)).of_isSubquotientOf (isSubquotientOf_of_iso e)

/-- **Survival of a Specht module of least degree in a filtered complex.** Let `K` be a complex of representations of
`Γ` with a finite decreasing filtration as in `InducedSpectralSequence.ofFiltration`. Let `μ` be a partition of `n`
whose Young symmetrizer is not zero on `τ n b`, and suppose that the Young symmetrizers of the partitions `ν` with at
most as many rows as `μ` and first row at most as long are zero on `τ m j` for `j < b`. Then the Specht module of `μ`,
inflated along a surjective homomorphism `π : Γ → S_n`, is a subquotient of the cohomology of `K` in degree `b`. -/
theorem isSubquotientOf_homology_of_filtration [CharZero k] (F : ℤ → Subobject K) (hF : Antitone F) {x y : ℤ}
    (hx : F x = ⊥) (hy : F y = ⊤)
    (hzero : ∀ j, IsSubquotientOf (W := τ n j) ((τ n j).ρ.comp π)
      ((cokernel (Subobject.ofLE (F (0 + 1)) (F 0) (hF (by lia)))).homology j).ρ)
    (hinduced : ∀ p ≠ 0, ∀ j, IsInducedEntry.{u, v, v'} τ π j
      ((cokernel (Subobject.ofLE (F (p + 1)) (F p) (hF (by lia)))).homology j).ρ) (hπ : Surjective π)
    {μ : n.Partition} {b : ℤ} (hμ : (τ n b).ρ.asAlgebraHom (μ.youngSymmetrizer k) ≠ 0)
    (hmin : ∀ (m : ℕ) (ν : m.Partition) (j : ℤ), ν.parts.card ≤ μ.parts.card →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 →
        (τ m j).ρ.asAlgebraHom (ν.youngSymmetrizer k) ≠ 0 → b ≤ j) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (K.homology b).ρ :=
  ((InducedSpectralSequence.ofFiltration F hF hx hy hzero hinduced).isSubquotientOf_limit hπ hμ hmin).trans
    (isSubquotientOf_of_iso (filteredCohomologyIso F hF b))

end Functoriality
