/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.InducedModules
public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic
import TauCeti.Algebra.Homology.SpectralSequence.Bounded
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Irreducible subquotients in spectral sequences

This file proves that certain irreducible representations on the first page of a spectral sequence of representations
survive to the limit. It is the part of the proof of Theorem 24.14 that is about spectral sequences.

## A general criterion

* `withoutSubquotient σ` is the class of the representations that do not have `σ` as a subquotient. For an irreducible
  representation `σ` it is a Serre class.
* `isSubquotientOf_limit`: let the irreducible representation `σ` be a subquotient of an entry of the first page, but
  not of the entries of the first page that some differential of some page connects with it. Then `σ` is a subquotient
  of the limit. No condition on the later pages is needed, because their entries are subquotients of the entries of the
  first page, and the representations may have infinite dimension.
* `isSubquotientOf_of_decreasingFiltration` and `isSubquotientOf_of_increasingFiltration` are the same statement for a
  finite filtration that is given by long exact sequences. They do not mention spectral sequences.

## Columns that are induced from smaller symmetric groups

Let `π : Γ → S_n` be a surjective homomorphism, and let `τ m j` be a representation of the symmetric group `S_m` for all
numbers `m` and all degrees `j`. In the application, `τ m j` is the part of degree `j` of the value of a functor on
`V^{⊗ m}`.

* `IsInducedEntry τ π j X` says that the representation `X` of `Γ` is a subquotient of a finite direct sum of
  representations of `S_n` that are induced from representations `τ m (j - h) ⊠ W` of block subgroups `S_m × S_a`, with
  shifts `h ≥ 2`. Subquotients and finite direct sums of such representations have the same property
  (`IsInducedEntry.of_isSubquotientOf`, `IsInducedEntry.directSum`).
* `InducedSpectralSequence τ π H` is the type of the spectral sequences of representations of `Γ` with the limit `H`
  whose entries of filtration index zero contain the representations `τ n j` and whose other entries are of this form.
* `InducedSpectralSequence.isSubquotientOf_limit`: let `μ` be a partition of `n` whose Specht module occurs in `τ n b`.
  Suppose that the Specht modules of the partitions with at most as many rows and with first row at most as long as `μ`
  do not occur in degrees less than `b`. Then the Specht module of `μ` occurs in the limit. Indeed, by Frobenius
  reciprocity it occurs in the other columns only if one of these partitions occurs in `τ m (j - h)`, so only in total
  degrees `j ≥ b + 2`. The differentials change the total degree by one.
* `isSubquotientOf_of_decreasingFiltration_of_isInducedEntry` and
  `isSubquotientOf_of_increasingFiltration_of_isInducedEntry` are the variants for long exact sequences.

## The form of the conditions

The spectral sequences are those of Mathlib. A `TauCeti.BidegreeAssignment` records the total degree of an entry and the
position of the corresponding step of the filtration of the limit, and `CategoryTheory.SpectralSequence.WeakConvergence`
says that the entries of the last page are the graded pieces of this filtration. The conditions are as weak as the proof
allows, so that they are easy to verify:
* the pages can have any shape, if every differential goes from an entry of some total degree `j` to an entry of total
  degree `j + 1` with a different filtration index;
* the first page can have any number, if in every total degree the entries are zero outside of a finite range;
* nothing is assumed about the pages after the first one;
* the entries of filtration index zero need only contain `τ n j` as a subquotient;
* the group `Γ` can act on the limit in any way: the entries of the first page are inflated from `S_n`, but the limit
  need not be;
* the representations `W` can have infinite dimension, the shifts `h` can depend on the summand, and the second block
  can be empty.

The file `Functoriality.Lemmas.BoundedWidth.FilteredComplexes` shows that the spectral sequence of a complex with a
finite filtration is an example, if the cohomology of the graded pieces has the required form.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open CategoryTheory Limits Function TauCeti

universe w

namespace Functoriality

section SerreClass

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] (σ : Representation k G W)

/-- The representations that do not have `σ` as a subquotient. -/
def withoutSubquotient : ObjectProperty (Rep.{w} k G) := fun X ↦ ¬ IsSubquotientOf σ X.ρ

/-- If `σ` is irreducible, the representations without the subquotient `σ` form a Serre class: they are closed under
subobjects, quotients and extensions. -/
instance [σ.IsIrreducible] : (withoutSubquotient.{w} σ).IsSerreClass where
  exists_zero := by
    exact ⟨Rep.of (Representation.trivial k G PUnit), (Rep.isZero_iff _).2 inferInstance,
      not_isSubquotientOf_of_subsingleton (V := PUnit)⟩
  prop_of_mono f _ h h' := h (h'.trans (.of_injective (f := f.hom) ((Rep.mono_iff_injective f).1 inferInstance)))
  prop_of_epi f _ h h' := h (h'.trans (.of_surjective (f := f.hom) ((Rep.epi_iff_surjective f).1 inferInstance)))
  prop_X₂_of_shortExact {S} hS h₁ h₃ h' :=
    (h'.of_exact (f := S.f.hom) (g := S.g.hom)
      fun x hx ↦ ((Rep.exact_iff_function_exact S).1 hS.exact x).1 hx).elim h₁ h₃

end SerreClass

section SpectralSequence

variable {k Γ W κ : Type*} [Field k] [Group Γ] [AddCommGroup W] [Module k W] {σ : Representation k Γ W}
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {E : SpectralSequence (Rep.{w} k Γ) c r₀} {A : TauCeti.BidegreeAssignment c r₀}
  {I : Set ℤ} {H : ℤ → FilteredObject (Rep.{w} k Γ) ℤᵒᵖ}

/-- **Survival of an irreducible subquotient.** Let `E` be a spectral sequence of representations whose first page has
only finitely many nonzero entries in every total degree. Let `σ` be an irreducible subquotient of the entry at `pq` of
the first page. Suppose that `σ` is not a subquotient of the entries of the first page at the positions that some
differential of some page connects with `pq`. Then `σ` is a subquotient of the limit in the total degree of `pq`. -/
theorem isSubquotientOf_limit [σ.IsIrreducible] (V : E.WeakConvergence A I H) {α β : ℤ → ℤ}
    (hα : ∀ pq, A.fil pq ≤ α (A.deg pq) → IsZero ((E.page r₀).X pq))
    (hβ : ∀ pq, β (A.deg pq) ≤ A.fil pq → IsZero ((E.page r₀).X pq)) {pq : κ} (hI : A.deg pq ∈ I)
    (h : IsSubquotientOf σ ((E.page r₀).X pq).ρ)
    (h' : ∀ r ≥ r₀, ∀ pq', (c r).Rel pq pq' ∨ (c r).Rel pq' pq → ¬ IsSubquotientOf σ ((E.page r₀).X pq').ρ) :
    IsSubquotientOf σ (H (A.deg pq)).X.ρ := by
  by_contra hH
  -- the graded piece of the limit does not contain `σ` either
  have h1 : withoutSubquotient σ ((FilteredObject.gr (A.fil pq)).obj (H (A.deg pq))) := by
    have h0 := (withoutSubquotient σ).prop_of_mono ((H (A.deg pq)).stepι (Opposite.op (A.fil pq))) hH
    exact @ObjectProperty.prop_of_epi _ _ (withoutSubquotient σ) _ _ _ _
      ((H (A.deg pq)).shortExact_grShortComplex (A.fil pq)).epi_g h0
  -- it is the entry at `pq` of a late page
  obtain ⟨r, hr, hs⟩ : ∃ (r : ℤ) (hr : r₀ ≤ r), E.StabilisesAt pq r hr :=
    ⟨max r₀ (max (β (A.deg pq + 1) - A.fil pq + A.e) (A.fil pq - α (A.deg pq - 1) + A.e)), le_max_left _ _,
      E.stabilisesAt_of_bounded A α β hα hβ pq _ _ ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))⟩
  have h2 : withoutSubquotient σ ((E.page r hr).X pq) :=
    (withoutSubquotient σ).prop_of_iso (V.grIsoPageXOfStabilisesAt pq hI r hr hs) h1
  -- the differentials that touch this entry do not change the multiplicity of `σ`
  exact (E.prop_page_X_iff_of_forall (withoutSubquotient σ) le_rfl r hr fun s hs _ pq' ↦ h' s hs pq').1 h2 h

end SpectralSequence

section Filtration

variable {k Γ W : Type*} [Field k] [Monoid Γ] [AddCommGroup W] [Module k W] {σ : Representation k Γ W}

/-- **Survival of an irreducible subquotient in a decreasing filtration.** This is a variant of `isSubquotientOf_limit`
for a finite decreasing filtration that is given by long exact sequences
`⋯ → F (p + 1) j → F p j → G p j → F (p + 1) (j + 1) → ⋯` of representations, for example the cohomology of the steps
`F p` of a filtered complex and of its graded pieces `G p`. If an irreducible representation is a subquotient of
`G 0 b`, but not of `G p (b + 1)` for `p > 0`, then it is a subquotient of `F 0 b`. -/
theorem isSubquotientOf_of_decreasingFiltration [σ.IsIrreducible] {F G : ℕ → ℤ → Type*} [∀ p j, AddCommGroup (F p j)]
    [∀ p j, Module k (F p j)] [∀ p j, AddCommGroup (G p j)] [∀ p j, Module k (G p j)]
    {φ : ∀ p j, Representation k Γ (F p j)} {γ : ∀ p j, Representation k Γ (G p j)}
    {i : ∀ p j, (φ (p + 1) j).IntertwiningMap (φ p j)} {q : ∀ p j, (φ p j).IntertwiningMap (γ p j)}
    {δ : ∀ p j, (γ p j).IntertwiningMap (φ (p + 1) (j + 1))} (hF : ∀ p j x, q p j x = 0 → ∃ y, i p j y = x)
    (hG : ∀ p j x, δ p j x = 0 → ∃ y, q p j y = x) {b : ℤ} {N : ℕ} (hN : Subsingleton (F (N + 1) (b + 1)))
    (h : IsSubquotientOf σ (γ 0 b)) (h' : ∀ p > 0, ¬ IsSubquotientOf σ (γ p (b + 1))) :
    IsSubquotientOf σ (φ 0 b) := by
  -- by descending induction, `σ` is not a subquotient of `F p (b + 1)` for `p > 0`
  have key : ¬ IsSubquotientOf σ (φ 1 (b + 1)) :=
    Nat.decreasingInduction (motive := fun p _ ↦ ¬ IsSubquotientOf σ (φ (p + 1) (b + 1)))
      (fun p _ ih h ↦ (h.of_exact (hF (p + 1) (b + 1))).elim ih (h' _ p.succ_pos))
      not_isSubquotientOf_of_subsingleton (Nat.zero_le N)
  exact (h.of_exact (hG 0 b)).resolve_right key

/-- **Survival of an irreducible subquotient in an increasing filtration.** This is a variant of `isSubquotientOf_limit`
for a finite increasing filtration with the steps `0, …, N` that is given by long exact sequences. Only two degrees
matter: `F p` stands for the cohomology of the step `p` in degree `b`, and `G p` for the cohomology of the quotient of
the step `p + 1` by the step `p` in degree `b - 1`. The long exact sequences contain the exact sequences
`G p → F p → F (p + 1)`. If an irreducible representation is a subquotient of `F 0`, but not of `G p` for `p < N`, then
it is a subquotient of `F N`. -/
theorem isSubquotientOf_of_increasingFiltration [σ.IsIrreducible] {F G : ℕ → Type*} [∀ p, AddCommGroup (F p)]
    [∀ p, Module k (F p)] [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {φ : ∀ p, Representation k Γ (F p)}
    {γ : ∀ p, Representation k Γ (G p)} {δ : ∀ p, (γ p).IntertwiningMap (φ p)}
    {i : ∀ p, (φ p).IntertwiningMap (φ (p + 1))} {N : ℕ} (hF : ∀ p < N, ∀ x, i p x = 0 → ∃ y, δ p y = x)
    (h : IsSubquotientOf σ (φ 0)) (h' : ∀ p < N, ¬ IsSubquotientOf σ (γ p)) : IsSubquotientOf σ (φ N) := by
  induction N with
  | zero => exact h
  | succ N ih =>
    have hN := ih (fun p hp ↦ hF p (by omega)) fun p hp ↦ h' p (by omega)
    exact (hN.of_exact (hF N N.lt_succ_self)).resolve_left (h' N N.lt_succ_self)

end Filtration

/-! ### Spectral sequences whose columns are induced from smaller symmetric groups -/

section Induced

universe u v v'

/-- A representation of `S_a` together with the data that are needed to form an induced representation of `S_n` from it
and from a representation of `S_m`: a decomposition `e` of `{0, …, n - 1}` into two blocks with `m` and `a` elements,
and an integer `h ≥ 2`, the shift of the degree. See `InducedTerm.rep`. -/
structure InducedTerm (k : Type u) [Field k] (n : ℕ) where
  /-- The number of elements of the first block. -/
  m : ℕ
  /-- The number of elements of the second block. -/
  a : ℕ
  /-- The decomposition into two blocks. -/
  e : Fin m ⊕ Fin a ≃ Fin n
  /-- The shift of the degree. -/
  h : ℤ
  /-- The shift is at least two. -/
  two_le_h : 2 ≤ h
  /-- The representation of the symmetric group of the second block. -/
  W : Rep.{v'} k (Equiv.Perm (Fin a))

/-- Let `τ m j` be a representation of `S_m` for all `m` and `j`; one thinks of `j` as the degree. The part of degree
`j` of the term that belongs to `t : InducedTerm k n` is the representation of `S_n` that is induced from the
representation `τ m (j - h) ⊠ W` of `S_m × S_a`. -/
noncomputable def InducedTerm.rep {k : Type u} [Field k] {n : ℕ} (t : InducedTerm.{u, v'} k n)
    (τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))) (j : ℤ) :
    Representation k (Equiv.Perm (Fin n))
      (Representation.IndV (blockPermHom t.e) ((τ t.m (j - t.h)).ρ.externalTensor t.W.ρ)) :=
  Representation.ind (blockPermHom t.e) ((τ t.m (j - t.h)).ρ.externalTensor t.W.ρ)

/-- Let `τ m j` be a representation of `S_m` for all `m` and `j`, and let `π : Γ → S_n` be a homomorphism. The condition
`IsInducedEntry τ π j X` says that the representation `X` of `Γ` is a subquotient of the inflation along `π` of a finite
direct sum of representations of `S_n` that are induced from representations `τ m (j - h) ⊠ W` of block subgroups
`S_m × S_a` of `S_n`. The shifts `h ≥ 2`, the blocks and the representations `W` may depend on the summand.

To prove the condition, one can use that it holds for the inflation of each of these induced representations
(`InducedTerm.isInducedEntry`), and that it is inherited by subquotients and by finite direct sums
(`IsInducedEntry.of_isSubquotientOf`, `IsInducedEntry.directSum`). -/
def IsInducedEntry {k : Type u} [Field k] {Γ : Type*} [Group Γ]
    (τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))) {n : ℕ} (π : Γ →* Equiv.Perm (Fin n)) (j : ℤ)
    {X : Type*} [AddCommGroup X] [Module k X] (ρ : Representation k Γ X) : Prop :=
  ∃ (N : ℕ) (t : Fin N → InducedTerm.{u, v'} k n),
    IsSubquotientOf ρ ((Representation.directSum fun i ↦ (t i).rep τ j).comp π)

section IsInducedEntry

variable {k : Type u} [Field k] {Γ : Type*} [Group Γ] {τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))} {n : ℕ}
  {π : Γ →* Equiv.Perm (Fin n)} {j : ℤ}

/-- To prove `IsInducedEntry` one can use a direct sum over any finite type of indices. -/
theorem IsInducedEntry.of_finite {X : Type*} [AddCommGroup X] [Module k X] {ρ : Representation k Γ X} {ι : Type*}
    [Finite ι] (t : ι → InducedTerm.{u, v'} k n)
    (h : IsSubquotientOf ρ ((Representation.directSum fun i ↦ (t i).rep τ j).comp π)) :
    IsInducedEntry.{u, v, v'} τ π j ρ := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨N, t ∘ e.symm, h.trans ((isSubquotientOf_directSum_of_surjective e.symm.surjective _).comp π)⟩

variable (τ π j) in
/-- The inflation of a single induced representation satisfies the condition `IsInducedEntry`. -/
theorem InducedTerm.isInducedEntry (t : InducedTerm.{u, v'} k n) :
    IsInducedEntry.{u, v, v'} τ π j ((t.rep τ j).comp π) :=
  .of_finite (fun _ : Unit ↦ t) <| .comp (.of_injective
    (Representation.IntertwiningMap.lof_injective (fun _ : Unit ↦ t.rep τ j) ())) π

/-- A subquotient of an induced entry is an induced entry. -/
theorem IsInducedEntry.of_isSubquotientOf {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {ρ : Representation k Γ X} {σ : Representation k Γ Y} (h : IsInducedEntry.{u, v, v'} τ π j ρ)
    (h' : IsSubquotientOf σ ρ) : IsInducedEntry.{u, v, v'} τ π j σ := by
  obtain ⟨N, t, ht⟩ := h
  exact ⟨N, t, h'.trans ht⟩

/-- The zero representation is an induced entry. -/
theorem IsInducedEntry.of_subsingleton {X : Type*} [AddCommGroup X] [Module k X] [Subsingleton X]
    {ρ : Representation k Γ X} : IsInducedEntry.{u, v, v'} τ π j ρ :=
  ⟨0, Fin.elim0, .of_subsingleton⟩

/-- A finite direct sum of induced entries is an induced entry. -/
theorem IsInducedEntry.directSum {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, Module k (X i)] {ρ : ∀ i, Representation k Γ (X i)} (h : ∀ i, IsInducedEntry.{u, v, v'} τ π j (ρ i)) :
    IsInducedEntry.{u, v, v'} τ π j (Representation.directSum ρ) := by
  choose N t ht using h
  exact .of_finite (fun x : Σ i, Fin (N i) ↦ t x.1 x.2)
    ((IsSubquotientOf.directSum ht).trans ((isSubquotientOf_directSum_sigma fun i l ↦ (t i l).rep τ j).comp π))

end IsInducedEntry

/-- **Spectral sequences with induced columns.** Let `τ m j` be representations of the symmetric groups `S_m`, for all
degrees `j`, let `π : Γ → S_n` be a homomorphism, and let `H` be a graded representation of `Γ` with a filtration in
every degree. An `InducedSpectralSequence τ π H` is a spectral sequence of representations of `Γ` that converges to `H`,
in which every differential goes from an entry of some total degree `j` to an entry of total degree `j + 1` with a
different filtration index, and whose first page has the following form.
* In every total degree it has only finitely many nonzero entries.
* In every total degree `j` with `τ n j ≠ 0` there is an entry of filtration index zero that contains `τ n j`, inflated
  along `π`, as a subquotient; for example, it is isomorphic to this representation.
* Every entry of filtration index different from zero and of total degree `j` is a subquotient of a finite direct sum of
  representations that are induced from representations `τ m (j - h) ⊠ W` of block subgroups `S_m × S_a` of `S_n` with
  `h ≥ 2`, see `IsInducedEntry`.

The filtration index of an entry is the value of `col`. It need not be the index `A.fil` of the corresponding step of
the filtration of `H`: in TauCeti's spectral sequence of a filtered complex the two differ by a shift that depends on
the total degree, see `InducedSpectralSequence.ofFiltration`. -/
structure InducedSpectralSequence {k : Type u} [Field k] {Γ : Type*} [Group Γ]
    (τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))) {n : ℕ} (π : Γ →* Equiv.Perm (Fin n))
    (H : ℤ → FilteredObject (Rep.{w} k Γ) ℤᵒᵖ) where
  /-- The index set of the entries of a page. -/
  {κ : Type*}
  /-- The shapes of the pages. -/
  {c : ℤ → ComplexShape κ}
  /-- The number of the first page. -/
  {r₀ : ℤ}
  /-- The spectral sequence. -/
  E : SpectralSequence (Rep.{w} k Γ) c r₀
  /-- The total degree of the entries, and the position of the corresponding step of the filtration of `H`. -/
  A : TauCeti.BidegreeAssignment c r₀
  /-- The filtration index of the entries. -/
  col : κ → ℤ
  /-- The differentials change the filtration index. -/
  col_ne : ∀ r ≥ r₀, ∀ pq pq', (c r).Rel pq pq' → col pq ≠ col pq'
  /-- The spectral sequence converges to `H`. -/
  convergence : E.WeakConvergence A Set.univ H
  /-- The first page has only finitely many nonzero entries in every total degree. -/
  bounded : ∃ α β : ℤ → ℤ, ∀ pq, A.fil pq ≤ α (A.deg pq) ∨ β (A.deg pq) ≤ A.fil pq → IsZero ((E.page r₀).X pq)
  /-- The column of filtration index zero. -/
  zero : ∀ j, Nontrivial (τ n j) → ∃ pq, col pq = 0 ∧ A.deg pq = j ∧
    IsSubquotientOf (W := τ n j) ((τ n j).ρ.comp π) ((E.page r₀).X pq).ρ
  /-- The other columns. -/
  induced : ∀ pq, col pq ≠ 0 → IsInducedEntry.{u, v, v'} τ π (A.deg pq) ((E.page r₀).X pq).ρ

variable {k : Type u} [Field k] [CharZero k] {τ : ∀ m : ℕ, ℤ → Rep.{v} k (Equiv.Perm (Fin m))} {n : ℕ}
  {Γ : Type*} [Group Γ] {π : Γ →* Equiv.Perm (Fin n)}

/-- Let `μ` be a partition of `n`, and let `b` be an integer such that the Young symmetrizers of the partitions `ν` with
at most as many rows as `μ` and first row at most as long are zero on `τ m j` for `j < b`. If the inflation of the
Specht module of `μ` is a subquotient of an induced entry of degree `j`, then `b + 2 ≤ j`. -/
theorem IsInducedEntry.add_two_le_of_isSubquotientOf {X : Type*} [AddCommGroup X] [Module k X]
    {ρ : Representation k Γ X} (hπ : Surjective π) {μ : n.Partition} {b j : ℤ} (hρ : IsInducedEntry.{u, v, v'} τ π j ρ)
    (hmin : ∀ (m : ℕ) (ν : m.Partition) (j : ℤ), ν.parts.card ≤ μ.parts.card →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 →
        (τ m j).ρ.asAlgebraHom (ν.youngSymmetrizer k) ≠ 0 → b ≤ j)
    (h : IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) ρ) : b + 2 ≤ j := by
  obtain ⟨N, t, ht⟩ := hρ
  obtain ⟨i, hi⟩ := exists_isSubquotientOf_of_directSum ((isSubquotientOf_comp_iff hπ).1 (h.trans ht))
  obtain ⟨ν, h1, h2, h3⟩ := exists_youngSymmetrizer_ne_zero_of_isSubquotientOf_ind (t i).e hi
  have h4 := hmin _ ν _ h1 h2 h3
  have h5 := (t i).two_le_h
  lia

/-- The inflation of a Specht module along a surjective homomorphism is irreducible. -/
theorem isIrreducible_spechtRep_comp (hπ : Surjective π) (μ : n.Partition) :
    Representation.IsIrreducible (V := spechtModule (R := k) μ) ((spechtRep k μ).comp π) :=
  (MonoidHom.isIrreducible_comp_surjective_iff π hπ _).2 inferInstance

/-- **Survival of a Specht module of least degree.** Let `μ` be a partition of `n` whose Young symmetrizer is not zero
on `τ n b`, and suppose that the Young symmetrizers of the partitions `ν` with at most as many rows as `μ` and first row
at most as long are zero on `τ m j` for `j < b`. Then the Specht module of `μ`, inflated along a surjective homomorphism
`π : Γ → S_n`, is a subquotient of the limit in degree `b` of every spectral sequence with induced columns: in the
other columns it occurs only in total degree at least `b + 2`, so no differential touches it.

Used for Theorems 24.14 and 27.14. -/
theorem InducedSpectralSequence.isSubquotientOf_limit {H : ℤ → FilteredObject (Rep.{w} k Γ) ℤᵒᵖ}
    (𝓔 : InducedSpectralSequence.{w, u, v, v'} τ π H) (hπ : Surjective π) {μ : n.Partition} {b : ℤ}
    (hμ : (τ n b).ρ.asAlgebraHom (μ.youngSymmetrizer k) ≠ 0)
    (hmin : ∀ (m : ℕ) (ν : m.Partition) (j : ℤ), ν.parts.card ≤ μ.parts.card →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 →
        (τ m j).ρ.asAlgebraHom (ν.youngSymmetrizer k) ≠ 0 → b ≤ j) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (H b).X.ρ := by
  have := isIrreducible_spechtRep_comp (k := k) hπ μ
  have hτ : Nontrivial (τ n b) := by
    by_contra! h
    exact hμ (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  obtain ⟨pq, h0, rfl, hpq⟩ := 𝓔.zero b hτ
  obtain ⟨f, hf⟩ := exists_injective_spechtModule hμ
  obtain ⟨α, β, hαβ⟩ := 𝓔.bounded
  refine Functoriality.isSubquotientOf_limit 𝓔.convergence (fun pq' h ↦ hαβ pq' (.inl h))
    (fun pq' h ↦ hαβ pq' (.inr h)) trivial (((IsSubquotientOf.of_injective hf).comp π).trans hpq)
    fun r hr pq' hrel h ↦ ?_
  have hne : 𝓔.col pq' ≠ 0 := hrel.elim (fun h1 ↦ h0 ▸ (𝓔.col_ne r hr _ _ h1).symm) fun h1 ↦ h0 ▸ 𝓔.col_ne r hr _ _ h1
  have h1 := (𝓔.induced pq' hne).add_two_le_of_isSubquotientOf hπ hmin h
  have h2 : 𝓔.A.deg pq' = 𝓔.A.deg pq + 1 ∨ 𝓔.A.deg pq = 𝓔.A.deg pq' + 1 :=
    hrel.imp (𝓔.A.deg_rel r hr _ _) (𝓔.A.deg_rel r hr _ _)
  lia

/-- **Survival of a Specht module of least degree in a decreasing filtration.** This is the variant of
`InducedSpectralSequence.isSubquotientOf_limit` for a finite decreasing filtration that is given by long exact
sequences, as in `isSubquotientOf_of_decreasingFiltration`. -/
theorem isSubquotientOf_of_decreasingFiltration_of_isInducedEntry {F G : ℕ → ℤ → Type*} [∀ p j, AddCommGroup (F p j)]
    [∀ p j, Module k (F p j)] [∀ p j, AddCommGroup (G p j)] [∀ p j, Module k (G p j)]
    {φ : ∀ p j, Representation k Γ (F p j)} {γ : ∀ p j, Representation k Γ (G p j)}
    {i : ∀ p j, (φ (p + 1) j).IntertwiningMap (φ p j)} {q : ∀ p j, (φ p j).IntertwiningMap (γ p j)}
    {δ : ∀ p j, (γ p j).IntertwiningMap (φ (p + 1) (j + 1))} (hF : ∀ p j x, q p j x = 0 → ∃ y, i p j y = x)
    (hG : ∀ p j x, δ p j x = 0 → ∃ y, q p j y = x) {b : ℤ} {N : ℕ} (hN : Subsingleton (F (N + 1) (b + 1)))
    (hzero : IsSubquotientOf (W := τ n b) ((τ n b).ρ.comp π) (γ 0 b))
    (hinduced : ∀ p > 0, IsInducedEntry.{u, v, v'} τ π (b + 1) (γ p (b + 1))) (hπ : Surjective π) {μ : n.Partition}
    (hμ : (τ n b).ρ.asAlgebraHom (μ.youngSymmetrizer k) ≠ 0)
    (hmin : ∀ (m : ℕ) (ν : m.Partition) (j : ℤ), ν.parts.card ≤ μ.parts.card →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 →
        (τ m j).ρ.asAlgebraHom (ν.youngSymmetrizer k) ≠ 0 → b ≤ j) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (φ 0 b) := by
  have := isIrreducible_spechtRep_comp (k := k) hπ μ
  obtain ⟨f, hf⟩ := exists_injective_spechtModule hμ
  refine isSubquotientOf_of_decreasingFiltration hF hG hN (((IsSubquotientOf.of_injective hf).comp π).trans hzero)
    fun p hp h ↦ ?_
  have := (hinduced p hp).add_two_le_of_isSubquotientOf hπ hmin h
  lia

/-- **Survival of a Specht module of least degree in an increasing filtration.** This is the variant of
`InducedSpectralSequence.isSubquotientOf_limit` for a finite increasing filtration, as in
`isSubquotientOf_of_increasingFiltration`: `F p` stands for the cohomology of the step `p` in degree `b`, and `G p` for
the cohomology of the quotient of the step `p + 1` by the step `p` in degree `b - 1`. -/
theorem isSubquotientOf_of_increasingFiltration_of_isInducedEntry {F G : ℕ → Type*} [∀ p, AddCommGroup (F p)]
    [∀ p, Module k (F p)] [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {φ : ∀ p, Representation k Γ (F p)}
    {γ : ∀ p, Representation k Γ (G p)} {δ : ∀ p, (γ p).IntertwiningMap (φ p)}
    {i : ∀ p, (φ p).IntertwiningMap (φ (p + 1))} {b : ℤ} {N : ℕ} (hF : ∀ p < N, ∀ x, i p x = 0 → ∃ y, δ p y = x)
    (hzero : IsSubquotientOf (W := τ n b) ((τ n b).ρ.comp π) (φ 0))
    (hinduced : ∀ p < N, IsInducedEntry.{u, v, v'} τ π (b - 1) (γ p)) (hπ : Surjective π) {μ : n.Partition}
    (hμ : (τ n b).ρ.asAlgebraHom (μ.youngSymmetrizer k) ≠ 0)
    (hmin : ∀ (m : ℕ) (ν : m.Partition) (j : ℤ), ν.parts.card ≤ μ.parts.card →
      (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0 →
        (τ m j).ρ.asAlgebraHom (ν.youngSymmetrizer k) ≠ 0 → b ≤ j) :
    IsSubquotientOf (W := spechtModule (R := k) μ) ((spechtRep k μ).comp π) (φ N) := by
  have := isIrreducible_spechtRep_comp (k := k) hπ μ
  obtain ⟨f, hf⟩ := exists_injective_spechtModule hμ
  refine isSubquotientOf_of_increasingFiltration hF (((IsSubquotientOf.of_injective hf).comp π).trans hzero)
    fun p hp h ↦ ?_
  have := (hinduced p hp).add_two_le_of_isSubquotientOf hπ hmin h
  lia

end Induced

end Functoriality
