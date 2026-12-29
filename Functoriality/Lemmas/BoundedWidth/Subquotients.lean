/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Comap
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Subquotients of representations

Let `k` be a commutative ring and `G` a monoid. `IsSubquotientOf σ ρ` says that the representation `σ` of `G` over `k`
is a quotient of a subrepresentation of `ρ`. The representations are unbundled and may live in different universes.

* `IsSubquotientOf.of_ker_le`: the most flexible way to prove the relation. It is reflexive and transitive, it is
  compatible with direct sums and with the restriction along a homomorphism, and along a surjective homomorphism the
  restriction does not lose information (`isSubquotientOf_comp_iff`).
* `IsSubquotientOf.asAlgebraHom_eq_zero`: an element of the group algebra that kills `ρ` kills its subquotients.
* `IsSubquotientOf.of_exact`: if `ρ' → ρ → ρ''` is exact in the middle and `σ` is irreducible, then a subquotient `σ` of
  `ρ` is a subquotient of `ρ'` or of `ρ''`.
* `exists_isSubquotientOf_of_directSum`: an irreducible subquotient of a direct sum, which may be infinite, is a
  subquotient of a summand.

So the representations over a field that do not have a given irreducible subquotient form a Serre class. No finiteness
is assumed: the representations need not have a composition series, and `G` need not be finite. The definition agrees
with the description of the subquotients in `Functoriality.isAutomorphic_iff`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Function Representation

namespace Functoriality

section Monoid

variable {k G : Type*} [CommRing k] [Monoid G] {V V' V'' W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] [AddCommGroup V''] [Module k V''] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {ρ' : Representation k G V'} {ρ'' : Representation k G V''}

/-- The representation `σ` is a **subquotient** of `ρ` if it is a quotient of a subrepresentation of `ρ`. -/
def IsSubquotientOf (σ : Representation k G W) (ρ : Representation k G V) : Prop :=
  ∃ (S : Subrepresentation ρ) (f : S.toRepresentation.IntertwiningMap σ), Surjective f

variable {σ : Representation k G W}

/-- Let `i : ρ' → ρ` and `f : ρ' → σ` be homomorphisms, `f` surjective, such that the kernel of `i` is contained in the
kernel of `f`. Then `σ` is a subquotient of `ρ`: it is a quotient of the image of `i`. -/
theorem IsSubquotientOf.of_ker_le {i : ρ'.IntertwiningMap ρ} {f : ρ'.IntertwiningMap σ} (hf : Surjective f)
    (h : ∀ x, i x = 0 → f x = 0) : IsSubquotientOf σ ρ := by
  -- the image of `i` is the quotient by the kernel of `i`
  have hi (x : V') : i x ∈ i.range.toSubmodule := ⟨x, rfl⟩
  have hker : i.ker.mkQ.ker = (i.codRestrict i.range hi).ker := SetLike.ext fun x ↦ by
    rw [IntertwiningMap.mem_ker, IntertwiningMap.mem_ker, Subrepresentation.coe_mkQ, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← Submodule.coe_eq_zero, IntertwiningMap.codRestrict_apply_coe]
    rfl
  let e := IntertwiningMap.equivOfSurjectiveOfKerEq i.ker.mkQ (i.codRestrict i.range hi) i.ker.mkQ_surjective
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext ((i.codRestrict_apply_coe _ hi x).trans hx)⟩) hker
  exact ⟨i.range, (i.ker.liftQ f h).comp e.symm.toIntertwiningMap,
    (i.ker.liftQ_surjective f h hf).comp e.symm.surjective⟩

/-- A quotient of a representation that embeds into `ρ` is a subquotient of `ρ`. -/
theorem IsSubquotientOf.of_injective_of_surjective {i : ρ'.IntertwiningMap ρ} (hi : Injective i)
    {f : ρ'.IntertwiningMap σ} (hf : Surjective f) : IsSubquotientOf σ ρ :=
  .of_ker_le (i := i) hf fun x hx ↦ by rw [hi (hx.trans (map_zero i).symm), map_zero]

/-- A quotient is a subquotient. -/
theorem IsSubquotientOf.of_surjective {f : ρ.IntertwiningMap σ} (hf : Surjective f) : IsSubquotientOf σ ρ :=
  .of_injective_of_surjective (i := .id ρ) injective_id hf

/-- A subrepresentation is a subquotient. -/
theorem IsSubquotientOf.of_injective {f : σ.IntertwiningMap ρ} (hf : Injective f) : IsSubquotientOf σ ρ :=
  .of_injective_of_surjective (f := .id σ) hf surjective_id

variable (ρ) in
/-- Every representation is a subquotient of itself. -/
theorem IsSubquotientOf.refl : IsSubquotientOf ρ ρ :=
  .of_surjective (f := .id ρ) surjective_id

/-- The zero representation is a subquotient of every representation. -/
theorem IsSubquotientOf.of_subsingleton [Subsingleton W] : IsSubquotientOf σ ρ :=
  .of_injective (f := 0) (injective_of_subsingleton _)

/-- The restriction of a homomorphism `g : ρ' → ρ` to a subrepresentation `U` of `ρ'` and a subrepresentation `S` of
`ρ` that contains the image of `U`. -/
private def restrictMap (g : ρ'.IntertwiningMap ρ) {U : Subrepresentation ρ'} {S : Subrepresentation ρ}
    (h : ∀ x ∈ U.toSubmodule, g x ∈ S.toSubmodule) : U.toRepresentation.IntertwiningMap S.toRepresentation :=
  (g.comp U.subtype).codRestrict S fun x ↦ by simpa using h x x.2

/-- The restriction of a homomorphism has the same values. -/
private theorem coe_restrictMap (g : ρ'.IntertwiningMap ρ) {U : Subrepresentation ρ'} {S : Subrepresentation ρ}
    (h : ∀ x ∈ U.toSubmodule, g x ∈ S.toSubmodule) (x : U.toSubmodule) : (restrictMap g h x : V) = g x := by
  simp [restrictMap]

/-- A subquotient of a subquotient is a subquotient. -/
theorem IsSubquotientOf.trans (h : IsSubquotientOf ρ'' ρ') (h' : IsSubquotientOf ρ' ρ) : IsSubquotientOf ρ'' ρ := by
  obtain ⟨S, f, hf⟩ := h
  obtain ⟨T, g, hg⟩ := h'
  -- the preimage of `S` in `T` embeds into `ρ` and maps onto `ρ''`
  refine .of_injective_of_surjective (i := T.subtype.comp (S.comap g).subtype)
    (T.subtype_injective.comp (S.comap g).subtype_injective)
    (f := f.comp (restrictMap g fun x hx ↦ Subrepresentation.mem_comap.1 hx)) (hf.comp fun y ↦ ?_)
  obtain ⟨x, hx⟩ := hg y
  exact ⟨⟨x, Subrepresentation.mem_comap.2 (hx ▸ y.2)⟩, Subtype.ext ((coe_restrictMap g _ _).trans hx)⟩

/-- Subquotients of a representation remain subquotients if both are restricted along a homomorphism. -/
theorem IsSubquotientOf.comp (h : IsSubquotientOf σ ρ) {H : Type*} [Monoid H] (φ : H →* G) :
    IsSubquotientOf (W := W) (V := V) (σ.comp φ) (ρ.comp φ) := by
  obtain ⟨S, f, hf⟩ := h
  exact ⟨S.res φ, ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (φ g)⟩, hf⟩

/-- Along a surjective homomorphism, inflated representations have the same subquotients of the given kind as the
original ones. -/
theorem isSubquotientOf_comp_iff {H : Type*} [Monoid H] {φ : H →* G} (hφ : Surjective φ) :
    IsSubquotientOf (W := W) (V := V) (σ.comp φ) (ρ.comp φ) ↔ IsSubquotientOf σ ρ := by
  refine ⟨fun ⟨S, f, hf⟩ ↦ ⟨⟨S.toSubmodule, fun g ↦ ?_⟩, ⟨f.toLinearMap, fun g ↦ ?_⟩, hf⟩, fun h ↦ h.comp φ⟩
  · obtain ⟨g, rfl⟩ := hφ g
    exact S.apply_mem_toSubmodule g
  · obtain ⟨g, rfl⟩ := hφ g
    exact f.isIntertwining' g

/-- An element of the group algebra that acts as zero on `ρ` acts as zero on the subquotients of `ρ`. -/
theorem IsSubquotientOf.asAlgebraHom_eq_zero (h : IsSubquotientOf σ ρ) {a : MonoidAlgebra k G}
    (ha : ρ.asAlgebraHom a = 0) : σ.asAlgebraHom a = 0 := by
  obtain ⟨S, f, hf⟩ := h
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  have hx : S.toRepresentation.asAlgebraHom a x = 0 :=
    Subtype.ext ((Subrepresentation.coe_toRepresentation_asAlgebraHom_apply S a x).trans (LinearMap.congr_fun ha x))
  rw [← IntertwiningMap.apply_asAlgebraHom, hx, map_zero, LinearMap.zero_apply]

section DirectSum

variable {ι : Type*} {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, AddCommGroup (N i)]
  [∀ i, Module k (N i)]

/-- A direct sum of subquotients is a subquotient of the direct sum. -/
theorem IsSubquotientOf.directSum {σ : ∀ i, Representation k G (N i)} {τ : ∀ i, Representation k G (M i)}
    (h : ∀ i, IsSubquotientOf (σ i) (τ i)) : IsSubquotientOf (directSum σ) (directSum τ) := by
  choose S f hf using h
  -- the direct sum of the subrepresentations `S i` is contained in the source and maps onto the target
  refine .of_injective_of_surjective (i := .directSumMap fun i ↦ (S i).subtype) ?_ (f := .directSumMap f) ?_
  · rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.directSumMap_toLinearMap]
    exact (DirectSum.lmap_injective _).2 fun i ↦ (S i).subtype_injective
  · rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.directSumMap_toLinearMap]
    exact (DirectSum.lmap_surjective _).2 hf

/-- Let `f : κ → ι` be surjective. Then the direct sum of the representations `τ i` is a quotient of the direct sum of
the representations `τ (f j)`. In particular, one can change the type of the indices of a direct sum. -/
theorem isSubquotientOf_directSum_of_surjective {κ : Type*} {f : κ → ι} (hf : Surjective f)
    (τ : ∀ i, Representation k G (M i)) : IsSubquotientOf (directSum τ) (directSum fun j ↦ τ (f j)) := by
  classical
  refine .of_surjective (f := .directSumToModule fun j ↦ .lof τ (f j)) fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i v =>
    obtain ⟨j, rfl⟩ := hf i
    exact ⟨DirectSum.lof k κ _ j v, (IntertwiningMap.directSumToModule_lof (fun j ↦ .lof τ (f j)) j v).trans
      (IntertwiningMap.lof_apply τ (f j) v)⟩
  | add x y hx hy =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := And.intro hx hy
    exact ⟨x + y, map_add _ _ _⟩

/-- An iterated direct sum is a quotient of the direct sum over the pairs of indices. -/
theorem isSubquotientOf_directSum_sigma {κ : ι → Type*} {M : ∀ i, κ i → Type*} [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module k (M i j)] (τ : ∀ i j, Representation k G (M i j)) :
    IsSubquotientOf (directSum fun i ↦ directSum (τ i)) (directSum fun x : Σ i, κ i ↦ τ x.1 x.2) := by
  classical
  refine .of_surjective (f := ⟨(DirectSum.sigmaLcurryEquiv k).toLinearMap, fun g ↦ ?_⟩)
    (DirectSum.sigmaLcurryEquiv k).surjective
  exact LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ DFinsupp.ext fun j ↦ by rfl

end DirectSum

end Monoid

section Irreducible

variable {k G : Type*} [Field k] [Monoid G] {V V' V'' W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] [AddCommGroup V''] [Module k V''] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {ρ' : Representation k G V'} {ρ'' : Representation k G V''} {σ : Representation k G W} [σ.IsIrreducible]

/-- An irreducible representation is not a subquotient of the zero representation. -/
theorem not_isSubquotientOf_of_subsingleton [Subsingleton V] : ¬ IsSubquotientOf σ ρ := by
  intro ⟨S, f, hf⟩
  have : Nontrivial W := IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨x, rfl⟩ := hf y
  exact hy (by rw [Subsingleton.elim x 0, map_zero])

/-- Let `σ` be an irreducible quotient of the subrepresentation `S` of `ρ`, and `g : ρ → ρ'` a homomorphism. Then `σ`
is a subquotient of `ρ'`, or a quotient of the intersection of `S` and the kernel of `g`. -/
private theorem IsSubquotientOf.of_map_or_ker {S : Subrepresentation ρ}
    {f : S.toRepresentation.IntertwiningMap σ} (hf : Surjective f) (g : ρ.IntertwiningMap ρ') :
    IsSubquotientOf σ ρ' ∨ ∀ y, ∃ x : S.toSubmodule, g x = 0 ∧ f x = y := by
  let i := g.comp S.subtype
  -- the image under `f` of the kernel of `g` on `S` is zero or everything
  rcases eq_bot_or_eq_top (f.comp i.ker.subtype).range with h | h
  · refine .inl (.of_ker_le (i := i) hf fun x hx ↦ ?_)
    have : f x ∈ (f.comp i.ker.subtype).range := ⟨⟨x, hx⟩, by simp⟩
    rwa [h, Subrepresentation.mem_bot] at this
  · refine .inr fun y ↦ ?_
    obtain ⟨x, hx⟩ : y ∈ (f.comp i.ker.subtype).range := h ▸ Subrepresentation.mem_top
    have hx' : i x = 0 := x.2
    exact ⟨x.1, by simpa [i] using hx', by simpa using hx⟩

/-- **Subquotients of an extension.** If `ρ' → ρ → ρ''` is exact in the middle, then an irreducible subquotient of `ρ`
is a subquotient of `ρ'` or of `ρ''`. -/
theorem IsSubquotientOf.of_exact (h : IsSubquotientOf σ ρ) {f : ρ'.IntertwiningMap ρ} {g : ρ.IntertwiningMap ρ''}
    (hfg : ∀ x, g x = 0 → ∃ y, f y = x) : IsSubquotientOf σ ρ' ∨ IsSubquotientOf σ ρ'' := by
  obtain ⟨S, q, hq⟩ := h
  refine (IsSubquotientOf.of_map_or_ker hq g).symm.imp_left fun h ↦ ?_
  -- the preimage of `S` in `ρ'` maps onto `σ`
  refine ⟨S.comap f, q.comp (restrictMap f fun x hx ↦ Subrepresentation.mem_comap.1 hx), fun y ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := h y
  obtain ⟨z, hz⟩ := hfg _ hx
  exact ⟨⟨z, Subrepresentation.mem_comap.2 (hz ▸ x.2)⟩, congrArg q (Subtype.ext ((coe_restrictMap f _ _).trans hz))⟩

section DirectSum

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
  {τ : ∀ i, Representation k G (M i)}

/-- The projection of a direct sum of representations to a summand. -/
private noncomputable def directSumComponent (j : ι) : (directSum τ).IntertwiningMap (τ j) :=
  ⟨DirectSum.component k ι M j, fun g ↦ LinearMap.ext fun x ↦ DirectSum.lmap_apply (fun i ↦ τ i g) x j⟩

/-- The case of `exists_isSubquotientOf_of_directSum` in which only finitely many components occur. -/
private theorem exists_isSubquotientOf_of_finset [DecidableEq ι] (s : Finset ι) {S : Subrepresentation (directSum τ)}
    {f : S.toRepresentation.IntertwiningMap σ} (hf : Surjective f) (hS : ∀ x : S.toSubmodule, ∀ i ∉ s, x.1 i = 0) :
    ∃ i ∈ s, IsSubquotientOf σ (τ i) := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have : Nontrivial W := IsIrreducible.nontrivial (ρ := σ) inferInstance
    obtain ⟨y, hy⟩ := exists_ne (0 : W)
    obtain ⟨x, rfl⟩ := hf y
    refine absurd ?_ hy
    rw [show x = 0 from Subtype.ext (DFinsupp.ext fun i ↦ hS x i (Finset.notMem_empty i)), map_zero]
  | insert j s hj ih =>
    rcases IsSubquotientOf.of_map_or_ker hf (directSumComponent j) with h | h
    · exact ⟨j, Finset.mem_insert_self j s, h⟩
    · -- restrict `f` to the elements whose component at `j` is zero
      let S' : Subrepresentation (directSum τ) := S ⊓ (directSumComponent j).ker
      let i : S'.toRepresentation.IntertwiningMap S.toRepresentation := restrictMap (.id _) fun x hx ↦ hx.1
      obtain ⟨l, hl, hl'⟩ := ih (S := S') (f := f.comp i) (fun y ↦ by
          obtain ⟨x, hx, rfl⟩ := h y
          exact ⟨⟨x.1, x.2, hx⟩, congrArg f (Subtype.ext (coe_restrictMap _ _ _))⟩) fun x l hl ↦ by
        rcases eq_or_ne l j with rfl | hlj
        · exact x.2.2
        · exact hS ⟨x.1, x.2.1⟩ l (by simp [hl, hlj])
      exact ⟨l, Finset.mem_insert_of_mem hl, hl'⟩

/-- **Subquotients of a direct sum.** An irreducible subquotient of a direct sum is a subquotient of a summand. -/
theorem exists_isSubquotientOf_of_directSum (h : IsSubquotientOf σ (directSum τ)) : ∃ i, IsSubquotientOf σ (τ i) := by
  classical
  obtain ⟨S, f, hf⟩ := h
  have : Nontrivial W := IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨y, hy⟩ := exists_ne (0 : W)
  obtain ⟨x, rfl⟩ := hf y
  -- the elements of `S` whose components vanish outside of the support of `x` map onto `σ`
  let S' : Subrepresentation (directSum τ) :=
    { toSubmodule := S.toSubmodule ⊓ ⨅ i : {i // i ∉ DFinsupp.support x.1}, (directSumComponent i.1).ker.toSubmodule
      apply_mem_toSubmodule := fun g z hz ↦ ⟨S.apply_mem_toSubmodule g hz.1, (Submodule.mem_iInf _).2 fun i ↦
        (directSumComponent i.1).ker.apply_mem_toSubmodule g ((Submodule.mem_iInf _).1 hz.2 i)⟩ }
  let i : S'.toRepresentation.IntertwiningMap S.toRepresentation := restrictMap (.id _) fun x hx ↦ hx.1
  have hx : x.1 ∈ S'.toSubmodule := ⟨x.2, (Submodule.mem_iInf _).2 fun i ↦ DFinsupp.notMem_support_iff.1 i.2⟩
  have hix : i ⟨x.1, hx⟩ = x := Subtype.ext (coe_restrictMap _ _ _)
  have hsurj : Surjective (f.comp i) := (IsIrreducible.surjective_or_eq_zero _).resolve_right fun h0 ↦
    hy ((congrArg f hix).symm.trans (congrArg (fun q ↦ q ⟨x.1, hx⟩) h0))
  obtain ⟨l, -, hl⟩ := exists_isSubquotientOf_of_finset (DFinsupp.support x.1) hsurj fun z l hl ↦
    (Submodule.mem_iInf _).1 z.2.2 ⟨l, hl⟩
  exact ⟨l, hl⟩

end DirectSum

end Irreducible

end Functoriality
