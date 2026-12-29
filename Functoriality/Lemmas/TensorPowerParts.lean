/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SymmetricGroupInvariants
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import Mathlib.Data.Sym.Card
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The part of a tensor power for the partitions with a short first row

Let `V` be a vector space of dimension `b` over a field `K` of characteristic zero, and let `1 ≤ r` and `2 * r ≤ n`. The
symmetric group on `n` letters permutes the factors of the `n`-th tensor power of `V`. This file bounds from below the
dimension of the sum of its isotypic components for the partitions of `n` whose first row has at most `n - r` cells. It
is at least

* `b.choose 2 ^ r * b ^ (n - 2 * r)` and
* `b ^ n - n.choose (r - 1) * b ^ (r - 1) * (b + n - r).choose (n - r + 1)`.

This is `max_le_finrank_iSup_isotypicComponent_tensorPower`. The same bounds, multiplied by the dimension of `T`, hold
for the tensor product with a space `T` on which the group acts trivially. There the statement is
`finrank_mul_max_le_finrank_sSup_tensorPower`, and the part in question is described as the sum of all simple submodules
without nonzero vectors that are fixed by the permutations of `n - r + 1` given letters. Both are cases of
`card_mul_max_le_finrank_of_basis`, where the representation has a basis on which the group acts through words.

*Proof.* The basis vectors of the tensor power are the words of length `n` in a basis of `V`. Let `N` be the part in
question, and let `A` be a set of `n - r + 1` places. By `Functoriality.Lemmas.SymmetricGroupInvariants`, `N` contains
the vectors that change their sign under the transpositions of `r` given disjoint pairs of places. Choose two different
letters for every pair and one letter for every other place. The alternating sums of the words with these letters are
linearly independent vectors of this kind, and their number is the first bound. For the second bound, the same file
shows that the codimension of `N` is at most `n.choose (n - r + 1)` times the dimension of the space of the vectors that
are fixed by the permutations of `A`. The coordinates of such a vector depend only on the multiset of the letters in the
places of `A` and on the letters in the other `r - 1` places.

The paper uses these bounds for Theorem 22.2.
-/

@[expose] public section

open Finset Module TauCeti
open scoped MonoidAlgebra

namespace Functoriality

/-! ### Representations with a basis of words -/

section Words

variable {K : Type*} [Field K] {α β J M : Type*} [AddCommGroup M] [Module K M] [Module K[Equiv.Perm α] M]
  [IsScalarTower K K[Equiv.Perm α] M] {B : Basis (J × (α → β)) K M}

/-- If the permutations act on the places of the words in a basis, then they permute the coordinates of a vector. -/
private theorem repr_single_smul
    (hB : ∀ (σ : Equiv.Perm α) (j : J) (w : α → β), MonoidAlgebra.single σ (1 : K) • B (j, w) = B (j, w ∘ σ.symm))
    (σ : Equiv.Perm α) (v : M) (j : J) (w : α → β) :
    B.repr (MonoidAlgebra.single σ (1 : K) • v) (j, w) = B.repr v (j, w ∘ σ) := by
  classical
  have h : B.coord (j, w) ∘ₗ Representation.ofModule' (k := K) M σ = B.coord (j, w ∘ σ) :=
    B.ext fun ⟨j', w'⟩ ↦ by simp [hB, Finsupp.single_apply, Equiv.eq_comp_symm]
  simpa using LinearMap.congr_fun h v

variable [Fintype α] [Fintype β] [Fintype J]

/-- Upper bound for the dimension of the space of the vectors that are fixed by the permutations of `A`. -/
private theorem finrank_invariantsOn_le_of_basis
    (hB : ∀ (σ : Equiv.Perm α) (j : J) (w : α → β), MonoidAlgebra.single σ (1 : K) • B (j, w) = B (j, w ∘ σ.symm))
    (A : Finset α) : finrank K (invariantsOn K M A) ≤
      Fintype.card J * ((Fintype.card β + A.card - 1).choose A.card * Fintype.card β ^ (Fintype.card α - A.card)) := by
  classical
  -- the coordinates depend only on the letters in the places outside `A` and on the multiset of the letters in `A`
  let Φ (z : J × (α → β)) : J × Sym β A.card × ({x // x ∉ A} → β) :=
    (z.1, ⟨(univ : Finset A).val.map fun x : A ↦ z.2 x, (Multiset.card_map _ _).trans (Fintype.card_coe A)⟩,
      fun x ↦ z.2 x)
  have hΦ {v : M} (hv : v ∈ invariantsOn K M A) {z z' : J × (α → β)} (h : Φ z = Φ z') :
      B.repr v z = B.repr v z' := by
    obtain ⟨j, w⟩ := z
    obtain ⟨j', w'⟩ := z'
    have hj : j = j' := congrArg Prod.fst h
    subst hj
    obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq (congrArg (fun y ↦ (y.2.1 : Multiset β)) h)
    have h₂ (x : α) (hx : x ∉ A) : w x = w' x := congrFun (congrArg (fun y ↦ y.2.2) h) ⟨x, hx⟩
    have h₃ := repr_single_smul hB (Equiv.Perm.ofSubtype σ) v j w'
    rw [mem_invariantsOn.1 hv _ fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem σ hx] at h₃
    have h₄ : w = w' ∘ Equiv.Perm.ofSubtype σ := by
      ext x
      by_cases hx : x ∈ A
      · simpa [Equiv.Perm.ofSubtype_apply_of_mem σ hx] using (congrFun hσ ⟨x, hx⟩).symm
      · simpa [Equiv.Perm.ofSubtype_apply_of_not_mem σ hx] using h₂ x hx
    rw [h₃, h₄]
  -- so the coordinates for one word of every type determine the vector
  let g (y : Set.range Φ) : J × (α → β) := y.2.choose
  have hg (y : Set.range Φ) : Φ (g y) = y := y.2.choose_spec
  let R : invariantsOn K M A →ₗ[K] (Set.range Φ → K) :=
    LinearMap.pi fun y ↦ B.coord (g y) ∘ₗ (invariantsOn K M A).subtype
  have hR : Function.Injective R := by
    refine (injective_iff_map_eq_zero R).2 fun v hv ↦ Subtype.ext (B.ext_elem fun z ↦ ?_)
    have h := congrFun hv ⟨Φ z, z, rfl⟩
    rw [hΦ v.2 (hg ⟨Φ z, z, rfl⟩).symm]
    simpa [R] using h
  have h := LinearMap.finrank_le_finrank_of_injective hR
  rw [Module.finrank_fintype_fun_eq_card] at h
  refine h.trans ((Fintype.card_subtype_le _).trans_eq ?_)
  simp [Sym.card_sym_eq_choose]

/-- Lower bound for the dimension of the space of the vectors that change their sign under disjoint transpositions. -/
private theorem le_finrank_of_forall_swap_smul_eq_neg [DecidableEq α]
    (hB : ∀ (σ : Equiv.Perm α) (j : J) (w : α → β), MonoidAlgebra.single σ (1 : K) • B (j, w) = B (j, w ∘ σ.symm))
    {ι γ : Type*} [Fintype ι] [Fintype γ] (e : ι ⊕ ι ⊕ γ ≃ α) {N : Submodule K M}
    (hN : ∀ v : M, (∀ i, MonoidAlgebra.single (Equiv.swap (e (.inl i)) (e (.inr (.inl i)))) (1 : K) • v = -v) → v ∈ N) :
    Fintype.card J * ((Fintype.card β).choose 2 ^ Fintype.card ι * Fintype.card β ^ Fintype.card γ) ≤ finrank K N := by
  classical
  have : Module.Finite K M := Module.Finite.of_basis B
  let _ : LinearOrder β := LinearOrder.lift' _ (Fintype.equivFin β).injective
  -- the group that is generated by the transpositions, and its alternating sum
  let p : α → ι ⊕ γ := Sum.elim .inl (Sum.elim .inl .inr) ∘ e.symm
  let q : K[Equiv.Perm α] := subgroupCharSum ((Units.coeHom K).comp (signLinearCharacter K α)) (fiberSubgroup p)
  have hp₁ (i : ι) : p (e (.inl i)) = .inl i := by simp [p]
  have hp₂ (i : ι) : p (e (.inr (.inl i))) = .inl i := by simp [p]
  have hp₃ (c : γ) : p (e (.inr (.inr c))) = .inr c := by simp [p]
  -- the words that are increasing on every pair
  let W (t : (ι → {z : β × β // z.1 < z.2}) × (γ → β)) : α → β :=
    Sum.elim (fun i ↦ (t.1 i).1.1) (Sum.elim (fun i ↦ (t.1 i).1.2) t.2) ∘ e.symm
  have hWinj : Function.Injective W := fun t t' h ↦ by
    have h₁ (z : ι ⊕ ι ⊕ γ) : W t (e z) = W t' (e z) := congrFun h (e z)
    simp only [W, Function.comp_apply, e.symm_apply_apply] at h₁
    exact Prod.ext (funext fun i ↦ Subtype.ext (Prod.ext (h₁ (.inl i)) (h₁ (.inr (.inl i)))))
      (funext fun c ↦ h₁ (.inr (.inr c)))
  -- an element of the group that takes one of these words to another one is the identity
  have hone {t t' : (ι → {z : β × β // z.1 < z.2}) × (γ → β)} {g : Equiv.Perm α} (hg : g ∈ fiberSubgroup p)
      (h : W t = W t' ∘ g) : g = 1 := by
    have hlt (t : (ι → {z : β × β // z.1 < z.2}) × (γ → β)) (i : ι) :
        W t (e (.inl i)) < W t (e (.inr (.inl i))) := by simpa [W] using (t.1 i).2
    -- `p` takes only the two places of the pair `i` to `i`
    have hfib (a : α) (i : ι) (h : p a = .inl i) : a = e (.inl i) ∨ a = e (.inr (.inl i)) := by
      obtain ⟨j | j | c, rfl⟩ := e.surjective a
      · exact .inl (congrArg (fun i ↦ e (.inl i)) (Sum.inl_injective ((hp₁ j).symm.trans h)))
      · exact .inr (congrArg (fun i ↦ e (.inr (.inl i))) (Sum.inl_injective ((hp₂ j).symm.trans h)))
      · cases (hp₃ c).symm.trans h
    have hpair (i : ι) : g (e (.inl i)) = e (.inl i) ∧ g (e (.inr (.inl i))) = e (.inr (.inl i)) := by
      have h₁ := hfib _ i ((mem_fiberSubgroup.1 hg _).trans (hp₁ i))
      have h₂ := hfib _ i ((mem_fiberSubgroup.1 hg _).trans (hp₂ i))
      have hne : g (e (.inl i)) ≠ g (e (.inr (.inl i))) := g.injective.ne (e.injective.ne Sum.inl_ne_inr)
      have h₃ := hlt t i
      rw [h, Function.comp_apply, Function.comp_apply] at h₃
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne
      · exact ⟨h₁, h₂⟩
      · exact absurd (h₁ ▸ h₂ ▸ h₃) (hlt t' i).not_gt
      · exact absurd (h₁.trans h₂.symm) hne
    refine Equiv.ext fun a ↦ ?_
    obtain ⟨i | i | c, rfl⟩ := e.surjective a
    · exact (hpair i).1
    · exact (hpair i).2
    · -- the other places are the only ones in their fibers
      obtain ⟨j | j | c', hz⟩ := e.surjective (g (e (.inr (.inr c)))) <;>
        have h₁ := (congrArg p hz).trans ((mem_fiberSubgroup.1 hg _).trans (hp₃ c))
      · cases (hp₁ j).symm.trans h₁
      · cases (hp₂ j).symm.trans h₁
      · rw [← hz, Sum.inr_injective ((hp₃ c').symm.trans h₁)]
        rfl
  -- `q` takes the basis vectors to alternating vectors
  have hqN (z : J × (α → β)) : q • B z ∈ N := by
    refine hN _ fun i ↦ ?_
    have h : Equiv.swap (e (.inl i)) (e (.inr (.inl i))) ∈ fiberSubgroup p :=
      swap_mem_fiberSubgroup ((hp₁ i).trans (hp₂ i).symm)
    rw [smul_smul, single_mul_subgroupCharSum _ _ ⟨_, h⟩]
    simp [q]
  -- and the coordinates of these vectors at the increasing words are the entries of the identity matrix
  have hcoord (z z' : J × ((ι → {z : β × β // z.1 < z.2}) × (γ → β))) :
      B.repr (q • B (z.1, W z.2)) (z'.1, W z'.2) = if z' = z then 1 else 0 := by
    have h₁ : q • B (z.1, W z.2) = ∑ g : fiberSubgroup p, ((Equiv.Perm.sign (g : Equiv.Perm α) : ℤ) : K) •
        MonoidAlgebra.single (g : Equiv.Perm α) (1 : K) • B (z.1, W z.2) := by
      simpa using asAlgebraHom_subgroupCharSum_apply ((Units.coeHom K).comp (signLinearCharacter K α)) (fiberSubgroup p)
        (Representation.ofModule' M) (B (z.1, W z.2))
    have h₂ (g : fiberSubgroup p) (hg : g ≠ 1) :
        B.repr (MonoidAlgebra.single (g : Equiv.Perm α) (1 : K) • B (z.1, W z.2)) (z'.1, W z'.2) = 0 := by
      rw [repr_single_smul hB, B.repr_self, Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ hg (Subtype.ext (hone g.2 (congrArg Prod.snd h).symm))
    rw [← B.coord_apply, h₁, map_sum, sum_eq_single 1 (fun g _ hg ↦ by simp [h₂ g hg]) (by simp)]
    simp [← MonoidAlgebra.one_def, Finsupp.single_apply, Prod.ext_iff, hWinj.eq_iff]
  have hli : LinearIndependent K fun z : J × ((ι → {z : β × β // z.1 < z.2}) × (γ → β)) ↦
      (⟨q • B (z.1, W z.2), hqN _⟩ : N) := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun z ↦ B.coord (z.1, W z.2) ∘ₗ N.subtype) ?_ ?_
    · exact fun z z' h ↦ (hcoord z' z).trans (ite_eq_right h)
    · exact fun z ↦ (hcoord z z).trans (ite_eq_left rfl)
  have h := hli.fintype_card_le_finrank
  have hcard : Fintype.card {z : β × β // z.1 < z.2} = (Fintype.card β).choose 2 := by
    rw [← Fintype.natCard_subtype_lt, Nat.card_eq_fintype_card]
  simpa [hcard] using h

/-- **The part without invariants for many letters in a representation on words.** Let `M` be a representation of the
group of permutations of a finite set `α` over a field `K` of characteristic zero that has a basis indexed by pairs of
an element of a finite set `J` and a word `α → β` such that the permutations act on the places of the words. Let `A` be
a subset of `α` with `|α| - r + 1` elements, where `2 * r ≤ |α|`, and let `N` be a submodule of `M` that contains every
simple submodule in which only zero is fixed by the permutations of `A`. Then the dimension of `N` is at least `|J|`
times the maximum of two numbers, where `b = |β|` and `n = |α|`: the first one is `(b.choose 2) ^ r * b ^ (n - 2 * r)`,
and the second one is `b ^ n - n.choose (r - 1) * b ^ (r - 1) * (b + n - r).choose (n - r + 1)`. -/
theorem card_mul_max_le_finrank_of_basis [CharZero K]
    (hB : ∀ (σ : Equiv.Perm α) (j : J) (w : α → β), MonoidAlgebra.single σ (1 : K) • B (j, w) = B (j, w ∘ σ.symm))
    {r : ℕ} (hr : 2 * r ≤ Fintype.card α) {A : Finset α} (hA : A.card + r = Fintype.card α + 1)
    {N : Submodule K[Equiv.Perm α] M}
    (hN : ∀ S : Submodule K[Equiv.Perm α] M, IsSimpleModule K[Equiv.Perm α] S → invariantsOn K S A = ⊥ → S ≤ N) :
    Fintype.card J * max ((Fintype.card β).choose 2 ^ r * Fintype.card β ^ (Fintype.card α - 2 * r))
      (Fintype.card β ^ Fintype.card α - (Fintype.card α).choose (r - 1) * Fintype.card β ^ (r - 1) *
        (Fintype.card β + Fintype.card α - r).choose (Fintype.card α - r + 1)) ≤ finrank K N := by
  classical
  have : Module.Finite K M := Module.Finite.of_basis B
  have hAα := A.card_le_univ
  rw [← Nat.mul_max_mul_left, max_le_iff]
  constructor
  · -- `N` contains the vectors that change their sign under the transpositions of `r` pairs
    let e : Fin r ⊕ Fin r ⊕ Fin (Fintype.card α - 2 * r) ≃ α := Fintype.equivOfCardEq (by simp; omega)
    have he : Function.Injective (Sum.elim (fun i ↦ e (.inl i)) fun i ↦ e (.inr (.inl i))) :=
      .sumElim (e.injective.comp Sum.inl_injective) (e.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
        fun _ _ ↦ e.injective.ne Sum.inl_ne_inr
    have h := le_finrank_of_forall_swap_smul_eq_neg hB e (N := N.restrictScalars K) fun v hv ↦
      mem_of_forall_swap_smul_eq_neg hN he (by rw [Fintype.card_fin]; omega) hv
    simp only [Fintype.card_fin] at h
    exact h
  · -- bound the dimension of the space of fixed vectors
    have h₁ := finrank_le_finrank_add_choose_mul_finrank_invariantsOn hN
    have h₂ := finrank_invariantsOn_le_of_basis hB A
    rw [finrank_eq_card_basis B, Fintype.card_prod, Fintype.card_fun] at h₁
    have h₃ : A.card = Fintype.card α - r + 1 := by omega
    have h₄ : Fintype.card α - A.card = r - 1 := by omega
    have h₅ : (Fintype.card α).choose A.card = (Fintype.card α).choose (r - 1) := by
      rw [← h₄, Nat.choose_symm hAα]
    have h₆ : Fintype.card β + A.card - 1 = Fintype.card β + Fintype.card α - r := by omega
    rw [h₄, h₆] at h₂
    rw [Nat.mul_sub, tsub_le_iff_right]
    refine h₁.trans (Nat.add_le_add_left ?_ _)
    rw [h₅]
    refine (Nat.mul_le_mul_left _ h₂).trans_eq ?_
    rw [h₃]
    ring

end Words

/-! ### Tensor powers -/

section TensorPower

/-- The bound of `card_mul_max_le_finrank_of_basis` for the module of a representation. -/
private theorem card_mul_max_le_finrank_asModule {K β J W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    [Fintype β] [Fintype J] {n r : ℕ} {ρ : Representation K (Equiv.Perm (Fin n)) W}
    {B : Basis (J × (Fin n → β)) K W}
    (hB : ∀ (σ : Equiv.Perm (Fin n)) (j : J) (w : Fin n → β), ρ σ (B (j, w)) = B (j, w ∘ σ.symm))
    (hr : 2 * r ≤ n) {A : Finset (Fin n)} (hA : A.card + r = n + 1) :
    Fintype.card J * max ((Fintype.card β).choose 2 ^ r * Fintype.card β ^ (n - 2 * r))
      (Fintype.card β ^ n - n.choose (r - 1) * Fintype.card β ^ (r - 1) *
        (Fintype.card β + n - r).choose (n - r + 1)) ≤
    finrank K (sSup {S : Submodule K[Equiv.Perm (Fin n)] ρ.asModule | IsSimpleModule K[Equiv.Perm (Fin n)] S ∧
      invariantsOn K S A = ⊥} : Submodule K[Equiv.Perm (Fin n)] ρ.asModule) := by
  have hB' (σ : Equiv.Perm (Fin n)) (j : J) (w : Fin n → β) : MonoidAlgebra.single σ (1 : K) •
      B.map ρ.asModuleEquiv.symm (j, w) = B.map ρ.asModuleEquiv.symm (j, w ∘ σ.symm) := by
    rw [B.map_apply, B.map_apply, ← hB, Representation.asModuleEquiv_symm_map_rho, MonoidAlgebra.of_apply]
  have h := card_mul_max_le_finrank_of_basis hB' (r := r) (by simpa using hr) (A := A) (by simpa using hA)
    (N := sSup {S | IsSimpleModule K[Equiv.Perm (Fin n)] S ∧ invariantsOn K S A = ⊥}) fun S hS hSA ↦ le_sSup ⟨hS, hSA⟩
  simpa only [Fintype.card_fin] using h

variable (K : Type*) [Field K] [CharZero K] (T V : Type*) [AddCommGroup T] [Module K T] [AddCommGroup V] [Module K V]
  {n r : ℕ}

/-- **Tensor powers with multiplicities.** Let `T` and `V` be vector spaces over a field of characteristic zero, let `b`
be the dimension of `V`, let `2 * r ≤ n`, and let `A` be a set of `n - r + 1` letters. The symmetric group on `n`
letters acts on the tensor product of `T` and the `n`-th tensor power of `V` by permutations of the factors `V`. The sum
of all simple submodules in which only zero is fixed by the permutations of `A` has at least the dimension of `T` times
the maximum of `b.choose 2 ^ r * b ^ (n - 2 * r)` and
`b ^ n - n.choose (r - 1) * b ^ (r - 1) * (b + n - r).choose (n - r + 1)`. A negative difference is read as zero here,
as usual for natural numbers. Used for Theorem 22.2. -/
theorem finrank_mul_max_le_finrank_sSup_tensorPower {A : Finset (Fin n)} (hA : A.card + r = n + 1) (hr : 2 * r ≤ n) :
    finrank K T * max ((finrank K V).choose 2 ^ r * finrank K V ^ (n - 2 * r))
      (finrank K V ^ n - n.choose (r - 1) * finrank K V ^ (r - 1) * (finrank K V + n - r).choose (n - r + 1)) ≤
    finrank K ↥(sSup {S : Submodule K[Equiv.Perm (Fin n)] ((Representation.trivial K (Equiv.Perm (Fin n)) T).tprod
      (PiTensorProduct.reindexRepresentation K V (Fin n))).asModule |
        IsSimpleModule K[Equiv.Perm (Fin n)] S ∧ invariantsOn K S A = ⊥}) := by
  -- if one of the spaces has infinite dimension, then the left side is zero
  by_cases hT : Module.Finite K T
  swap
  · simp [finrank_of_not_finite hT]
  by_cases hV : Module.Finite K V
  swap
  · simp [finrank_of_not_finite hV, show r ≠ 0 by have := A.card_le_univ; rw [Fintype.card_fin] at this; omega,
      show n ≠ 0 by have := A.card_le_univ; rw [Fintype.card_fin] at this; omega]
  -- otherwise use the tensor products of basis vectors
  let B := (finBasis K T).tensorProduct (Basis.piTensorProduct fun _ : Fin n ↦ finBasis K V)
  have hB (σ : Equiv.Perm (Fin n)) (j : Fin (finrank K T)) (w : Fin n → Fin (finrank K V)) :
      (Representation.trivial K (Equiv.Perm (Fin n)) T).tprod (PiTensorProduct.reindexRepresentation K V (Fin n)) σ
        (B (j, w)) = B (j, w ∘ σ.symm) := by
    simp [B, Basis.piTensorProduct_apply]
  have h := card_mul_max_le_finrank_asModule hB hr hA
  rwa [Fintype.card_fin, Fintype.card_fin] at h

/-- **The part of a tensor power for the partitions with a short first row.** Let `V` be a vector space of dimension `b`
over a field of characteristic zero, and let `1 ≤ r` and `2 * r ≤ n`. The symmetric group on `n` letters permutes the
factors of the `n`-th tensor power of `V`. The sum of the isotypic components for the Specht modules of the partitions
of `n` with at most `n - r` cells in the first row has at least the dimension
`max (b.choose 2 ^ r * b ^ (n - 2 * r)) (b ^ n - n.choose (r - 1) * b ^ (r - 1) * (b + n - r).choose (n - r + 1))`. A
negative difference is read as zero here, as usual for natural numbers. Used for Theorem 22.2. -/
theorem max_le_finrank_iSup_isotypicComponent_tensorPower (hr : 1 ≤ r) (hrn : 2 * r ≤ n) :
    max ((finrank K V).choose 2 ^ r * finrank K V ^ (n - 2 * r))
      (finrank K V ^ n - n.choose (r - 1) * finrank K V ^ (r - 1) * (finrank K V + n - r).choose (n - r + 1)) ≤
    finrank K ↥(⨆ (μ : n.Partition) (_ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n - r),
      isotypicComponent K[Equiv.Perm (Fin n)] (PiTensorProduct.reindexRepresentation K V (Fin n)).asModule
        (Representation.asModule (spechtModule (R := K) μ).ρ)) := by
  -- if `V` has infinite dimension, then the left side is zero
  by_cases hV : Module.Finite K V
  swap
  · simp [finrank_of_not_finite hV, show r ≠ 0 by omega, show n ≠ 0 by omega]
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n - r + 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  let B := (Basis.piTensorProduct fun _ : Fin n ↦ finBasis K V).reindex (Equiv.uniqueProd _ Unit).symm
  have hB (σ : Equiv.Perm (Fin n)) (j : Unit) (w : Fin n → Fin (finrank K V)) :
      PiTensorProduct.reindexRepresentation K V (Fin n) σ (B (j, w)) = B (j, w ∘ σ.symm) := by
    simp [B, Basis.piTensorProduct_apply]
  have h := card_mul_max_le_finrank_asModule hB hrn (A := A) (by omega)
  have h₁ := iSup_isotypicComponent_eq_sSup K (PiTensorProduct.reindexRepresentation K V (Fin n)).asModule A
  simp only [hA, Nat.lt_add_one_iff] at h₁
  rwa [← h₁, Fintype.card_fin, Fintype.card_unit, one_mul] at h

end TensorPower

end Functoriality
