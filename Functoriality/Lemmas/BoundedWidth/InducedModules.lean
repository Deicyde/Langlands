/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.SpechtConstituents
public import Functoriality.Lemmas.BoundedWidth.Subquotients
public import Mathlib.RepresentationTheory.Induced
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.Induction.Basic
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Constituents of induced representations of symmetric groups

Let `k` be a field of characteristic zero, `π` a representation of `S_m` and `ω` a representation of `S_a` over `k`, and
let `μ` be a partition of `n = m + a`. This file proves that the Specht module of `μ` can be a subquotient of the
representation of `S_n` that is induced from `π ⊠ ω` only if the Young symmetrizer of some partition `τ` of `m` is not
zero on `π`, where `τ` has at most as many rows as `μ` and a first row that is at most as long
(`exists_youngSymmetrizer_ne_zero_of_isSubquotientOf_ind`).

The spaces of `π` and `ω` may have infinite dimension. The number `a` may be zero. The blocks are given by a bijection
`e : Fin m ⊕ Fin a ≃ Fin n`, and `blockPermHom e` is the embedding of `S_m × S_a` into `S_n`. In this way `n` does not
have to be written as a sum, and all conjugates of the standard embedding are covered.

The proof: representations of a finite group are completely reducible in characteristic zero, so a subquotient is a
quotient (`IsSubquotientOf.exists_surjective`). By Frobenius reciprocity there is a nonzero homomorphism from `π` to the
restriction of the Specht module of `μ` to `S_m`. Some Young symmetrizer is not zero on its image, and the bound for the
restriction from `Functoriality.Lemmas.BoundedWidth.SpechtConstituents` applies.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Equiv Function Module TauCeti YoungDiagram
open scoped TensorProduct

namespace Functoriality

variable {k : Type*} [Field k]

section General

variable {G H X Y Z : Type*} [Group G] [Group H] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

/-- For a finite group whose order is not zero in `k`, every subquotient of a representation is a quotient. The group is
finite if `Nat.card G` is not zero. -/
theorem IsSubquotientOf.exists_surjective [NeZero (Nat.card G : k)] {σ : Representation k G Y}
    {ρ : Representation k G X} (h : IsSubquotientOf σ ρ) : ∃ F : ρ.IntertwiningMap σ, Surjective F := by
  obtain ⟨S, f, hf⟩ := h
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.subtype_injective
  refine ⟨f.comp p, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨S.subtype x, congrArg (fun q : S.toRepresentation.IntertwiningMap S.toRepresentation ↦ f (q x)) hp⟩

/-- **Frobenius reciprocity.** If there is a nonzero homomorphism from an induced representation to `σ`, then there is a
nonzero homomorphism from the inducing representation to the restriction of `σ`. -/
private theorem exists_ne_zero_of_ind {φ : H →* G} {ρ : Representation k H X} {σ : Representation k G Y}
    {F : (Representation.ind φ ρ).IntertwiningMap σ} (hF : F ≠ 0) :
    ∃ f : Representation.IntertwiningMap (W := Y) ρ (σ.comp φ), f ≠ 0 := by
  refine ⟨⟨F.toLinearMap ∘ₗ Representation.IndV.mk φ ρ 1, fun h ↦ LinearMap.ext fun x ↦ ?_⟩, fun h0 ↦ hF ?_⟩
  · exact (congrArg F (Representation.ind_apply_map_mk_one φ ρ h x)).symm.trans
      (Representation.IntertwiningMap.isIntertwining _ _ F (φ h) _)
  · exact Representation.IntertwiningMap.ext (Representation.IndV.hom_ext_of_comp_mk_one φ F.isIntertwining'
      (Representation.IntertwiningMap.isIntertwining' 0) (congrArg (fun f ↦ f.toLinearMap) h0))

/-- If there is a nonzero homomorphism from an external tensor product to a representation of `G × H`, then there is a
nonzero homomorphism from the first factor to the restriction of this representation to `G`. -/
private theorem exists_ne_zero_of_externalTensor {π : Representation k G X} {ω : Representation k H Y}
    {σ : Representation k (G × H) Z} {F : (π.externalTensor ω).IntertwiningMap σ} (hF : F ≠ 0) :
    ∃ f : Representation.IntertwiningMap (W := Z) π (σ.comp (MonoidHom.inl G H)), f ≠ 0 := by
  by_contra! h
  refine hF (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y ↦ ?_))
  -- for fixed `y`, the map `x ↦ F (x ⊗ y)` commutes with `G`
  refine congrArg (fun f ↦ f x)
    (h ⟨F.toLinearMap ∘ₗ (TensorProduct.mk k X Y).flip y, fun g ↦ LinearMap.ext fun x ↦ ?_⟩)
  refine Eq.trans ?_ (Representation.IntertwiningMap.isIntertwining _ _ F (g, 1) (x ⊗ₜ y))
  rw [Representation.externalTensor_apply_tmul, map_one]
  rfl

end General

/-! ### Symmetric groups -/

section Perm

variable {m a n : ℕ}

/-- The block embedding `S_m × S_a → S_n` that belongs to a decomposition `e` of `{0, …, n - 1}` into two blocks with
`m` and `a` elements. -/
def blockPermHom (e : Fin m ⊕ Fin a ≃ Fin n) : Perm (Fin m) × Perm (Fin a) →* Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin m) (Fin a))

/-- For the standard decomposition of `{0, …, m + a - 1}`, the homomorphism `blockPermHom` is TauCeti's block embedding
`Equiv.Perm.finSumPermHom`. -/
theorem blockPermHom_finSumFinEquiv (m a : ℕ) :
    blockPermHom (finSumFinEquiv (m := m) (n := a)) = Perm.finSumPermHom m a :=
  MonoidHom.ext fun p ↦ Equiv.ext fun x ↦ (Perm.finSumPermHom_apply p ▸ Perm.finSumPerm_apply p.1 p.2 x).symm

/-- The restriction of `blockPermHom` to the first factor maps transpositions to transpositions. -/
private theorem blockPermHom_comp_inl_swap (e : Fin m ⊕ Fin a ≃ Fin n) (x y : Fin m) :
    (blockPermHom e).comp (MonoidHom.inl _ _) (Equiv.swap x y) = Equiv.swap (e (.inl x)) (e (.inl y)) := by
  have h : Perm.sumCongr (Equiv.swap x y) (1 : Perm (Fin a)) = Equiv.swap (Sum.inl x) (Sum.inl y) :=
    Perm.sumCongr_swap_one x y
  exact (congrArg e.permCongrHom h).trans (symm_trans_swap_trans _ _ e)

variable [CharZero k] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- On a nonzero finite-dimensional representation of a symmetric group, at least one of the Young symmetrizers is not
zero. -/
private theorem exists_asAlgebraHom_youngSymmetrizer_ne_zero [Nontrivial X] [FiniteDimensional k X]
    (π : Representation k (Perm (Fin m)) X) : ∃ τ : m.Partition, π.asAlgebraHom (τ.youngSymmetrizer k) ≠ 0 := by
  by_contra! h
  refine (Module.finrank_pos (R := k) (M := X)).ne' ?_
  rw [π.finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
  exact Finset.sum_eq_zero fun τ _ ↦ by rw [h τ, LinearMap.range_zero, finrank_bot, mul_zero]

/-- **Constituents of induced representations.** If the Specht module of `μ` is a subquotient of the representation of
`S_n` that is induced from the representation `π ⊠ ω` of `S_m × S_a`, then there is a partition `τ` of `m`, with at most
as many rows as `μ` and first row at most as long, whose Young symmetrizer is not zero on `π`. -/
theorem exists_youngSymmetrizer_ne_zero_of_isSubquotientOf_ind (e : Fin m ⊕ Fin a ≃ Fin n) {μ : n.Partition}
    {π : Representation k (Perm (Fin m)) X} {ω : Representation k (Perm (Fin a)) Y}
    (h : IsSubquotientOf (spechtRep k μ) (Representation.ind (blockPermHom e) (π.externalTensor ω))) :
    ∃ τ : m.Partition, τ.parts.card ≤ μ.parts.card ∧ (ofPartition τ).rowLen 0 ≤ (ofPartition μ).rowLen 0 ∧
      π.asAlgebraHom (τ.youngSymmetrizer k) ≠ 0 := by
  -- a nonzero homomorphism `f` from `π` to the restriction of the Specht module
  obtain ⟨F, hF⟩ := h.exists_surjective
  have hF0 : F ≠ 0 := by
    rintro rfl
    have : Nontrivial (spechtModule (R := k) μ) :=
      Module.nontrivial_of_finrank_pos (finrank_spechtModule_pos (R := k) μ)
    obtain ⟨y, hy⟩ := exists_ne (0 : spechtModule (R := k) μ)
    obtain ⟨x, hx⟩ := hF y
    exact hy hx.symm
  obtain ⟨F', hF'⟩ := exists_ne_zero_of_ind hF0
  obtain ⟨f, hf⟩ := exists_ne_zero_of_externalTensor hF'
  -- a Young symmetrizer that is not zero on the image of `f`
  have : Nontrivial f.range.toSubmodule := by
    by_contra! h
    refine hf (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    exact congrArg Subtype.val (Subsingleton.elim (⟨f x, x, rfl⟩ : f.range.toSubmodule) 0)
  obtain ⟨τ, hτ⟩ := exists_asAlgebraHom_youngSymmetrizer_ne_zero f.range.toRepresentation
  obtain ⟨v, hv⟩ : ∃ v, f.range.toRepresentation.asAlgebraHom (τ.youngSymmetrizer k) v ≠ 0 := by
    by_contra! h
    exact hτ (LinearMap.ext h)
  have hv' : Representation.asAlgebraHom ((spechtRep k μ).comp ((blockPermHom e).comp (MonoidHom.inl _ _)))
      (τ.youngSymmetrizer k) v.1 ≠ 0 := fun h ↦ hv <| Subtype.ext <|
    (Subrepresentation.coe_toRepresentation_asAlgebraHom_apply f.range _ v).trans h
  obtain ⟨h1, h2⟩ := card_parts_le_and_rowLen_le_of_youngSymmetrizer_ne_zero
    (e := (Embedding.inl.trans e.toEmbedding)) (blockPermHom_comp_inl_swap e) hv'
  -- the image of `f` is a quotient of `π`
  have hf' (x : X) : f x ∈ f.range.toSubmodule := ⟨x, rfl⟩
  refine ⟨τ, h1, h2, fun h ↦ hτ (IsSubquotientOf.asAlgebraHom_eq_zero (.of_surjective (f := f.codRestrict _ hf') ?_) h)⟩
  exact fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext ((f.codRestrict_apply_coe _ hf' x).trans hx)⟩

end Perm

end Functoriality
