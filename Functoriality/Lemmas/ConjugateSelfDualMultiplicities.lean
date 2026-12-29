/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ConjugateSelfDual
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# When a semisimple representation is conjugate self-dual

Let `φ` be an automorphism of a group `H` and `u` an element with `φ (φ h) = u h u⁻¹` and `φ u = u`, for example the
conjugation by an element `s` outside a subgroup `H` of index two, and `u = s²`. Let `ρ` be a semisimple
finite-dimensional representation of `H` over an algebraically closed field of characteristic different from two, and
let `ε` be `1` or `-1`. Then `ρ` has a conjugate self-dual form of sign `ε` if and only if

* an irreducible representation and its conjugate dual have the same multiplicity in `ρ`, and
* the irreducible representations that are conjugate self-dual of the opposite sign `-ε` have even multiplicity

(`isConjSelfDual_iff_forall`). The multiplicity of an irreducible representation `σ` in `ρ` is the dimension of the
space of homomorphisms from `σ` to `ρ`.

*Proof.* A form on `ρ` identifies `ρ ∘ φ` with the dual of `ρ`, which gives the first condition. If `B` is a form on
`ρ` of sign `ε`, and `b` is a form on an irreducible representation `σ` of sign `ε'`, then by Schur's lemma
`B (f x, g y) = c (f, g) b (x, y)` for a nondegenerate form `c` on the space of homomorphisms from `σ` to `ρ`
(`IsConjSelfDualForm.exists_bilinForm_intertwiningMap`). For `ε' = -ε` the form `c` is alternating, so the dimension is
even. Conversely, take a subrepresentation `X` that has a form of sign `ε` and is maximal with this property, and a
complement `C`. By the necessary conditions for `X`, the two conditions hold for `C` as well. If `C ≠ 0`, it follows
that `C` contains an irreducible representation of sign `ε`, or the direct sum of an irreducible representation and its
conjugate dual. Both have a form of sign `ε`, so `X` was not maximal.

These statements are used for Theorem 6.4.
-/

@[expose] public section

open LinearMap (BilinForm)
open Module (finrank)
open Representation (IntertwiningMap)

namespace Functoriality

variable {k H V W : Type*} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {φ : H ≃* H} {u : H} {ε ε' : k} {ρ : Representation k H V} {σ : Representation k H W} {B : BilinForm k V}

/-- The conjugate dual of a finite-dimensional semisimple representation is semisimple. -/
instance conjDual.isSemisimpleRepresentation [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation] :
    (conjDual φ ρ).IsSemisimpleRepresentation := by
  have : Representation.IsSemisimpleRepresentation (ρ.comp φ.toMonoidHom) :=
    (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _ φ.surjective ρ).2 ‹_›
  exact inferInstanceAs (Representation.dual (ρ.comp φ.toMonoidHom)).IsSemisimpleRepresentation

/-! ### Necessary conditions -/

/-- A surjective homomorphism from a semisimple representation has a section. -/
private theorem exists_rightInverse [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : ∃ g : σ.IntertwiningMap ρ, ∀ y, f (g y) = y := by
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 ‹_›
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property (IntertwiningMap.equivLinearMapAsModule ρ σ f) hf LinearMap.id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm g, fun y ↦ LinearMap.congr_fun hg y⟩

section Necessary

variable [FiniteDimensional k V] [FiniteDimensional k W] [ρ.IsSemisimpleRepresentation]

/-- **A representation and its conjugate dual have the same multiplicity in a conjugate self-dual representation.** Here
`ρ` is semisimple with a conjugate self-dual form, `σ` is any semisimple representation, and the multiplicity is the
dimension of the space of homomorphisms to `ρ`. -/
theorem IsConjSelfDual.finrank_intertwiningMap_conjDual [σ.IsSemisimpleRepresentation]
    (hρ : IsConjSelfDual φ u ε ρ) :
    finrank k ((conjDual φ σ).IntertwiningMap ρ) = finrank k (σ.IntertwiningMap ρ) := by
  obtain ⟨B, hB⟩ := hρ
  -- the form identifies `ρ ∘ φ` with the dual of `ρ`
  let e : Representation.Equiv (ρ.comp φ.toMonoidHom) ρ.dual :=
    .mk (B.flip.toDual hB.nondegenerate.flip) fun h ↦ LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ by
      change B x (ρ (φ h) y) = B (ρ h⁻¹ x) y
      rw [← hB.apply_apply h (ρ h⁻¹ x) y, ρ.self_inv_apply]
  rw [Representation.finrank_intertwiningMap_comm_of_isSemisimpleRepresentation]
  exact (((IntertwiningMap.resLinearEquivOfSurjective φ.toMonoidHom φ.surjective).trans
    (Representation.Equiv.intertwiningMapCongr (.refl _) e)).trans
      (Representation.dualHomEquiv _ _)).finrank_eq.symm

/-- **The form on the multiplicity space.** Let `B` and `b` be conjugate self-dual forms, of any signs, on a semisimple
representation `ρ` and an irreducible representation `σ` over an algebraically closed field. Then there is a
nondegenerate bilinear form `c` on the space of homomorphisms from `σ` to `ρ` with
`B (f x, g y) = c (f, g) b (x, y)`. -/
theorem IsConjSelfDualForm.exists_bilinForm_intertwiningMap [IsAlgClosed k] [σ.IsIrreducible] {b : BilinForm k W}
    (hB : IsConjSelfDualForm φ u ε ρ B) (hb : IsConjSelfDualForm φ u ε' σ b) :
    ∃ c : BilinForm k (σ.IntertwiningMap ρ), c.Nondegenerate ∧ ∀ f g x y, B (f x) (g y) = c f g * b x y := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) ‹_›
  obtain ⟨x₀, y₀, h₀⟩ := BilinForm.exists_apply_eq_one_of_ne_zero hb.nondegenerate.ne_zero
  let ev (x : W) : σ.IntertwiningMap ρ →ₗ[k] V := LinearMap.applyₗ x ∘ₗ IntertwiningMap.toLinearMapl σ ρ
  let c : BilinForm k (σ.IntertwiningMap ρ) := B.compl₁₂ (ev x₀) (ev y₀)
  have hcdef (f g : σ.IntertwiningMap ρ) : c f g = B (f x₀) (g y₀) := rfl
  -- by Schur's lemma, `B` is a multiple of `b` on the images of `f` and `g`
  have hc (f g : σ.IntertwiningMap ρ) (x y : W) : B (f x) (g y) = c f g * b x y := by
    obtain ⟨a, ha⟩ := exists_eq_mul_of_invariant hb.nondegenerate hb.apply_apply
      (C := B.compl₁₂ f.toLinearMap g.toLinearMap) fun h x y ↦ by
        simp only [LinearMap.compl₁₂_apply, IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining,
          hB.apply_apply]
    replace ha (x y : W) : B (f x) (g y) = a * b x y := ha x y
    rw [ha, hcdef, ha, h₀, mul_one]
  refine ⟨c, .ofSeparatingLeft fun f hf ↦ ?_, hc⟩
  by_contra hne
  -- the adjoint `F` of `f`
  let F : V →ₗ[k] W := (b.flip.toDual hb.nondegenerate.flip).symm ∘ₗ (B ∘ₗ f.toLinearMap).flip
  have hF (v : V) (x : W) : b x (F v) = B (f x) v :=
    BilinForm.apply_toDual_symm_apply (hB := hb.nondegenerate.flip) _ x
  let F' : ρ.IntertwiningMap σ := .mk F fun h ↦ LinearMap.ext fun v ↦ sub_eq_zero.1 <|
    hb.nondegenerate.2 _ fun x ↦ by
      obtain ⟨g, rfl⟩ := φ.surjective h
      obtain ⟨x, rfl⟩ : ∃ x', σ g x' = x := ⟨_, σ.self_inv_apply g x⟩
      rw [map_sub]
      change b (σ g x) (F (ρ (φ g) v)) - b (σ g x) (σ (φ g) (F v)) = 0
      rw [hF, hb.apply_apply, hF, IntertwiningMap.isIntertwining, hB.apply_apply, sub_self]
  -- it is not zero, so it has a section `g`, and `c (f, g) = 1`
  have hF0 : F' ≠ 0 := by
    refine fun h0 ↦ hne (IntertwiningMap.ext (LinearMap.ext fun x ↦ hB.nondegenerate.1 _ fun v ↦ ?_))
    have : F v = 0 := congrArg (fun f : ρ.IntertwiningMap σ ↦ f v) h0
    exact (hF v x).symm.trans (by rw [this, map_zero])
  obtain ⟨g, hg⟩ := exists_rightInverse F'
    ((Representation.IsIrreducible.surjective_or_eq_zero F').resolve_right hF0)
  have h1 : c f g = 1 := by
    rw [hcdef, ← hF, ← h₀]
    exact congrArg (b x₀) (hg y₀)
  exact one_ne_zero (h1.symm.trans (hf g))

/-- **Irreducible representations of the wrong sign have even multiplicity.** If the semisimple representation `ρ` is
conjugate self-dual of sign `ε`, and the irreducible representation `σ` is conjugate self-dual of sign `-ε`, then the
space of homomorphisms from `σ` to `ρ` has even dimension. The field is algebraically closed of characteristic different
from two. -/
theorem IsConjSelfDual.even_finrank_intertwiningMap [IsAlgClosed k] (h2 : (2 : k) ≠ 0) [σ.IsIrreducible]
    (hρ : IsConjSelfDual φ u ε ρ) (hσ : IsConjSelfDual φ u (-ε) σ) : Even (finrank k (σ.IntertwiningMap ρ)) := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) ‹_›
  obtain ⟨B, hB⟩ := hρ
  obtain ⟨b, hb⟩ := hσ
  obtain ⟨c, hc, h⟩ := hB.exists_bilinForm_intertwiningMap hb
  obtain ⟨x, y, hxy⟩ := BilinForm.exists_apply_eq_one_of_ne_zero hb.nondegenerate.ne_zero
  -- the form on the multiplicity space is alternating
  refine BilinForm.IsAlt.even_finrank (B := c) (fun f ↦ ?_) hc
  have h1 := hB.apply_swap (f x) (f y)
  rw [← IntertwiningMap.isIntertwining, h, h, hb.apply_swap, hxy] at h1
  have h3 : -ε * 2 * c f f = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hb.sign_ne_zero h2)

end Necessary

/-! ### Subrepresentations with a form -/

/-- The zero space is conjugate self-dual of every sign. -/
private theorem isConjSelfDual_of_subsingleton [Subsingleton V] : IsConjSelfDual φ u ε ρ :=
  ⟨0, ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩, by simp, by simp⟩

/-- The image of an injective homomorphism from a conjugate self-dual representation is conjugate self-dual. -/
private theorem IsConjSelfDual.range (hσ : IsConjSelfDual φ u ε σ) (j : σ.IntertwiningMap ρ)
    (hj : Function.Injective j) : IsConjSelfDual φ u ε j.range.toRepresentation :=
  hσ.congr (j.equivOfRange hj rfl)

/-- The sum of two disjoint conjugate self-dual subrepresentations is conjugate self-dual. -/
private theorem IsConjSelfDual.sup {X Y : Subrepresentation ρ} (hX : IsConjSelfDual φ u ε X.toRepresentation)
    (hY : IsConjSelfDual φ u ε Y.toRepresentation) (hXY : Disjoint X Y) :
    IsConjSelfDual φ u ε (X ⊔ Y).toRepresentation := by
  let j : (X.toRepresentation.prod Y.toRepresentation).IntertwiningMap ρ :=
    X.subtype.comp (IntertwiningMap.fst k _ _) + Y.subtype.comp (IntertwiningMap.snd k _ _)
  have hj (p : X.toSubmodule × Y.toSubmodule) : j p = p.1 + p.2 := by
    change X.subtype p.1 + Y.subtype p.2 = _
    rw [X.coe_subtype, Y.coe_subtype]
  have hinj : Function.Injective j := (injective_iff_map_eq_zero _).2 fun p hp ↦ by
    rw [hj] at hp
    have h1 : (p.1 : V) = 0 := Submodule.disjoint_def.1 (Subrepresentation.disjoint_toSubmodule.2 hXY) _ p.1.2
      (by rw [eq_neg_of_add_eq_zero_left hp]; exact neg_mem p.2.2)
    rw [h1, zero_add] at hp
    exact Prod.ext (Subtype.ext h1) (Subtype.ext hp)
  have hrange : LinearMap.range j.toLinearMap = (X ⊔ Y).toSubmodule := by
    refine SetLike.ext fun v ↦ ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨p, rfl⟩
      exact (hj p).symm ▸ add_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hj _⟩
  exact (hX.prod hY).congr (j.equivOfRange hinj hrange)

/-! ### Sufficient conditions -/

/-- The multiplicity is additive in direct sums. -/
private theorem finrank_intertwiningMap_add [FiniteDimensional k V] [FiniteDimensional k W]
    {X C : Subrepresentation ρ} (h : IsCompl X C) :
    finrank k (σ.IntertwiningMap ρ) =
      finrank k (σ.IntertwiningMap X.toRepresentation) + finrank k (σ.IntertwiningMap C.toRepresentation) := by
  rw [(Representation.Equiv.intertwiningMapCongr (.refl σ) (Subrepresentation.equivProdOfIsCompl h)).finrank_eq,
    ← IntertwiningMap.prodEquiv.finrank_eq, Module.finrank_prod]

variable [IsAlgClosed k] [FiniteDimensional k V]

/-- If an irreducible representation `σ` without a form of sign `ε` occurs in `ρ`, and `ρ` satisfies the two conditions
on the multiplicity of `σ`, then `ρ` contains the direct sum of `σ` and its conjugate dual. -/
private theorem exists_injective_prod_conjDual [FiniteDimensional k W] [σ.IsIrreducible]
    (hφ : ∀ h, φ (φ h) = u * h * u⁻¹) (hu : φ u = u) (hε : ε * ε = 1) {i : σ.IntertwiningMap ρ} (hi : i ≠ 0)
    (h : finrank k ((conjDual φ σ).IntertwiningMap ρ) = finrank k (σ.IntertwiningMap ρ))
    (hσ : ¬ IsConjSelfDual φ u ε σ)
    (heven : IsConjSelfDual φ u (-ε) σ → Even (finrank k (σ.IntertwiningMap ρ))) :
    ∃ j : (σ.prod (conjDual φ σ)).IntertwiningMap ρ, Function.Injective j := by
  have hinj : Function.Injective i := (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right hi
  -- some homomorphism from the conjugate dual does not factor through `i`
  obtain ⟨g, hg⟩ : ∃ g : (conjDual φ σ).IntertwiningMap ρ, ∀ g', i.comp g' ≠ g := by
    by_contra! hsurj
    -- otherwise `σ` is isomorphic to its conjugate dual, its multiplicity is one, and its sign is `-ε`
    let Φ := LinearEquiv.ofBijective (IntertwiningMap.llcomp (conjDual φ σ) σ ρ i)
      ⟨fun g g' hgg ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦
        hinj (congrArg (fun f : IntertwiningMap _ _ ↦ f x) hgg)), hsurj⟩
    have hne : finrank k (σ.IntertwiningMap ρ) ≠ 0 := (Module.finrank_pos_iff_exists_ne_zero.2 ⟨i, hi⟩).ne'
    rw [← h, ← Φ.finrank_eq] at hne
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hne)
    let e := g.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero g).resolve_right hg)
    have hone : finrank k (σ.IntertwiningMap ρ) = 1 := by
      rw [← h, ← Φ.finrank_eq, (e.intertwiningMapCongr (.refl σ)).finrank_eq,
        Representation.IsIrreducible.finrank_intertwiningMap_self]
    refine Nat.not_even_one (hone ▸ heven ?_)
    have hdich := isConjSelfDual_one_or_neg_one hφ hu e.symm
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · exact hdich.resolve_left hσ
    · rw [neg_neg]
      exact hdich.resolve_right hσ
  -- the sum of `i` and such a homomorphism `g` is injective
  refine ⟨i.comp (IntertwiningMap.fst k _ _) + g.comp (IntertwiningMap.snd k _ _),
    (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_⟩
  replace hp : i p.1 + g p.2 = 0 := hp
  have h2 : p.2 = 0 := by
    by_contra h0
    have hmem := IntertwiningMap.apply_mem_of_apply_mem g (P := i.range) h0
      ⟨-p.1, by simpa using (eq_neg_of_add_eq_zero_right hp).symm⟩
    let e := i.equivOfRange hinj (P := i.range) rfl
    refine hg (e.symm.toIntertwiningMap.comp (g.codRestrict i.range hmem))
      (IntertwiningMap.ext (LinearMap.ext fun ℓ ↦ ?_))
    change i (e.symm (g.codRestrict i.range hmem ℓ)) = g ℓ
    rw [← i.equivOfRange_apply_coe hinj (P := i.range) rfl, Representation.Equiv.apply_symm_apply,
      IntertwiningMap.codRestrict_apply_coe]
  rw [h2, map_zero, add_zero, map_eq_zero_iff i hinj] at hp
  exact Prod.ext hp h2

/-- **When a semisimple representation is conjugate self-dual of sign `ε`.** Let `ρ` be a semisimple finite-dimensional
representation over an algebraically closed field of characteristic different from two, and let `ε = ±1`. Then `ρ` is
conjugate self-dual of sign `ε` if and only if every irreducible subrepresentation `U` satisfies two conditions: `U` and
its conjugate dual have the same multiplicity in `ρ`, and if `U` is conjugate self-dual of sign `-ε`, then its
multiplicity is even.

By `IsConjSelfDual.finrank_intertwiningMap_conjDual` and `IsConjSelfDual.even_finrank_intertwiningMap` the conditions
then hold for all irreducible representations, not only for those that occur in `ρ`. -/
theorem isConjSelfDual_iff_forall [ρ.IsSemisimpleRepresentation] (h2 : (2 : k) ≠ 0)
    (hφ : ∀ h, φ (φ h) = u * h * u⁻¹) (hu : φ u = u) (hε : ε * ε = 1) :
    IsConjSelfDual φ u ε ρ ↔ ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      finrank k ((conjDual φ U.toRepresentation).IntertwiningMap ρ) =
        finrank k (U.toRepresentation.IntertwiningMap ρ) ∧
      (IsConjSelfDual φ u (-ε) U.toRepresentation → Even (finrank k (U.toRepresentation.IntertwiningMap ρ))) := by
  refine ⟨fun hρ U hU ↦ ⟨hρ.finrank_intertwiningMap_conjDual, hρ.even_finrank_intertwiningMap h2⟩, fun h ↦ ?_⟩
  -- a maximal subrepresentation `X` with a form of sign `ε`, and a complement `C`
  have : WellFoundedGT (Subrepresentation ρ) := StrictMono.wellFoundedGT (f := Subrepresentation.toSubmodule)
    fun _ _ ↦ Subrepresentation.toSubmodule_lt_toSubmodule.2
  obtain ⟨X, hX⟩ := exists_maximal_of_wellFoundedGT
    (fun X : Subrepresentation ρ ↦ IsConjSelfDual φ u ε X.toRepresentation)
      ⟨⊥, have : Subsingleton (⊥ : Subrepresentation ρ).toSubmodule :=
        inferInstanceAs (Subsingleton (⊥ : Submodule k V)); isConjSelfDual_of_subsingleton⟩
  obtain ⟨C, hC⟩ := exists_isCompl X
  have key (Y : Subrepresentation ρ) (hYC : Y ≤ C) (hY : IsConjSelfDual φ u ε Y.toRepresentation) : Y = ⊥ :=
    have hXY := hC.disjoint.mono_right hYC
    eq_bot_iff.2 <| hXY (le_sup_right.trans (hX.2 (hX.1.sup hY hXY) le_sup_left)) le_rfl
  by_cases hC0 : C = ⊥
  · exact hX.1.congr (X.subtype.ofBijective ⟨X.subtype_injective,
      X.subtype_surjective_iff.2 (eq_top_of_isCompl_bot (hC0 ▸ hC))⟩)
  -- otherwise `C` contains an irreducible subrepresentation `U`, and `C` satisfies the conditions on its multiplicity
  exfalso
  obtain ⟨U, hUC, hU⟩ := Representation.exists_isAtom_le hC0
  have hUirr := Representation.isIrreducible_toRepresentation_of_isAtom hU
  have hXss := X.subtype.isSemisimpleRepresentation_of_injective X.subtype_injective
  obtain ⟨h1, h3⟩ := h U hUirr
  rw [finrank_intertwiningMap_add hC, finrank_intertwiningMap_add hC, hX.1.finrank_intertwiningMap_conjDual,
    Nat.add_left_cancel_iff] at h1
  let i : U.toRepresentation.IntertwiningMap C.toRepresentation :=
    U.subtype.codRestrict C fun x ↦ by rw [U.coe_subtype]; exact hUC x.2
  obtain ⟨x, hx⟩ := @exists_ne _ hUirr.nontrivial 0
  have hi : i ≠ 0 := fun h0 ↦ hx <| Subtype.ext <| by
    have h : (i x : V) = x := (U.subtype.codRestrict_apply_coe C _ x).trans (congrFun U.coe_subtype x)
    rw [← h, h0]
    rfl
  obtain ⟨j, hj⟩ := exists_injective_prod_conjDual hφ hu hε hi h1 (fun hs ↦ hU.1 (key U hUC hs)) fun hs ↦ by
    have := h3 hs
    rw [finrank_intertwiningMap_add hC, Nat.even_add] at this
    exact this.1 (hX.1.even_finrank_intertwiningMap h2 hs)
  -- so `C` contains a copy of the direct sum of `U` and its conjugate dual, which has a form of sign `ε`
  have hle : (C.subtype.comp j).range ≤ C := by
    rintro _ ⟨p, rfl⟩
    change C.subtype (j p) ∈ C
    rw [C.coe_subtype]
    exact (j p).2
  have h0 := key _ hle ((isConjSelfDual_prod_conjDual hφ hu hε _).range _ (C.subtype_injective.comp hj))
  rw [← IntertwiningMap.eq_zero_iff_range_eq_bot] at h0
  exact hx (congrArg Prod.fst (C.subtype_injective.comp hj
    ((congrArg (fun f : IntertwiningMap _ _ ↦ f (x, 0)) h0).trans (map_zero (C.subtype.comp j)).symm)))

end Functoriality
