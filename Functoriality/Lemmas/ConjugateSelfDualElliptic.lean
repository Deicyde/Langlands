/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ConjugateSelfDual
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
import Functoriality.Lemmas.ConjugateSelfDualMultiplicities
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Conjugate self-dual representations with finitely many isometric automorphisms

Let `B` be a conjugate self-dual form of sign `ε` on a semisimple finite-dimensional representation `ρ` of a group `H`,
over an algebraically closed field of characteristic different from two. The automorphisms of `ρ` that preserve `B` form
a group. This group is finite if and only if `ρ` is a direct sum of pairwise nonisomorphic irreducible representations
that are all conjugate self-dual of the same sign `ε` (`IsConjSelfDualForm.finite_isometries_iff_exists_finset`).
Equivalently, every irreducible representation that occurs in `ρ` has multiplicity one and is conjugate self-dual of
sign `ε` (`IsConjSelfDualForm.finite_isometries_iff`).

*Proof.* Suppose that the group is finite. If `Z` is an endomorphism of `ρ` with `B (Z x, y) = -B (x, Z y)`, then the
Cayley transforms `(1 + t Z) (1 - t Z)⁻¹` are isometric automorphisms, for all `t` in `k` with finitely many exceptions.
Two of them are equal, and this implies `Z = 0`. So every endomorphism `T` of `ρ` is equal to its adjoint, because the
difference of `T` and its adjoint is such a `Z`. Then all endomorphisms commute, so the multiplicities are one, and the
orthogonal complement of an irreducible subrepresentation is a complement, because the projection is self-adjoint.
Conversely, if the multiplicities are one, then an automorphism is a scalar `c` on each constituent, and `c² = 1` if it
preserves the form.

For a form that describes a parameter of a unitary group, the group of isometric automorphisms is the centralizer of the
parameter. In this way the result is used for Theorem 6.4, in the file `UnitaryParameters.lean`.
-/

@[expose] public section

open LinearMap (BilinForm)
open Module (finrank)
open Representation (IntertwiningMap)

namespace Functoriality

variable {k H V W : Type*} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {φ : H ≃* H} {u : H} {ε ε' : k} {ρ : Representation k H V} {σ : Representation k H W} {B : BilinForm k V}

/-! ### Subrepresentations -/

/-- The restriction of a conjugate self-dual form to a subrepresentation, if it is nondegenerate, is conjugate self-dual
of the same sign. -/
theorem IsConjSelfDualForm.restrict (hB : IsConjSelfDualForm φ u ε ρ B) (U : Subrepresentation ρ)
    (hU : (B.restrict U.toSubmodule).Nondegenerate) :
    IsConjSelfDualForm φ u ε U.toRepresentation (B.restrict U.toSubmodule) :=
  ⟨hU, fun h x y ↦ hB.apply_apply h x y, fun x y ↦ hB.apply_swap x y⟩

/-- The inclusion of an irreducible subrepresentation is not zero. -/
private theorem subtype_ne_zero (U : Subrepresentation ρ) [hU : U.toRepresentation.IsIrreducible] :
    U.subtype ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx⟩ := @exists_ne _ hU.nontrivial 0
  refine hx (Subtype.ext ?_)
  rw [← congrFun U.coe_subtype x, h0]
  rfl

/-- If the irreducible subrepresentation `U` has multiplicity one, then every homomorphism from `U` to the whole
representation is a multiple of the inclusion. -/
private theorem exists_apply_eq_smul {U : Subrepresentation ρ} [U.toRepresentation.IsIrreducible]
    (h1 : finrank k (U.toRepresentation.IntertwiningMap ρ) = 1) (f : U.toRepresentation.IntertwiningMap ρ) :
    ∃ c : k, ∀ x, f x = c • (x : V) := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ (subtype_ne_zero U)).1 h1 f
  exact ⟨c, fun x ↦ congrArg (c • ·) (congrFun U.coe_subtype x)⟩

/-- An endomorphism of a representation acts by a scalar on every irreducible subrepresentation of multiplicity one. -/
theorem exists_forall_apply_eq_smul_of_finrank_eq_one {U : Subrepresentation ρ} [U.toRepresentation.IsIrreducible]
    (h1 : finrank k (U.toRepresentation.IntertwiningMap ρ) = 1) (f : ρ.IntertwiningMap ρ) :
    ∃ c : k, ∀ x ∈ U, f x = c • x := by
  obtain ⟨c, hc⟩ := exists_apply_eq_smul h1 (f.comp U.subtype)
  exact ⟨c, fun x hx ↦ (congrArg f (congrFun U.coe_subtype ⟨x, hx⟩)).symm.trans (hc ⟨x, hx⟩)⟩

/-- An irreducible subrepresentation of multiplicity one is equal to every subrepresentation that is isomorphic to
it. -/
private theorem eq_of_equiv [FiniteDimensional k V] {U U' : Subrepresentation ρ} [U.toRepresentation.IsIrreducible]
    (h1 : finrank k (U.toRepresentation.IntertwiningMap ρ) = 1) (e : U.toRepresentation.Equiv U'.toRepresentation) :
    U = U' := by
  obtain ⟨c, hc⟩ := exists_apply_eq_smul h1 (U'.subtype.comp e.toIntertwiningMap)
  replace hc (x : U.toSubmodule) : (e x : V) = c • (x : V) := (congrFun U'.coe_subtype (e x)).symm.trans (hc x)
  refine (Subrepresentation.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) e.symm.toLinearEquiv.finrank_eq)).symm
  have h : x = c • (e.symm ⟨x, hx⟩ : V) := by rw [← hc, Representation.Equiv.apply_symm_apply]
  exact h ▸ U.toSubmodule.smul_mem c (e.symm ⟨x, hx⟩).2

/-- Two homomorphisms are equal if they agree on subrepresentations that span the whole space. -/
private theorem ext_of_iSup_eq_top {S : Finset (Subrepresentation ρ)} (hS : ⨆ U ∈ S, U.toSubmodule = ⊤)
    {f g : ρ.IntertwiningMap σ} (h : ∀ U ∈ S, ∀ x ∈ U, f x = g x) : f = g := by
  refine IntertwiningMap.ext (LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ?_))
  rw [← hS]
  exact iSup₂_le fun U hU x hx ↦ h U hU x hx

/-- A finite-dimensional semisimple representation is spanned by finitely many irreducible subrepresentations. -/
private theorem exists_finset_isIrreducible [FiniteDimensional k V] (ρ : Representation k H V)
    [ρ.IsSemisimpleRepresentation] : ∃ S : Finset (Subrepresentation ρ),
      (∀ U ∈ S, U.toRepresentation.IsIrreducible) ∧ ⨆ U ∈ S, U.toSubmodule = ⊤ := by
  classical
  have h := (Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›
  obtain ⟨S, hS⟩ := (isSupFiniteCompact_iff_all_elements_compact.1
    WellFoundedGT.isSupFiniteCompact ⊤).exists_finset_of_le_iSup _ h.ge
  refine ⟨S.image Subtype.val, fun U hU ↦ ?_, top_le_iff.1 (hS.trans (iSup₂_le fun U hU ↦ ?_))⟩
  · obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hU
    exact Representation.isIrreducible_toRepresentation_of_isAtom U.2
  · exact le_iSup₂_of_le U.1 (Finset.mem_image_of_mem _ hU) le_rfl

/-- Suppose that a semisimple representation is spanned by the members of a finite set `S` of pairwise nonisomorphic
irreducible subrepresentations. Then every irreducible subrepresentation is a member of `S` and has multiplicity one. -/
private theorem mem_and_finrank_eq_one [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]
    {S : Finset (Subrepresentation ρ)} (hirr : ∀ U ∈ S, U.toRepresentation.IsIrreducible)
    (hne : ∀ U ∈ S, ∀ U' ∈ S, Nonempty (U.toRepresentation.Equiv U'.toRepresentation) → U = U')
    (hS : ⨆ U ∈ S, U.toSubmodule = ⊤) (U : Subrepresentation ρ) [hU : U.toRepresentation.IsIrreducible] :
    U ∈ S ∧ finrank k (U.toRepresentation.IntertwiningMap ρ) = 1 := by
  have happ (U : Subrepresentation ρ) (x : V) (hx : x ∈ U) : U.subtype ⟨x, hx⟩ = x := congrFun U.coe_subtype ⟨x, hx⟩
  -- a homomorphism from `ρ` to a member of `S` is determined by its restriction to this member
  have hone (U : Subrepresentation ρ) (hU : U ∈ S) : finrank k (U.toRepresentation.IntertwiningMap ρ) = 1 := by
    have hUirr := hirr U hU
    refine le_antisymm ?_ (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, subtype_ne_zero U⟩)
    rw [Representation.finrank_intertwiningMap_comm_of_isSemisimpleRepresentation,
      ← Representation.IsIrreducible.finrank_intertwiningMap_self U.toRepresentation]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (IntertwiningMap.llcomp U.toRepresentation ρ U.toRepresentation).flip U.subtype)
      ((injective_iff_map_eq_zero _).2 fun f hf ↦ ext_of_iSup_eq_top hS fun U' hU' x hx ↦ ?_)
    have hU'irr := hirr U' hU'
    have h0 : f.comp U'.subtype = 0 := by
      by_contra h0
      obtain rfl := hne U' hU' U hU (Representation.IsIrreducible.nonempty_equiv_of_ne_zero _ h0)
      exact h0 hf
    rw [← happ U' x hx]
    exact congrArg (fun f : IntertwiningMap _ _ ↦ f ⟨x, hx⟩) h0
  -- a projection to `U` does not vanish on some member `U'` of `S`, so `U ≃ U'`, hence `U = U'`
  obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection U
  let P' : ρ.IntertwiningMap U.toRepresentation := ⟨P, fun h ↦ LinearMap.ext fun x ↦ Subtype.ext (hPρ h x)⟩
  obtain ⟨U', hU', h0⟩ : ∃ U' ∈ S, P'.comp U'.subtype ≠ 0 := by
    by_contra! h0
    have hP0 : P' = 0 := ext_of_iSup_eq_top hS fun U' hU' x hx ↦ by
      rw [← happ U' x hx]
      exact congrArg (fun f : IntertwiningMap _ _ ↦ f ⟨x, hx⟩) (h0 U' hU')
    obtain ⟨x, hx⟩ := @exists_ne _ hU.nontrivial 0
    exact hx ((hP x).symm.trans (congrArg (fun f : IntertwiningMap _ _ ↦ f (x : V)) hP0))
  have hU'irr := hirr U' hU'
  obtain ⟨e⟩ := Representation.IsIrreducible.nonempty_equiv_of_ne_zero _ h0
  obtain rfl := eq_of_equiv (hone U' hU') e
  exact ⟨hU', hone _ hU'⟩

/-! ### If there are only finitely many isometric automorphisms -/

section Finite

variable [FiniteDimensional k V]

/-- An invertible operator that commutes with a representation, as an automorphism of the representation. -/
private noncomputable def equivOfIsUnit {T : Module.End k V} (hT : IsUnit T) (hρ : ∀ h, Commute (ρ h) T) : ρ.Equiv ρ :=
  .mk (.ofBijective T ((Module.End.isUnit_iff T).1 hT)) fun h ↦ (hρ h).symm.eq

/-- The operator `1 - t Z` is invertible for all but finitely many `t`. -/
private theorem finite_not_isUnit (Z : Module.End k V) : {t : k | ¬ IsUnit (1 - t • Z)}.Finite := by
  refine (Z.finite_spectrum.image fun s ↦ s⁻¹).subset fun t ht ↦ ?_
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (by simp)
  refine ⟨t⁻¹, fun hs ↦ ht ?_, inv_inv t⟩
  have : 1 - t • Z = algebraMap k (Module.End k V) t * (algebraMap k (Module.End k V) t⁻¹ - Z) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel₀ ht0, map_one, Algebra.smul_def]
  rw [this]
  exact (ht0.isUnit.map _).mul hs

/-- If there are only finitely many isometric automorphisms, then a skew-adjoint endomorphism `Z` is zero. -/
private theorem eq_zero_of_finite [Infinite k] (h2 : (2 : k) ≠ 0)
    (hfin : {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite) {Z : Module.End k V}
    (hρ : ∀ h, Commute (ρ h) Z) (hZ : ∀ x y, B (Z x) y = -B x (Z y)) : Z = 0 := by
  -- the Cayley transforms `g = (1 + t Z) (1 - t Z)⁻¹`, for all but finitely many `t`
  have hex (t : k) (ht : t ∈ {t : k | ¬ IsUnit (1 - t • Z)}ᶜ ∩ {t : k | ¬ IsUnit (1 - t • -Z)}ᶜ) :
      ∃ g : ρ.Equiv ρ, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x, g (x - t • Z x) = x + t • Z x := by
    obtain ⟨h₁, h₂⟩ : IsUnit (1 - t • Z) ∧ IsUnit (1 - t • -Z) := by simpa using ht
    let b := equivOfIsUnit h₁ fun h ↦ (Commute.one_right _).sub_right ((hρ h).smul_right t)
    let a := equivOfIsUnit h₂ fun h ↦ (Commute.one_right _).sub_right ((hρ h).neg_right.smul_right t)
    have hb (x : V) : b x = x - t • Z x := rfl
    have ha (x : V) : a x = x + t • Z x := by
      change x - t • -Z x = _
      rw [smul_neg, sub_neg_eq_add]
    refine ⟨b.symm.trans a, fun x y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := b.toLinearEquiv.surjective x
      obtain ⟨y, rfl⟩ := b.toLinearEquiv.surjective y
      change B (a (b.symm (b x))) (a (b.symm (b y))) = B (b x) (b y)
      rw [Representation.Equiv.symm_apply_apply, Representation.Equiv.symm_apply_apply, ha, ha, hb, hb]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hZ]
      ring
    · rw [← hb, ← ha, Representation.Equiv.trans_apply, Representation.Equiv.symm_apply_apply]
  have : Nonempty (ρ.Equiv ρ) := ⟨.refl ρ⟩
  choose! g hg hgt using hex
  -- two different parameters `t` and `t'` give the same isometry
  have hinf := ((finite_not_isUnit Z).union (finite_not_isUnit (-Z))).infinite_compl
  rw [Set.compl_union] at hinf
  obtain ⟨t, ht, t', ht', hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo (f := g)
    (t := {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}) (fun t ht ↦ hg t ht) hfin
  -- it is `-1` on the image of `Z`, hence `1` everywhere
  have h1 (x : V) : g t (Z x) = -Z x := by
    have h1 := hgt t ht x
    have h2 := hgt t' ht' x
    rw [← heq] at h2
    rw [map_sub, map_smul] at h1 h2
    refine smul_right_injective V (sub_ne_zero.2 hne) ?_
    linear_combination (norm := module) h2 - h1
  have h3 (x : V) : g t x = x := by
    have := hgt t ht x
    rwa [map_sub, map_smul, h1, smul_neg, sub_neg_eq_add, add_left_inj] at this
  refine LinearMap.ext fun x ↦ (smul_eq_zero.1 ?_).resolve_left h2
  rw [two_smul]
  nth_rw 1 [← h3 (Z x)]
  rw [h1, neg_add_cancel]

/-- If there are only finitely many isometric automorphisms, then every endomorphism is self-adjoint. -/
private theorem isSelfAdjoint_of_finite [Infinite k] (h2 : (2 : k) ≠ 0) (hB : IsConjSelfDualForm φ u ε ρ B)
    (hfin : {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite) {T : Module.End k V}
    (hρ : ∀ h, Commute (ρ h) T) (x y : V) : B (T x) y = B x (T y) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · simp [Subsingleton.elim x 0]
  -- the adjoint `T'` of `T` is an endomorphism of the representation
  let T' := B.leftAdjointOfNondegenerate hB.nondegenerate T
  have hT' (x y : V) : B (T' x) y = B x (T y) :=
    B.isAdjointPairLeftAdjointOfNondegenerate hB.nondegenerate T x y
  have hT'ρ (h : H) : Commute (ρ h) T' := LinearMap.ext fun x ↦ sub_eq_zero.1 <| hB.nondegenerate.1 _ fun y ↦ by
    obtain ⟨y, rfl⟩ : ∃ y', ρ (φ h) y' = y := ⟨_, ρ.self_inv_apply (φ h) y⟩
    rw [map_sub, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hB.apply_apply, hT', hT',
      ← mul_apply_eq_comp T, ← (hρ _).eq, mul_apply_eq_comp, hB.apply_apply, sub_self]
  -- the adjoint of `T'` is `T`, so `T - T'` is skew-adjoint
  have hTT' (x y : V) : B (T x) y = B x (T' y) := by
    refine mul_left_cancel₀ hB.sign_ne_zero ?_
    rw [← hB.apply_swap, ← hB.apply_swap, hT', ← mul_apply_eq_comp, (hρ u).eq, mul_apply_eq_comp]
  have h0 : T - T' = 0 := eq_zero_of_finite h2 hfin (fun h ↦ (hρ h).sub_right (hT'ρ h)) fun x y ↦ by
    simp only [LinearMap.sub_apply, map_sub, hTT', hT']
    ring
  rw [hTT', ← sub_eq_zero.1 h0]

/-- If there are only finitely many isometric automorphisms, then the form is nondegenerate on every irreducible
subrepresentation, and its multiplicity is one. -/
private theorem nondegenerate_and_finrank_eq_one [IsAlgClosed k] [ρ.IsSemisimpleRepresentation] (h2 : (2 : k) ≠ 0)
    (hB : IsConjSelfDualForm φ u ε ρ B) (hfin : {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite)
    (U : Subrepresentation ρ) [U.toRepresentation.IsIrreducible] :
    (B.restrict U.toSubmodule).Nondegenerate ∧ finrank k (U.toRepresentation.IntertwiningMap ρ) = 1 := by
  have := IsAlgClosed.instInfinite (K := k)
  have hself {T : Module.End k V} (hρ : ∀ h, Commute (ρ h) T) := isSelfAdjoint_of_finite h2 hB hfin hρ
  -- an equivariant projection `Q` to `U`
  obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection U
  let Q : Module.End k V := U.toSubmodule.subtype ∘ₗ P
  have hQρ (h : H) : Commute (ρ h) Q := LinearMap.ext fun x ↦ (hPρ h x).symm
  have hQ (x : V) : Q x ∈ U.toSubmodule := (P x).2
  have hQU (x : U.toSubmodule) : Q x = x := congrArg Subtype.val (hP x)
  refine ⟨.ofSeparatingLeft fun x hx ↦ Subtype.ext (hB.nondegenerate.1 _ fun y ↦ ?_),
    finrank_eq_one_iff'.2 ⟨U.subtype, subtype_ne_zero U, fun f ↦ ?_⟩⟩
  · rw [← hQU x, hself hQρ]
    exact hx ⟨Q y, hQ y⟩
  · -- a homomorphism `f` maps `U` to itself, because `F = f P` satisfies `F Q = F`, so `Q F = F` by adjunction
    let F : Module.End k V := f.toLinearMap ∘ₗ P
    have hFρ (h : H) : Commute (ρ h) F := LinearMap.ext fun x ↦ by
      change ρ h (f (P x)) = f (P (ρ h x))
      rw [← IntertwiningMap.isIntertwining]
      exact congrArg f (Subtype.ext (hPρ h x).symm)
    have hFQ (x : V) : F (Q x) = F x := congrArg f (hP (P x))
    have hf (x : U.toSubmodule) : f x ∈ U.toSubmodule := by
      have : Q (F x) = F x := sub_eq_zero.1 <| hB.nondegenerate.2 _ fun y ↦ by
        rw [map_sub, ← hself hQρ, ← hself hFρ, hFQ, hself hFρ, sub_self]
      rw [← hP x]
      exact this ▸ hQ _
    obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := U.toRepresentation)
      (f.codRestrict U hf).toLinearMap ((f.codRestrict U hf).isIntertwining _ _)
    refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    exact (congrArg (c • ·) (congrFun U.coe_subtype x)).trans
      ((congrArg Subtype.val (hc x)).symm.trans (f.codRestrict_apply_coe U hf x))

end Finite

/-! ### If the multiplicities are one -/

variable [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]

/-- Let `U` be an irreducible subrepresentation of multiplicity one in the semisimple representation `ρ`. If `U` is
conjugate self-dual of some sign, then every conjugate self-dual form on `ρ` of sign `ε` restricts to a conjugate
self-dual form on `U` of sign `ε`. -/
theorem IsConjSelfDualForm.restrict_of_finrank_eq_one (hB : IsConjSelfDualForm φ u ε ρ B) {U : Subrepresentation ρ}
    [U.toRepresentation.IsIrreducible] (h1 : finrank k (U.toRepresentation.IntertwiningMap ρ) = 1)
    (hU : IsConjSelfDual φ u ε' U.toRepresentation) :
    IsConjSelfDualForm φ u ε U.toRepresentation (B.restrict U.toSubmodule) := by
  obtain ⟨b, hb⟩ := hU
  obtain ⟨c, hc, h⟩ := hB.exists_bilinForm_intertwiningMap hb
  have hc0 : c U.subtype U.subtype ≠ 0 := fun h0 ↦ subtype_ne_zero U <| hc.1 _ fun g ↦ by
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ (subtype_ne_zero U)).1 h1 g
    rw [map_smul, h0, smul_zero]
  refine hB.restrict U (.ofSeparatingLeft fun x hx ↦ hb.nondegenerate.1 _ fun y ↦ ?_)
  have hxy := h U.subtype U.subtype x y
  rw [U.coe_subtype] at hxy
  exact (mul_eq_zero.1 (hxy.symm.trans (hx y))).resolve_left hc0

/-- If all irreducible subrepresentations have multiplicity one and are conjugate self-dual, then there are only
finitely many isometric automorphisms. -/
private theorem finite_of_forall (hB : IsConjSelfDualForm φ u ε ρ B)
    (h : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      finrank k (U.toRepresentation.IntertwiningMap ρ) = 1 ∧ IsConjSelfDual φ u ε U.toRepresentation) :
    {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite := by
  classical
  obtain ⟨S, hSirr, hS⟩ := exists_finset_isIrreducible ρ
  -- an isometric automorphism is `1` or `-1` on each constituent
  have hsign (g : ρ.Equiv ρ) (hg : ∀ x y, B (g x) (g y) = B x y) (U : Subrepresentation ρ) (hU : U ∈ S) :
      (∀ x ∈ U, g x = x) ∨ ∀ x ∈ U, g x = -x := by
    have hUirr := hSirr U hU
    obtain ⟨h1, hε⟩ := h U hUirr
    obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul_of_finrank_eq_one h1 g.toIntertwiningMap
    have := hUirr.nontrivial
    obtain ⟨x, y, hxy⟩ := BilinForm.exists_apply_eq_one_of_ne_zero
      (hB.restrict_of_finrank_eq_one h1 hε).nondegenerate.ne_zero
    have hcc : c * c = 1 := by
      have := hg x y
      rw [show g x = c • (x : V) from hc x x.2, show g y = c • (y : V) from hc y y.2, map_smul, map_smul,
        LinearMap.smul_apply, show B x y = 1 from hxy] at this
      simpa using this
    rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
    · exact .inl fun x hx ↦ (hc x hx).trans (one_smul k x)
    · exact .inr fun x hx ↦ (hc x hx).trans (by rw [neg_smul, one_smul])
  -- so it is determined by the set of the constituents on which it is `1`
  refine Set.Finite.of_injOn (f := fun g : ρ.Equiv ρ ↦ S.filter fun U ↦ ∀ x ∈ U, g x = x) (t := ↑S.powerset)
    (fun g _ ↦ Finset.mem_coe.2 (Finset.mem_powerset.2 (S.filter_subset _))) (fun g hg g' hg' heq ↦ ?_)
    S.powerset.finite_toSet
  have hext : g.toIntertwiningMap = g'.toIntertwiningMap := by
    refine ext_of_iSup_eq_top hS fun U hU x hx ↦ ?_
    have hiff : (∀ x ∈ U, g x = x) ↔ ∀ x ∈ U, g' x = x := by simpa [hU] using Finset.ext_iff.1 heq U
    change g x = g' x
    rcases hsign g hg U hU with h1 | h1
    · rw [h1 x hx, hiff.1 h1 x hx]
    · rcases hsign g' hg' U hU with h2 | h2
      · rw [h2 x hx, hiff.2 h2 x hx]
      · rw [h1 x hx, h2 x hx]
  exact Representation.Equiv.ext (congrArg (fun f : IntertwiningMap ρ ρ ↦ (f : V → V)) hext)

/-! ### The criterion -/

/-- **When a conjugate self-dual form has only finitely many isometric automorphisms.** Let `B` be a conjugate self-dual
form of sign `ε` on a semisimple finite-dimensional representation `ρ` over an algebraically closed field of
characteristic different from two. The automorphisms of `ρ` that preserve `B` form a finite group if and only if every
irreducible subrepresentation has multiplicity one in `ρ` and is conjugate self-dual of sign `ε`. -/
theorem IsConjSelfDualForm.finite_isometries_iff (h2 : (2 : k) ≠ 0) (hB : IsConjSelfDualForm φ u ε ρ B) :
    {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite ↔
      ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
        finrank k (U.toRepresentation.IntertwiningMap ρ) = 1 ∧ IsConjSelfDual φ u ε U.toRepresentation := by
  refine ⟨fun hfin U hU ↦ ?_, finite_of_forall hB⟩
  obtain ⟨hnd, h1⟩ := nondegenerate_and_finrank_eq_one h2 hB hfin U
  exact ⟨h1, _, hB.restrict U hnd⟩

/-- The criterion of `IsConjSelfDualForm.finite_isometries_iff` in terms of a decomposition: there are only finitely
many isometric automorphisms if and only if `ρ` is the direct sum of finitely many irreducible subrepresentations that
are pairwise nonisomorphic and all conjugate self-dual of the sign `ε` of the form. -/
theorem IsConjSelfDualForm.finite_isometries_iff_exists_finset (h2 : (2 : k) ≠ 0)
    (hB : IsConjSelfDualForm φ u ε ρ B) :
    {g : ρ.Equiv ρ | ∀ x y, B (g x) (g y) = B x y}.Finite ↔
      ∃ S : Finset (Subrepresentation ρ),
        (∀ U ∈ S, U.toRepresentation.IsIrreducible ∧ IsConjSelfDual φ u ε U.toRepresentation) ∧
          (∀ U ∈ S, ∀ U' ∈ S, Nonempty (U.toRepresentation.Equiv U'.toRepresentation) → U = U') ∧
            iSupIndep (fun U : S ↦ U.1.toSubmodule) ∧ ⨆ U ∈ S, U.toSubmodule = ⊤ := by
  refine ⟨fun hfin ↦ ?_, fun ⟨S, hS, hne, _, htop⟩ ↦ finite_of_forall hB fun U hU ↦ ?_⟩
  · rw [hB.finite_isometries_iff h2] at hfin
    obtain ⟨S, hS, htop⟩ := exists_finset_isIrreducible ρ
    have hne (U : Subrepresentation ρ) (hU : U ∈ S) (U' : Subrepresentation ρ) (_ : U' ∈ S)
        (h : Nonempty (U.toRepresentation.Equiv U'.toRepresentation)) : U = U' :=
      have := hS U hU
      h.elim (eq_of_equiv (hfin U this).1)
    have (U : S) : U.1.toRepresentation.IsIrreducible := hS U U.2
    refine ⟨S, fun U hU ↦ ⟨hS U hU, (hfin U (hS U hU)).2⟩, hne, ?_, htop⟩
    refine (Representation.iSupIndep_isotypicComponent (ρ := ρ) (σ := fun U : S ↦ U.1.toRepresentation)
      fun U U' h ↦ Subtype.ext (hne U U.2 U' U'.2 h)).mono fun U x hx ↦ ?_
    have := Representation.apply_mem_isotypicComponent U.1.subtype ⟨x, hx⟩
    rwa [U.1.coe_subtype] at this
  · obtain ⟨hUS, h1⟩ := mem_and_finrank_eq_one (fun U hU ↦ (hS U hU).1) hne htop U
    exact ⟨h1, (hS U hUS).2⟩

end Functoriality
