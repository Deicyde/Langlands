/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Irreducible.Dual
import TauCeti.RingTheory.Nilpotent.PolynomialRoot

/-!
# Conjugate self-dual representations and their signs

Let `Λ` be a subgroup of index two in a group `Γ`, and let `s` be an element of `Γ` outside `Λ`. A representation `ρ`
of `Λ` has the conjugate `h ↦ ρ (s h s⁻¹)`, and `ρ` is conjugate self-dual if it is isomorphic to the dual of its
conjugate. Such an isomorphism is a nondegenerate bilinear form `B` with `B (ρ (h) x, ρ (s h s⁻¹) y) = B (x, y)`. The
form is conjugate self-dual of sign `ε` if moreover `B (y, ρ (s²) x) = ε B (x, y)`.

This file develops the theory of these forms. It only uses the automorphism `φ h = s h s⁻¹` of `Λ` and the element
`u = s²`, which satisfy `φ (φ h) = u h u⁻¹` and `φ u = u`. So all statements are for a group `H` with an automorphism
`φ` and an element `u`. If `φ = 1` and `u = 1`, then one gets the orthogonal representations (`ε = 1`) and the
symplectic representations (`ε = -1`).

## Main results

* `isConjSelfDual_one_or_neg_one`, `IsConjSelfDual.sign_unique`: an irreducible representation that is isomorphic to
  its conjugate dual has a form of sign `1` or of sign `-1`, but not both. This is Schur's lemma.
* `IsConjSelfDualForm.exists_equiv_isometry`: isomorphic representations with forms of the same sign are isomorphic by
  an isometry. They need not be semisimple: if `g` is an isomorphism, then `a = g* g` commutes with the
  representation, and it has a square root `b` that is a polynomial in `a`, so `g b⁻¹` is an isometry.
* `isConjSelfDual_prod_conjDual`: the sum of any representation and its conjugate dual has a form of every sign.
* `isConjSelfDual_conjNormal_iff`: the sign does not depend on the choice of `s`.

The criterion for the existence of a form is in the file `ConjugateSelfDualMultiplicities.lean`. These statements are
used for Theorem 6.4, where the forms describe the parameters of unitary groups.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace Functoriality

variable {k H V W : Type*} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-! ### Definitions -/

/-- The conjugate dual of a representation `ρ` with respect to an automorphism `φ` of the group: the dual of the
representation `h ↦ ρ (φ h)`. -/
def conjDual (φ : H ≃* H) (ρ : Representation k H V) : Representation k H (Module.Dual k V) :=
  Representation.dual (ρ.comp φ.toMonoidHom)

/-- The bilinear form `B` on the space of `ρ` is conjugate self-dual of sign `ε`: it is nondegenerate, it satisfies
`B (ρ (h) x, ρ (φ (h)) y) = B (x, y)` for all `h`, and exchanging the variables gives `B (y, ρ (u) x) = ε B (x, y)`. In
the main example, `φ` is the conjugation by an element `s` of a larger group, and `u = s²`. -/
structure IsConjSelfDualForm (φ : H ≃* H) (u : H) (ε : k) (ρ : Representation k H V) (B : BilinForm k V) : Prop where
  /-- The form is nondegenerate. -/
  nondegenerate : B.Nondegenerate
  /-- The form is invariant if `h` acts on the first variable and `φ h` acts on the second variable. -/
  apply_apply (h : H) (x y : V) : B (ρ h x) (ρ (φ h) y) = B x y
  /-- Exchanging the variables, and letting `u` act on one of them, multiplies the form by the sign `ε`. -/
  apply_swap (x y : V) : B y (ρ u x) = ε * B x y

/-- The representation `ρ` is conjugate self-dual of sign `ε`: there is a conjugate self-dual form of sign `ε`. -/
def IsConjSelfDual (φ : H ≃* H) (u : H) (ε : k) (ρ : Representation k H V) : Prop :=
  ∃ B : BilinForm k V, IsConjSelfDualForm φ u ε ρ B

variable {φ : H ≃* H} {u : H} {ε ε' : k} {ρ : Representation k H V} {σ : Representation k H W} {B : BilinForm k V}

/-- The conjugate dual acts by `(h ℓ) (x) = ℓ (ρ (φ h)⁻¹ x)`. -/
@[simp]
theorem conjDual_apply_apply (φ : H ≃* H) (ρ : Representation k H V) (h : H) (ℓ : Module.Dual k V) (x : V) :
    conjDual φ ρ h ℓ x = ℓ (ρ (φ h)⁻¹ x) := by
  rw [← map_inv]
  exact Representation.dual_apply_apply _ h ℓ x

/-! ### Isomorphisms and direct sums -/

/-- An isomorphism of representations carries a conjugate self-dual form to one of the same sign. -/
theorem IsConjSelfDualForm.congr (hB : IsConjSelfDualForm φ u ε ρ B) (e : ρ.Equiv σ) :
    IsConjSelfDualForm φ u ε σ (BilinForm.congr e.toLinearEquiv B) where
  nondegenerate := hB.nondegenerate.congr _
  apply_apply h x y := by
    have he (h : H) (x : W) : e.symm (σ h x) = ρ h (e.symm x) := e.symm.toIntertwiningMap.isIntertwining _ _ h x
    exact (congrArg₂ (fun a b ↦ B a b) (he h x) (he (φ h) y)).trans (hB.apply_apply h _ _)
  apply_swap x y := by
    have he (h : H) (x : W) : e.symm (σ h x) = ρ h (e.symm x) := e.symm.toIntertwiningMap.isIntertwining _ _ h x
    exact (congrArg (B _) (he u x)).trans (hB.apply_swap _ _)

/-- The orthogonal sum of two conjugate self-dual forms of sign `ε` is conjugate self-dual of sign `ε`. -/
theorem IsConjSelfDualForm.prod {C : BilinForm k W} (hB : IsConjSelfDualForm φ u ε ρ B)
    (hC : IsConjSelfDualForm φ u ε σ C) :
    IsConjSelfDualForm φ u ε (ρ.prod σ) (B.compl₁₂ (LinearMap.fst k V W) (LinearMap.fst k V W) +
      C.compl₁₂ (LinearMap.snd k V W) (LinearMap.snd k V W)) where
  nondegenerate := by
    refine ⟨fun x hx ↦ Prod.ext ?_ ?_, fun y hy ↦ Prod.ext ?_ ?_⟩
    · exact hB.nondegenerate.1 _ fun y ↦ by simpa using hx (y, 0)
    · exact hC.nondegenerate.1 _ fun y ↦ by simpa using hx (0, y)
    · exact hB.nondegenerate.2 _ fun x ↦ by simpa using hy (x, 0)
    · exact hC.nondegenerate.2 _ fun x ↦ by simpa using hy (0, x)
  apply_apply h x y := by simp [hB.apply_apply, hC.apply_apply]
  apply_swap x y := by simp [hB.apply_swap, hC.apply_swap, mul_add]

/-- A representation that is isomorphic to a conjugate self-dual one is conjugate self-dual of the same sign. -/
theorem IsConjSelfDual.congr (hρ : IsConjSelfDual φ u ε ρ) (e : ρ.Equiv σ) : IsConjSelfDual φ u ε σ :=
  hρ.elim fun _ hB ↦ ⟨_, hB.congr e⟩

/-- The direct sum of two conjugate self-dual representations of sign `ε` is conjugate self-dual of sign `ε`. -/
theorem IsConjSelfDual.prod (hρ : IsConjSelfDual φ u ε ρ) (hσ : IsConjSelfDual φ u ε σ) :
    IsConjSelfDual φ u ε (ρ.prod σ) :=
  hρ.elim fun _ hB ↦ hσ.elim fun _ hC ↦ ⟨_, hB.prod hC⟩

/-- The direct sum of a representation and its conjugate dual has a conjugate self-dual form of each sign `ε = ±1`. -/
theorem isConjSelfDual_prod_conjDual (hφ : ∀ h, φ (φ h) = u * h * u⁻¹) (hu : φ u = u) (hε : ε * ε = 1)
    (ρ : Representation k H V) : IsConjSelfDual φ u ε (ρ.prod (conjDual φ ρ)) := by
  -- the form `((x, ℓ), (y, m)) ↦ ℓ (y) + ε m (ρ (u) x)`
  let B : BilinForm k (V × Module.Dual k V) :=
    LinearMap.id.compl₁₂ (LinearMap.snd k V _) (LinearMap.fst k V _) +
      ε • (Module.Dual.eval k V).compl₁₂ (ρ u ∘ₗ LinearMap.fst k V _) (LinearMap.snd k V _)
  have hB (p q : V × Module.Dual k V) : B p q = p.2 q.1 + ε * q.2 (ρ u p.1) := by simp [B]
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  refine ⟨B, ⟨fun p hp ↦ Prod.ext ?_ (LinearMap.ext fun y ↦ ?_),
    fun q hq ↦ Prod.ext ?_ (LinearMap.ext fun x ↦ ?_)⟩, fun h p q ↦ ?_, fun p q ↦ ?_⟩
  · have h0 : ρ u p.1 = 0 := (Module.forall_dual_apply_eq_zero_iff k _).1 fun m ↦ by simpa [hB, hε0] using hp (0, m)
    rw [← ρ.inv_self_apply u p.1, h0, map_zero]
    rfl
  · simpa [hB] using hp (y, 0)
  · exact (Module.forall_dual_apply_eq_zero_iff k _).1 fun m ↦ by simpa [hB] using hq (0, m)
  · simpa [hB, hε0, ρ.self_inv_apply] using hq (ρ u⁻¹ x, 0)
  · have h1 : (φ (φ h))⁻¹ * u * h = u := by rw [hφ]; group
    simp only [hB, Representation.prod_apply_apply, conjDual_apply_apply, ρ.inv_self_apply]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, h1]
  · simp only [hB, Representation.prod_apply_apply, conjDual_apply_apply, hu, ρ.inv_self_apply]
    rw [mul_add, ← mul_assoc, hε, one_mul, add_comm]

/-! ### Independence of choices -/

/-- If one replaces the automorphism `φ` by `h ↦ h₀ φ (h) h₀⁻¹` and the element `u` by `h₀ φ (h₀) u`, then the
representations of sign `ε` remain the same. -/
theorem IsConjSelfDual.of_conj (hρ : IsConjSelfDual φ u ε ρ) {φ' : H ≃* H} {u' : H} (h₀ : H)
    (hφ' : ∀ h, φ' h = h₀ * φ h * h₀⁻¹) (hu' : u' = h₀ * φ h₀ * u) : IsConjSelfDual φ' u' ε ρ := by
  obtain ⟨B, hB⟩ := hρ
  -- the form `B (x, ρ (h₀)⁻¹ y)`
  refine ⟨B.compl₂ (ρ h₀⁻¹), ⟨fun x hx ↦ hB.nondegenerate.1 x fun y ↦ ?_, fun y hy ↦ ?_⟩, fun h x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa using hx (ρ h₀ y)
  · rw [← ρ.self_inv_apply h₀ y, hB.nondegenerate.2 (ρ h₀⁻¹ y) hy, map_zero]
  · rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, ← hB.apply_apply h x (ρ h₀⁻¹ y), ← mul_apply_eq_comp (ρ _),
      ← mul_apply_eq_comp (ρ _), ← map_mul, ← map_mul, hφ']
    congr 3
    group
  · rw [LinearMap.compl₂_apply, LinearMap.compl₂_apply, ← hB.apply_swap, ← hB.apply_apply h₀ (ρ h₀⁻¹ y),
      ρ.self_inv_apply, ← mul_apply_eq_comp (ρ _), ← mul_apply_eq_comp (ρ _), ← map_mul, ← map_mul, hu']
    congr 3
    group

section IndexTwo

variable {Γ : Type*} [Group Γ] {Λ : Subgroup Γ} [Λ.Normal] {s : Γ} {u : Λ}

/-- The square of the conjugation by `s` on a normal subgroup is the conjugation by `u = s²`. -/
theorem conjNormal_conjNormal_apply (hu : (u : Γ) = s * s) (h : Λ) :
    MulAut.conjNormal s (MulAut.conjNormal s h) = u * h * u⁻¹ :=
  Subtype.ext (by simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, hu]; group)

/-- The conjugation by `s` fixes `u = s²`. -/
theorem conjNormal_apply_self (hu : (u : Γ) = s * s) : MulAut.conjNormal s u = u :=
  Subtype.ext (by simp only [MulAut.conjNormal_apply, hu]; group)

/-- For a subgroup `Λ` of index two, the sign of a conjugate self-dual representation of `Λ` does not depend on the
choice of the element `s` outside `Λ` that defines the conjugate. -/
theorem isConjSelfDual_conjNormal_iff (hΛ : Λ.index = 2) {s' : Γ} {u' : Λ} (hs : s ∉ Λ) (hs' : s' ∉ Λ)
    (hu : (u : Γ) = s * s) (hu' : (u' : Γ) = s' * s') {ρ : Representation k Λ V} :
    IsConjSelfDual (MulAut.conjNormal s) u ε ρ ↔ IsConjSelfDual (MulAut.conjNormal s') u' ε ρ := by
  have key {s s' : Γ} {u u' : Λ} (hs : s ∉ Λ) (hs' : s' ∉ Λ) (hu : (u : Γ) = s * s) (hu' : (u' : Γ) = s' * s')
      (h : IsConjSelfDual (MulAut.conjNormal s) u ε ρ) : IsConjSelfDual (MulAut.conjNormal s') u' ε ρ := by
    have hmem : s' * s⁻¹ ∈ Λ := (Subgroup.mul_mem_iff_of_index_two hΛ).2 (by simp [hs, hs'])
    refine h.of_conj ⟨s' * s⁻¹, hmem⟩ (fun h ↦ Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    · simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, hu, hu']
      group
  exact ⟨key hs hs' hu hu', key hs' hs hu' hu⟩

end IndexTwo

/-! ### Schur's lemma: the sign of an irreducible representation -/

/-- The conjugate dual of a finite-dimensional irreducible representation is irreducible. -/
instance conjDual.isIrreducible [FiniteDimensional k V] [ρ.IsIrreducible] : (conjDual φ ρ).IsIrreducible :=
  ((MulEquiv.isIrreducible_comp_equiv_iff φ ρ).2 ‹_›).dual

/-- A representation with a conjugate self-dual form is isomorphic to its conjugate dual. -/
theorem IsConjSelfDual.nonempty_equiv [FiniteDimensional k V] (hρ : IsConjSelfDual φ u ε ρ) :
    Nonempty (ρ.Equiv (conjDual φ ρ)) := by
  obtain ⟨B, hB⟩ := hρ
  refine ⟨.mk (B.toDual hB.nondegenerate) fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  change B (ρ g x) y = conjDual φ ρ g (B x) y
  rw [conjDual_apply_apply, ← hB.apply_apply g x, ρ.self_inv_apply]

/-- **Schur's lemma for conjugate self-dual forms.** On a finite-dimensional irreducible representation over an
algebraically closed field, a bilinear form `C` with `C (ρ (h) x, ρ (φ (h)) y) = C (x, y)` is a multiple of any
nondegenerate form with this property. -/
theorem exists_eq_mul_of_invariant [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible] (hB : B.Nondegenerate)
    (h : ∀ h x y, B (ρ h x) (ρ (φ h) y) = B x y) {C : BilinForm k V} (hC : ∀ h x y, C (ρ h x) (ρ (φ h) y) = C x y) :
    ∃ c : k, ∀ x y, C x y = c * B x y := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ)
    (C.symmCompOfNondegenerate B hB) fun g x ↦ sub_eq_zero.1 <| hB.1 _ fun y ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, BilinForm.symmCompOfNondegenerate_left_apply,
        ← ρ.self_inv_apply (φ g) y, h, hC, BilinForm.symmCompOfNondegenerate_left_apply]
  exact ⟨c, fun x y ↦ by
    rw [← BilinForm.symmCompOfNondegenerate_left_apply C hB, hc, map_smul, LinearMap.smul_apply, smul_eq_mul]⟩

/-- An irreducible representation that is isomorphic to its conjugate dual is conjugate self-dual of sign `1` or `-1`.
The representation is finite-dimensional over an algebraically closed field of any characteristic. -/
theorem isConjSelfDual_one_or_neg_one [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible]
    (hφ : ∀ h, φ (φ h) = u * h * u⁻¹) (hu : φ u = u) (e : ρ.Equiv (conjDual φ ρ)) :
    IsConjSelfDual φ u 1 ρ ∨ IsConjSelfDual φ u (-1) ρ := by
  have := Representation.IsIrreducible.nontrivial (ρ := ρ) ‹_›
  let B : BilinForm k V := e.toLinearMap
  have hB : B.Nondegenerate := .ofSeparatingLeft fun x hx ↦
    (map_eq_zero_iff e.toLinearEquiv e.toLinearEquiv.injective).1 (LinearMap.ext hx)
  have hinv (g : H) (x y : V) : B (ρ g x) (ρ (φ g) y) = B x y := by
    have := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining _ _ g x) (ρ (φ g) y)
    rwa [conjDual_apply_apply, ρ.inv_self_apply] at this
  -- the form `(x, y) ↦ B (y, ρ (u) x)` has the same invariance, hence it is a multiple of `B`
  obtain ⟨c, hc⟩ := exists_eq_mul_of_invariant hB hinv (C := B.flip.compLeft (ρ u)) fun g x y ↦ by
    change B (ρ (φ g) y) (ρ u (ρ g x)) = B y (ρ u x)
    have h1 : u * g = φ (φ g) * u := by rw [hφ]; group
    rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp, hinv]
  replace hc (x y : V) : B y (ρ u x) = c * B x y := hc x y
  -- doing this twice gives back `B`
  obtain ⟨x, y, hxy⟩ := BilinForm.exists_apply_eq_one_of_ne_zero hB.ne_zero
  have hcc : c * c = 1 := by
    have := hinv u x y
    rwa [hu, hc, hc, hxy, mul_one] at this
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
  exacts [.inl ⟨B, hB, hinv, hc⟩, .inr ⟨B, hB, hinv, hc⟩]

/-- An irreducible representation is conjugate self-dual of at most one sign. -/
theorem IsConjSelfDual.sign_unique [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible]
    (h : IsConjSelfDual φ u ε ρ) (h' : IsConjSelfDual φ u ε' ρ) : ε = ε' := by
  have := Representation.IsIrreducible.nontrivial (ρ := ρ) ‹_›
  obtain ⟨B, hB⟩ := h
  obtain ⟨C, hC⟩ := h'
  obtain ⟨c, hc⟩ := exists_eq_mul_of_invariant hB.nondegenerate hB.apply_apply hC.apply_apply
  obtain ⟨x, y, hxy⟩ := BilinForm.exists_apply_eq_one_of_ne_zero hC.nondegenerate.ne_zero
  have h1 := hC.apply_swap x y
  rwa [hc, hB.apply_swap, mul_left_comm, ← hc, hxy, mul_one, mul_one] at h1

/-- An irreducible representation is isomorphic to its conjugate dual if and only if it is conjugate self-dual of sign
`1` or `-1`. By `IsConjSelfDual.sign_unique` the sign is unique, and the two signs differ unless the characteristic is
two. -/
theorem nonempty_equiv_conjDual_iff [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible]
    (hφ : ∀ h, φ (φ h) = u * h * u⁻¹) (hu : φ u = u) :
    Nonempty (ρ.Equiv (conjDual φ ρ)) ↔ IsConjSelfDual φ u 1 ρ ∨ IsConjSelfDual φ u (-1) ρ :=
  ⟨fun ⟨e⟩ ↦ isConjSelfDual_one_or_neg_one hφ hu e, fun h ↦ h.elim (·.nonempty_equiv) (·.nonempty_equiv)⟩

/-! ### Uniqueness of the form up to isometry -/

/-- The sign of a conjugate self-dual form on a nonzero space is not zero. -/
theorem IsConjSelfDualForm.sign_ne_zero [Nontrivial V] (hB : IsConjSelfDualForm φ u ε ρ B) : ε ≠ 0 := by
  rintro rfl
  obtain ⟨x, y, hxy⟩ := BilinForm.exists_apply_eq_one_of_ne_zero hB.nondegenerate.ne_zero
  have := hB.apply_swap (ρ u⁻¹ y) x
  rw [ρ.self_inv_apply, hxy, zero_mul] at this
  exact one_ne_zero this

open Polynomial in
/-- **Isomorphic representations with conjugate self-dual forms of the same sign are isometric.** Let `B` and `C` be
conjugate self-dual forms of the same sign on finite-dimensional representations `ρ` and `σ`, over an algebraically
closed field of characteristic different from two. If `ρ` and `σ` are isomorphic, then there is an isomorphism that
carries `B` to `C`. The representations need not be semisimple. -/
theorem IsConjSelfDualForm.exists_equiv_isometry [IsAlgClosed k] [FiniteDimensional k V] (h2 : (2 : k) ≠ 0)
    {C : BilinForm k W} (hB : IsConjSelfDualForm φ u ε ρ B) (hC : IsConjSelfDualForm φ u ε σ C) (e : ρ.Equiv σ) :
    ∃ g : ρ.Equiv σ, ∀ x y, C (g x) (g y) = B x y := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨e, fun x y ↦ by simp [Subsingleton.elim x 0]⟩
  have he (g : H) (x : V) : e.toLinearEquiv (ρ g x) = σ g (e.toLinearEquiv x) :=
    e.toIntertwiningMap.isIntertwining _ _ g x
  -- the operator `A` that compares `B` with the pullback of `C`; it is self-adjoint and commutes with `ρ`
  let A : Module.End k V := (C.comp e.toLinearEquiv e.toLinearEquiv).symmCompOfNondegenerate B hB.nondegenerate
  have hA (x y : V) : B (A x) y = C (e.toLinearEquiv x) (e.toLinearEquiv y) :=
    BilinForm.symmCompOfNondegenerate_left_apply _ hB.nondegenerate y x
  have hAself : LinearMap.IsAdjointPair B B A A := fun x y ↦ by
    refine mul_left_cancel₀ hB.sign_ne_zero ?_
    rw [← hB.apply_swap x (A y), hA, hA, he, hC.apply_swap]
  have hAρ (g : H) : Commute (ρ g) A := LinearMap.ext fun x ↦ sub_eq_zero.1 <| hB.nondegenerate.1 _ fun y ↦ by
    obtain ⟨y, rfl⟩ : ∃ y', ρ (φ g) y' = y := ⟨_, ρ.self_inv_apply (φ g) y⟩
    rw [map_sub, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hB.apply_apply, hA, hA, he, he,
      hC.apply_apply, sub_self]
  have hAunit : IsUnit A := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun x hx ↦ e.toLinearEquiv.map_eq_zero_iff.1 <| hC.nondegenerate.1 _ fun w ↦ ?_
    rw [← e.toLinearEquiv.apply_symm_apply w, ← hA, hx, map_zero, LinearMap.zero_apply]
  -- a square root of `A` that is a polynomial in `A`
  obtain ⟨q, hq⟩ := (Algebra.IsIntegral.isIntegral (R := k) A).exists_aeval_pow_eq hAunit (n := 2)
    (by exact_mod_cast h2)
  have hself : LinearMap.IsAdjointPair B B (aeval A q) (aeval A q) := hAself.aeval q
  have hunit : IsUnit (aeval A q) := (isUnit_pow_iff two_ne_zero).1 (by rwa [hq])
  let c : ρ.Equiv ρ := .mk (.ofBijective (aeval A q) ((Module.End.isUnit_iff _).1 hunit)) fun g ↦
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k A) (hAρ g)).symm.eq
  have hc (x y : V) : B (c x) (c y) = C (e x) (e y) := by
    refine Eq.trans ?_ (hA x y)
    rw [← hq, pow_two, mul_apply_eq_comp, hself]
    rfl
  exact ⟨c.symm.trans e, fun x y ↦ by simp [← hc]⟩

end Functoriality
