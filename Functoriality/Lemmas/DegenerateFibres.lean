/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Two degenerating families of subschemes of projective space

In `ℙ⁵` with homogeneous coordinates `[A : B : C : D : E : H]`, the closure of the set of all points
`[1 : u : a : a u : a² : h]` satisfies the equations `A E = C²`, `A D = B C` and `C D = B E`. We consider two families
of closed subschemes of `ℙ⁵` that are given by these and some more equations: one with parameters `ρ, Y, κ, R, t` such
that `t R = ρ` (`nodeEquations`), and one with parameters `ρ, Y, κ` (`finiteEquations`). They are used for Theorem
44.13.

* If `ρ` is a unit, then the subscheme is a section over the base, namely the point `[1 : u : a : a u : a² : h]` with
  `u = 1 / R` or `u = 0`, `a = Y / ρ²` and `h = κ / ρ` (`span_nodeEquations_eq_ker`, `span_finiteEquations_eq_ker`).
* If all parameters except possibly `t` are zero, then the first subscheme is the union of two planes for `t = 0`
  (`span_nodeEquations_zero`) and the union of two lines for a unit `t` (`span_nodeEquations_zero_of_isUnit`). The
  second one is a quadric cone in a `ℙ³` (`span_finiteEquations_zero`).
* The open part `B = 1` of the first family is an affine space with coordinates `t`, `R`, `a = D` and `h = H`
  (`forall_eval_nodeEquations_iff`).

The first two statements are equalities of homogeneous ideals over an arbitrary commutative ring, so they describe the
subschemes and not only their points. For the points of the two planes and lines over a field, see
`setOf_nodeEquations_zero` and `setOf_nodeEquations_zero_of_ne_zero`.
-/

@[expose] public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Functoriality.DegenerateFibres

variable {S : Type*} [CommRing S]

/-! ### The equations -/

/-- The equations that both families have in common, in the homogeneous coordinates `[A : B : C : D : E : H]`:
`A E = C²`, `A D = B C`, `C D = B E`, `ρ² C = Y A`, `ρ² E = Y C` and `ρ H = κ A`. -/
noncomputable def commonEquations (ρ Y κ : S) : Set (MvPolynomial (Fin 6) S) :=
  {X 0 * X 4 - X 2 ^ 2, X 0 * X 3 - X 1 * X 2, X 2 * X 3 - X 1 * X 4,
    C (ρ ^ 2) * X 2 - C Y * X 0, C (ρ ^ 2) * X 4 - C Y * X 2, C ρ * X 5 - C κ * X 0}

/-- The equations of the first family: `commonEquations` together with `A = R B`, `C = R D`, `ρ² D = Y B` and
`t H = κ B`. The base of the family is given by the equation `t R = ρ`. -/
noncomputable def nodeEquations (ρ Y κ R t : S) : Set (MvPolynomial (Fin 6) S) :=
  commonEquations ρ Y κ ∪ {X 0 - C R * X 1, X 2 - C R * X 3, C (ρ ^ 2) * X 3 - C Y * X 1, C t * X 5 - C κ * X 1}

/-- The equations of the second family: `commonEquations` together with `B = 0` and `D = 0`. -/
noncomputable def finiteEquations (ρ Y κ : S) : Set (MvPolynomial (Fin 6) S) :=
  commonEquations ρ Y κ ∪ {X 1, X 3}

/-- The equations `commonEquations`, evaluated by a ring homomorphism. -/
private theorem forall_commonEquations {T : Type*} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) (ρ Y κ : S) :
    (∀ f ∈ commonEquations ρ Y κ, φ f = 0) ↔ φ (X 0) * φ (X 4) = φ (X 2) ^ 2 ∧ φ (X 0) * φ (X 3) = φ (X 1) * φ (X 2) ∧
      φ (X 2) * φ (X 3) = φ (X 1) * φ (X 4) ∧ φ (C ρ) ^ 2 * φ (X 2) = φ (C Y) * φ (X 0) ∧
      φ (C ρ) ^ 2 * φ (X 4) = φ (C Y) * φ (X 2) ∧ φ (C ρ) * φ (X 5) = φ (C κ) * φ (X 0) := by
  simp [commonEquations, sub_eq_zero]

/-- The equations `nodeEquations`, evaluated by a ring homomorphism. -/
private theorem forall_nodeEquations {T : Type*} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) (ρ Y κ R t : S) :
    (∀ f ∈ nodeEquations ρ Y κ R t, φ f = 0) ↔ (∀ f ∈ commonEquations ρ Y κ, φ f = 0) ∧
      φ (X 0) = φ (C R) * φ (X 1) ∧ φ (X 2) = φ (C R) * φ (X 3) ∧ φ (C ρ) ^ 2 * φ (X 3) = φ (C Y) * φ (X 1) ∧
      φ (C t) * φ (X 5) = φ (C κ) * φ (X 1) := by
  rw [nodeEquations, Set.forall_mem_union]
  simp [sub_eq_zero]

/-- The equations `finiteEquations`, evaluated by a ring homomorphism. -/
private theorem forall_finiteEquations {T : Type*} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) (ρ Y κ : S) :
    (∀ f ∈ finiteEquations ρ Y κ, φ f = 0) ↔
      (∀ f ∈ commonEquations ρ Y κ, φ f = 0) ∧ φ (X 1) = 0 ∧ φ (X 3) = 0 := by
  rw [finiteEquations, Set.forall_mem_union]
  simp

/-- A set of polynomials vanishes in the quotient by the ideal that it generates. -/
private theorem forall_mk_eq_zero (E : Set (MvPolynomial (Fin 6) S)) :
    ∀ f ∈ E, Ideal.Quotient.mk (Ideal.span E) f = 0 :=
  fun _ hf ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)

/-! ### The part of the families where `ρ` is a unit -/

/-- The homomorphism `S[A, B, C, D, E, H] → S[T]` that sends the variables to the multiples `v i T` of `T`. For
`v 0 = 1` its kernel is the homogeneous ideal of the section `[v 0 : ⋯ : v 5]` of `ℙ⁵` over the spectrum of `S`. -/
noncomputable def lineHom (v : Fin 6 → S) : MvPolynomial (Fin 6) S →ₐ[S] Polynomial S :=
  aeval fun i ↦ Polynomial.C (v i) * Polynomial.X

/-- An ideal is the kernel of `lineHom v` if it lies in this kernel and contains the linear forms `X i - v i X 0`. -/
private theorem span_eq_ker_lineHom {E : Set (MvPolynomial (Fin 6) S)} {v : Fin 6 → S}
    (hE : ∀ f ∈ E, (lineHom v).toRingHom f = 0)
    (hv : ∀ i, Ideal.Quotient.mk (Ideal.span E) (X i) =
      Ideal.Quotient.mk (Ideal.span E) (C (v i)) * Ideal.Quotient.mk (Ideal.span E) (X 0)) :
    Ideal.span E = RingHom.ker (lineHom v).toRingHom := by
  refine le_antisymm (Ideal.span_le.2 hE) fun p hp ↦ ?_
  -- the quotient map factors through `lineHom v`
  have h : Ideal.Quotient.mkₐ S (Ideal.span E) =
      (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span E) (X 0))).comp (lineHom v) := by
    ext i
    simp only [lineHom, AlgHom.comp_apply, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hv i
  have h' := DFunLike.congr_fun h p
  rwa [AlgHom.comp_apply, show lineHom v p = 0 from hp, map_zero, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at h'

/-- If `ρ` is a unit, then the ideal of `nodeEquations` is the homogeneous ideal of the section
`[1 : u : a : a u : a² : h]` of `ℙ⁵`, where `u = 1 / R`, `a = Y / ρ²` and `h = κ / ρ`. So over this part of the base,
the first family is isomorphic to the base. Used for Theorem 44.13. -/
theorem span_nodeEquations_eq_ker {ρ Y κ R t u a h : S} (hρ : IsUnit ρ) (ht : t * R = ρ) (hu : R * u = 1)
    (ha : ρ ^ 2 * a = Y) (hh : ρ * h = κ) :
    Ideal.span (nodeEquations ρ Y κ R t) = RingHom.ker (lineHom ![1, u, a, a * u, a ^ 2, h]).toRingHom := by
  obtain ⟨r, hr⟩ := hρ.exists_right_inv
  refine span_eq_ker_lineHom ((forall_nodeEquations _ _ _ _ _ _).2 ⟨(forall_commonEquations _ _ _ _).2 ?_, ?_⟩) ?_
  · subst ha hh
    simp [lineHom]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · replace ht := congrArg Polynomial.C ht
    replace hu := congrArg Polynomial.C hu
    replace ha := congrArg Polynomial.C ha
    replace hh := congrArg Polynomial.C hh
    simp only [map_mul, map_pow, map_one] at ht hu ha hh
    simp [lineHom]
    grind
  · obtain ⟨h₁, h₂⟩ := (forall_nodeEquations _ _ _ _ _ _).1 (forall_mk_eq_zero (nodeEquations ρ Y κ R t))
    rw [forall_commonEquations] at h₁
    replace hr := congrArg (Ideal.Quotient.mk (Ideal.span (nodeEquations ρ Y κ R t)) ∘ C) hr
    replace hu := congrArg (Ideal.Quotient.mk (Ideal.span (nodeEquations ρ Y κ R t)) ∘ C) hu
    replace ha := congrArg (Ideal.Quotient.mk (Ideal.span (nodeEquations ρ Y κ R t)) ∘ C) ha
    replace hh := congrArg (Ideal.Quotient.mk (Ideal.span (nodeEquations ρ Y κ R t)) ∘ C) hh
    simp only [Function.comp_apply, map_mul, map_pow, map_one] at hr hu ha hh
    intro i
    fin_cases i <;> simp <;> grind

/-- If `ρ` is a unit, then the ideal of `finiteEquations` is the homogeneous ideal of the section
`[1 : 0 : a : 0 : a² : h]` of `ℙ⁵`, where `a = Y / ρ²` and `h = κ / ρ`. So over this part of the base, the second family
is isomorphic to the base. Used for Theorem 44.13. -/
theorem span_finiteEquations_eq_ker {ρ Y κ a h : S} (hρ : IsUnit ρ) (ha : ρ ^ 2 * a = Y) (hh : ρ * h = κ) :
    Ideal.span (finiteEquations ρ Y κ) = RingHom.ker (lineHom ![1, 0, a, 0, a ^ 2, h]).toRingHom := by
  obtain ⟨r, hr⟩ := hρ.exists_right_inv
  refine span_eq_ker_lineHom ((forall_finiteEquations _ _ _ _).2 ⟨(forall_commonEquations _ _ _ _).2 ?_, ?_⟩) ?_
  · subst ha hh
    simp [lineHom]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp [lineHom]
  · obtain ⟨h₁, h₂⟩ := (forall_finiteEquations _ _ _ _).1 (forall_mk_eq_zero (finiteEquations ρ Y κ))
    rw [forall_commonEquations] at h₁
    replace hr := congrArg (Ideal.Quotient.mk (Ideal.span (finiteEquations ρ Y κ)) ∘ C) hr
    replace ha := congrArg (Ideal.Quotient.mk (Ideal.span (finiteEquations ρ Y κ)) ∘ C) ha
    replace hh := congrArg (Ideal.Quotient.mk (Ideal.span (finiteEquations ρ Y κ)) ∘ C) hh
    simp only [Function.comp_apply, map_mul, map_pow, map_one] at hr ha hh
    intro i
    fin_cases i <;> simp <;> grind

/-! ### The special fibres -/

/-- The ideal generated by some variables and the product of two others is an intersection of two ideals that are
generated by variables. -/
private theorem span_insert_X_mul_X (s : Set (Fin 6)) {i j : Fin 6} (hij : i ≠ j) :
    Ideal.span (insert (X i * X j) (X '' s)) =
      Ideal.span (X '' insert i s) ⊓ Ideal.span (X '' insert j s : Set (MvPolynomial (Fin 6) S)) := by
  have h : insert (X i * X j) (X '' s : Set (MvPolynomial (Fin 6) S)) =
      (fun m ↦ monomial m 1) '' insert (.single i 1 + .single j 1) ((fun l ↦ .single l 1) '' s) := by
    rw [Set.image_insert_eq, Set.image_image, ← one_mul (1 : S), ← monomial_mul_monomial, one_mul]
    rfl
  have hle (m : Fin 6 →₀ ℕ) : Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ m i ≠ 0 ∧ m j ≠ 0 := by
    refine ⟨fun H ↦ ⟨?_, ?_⟩, fun H l ↦ ?_⟩
    · simpa [hij, Nat.one_le_iff_ne_zero] using H i
    · simpa [hij.symm, Nat.one_le_iff_ne_zero] using H j
    · by_cases h₁ : i = l <;> by_cases h₂ : j = l <;> simp_all [Nat.one_le_iff_ne_zero]
  ext p
  rw [h, mem_ideal_span_monomial_image, Ideal.mem_inf, mem_ideal_span_X_image, mem_ideal_span_X_image, ← forall₂_and]
  refine forall₂_congr fun m _ ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_image, exists_eq_or_imp, exists_exists_and_eq_and, hle, Finsupp.single_le_iff,
    Nat.one_le_iff_ne_zero]
  exact and_or_right.trans (and_congr Iff.rfl Iff.rfl)

/-- Two sets of polynomials generate the same ideal if each of them vanishes modulo the other one. -/
private theorem span_eq_span {E F : Set (MvPolynomial (Fin 6) S)}
    (h₁ : ∀ f ∈ E, Ideal.Quotient.mk (Ideal.span F) f = 0) (h₂ : ∀ f ∈ F, Ideal.Quotient.mk (Ideal.span E) f = 0) :
    Ideal.span E = Ideal.span F :=
  le_antisymm (Ideal.span_le.2 fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.1 (h₁ f hf))
    (Ideal.span_le.2 fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.1 (h₂ f hf))

/-- At `ρ = Y = κ = 0`, the ideal of `finiteEquations` is generated by `B`, `D` and `A E - C²`. So this fibre of the
second family is the quadric cone `A E = C²` in the projective space with the coordinates `[A : C : E : H]`. Used for
Theorem 44.13. -/
theorem span_finiteEquations_zero :
    Ideal.span (finiteEquations (0 : S) 0 0) = Ideal.span {X 1, X 3, X 0 * X 4 - X 2 ^ 2} := by
  refine span_eq_span ?_ ?_
  · have h := forall_mk_eq_zero (S := S) {X 1, X 3, X 0 * X 4 - X 2 ^ 2}
    rw [forall_finiteEquations, forall_commonEquations]
    simp_all [sub_eq_zero]
  · obtain ⟨h, h₁, h₃⟩ := (forall_finiteEquations _ _ _ _).1 (forall_mk_eq_zero (finiteEquations (0 : S) 0 0))
    simp [h₁, h₃, ((forall_commonEquations _ _ _ _).1 h).1]

/-- The equations of the special fibres of the first family, evaluated by a ring homomorphism. -/
private theorem forall_nodeEquations_zero {T : Type*} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) (t : S) :
    (∀ f ∈ nodeEquations 0 0 0 0 t, φ f = 0) ↔
      φ (X 1) * φ (X 4) = 0 ∧ φ (X 0) = 0 ∧ φ (X 2) = 0 ∧ φ (C t) * φ (X 5) = 0 := by
  rw [forall_nodeEquations, forall_commonEquations]
  simp only [map_zero, zero_mul]
  refine ⟨fun ⟨⟨_, _, h₁, _⟩, h₂, h₃, _, h₄⟩ ↦ ⟨?_, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ?_⟩
  · rw [← h₁, h₃, zero_mul]
  · simp [h₁, h₂, h₃, h₄]

/-- At `ρ = Y = κ = R = t = 0`, the ideal of `nodeEquations` is the intersection of the ideals `(A, B, C)` and
`(A, C, E)`. So this fibre of the first family is the union of the two planes with the coordinates `[D : E : H]` and
`[B : D : H]`. Used for Theorem 44.13. -/
theorem span_nodeEquations_zero :
    Ideal.span (nodeEquations (0 : S) 0 0 0 0) = Ideal.span {X 0, X 1, X 2} ⊓ Ideal.span {X 0, X 2, X 4} := by
  have h := span_insert_X_mul_X (S := S) {0, 2} (i := 1) (j := 4) (by decide)
  rw [Set.insert_comm 1, Set.insert_comm 4, Set.pair_comm 4] at h
  simp only [Set.image_insert_eq, Set.image_singleton] at h
  rw [← h]
  have h' {T : Type _} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) :
      (∀ f ∈ ({X 1 * X 4, X 0, X 2} : Set (MvPolynomial (Fin 6) S)), φ f = 0) ↔
        ∀ f ∈ nodeEquations 0 0 0 0 0, φ f = 0 := by
    simp [forall_nodeEquations_zero]
  exact span_eq_span ((h' _).1 (forall_mk_eq_zero _)) ((h' _).2 (forall_mk_eq_zero _))

/-- At `ρ = Y = κ = R = 0` and a unit `t`, the ideal of `nodeEquations` is the intersection of the ideals `(A, B, C, H)`
and `(A, C, E, H)`. So this fibre of the first family is the union of the two lines `H = 0` in the planes of
`span_nodeEquations_zero`, with the coordinates `[D : E]` and `[B : D]`. Used for Theorem 44.13. -/
theorem span_nodeEquations_zero_of_isUnit {t : S} (ht : IsUnit t) :
    Ideal.span (nodeEquations 0 0 0 0 t) =
      Ideal.span {X 0, X 1, X 2, X 5} ⊓ Ideal.span {X 0, X 2, X 4, X 5} := by
  have h := span_insert_X_mul_X (S := S) {0, 2, 5} (i := 1) (j := 4) (by decide)
  rw [Set.insert_comm 1, Set.insert_comm 4, Set.insert_comm 4] at h
  simp only [Set.image_insert_eq, Set.image_singleton] at h
  rw [← h]
  have h' {T : Type _} [CommRing T] (φ : MvPolynomial (Fin 6) S →+* T) :
      (∀ f ∈ ({X 1 * X 4, X 0, X 2, X 5} : Set (MvPolynomial (Fin 6) S)), φ f = 0) ↔
        ∀ f ∈ nodeEquations 0 0 0 0 t, φ f = 0 := by
    simp [forall_nodeEquations_zero, ((ht.map C).map φ).mul_right_eq_zero]
  exact span_eq_span ((h' _).1 (forall_mk_eq_zero _)) ((h' _).2 (forall_mk_eq_zero _))

/-! ### Points -/

section Points

variable {k : Type*} [Field k]

/-- The points over a field of the special fibre of the first family at `t = 0` are the points `[0 : 0 : 0 : x : y : z]`
and `[0 : x : 0 : y : 0 : z]`. Used for Theorem 44.13. -/
theorem setOf_nodeEquations_zero :
    {p : ℙ k (Fin 6 → k) | ∀ f ∈ nodeEquations 0 0 0 0 0, eval p.rep f = 0} =
      {p | ∃ x y z h, p = .mk k ![0, 0, 0, x, y, z] h} ∪ {p | ∃ x y z h, p = .mk k ![0, x, 0, y, 0, z] h} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, forall_nodeEquations_zero, eval_X, mul_eq_zero, map_zero, true_or,
    and_true]
  constructor
  · rintro ⟨h | h, h₀, h₂⟩
    · refine .inl ⟨p.rep 3, p.rep 4, p.rep 5, ?_⟩
      have hp : p.rep = ![0, 0, 0, p.rep 3, p.rep 4, p.rep 5] := by ext i; fin_cases i <;> simp [*]
      exact ⟨hp ▸ p.rep_ne_zero, by simp only [← hp, p.mk_rep]⟩
    · refine .inr ⟨p.rep 1, p.rep 3, p.rep 5, ?_⟩
      have hp : p.rep = ![0, p.rep 1, 0, p.rep 3, 0, p.rep 5] := by ext i; fin_cases i <;> simp [*]
      exact ⟨hp ▸ p.rep_ne_zero, by simp only [← hp, p.mk_rep]⟩
  · rintro (⟨x, y, z, h, rfl⟩ | ⟨x, y, z, h, rfl⟩) <;>
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k _ h <;> simp [← ha]

/-- The points over a field of the special fibre of the first family at `t ≠ 0` are the points `[0 : 0 : 0 : x : y : 0]`
and `[0 : x : 0 : y : 0 : 0]`. Used for Theorem 44.13. -/
theorem setOf_nodeEquations_zero_of_ne_zero {t : k} (ht : t ≠ 0) :
    {p : ℙ k (Fin 6 → k) | ∀ f ∈ nodeEquations 0 0 0 0 t, eval p.rep f = 0} =
      {p | ∃ x y h, p = .mk k ![0, 0, 0, x, y, 0] h} ∪ {p | ∃ x y h, p = .mk k ![0, x, 0, y, 0, 0] h} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, forall_nodeEquations_zero, eval_X, eval_C, mul_eq_zero, ht, false_or]
  constructor
  · rintro ⟨h | h, h₀, h₂, h₅⟩
    · refine .inl ⟨p.rep 3, p.rep 4, ?_⟩
      have hp : p.rep = ![0, 0, 0, p.rep 3, p.rep 4, 0] := by ext i; fin_cases i <;> simp [*]
      exact ⟨hp ▸ p.rep_ne_zero, by simp only [← hp, p.mk_rep]⟩
    · refine .inr ⟨p.rep 1, p.rep 3, ?_⟩
      have hp : p.rep = ![0, p.rep 1, 0, p.rep 3, 0, 0] := by ext i; fin_cases i <;> simp [*]
      exact ⟨hp ▸ p.rep_ne_zero, by simp only [← hp, p.mk_rep]⟩
  · rintro (⟨x, y, h, rfl⟩ | ⟨x, y, h, rfl⟩) <;>
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k _ h <;> simp [← ha]

end Points

/-- In the open part `B = 1` of `ℙ⁵`, the equations of the first family say that the point is
`[R : 1 : R a : a : R a² : h]` with `Y = ρ² a` and `κ = t h`. So this part of the family is an affine space with
coordinates `t`, `R`, `a` and `h`. Used for Theorem 44.13. -/
theorem forall_eval_nodeEquations_iff {ρ Y κ R t : S} (ht : t * R = ρ) {v : Fin 6 → S} (hv : v 1 = 1) :
    (∀ f ∈ nodeEquations ρ Y κ R t, eval v f = 0) ↔
      ∃ a h, v = ![R, 1, R * a, a, R * a ^ 2, h] ∧ Y = ρ ^ 2 * a ∧ κ = t * h := by
  rw [forall_nodeEquations, forall_commonEquations]
  simp only [eval_X, eval_C, hv]
  constructor
  · intro H
    refine ⟨v 3, v 5, funext fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> grind
    · grind
  · rintro ⟨a, h, rfl, rfl, rfl⟩
    simp
    grind

end Functoriality.DegenerateFibres
