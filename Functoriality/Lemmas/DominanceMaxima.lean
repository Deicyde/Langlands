/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalCoordinates
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# The greatest admissible position in a chain of coweights

Let `θ` be the highest root of a root system of type `F₄` or `E₈`, let `λ` be its coroot and let `a` be the simple root
that is not orthogonal to `θ`. Then `μ = 2λ - a^∨` is a dominant coweight, and `λ < μ < 2λ < λ + μ < 3λ < ⋯` is a chain
in the dominance order. For natural numbers `n` and `h ≥ 1` this file determines the greatest coweight `κ ≤ nλ` of the
form `jλ` or `jλ + μ` with the following two properties, where `s κ = ⟨θ, κ⟩`. The coweights with these properties are
called admissible.

* `s κ - n ≤ ⟨a, κ⟩`, where `⟨a, κ⟩ = j`.
* If `s κ - n > h`, then `j ≤ 2h + 1` for `κ = jλ` and `j ≤ 2h` for `κ = jλ + μ`.

The answer is `nλ` for `n ≤ 2h + 1`, then `(2h + 1)λ` for `n = 2h + 2`, then `2hλ + μ` for `2h + 3 ≤ n ≤ 3h + 2`. For
`n ≥ 3h + 3` it is the coweight of the chain with `s κ = n + h`.

* `isGreatest_maxPosition`: the general statement, for elements `λ`, `μ` of an ordered abelian group and two additive
  functions `s`, `a` with the same values. In the applications one further coweight `ν ≤ μ` can occur. It is part of the
  statement, and the choice `ν = μ` gives the statement without it.
* `apply_le_of_mem_admissiblePositions`: `s κ ≤ n + h` for all admissible `κ` if `n ≥ 3h + 3`.
* `nsmul_mem_admissiblePositions_iff`: the upper bound `nλ` itself is admissible only for `n ≤ 2h + 1`.
* `F4.isGreatest_maxPosition` and `E8.isGreatest_maxPosition`: the two cases, in coordinates with respect to the simple
  coroots. In these coordinates the dominance order is the coordinatewise order.

The proof compares positions of the two kinds: `iλ + μ ≤ jλ` holds exactly for `i + 2 ≤ j`. The rest is linear
arithmetic with a case distinction by the parity of `n + h`.

This is used for Theorem 30.13 (type `F₄`) and Theorem 35.8 (type `E₈`).
-/

@[expose] public section

open Matrix

namespace Functoriality

/-! ### The general statement -/

section OrderedGroup

variable {G : Type*} [AddCommGroup G] [PartialOrder G]

/-- The admissible positions for the numbers `n` and `h`: the elements `κ ≤ n • lam` with `s κ - n ≤ a κ` that are

* of the form `j • lam`, with `j ≤ 2h + 1` if `s κ > n + h`, or
* of the form `j • lam + mu`, with `j ≤ 2h` if `s κ > n + h`, or
* equal to `nu`. -/
def admissiblePositions (lam mu nu : G) (s a : G → ℤ) (n h : ℕ) : Set G :=
  {κ | κ ≤ n • lam ∧ s κ - n ≤ a κ ∧
    ((∃ j : ℕ, κ = j • lam ∧ (n + h < s κ → j ≤ 2 * h + 1)) ∨
      (∃ j : ℕ, κ = j • lam + mu ∧ (n + h < s κ → j ≤ 2 * h)) ∨ κ = nu)}

/-- The greatest admissible position for the numbers `n` and `h`, by cases. -/
def maxPosition (lam mu : G) (n h : ℕ) : G :=
  if n ≤ 2 * h + 1 then n • lam
  else if n = 2 * h + 2 then (2 * h + 1) • lam
  else if n ≤ 3 * h + 2 then (2 * h) • lam + mu
  else if Even (n + h) then ((n + h) / 2) • lam
  else ((n + h - 3) / 2) • lam + mu

variable {lam mu nu : G} {s a : G →+ ℤ} {n h : ℕ}

/-- **The greatest admissible position.** Let `0 < lam < mu ≤ 2 • lam` and `nu ≤ mu` in an ordered abelian group, and
let `s` and `a` be additive functions with `s lam = 2`, `s mu = 3`, `a lam = 1` and `a mu = 0`. Then for all `n` and all
`h ≥ 1` the element `maxPosition lam mu n h` is the greatest admissible position. -/
theorem isGreatest_maxPosition [IsOrderedAddMonoid G] (hlam : 0 < lam) (hmu : lam < mu) (hmu' : mu ≤ 2 • lam)
    (hnu : nu ≤ mu) (hs : s lam = 2) (hs' : s mu = 3) (ha : a lam = 1) (ha' : a mu = 0) (hh : 1 ≤ h) :
    IsGreatest (admissiblePositions lam mu nu s a n h) (maxPosition lam mu n h) := by
  -- the values of `s` and `a`
  have s1 (j : ℕ) : s (j • lam) = 2 * j := by rw [map_nsmul, hs, nsmul_eq_mul, mul_comm]
  have s2 (j : ℕ) : s (j • lam + mu) = 2 * j + 3 := by rw [map_add, s1, hs']
  have a1 (j : ℕ) : a (j • lam) = j := by rw [map_nsmul, ha, nsmul_eq_mul, mul_one]
  have a2 (j : ℕ) : a (j • lam + mu) = j := by rw [map_add, a1, ha', add_zero]
  -- the order of the positions
  have le1 {i j : ℕ} : i • lam ≤ j • lam ↔ i ≤ j := (nsmul_left_strictMono hlam).le_iff_le
  have le2 {i j : ℕ} (hij : i ≤ j) : i • lam + mu ≤ j • lam + mu := by gcongr
  have le3 {i j : ℕ} (hij : i ≤ j + 1) : i • lam ≤ j • lam + mu :=
    (le1.2 hij).trans (by rw [succ_nsmul]; gcongr)
  have le4 {i j : ℕ} : i • lam + mu ≤ j • lam ↔ i + 2 ≤ j := by
    refine ⟨fun hij ↦ ?_, fun hij ↦ le_trans (by rw [add_nsmul]; gcongr) (le1.2 hij)⟩
    by_contra! hji
    have := hij.trans (le1.2 (Nat.le_of_lt_succ hji))
    rw [succ_nsmul] at this
    exact absurd (le_of_add_le_add_left this) hmu.not_ge
  -- compare the maximum with the positions of each of the three kinds
  rw [maxPosition]
  split_ifs with h1 h2 h3 h4
  · exact ⟨⟨le_rfl, by rw [s1, a1]; omega, .inl ⟨n, rfl, fun _ ↦ h1⟩⟩, fun κ hκ ↦ hκ.1⟩
  · refine ⟨⟨le1.2 (by omega), by rw [s1, a1]; omega, .inl ⟨_, rfl, fun _ ↦ le_rfl⟩⟩, ?_⟩
    rintro κ ⟨b1, b2, ⟨j, rfl, b3⟩ | ⟨j, rfl, b3⟩ | rfl⟩
    · rw [s1] at b3
      rw [le1] at b1 ⊢
      omega
    · rw [s2, a2] at b2
      rw [s2] at b3
      rw [le4] at b1 ⊢
      omega
    · exact (hnu.trans hmu').trans (le1.2 (by omega))
  · refine ⟨⟨le4.2 (by omega), by rw [s2, a2]; omega, .inr (.inl ⟨_, rfl, fun _ ↦ le_rfl⟩)⟩, ?_⟩
    rintro κ ⟨b1, b2, ⟨j, rfl, b3⟩ | ⟨j, rfl, b3⟩ | rfl⟩
    · rw [s1] at b3
      rw [le1] at b1
      exact le3 (by omega)
    · rw [s2] at b3
      exact le2 (by omega)
    · exact hnu.trans (le_add_of_nonneg_left (nsmul_nonneg hlam.le _))
  · obtain ⟨m, hm⟩ := h4
    refine ⟨⟨le1.2 (by omega), by rw [s1, a1]; omega, .inl ⟨_, rfl, by rw [s1]; omega⟩⟩, ?_⟩
    rintro κ ⟨b1, b2, ⟨j, rfl, b3⟩ | ⟨j, rfl, b3⟩ | rfl⟩
    · rw [s1] at b3
      rw [le1]
      omega
    · rw [s2, a2] at b2
      rw [s2] at b3
      rw [le4] at b1 ⊢
      omega
    · exact (hnu.trans hmu').trans (le1.2 (by omega))
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h4
    refine ⟨⟨le4.2 (by omega), by rw [s2, a2]; omega, .inr (.inl ⟨_, rfl, by rw [s2]; omega⟩)⟩, ?_⟩
    rintro κ ⟨b1, b2, ⟨j, rfl, b3⟩ | ⟨j, rfl, b3⟩ | rfl⟩
    · rw [s1] at b3
      exact le3 (by omega)
    · rw [s2] at b3
      exact le2 (by omega)
    · exact hnu.trans (le_add_of_nonneg_left (nsmul_nonneg hlam.le _))

/-- For `n ≥ 3h + 3` all admissible positions `κ` satisfy `s κ ≤ n + h`. For `h = 1` this says `s κ ≤ n + 1` for
`n ≥ 6`. -/
theorem apply_le_of_mem_admissiblePositions (hs : s lam = 2) (hs' : s mu = 3) (hnu : s nu ≤ 3) (hn : 3 * h + 3 ≤ n)
    {κ : G} (hκ : κ ∈ admissiblePositions lam mu nu s a n h) : s κ ≤ n + h := by
  obtain ⟨-, -, ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl⟩ := hκ
  · rw [map_nsmul, hs, nsmul_eq_mul] at hj ⊢
    omega
  · rw [map_add, map_nsmul, hs, hs', nsmul_eq_mul] at hj ⊢
    omega
  · omega

/-- The upper bound `n • lam` of all positions is itself admissible only for `n ≤ 2h + 1`. For `h = 1` it is not
admissible for `n ≥ 4`. -/
theorem nsmul_mem_admissiblePositions_iff (hs : s lam = 2) (hs' : s mu = 3) (hnu : s nu ≤ 3) (ha : a lam = 1)
    (hh : 1 ≤ h) : n • lam ∈ admissiblePositions lam mu nu s a n h ↔ n ≤ 2 * h + 1 := by
  have s1 (j : ℕ) : s (j • lam) = 2 * j := by rw [map_nsmul, hs, nsmul_eq_mul, mul_comm]
  refine ⟨?_, fun hn ↦ ⟨le_rfl, ?_, .inl ⟨n, rfl, fun _ ↦ hn⟩⟩⟩
  · rintro ⟨-, -, ⟨j, e, hj⟩ | ⟨j, e, hj⟩ | e⟩
    · have := congrArg s e
      rw [s1, s1] at this
      rw [s1] at hj
      omega
    · have := congrArg s e
      rw [map_add, s1, s1, hs'] at this
      omega
    · have := congrArg s e
      rw [s1] at this
      omega
  · rw [s1, map_nsmul, ha, nsmul_eq_mul]
    omega

end OrderedGroup

/-! ### Type `F₄`

The simple roots `a`, `b` (long), `c`, `d` (short) form a chain in this order. A coweight is given by its coordinates
with respect to the simple coroots, so `CartanMatrix.F₄ *ᵥ κ` is the vector of its pairings with the simple roots. -/

/-- The pairings of the coweights `λ = θ^∨`, `μ = 2λ - a^∨` and `ν` of type `F₄` with the simple roots: they are the
fundamental coweights of `a`, `b` and `d`. -/
theorem F4.cartan_mulVec_coweights :
    CartanMatrix.F₄ *ᵥ F4.highestCoroot = ![1, 0, 0, 0] ∧
      CartanMatrix.F₄ *ᵥ (2 • F4.highestCoroot - Pi.single 0 1) = ![0, 1, 0, 0] ∧
      CartanMatrix.F₄ *ᵥ ![2, 4, 3, 2] = ![0, 0, 0, 1] := by
  decide

/-- **The greatest admissible position in type `F₄`.** Here `λ` is the coroot of the highest root `θ`, `μ` is
`2λ - a^∨`, and `ν` is the fundamental coweight of `d`. The number `s κ` is the pairing with `θ`, and `a κ` is the
pairing with the simple root `a`. -/
theorem F4.isGreatest_maxPosition {n h : ℕ} (hh : 1 ≤ h) :
    IsGreatest (admissiblePositions F4.highestCoroot (2 • F4.highestCoroot - Pi.single 0 1) ![2, 4, 3, 2]
      (F4.pairing F4.highestRoot) (fun κ ↦ (CartanMatrix.F₄ *ᵥ κ) 0) n h)
      (maxPosition F4.highestCoroot (2 • F4.highestCoroot - Pi.single 0 1) n h) := by
  let s : (Fin 4 → ℤ) →+ ℤ := AddMonoidHom.mk' (F4.pairing F4.highestRoot)
    fun x y ↦ by rw [F4.pairing, F4.pairing, F4.pairing, mulVec_add, dotProduct_add]
  let a : (Fin 4 → ℤ) →+ ℤ := AddMonoidHom.mk' (fun κ ↦ (CartanMatrix.F₄ *ᵥ κ) 0)
    fun x y ↦ by rw [mulVec_add, Pi.add_apply]
  exact Functoriality.isGreatest_maxPosition (s := s) (a := a) (Pi.lt_def.2 (by decide))
    (Pi.lt_def.2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hh

/-! ### Type `E₈`

The nodes are numbered as in `Functoriality.E8.cartan`. A coweight is given by its coordinates with respect to the
simple coroots, so `E8.cartan *ᵥ κ` is the vector of its pairings with the simple roots. -/

/-- The pairings of the coweights `λ = θ^∨`, `μ = 2λ - α₇^∨` and `ν` of type `E₈` with the simple roots: they are the
fundamental coweights of the nodes `7`, `6` and `3`. -/
theorem E8.cartan_mulVec_coweights :
    E8.cartan *ᵥ E8.highestRoot = ![0, 0, 0, 0, 0, 0, 0, 1] ∧
      E8.cartan *ᵥ (2 • E8.highestRoot - Pi.single 7 1) = ![0, 0, 0, 0, 0, 0, 1, 0] ∧
      E8.cartan *ᵥ ![10, 5, 7, 4, 8, 6, 4, 2] = ![0, 0, 0, 1, 0, 0, 0, 0] := by
  decide

/-- **The greatest admissible position in type `E₈`.** Here `λ` is the coroot of the highest root `θ`, `μ` is
`2λ - α₇^∨`, and `ν` is the fundamental coweight of the node `3`. The number `s κ` is the pairing with `θ`, and `a κ` is
the pairing with the simple root `α₇`. -/
theorem E8.isGreatest_maxPosition {n h : ℕ} (hh : 1 ≤ h) :
    IsGreatest (admissiblePositions E8.highestRoot (2 • E8.highestRoot - Pi.single 7 1)
      ![10, 5, 7, 4, 8, 6, 4, 2] (E8.form E8.highestRoot) (fun κ ↦ (E8.cartan *ᵥ κ) 7) n h)
      (maxPosition E8.highestRoot (2 • E8.highestRoot - Pi.single 7 1) n h) := by
  let s : (Fin 8 → ℤ) →+ ℤ := AddMonoidHom.mk' (E8.form E8.highestRoot)
    fun x y ↦ by rw [E8.form, E8.form, E8.form, mulVec_add, dotProduct_add]
  let a : (Fin 8 → ℤ) →+ ℤ := AddMonoidHom.mk' (fun κ ↦ (E8.cartan *ᵥ κ) 7)
    fun x y ↦ by rw [mulVec_add, Pi.add_apply]
  exact Functoriality.isGreatest_maxPosition (s := s) (a := a) (Pi.lt_def.2 (by decide))
    (Pi.lt_def.2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hh

end Functoriality
