/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import Mathlib.Order.Bounds.Defs
import Functoriality.Lemmas.ExceptionalCoordinates

/-!
# Coweights of type `E₈` with small restriction to a Levi subgroup of type `E₆`

The nodes `0, …, 5` of the Dynkin diagram of type `E₈` span a diagram of type `E₆`. Let `θ₆` be its highest root. Given
a dominant coweight `γ` of `E₈`, this file determines the greatest coweight `ζ ≤ γ` in the dominance order such that

* the pairings of `ζ` with the simple roots `α₀, …, α₅` are nonnegative, and
* the pairing of `ζ` with `θ₆` is at most `1`.

Such a `ζ` restricts to zero or to a minuscule coweight of `E₆`. The class of the restriction of `γ` modulo the coroot
lattice of `E₆` decides which one it is. So the answer is `γ - ∑ uᵢ αᵢ^∨`, where the sum is over the six nodes, and `u`
is the inverse of the Cartan matrix of `E₆` applied to the difference of the vectors of pairings of `γ` and of the
minuscule coweight in its class.

* `E6.existsUnique_cartan_mulVec_eq_sub_minuscule`: the vector `u` exists and is integral.
* `E6.nonneg_of_cartan_mulVec_eq_sub_minuscule`: it has nonnegative entries if `γ` is dominant.
* `E8.nonneg_cartan_mulVec_sub_toE8`: then `γ - ∑ uᵢ αᵢ^∨` is dominant for `E₈`.
* `E8.isGreatest_sub_toE8`: and it is the greatest coweight with the two properties.
* `E8.apply_three_le_of_le_nsmul`, `E8.apply_one_le_of_le_nsmul`: the resulting bounds for one coordinate if `γ` is a
  multiple of the fundamental coweight of node `3` or of node `1`.

Coweights are given by their coordinates with respect to the simple coroots, so the dominance order is the
coordinatewise order. The proofs are linear arithmetic over the integers, with a case distinction by the three classes.

This is used for Theorem 37.10.
-/

@[expose] public section

open Matrix

namespace Functoriality

/-! ### Type `E₆` -/

namespace E6

/-- The class of a coweight of type `E₆` modulo the coroot lattice, as `0`, `1` or `2`. The coweight is given by the
vector `g` of its pairings with the simple roots. -/
def residue (g : Fin 6 → ℤ) : ℤ := (2 * g 2 + g 3 + g 4 + 2 * g 5) % 3

/-- The pairings with the simple roots of the coweight in `{0, ϖ₃, ϖ₅}` that has the same class modulo the coroot
lattice as the coweight with pairings `g`. Here `ϖ₃` and `ϖ₅` are the two minuscule coweights of type `E₆`. -/
def minuscule (g : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![0, 0, 0, if residue g = 1 then 1 else 0, 0, if residue g = 2 then 1 else 0]

/-- The three cases of the definition of `minuscule`. -/
private theorem minuscule_cases (g : Fin 6 → ℤ) : ∃ p q : ℤ, minuscule g = ![0, 0, 0, p, 0, q] ∧
    (p = 0 ∧ q = 0 ∧ (2 * g 2 + g 3 + g 4 + 2 * g 5) % 3 = 0 ∨
      p = 1 ∧ q = 0 ∧ (2 * g 2 + g 3 + g 4 + 2 * g 5) % 3 = 1 ∨
      p = 0 ∧ q = 1 ∧ (2 * g 2 + g 3 + g 4 + 2 * g 5) % 3 = 2) := by
  refine ⟨_, _, rfl, ?_⟩
  rw [residue]
  split_ifs <;> omega

/-- The six equations for `u`. -/
private theorem cartan_mulVec_eq_iff {u g : Fin 6 → ℤ} {p q : ℤ} : cartan *ᵥ u = g - ![0, 0, 0, p, 0, q] ↔
    2 * u 0 - u 1 - u 2 - u 4 = g 0 ∧ 2 * u 1 - u 0 = g 1 ∧ 2 * u 2 - u 0 - u 3 = g 2 ∧ 2 * u 3 - u 2 = g 3 - p ∧
      2 * u 4 - u 0 - u 5 = g 4 ∧ 2 * u 5 - u 4 = g 5 - q := by
  rw [cartan_mulVec, funext_iff]
  simp [Fin.forall_fin_succ]

/-- For every vector `g` of pairings there is exactly one integral vector `u` with `C u = g - minuscule g`, where `C` is
the Cartan matrix of type `E₆`. -/
theorem existsUnique_cartan_mulVec_eq_sub_minuscule (g : Fin 6 → ℤ) : ∃! u, cartan *ᵥ u = g - minuscule g := by
  obtain ⟨p, q, h, hpq⟩ := minuscule_cases g
  simp only [h, cartan_mulVec_eq_iff]
  -- the entries of three times the inverse of the Cartan matrix
  refine ⟨![(18 * g 0 + 9 * g 1 + 12 * g 2 + 6 * (g 3 - p) + 12 * g 4 + 6 * (g 5 - q)) / 3,
    (9 * g 0 + 6 * g 1 + 6 * g 2 + 3 * (g 3 - p) + 6 * g 4 + 3 * (g 5 - q)) / 3,
    (12 * g 0 + 6 * g 1 + 10 * g 2 + 5 * (g 3 - p) + 8 * g 4 + 4 * (g 5 - q)) / 3,
    (6 * g 0 + 3 * g 1 + 5 * g 2 + 4 * (g 3 - p) + 4 * g 4 + 2 * (g 5 - q)) / 3,
    (12 * g 0 + 6 * g 1 + 8 * g 2 + 4 * (g 3 - p) + 10 * g 4 + 5 * (g 5 - q)) / 3,
    (6 * g 0 + 3 * g 1 + 4 * g 2 + 2 * (g 3 - p) + 5 * g 4 + 4 * (g 5 - q)) / 3], ?_, fun u hu ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · ext i
    fin_cases i <;> simp <;> omega

variable {g u : Fin 6 → ℤ}

/-- If `g` has nonnegative entries, then so has the vector `u` with `C u = g - minuscule g`, where `C` is the Cartan
matrix of type `E₆`. -/
theorem nonneg_of_cartan_mulVec_eq_sub_minuscule (hg : 0 ≤ g) (h : cartan *ᵥ u = g - minuscule g) : 0 ≤ u := by
  obtain ⟨p, q, h', hpq⟩ := minuscule_cases g
  rw [h', cartan_mulVec_eq_iff] at h
  have h0 : 0 ≤ g 0 := hg 0
  have h1 : 0 ≤ g 1 := hg 1
  have h2 : 0 ≤ g 2 := hg 2
  have h3 : 0 ≤ g 3 := hg 3
  have h4 : 0 ≤ g 4 := hg 4
  have h5 : 0 ≤ g 5 := hg 5
  -- if a unit vector is subtracted, then the other terms outweigh it
  have : p = 0 ∧ q = 0 ∨ p = 1 ∧ q = 0 ∧ (1 ≤ g 2 ∨ 1 ≤ g 3 ∨ 1 ≤ g 4 ∨ 2 ≤ g 5) ∨
      p = 0 ∧ q = 1 ∧ (1 ≤ g 2 ∨ 2 ≤ g 3 ∨ 1 ≤ g 4 ∨ 1 ≤ g 5) := by
    omega
  intro i
  fin_cases i <;> simp <;> omega

/-- If `g` has nonnegative entries and `C u = g - minuscule g`, where `C` is the Cartan matrix of type `E₆`, then the
entries of `u` are at least half of those of `g - minuscule g`. -/
theorem sub_minuscule_le_two_mul (hg : 0 ≤ g) (h : cartan *ᵥ u = g - minuscule g) (i : Fin 6) :
    g i - minuscule g i ≤ 2 * u i := by
  have hu := nonneg_of_cartan_mulVec_eq_sub_minuscule hg h
  have h0 : 0 ≤ u 0 := hu 0
  have h1 : 0 ≤ u 1 := hu 1
  have h2 : 0 ≤ u 2 := hu 2
  have h3 : 0 ≤ u 3 := hu 3
  have h4 : 0 ≤ u 4 := hu 4
  have h5 : 0 ≤ u 5 := hu 5
  rw [← Pi.sub_apply, ← h, cartan_mulVec]
  fin_cases i <;> simp <;> omega

/-- The coweight `∑ uᵢ αᵢ^∨` of `E₈`, where the sum is over the nodes `0, …, 5` of `E₆`. Its coordinates at the other
two nodes are `0`. -/
def toE8 (u : Fin 6 → ℤ) : Fin 8 → ℤ := ![u 0, u 1, u 2, u 3, u 4, u 5, 0, 0]

end E6

/-! ### Type `E₈` -/

namespace E8

/-- The pairings of a coweight of `E₈` with the simple roots of `E₆`, that is, with the simple roots `α₀, …, α₅`. -/
def pairingsE6 (κ : Fin 8 → ℤ) : Fin 6 → ℤ := fun i ↦ (cartan *ᵥ κ) i.castSucc.castSucc

/-- The Cartan matrix of `E₆` is a block of the Cartan matrix of `E₈`. -/
theorem pairingsE6_toE8 (u : Fin 6 → ℤ) : pairingsE6 (E6.toE8 u) = E6.cartan *ᵥ u := by
  ext i
  rw [pairingsE6, cartan_mulVec, E6.cartan_mulVec, E6.toE8]
  fin_cases i <;> simp

variable {γ : Fin 8 → ℤ} {u : Fin 6 → ℤ}

/-- The pairings of `γ - ∑ uᵢ αᵢ^∨` with all simple roots of `E₈`. -/
private theorem cartan_mulVec_sub_toE8 {a : Fin 6 → ℤ} (h : E6.cartan *ᵥ u = pairingsE6 γ - a) :
    cartan *ᵥ (γ - E6.toE8 u) = ![a 0, a 1, a 2, a 3, a 4, a 5, (cartan *ᵥ γ) 6 + u 5, (cartan *ᵥ γ) 7] := by
  have h' (i : Fin 6) : a i = pairingsE6 γ i - (E6.cartan *ᵥ u) i := by
    rw [h, Pi.sub_apply, sub_sub_cancel]
  simp only [h', pairingsE6, E6.cartan_mulVec, cartan_mulVec, E6.toE8]
  ext i
  fin_cases i <;> simp <;> ring

/-- Let `γ` be a dominant coweight of `E₈` with vector `g` of pairings with the simple roots of `E₆`, and let `u` be the
vector with `C u = g - minuscule g`, where `C` is the Cartan matrix of `E₆`. Then `γ - ∑ uᵢ αᵢ^∨` is dominant. -/
theorem nonneg_cartan_mulVec_sub_toE8 (hγ : 0 ≤ cartan *ᵥ γ)
    (h : E6.cartan *ᵥ u = pairingsE6 γ - E6.minuscule (pairingsE6 γ)) : 0 ≤ cartan *ᵥ (γ - E6.toE8 u) := by
  have hu := E6.nonneg_of_cartan_mulVec_eq_sub_minuscule (fun i ↦ hγ _) h
  obtain ⟨p, q, ha, hpq⟩ := E6.minuscule_cases (pairingsE6 γ)
  rw [ha] at h
  rw [cartan_mulVec_sub_toE8 h]
  have h5 : 0 ≤ u 5 := hu 5
  have h6 : 0 ≤ (cartan *ᵥ γ) 6 := hγ 6
  have h7 : 0 ≤ (cartan *ᵥ γ) 7 := hγ 7
  intro i
  fin_cases i <;> simp <;> omega

/-- The pairing of a coweight with the highest root of `E₆`, in terms of its pairings with the simple roots. -/
private theorem form_toE8_highestRoot (ζ : Fin 8 → ℤ) : form (E6.toE8 E6.highestRoot) ζ =
    3 * pairingsE6 ζ 0 + 2 * pairingsE6 ζ 1 + 2 * pairingsE6 ζ 2 + pairingsE6 ζ 3 + 2 * pairingsE6 ζ 4 +
      pairingsE6 ζ 5 := by
  simp [form, pairingsE6, dotProduct, Fin.sum_univ_succ, E6.toE8, E6.highestRoot]
  ring

/-- A vector `d` whose pairings with the simple roots of `E₆` are the difference of two of the vectors `0`, `E₃`, `E₅`
has nonnegative coordinates if its coordinate at the node `6` is nonnegative. -/
private theorem nonneg_of_pairings {d0 d1 d2 d3 d4 d5 d6 p q p' q' : ℤ} (hd : 0 ≤ d6)
    (hpq : p = 0 ∧ q = 0 ∨ p = 1 ∧ q = 0 ∨ p = 0 ∧ q = 1) (hpq' : p' = 0 ∧ q' = 0 ∨ p' = 1 ∧ q' = 0 ∨ p' = 0 ∧ q' = 1)
    (h0 : 2 * d0 - d1 - d2 - d4 = 0) (h1 : 2 * d1 - d0 = 0) (h2 : 2 * d2 - d0 - d3 = 0)
    (h3 : 2 * d3 - d2 = p - p') (h4 : 2 * d4 - d0 - d5 = 0) (h5 : 2 * d5 - d4 - d6 = q - q') :
    0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ 0 ≤ d3 ∧ 0 ≤ d4 ∧ 0 ≤ d5 := by
  omega

/-- **The greatest coweight with small restriction to `E₆`.** Let `γ` be a dominant coweight of `E₈` with vector `g` of
pairings with the simple roots of `E₆`, and let `u` be the vector with `C u = g - minuscule g`, where `C` is the Cartan
matrix of `E₆`. Then `γ - ∑ uᵢ αᵢ^∨` is the greatest coweight `ζ ≤ γ` whose pairings with the simple roots of `E₆` are
nonnegative and whose pairing with the highest root of `E₆` is at most `1`. -/
theorem isGreatest_sub_toE8 (hγ : 0 ≤ cartan *ᵥ γ)
    (h : E6.cartan *ᵥ u = pairingsE6 γ - E6.minuscule (pairingsE6 γ)) :
    IsGreatest {ζ | ζ ≤ γ ∧ 0 ≤ pairingsE6 ζ ∧ form (E6.toE8 E6.highestRoot) ζ ≤ 1} (γ - E6.toE8 u) := by
  have hu := E6.nonneg_of_cartan_mulVec_eq_sub_minuscule (fun i ↦ hγ _) h
  have hdom := nonneg_cartan_mulVec_sub_toE8 hγ h
  obtain ⟨p, q, ha, hpq⟩ := E6.minuscule_cases (pairingsE6 γ)
  rw [ha] at h
  have hd := cartan_mulVec_sub_toE8 h
  refine ⟨⟨sub_le_self _ fun i ↦ ?_, fun i ↦ hdom _, ?_⟩, ?_⟩
  · fin_cases i <;> first | exact hu _ | exact le_rfl
  · simp only [form_toE8_highestRoot, pairingsE6, hd]
    simp
    omega
  · rintro ζ ⟨h1, h2, h3⟩
    -- the pairings of `ζ` with the simple roots of `E₆` are also one of the vectors `0`, `E₃`, `E₅`
    rw [form_toE8_highestRoot] at h3
    have z0 : 0 ≤ pairingsE6 ζ 0 := h2 0
    have z1 : 0 ≤ pairingsE6 ζ 1 := h2 1
    have z2 : 0 ≤ pairingsE6 ζ 2 := h2 2
    have z3 : 0 ≤ pairingsE6 ζ 3 := h2 3
    have z4 : 0 ≤ pairingsE6 ζ 4 := h2 4
    have z5 : 0 ≤ pairingsE6 ζ 5 := h2 5
    -- so the difference `d` of the two coweights satisfies the equations of the previous lemma
    have e (i) : (cartan *ᵥ (γ - E6.toE8 u - ζ)) i = (cartan *ᵥ (γ - E6.toE8 u)) i - (cartan *ᵥ ζ) i := by
      rw [mulVec_sub, Pi.sub_apply]
    simp only [hd, cartan_mulVec (γ - E6.toE8 u - ζ)] at e
    have h6 : 0 ≤ (γ - E6.toE8 u - ζ) 6 := sub_nonneg.2 ((h1 6).trans_eq (sub_zero _).symm)
    have h7 : 0 ≤ (γ - E6.toE8 u - ζ) 7 := sub_nonneg.2 ((h1 7).trans_eq (sub_zero _).symm)
    rw [← sub_nonneg]
    generalize γ - E6.toE8 u - ζ = d at e h6 h7 ⊢
    have e0 : 2 * d 0 - d 1 - d 2 - d 4 = 0 - pairingsE6 ζ 0 := e 0
    have e1 : 2 * d 1 - d 0 = 0 - pairingsE6 ζ 1 := e 1
    have e2 : 2 * d 2 - d 0 - d 3 = 0 - pairingsE6 ζ 2 := e 2
    have e3 : 2 * d 3 - d 2 = p - pairingsE6 ζ 3 := e 3
    have e4 : 2 * d 4 - d 0 - d 5 = 0 - pairingsE6 ζ 4 := e 4
    have e5 : 2 * d 5 - d 4 - d 6 = q - pairingsE6 ζ 5 := e 5
    obtain ⟨k0, k1, k2, k3, k4, k5⟩ := nonneg_of_pairings h6 (by omega)
      (show _ from (by omega : pairingsE6 ζ 3 = 0 ∧ pairingsE6 ζ 5 = 0 ∨ pairingsE6 ζ 3 = 1 ∧ pairingsE6 ζ 5 = 0 ∨
        pairingsE6 ζ 3 = 0 ∧ pairingsE6 ζ 5 = 1))
      (e0.trans (by omega)) (e1.trans (by omega)) (e2.trans (by omega)) e3 (e4.trans (by omega)) e5
    intro i
    fin_cases i <;> assumption

/-- The coordinates of the greatest coweight in terms of the pairings of `γ`, as a bound for all coweights `ζ ≤ γ` with
small restriction to `E₆`. -/
private theorem exists_le_sub (hγ : 0 ≤ cartan *ᵥ γ) {ζ : Fin 8 → ℤ} (h1 : ζ ≤ γ) (h2 : 0 ≤ pairingsE6 ζ)
    (h3 : form (E6.toE8 E6.highestRoot) ζ ≤ 1) :
    ∃ u, E6.cartan *ᵥ u = pairingsE6 γ - E6.minuscule (pairingsE6 γ) ∧ ζ ≤ γ - E6.toE8 u := by
  obtain ⟨u, hu, -⟩ := E6.existsUnique_cartan_mulVec_eq_sub_minuscule (pairingsE6 γ)
  exact ⟨u, hu, (isGreatest_sub_toE8 hγ hu).2 ⟨h1, h2, h3⟩⟩

/-- **The bound at node `3`.** Let `ζ` be a coweight of `E₈` whose pairings with the simple roots of `E₆` are
nonnegative and whose pairing with the highest root of `E₆` is at most `1`. If `ζ ≤ h ϖ₃` for the fundamental
coweight `ϖ₃` of the node `3`, then the coordinate of `ζ` at this node is at most `2h + 2⌈h / 3⌉`. -/
theorem apply_three_le_of_le_nsmul {h : ℕ} {ζ : Fin 8 → ℤ} (h1 : ζ ≤ h • ![10, 5, 7, 4, 8, 6, 4, 2])
    (h2 : 0 ≤ pairingsE6 ζ) (h3 : form (E6.toE8 E6.highestRoot) ζ ≤ 1) : ζ 3 ≤ 2 * h + 2 * ((h + 2) / 3) := by
  have hγ : cartan *ᵥ (h • ![10, 5, 7, 4, 8, 6, 4, 2]) = ![0, 0, 0, (h : ℤ), 0, 0, 0, 0] := by
    rw [mulVec_smul, show cartan *ᵥ ![10, 5, 7, 4, 8, 6, 4, 2] = ![0, 0, 0, 1, 0, 0, 0, 0] by decide]
    simp
  obtain ⟨u, hu, hle⟩ := exists_le_sub (hγ ▸ fun i ↦ by fin_cases i <;> simp) h1 h2 h3
  have hp : pairingsE6 (h • ![10, 5, 7, 4, 8, 6, 4, 2]) = ![0, 0, 0, (h : ℤ), 0, 0] := by
    ext i
    rw [pairingsE6, hγ]
    fin_cases i <;> rfl
  obtain ⟨p, q, ha, hpq⟩ := E6.minuscule_cases (pairingsE6 (h • ![10, 5, 7, 4, 8, 6, 4, 2]))
  rw [ha, E6.cartan_mulVec_eq_iff] at hu
  rw [hp] at hu hpq
  have := hle 3
  simp [E6.toE8] at this hu hpq
  omega

/-- **The bound at node `1`.** Let `ζ` be a coweight of `E₈` whose pairings with the simple roots of `E₆` are
nonnegative and whose pairing with the highest root of `E₆` is at most `1`. If `ζ ≤ h ϖ₁` for the fundamental
coweight `ϖ₁` of the node `1`, then the coordinate of `ζ` at this node is at most `6h`. -/
theorem apply_one_le_of_le_nsmul {h : ℕ} {ζ : Fin 8 → ℤ} (h1 : ζ ≤ h • ![15, 8, 10, 5, 12, 9, 6, 3])
    (h2 : 0 ≤ pairingsE6 ζ) (h3 : form (E6.toE8 E6.highestRoot) ζ ≤ 1) : ζ 1 ≤ 6 * h := by
  have hγ : cartan *ᵥ (h • ![15, 8, 10, 5, 12, 9, 6, 3]) = ![0, (h : ℤ), 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_smul, show cartan *ᵥ ![15, 8, 10, 5, 12, 9, 6, 3] = ![0, 1, 0, 0, 0, 0, 0, 0] by decide]
    simp
  obtain ⟨u, hu, hle⟩ := exists_le_sub (hγ ▸ fun i ↦ by fin_cases i <;> simp) h1 h2 h3
  have hp : pairingsE6 (h • ![15, 8, 10, 5, 12, 9, 6, 3]) = ![0, (h : ℤ), 0, 0, 0, 0] := by
    ext i
    rw [pairingsE6, hγ]
    fin_cases i <;> rfl
  obtain ⟨p, q, ha, hpq⟩ := E6.minuscule_cases (pairingsE6 (h • ![15, 8, 10, 5, 12, 9, 6, 3]))
  rw [ha, E6.cartan_mulVec_eq_iff] at hu
  rw [hp] at hu hpq
  have := hle 1
  simp [E6.toE8] at this hu hpq
  omega

end E8

end Functoriality
