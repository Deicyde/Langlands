/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# Coordinates in the root systems of type E₆, E₇, E₈ and F₄

This file collects facts on the exceptional root systems in coordinates that several other files need.

* **Types E₆, E₇ and E₈**, in the numbering of the nodes from `Functoriality.Lemmas.ExceptionalRoots`. The map
  `toBourbaki` between the two numberings is an involution. The Cartan matrices are positive definite; TauCeti proves
  this for the matrices of Mathlib. The roots are the vectors in the set `Matrix.normTwoShell` of TauCeti. The lemmas
  `E6.cartan_mulVec` and `E8.cartan_mulVec` write out the product `C v` of the Cartan matrix `C` with a vector `v`, and
  `E6.opposition` is the symmetry of the diagram of type E₆ that exchanges the two long arms
  (`E6.toBourbaki_opposition` compares it with TauCeti).
* **Type F₄**, in the numbering of Mathlib's matrix `CartanMatrix.F₄`. The highest root is `F4.highestRoot`, its coroot
  is `F4.highestCoroot`, and `F4.pairing` is the pairing of roots with coroots. The theorems
  `F4.isGreatest_highestRoot` and `F4.exists_root_eq_and_coroot_eq` compare them with the root datum of TauCeti.

If `v` is the vector of coordinates of a cocharacter with respect to the simple coroots, then `C v` is the vector of its
pairings with the simple roots.

The files that use this one belong to Theorems 15.3, 19.7, 21.7, 21.12, 21.13, 24.2, 26.6, 30.13, 35.8, 37.10, 40.6 and
45.8.
-/

@[expose] public section

open Matrix TauCeti

namespace Functoriality

/-! ### Type E₈ -/

namespace E8

/-- The map between the two numberings of the nodes is an involution. -/
theorem toBourbaki_involutive : Function.Involutive toBourbaki := by
  intro i
  revert i
  decide

/-- The roots of type E₈ are the vectors of norm two for the Cartan matrix, in the notation of TauCeti. -/
theorem mem_normTwoShell_cartan {v : Fin 8 → ℤ} : v ∈ cartan.normTwoShell ↔ IsRoot v := mem_normTwoShell

/-- The Cartan matrix of type E₈ is positive definite. -/
theorem posDef_cartan : cartan.PosDef := by
  rw [cartan_eq_submatrix]
  exact ((posDef_map_intCast_iff (K := ℚ)).1 posDef_map_intCast_cartanMatrix_E8).submatrix
    toBourbaki_involutive.injective

/-- The product of the Cartan matrix of type E₈ with a vector, written out. -/
theorem cartan_mulVec (v : Fin 8 → ℤ) : cartan *ᵥ v = ![2 * v 0 - v 1 - v 2 - v 4, 2 * v 1 - v 0,
    2 * v 2 - v 0 - v 3, 2 * v 3 - v 2, 2 * v 4 - v 0 - v 5, 2 * v 5 - v 4 - v 6, 2 * v 6 - v 5 - v 7,
    2 * v 7 - v 6] := by
  ext i
  fin_cases i <;> simp [cartan, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

end E8

/-! ### Type E₇ -/

namespace E7

/-- The map between the two numberings of the nodes is an involution. -/
theorem toBourbaki_involutive : Function.Involutive toBourbaki := by
  intro i
  revert i
  decide

/-- The roots of type E₇ are the vectors of norm two for the Cartan matrix, in the notation of TauCeti. -/
theorem mem_normTwoShell_cartan {v : Fin 7 → ℤ} : v ∈ cartan.normTwoShell ↔ IsRoot v := mem_normTwoShell

/-- The Cartan matrix of type E₇ is positive definite. -/
theorem posDef_cartan : cartan.PosDef :=
  E8.posDef_cartan.submatrix (Fin.castSucc_injective 7)

/-- The Cartan matrix of type E₇ is positive definite. The Lie algebra `Matrix.ShellLieAlgebra cartan` needs this as an
instance. -/
instance instFactPosDefCartan : Fact cartan.PosDef := ⟨posDef_cartan⟩

/-- The Cartan matrix of type E₇ has an even diagonal. The Lie algebra `Matrix.ShellLieAlgebra cartan` needs this as an
instance. -/
instance instFactEvenDiagCartan : Fact (∀ i, Even (cartan i i)) := ⟨by decide⟩

/-- The Cartan matrix of type E₇ has determinant `2`. -/
theorem det_cartan : cartan.det = 2 := by
  rw [cartan_eq_submatrix]
  exact (det_submatrix_equiv_self toBourbaki_involutive.toPerm _).trans CartanMatrix.E₇_det

end E7

/-! ### Type E₆ -/

namespace E6

/-- The map between the two numberings of the nodes is an involution. -/
theorem toBourbaki_involutive : Function.Involutive toBourbaki := by
  intro i
  revert i
  decide

/-- The roots of type E₆ are the vectors of norm two for the Cartan matrix, in the notation of TauCeti. -/
theorem mem_normTwoShell_cartan {v : Fin 6 → ℤ} : v ∈ cartan.normTwoShell ↔ IsRoot v := mem_normTwoShell

/-- The Cartan matrix of type E₆ is positive definite. -/
theorem posDef_cartan : cartan.PosDef :=
  E7.posDef_cartan.submatrix (Fin.castSucc_injective 6)

/-- The Cartan matrix of type E₆ is positive definite. The Lie algebra `Matrix.ShellLieAlgebra cartan` needs this as an
instance. -/
instance instFactPosDefCartan : Fact cartan.PosDef := ⟨posDef_cartan⟩

/-- The Cartan matrix of type E₆ has an even diagonal. The Lie algebra `Matrix.ShellLieAlgebra cartan` needs this as an
instance. -/
instance instFactEvenDiagCartan : Fact (∀ i, Even (cartan i i)) := ⟨by decide⟩

/-- The Cartan matrix of type E₆ has determinant `3`. -/
theorem det_cartan : cartan.det = 3 := by
  rw [cartan_eq_submatrix]
  exact (det_submatrix_equiv_self toBourbaki_involutive.toPerm _).trans CartanMatrix.E₆_det

/-- The product of the Cartan matrix of type E₆ with a vector, written out. -/
theorem cartan_mulVec (v : Fin 6 → ℤ) : cartan *ᵥ v = ![2 * v 0 - v 1 - v 2 - v 4, 2 * v 1 - v 0,
    2 * v 2 - v 0 - v 3, 2 * v 3 - v 2, 2 * v 4 - v 0 - v 5, 2 * v 5 - v 4] := by
  ext i
  fin_cases i <;> simp [cartan, E7.cartan, E8.cartan, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The symmetry of the Dynkin diagram of type E₆ that exchanges the two long arms `2, 3` and `4, 5`. -/
def opposition : Equiv.Perm (Fin 6) :=
  ⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩

/-- The permutation `opposition` is a symmetry of the Cartan matrix. -/
theorem submatrix_opposition : cartan.submatrix opposition opposition = cartan := by decide

/-- In Bourbaki's numbering `opposition` is the permutation `graphPermE6` of TauCeti. By the theorem
`TauCeti.DynkinType.opposition_E6` this is the opposition involution `i ↦ i*`, for which the longest element of the Weyl
group maps the simple root `α_i` to `-α_{i*}`. -/
theorem toBourbaki_opposition (i : Fin 6) : toBourbaki (opposition i) = graphPermE6 (toBourbaki i) := by
  fin_cases i <;> simp [toBourbaki, opposition]

end E6

/-! ### Type F₄ -/

namespace F4

/-- The highest root `2342` of type F₄ in simple root coordinates. The simple roots `a, b, c, d` are numbered from `0`
to `3` as in Mathlib's `CartanMatrix.F₄`; the first two are long and the other two are short. -/
def highestRoot : Fin 4 → ℤ := ![2, 3, 4, 2]

/-- The coroot of the highest root of type F₄ in simple coroot coordinates. -/
def highestCoroot : Fin 4 → ℤ := ![2, 3, 2, 1]

/-- The pairing of a vector `β` in simple root coordinates with a vector `μ` in simple coroot coordinates, for type
F₄. -/
def pairing (β μ : Fin 4 → ℤ) : ℤ := β ⬝ᵥ CartanMatrix.F₄ *ᵥ μ

/-- The inverse of the Cartan matrix of type F₄. -/
private def cartanInv : Matrix (Fin 4) (Fin 4) ℤ := !![2, 3, 4, 2; 3, 6, 8, 4; 2, 4, 6, 3; 1, 2, 3, 2]

/-- A vector in simple root coordinates that gives a root of F₄ in the table of TauCeti is the product of the entry in
the table with the inverse of the Cartan matrix. -/
private theorem exists_vecMul_cartanInv_eq {β : Fin 4 → ℤ}
    (hβ : β ᵥ* CartanMatrix.F₄ ∈ Set.range DynkinType.f4SimplyConnectedRootDatum.root) :
    ∃ i, DynkinType.f4Root i ᵥ* cartanInv = β := by
  obtain ⟨i, hi⟩ := hβ
  rw [DynkinType.f4SimplyConnectedRootDatum_root] at hi
  exact ⟨i, by rw [hi, vecMul_vecMul, show CartanMatrix.F₄ * cartanInv = 1 by decide, vecMul_one]⟩

/-- The vector `highestRoot` is the highest root of F₄. The roots are taken from the simply connected root datum of
TauCeti, which gives them in fundamental weight coordinates. -/
theorem isGreatest_highestRoot :
    IsGreatest {β | β ᵥ* CartanMatrix.F₄ ∈ Set.range DynkinType.f4SimplyConnectedRootDatum.root} highestRoot := by
  refine ⟨⟨23, by rw [DynkinType.f4SimplyConnectedRootDatum_root]; decide⟩, fun β hβ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_vecMul_cartanInv_eq hβ
  exact (by decide : ∀ i j, (DynkinType.f4Root i ᵥ* cartanInv) j ≤ highestRoot j) i

/-- The vector `highestCoroot` is the coroot of the highest root of F₄. -/
theorem exists_root_eq_and_coroot_eq :
    ∃ i, DynkinType.f4SimplyConnectedRootDatum.root i = highestRoot ᵥ* CartanMatrix.F₄ ∧
      DynkinType.f4SimplyConnectedRootDatum.coroot i = highestCoroot := by
  rw [DynkinType.f4SimplyConnectedRootDatum_root, DynkinType.f4SimplyConnectedRootDatum_coroot]
  decide

/-- The simple roots `b, c, d` of F₄ form a diagram of type C₃, and `0122` is the highest root in their span. -/
theorem isGreatest_root_C3 :
    IsGreatest {β | β ᵥ* CartanMatrix.F₄ ∈ Set.range DynkinType.f4SimplyConnectedRootDatum.root ∧ β 0 = 0}
      ![0, 1, 2, 2] := by
  refine ⟨⟨⟨9, by rw [DynkinType.f4SimplyConnectedRootDatum_root]; decide⟩, rfl⟩, fun β ⟨hβ, h₀⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_vecMul_cartanInv_eq hβ
  exact (by decide : ∀ i, (DynkinType.f4Root i ᵥ* cartanInv) 0 = 0 →
    ∀ j, (DynkinType.f4Root i ᵥ* cartanInv) j ≤ ![0, 1, 2, 2] j) i h₀

end F4

end Functoriality
