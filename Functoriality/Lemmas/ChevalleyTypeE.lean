/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyTable
public import Functoriality.Lemmas.ExceptionalCoordinates
public import Functoriality.Lemmas.SimplyLacedConstants
import Mathlib.Tactic.Ring

/-!
# Chevalley tables of the types E₆, E₇ and E₈

The coordinates are those of `Functoriality/Lemmas/ExceptionalRoots.lean`: node `0` is the branch node, and the arms are
`1`, then `2, 3`, then `4, 5` (type E₆), `4, 5, 6` (type E₇) or `4, 5, 6, 7` (type E₈). All roots have the same length.
For each of the three types there are, in the namespaces `E8`, `E7` and `E6`:

* `titsForm v`, half of the norm of `v`: the sum of the squares of the coordinates minus the sum of the products over
  the edges of the diagram. The roots are the vectors with the value `1`.
* `rootSystem`, the root system in simple root coordinates; its predicate `IsRoot` is the one of the namespace.
  `hasCartanType` compares it with the Dynkin type in Mathlib's numbering of the nodes.
* `rootTable`, the list of the positive roots by their heights, and `card_root`, the number of the roots:
  `72`, `126` and `240`. The heights go up to `11`, `17` and `29`, and `level_topHeight` says that `highestRoot` is the
  only root of the greatest height. The table gives the instances `DecidablePred rootSystem.IsRoot` and
  `Fintype rootSystem.Root`.
* `structConst`, the structure constants. They are `N(v, w) = ±1` if `v + w` is a root, and `0` otherwise. The sign is
  `(-1) ^ signForm v w`, where `signForm` is a bilinear form, times a correction for negative roots, see
  `Functoriality.signedStructConst`.
* `chevalleyTable`, the Chevalley table. Over each commutative ring `R` the Lie algebra is
  `ChevalleyAlgebra chevalleyTable.constants R`.

The bilinear form is the sum of the products `v i * w j` over the edges between a node `i` in `{0, 3, 5, 7}` and a node
`j` in `{1, 2, 4, 6}`. It respects the symmetry of the diagram of type E₆.
-/

@[expose] public section

open Matrix

namespace Functoriality

namespace E8

/-- Half of the norm of a vector of the root lattice of type E₈ in simple root coordinates. -/
def titsForm (v : Fin 8 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 -
    (v 0 * v 1 + v 0 * v 2 + v 2 * v 3 + v 0 * v 4 + v 4 * v 5 + v 5 * v 6 + v 6 * v 7)

/-- The Tits form is half of the norm. -/
theorem form_self (v : Fin 8 → ℤ) : form v v = 2 * titsForm v := by
  simp only [form, titsForm, cartan, dotProduct, mulVec, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The roots are the integral vectors on which the Tits form has the value one. -/
theorem isRoot_iff_titsForm (v : Fin 8 → ℤ) : IsRoot v ↔ titsForm v = 1 := by
  rw [IsRoot, form_self]
  omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 8) (h : i ≠ j) : cartan i j ≤ 0 :=
  (by decide : ∀ p : Fin 8 × Fin 8, p.1 ≠ p.2 → cartan p.1 p.2 ≤ 0) (i, j) h

/-- **The root system of type E₈** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 8 :=
  .ofPosDef cartan posDef_cartan (by decide) cartan_nonpos

/-- The Cartan matrix of the root system is the one of the project. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = cartan :=
  rfl

/-- The roots of the root system are the roots of the project. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 8 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The numbering of the nodes used here, as a function of the numbering in Mathlib and Bourbaki. -/
def ofBourbaki : Fin 8 ≃ Fin 8 where
  toFun := ![3, 1, 2, 0, 4, 5, 6, 7]
  invFun := toBourbaki
  left_inv := by decide
  right_inv := by decide

/-- The base of the simple roots has the Cartan type E₈. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base .E8 :=
  rootSystem.hasCartanType ofBourbaki fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_E8, cartan_rootSystem, cartan_eq_submatrix, submatrix_apply]
    exact congrArg₂ _ (ofBourbaki.left_inv i) (ofBourbaki.left_inv j)

/-- **The positive roots of type E₈**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (titsForm v = 1)) (fun v ↦ decide_eq_true_iff.trans (isRoot_iff_titsForm v).symm)
    [[], [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000], [11, 110, 1100, 110000, 10001000, 10100000, 11000000],
     [111, 1110, 10001100, 10101000, 10110000, 11001000, 11100000],
     [1111, 10001110, 10101100, 10111000, 11001100, 11101000, 11110000],
     [10001111, 10101110, 10111100, 11001110, 11101100, 11111000, 21101000],
     [10101111, 10111110, 11001111, 11101110, 11111100, 21101100, 21111000],
     [10111111, 11101111, 11111110, 21101110, 21102100, 21111100, 21211000],
     [11111111, 21101111, 21102110, 21111110, 21112100, 21211100],
     [21102111, 21102210, 21111111, 21112110, 21211110, 21212100],
     [21102211, 21112111, 21112210, 21211111, 21212110, 31212100],
     [21102221, 21112211, 21212111, 21212210, 31212110, 32212100], [21112221, 21212211, 31212111, 31212210, 32212110],
     [21212221, 31212211, 31213210, 32212111, 32212210], [31212221, 31213211, 32212211, 32213210],
     [31213221, 32212221, 32213211, 42213210], [31213321, 32213221, 42213211, 42313210],
     [32213321, 42213221, 42313211, 42323210], [42213321, 42313221, 42323211], [42214321, 42313321, 42323221],
     [42314321, 42323321], [42324321, 52314321], [52324321, 53314321], [52424321, 53324321], [53424321], [63424321],
     [63425321], [63425421], [63425431], [63425432]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type E₈** is `240`. -/
theorem card_root : Nat.card rootSystem.Root = 240 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The highest root is the only root of height `29`, and there are no roots of a greater height. -/
theorem level_topHeight : rootTable.topHeight = 29 ∧ rootTable.level 29 = [highestRoot] := by
  decide +kernel

/-- The bilinear form that gives the signs of the structure constants of type E₈. -/
def signForm (v w : Fin 8 → ℤ) : ℤ :=
  v 0 * (w 1 + w 2 + w 4) + v 3 * w 2 + v 5 * (w 4 + w 6) + v 7 * w 6

/-- **The structure constants of type E₈**, as a function of the coordinates of two roots. -/
def structConst : (Fin 8 → ℤ) → (Fin 8 → ℤ) → ℤ :=
  signedStructConst (fun v ↦ titsForm v = 1) signForm

/-- An order of the nodes in which the nodes `1, 2, 4, 6` come first. -/
private def nodeOrder : Fin 8 ≃ Fin 8 where
  toFun := ![1, 2, 4, 6, 0, 3, 5, 7]
  invFun := ![4, 0, 1, 5, 2, 6, 3, 7]
  left_inv := by decide
  right_inv := by decide

/-- The sign form is the opposite of the ordered form of the Cartan matrix. -/
private theorem orderedSignForm_eq (v w : Fin 8 → ℤ) :
    (cartan.submatrix nodeOrder nodeOrder).orderedSignForm (v ∘ nodeOrder) (w ∘ nodeOrder) = -signForm v w := by
  rw [orderedSignForm_apply]
  simp only [Fin.sum_univ_eight, Function.comp_apply, submatrix_apply, nodeOrder, Equiv.coe_fn_mk, signForm]
  simp [cartan]
  ring

/-- The structure constants belong to a Chevalley basis. -/
theorem exists_constants :
    ∃ c : rootSystem.rootPairing.ChevalleyConstants, c.structConst = fun v w ↦ structConst v.1 w.1 :=
  ⟨simplyLacedConstants (isRoot := fun v ↦ titsForm v = 1) (G := signForm) nodeOrder posDef_cartan (by decide)
    cartan_nonpos (fun v ↦ (isRoot_iff_titsForm v).symm) fun v w ↦ by
      rw [orderedSignForm_eq, add_neg_cancel]
      exact Even.zero, funext₂ (simplyLacedConstants_structConst _ _ _ _ _ _)⟩

/-- **The Chevalley table of type E₈.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := exists_constants
  nodeSign := ![-1, 1, 1, -1, 1, -1, 1, -1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end E8

namespace E7

/-- Half of the norm of a vector of the root lattice of type E₇ in simple root coordinates. -/
def titsForm (v : Fin 7 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 -
    (v 0 * v 1 + v 0 * v 2 + v 2 * v 3 + v 0 * v 4 + v 4 * v 5 + v 5 * v 6)

/-- The Tits form is half of the norm. -/
theorem form_self (v : Fin 7 → ℤ) : form v v = 2 * titsForm v := by
  simp only [form, titsForm, cartan, E8.cartan, dotProduct, mulVec, Fin.sum_univ_seven, submatrix_apply,
    Fin.reduceCastSucc, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The roots are the integral vectors on which the Tits form has the value one. -/
theorem isRoot_iff_titsForm (v : Fin 7 → ℤ) : IsRoot v ↔ titsForm v = 1 := by
  rw [IsRoot, form_self]
  omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 7) (h : i ≠ j) : cartan i j ≤ 0 :=
  (by decide : ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 → cartan p.1 p.2 ≤ 0) (i, j) h

/-- **The root system of type E₇** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 7 :=
  .ofPosDef cartan posDef_cartan (by decide) cartan_nonpos

/-- The Cartan matrix of the root system is the one of the project. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = cartan :=
  rfl

/-- The roots of the root system are the roots of the project. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 7 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The numbering of the nodes used here, as a function of the numbering in Mathlib and Bourbaki. -/
def ofBourbaki : Fin 7 ≃ Fin 7 where
  toFun := ![3, 1, 2, 0, 4, 5, 6]
  invFun := toBourbaki
  left_inv := by decide
  right_inv := by decide

/-- The base of the simple roots has the Cartan type E₇. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base .E7 :=
  rootSystem.hasCartanType ofBourbaki fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_E7, cartan_rootSystem, cartan_eq_submatrix, submatrix_apply]
    exact congrArg₂ _ (ofBourbaki.left_inv i) (ofBourbaki.left_inv j)

/-- **The positive roots of type E₇**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (titsForm v = 1)) (fun v ↦ decide_eq_true_iff.trans (isRoot_iff_titsForm v).symm)
    [[], [1, 10, 100, 1000, 10000, 100000, 1000000], [11, 110, 11000, 1000100, 1010000, 1100000],
     [111, 1000110, 1010100, 1011000, 1100100, 1110000], [1000111, 1010110, 1011100, 1100110, 1110100, 1111000],
     [1010111, 1011110, 1100111, 1110110, 1111100, 2110100], [1011111, 1110111, 1111110, 2110110, 2111100],
     [1111111, 2110111, 2110210, 2111110, 2121100], [2110211, 2111111, 2111210, 2121110],
     [2110221, 2111211, 2121111, 2121210], [2111221, 2121211, 3121210], [2121221, 3121211, 3221210],
     [3121221, 3221211], [3121321, 3221221], [3221321], [4221321], [4231321], [4232321]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type E₇** is `126`. -/
theorem card_root : Nat.card rootSystem.Root = 126 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The highest root is the only root of height `17`, and there are no roots of a greater height. -/
theorem level_topHeight : rootTable.topHeight = 17 ∧ rootTable.level 17 = [highestRoot] := by
  decide +kernel

/-- The bilinear form that gives the signs of the structure constants of type E₇. -/
def signForm (v w : Fin 7 → ℤ) : ℤ :=
  v 0 * (w 1 + w 2 + w 4) + v 3 * w 2 + v 5 * (w 4 + w 6)

/-- **The structure constants of type E₇**, as a function of the coordinates of two roots. -/
def structConst : (Fin 7 → ℤ) → (Fin 7 → ℤ) → ℤ :=
  signedStructConst (fun v ↦ titsForm v = 1) signForm

/-- An order of the nodes in which the nodes `1, 2, 4, 6` come first. -/
private def nodeOrder : Fin 7 ≃ Fin 7 where
  toFun := ![1, 2, 4, 6, 0, 3, 5]
  invFun := ![4, 0, 1, 5, 2, 6, 3]
  left_inv := by decide
  right_inv := by decide

/-- The sign form is the opposite of the ordered form of the Cartan matrix. -/
private theorem orderedSignForm_eq (v w : Fin 7 → ℤ) :
    (cartan.submatrix nodeOrder nodeOrder).orderedSignForm (v ∘ nodeOrder) (w ∘ nodeOrder) = -signForm v w := by
  rw [orderedSignForm_apply]
  simp only [Fin.sum_univ_seven, Function.comp_apply, submatrix_apply, nodeOrder, Equiv.coe_fn_mk, signForm]
  simp [cartan, E8.cartan]
  ring

/-- The structure constants belong to a Chevalley basis. -/
theorem exists_constants :
    ∃ c : rootSystem.rootPairing.ChevalleyConstants, c.structConst = fun v w ↦ structConst v.1 w.1 :=
  ⟨simplyLacedConstants (isRoot := fun v ↦ titsForm v = 1) (G := signForm) nodeOrder posDef_cartan (by decide)
    cartan_nonpos (fun v ↦ (isRoot_iff_titsForm v).symm) fun v w ↦ by
      rw [orderedSignForm_eq, add_neg_cancel]
      exact Even.zero, funext₂ (simplyLacedConstants_structConst _ _ _ _ _ _)⟩

/-- **The Chevalley table of type E₇.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := exists_constants
  nodeSign := ![-1, 1, 1, -1, 1, -1, 1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end E7

namespace E6

/-- Half of the norm of a vector of the root lattice of type E₆ in simple root coordinates. -/
def titsForm (v : Fin 6 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 -
    (v 0 * v 1 + v 0 * v 2 + v 2 * v 3 + v 0 * v 4 + v 4 * v 5)

/-- The Tits form is half of the norm. -/
theorem form_self (v : Fin 6 → ℤ) : form v v = 2 * titsForm v := by
  simp only [form, titsForm, cartan, E7.cartan, E8.cartan, dotProduct, mulVec, Fin.sum_univ_six, submatrix_apply,
    Fin.reduceCastSucc, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The roots are the integral vectors on which the Tits form has the value one. -/
theorem isRoot_iff_titsForm (v : Fin 6 → ℤ) : IsRoot v ↔ titsForm v = 1 := by
  rw [IsRoot, form_self]
  omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 6) (h : i ≠ j) : cartan i j ≤ 0 :=
  (by decide : ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → cartan p.1 p.2 ≤ 0) (i, j) h

/-- **The root system of type E₆** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 6 :=
  .ofPosDef cartan posDef_cartan (by decide) cartan_nonpos

/-- The Cartan matrix of the root system is the one of the project. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = cartan :=
  rfl

/-- The roots of the root system are the roots of the project. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 6 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The numbering of the nodes used here, as a function of the numbering in Mathlib and Bourbaki. -/
def ofBourbaki : Fin 6 ≃ Fin 6 where
  toFun := ![3, 1, 2, 0, 4, 5]
  invFun := toBourbaki
  left_inv := by decide
  right_inv := by decide

/-- The base of the simple roots has the Cartan type E₆. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base .E6 :=
  rootSystem.hasCartanType ofBourbaki fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_E6, cartan_rootSystem, cartan_eq_submatrix, submatrix_apply]
    exact congrArg₂ _ (ofBourbaki.left_inv i) (ofBourbaki.left_inv j)

/-- **The positive roots of type E₆**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (titsForm v = 1)) (fun v ↦ decide_eq_true_iff.trans (isRoot_iff_titsForm v).symm)
    [[], [1, 10, 100, 1000, 10000, 100000], [11, 1100, 100010, 101000, 110000],
     [100011, 101010, 101100, 110010, 111000], [101011, 101110, 110011, 111010, 111100],
     [101111, 111011, 111110, 211010], [111111, 211011, 211110], [211021, 211111, 212110], [211121, 212111], [212121],
     [312121], [322121]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type E₆** is `72`. -/
theorem card_root : Nat.card rootSystem.Root = 72 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The highest root is the only root of height `11`, and there are no roots of a greater height. -/
theorem level_topHeight : rootTable.topHeight = 11 ∧ rootTable.level 11 = [highestRoot] := by
  decide +kernel

/-- The bilinear form that gives the signs of the structure constants of type E₆. -/
def signForm (v w : Fin 6 → ℤ) : ℤ :=
  v 0 * (w 1 + w 2 + w 4) + v 3 * w 2 + v 5 * w 4

/-- **The structure constants of type E₆**, as a function of the coordinates of two roots. -/
def structConst : (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℤ :=
  signedStructConst (fun v ↦ titsForm v = 1) signForm

/-- An order of the nodes in which the nodes `1, 2, 4` come first. -/
private def nodeOrder : Fin 6 ≃ Fin 6 where
  toFun := ![1, 2, 4, 0, 3, 5]
  invFun := ![3, 0, 1, 4, 2, 5]
  left_inv := by decide
  right_inv := by decide

/-- The sign form is the opposite of the ordered form of the Cartan matrix. -/
private theorem orderedSignForm_eq (v w : Fin 6 → ℤ) :
    (cartan.submatrix nodeOrder nodeOrder).orderedSignForm (v ∘ nodeOrder) (w ∘ nodeOrder) = -signForm v w := by
  rw [orderedSignForm_apply]
  simp only [Fin.sum_univ_six, Function.comp_apply, submatrix_apply, nodeOrder, Equiv.coe_fn_mk, signForm]
  simp [cartan, E7.cartan, E8.cartan]
  ring

/-- The structure constants belong to a Chevalley basis. -/
theorem exists_constants :
    ∃ c : rootSystem.rootPairing.ChevalleyConstants, c.structConst = fun v w ↦ structConst v.1 w.1 :=
  ⟨simplyLacedConstants (isRoot := fun v ↦ titsForm v = 1) (G := signForm) nodeOrder posDef_cartan (by decide)
    cartan_nonpos (fun v ↦ (isRoot_iff_titsForm v).symm) fun v w ↦ by
      rw [orderedSignForm_eq, add_neg_cancel]
      exact Even.zero, funext₂ (simplyLacedConstants_structConst _ _ _ _ _ _)⟩

/-- **The Chevalley table of type E₆.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := exists_constants
  nodeSign := ![-1, 1, 1, -1, 1, -1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end E6

end Functoriality
