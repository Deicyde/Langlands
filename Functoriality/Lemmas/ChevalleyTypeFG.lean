/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyFolding
public import Functoriality.Lemmas.ChevalleyTypeE
import Mathlib.Data.Nat.Prime.Int

/-!
# Chevalley tables of the types F₄ and G₂

These are the exceptional types with two root lengths. The numbering of the nodes is that of Mathlib's matrices
`CartanMatrix.F₄` and `CartanMatrix.G₂`, with the entries `⟨αᵢ, αⱼ^∨⟩`:

* type F₄ is the chain `0 - 1 => 2 - 3`. The nodes `0` and `1` are long, and the nodes `2` and `3` are short;
* type G₂ has the long node `0` and the short node `1`.

The norm is normalized in such a way that the short roots have norm `1`; the long roots have norm `2` in type F₄, and
norm `3` in type G₂. For each of the two types there are, in the namespaces `F4` and `G2`:

* `norm`, and the predicate `IsRoot`: the roots are the integral vectors with the norm of a short or of a long root;
* `rootSystem`, the root system in simple root coordinates, with `cartan_rootSystem` and `hasCartanType` for the
  comparison with Mathlib's Cartan matrices;
* `rootTable`, the list of the positive roots by their heights, and `card_root`, the number of the roots: `48` and `12`.
  The heights go up to `11` and `5`, and `level_topHeight` says that `highestRoot` is the only root of the greatest
  height. The table gives the instances `DecidablePred rootSystem.IsRoot` and `Fintype rootSystem.Root`;
* `folding`: the root system is the folding of the one of type E₆ by the symmetry of order two of its diagram, or of the
  one of type D₄ by a symmetry of order three;
* `structConst`, the structure constants, and `chevalleyTable`, the Chevalley table. The constants are the sums of those
  of E₆ or D₄ in `CoordinateFolding.structConst`. Their absolute values are at most `2` in type F₄ and at most `3` in
  type G₂.

The namespace `D4` contains the same for type D₄. There node `0` is the branch node, so that the nodes `0`, `1`, `2`,
`4` of E₆ form a subsystem of this type.
-/

@[expose] public section

open Matrix

namespace Functoriality

/-- If a sum of four squares is not positive, then its terms are zero. -/
private theorem eq_zero_of_sum_sq_nonpos {a b c d : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (pow_eq_zero_iff two_ne_zero).mp (by linarith)

namespace D4

/-- The Cartan matrix of type D₄, with node `0` the branch node. -/
def cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1, -1, -1;
     -1,  2,  0,  0;
     -1,  0,  2,  0;
     -1,  0,  0,  2]

/-- Half of the norm of a vector of the root lattice of type D₄ in simple root coordinates. -/
def titsForm (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (v 0 * v 1 + v 0 * v 2 + v 0 * v 3)

/-- The Tits form is half of the norm. -/
theorem dotProduct_cartan_mulVec_self (v : Fin 4 → ℤ) : v ⬝ᵥ cartan *ᵥ v = 2 * titsForm v := by
  simp only [titsForm, cartan, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The roots of type D₄: the vectors of norm two in the root lattice. -/
def IsRoot (v : Fin 4 → ℤ) : Prop := v ⬝ᵥ cartan *ᵥ v = 2

/-- It is decidable whether a vector is a root. -/
instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (v ⬝ᵥ cartan *ᵥ v = 2))

/-- The roots are the integral vectors on which the Tits form has the value one. -/
theorem isRoot_iff_titsForm (v : Fin 4 → ℤ) : IsRoot v ↔ titsForm v = 1 := by
  rw [IsRoot, dotProduct_cartan_mulVec_self]
  omega

/-- The Cartan matrix of type D₄ is positive definite. -/
theorem posDef_cartan : cartan.PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by decide)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_cartan_mulVec_self]
  by_contra h
  have h1 : v 0 ^ 2 + (2 * v 1 - v 0) ^ 2 + (2 * v 2 - v 0) ^ 2 + (2 * v 3 - v 0) ^ 2 = 4 * titsForm v := by
    rw [titsForm]
    ring
  obtain ⟨h2, h3, h4, h5⟩ := eq_zero_of_sum_sq_nonpos (h1.trans_le (by omega))
  refine hv (funext fun i ↦ ?_)
  fin_cases i <;> simp <;> omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 4) (h : i ≠ j) : cartan i j ≤ 0 :=
  (by decide : ∀ p : Fin 4 × Fin 4, p.1 ≠ p.2 → cartan p.1 p.2 ≤ 0) (i, j) h

/-- **The root system of type D₄** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 4 :=
  .ofPosDef cartan posDef_cartan (by decide) cartan_nonpos

/-- The Cartan matrix of the root system. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = cartan :=
  rfl

/-- The roots of the root system are the vectors with the property `IsRoot`. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 4 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The base of the simple roots has the Cartan type D₄. The branch node has the number `2` in Mathlib. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base (.D 4) :=
  rootSystem.hasCartanType (Equiv.swap (0 : Fin 4) (2 : Fin 4)) fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_D]
    exact (by decide : ∀ p : Fin 4 × Fin 4, cartan (Equiv.swap 0 2 p.1) (Equiv.swap 0 2 p.2) =
      CartanMatrix.D 4 p.1 p.2) (i, j)

/-- **The positive roots of type D₄**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (titsForm v = 1)) (fun v ↦ decide_eq_true_iff.trans (isRoot_iff_titsForm v).symm)
    [[], [1, 10, 100, 1000], [1001, 1010, 1100], [1011, 1101, 1110], [1111], [2111]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type D₄** is `24`. -/
theorem card_root : Nat.card rootSystem.Root = 24 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The bilinear form that gives the signs of the structure constants of type D₄. -/
def signForm (v w : Fin 4 → ℤ) : ℤ :=
  v 0 * (w 1 + w 2 + w 3)

/-- **The structure constants of type D₄**, as a function of the coordinates of two roots. -/
def structConst : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℤ :=
  signedStructConst (fun v ↦ titsForm v = 1) signForm

/-- An order of the nodes in which the nodes `1, 2, 3` come first. -/
private def nodeOrder : Fin 4 ≃ Fin 4 where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- The sign form is the opposite of the ordered form of the Cartan matrix. -/
private theorem orderedSignForm_eq (v w : Fin 4 → ℤ) :
    (cartan.submatrix nodeOrder nodeOrder).orderedSignForm (v ∘ nodeOrder) (w ∘ nodeOrder) = -signForm v w := by
  rw [orderedSignForm_apply]
  simp only [Fin.sum_univ_four, Function.comp_apply, submatrix_apply, nodeOrder, Equiv.coe_fn_mk, signForm]
  simp [cartan]
  ring

/-- The structure constants belong to a Chevalley basis. -/
theorem exists_constants :
    ∃ c : rootSystem.rootPairing.ChevalleyConstants, c.structConst = fun v w ↦ structConst v.1 w.1 :=
  ⟨simplyLacedConstants (isRoot := fun v ↦ titsForm v = 1) (G := signForm) nodeOrder posDef_cartan (by decide)
    cartan_nonpos (fun v ↦ (isRoot_iff_titsForm v).symm) fun v w ↦ by
      rw [orderedSignForm_eq, add_neg_cancel]
      exact Even.zero, funext₂ (simplyLacedConstants_structConst _ _ _ _ _ _)⟩

/-- **The Chevalley table of type D₄.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := exists_constants
  nodeSign := ![-1, 1, 1, 1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end D4

namespace F4

/-- The norm of a vector of the root lattice of type F₄ in simple root coordinates, normalized in such a way that the
short roots have norm `1`. -/
def norm (v : Fin 4 → ℤ) : ℤ :=
  2 * v 0 ^ 2 + 2 * v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (2 * v 0 * v 1 + 2 * v 1 * v 2 + v 2 * v 3)

/-- **The roots of type F₄**: the short roots have norm `1` and the long roots have norm `2`. -/
def IsRoot (v : Fin 4 → ℤ) : Prop := norm v = 1 ∨ norm v = 2

/-- It is decidable whether a vector is a root. -/
instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (norm v = 1 ∨ norm v = 2))

/-- The simple roots `0` and `1` are long, and the simple roots `2` and `3` are short. -/
theorem norm_single : ∀ i, norm (Pi.single i 1) = ![2, 2, 1, 1] i := by decide

/-- The Cartan matrix and the norms of the simple roots give the form of the root lattice. -/
theorem dotProduct_mulVec_self (v : Fin 4 → ℤ) :
    v ⬝ᵥ (CartanMatrix.F₄ * diagonal ![2, 2, 1, 1]) *ᵥ v = 2 * norm v := by
  simp only [norm, CartanMatrix.F₄, dotProduct, mulVec, Fin.sum_univ_four, mul_diagonal, Matrix.of_apply,
    Matrix.cons_val]
  ring

/-- The form of the root lattice of type F₄ is positive definite. -/
theorem posDef : (CartanMatrix.F₄ * diagonal ![2, 2, 1, 1]).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by decide)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_self]
  by_contra h
  have h1 : 6 * (2 * v 0 - v 1) ^ 2 + 2 * (3 * v 1 - 2 * v 2) ^ 2 + (2 * v 2 - 3 * v 3) ^ 2 + 3 * v 3 ^ 2 =
      12 * norm v := by
    rw [norm]
    ring
  have h0 := fun a : ℤ ↦ sq_nonneg a
  obtain ⟨h2, h3, h4, h5⟩ := eq_zero_of_sum_sq_nonpos (a := 2 * v 0 - v 1) (b := 3 * v 1 - 2 * v 2)
    (c := 2 * v 2 - 3 * v 3) (d := v 3)
    (by linarith [h0 (2 * v 0 - v 1), h0 (3 * v 1 - 2 * v 2), h0 (2 * v 2 - 3 * v 3), h0 (v 3)])
  refine hv (funext fun i ↦ ?_)
  fin_cases i <;> simp <;> omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 4) (h : i ≠ j) : CartanMatrix.F₄ i j ≤ 0 :=
  (by decide : ∀ p : Fin 4 × Fin 4, p.1 ≠ p.2 → CartanMatrix.F₄ p.1 p.2 ≤ 0) (i, j) h

/-- For a long root the coordinates at the short simple roots are even. -/
theorem two_dvd_of_norm_eq_two {v : Fin 4 → ℤ} (h : norm v = 2) : 2 ∣ v 2 ∧ 2 ∣ v 3 := by
  have h' : Even (v 2 * v 2 + v 3 * v 3 - v 2 * v 3) := by
    rw [norm] at h
    exact ⟨1 - v 0 ^ 2 - v 1 ^ 2 + v 0 * v 1 + v 1 * v 2, by linarith⟩
  simp only [Int.even_sub, Int.even_add, Int.even_mul] at h'
  rw [← even_iff_two_dvd, ← even_iff_two_dvd]
  tauto

/-- **The root system of type F₄** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 4 :=
  .ofSymmetrizable CartanMatrix.F₄ ![2, 2, 1, 1] 2 norm posDef dotProduct_mulVec_self (by decide) cartan_nonpos
    (by decide) two_pos fun v h i ↦ by
      have := two_dvd_of_norm_eq_two h
      fin_cases i <;> simp [this]

/-- The Cartan matrix of the root system is the matrix `CartanMatrix.F₄` of Mathlib. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = CartanMatrix.F₄ :=
  rfl

/-- The roots of the root system are the vectors with the property `IsRoot`. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 4 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The root system is reduced. -/
instance : rootSystem.rootPairing.IsReduced :=
  CoordinateRootSystem.isReduced_ofSymmetrizable _ _ _ _ _ _ _ (by norm_num)

/-- The base of the simple roots has the Cartan type F₄, with the numbering of the nodes in Mathlib and Bourbaki. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base .F4 :=
  rootSystem.hasCartanType (Equiv.refl (Fin 4)) fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_F4]
    rfl

/-- **The positive roots of type F₄**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (IsRoot v)) (fun _ ↦ decide_eq_true_iff)
    [[], [1, 10, 100, 1000], [11, 110, 1100], [111, 120, 1110], [121, 1111, 1120], [122, 1121, 1220], [1122, 1221],
     [1222, 1231], [1232], [1242], [1342], [2342]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type F₄** is `48`. -/
theorem card_root : Nat.card rootSystem.Root = 48 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The highest root is the only root of height `11`, and there are no roots of a greater height. -/
theorem level_topHeight : rootTable.topHeight = 11 ∧ rootTable.level 11 = [highestRoot] := by
  decide +kernel

/-- **The folding of the root system of type E₆ onto the one of type F₄.** The long nodes `0`, `1` come from the nodes
`1`, `0` of E₆, and the short nodes `2`, `3` come from the orbits `{2, 4}`, `{3, 5}`. -/
def folding : CoordinateFolding E6.chevalleyTable rootTable where
  node := ![1, 0, 2, 3, 2, 3]
  node_surjective := by decide
  fold x := ![x 1, x 0, x 2 + x 4, x 3 + x 5]
  fold_apply x j := by fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_six]
  fibre a := if a 2 % 2 = 0 ∧ a 3 % 2 = 0 then [![a 1, a 0, a 2 / 2, a 3 / 2, a 2 / 2, a 3 / 2]] else
    [![a 1, a 0, (a 2 + 1) / 2, (a 3 + 1) / 2, a 2 / 2, a 3 / 2],
      ![a 1, a 0, a 2 / 2, a 3 / 2, (a 2 + 1) / 2, (a 3 + 1) / 2]]
  cartan_fold := by decide
  isRoot_fold := by decide +kernel
  fibre_perm := by decide +kernel
  fibre_ne_nil := by decide +kernel
  coroot_fold := by decide +kernel
  fibreSum_fold := by decide +kernel
  natAbs_fibreSum := by decide +kernel

/-- **The structure constants of type F₄**, as a function of the coordinates of two roots. -/
def structConst : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℤ :=
  folding.structConst

/-- **The Chevalley table of type F₄.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := folding.exists_constants
  nodeSign := ![1, -1, 1, -1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end F4

namespace G2

/-- The norm of a vector of the root lattice of type G₂ in simple root coordinates, normalized in such a way that the
short roots have norm `1`. -/
def norm (v : Fin 2 → ℤ) : ℤ :=
  3 * v 0 ^ 2 + v 1 ^ 2 - 3 * v 0 * v 1

/-- **The roots of type G₂**: the short roots have norm `1` and the long roots have norm `3`. -/
def IsRoot (v : Fin 2 → ℤ) : Prop := norm v = 1 ∨ norm v = 3

/-- It is decidable whether a vector is a root. -/
instance : DecidablePred IsRoot := fun v ↦ inferInstanceAs (Decidable (norm v = 1 ∨ norm v = 3))

/-- The simple root `0` is long, and the simple root `1` is short. -/
theorem norm_single : ∀ i, norm (Pi.single i 1) = ![3, 1] i := by decide

/-- The highest root of type G₂. -/
def highestRoot : Fin 2 → ℤ := ![2, 3]

/-- The Cartan matrix and the norms of the simple roots give the form of the root lattice. -/
theorem dotProduct_mulVec_self (v : Fin 2 → ℤ) :
    v ⬝ᵥ (CartanMatrix.G₂ * diagonal ![3, 1]) *ᵥ v = 2 * norm v := by
  simp only [norm, CartanMatrix.G₂, dotProduct, mulVec, Fin.sum_univ_two, mul_diagonal, Matrix.of_apply,
    Matrix.cons_val]
  ring

/-- The form of the root lattice of type G₂ is positive definite. -/
theorem posDef : (CartanMatrix.G₂ * diagonal ![3, 1]).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by decide)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_self]
  by_contra h
  have h1 : 3 * (2 * v 0 - v 1) ^ 2 + v 1 ^ 2 = 4 * norm v := by
    rw [norm]
    ring
  obtain ⟨h2, h3, -, -⟩ := eq_zero_of_sum_sq_nonpos (a := 2 * v 0 - v 1) (b := v 1) (c := 0) (d := 0)
    (by linarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (v 1)])
  refine hv (funext fun i ↦ ?_)
  fin_cases i <;> simp <;> omega

/-- The entries of the Cartan matrix outside the diagonal are not positive. -/
theorem cartan_nonpos (i j : Fin 2) (h : i ≠ j) : CartanMatrix.G₂ i j ≤ 0 :=
  (by decide : ∀ p : Fin 2 × Fin 2, p.1 ≠ p.2 → CartanMatrix.G₂ p.1 p.2 ≤ 0) (i, j) h

/-- For a long root the coordinate at the short simple root is divisible by three. -/
theorem three_dvd_of_norm_eq_three {v : Fin 2 → ℤ} (h : norm v = 3) : 3 ∣ v 1 := by
  refine Prime.dvd_of_dvd_pow Int.prime_three (n := 2) ⟨1 - v 0 ^ 2 + v 0 * v 1, ?_⟩
  rw [norm] at h
  linarith

/-- **The root system of type G₂** in simple root coordinates. -/
def rootSystem : CoordinateRootSystem 2 :=
  .ofSymmetrizable CartanMatrix.G₂ ![3, 1] 3 norm posDef dotProduct_mulVec_self (by decide) cartan_nonpos
    (by decide) three_pos fun v h i ↦ by
      have := three_dvd_of_norm_eq_three h
      fin_cases i <;> simp [this]

/-- The Cartan matrix of the root system is the matrix `CartanMatrix.G₂` of Mathlib. -/
@[simp]
theorem cartan_rootSystem : rootSystem.cartan = CartanMatrix.G₂ :=
  rfl

/-- The roots of the root system are the vectors with the property `IsRoot`. -/
@[simp]
theorem isRoot_rootSystem (v : Fin 2 → ℤ) : rootSystem.IsRoot v ↔ IsRoot v :=
  Iff.rfl

/-- The root system is reduced. -/
instance : rootSystem.rootPairing.IsReduced :=
  CoordinateRootSystem.isReduced_ofSymmetrizable _ _ _ _ _ _ _ (by norm_num)

/-- The base of the simple roots has the Cartan type G₂. The Dynkin type of TauCeti has the numbering of the nodes in
Bourbaki, where the short simple root comes first; its Cartan matrix is the transpose of `CartanMatrix.G₂`. -/
theorem hasCartanType : TauCeti.HasCartanType rootSystem.rootPairing rootSystem.base .G2 :=
  rootSystem.hasCartanType (Equiv.swap (0 : Fin 2) (1 : Fin 2)) fun i j ↦ by
    rw [TauCeti.DynkinType.cartanMatrix_G2]
    exact (by decide : ∀ p : Fin 2 × Fin 2, CartanMatrix.G₂ (Equiv.swap 0 1 p.1) (Equiv.swap 0 1 p.2) =
      CartanMatrix.G₂ᵀ p.1 p.2) (i, j)

/-- **The positive roots of type G₂**, by their heights. A root is written as the number whose digits are its
coordinates. -/
def rootTable : RootTable rootSystem :=
  .ofDigits (fun v ↦ decide (IsRoot v)) (fun _ ↦ decide_eq_true_iff)
    [[], [1, 10], [11], [12], [13], [23]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- It is decidable whether a vector is a root of the root system. -/
instance : DecidablePred rootSystem.IsRoot :=
  rootTable.decidablePredIsRoot

/-- The finite type of the roots, listed by `rootTable`. -/
instance : Fintype rootSystem.Root :=
  rootTable.fintypeRoot

/-- **The number of the roots of type G₂** is `12`. -/
theorem card_root : Nat.card rootSystem.Root = 12 := by
  rw [rootTable.card_root]
  decide +kernel

/-- The highest root is the only root of height `5`, and there are no roots of a greater height. -/
theorem level_topHeight : rootTable.topHeight = 5 ∧ rootTable.level 5 = [highestRoot] := by
  decide +kernel

/-- **The folding of the root system of type D₄ onto the one of type G₂.** The long node `0` comes from the branch node
of D₄, and the short node `1` comes from the orbit of the three other nodes. -/
def folding : CoordinateFolding D4.chevalleyTable rootTable where
  node := ![0, 1, 1, 1]
  node_surjective := by decide
  fold x := ![x 0, x 1 + x 2 + x 3]
  fold_apply x j := by fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  fibre a := if a 1 % 3 = 0 then [![a 0, a 1 / 3, a 1 / 3, a 1 / 3]] else
    [![a 0, (a 1 + 2) / 3, (a 1 + 1) / 3, a 1 / 3], ![a 0, a 1 / 3, (a 1 + 2) / 3, (a 1 + 1) / 3],
      ![a 0, (a 1 + 1) / 3, a 1 / 3, (a 1 + 2) / 3]]
  cartan_fold := by decide
  isRoot_fold := by decide +kernel
  fibre_perm := by decide +kernel
  fibre_ne_nil := by decide +kernel
  coroot_fold := by decide +kernel
  fibreSum_fold := by decide +kernel
  natAbs_fibreSum := by decide +kernel

/-- **The structure constants of type G₂**, as a function of the coordinates of two roots. -/
def structConst : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ :=
  folding.structConst

/-- **The Chevalley table of type G₂.** -/
def chevalleyTable : ChevalleyTable rootSystem where
  toRootTable := rootTable
  structConst := structConst
  exists_constants := folding.exists_constants
  nodeSign := ![-1, 1]
  structConst_single_pos := by decide +kernel
  structConst_neg_single_pos := by decide +kernel

end G2

end Functoriality
