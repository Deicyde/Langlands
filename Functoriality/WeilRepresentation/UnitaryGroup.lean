/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiSplit

/-!
# The quasi-split unitary group in an even number of variables

Let `L` be a commutative ring with an involution. We write `a*` for the conjugate transpose of a matrix `a` over `L`,
and `a^{-*}` for the inverse of `a*`. The group `evenUnitaryGroup ι L` consists of the invertible matrices `g` with
`g* J g = J`, where `J = (0 1; -1 0)` has square blocks that are indexed by the finite type `ι`. This is the group
`Matrix.unitaryGroupOf` of TauCeti for the matrix `J`. If `ι` has `k` elements and `L` is a quadratic étale algebra over
a field `K`, then it is the group of `K`-points of the quasi-split unitary group in `2k` variables.

The namespace `EvenUnitary` contains the block equations of the group (`blocks_eq`, `rows_eq`, `toMatrix_inv`) and three
kinds of elements:

* `levi a = m(a) = (a 0; 0 a^{-*})` for `a ∈ GL_k(L)`,
* `unip B = n(B) = (1 0; B 1)` for a Hermitian matrix `B`, that is, an element of `selfAdjoint (Matrix ι ι L)`,
* `weyl = w₀ = J`.

The maps `a ↦ m(a)` and `B ↦ n(B)` are homomorphisms, and these elements satisfy the relations

* `m(a) n(B) = n(a^{-*} B a⁻¹) m(a)` (`levi_mul_unip`),
* `w₀ m(a) = m(a^{-*}) w₀` (`weyl_mul_levi`),
* `w₀ n(T) w₀ = n(-T⁻¹) m(T) w₀ n(-T⁻¹)` for an invertible Hermitian matrix `T` (`weyl_mul_unip_mul_weyl`).

An element `(a b; c d)` for which `b` is invertible is `n(d b⁻¹) m(b) w₀ n(b⁻¹ a)`
(`exists_eq_unip_mul_levi_mul_weyl_mul_unip`), and there is a similar formula if `a` is invertible
(`exists_eq_unip_mul_levi_mul`).

A homomorphism of rings that commutes with the involutions defines a homomorphism `map` between the unitary groups. For
an injective homomorphism its image consists of the matrices with entries in the smaller ring (`mem_range_map_iff`).
This is used for the matrices with integral entries over a local field.

In Lean, the element `a^{-*}` of `GL_k(L)` is `(star a)⁻¹`, and its matrix is `((a : Matrix ι ι L)⁻¹)ᴴ`
(`coe_inv_star`).
-/

@[expose] public section

open Matrix

namespace Functoriality

variable (ι L : Type*) [Fintype ι] [DecidableEq ι] [CommRing L] [StarRing L]

/-- The matrix `J = (0 1; -1 0)` of the skew-Hermitian form `(x, y), (x', y') ↦ x* y' - y* x'` on `L^ι ⊕ L^ι`. -/
def skewForm : Matrix (ι ⊕ ι) (ι ⊕ ι) L := fromBlocks 0 1 (-1) 0

/-- The **quasi-split unitary group** in an even number of variables: the invertible matrices `g` over `L` with
`g* J g = J`, for `J = (0 1; -1 0)`. If `L` is a quadratic étale algebra over a local field `K` and `ι` has `k`
elements, this is the group of `K`-points of `U(k, k)`. -/
def evenUnitaryGroup : Subgroup (GL (ι ⊕ ι) L) := unitaryGroupOf (skewForm ι L)

variable {ι L}

omit [Fintype ι] [StarRing L] in
/-- The matrix `J` is minus Mathlib's matrix of this name. -/
theorem skewForm_eq_neg_J : skewForm ι L = -Matrix.J ι L := by
  rw [skewForm, Matrix.J, fromBlocks_neg, neg_zero, neg_neg]

omit [StarRing L] in
/-- The matrix `J` is invertible. -/
theorem isUnit_skewForm : IsUnit (skewForm ι L) := by
  refine IsUnit.of_mul_eq_one (-skewForm ι L) ?_
  rw [skewForm, fromBlocks_neg, fromBlocks_multiply, ← fromBlocks_one]
  simp

/-- An invertible matrix belongs to the unitary group if and only if `g* J g = J`. -/
theorem mem_evenUnitaryGroup_iff {g : GL (ι ⊕ ι) L} :
    g ∈ evenUnitaryGroup ι L ↔ (g : Matrix (ι ⊕ ι) (ι ⊕ ι) L)ᴴ * skewForm ι L * g = skewForm ι L :=
  mem_unitaryGroupOf_iff

/-- The unitary group is the one of Mathlib's matrix `J`. -/
theorem evenUnitaryGroup_eq : evenUnitaryGroup ι L = unitaryGroupOf (Matrix.J ι L) := by
  rw [evenUnitaryGroup, skewForm_eq_neg_J, unitaryGroupOf_neg]

namespace EvenUnitary

/-- The underlying matrix of an element of the unitary group. -/
abbrev toMatrix (g : evenUnitaryGroup ι L) : Matrix (ι ⊕ ι) (ι ⊕ ι) L := ((g : GL (ι ⊕ ι) L) : Matrix (ι ⊕ ι) (ι ⊕ ι) L)

/-- An element of the unitary group is determined by its matrix. -/
theorem toMatrix_injective : Function.Injective (toMatrix : evenUnitaryGroup ι L → _) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- The element of the unitary group that is given by a matrix `(a b; c d)` with `c* a` and `d* b` Hermitian and
`a* d - c* b = 1`. -/
noncomputable def ofBlocks (a b c d : Matrix ι ι L) (h₁ : cᴴ * a = aᴴ * c) (h₂ : dᴴ * b = bᴴ * d)
    (h₃ : aᴴ * d - cᴴ * b = 1) : evenUnitaryGroup ι L :=
  unitaryGroupOf.ofMatrix isUnit_skewForm (fromBlocks a b c d) <| by
    rw [skewForm_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj, star_mul_J_mul_eq_J_iff]
    simpa using ⟨h₁, h₂, h₃⟩

/-- The matrix of an element that is given by its blocks. -/
@[simp]
theorem toMatrix_ofBlocks (a b c d : Matrix ι ι L) (h₁ : cᴴ * a = aᴴ * c) (h₂ : dᴴ * b = bᴴ * d)
    (h₃ : aᴴ * d - cᴴ * b = 1) : toMatrix (ofBlocks a b c d h₁ h₂ h₃) = fromBlocks a b c d :=
  unitaryGroupOf.val_ofMatrix ..

/-- The matrix of a product. -/
@[simp]
theorem toMatrix_mul (g h : evenUnitaryGroup ι L) : toMatrix (g * h) = toMatrix g * toMatrix h := rfl

/-- The matrix of the identity. -/
@[simp]
theorem toMatrix_one : toMatrix (1 : evenUnitaryGroup ι L) = 1 := rfl

/-- The block equations of the unitary group. -/
theorem blocks_eq (g : evenUnitaryGroup ι L) :
    (toMatrix g).toBlocks₂₁ᴴ * (toMatrix g).toBlocks₁₁ = (toMatrix g).toBlocks₁₁ᴴ * (toMatrix g).toBlocks₂₁ ∧
      (toMatrix g).toBlocks₂₂ᴴ * (toMatrix g).toBlocks₁₂ = (toMatrix g).toBlocks₁₂ᴴ * (toMatrix g).toBlocks₂₂ ∧
      (toMatrix g).toBlocks₁₁ᴴ * (toMatrix g).toBlocks₂₂ - (toMatrix g).toBlocks₂₁ᴴ * (toMatrix g).toBlocks₁₂ = 1 :=
  mem_unitaryGroupOf_J_iff.1 (evenUnitaryGroup_eq (ι := ι) (L := L) ▸ g.2)

/-- The inverse of `(a b; c d)` in the unitary group is `(d* -b*; -c* a*)`. -/
theorem toMatrix_inv (g : evenUnitaryGroup ι L) :
    toMatrix g⁻¹ = fromBlocks (toMatrix g).toBlocks₂₂ᴴ (-(toMatrix g).toBlocks₁₂ᴴ) (-(toMatrix g).toBlocks₂₁ᴴ)
      (toMatrix g).toBlocks₁₁ᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := blocks_eq g
  have h₄ := congrArg conjTranspose h₃
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at h₄
  have h : fromBlocks (toMatrix g).toBlocks₂₂ᴴ (-(toMatrix g).toBlocks₁₂ᴴ) (-(toMatrix g).toBlocks₂₁ᴴ)
      (toMatrix g).toBlocks₁₁ᴴ * toMatrix g = 1 := by
    conv_lhs => rw [← fromBlocks_toBlocks (toMatrix g)]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.neg_mul, ← sub_eq_add_neg, neg_add_eq_sub, h₁, h₂, h₃, h₄, sub_self,
      fromBlocks_one]
  rw [← mul_one (fromBlocks _ _ _ _), ← toMatrix_one, ← mul_inv_cancel g, toMatrix_mul, ← Matrix.mul_assoc, h,
    Matrix.one_mul]

/-- The block equations of the unitary group for the rows of an element. -/
theorem rows_eq (g : evenUnitaryGroup ι L) :
    (toMatrix g).toBlocks₁₁ * (toMatrix g).toBlocks₁₂ᴴ = (toMatrix g).toBlocks₁₂ * (toMatrix g).toBlocks₁₁ᴴ ∧
      (toMatrix g).toBlocks₂₁ * (toMatrix g).toBlocks₂₂ᴴ = (toMatrix g).toBlocks₂₂ * (toMatrix g).toBlocks₂₁ᴴ ∧
      (toMatrix g).toBlocks₁₁ * (toMatrix g).toBlocks₂₂ᴴ - (toMatrix g).toBlocks₁₂ * (toMatrix g).toBlocks₂₁ᴴ = 1 := by
  have h : toMatrix g * toMatrix g⁻¹ = fromBlocks 1 0 0 1 := by
    rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one, fromBlocks_one]
  rw [toMatrix_inv, ← fromBlocks_toBlocks (toMatrix g), fromBlocks_multiply, fromBlocks_inj] at h
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    Matrix.mul_neg, ← sub_eq_add_neg, neg_add_eq_sub, sub_eq_zero] at h
  exact ⟨h.2.1.symm, h.2.2.1, h.1⟩

/-! ### The elements `m(a)`, `n(B)` and `w₀` -/

/-- The matrix of the element `a^{-*}` of `GL_k(L)`. -/
theorem coe_inv_star (a : GL ι L) : (((star a)⁻¹ : GL ι L) : Matrix ι ι L) = ((a : Matrix ι ι L)⁻¹)ᴴ := by
  rw [← star_inv, Units.coe_star, coe_units_inv, star_eq_conjTranspose]

/-- The element `m(a) = (a 0; 0 a^{-*})` of the unitary group, for `a ∈ GL_k(L)`. -/
noncomputable def levi : GL ι L →* evenUnitaryGroup ι L where
  toFun a := ofBlocks a 0 0 ((a : Matrix ι ι L)⁻¹)ᴴ (by simp) (by simp) (by
    rw [Matrix.mul_zero, sub_zero, ← conjTranspose_mul, ← coe_units_inv, Units.inv_mul, conjTranspose_one])
  map_one' := toMatrix_injective (by simp)
  map_mul' a b := toMatrix_injective (by simp [fromBlocks_multiply, Matrix.mul_inv_rev])

/-- The matrix of `m(a)`. -/
@[simp]
theorem toMatrix_levi (a : GL ι L) : toMatrix (levi a) = fromBlocks a 0 0 ((a : Matrix ι ι L)⁻¹)ᴴ := by
  simp only [levi, MonoidHom.coe_mk, OneHom.coe_mk, toMatrix_ofBlocks]

/-- The element `n(B) = (1 0; B 1)` of the unitary group, for a Hermitian matrix `B`. -/
noncomputable def unip (B : selfAdjoint (Matrix ι ι L)) : evenUnitaryGroup ι L :=
  ofBlocks 1 0 B 1 (by simpa using IsHermitian.eq B.2) (by simp) (by simp)

/-- The matrix of `n(B)`. -/
@[simp]
theorem toMatrix_unip (B : selfAdjoint (Matrix ι ι L)) : toMatrix (unip B) = fromBlocks 1 0 (B : Matrix ι ι L) 1 :=
  toMatrix_ofBlocks ..

/-- The element `w₀ = J` of the unitary group. -/
noncomputable def weyl : evenUnitaryGroup ι L := ofBlocks 0 1 (-1) 0 (by simp) (by simp) (by simp)

/-- The matrix of `w₀`. -/
@[simp]
theorem toMatrix_weyl : toMatrix (weyl : evenUnitaryGroup ι L) = fromBlocks 0 1 (-1) 0 := toMatrix_ofBlocks ..

/-- The element `n(0)` is the identity. -/
@[simp]
theorem unip_zero : unip (0 : selfAdjoint (Matrix ι ι L)) = 1 := toMatrix_injective (by simp)

/-- The relation `n(B + B') = n(B) n(B')`. -/
theorem unip_add (B B' : selfAdjoint (Matrix ι ι L)) : unip (B + B') = unip B * unip B' :=
  toMatrix_injective (by simp [fromBlocks_multiply])

/-! ### The relations -/

/-- The action `B ↦ a^{-*} B a⁻¹` of `GL_k(L)` on the Hermitian matrices. -/
noncomputable def hermConj (a : GL ι L) (B : selfAdjoint (Matrix ι ι L)) : selfAdjoint (Matrix ι ι L) :=
  ⟨((a : Matrix ι ι L)⁻¹)ᴴ * B * (a : Matrix ι ι L)⁻¹, isHermitian_conjTranspose_mul_mul _ B.2⟩

/-- The matrix `a^{-*} B a⁻¹`. -/
@[simp]
theorem coe_hermConj (a : GL ι L) (B : selfAdjoint (Matrix ι ι L)) :
    (hermConj a B : Matrix ι ι L) = ((a : Matrix ι ι L)⁻¹)ᴴ * B * (a : Matrix ι ι L)⁻¹ := rfl

/-- The relation `m(a) n(B) = n(a^{-*} B a⁻¹) m(a)`. -/
theorem levi_mul_unip (a : GL ι L) (B : selfAdjoint (Matrix ι ι L)) :
    levi a * unip B = unip (hermConj a B) * levi a :=
  toMatrix_injective (by simp [fromBlocks_multiply, Matrix.mul_assoc])

/-- The relation `w₀ m(a) = m(a^{-*}) w₀`. -/
theorem weyl_mul_levi (a : GL ι L) : weyl * levi a = levi (star a)⁻¹ * weyl :=
  toMatrix_injective (by
    rw [toMatrix_mul, toMatrix_mul, toMatrix_levi, toMatrix_levi, ← coe_units_inv (star a)⁻¹, inv_inv, coe_inv_star]
    simp [fromBlocks_multiply, star_eq_conjTranspose])

/-- The relation `w₀ n(T) w₀ = n(-T⁻¹) m(T) w₀ n(-T⁻¹)` for an invertible Hermitian matrix `T`. -/
theorem weyl_mul_unip_mul_weyl (T : GL ι L) (hT : (T : Matrix ι ι L).IsHermitian) :
    weyl * unip ⟨T, hT⟩ * weyl =
      unip (-⟨(T : Matrix ι ι L)⁻¹, hT.inv⟩) * levi T * weyl * unip (-⟨(T : Matrix ι ι L)⁻¹, hT.inv⟩) := by
  refine toMatrix_injective ?_
  have h1 : (T : Matrix ι ι L)⁻¹ * T = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 T.isUnit)
  have h2 : (T : Matrix ι ι L) * (T : Matrix ι ι L)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 T.isUnit)
  simp [fromBlocks_multiply, h1, h2, hT.inv.eq]

/-! ### Factorizations -/

/-- **The open cell.** An element `(a b; c d)` of the unitary group with `b` invertible is `n(d b⁻¹) m(b) w₀ n(b⁻¹ a)`.
-/
theorem exists_eq_unip_mul_levi_mul_weyl_mul_unip (g : evenUnitaryGroup ι L) (b : GL ι L)
    (hb : (b : Matrix ι ι L) = (toMatrix g).toBlocks₁₂) :
    ∃ p q : selfAdjoint (Matrix ι ι L), (p : Matrix ι ι L) = (toMatrix g).toBlocks₂₂ * (b : Matrix ι ι L)⁻¹ ∧
      (q : Matrix ι ι L) = (b : Matrix ι ι L)⁻¹ * (toMatrix g).toBlocks₁₁ ∧
        g = unip p * levi b * weyl * unip q := by
  have h1 : (b : Matrix ι ι L)⁻¹ * b = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 b.isUnit)
  have h2 : (b : Matrix ι ι L) * (b : Matrix ι ι L)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 b.isUnit)
  have h1' : (b : Matrix ι ι L)ᴴ * (b : Matrix ι ι L)⁻¹ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h2' : (b : Matrix ι ι L)⁻¹ᴴ * (b : Matrix ι ι L)ᴴ = 1 := by rw [← conjTranspose_mul, h2, conjTranspose_one]
  obtain ⟨-, hd, h3⟩ := blocks_eq g
  obtain ⟨ha, -, -⟩ := rows_eq g
  rw [← hb] at hd h3 ha
  set a := (toMatrix g).toBlocks₁₁
  set c := (toMatrix g).toBlocks₂₁
  set d := (toMatrix g).toBlocks₂₂
  set b' := (b : Matrix ι ι L)⁻¹
  -- `d b⁻¹` and `b⁻¹ a` are Hermitian
  have hp : b'ᴴ * dᴴ = d * b' :=
    calc b'ᴴ * dᴴ = b'ᴴ * (dᴴ * b) * b' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = b'ᴴ * (b : Matrix ι ι L)ᴴ * (d * b') := by rw [hd]; simp only [Matrix.mul_assoc]
      _ = d * b' := by rw [h2', Matrix.one_mul]
  have hq : aᴴ * b'ᴴ = b' * a :=
    calc aᴴ * b'ᴴ = b' * (b * aᴴ) * b'ᴴ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = b' * a * ((b : Matrix ι ι L)ᴴ * b'ᴴ) := by rw [← ha]; simp only [Matrix.mul_assoc]
      _ = b' * a := by rw [h1', Matrix.mul_one]
  have hc : c = d * b' * a - b'ᴴ := by
    have h4 : dᴴ * a - (b : Matrix ι ι L)ᴴ * c = 1 := by simpa using congrArg conjTranspose h3
    calc c = b'ᴴ * ((b : Matrix ι ι L)ᴴ * c) := by rw [← Matrix.mul_assoc, h2', Matrix.one_mul]
      _ = b'ᴴ * (dᴴ * a - 1) := by rw [← h4, sub_sub_cancel]
      _ = d * b' * a - b'ᴴ := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp]
  refine ⟨⟨d * b', by rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hp]⟩,
    ⟨b' * a, by rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hq]⟩, rfl, rfl, ?_⟩
  refine toMatrix_injective ?_
  conv_lhs => rw [← fromBlocks_toBlocks (toMatrix g), ← hb]
  simp only [toMatrix_mul, toMatrix_unip, toMatrix_levi, toMatrix_weyl, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, neg_zero]
  rw [fromBlocks_inj]
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  · refine hc.trans ?_
    rw [Matrix.mul_assoc d b' (b : Matrix ι ι L), h1, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_neg_add]
  · rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- An element `(a b; c d)` of the unitary group with `a` invertible is `n(c a⁻¹) m(a) w₀ n(-a⁻¹ b) w₀⁻¹`. -/
theorem exists_eq_unip_mul_levi_mul (g : evenUnitaryGroup ι L) (a : GL ι L)
    (ha : (a : Matrix ι ι L) = (toMatrix g).toBlocks₁₁) :
    ∃ p q : selfAdjoint (Matrix ι ι L), (p : Matrix ι ι L) = (toMatrix g).toBlocks₂₁ * (a : Matrix ι ι L)⁻¹ ∧
      (q : Matrix ι ι L) = -((a : Matrix ι ι L)⁻¹ * (toMatrix g).toBlocks₁₂) ∧
        g = unip p * levi a * (weyl * unip q * weyl⁻¹) := by
  -- this is the open cell for the element `g w₀`
  have h : toMatrix (g * weyl) = fromBlocks (-(toMatrix g).toBlocks₁₂) (toMatrix g).toBlocks₁₁
      (-(toMatrix g).toBlocks₂₂) (toMatrix g).toBlocks₂₁ := by
    rw [toMatrix_mul, toMatrix_weyl]
    conv_lhs => rw [← fromBlocks_toBlocks (toMatrix g)]
    simp [fromBlocks_multiply]
  obtain ⟨p, q, hp, hq, hg⟩ := exists_eq_unip_mul_levi_mul_weyl_mul_unip (g * weyl) a (by rw [h, ha]; rfl)
  rw [h] at hp hq
  refine ⟨p, q, hp, by simpa using hq, ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← hg, mul_inv_cancel_right]

/-! ### Change of the ring -/

section Map

variable {R S : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S]

omit [Fintype ι] [StarRing R] [StarRing S] in
/-- A homomorphism of rings maps the matrix `J` to the matrix `J`. -/
private theorem map_skewForm (f : R →+* S) : (skewForm ι R).map f = skewForm ι S := by
  simp [skewForm, fromBlocks_map, Matrix.map_neg f (map_neg f)]

variable (f : R →+* S) (hf : ∀ x, f (star x) = star (f x))

/-- The homomorphism between the unitary groups over two rings that applies `f` to the entries of a matrix, for a
homomorphism of rings `f` that commutes with the involutions. -/
def map : evenUnitaryGroup ι R →* evenUnitaryGroup ι S :=
  (Subgroup.inclusion (by rw [map_skewForm, evenUnitaryGroup])).comp (unitaryGroupOf.map hf)

/-- The matrix of the image of `g`. -/
@[simp]
theorem toMatrix_map (g : evenUnitaryGroup ι R) : toMatrix (map f hf g) = (toMatrix g).map f :=
  congrArg Units.val (unitaryGroupOf.coe_map hf g)

/-- The image of `m(a)`. -/
theorem map_levi (a : GL ι R) : map f hf (levi a) = levi (GeneralLinearGroup.map f a) := by
  refine toMatrix_injective ?_
  rw [toMatrix_map, toMatrix_levi, toMatrix_levi, fromBlocks_map, ← coe_units_inv, ← coe_units_inv,
    ← GeneralLinearGroup.map_inv, conjTranspose_map f hf, Matrix.map_zero _ (map_zero f)]
  rfl

/-- The image of `n(B)`. -/
theorem map_unip (B : selfAdjoint (Matrix ι ι R)) :
    map f hf (unip B) = unip ⟨(B : Matrix ι ι R).map f, IsHermitian.map B.2 f hf⟩ :=
  toMatrix_injective (by simp [fromBlocks_map])

/-- The image of `w₀`. -/
theorem map_weyl : map f hf (weyl : evenUnitaryGroup ι R) = weyl :=
  toMatrix_injective (by simp [fromBlocks_map, Matrix.map_neg f (map_neg f)])

/-- If `f` is injective, then the image consists of the matrices with entries in the image of `f`. -/
theorem mem_range_map_iff (hinj : Function.Injective f) {g : evenUnitaryGroup ι S} :
    g ∈ (map f hf).range ↔ ∀ i j, toMatrix g i j ∈ f.range := by
  refine ⟨by rintro ⟨g, rfl⟩ i j; exact ⟨toMatrix g i j, by rw [toMatrix_map, Matrix.map_apply]⟩, fun hg ↦ ?_⟩
  choose m hm using hg
  replace hm : (Matrix.of m).map f = toMatrix g := Matrix.ext hm
  -- the equation of the unitary group holds for `m`, because it holds after an application of `f`
  have h : star (Matrix.of m) * skewForm ι R * Matrix.of m = skewForm ι R := by
    refine Matrix.map_injective hinj ?_
    simp only [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map f hf, map_skewForm, hm]
    exact mem_evenUnitaryGroup_iff.1 g.2
  let g₀ : evenUnitaryGroup ι R := unitaryGroupOf.ofMatrix isUnit_skewForm (.of m) h
  have hg₀ : toMatrix g₀ = .of m := unitaryGroupOf.val_ofMatrix ..
  exact ⟨g₀, toMatrix_injective (by rw [toMatrix_map, hg₀, hm])⟩

end Map

end EvenUnitary

end Functoriality
