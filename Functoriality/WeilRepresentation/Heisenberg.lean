/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.UnitaryGroup
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Instances.Matrix

/-!
# The Heisenberg group of a skew-Hermitian space

Let `L` be a commutative ring with an involution `bar`. The unitary group `evenUnitaryGroup ι L` preserves the
skew-Hermitian form `skewPairing w w' = w* J w' = x* y' - y* x'` on `L^ι ⊕ L^ι`, where `w = (x, y)` and `w' = (x', y')`.
The **Heisenberg group** `UnitaryHeisenberg ι L` of this form consists of the pairs `(w, z)` with `w` in `L^ι ⊕ L^ι` and
`z` in `L` that satisfy `z - bar z = w* J w`. The multiplication is

`(w, z) (w', z') = (w + w', z + z' + w* J w')`.

An element `g` of the unitary group acts on it by the automorphism `(w, z) ↦ (g w, z)`.

If `2` is invertible in `L`, one can describe this group by pairs of a vector and an element `z` with `bar z = z`, with
a factor `1/2` in the multiplication. The description here needs no such factor and works in every characteristic.

The topology is the one of a subset of `(L^ι ⊕ L^ι) × L`. If `L` is a topological ring with a continuous involution,
then the Heisenberg group is a topological group and the action of the unitary group is continuous.
-/

@[expose] public section

open Matrix

namespace Functoriality

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [CommRing L] [StarRing L]

/-! ### The skew-Hermitian form -/

/-- The skew-Hermitian form `(w, w') ↦ w* J w'` on `L^ι ⊕ L^ι`, for `J = (0 1; -1 0)`. In components this is
`x* y' - y* x'`, for `w = (x, y)` and `w' = (x', y')`. -/
def skewPairing (w w' : ι ⊕ ι → L) : L := star w ⬝ᵥ skewForm ι L *ᵥ w'

/-- The form in components. -/
theorem skewPairing_eq (w w' : ι ⊕ ι → L) :
    skewPairing w w' =
      star (w ∘ Sum.inl) ⬝ᵥ (w' ∘ Sum.inr) - star (w ∘ Sum.inr) ⬝ᵥ (w' ∘ Sum.inl) := by
  rw [skewPairing, skewForm, fromBlocks_mulVec, ← Sum.elim_comp_inl_inr (star w), sumElim_dotProduct_sumElim]
  rw [zero_mulVec, one_mulVec, neg_mulVec, one_mulVec, zero_mulVec, zero_add, add_zero, dotProduct_neg,
    ← sub_eq_add_neg]
  rfl

/-- The form is additive in the first variable. -/
theorem skewPairing_add_left (w₁ w₂ w : ι ⊕ ι → L) :
    skewPairing (w₁ + w₂) w = skewPairing w₁ w + skewPairing w₂ w := by
  rw [skewPairing, star_add, add_dotProduct, skewPairing, skewPairing]

/-- The form is additive in the second variable. -/
theorem skewPairing_add_right (w w₁ w₂ : ι ⊕ ι → L) :
    skewPairing w (w₁ + w₂) = skewPairing w w₁ + skewPairing w w₂ := by
  rw [skewPairing, mulVec_add, dotProduct_add, skewPairing, skewPairing]

/-- The form vanishes if the first vector is zero. -/
@[simp]
theorem skewPairing_zero_left (w : ι ⊕ ι → L) : skewPairing 0 w = 0 := by simp [skewPairing]

/-- The form vanishes if the second vector is zero. -/
@[simp]
theorem skewPairing_zero_right (w : ι ⊕ ι → L) : skewPairing w 0 = 0 := by simp [skewPairing]

/-- The form is odd in the first variable. -/
@[simp]
theorem skewPairing_neg_left (w w' : ι ⊕ ι → L) : skewPairing (-w) w' = -skewPairing w w' := by simp [skewPairing]

/-- The form is odd in the second variable. -/
@[simp]
theorem skewPairing_neg_right (w w' : ι ⊕ ι → L) : skewPairing w (-w') = -skewPairing w w' := by
  simp [skewPairing, mulVec_neg]

/-- The form is skew-Hermitian. -/
theorem star_skewPairing (w w' : ι ⊕ ι → L) : star (skewPairing w w') = -skewPairing w' w := by
  rw [skewPairing_eq, skewPairing_eq, star_sub, neg_sub, ← star_dotProduct, ← star_dotProduct, dotProduct_comm,
    dotProduct_comm (star (w' ∘ Sum.inl))]

/-- The unitary group preserves the form. -/
theorem skewPairing_mulVec (g : evenUnitaryGroup ι L) (w w' : ι ⊕ ι → L) :
    skewPairing (EvenUnitary.toMatrix g *ᵥ w) (EvenUnitary.toMatrix g *ᵥ w') = skewPairing w w' := by
  rw [skewPairing, star_mulVec, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    mem_evenUnitaryGroup_iff.1 g.2, skewPairing]

/-! ### The Heisenberg group -/

variable (ι L) in
/-- The **Heisenberg group** of the skew-Hermitian space `L^ι ⊕ L^ι`: the pairs `(w, z)` with `z - bar z = w* J w`. -/
@[ext]
structure UnitaryHeisenberg where
  /-- The component `w` in `L^ι ⊕ L^ι`. -/
  vec : ι ⊕ ι → L
  /-- The component `z` in `L`. -/
  scalar : L
  /-- The equation `z - bar z = w* J w`. -/
  scalar_sub_star : scalar - star scalar = skewPairing vec vec

namespace UnitaryHeisenberg

/-- The multiplication `(w, z) (w', z') = (w + w', z + z' + w* J w')`. -/
instance : Mul (UnitaryHeisenberg ι L) where
  mul h h' :=
    { vec := h.vec + h'.vec
      scalar := h.scalar + h'.scalar + skewPairing h.vec h'.vec
      scalar_sub_star := by
        rw [star_add, star_add, star_skewPairing, skewPairing_add_left, skewPairing_add_right, skewPairing_add_right,
          ← h.scalar_sub_star, ← h'.scalar_sub_star]
        ring }

/-- The identity is `(0, 0)`. -/
instance : One (UnitaryHeisenberg ι L) where
  one := ⟨0, 0, by simp⟩

/-- The inverse of `(w, z)` is `(-w, -bar z)`. -/
instance : Inv (UnitaryHeisenberg ι L) where
  inv h :=
    { vec := -h.vec
      scalar := -star h.scalar
      scalar_sub_star := by
        rw [star_neg, star_star, skewPairing_neg_left, skewPairing_neg_right, neg_neg, ← h.scalar_sub_star]
        ring }

/-- The first component of a product. -/
@[simp] theorem vec_mul (h h' : UnitaryHeisenberg ι L) : (h * h').vec = h.vec + h'.vec := rfl

/-- The second component of a product. -/
@[simp] theorem scalar_mul (h h' : UnitaryHeisenberg ι L) :
    (h * h').scalar = h.scalar + h'.scalar + skewPairing h.vec h'.vec := rfl

/-- The first component of the identity. -/
@[simp] theorem vec_one : (1 : UnitaryHeisenberg ι L).vec = 0 := rfl

/-- The second component of the identity. -/
@[simp] theorem scalar_one : (1 : UnitaryHeisenberg ι L).scalar = 0 := rfl

/-- The first component of an inverse. -/
@[simp] theorem vec_inv (h : UnitaryHeisenberg ι L) : h⁻¹.vec = -h.vec := rfl

/-- The second component of an inverse. -/
@[simp] theorem scalar_inv (h : UnitaryHeisenberg ι L) : h⁻¹.scalar = -star h.scalar := rfl

/-- The Heisenberg group is a group. -/
instance : Group (UnitaryHeisenberg ι L) :=
  Group.ofLeftAxioms
    (fun a b c ↦ UnitaryHeisenberg.ext (by simp [add_assoc]) (by
      simp only [scalar_mul, vec_mul, skewPairing_add_left, skewPairing_add_right]; ring))
    (fun a ↦ UnitaryHeisenberg.ext (by simp) (by simp))
    (fun a ↦ UnitaryHeisenberg.ext (by simp) (by
      rw [scalar_mul, scalar_inv, vec_inv, skewPairing_neg_left, ← a.scalar_sub_star, scalar_one]; ring))

/-- The unitary group acts on the Heisenberg group by automorphisms, `g • (w, z) = (g w, z)`. -/
noncomputable instance : MulDistribMulAction (evenUnitaryGroup ι L) (UnitaryHeisenberg ι L) where
  smul g h := ⟨EvenUnitary.toMatrix g *ᵥ h.vec, h.scalar, by rw [skewPairing_mulVec, h.scalar_sub_star]⟩
  one_smul h := UnitaryHeisenberg.ext (one_mulVec h.vec) rfl
  mul_smul g g' h := UnitaryHeisenberg.ext (mulVec_mulVec _ _ _).symm rfl
  smul_mul g h h' := UnitaryHeisenberg.ext (mulVec_add _ h.vec h'.vec)
    (congrArg (h.scalar + h'.scalar + ·) (skewPairing_mulVec g h.vec h'.vec).symm)
  smul_one g := UnitaryHeisenberg.ext (mulVec_zero _) rfl

/-- The unitary group acts on the first component by matrices. -/
@[simp] theorem vec_smul (g : evenUnitaryGroup ι L) (h : UnitaryHeisenberg ι L) :
    (g • h).vec = EvenUnitary.toMatrix g *ᵥ h.vec := rfl

/-- The unitary group acts trivially on the second component. -/
@[simp] theorem scalar_smul (g : evenUnitaryGroup ι L) (h : UnitaryHeisenberg ι L) : (g • h).scalar = h.scalar := rfl

/-! ### The topology -/

section Topology

variable [TopologicalSpace L]

/-- The topology of the Heisenberg group is the one of a subset of `(L^ι ⊕ L^ι) × L`. -/
instance : TopologicalSpace (UnitaryHeisenberg ι L) :=
  .induced (fun h ↦ (h.vec, h.scalar)) inferInstance

/-- The Heisenberg group has the topology that is induced from `(L^ι ⊕ L^ι) × L`. -/
theorem isInducing_vec_scalar :
    Topology.IsInducing fun h : UnitaryHeisenberg ι L ↦ (h.vec, h.scalar) := ⟨rfl⟩

/-- The first component is continuous. -/
theorem continuous_vec : Continuous (vec : UnitaryHeisenberg ι L → _) :=
  continuous_fst.comp isInducing_vec_scalar.continuous

/-- The second component is continuous. -/
theorem continuous_scalar : Continuous (scalar : UnitaryHeisenberg ι L → L) :=
  continuous_snd.comp isInducing_vec_scalar.continuous

variable [IsTopologicalRing L] [ContinuousStar L]

/-- The Heisenberg group is a topological group. -/
instance : IsTopologicalGroup (UnitaryHeisenberg ι L) where
  continuous_mul := by
    have hv : Continuous fun p : UnitaryHeisenberg ι L × UnitaryHeisenberg ι L ↦ p.1.vec :=
      continuous_vec.comp continuous_fst
    have hv' : Continuous fun p : UnitaryHeisenberg ι L × UnitaryHeisenberg ι L ↦ p.2.vec :=
      continuous_vec.comp continuous_snd
    refine isInducing_vec_scalar.continuous_iff.2 ((hv.add hv').prodMk (Continuous.add
      ((continuous_scalar.comp continuous_fst).add (continuous_scalar.comp continuous_snd)) ?_))
    exact (continuous_star.comp hv).dotProduct (continuous_const.matrix_mulVec hv')
  continuous_inv := isInducing_vec_scalar.continuous_iff.2
    (continuous_vec.neg.prodMk (continuous_star.comp continuous_scalar).neg)

/-- The unitary group acts continuously on the Heisenberg group. -/
instance : ContinuousSMul (evenUnitaryGroup ι L) (UnitaryHeisenberg ι L) where
  continuous_smul := by
    have h1 : Continuous fun p : evenUnitaryGroup ι L × UnitaryHeisenberg ι L ↦ EvenUnitary.toMatrix p.1 :=
      Units.continuous_val.comp (continuous_subtypeVal.comp continuous_fst)
    have h2 : Continuous fun p : evenUnitaryGroup ι L × UnitaryHeisenberg ι L ↦ p.2.scalar :=
      continuous_scalar.comp continuous_snd
    exact isInducing_vec_scalar.continuous_iff.2 ((h1.matrix_mulVec (continuous_vec.comp continuous_snd)).prodMk h2)

end Topology

end UnitaryHeisenberg

end Functoriality
