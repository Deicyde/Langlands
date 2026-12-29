/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular

/-!
# The number of points of quadrics over a finite field

Let `K` be a finite field with `Q` elements, of any characteristic. This file counts the points of two quadrics.

* The affine surface `x (x + 1) + y z = 0` has `Q ^ 2 + Q` points: for `y ≠ 0` the coordinate `z` is determined by `x`
  and `y`, and for `y = 0` the coordinate `x` is `0` or `-1` and `z` is arbitrary.
* A smooth conic in the projective plane has `Q + 1` points. Its equation is a quadratic form in three variables with
  trivial radical. Such a form is the sum of a hyperbolic plane `y z` and an anisotropic form `q` in one variable. As
  above, one counts the solutions of `y z = - q(w)`, and every point of the conic accounts for `Q - 1` of the nonzero
  solutions.

So the disjoint union of the two has `Q ^ 2 + 2 Q + 1` points. For a variety with a decomposition of this kind over all
finite extensions of `K`, this is the value at `Q` of the Poincaré polynomial `1 + 2 q + q ^ 2`.

## Main results

* `natCard_affineQuadric`: the number of points of the affine surface.
* `natCard_singularPoints_of_finrank_eq_three`: the number of points of a smooth plane conic.
* `natCard_affineQuadric_sum_singularPoints`: the sum of the two numbers.
* `radical_conicForm`: the conic `x ^ 2 + y z = 0`, which lies at infinity of the affine surface, is smooth in every
  characteristic.

Used for Theorem 23.4, in characteristic two.
-/

@[expose] public section

open Module QuadraticMap

namespace Functoriality

variable {K : Type*} [Field K]

/-- The solutions of `y z = g a`: for `y ≠ 0` the number `z` is determined by `a` and `y`, and for `y = 0` the equation
says that `g a = 0`. -/
private noncomputable def mulEqEquiv {α : Type*} (g : α → K) :
    {v : α × K × K // v.2.1 * v.2.2 = g v.1} ≃ (α × Kˣ) ⊕ ({a // g a = 0} × K) := by
  classical
  exact {
    toFun v := if h : v.1.2.1 = 0 then .inr (⟨v.1.1, by rw [← v.2, h, zero_mul]⟩, v.1.2.2) else .inl (v.1.1, .mk0 _ h)
    invFun := Sum.elim (fun w ↦ ⟨(w.1, w.2, (w.2⁻¹ : Kˣ) * g w.1), by simp⟩)
      fun w ↦ ⟨(w.1.1, 0, w.2), by simp [w.1.2]⟩
    left_inv v := by
      obtain ⟨⟨a, y, z⟩, hv⟩ := v
      by_cases h : y = 0
      · subst h; simp
      · simp only [h, dite_false, Sum.elim_inl, Units.val_mk0, Units.val_inv_eq_inv_val, ← hv, ne_eq, not_false_eq_true,
          inv_mul_cancel_left₀]
    right_inv w := by
      obtain ⟨a, u⟩ | ⟨⟨a, ha⟩, z⟩ := w <;> simp }

variable [Finite K]

/-- The number of solutions of the equation `y z = g a` in a finite field with `Q` elements, for a function `g` on a set
with `n` elements: it is `n (Q - 1) + m Q`, where `m` is the number of zeros of `g`. -/
theorem natCard_mul_eq {α : Type*} [Finite α] (g : α → K) : Nat.card {v : α × K × K // v.2.1 * v.2.2 = g v.1} =
    Nat.card α * (Nat.card K - 1) + Nat.card {a // g a = 0} * Nat.card K := by
  rw [Nat.card_congr (mulEqEquiv g), Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_units]

variable (K) in
omit [Finite K] in
/-- The points of the affine quadric surface `x (x + 1) + y z = 0`. -/
def affineQuadric : Set (K × K × K) := {v | v.1 * (v.1 + 1) + v.2.1 * v.2.2 = 0}

/-- The affine quadric surface `x (x + 1) + y z = 0` over a finite field with `Q` elements has `Q ^ 2 + Q` points. -/
theorem natCard_affineQuadric : Nat.card (affineQuadric K) = Nat.card K ^ 2 + Nat.card K := by
  have h0 : Nat.card {x : K // -(x * (x + 1)) = 0} = 2 := by
    have h : {x : K | -(x * (x + 1)) = 0} = {0, -1} := by
      ext x; simp [add_eq_zero_iff_eq_neg]
    rw [← Set.ncard_pair (a := (0 : K)) (b := -1) (by simp), ← h]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun v ↦ v.2.1 * v.2.2 = -(v.1 * (v.1 + 1))) fun v ↦
    ⟨fun h ↦ by linear_combination h.out, fun h ↦ by change _ = _; linear_combination h⟩),
    natCard_mul_eq fun x : K ↦ -(x * (x + 1)), h0]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Nat.card_pos (α := K))
  rw [hn, Nat.add_sub_cancel]
  ring

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [Finite K] in
/-- The number of zeros of a quadratic form on a finite vector space over a field with `Q` elements, in terms of the
number of points of the projective quadric: every point accounts for `Q - 1` zeros, and the zero vector is one more. -/
theorem natCard_map_eq_zero [Finite V] (q : QuadraticForm K V) :
    Nat.card {v // q v = 0} = Nat.card q.singularPoints * (Nat.card K - 1) + 1 := by
  -- a zero `v ≠ 0` is a multiple of the representative of the point `[v]`
  let f : q.singularPoints × Kˣ → ({v | q v = 0} \ {0} : Set V) := fun w ↦ ⟨w.2 • w.1.1.rep, by
    have h : q w.1.1.rep = 0 := mem_singularPoints_iff.mp w.1.2
    exact ⟨by rw [Set.mem_ofPred_eq, Units.smul_def, QuadraticMap.map_smul, h, smul_zero],
      (smul_eq_zero_iff_eq w.2).not.mpr w.1.1.rep_ne_zero⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨p, a⟩ ⟨r, b⟩ hw ↦ ?_, fun ⟨v, hv, h0⟩ ↦ ?_⟩
    · have hw : a • p.1.rep = b • r.1.rep := congrArg Subtype.val hw
      obtain rfl : p = r := by
        refine Subtype.ext ?_
        rw [← p.1.mk_rep, ← r.1.mk_rep, Projectivization.mk_eq_mk_iff]
        exact ⟨a⁻¹ * b, by rw [mul_smul, ← hw, inv_smul_smul]⟩
      rw [Units.smul_def, Units.smul_def] at hw
      rw [Units.ext (smul_left_injective K p.1.rep_ne_zero hw)]
    · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v h0
      exact ⟨(⟨_, (mk_mem_singularPoints_iff h0).mpr hv⟩, a⁻¹), Subtype.ext (by
        change a⁻¹ • (Projectivization.mk K v h0).rep = v
        rw [← ha, inv_smul_smul])⟩
  have h1 := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_prod, Nat.card_units] at h1
  rw [h1]
  exact (Set.ncard_sdiff_singleton_add_one (show (0 : V) ∈ {v | q v = 0} by simp)).symm

/-- A smooth plane conic over a finite field with `Q` elements has `Q + 1` points. The conic is given by a quadratic
form in three variables with trivial radical. Over a finite field this means that the conic is smooth, also in
characteristic two. -/
theorem natCard_singularPoints_of_finrank_eq_three (q : QuadraticForm K V) (hq : q.radical = ⊥)
    (hV : finrank K V = 3) : Nat.card q.singularPoints = Nat.card K + 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  obtain ⟨m, W, hW, ⟨e⟩⟩ := q.exists_equivalent_pi_binaryQuadraticForm_zero_prod hq
  -- there is one hyperbolic plane, and `W` is a line
  have h1 : finrank K W ≤ 2 := not_lt.mp fun h ↦ QuadraticForm.not_anisotropic_of_finite _ h hW
  have h2 : 3 = 2 * m + finrank K W := by
    rw [← hV, e.toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod, Module.finrank_pi_fintype, mul_comm]
  obtain rfl : m = 1 := by omega
  have h3 : finrank K W = 1 := by omega
  -- the zeros of the form `y z + g w` with `w` in the line `W`
  have h4 : Nat.card {v // q v = 0} = Nat.card K ^ 2 := by
    have h5 : Nat.card {w : W // -q.restrict W w = 0} = 1 := by
      have : Unique {w : W // -q.restrict W w = 0} :=
        ⟨⟨⟨0, by simp⟩⟩, fun w ↦ Subtype.ext (hW _ (neg_eq_zero.mp w.2))⟩
      exact Nat.card_unique
    let e' : V ≃ W × K × K := e.toLinearEquiv.toEquiv.trans
      ((((Equiv.funUnique (Fin 1) (Fin 2 → K)).trans (finTwoArrowEquiv K)).prodCongr (.refl W)).trans (.prodComm _ _))
    have he (v : V) : q v = (e' v).2.1 * (e' v).2.2 + q.restrict W (e' v).1 := by
      refine (e.map_app v).symm.trans ?_
      simp [e', -QuadraticMap.IsometryEquiv.map_app, QuadraticMap.pi_apply]
    rw [Nat.card_congr (e'.subtypeEquiv (q := fun v ↦ v.2.1 * v.2.2 = -q.restrict W v.1) fun v ↦ by
        rw [he, add_eq_zero_iff_eq_neg]), natCard_mul_eq fun w : W ↦ -q.restrict W w, h5,
      Module.natCard_eq_pow_finrank (K := K) (V := W), h3]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Nat.card_pos (α := K))
    rw [hn, Nat.add_sub_cancel]
    ring
  have h6 := natCard_map_eq_zero q
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finite.one_lt_card (α := K))
  rw [h4, hn, show 1 + n + 1 - 1 = n + 1 by omega] at h6
  rw [hn]
  have h7 : Nat.card q.singularPoints * (n + 1) = (n + 3) * (n + 1) := by linarith
  exact (Nat.eq_of_mul_eq_mul_right (by omega) h7).trans (by omega)

variable (K) in
omit [Finite K] in
/-- The quadratic form `x ^ 2 + y z` in three variables. It is the leading part of the equation of `affineQuadric`, so
its zeros are the points at infinity of this surface. -/
def conicForm : QuadraticForm K (K × K × K) :=
  linMulLin (.fst K K (K × K)) (.fst K K (K × K)) +
    linMulLin (.fst K K K ∘ₗ .snd K K (K × K)) (.snd K K K ∘ₗ .snd K K (K × K))

omit [Finite K] in
/-- The values of the form `x ^ 2 + y z`. -/
@[simp]
theorem conicForm_apply (v : K × K × K) : conicForm K v = v.1 ^ 2 + v.2.1 * v.2.2 := by
  simp [conicForm, pow_two]

omit [Finite K] in
/-- The conic `x ^ 2 + y z = 0` is smooth, in every characteristic. -/
theorem radical_conicForm : (conicForm K).radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  obtain ⟨h0, h⟩ := mem_radical_iff'.mp hv
  have h1 := h (0, 1, 0)
  have h2 := h (0, 0, 1)
  simp only [conicForm_apply, Prod.fst_add, Prod.snd_add] at h0 h1 h2
  have h3 : v.2.2 = 0 := by linear_combination h1 - h0
  have h4 : v.2.1 = 0 := by linear_combination h2 - h0
  have h5 : v.1 = 0 := by simpa [h3] using h0
  exact Prod.ext h5 (Prod.ext h4 h3)

/-- Over a finite field with `Q` elements, the affine quadric surface `x (x + 1) + y z = 0` and a disjoint smooth plane
conic together have `(Q + 1) ^ 2` points. This is the number of points of the product of two projective lines. -/
theorem natCard_affineQuadric_sum_singularPoints (q : QuadraticForm K V) (hq : q.radical = ⊥) (hV : finrank K V = 3) :
    Nat.card (affineQuadric K ⊕ q.singularPoints) = Nat.card K ^ 2 + 2 * Nat.card K + 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Finite V := Module.finite_of_finite K
  rw [Nat.card_sum, natCard_affineQuadric, natCard_singularPoints_of_finrank_eq_three q hq hV]
  ring

end Functoriality
