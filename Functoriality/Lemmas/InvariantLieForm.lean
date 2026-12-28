/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.RootSystem.IntegralValues
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.RepresentationTheory.Invariants

/-!
# Invariant symmetric forms on the Lie algebra of a split reductive group

Let `G` be a split connected reductive group over a field `K`, with split maximal torus `T` and root datum
`P : RootPairing ι ℤ X Y`. This file describes the invariant symmetric bilinear forms on the Lie algebra of `G` by the
root datum, and it proves one half of Theorem 4.8 of the paper: `exists_invariantLieForm`. The theorem itself is in
`Functoriality.Lemmas.WeylGroupOrder`.

## The Lie algebra in terms of the root datum

The Lie algebra of `T` is `t = K ⊗ Y`. A root `α` gives a linear form on `t`, here `(P.root' i).baseChange K`, and its
coroot `α^∨` gives an element of `t`, here `1 ⊗ₜ P.coroot i`. The Lie algebra of `G` is the sum of `t` and of a line
`K e_α` for every root `α`, and the root vectors can be chosen such that `⁅e_α, e_{-α}⁆ = α^∨`.

* `leviCenter K P J` is the centre `z_J` of the Lie algebra of the Levi subgroup with the set `J` of simple roots: the
  subspace of `t` on which the roots in `J` vanish.
* `InvariantLieForm K P` is the type of the invariant symmetric forms `B`. Such a form is given by its restriction `b`
  to `t` and by the values `c_α = B(e_α, e_{-α})`.
* `InvariantLieForm.Nondegenerate` says that `B` is nondegenerate on the whole Lie algebra.

## Why these are the invariant forms

Let `B` be a symmetric bilinear form on the Lie algebra that is invariant under `G`.

* By the invariance under `T`, the spaces of two weights are orthogonal unless the sum of the weights is zero. So `B` is
  determined by `b` and `c`, and it is nondegenerate if and only if `b` is nondegenerate and no `c_α` is zero.
* The element with parameter `s` of the root group of `α` maps `h` in `t` to `h - s α(h) e_α` and `e_{-α}` to
  `e_{-α} + s α^∨ - s² e_α`. So the invariance for `h` and `e_{-α}` is the equation `b(h, α^∨) = c_α α(h)`. This is the
  field `torusForm_coroot`.
* A suitable element of `G` that represents the reflection in `α` maps `e_β` and `e_{-β}` to the root vectors of the
  reflected roots, up to a sign that is the same for both. So `c` is constant on the orbits of the Weyl group. This is
  the field `rootValue_reflectionPerm`.

Conversely, `b` and `c` with these properties give a form that is invariant under `G`. The argument is as follows; it is
not formalized. The invariance under `T` is clear. For the root group of `α`, the case of elements of `t`, `K e_α` and
`K e_{-α}` is a calculation with the two formulas above. For a root `β ≠ ±α`, the vector `e_β` is mapped to a
combination of the root vectors of `β + n α` with `n ≥ 0`, with integers times `s ^ n` as coefficients. So only the
roots in the span of `α` and `β` matter. If `e_β` is not fixed, they form an irreducible root system of rank two. There
`c` is constant on the roots of the same length, and if there are two lengths, then by
`InvariantLieForm.rootValue_mul_pairing` its value on the short roots is two or three times its value on the long roots.
So `c` is there a multiple of the reduction of the values of an invariant form in characteristic zero, and the
invariance follows from identities between integers.

In Lean the following is proved, in `Functoriality.Lemmas.ChevalleyForm`: the form is invariant for the bracket and
under the linear maps by which `T` acts, and if the order of the Weyl group is not zero in `K`, also under those by
which the root groups act. The proof of Theorem 4.8 uses the converse only in this case.

If the characteristic is not two, an invariant form is the same as a symmetric form `b` on `t` that is invariant under
the Weyl group: then `c_α = b(α^∨, α^∨) / 2` (`InvariantLieForm.torusForm_coreflection`,
`InvariantLieForm.ofReflectionInvariant`). In characteristic two this is not true. For `SL₂` the root is zero on `t`, so
`b = 0`, and `c` can be any number. For `PGL₂` the coroot is zero in `t`, so `c = 0`, and `b` can be any form.

The last property, that `c` is constant on the orbits, follows from the equation if no root vanishes on `t`, and this is
so if `b` is nondegenerate (`InvariantLieForm.ofNondegenerate`). A root vanishes on `t` only if the characteristic is
two and the root is divisible by two in `X`. Examples are the roots of `SL₂` and the long roots of `Sp₄`. For `Sp₄` in
characteristic two the equation alone allows different values of `c` on two long roots that are not opposite, but the
group `G` does not.

Mathlib's `RootPairing.InvariantForm` is something else: a form on the lattice that contains the roots.

## The form attached to a Weyl group of invertible order

Let the order of the Weyl group be different from zero in `K`. The proof of `exists_invariantLieForm` has three steps.

* For every set `J` of roots, `t` is the direct sum of `z_J` and of the span of the coroots of `J`
  (`isCompl_leviCenter`). The projection to `z_J` is the average over the group generated by the reflections of `J`.
* Start with a symmetric form on `t` whose kernel is the span of all coroots. As long as the kernel is not zero, some
  root `α` does not vanish on it, and then the equation shows that it contains the coroot of `α`. Let `O` be the set of
  all roots of the same length as `α` whose coroots lie in the kernel. The Cartan integers of two roots in `O` are
  symmetric, so there is a form with the equation above and with `c_β = 1` for `β` in `O` that is zero on `z_O`. Add it:
  the kernel becomes smaller.
* When the kernel is zero, the form is nondegenerate on every `z_J`, because `z_J` is orthogonal to the coroots of `J`.
  No `c_α` is zero, because `α^∨` is not zero in `t`: the characteristic is not two if there are roots.
-/

@[expose] public section

open scoped TensorProduct
open Module

namespace Functoriality

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (K : Type*) [Field K] (P : RootPairing ι ℤ X Y)

/-- For a set `J` of roots, the subspace `z_J` of the Lie algebra `t = K ⊗ Y` of the maximal torus on which the roots in
`J` vanish. If `J` consists of simple roots, this is the centre of the Lie algebra of the Levi subgroup with the simple
roots `J`, in every characteristic: see `mem_center_leviSubalgebra_iff`. -/
def leviCenter (J : Set ι) : Submodule K (K ⊗[ℤ] Y) := ⨅ i ∈ J, LinearMap.ker ((P.root' i).baseChange K)

/-- An invariant symmetric bilinear form on the Lie algebra of the split reductive group over `K` with root datum `P`,
described by the root datum: a symmetric form `b` on the Lie algebra `t = K ⊗ Y` of the maximal torus and numbers `c_α`
for the roots `α` such that `b(h, α^∨) = c_α α(h)` for all `h` in `t`, where `c` is constant on the orbits of the Weyl
group. The number `c_α` is the value of the form on two root vectors `e_α` and `e_{-α}` with `⁅e_α, e_{-α}⁆ = α^∨`. The
module docstring explains why these are the invariant forms, and `InvariantLieForm.toBilinForm` is the form on the Lie
algebra. -/
@[ext]
structure InvariantLieForm where
  /-- The restriction `b` of the form to the Lie algebra `t = K ⊗ Y` of the maximal torus. -/
  torusForm : LinearMap.BilinForm K (K ⊗[ℤ] Y)
  /-- The value `c_α` of the form on two root vectors `e_α` and `e_{-α}` with `⁅e_α, e_{-α}⁆ = α^∨`. -/
  rootValue : ι → K
  /-- The form is symmetric. -/
  isSymm : torusForm.IsSymm
  /-- The value on the root vectors is constant on the orbits of the Weyl group. -/
  rootValue_reflectionPerm (i j : ι) : rootValue (P.reflectionPerm i j) = rootValue j
  /-- The invariance under the root vectors: `b(h, α^∨) = B(h, ⁅e_α, e_{-α}⁆) = B(⁅h, e_α⁆, e_{-α}) = α(h) c_α`. -/
  torusForm_coroot (h : K ⊗[ℤ] Y) (i : ι) : torusForm h (1 ⊗ₜ P.coroot i) = rootValue i * (P.root' i).baseChange K h

variable {K P}

/-- An element of `t` lies in `z_J` if and only if all roots in `J` vanish on it. -/
theorem mem_leviCenter {J : Set ι} {h : K ⊗[ℤ] Y} :
    h ∈ leviCenter K P J ↔ ∀ i ∈ J, (P.root' i).baseChange K h = 0 := by
  simp [leviCenter]

/-- The Levi subgroup of the empty set of simple roots is the maximal torus, whose Lie algebra `t` is commutative. -/
@[simp]
theorem leviCenter_empty : leviCenter K P ∅ = ⊤ := by
  simp [leviCenter]

/-- For the empty set of roots, a form on `t` is nondegenerate on `z_J` if and only if it is nondegenerate on `t`. -/
theorem nondegenerate_restrict_leviCenter_empty_iff {b : LinearMap.BilinForm K (K ⊗[ℤ] Y)} :
    (b.restrict (leviCenter K P ∅)).Nondegenerate ↔ b.Nondegenerate := by
  rw [leviCenter_empty, ← LinearMap.BilinForm.nondegenerate_congr_iff Submodule.topEquiv]
  exact iff_of_eq (congrArg _ (LinearMap.ext₂ fun x y ↦ rfl))

/-- The invariant form is nondegenerate on the whole Lie algebra: it is nondegenerate on `t`, and its value on the root
vectors of every pair of opposite roots is not zero. See `InvariantLieForm.toBilinForm_nondegenerate_iff`. -/
def InvariantLieForm.Nondegenerate (B : InvariantLieForm K P) : Prop :=
  B.torusForm.Nondegenerate ∧ ∀ i, B.rootValue i ≠ 0

/-! ### Reflections on the Lie algebra of the torus -/

/-- The root `s_i(j)` as a linear form on `t`. -/
theorem baseChange_root'_reflectionPerm (i j : ι) (h : K ⊗[ℤ] Y) :
    (P.root' (P.reflectionPerm i j)).baseChange K h =
      (P.root' j).baseChange K h - (P.pairing j i : K) * (P.root' i).baseChange K h := by
  have : P.root' (P.reflectionPerm i j) = P.root' j - P.pairing j i • P.root' i := by
    simp [RootPairing.root', P.root_reflectionPerm, P.reflection_apply_root]
  rw [this, map_sub, map_smul]
  simp

/-- The coroot of the root `s_i(j)` as an element of `t`. -/
theorem tmul_coroot_reflectionPerm (i j : ι) :
    (1 : K) ⊗ₜ[ℤ] P.coroot (P.reflectionPerm i j) = 1 ⊗ₜ P.coroot j - (P.pairing i j : K) • 1 ⊗ₜ P.coroot i := by
  rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul K]

/-- The value of a root on its own coroot. -/
private theorem baseChange_root'_coroot_self (i : ι) : (P.root' i).baseChange K (1 ⊗ₜ P.coroot i) = 2 := by
  simp

/-- The reflection in the coroot of `i` as a linear map of `t`. -/
private theorem coreflection_baseChange_apply (i : ι) (h : K ⊗[ℤ] Y) :
    (P.coreflection i).toLinearMap.baseChange K h = h - (P.root' i).baseChange K h • (1 ⊗ₜ P.coroot i) := by
  induction h using TensorProduct.inductionOn with
  | tmul a y =>
    simp [RootPairing.coreflection_apply, TensorProduct.tmul_sub, TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, hx, hy, map_add, add_smul]; abel

/-- The symmetry of `b` for two coroots. -/
private theorem mul_pairing_eq {b : LinearMap.BilinForm K (K ⊗[ℤ] Y)} (hb : b.IsSymm) {c : ι → K}
    (hc : ∀ h i, b h (1 ⊗ₜ P.coroot i) = c i * (P.root' i).baseChange K h) (i j : ι) :
    c i * (P.pairing i j : K) = c j * (P.pairing j i : K) := by
  have h (k l : ι) : b (1 ⊗ₜ P.coroot k) (1 ⊗ₜ P.coroot l) = c l * (P.pairing l k : K) := by rw [hc]; simp
  rw [← h, ← h, hb.eq]

/-- The values of an invariant form on the root vectors of two roots `α` and `β` are related by the Cartan integers:
`c_α ⟨α, β^∨⟩ = c_β ⟨β, α^∨⟩`. So on a component they are proportional to the squares of the lengths of the coroots, as
far as the Cartan integers are not zero in `K`. -/
theorem InvariantLieForm.rootValue_mul_pairing (B : InvariantLieForm K P) (i j : ι) :
    B.rootValue i * (P.pairing i j : K) = B.rootValue j * (P.pairing j i : K) :=
  mul_pairing_eq B.isSymm B.torusForm_coroot i j

/-- If a nondegenerate form `b` on `t` satisfies `b(h, α^∨) = c_α α(h)`, then no root vanishes on `t`. -/
theorem baseChange_root'_ne_zero {b : LinearMap.BilinForm K (K ⊗[ℤ] Y)} (hb : b.Nondegenerate) {c : ι → K}
    (hc : ∀ h i, b h (1 ⊗ₜ P.coroot i) = c i * (P.root' i).baseChange K h) (i : ι) :
    (P.root' i).baseChange K ≠ 0 := by
  intro h0
  -- otherwise the root and its coroot are zero in `K`, but their pairing is two
  have h1 : (1 : K) ⊗ₜ[ℤ] P.coroot i = 0 := hb.2 _ fun h ↦ by rw [hc, h0, LinearMap.zero_apply, mul_zero]
  refine one_ne_zero (P.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero i (a := (1 : K))
    (fun y ↦ ?_) fun x ↦ ?_)
  · simpa using LinearMap.congr_fun h0 (1 ⊗ₜ y)
  · simpa [RootPairing.coroot'] using congrArg (Module.Dual.baseChange K (P.toLinearMap x)) h1

/-- An invariant form from a nondegenerate symmetric form `b` on `t` with `b(h, α^∨) = c_α α(h)`. Since no root vanishes
on `t`, this equation implies that `c` is constant on the orbits of the Weyl group. -/
@[simps]
def InvariantLieForm.ofNondegenerate (b : LinearMap.BilinForm K (K ⊗[ℤ] Y)) (hb : b.IsSymm) (hb' : b.Nondegenerate)
    (c : ι → K) (hc : ∀ h i, b h (1 ⊗ₜ P.coroot i) = c i * (P.root' i).baseChange K h) : InvariantLieForm K P where
  torusForm := b
  rootValue := c
  isSymm := hb
  rootValue_reflectionPerm i j := by
    obtain ⟨h, hh⟩ := DFunLike.ne_iff.1 (baseChange_root'_ne_zero hb' hc (P.reflectionPerm i j))
    refine mul_right_cancel₀ hh ?_
    rw [← hc, tmul_coroot_reflectionPerm, map_sub, map_smul, hc, hc, baseChange_root'_reflectionPerm, smul_eq_mul]
    linear_combination -(P.root' i).baseChange K h * mul_pairing_eq hb hc i j
  torusForm_coroot := hc

/-- The restriction `b` of an invariant form to `t` is invariant under the reflections, so under the Weyl group. -/
theorem InvariantLieForm.torusForm_coreflection (B : InvariantLieForm K P) (i : ι) (h h' : K ⊗[ℤ] Y) :
    B.torusForm ((P.coreflection i).toLinearMap.baseChange K h) ((P.coreflection i).toLinearMap.baseChange K h') =
      B.torusForm h h' := by
  have hs (h) : B.torusForm (1 ⊗ₜ P.coroot i) h = B.rootValue i * (P.root' i).baseChange K h :=
    (B.isSymm.eq _ _).trans (B.torusForm_coroot h i)
  rw [coreflection_baseChange_apply, coreflection_baseChange_apply, map_sub, map_smul, map_sub B.torusForm,
    map_smul B.torusForm, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hs, hs,
    B.torusForm_coroot, baseChange_root'_coroot_self]
  simp only [smul_eq_mul]
  ring

/-- If the characteristic is not two, invariance under the reflection in `i` implies `b(h, α^∨) = c_α α(h)`. -/
private theorem apply_coroot_of_reflection (h2 : (2 : K) ≠ 0) {b : LinearMap.BilinForm K (K ⊗[ℤ] Y)} {i : ι}
    (hb : ∀ h h', b (h - (P.root' i).baseChange K h • 1 ⊗ₜ P.coroot i) h' =
      b h (h' - (P.root' i).baseChange K h' • 1 ⊗ₜ P.coroot i)) (h : K ⊗[ℤ] Y) :
    b h (1 ⊗ₜ P.coroot i) = b (1 ⊗ₜ P.coroot i) (1 ⊗ₜ P.coroot i) / 2 * (P.root' i).baseChange K h := by
  have := hb h (1 ⊗ₜ P.coroot i)
  rw [baseChange_root'_coroot_self, map_sub b, LinearMap.sub_apply, map_smul b, LinearMap.smul_apply, map_sub, map_smul,
    smul_eq_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff h2]
  linear_combination this

/-- If the characteristic is not two, a symmetric form `b` on `t` that is invariant under the reflections gives an
invariant form, with `c_α = b(α^∨, α^∨) / 2`. With `InvariantLieForm.torusForm_coreflection` this says that an invariant
form on the Lie algebra is then the same as a symmetric form on `t` that is invariant under the Weyl group. -/
@[simps]
def InvariantLieForm.ofReflectionInvariant (h2 : (2 : K) ≠ 0) (b : LinearMap.BilinForm K (K ⊗[ℤ] Y)) (hb : b.IsSymm)
    (hb' : ∀ i h h', b ((P.coreflection i).toLinearMap.baseChange K h)
      ((P.coreflection i).toLinearMap.baseChange K h') = b h h') : InvariantLieForm K P where
  torusForm := b
  rootValue i := b (1 ⊗ₜ P.coroot i) (1 ⊗ₜ P.coroot i) / 2
  isSymm := hb
  rootValue_reflectionPerm i j := by
    have : (1 : K) ⊗ₜ[ℤ] P.coroot (P.reflectionPerm i j) =
        (P.coreflection i).toLinearMap.baseChange K (1 ⊗ₜ P.coroot j) := by simp
    rw [this, hb']
  torusForm_coroot h i := by
    have hs (h) : (P.coreflection i).toLinearMap.baseChange K ((P.coreflection i).toLinearMap.baseChange K h) = h := by
      induction h using TensorProduct.inductionOn with
      | tmul a y => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    refine apply_coroot_of_reflection h2 (fun h h' ↦ ?_) h
    rw [← coreflection_baseChange_apply, ← coreflection_baseChange_apply, ← hb' i h, hs]

/-! ### The form attached to a Weyl group of invertible order -/

/-- If there is a root and the order of the Weyl group is not zero in `K`, then `2` is not zero in `K`, because the
reflections have order two. -/
theorem two_ne_zero_of_card_weylGroup (hW : (Nat.card P.weylGroup : K) ≠ 0) (i : ι) : (2 : K) ≠ 0 := by
  intro h2
  have h : orderOf (RootPairing.weylGroup.ofIdx P i) = 2 :=
    orderOf_eq_prime (by rw [pow_two, RootPairing.weylGroup.ofIdx_mul_self]) (RootPairing.weylGroup.ofIdx_ne_one P i)
  obtain ⟨m, hm⟩ := h ▸ orderOf_dvd_natCard (RootPairing.weylGroup.ofIdx P i)
  rw [hm, Nat.cast_mul, Nat.cast_two, h2, zero_mul] at hW
  exact hW rfl

/-- If the order of the Weyl group is not zero in `K`, then `t` is the direct sum of `z_J` and of the span of the
coroots of `J`, for every set `J` of roots. The projection to `z_J` is the average over the group that the reflections
of `J` generate. -/
theorem isCompl_leviCenter (hW : (Nat.card P.weylGroup : K) ≠ 0) (J : Set ι) :
    IsCompl (leviCenter K P J) (Submodule.span K ((fun i ↦ (1 : K) ⊗ₜ[ℤ] P.coroot i) '' J)) := by
  -- the group generated by the reflections of `J`
  let G := Subgroup.closure (P.coreflection '' J)
  have hdvd : Nat.card G ∣ Nat.card P.weylGroup := by
    rw [Nat.card_congr P.weylGroupMulEquivCoreflectionGroup.toEquiv]
    exact Subgroup.card_dvd_of_le (Subgroup.closure_mono (Set.image_subset_range _ _))
  have hG0 : (Nat.card G : K) ≠ 0 := fun h ↦ hW (by obtain ⟨m, hm⟩ := hdvd; rw [hm, Nat.cast_mul, h, zero_mul])
  have : Finite G := Nat.finite_of_card_ne_zero (fun h ↦ hG0 (by rw [h, Nat.cast_zero]))
  have := Fintype.ofFinite G
  have : Invertible (Fintype.card G : K) := invertibleOfNonzero (by rwa [← Nat.card_eq_fintype_card])
  let ρ : Representation K G (K ⊗[ℤ] Y) := (Module.End.baseChangeHom ℤ K Y).toMonoidHom.comp
    ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp G.subtype)
  have hρ (g : G) (h) : ρ g h = (g : Y ≃ₗ[ℤ] Y).toLinearMap.baseChange K h := rfl
  let s (i : J) : G := ⟨P.coreflection i, Subgroup.subset_closure ⟨i, i.2, rfl⟩⟩
  have hs (i : J) (h) : ρ (s i) h = h - (P.root' i).baseChange K h • (1 ⊗ₜ P.coroot i) :=
    coreflection_baseChange_apply (i : ι) h
  -- `G` acts trivially on `z_J` and modulo the span `S` of the coroots of `J`
  let S := Submodule.span K ((fun i ↦ (1 : K) ⊗ₜ[ℤ] P.coroot i) '' J)
  have hG (g : G) (h) : ρ g h - h ∈ S ∧ (h ∈ leviCenter K P J → ρ g h = h) := by
    obtain ⟨g, hg⟩ := g
    have hgen (i : ι) (hi : i ∈ J) (h) : (P.coreflection i).toLinearMap.baseChange K h - h ∈ S ∧
        (h ∈ leviCenter K P J → (P.coreflection i).toLinearMap.baseChange K h = h) := by
      rw [coreflection_baseChange_apply, sub_sub_cancel_left]
      exact ⟨neg_mem (S.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)),
        fun hh ↦ by rw [mem_leviCenter.1 hh i hi, zero_smul, sub_zero]⟩
    rw [hρ]
    induction hg using Subgroup.closure_induction'' generalizing h with
    | mem g hg => obtain ⟨i, hi, rfl⟩ := hg; exact hgen i hi h
    | inv_mem g hg => obtain ⟨i, hi, rfl⟩ := hg; exact hgen i hi h
    | one => simp
    | mul g₁ g₂ hg₁ hg₂ h₁ h₂ =>
      have := LinearMap.congr_fun (map_mul ρ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩) h
      change (g₁ * g₂).toLinearMap.baseChange K h = _ at this
      rw [this]
      exact ⟨by rw [← sub_add_sub_cancel]; exact add_mem (h₁ _).1 (h₂ h).1,
        fun hh ↦ (congrArg (ρ ⟨g₁, hg₁⟩) ((h₂ h).2 hh)).trans ((h₁ h).2 hh)⟩
  constructor
  · -- the average is the identity on `z_J` and zero on `S`
    rw [Submodule.disjoint_def]
    intro h hz hh
    rw [← ρ.averageMap_id h fun g ↦ (hG g h).2 hz]
    refine (Submodule.span_le (p := LinearMap.ker ρ.averageMap)).2 ?_ hh
    rintro _ ⟨i, hi, rfl⟩
    have := LinearMap.congr_fun (ρ.averageMap_comp_ρ (s ⟨i, hi⟩)) (1 ⊗ₜ P.coroot i)
    rw [LinearMap.comp_apply, hs, baseChange_root'_coroot_self, map_sub, map_smul, two_smul,
      sub_add_cancel_left] at this
    refine (smul_eq_zero.1 ?_).resolve_left (two_ne_zero_of_card_weylGroup hW i)
    rw [two_smul]
    nth_rw 1 [← this]
    exact neg_add_cancel _
  · -- the average of `h` lies in `z_J` and differs from `h` by an element of `S`
    rw [Submodule.codisjoint_iff_exists_add_eq]
    refine fun h ↦ ⟨ρ.averageMap h, h - ρ.averageMap h, mem_leviCenter.2 fun i hi ↦ ?_, ?_, add_sub_cancel _ _⟩
    · have := ρ.averageMap_invariant h (s ⟨i, hi⟩)
      rw [hs, sub_eq_self] at this
      have := congrArg ((P.root' i).baseChange K) this
      rw [map_smul, baseChange_root'_coroot_self, map_zero, smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_right (two_ne_zero_of_card_weylGroup hW i)
    · have : h - ρ.averageMap h = -(⅟(Fintype.card G : K) • ∑ g : G, (ρ g h - h)) := by
        rw [ρ.averageMap_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul K, smul_smul, invOf_mul_self, one_smul, neg_sub]
      rw [this]
      exact neg_mem (S.smul_mem _ (sum_mem fun g _ ↦ (hG g h).1))

/-- The form with `c = 1` on a set `O` of roots with symmetric Cartan integers, extended by zero on `z_O`. -/
private theorem exists_form_of_codisjoint (h2 : ∀ _ : ι, (2 : K) ≠ 0) {O : Set ι}
    (hO : ∀ i ∈ O, ∀ j ∈ O, P.pairing i j = P.pairing j i) (hO' : ∀ i, ∀ j ∈ O, P.reflectionPerm i j ∈ O)
    (hc : Codisjoint (leviCenter K P O) (Submodule.span K ((fun i ↦ (1 : K) ⊗ₜ[ℤ] P.coroot i) '' O))) :
    ∃ B : LinearMap.BilinForm K (K ⊗[ℤ] Y), B.IsSymm ∧
      (∀ i ∈ O, ∀ h, B h (1 ⊗ₜ P.coroot i) = (P.root' i).baseChange K h) ∧ (∀ h ∈ leviCenter K P O, B h = 0) ∧
      ∀ i, ∃ c : K, ∀ h, B h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h := by
  -- the combinations of the coroots and of the roots of `O` with given coefficients
  let Φ : (O →₀ K) →ₗ[K] K ⊗[ℤ] Y := Finsupp.linearCombination K fun i : O ↦ 1 ⊗ₜ P.coroot i
  let Ψ : (O →₀ K) →ₗ[K] Dual K (K ⊗[ℤ] Y) := Finsupp.linearCombination K fun i : O ↦ (P.root' i).baseChange K
  have hΨ (u) (h) (hh : h ∈ leviCenter K P O) : Ψ u h = 0 := by
    have : (LinearMap.applyₗ h) ∘ₗ Ψ = 0 := Finsupp.lhom_ext fun i c ↦ by simp [Ψ, mem_leviCenter.1 hh i i.2]
    exact LinearMap.congr_fun this u
  have hΨv (u) (k : O) : Ψ u (1 ⊗ₜ P.coroot k) = (P.root' k).baseChange K (Φ u) := by
    have : (LinearMap.applyₗ (1 ⊗ₜ P.coroot k)) ∘ₗ Ψ = (P.root' k).baseChange K ∘ₗ Φ :=
      Finsupp.lhom_ext fun i c ↦ by simp [Ψ, Φ, hO i i.2 k k.2]
    exact LinearMap.congr_fun this u
  have hΨΦ (u u') : Ψ u (Φ u') = Ψ u' (Φ u) := by
    have : Ψ u ∘ₗ Φ = LinearMap.applyₗ (Φ u) ∘ₗ Ψ := Finsupp.lhom_ext fun k c ↦ by
      simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
      simp only [Φ, Ψ, Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply]
      exact congrArg _ (hΨv u k)
    exact LinearMap.congr_fun this u'
  -- a linear choice of coefficients modulo `z_O`
  obtain ⟨c, hcoef⟩ : ∃ c : K ⊗[ℤ] Y →ₗ[K] (O →₀ K), ∀ h, h - Φ (c h) ∈ leviCenter K P O := by
    obtain ⟨r, hr⟩ := ((leviCenter K P O).mkQ ∘ₗ Φ).exists_rightInverse_of_surjective (by
      rw [LinearMap.range_comp, Finsupp.range_linearCombination, ← Set.image_eq_range (fun i ↦ 1 ⊗ₜ P.coroot i)]
      exact (Submodule.map_mkQ_eq_top _ _).2 hc.eq_top)
    exact ⟨r ∘ₗ (leviCenter K P O).mkQ, fun h ↦ (Submodule.Quotient.eq _).1 (LinearMap.congr_fun hr _).symm⟩
  let B : LinearMap.BilinForm K (K ⊗[ℤ] Y) := Ψ ∘ₗ c
  have hB (h h') : B h h' = Ψ (c h) (Φ (c h')) := by
    rw [← sub_eq_zero]
    exact (map_sub _ _ _).symm.trans (hΨ _ _ (hcoef h'))
  have hsymm (h h') : B h h' = B h' h := by rw [hB, hΨΦ, ← hB]
  have hBO (i) (hi : i ∈ O) (h) : B h (1 ⊗ₜ P.coroot i) = (P.root' i).baseChange K h := by
    refine (hΨv _ ⟨i, hi⟩).trans ?_
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact mem_leviCenter.1 (hcoef h) i hi
  have hB0 (h) (hh : h ∈ leviCenter K P O) : B h = 0 := LinearMap.ext fun h' ↦ (hsymm h h').trans (hΨ _ _ hh)
  refine ⟨B, ⟨hsymm⟩, hBO, hB0, fun i ↦ ?_⟩
  -- the form is invariant under the reflection in `i`
  have hinv (h h') : B (h - (P.root' i).baseChange K h • 1 ⊗ₜ P.coroot i) h' =
      B h (h' - (P.root' i).baseChange K h' • 1 ⊗ₜ P.coroot i) := by
    have hle : (⊤ : Submodule K (K ⊗[ℤ] Y)) ≤ LinearMap.ker (B (h - (P.root' i).baseChange K h • 1 ⊗ₜ P.coroot i) -
        B h ∘ₗ (LinearMap.id - ((P.root' i).baseChange K).smulRight (1 ⊗ₜ P.coroot i))) := by
      rw [← hc.eq_top]
      refine sup_le (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
      · have hz' : z - (P.root' i).baseChange K z • 1 ⊗ₜ P.coroot i ∈ leviCenter K P O := mem_leviCenter.2 fun j hj ↦ by
          have := mem_leviCenter.1 hz _ (hO' i j hj)
          rw [baseChange_root'_reflectionPerm] at this
          simpa [mul_comm] using this
        have h1 := (hsymm (h - (P.root' i).baseChange K h • 1 ⊗ₜ P.coroot i) z).trans (LinearMap.congr_fun (hB0 z hz) _)
        have h2 := (hsymm h _).trans (LinearMap.congr_fun (hB0 _ hz') h)
        exact sub_eq_zero.2 (h1.trans h2.symm)
      · rintro _ ⟨j, hj, rfl⟩
        have h1 := hBO j hj (h - (P.root' i).baseChange K h • 1 ⊗ₜ P.coroot i)
        have h2 := hBO _ (hO' i j hj) h
        rw [baseChange_root'_reflectionPerm, tmul_coroot_reflectionPerm] at h2
        refine sub_eq_zero.2 (h1.trans (.trans ?_ (h2.symm.trans ?_)))
        · simp [mul_comm]
        · simp
    exact sub_eq_zero.1 (hle (Submodule.mem_top (x := h')))
  exact ⟨_, apply_coroot_of_reflection (h2 i) hinv⟩

/-- If the kernel of an invariant form contains the coroot of `i`, there is an invariant form with a smaller kernel. -/
private theorem exists_ker_lt_ker [Finite ι] (hW : (Nat.card P.weylGroup : K) ≠ 0)
    {B : LinearMap.BilinForm K (K ⊗[ℤ] Y)} (hB : B.IsSymm)
    (hB' : ∀ i, ∃ c : K, ∀ h, B h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h) {i : ι}
    (hi : B (1 ⊗ₜ P.coroot i) = 0) :
    ∃ B' : LinearMap.BilinForm K (K ⊗[ℤ] Y), B'.IsSymm ∧
      (∀ i, ∃ c : K, ∀ h, B' h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h) ∧
      LinearMap.ker B' < LinearMap.ker B := by
  have := Fintype.ofFinite ι
  let l (j : ι) : ℤ := P.RootForm (P.root j) (P.root j)
  have hl (j : ι) : l j ≠ 0 := P.toInvariantForm.ne_zero j
  -- the roots `j` of the same length as `i` with coroot in the kernel of `B`
  let O : Set ι := {j | l j = l i ∧ B (1 ⊗ₜ P.coroot j) = 0}
  have hO : ∀ j ∈ O, ∀ k ∈ O, P.pairing j k = P.pairing k j := fun j hj k hk ↦ by
    have := P.toInvariantForm.pairing_mul_eq_pairing_mul_swap j k
    change P.pairing k j * l j = P.pairing j k * l k at this
    rw [hj.1, hk.1] at this
    exact (mul_right_cancel₀ (hl i) this).symm
  have hO' (j k : ι) (hk : k ∈ O) : P.reflectionPerm j k ∈ O := by
    refine ⟨?_, ?_⟩
    · change P.RootForm _ _ = l i
      rw [P.root_reflectionPerm, P.rootForm_reflection_reflection_apply]
      exact hk.1
    · obtain ⟨c, hc⟩ := hB' j
      have h1 : c * (P.pairing j k : K) = 0 := by
        have := hc (1 ⊗ₜ P.coroot k)
        rw [hk.2] at this
        simpa using this.symm
      refine LinearMap.ext fun h ↦ ?_
      have h2 : B (1 ⊗ₜ P.coroot j) h = c * (P.root' j).baseChange K h := (hB.eq _ _).trans (hc h)
      rw [tmul_coroot_reflectionPerm, map_sub, map_smul, hk.2, zero_sub, LinearMap.neg_apply, LinearMap.smul_apply, h2,
        smul_eq_mul, mul_left_comm, ← mul_assoc, h1, zero_mul, neg_zero, LinearMap.zero_apply]
  have hc := (isCompl_leviCenter hW O).codisjoint
  obtain ⟨B₁, h1, h2, h3, h4⟩ := exists_form_of_codisjoint (two_ne_zero_of_card_weylGroup hW) hO hO' hc
  -- the kernel of `B + B₁` lies in `z_O`
  have hz {x : K ⊗[ℤ] Y} (hx : (B + B₁) x = 0) : x ∈ leviCenter K P O := mem_leviCenter.2 fun j hj ↦ by
    have := LinearMap.congr_fun hx (1 ⊗ₜ P.coroot j)
    rw [LinearMap.add_apply, LinearMap.add_apply, h2 j hj, ← hB.eq, hj.2] at this
    simpa using this
  refine ⟨B + B₁, ⟨fun h h' ↦ congrArg₂ (· + ·) (hB.eq h h') (h1.eq h h')⟩, fun j ↦ ?_,
    lt_of_le_of_ne (fun x hx ↦ ?_) fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hB' j
    obtain ⟨c', hc'⟩ := h4 j
    exact ⟨c + c', fun h ↦ by rw [LinearMap.add_apply, LinearMap.add_apply, hc, hc', add_mul]⟩
  · have := h3 x (hz hx)
    rw [LinearMap.mem_ker, LinearMap.add_apply, this, add_zero] at hx
    exact hx
  · have := mem_leviCenter.1 (hz (x := 1 ⊗ₜ P.coroot i) (by rw [← LinearMap.mem_ker, h]; exact hi)) i ⟨rfl, hi⟩
    exact two_ne_zero_of_card_weylGroup hW i (by simpa using this)

/-- There is an invariant form on `t` whose kernel is zero. -/
private theorem exists_ker_eq_bot [Finite ι] [Module.Finite ℤ Y] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    ∃ B : LinearMap.BilinForm K (K ⊗[ℤ] Y), B.IsSymm ∧
      (∀ i, ∃ c : K, ∀ h, B h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h) ∧ LinearMap.ker B = ⊥ := by
  have hc := isCompl_leviCenter hW (Set.univ : Set ι)
  -- a symmetric form whose kernel is the span of the coroots, on which no nonzero vector is killed by all roots
  let q : K ⊗[ℤ] Y →ₗ[K] (Fin _ → K) :=
    (Module.finBasis K (leviCenter K P Set.univ)).equivFun.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hc
  let B₀ : LinearMap.BilinForm K (K ⊗[ℤ] Y) := (dotProductBilin K K).compl₁₂ q q
  have hB₀ (h h') : B₀ h h' = q h ⬝ᵥ q h' := rfl
  have hsurj : Function.Surjective q :=
    (Module.finBasis K (leviCenter K P Set.univ)).equivFun.surjective.comp (Submodule.projectionOnto_surjective hc)
  have hq {h} : q h = 0 ↔ h ∈ Submodule.span K ((fun i ↦ (1 : K) ⊗ₜ[ℤ] P.coroot i) '' Set.univ) := by
    simp [q]
  have hker : LinearMap.ker B₀ ⊓ leviCenter K P Set.univ = ⊥ := by
    refine eq_bot_iff.2 fun h ⟨h1, h2⟩ ↦ Submodule.disjoint_def.1 hc.disjoint h h2 (hq.1 (dotProduct_eq_zero _ ?_))
    intro w
    obtain ⟨h', rfl⟩ := hsurj w
    exact LinearMap.congr_fun h1 h'
  -- make the kernel smaller until it is zero
  have key (U : Submodule K (K ⊗[ℤ] Y)) : ∀ B : LinearMap.BilinForm K (K ⊗[ℤ] Y), B.IsSymm →
      (∀ i, ∃ c : K, ∀ h, B h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h) → LinearMap.ker B = U →
      U ⊓ leviCenter K P Set.univ = ⊥ → ∃ B : LinearMap.BilinForm K (K ⊗[ℤ] Y), B.IsSymm ∧
        (∀ i, ∃ c : K, ∀ h, B h (1 ⊗ₜ P.coroot i) = c * (P.root' i).baseChange K h) ∧ LinearMap.ker B = ⊥ := by
    induction U using WellFoundedLT.induction with
    | ind U ih =>
      rintro B hB hB' rfl hU
      by_cases h0 : LinearMap.ker B = ⊥
      · exact ⟨B, hB, hB', h0⟩
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h0
      -- some root `i` does not vanish on `x`, so the coroot of `i` lies in the kernel
      obtain ⟨i, hi⟩ : ∃ i, (P.root' i).baseChange K x ≠ 0 := by
        by_contra! h
        exact hx0 ((Submodule.mem_bot K).1 (hU ▸ ⟨hx, mem_leviCenter.2 fun i _ ↦ h i⟩))
      obtain ⟨c, hc⟩ := hB' i
      have hc0 : c = 0 := by
        have := hc x
        rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply, eq_comm, mul_eq_zero] at this
        exact this.resolve_right hi
      obtain ⟨B', h1, h2, h3⟩ := exists_ker_lt_ker hW hB hB' (i := i)
        (LinearMap.ext fun h ↦ (hB.eq _ _).trans (by rw [hc, hc0, zero_mul, LinearMap.zero_apply]))
      exact ih _ h3 B' h1 h2 rfl (eq_bot_iff.2 (hU ▸ inf_le_inf_right _ h3.le))
  refine key _ B₀ ⟨fun h h' ↦ dotProduct_comm (q h) (q h')⟩ (fun i ↦ ⟨0, fun h ↦ ?_⟩) rfl hker
  rw [hB₀, hq.2 (Submodule.subset_span ⟨i, Set.mem_univ i, rfl⟩), dotProduct_zero, zero_mul]

/-- **From the order of the Weyl group to an invariant form.** If the order of the Weyl group is not zero in `K`, then
there is a nondegenerate invariant symmetric form on the Lie algebra that is also nondegenerate on `z_J` for every set
`J` of roots. For sets of simple roots, this is the implication from the first to the second condition of Theorem 4.8
(page 48). The module docstring explains the proof. -/
theorem exists_invariantLieForm [Finite ι] [Module.Finite ℤ Y] (hW : (Nat.card P.weylGroup : K) ≠ 0) :
    ∃ B : InvariantLieForm K P,
      B.Nondegenerate ∧ ∀ J : Set ι, (B.torusForm.restrict (leviCenter K P J)).Nondegenerate := by
  obtain ⟨B, hB, hB', hker⟩ := exists_ker_eq_bot hW
  have h2 := two_ne_zero_of_card_weylGroup hW
  choose c hc using hB'
  have hc0 (i : ι) : c i ≠ 0 := fun h ↦ by
    have : (1 : K) ⊗ₜ[ℤ] P.coroot i ∈ LinearMap.ker B :=
      LinearMap.ext fun h' ↦ (hB.eq _ _).trans (by rw [hc, h, zero_mul, LinearMap.zero_apply])
    rw [hker, Submodule.mem_bot] at this
    exact h2 i (by rw [← baseChange_root'_coroot_self (P := P) i, this, map_zero])
  have hB0 : B.Nondegenerate :=
    hB.isRefl.nondegenerate_iff_separatingLeft.2 (LinearMap.separatingLeft_iff_ker_eq_bot.2 hker)
  refine ⟨.ofNondegenerate B hB hB0 c fun h i ↦ hc i h, ⟨hB0, hc0⟩, fun J ↦ ?_⟩
  have hJ : (B.restrict (leviCenter K P J)).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  refine hJ.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx ↦ ?_
  -- `x` is orthogonal to `z_J` and to the coroots of `J`
  have hle : (⊤ : Submodule K (K ⊗[ℤ] Y)) ≤ LinearMap.ker (B x) := by
    rw [← (isCompl_leviCenter hW J).sup_eq_top]
    refine sup_le (fun y hy ↦ hx ⟨y, hy⟩) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact (hc i x).trans (by rw [mem_leviCenter.1 x.2 i hi, mul_zero])
  have : (x : K ⊗[ℤ] Y) ∈ LinearMap.ker B := LinearMap.ext fun y ↦ hle (Submodule.mem_top (x := y))
  rw [hker, Submodule.mem_bot] at this
  exact Subtype.ext this

end Functoriality
