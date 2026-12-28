/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.InvariantLieForm
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Algebra.Lie.Chevalley.Reductive
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.RootSystem.IntegralValues
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Invariant symmetric forms on the Chevalley Lie algebra

`InvariantLieForm` describes the invariant symmetric forms on the Lie algebra of a split reductive group by the root
datum. This file compares it with the usual notion, a bilinear form on the Lie algebra that is invariant for the bracket
(`LinearMap.BilinForm.lieInvariant` in Mathlib), and with the invariance under the torus and the root groups. It also
shows that `leviCenter` is the centre of the Lie algebra of a Levi subgroup.

## The Lie algebra

For a finite root datum `P` and a table `c` of Chevalley constants, TauCeti has the Chevalley Lie algebra
`RootPairing.ChevalleyLieAlgebra c` over `ℤ`. Such a table exists if and only if `P` is reduced
(`RootPairing.nonempty_chevalleyConstants_iff`). Over a field `K` of any characteristic, `K ⊗ ChevalleyLieAlgebra c` is
the Lie algebra of the split reductive group with root datum `P`. It is the sum of `t = K ⊗ Y` and of the lines of the
root vectors `e_i`, with the brackets `⁅h, e_i⁆ = α_i(h) e_i`, `⁅e_i, e_{-i}⁆ = α_i^∨` and `⁅e_i, e_j⁆ = N_ij e_{i+j}`.

## The action of the group

The torus and the root groups act on this Lie algebra as follows. These facts about the group are not formalized here.

* A point of the torus is a homomorphism `τ` from `X` to `Kˣ`. It is the identity on `t` and multiplies `e_i` by
  `τ(α_i)`.
* The element with parameter `s` of the root group of `i` acts by `∑ s ^ n (ad e_i) ^ n / n!`. Here `(ad e_i) ^ n / n!`
  is an operator on the Lie algebra over `ℤ`. It is zero for `n ≥ 4`, and also for `n = 3` if there is no component of
  type `G₂` (`ad_root_pow_eq_zero`).

So this sum can be computed over `K` if `2` is not zero in `K` and if, for a component of type `G₂`, also `3` is not
zero in `K`. This is the case if the order of the Weyl group is not zero in `K`: a reflection has order two, and the
Weyl group of type `G₂` has order twelve.

## Main results

* `InvariantLieForm.toBilinForm`: an invariant form `B` in terms of the root datum gives a bilinear form on the Lie
  algebra. It is symmetric (`InvariantLieForm.toBilinForm_isSymm`) and invariant for the bracket
  (`InvariantLieForm.toBilinForm_lieInvariant`), and it is nondegenerate if and only if `B` is
  (`InvariantLieForm.toBilinForm_nondegenerate_iff`).
* `InvariantLieForm.ofBilinForm`: a symmetric invariant form on the Lie algebra whose restriction to `t` is
  nondegenerate comes from exactly one `B` (`InvariantLieForm.toBilinForm_ofBilinForm`,
  `InvariantLieForm.ofBilinForm_toBilinForm`).
* `InvariantLieForm.toBilinForm_isOrthogonal_torus`: the bilinear form of `B` is invariant under the torus.
* `isOrthogonal_exp_ad_root`: if the characteristic is not two, a form that is invariant for the bracket is also
  invariant under the maps `∑ s ^ n (ad e_i) ^ n / n!`.
* `leviSubalgebra`: the Lie algebra of a standard Levi subgroup. By `mem_center_leviSubalgebra_iff` its centre is the
  subspace `z_J` of `t`, that is, `leviCenter`.
* `nondegenerate_restrict_center_leviSubalgebra_iff`: so a form is nondegenerate on the centre of a Levi subalgebra if
  and only if its restriction to `t` is nondegenerate on `z_J`.

Without the condition on `t`, invariance for the bracket is weaker than invariance under the group. An example is `SL₂`
in characteristic two with root vectors `e` and `f`: the coroot `⁅e, f⁆` spans the centre, and a symmetric form with
this vector in its kernel is invariant for the bracket, also if its value on `(e, e)` is not zero. Such a form is not
invariant under the torus.
-/

@[expose] public section

open scoped Nat TensorProduct
open Module
open RootPairing (ChevalleyLieAlgebra)
open RootPairing.ChevalleyLieAlgebra (baseChangeEquiv)

namespace Functoriality

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {K : Type*} [Field K] {P : RootPairing ι ℤ X Y}
  (c : P.ChevalleyConstants)

/-! ### Structure constants and the values of an invariant form -/

/-- If three roots have sum zero, any two of them are linearly independent. -/
private theorem pairing_mul_pairing_ne_four [P.IsReduced] {i j k : ι} (h : P.root i + P.root j + P.root k = 0) :
    P.pairing j k * P.pairing k j ≠ 4 := by
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv X := .of_isTorsionFree ℤ X
  refine P.coxeterWeight_ne_four_of_linearIndependent (P.linearIndependent_of_add_mem_range_root
    ⟨P.reflectionPerm i i, ?_⟩)
  rw [P.root_reflectionPerm, P.reflection_apply_self]
  linear_combination (norm := module) (-1 : ℤ) • h

/-- For three roots with sum zero, the structure constants satisfy `N_ij ⟨α_j, α_k^∨⟩ = N_ki ⟨α_k, α_j^∨⟩`. -/
private theorem structConst_mul_pairing {i j k : ι} (h : P.root i + P.root j + P.root k = 0) :
    c.structConst i j * P.pairing j k = c.structConst k i * P.pairing k j := by
  have := Fintype.ofFinite ι
  have := c.isReduced
  let l (j : ι) : ℤ := P.RootForm (P.root j) (P.root j)
  have hl (j : ι) : l j ≠ 0 := P.toInvariantForm.ne_zero j
  have hl' : P.pairing j k * l k = P.pairing k j * l j := (P.toInvariantForm.pairing_mul_eq_pairing_mul_swap j k).symm
  -- the coroots of the three roots satisfy two linear relations, so these are proportional
  have hA := c.coroot_jacobi h
  have hB : l i • P.coroot i + l j • P.coroot j + l k • P.coroot k = 0 := by
    have hl (j : ι) : l j • P.coroot j = 2 • P.Polarization (P.root j) := P.rootForm_self_smul_coroot j
    rw [hl, hl, hl, ← smul_add, ← smul_add, ← map_add, ← map_add, h, map_zero, smul_zero]
  have hC : (l i * c.structConst k i - c.structConst j k * l j) • P.coroot j +
      (l i * c.structConst i j - c.structConst j k * l k) • P.coroot k = 0 := by
    linear_combination (norm := module) (l i) • hA - (c.structConst j k) • hB
  have h1 := congrArg (P.root' j) hC
  have h2 := congrArg (P.root' k) hC
  simp only [map_add, map_smul, P.root'_coroot_eq_pairing, P.pairing_same, smul_eq_mul, map_zero] at h1 h2
  have hjk := pairing_mul_pairing_ne_four h
  have h3 : l i * c.structConst k i = c.structConst j k * l j :=
    sub_eq_zero.1 ((mul_eq_zero.1 (show (4 - P.pairing j k * P.pairing k j) * _ = 0 by
      linear_combination 2 * h1 - P.pairing j k * h2)).resolve_left (by omega))
  have h4 : l i * c.structConst i j = c.structConst j k * l k :=
    sub_eq_zero.1 ((mul_eq_zero.1 (show (4 - P.pairing j k * P.pairing k j) * _ = 0 by
      linear_combination 2 * h2 - P.pairing k j * h1)).resolve_left (by omega))
  exact mul_left_cancel₀ (hl i) (by
    linear_combination P.pairing j k * h4 - P.pairing k j * h3 + c.structConst j k * hl')

/-- The equation of `structConst_mul_rootValue` for roots `j` and `k` that are not orthogonal. -/
private theorem structConst_mul_rootValue_of_pairing_ne_zero (B : InvariantLieForm K P) {i j k : ι}
    (h : P.root i + P.root j + P.root k = 0) (hjk : P.pairing j k ≠ 0) :
    (c.structConst i j : K) * B.rootValue k = c.structConst k i * B.rootValue j := by
  have := c.isReduced
  have h1 : (c.structConst i j : K) * P.pairing j k = c.structConst k i * P.pairing k j := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) (structConst_mul_pairing c h)
  have h2 := B.rootValue_mul_pairing j k
  -- one of the two Cartan integers is `1` or `-1`
  have h3 : P.pairing j k ^ 2 = 1 ∨ P.pairing k j ^ 2 = 1 := by
    have h4 := P.pairingIn_pairingIn_mem_set_of_isCrystallographic j k
    have h5 := pairing_mul_pairing_ne_four h
    simp only [RootPairing.pairingIn_eq_pairing, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h4
    rcases h4 with h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 | h4 <;>
      simp_all
  rcases h3 with h3 | h3
  · have h3 : (P.pairing j k : K) ^ 2 = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) h3
    linear_combination B.rootValue k * P.pairing j k * h1 - c.structConst k i * P.pairing j k * h2 +
      (c.structConst k i * B.rootValue j - c.structConst i j * B.rootValue k) * h3
  · have h3 : (P.pairing k j : K) ^ 2 = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) h3
    linear_combination B.rootValue j * P.pairing k j * h1 - c.structConst i j * P.pairing k j * h2 +
      (c.structConst k i * B.rootValue j - c.structConst i j * B.rootValue k) * h3

/-- The values `c_i` of an invariant form on the root vectors are compatible with the structure constants: for three
roots with sum zero, `N_ij c_k = N_ki c_j`. This is the invariance `B(⁅e_i, e_j⁆, e_k) = B(⁅e_k, e_i⁆, e_j)`. It holds
in every characteristic, because for two of the three roots that are not orthogonal, one of the two Cartan integers is
`1` or `-1`. -/
theorem InvariantLieForm.structConst_mul_rootValue (B : InvariantLieForm K P) {i j k : ι}
    (h : P.root i + P.root j + P.root k = 0) :
    (c.structConst i j : K) * B.rootValue k = c.structConst k i * B.rootValue j := by
  have := c.isReduced
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  rcases ne_or_eq (P.pairing j k) 0 with hjk | hjk
  · exact structConst_mul_rootValue_of_pairing_ne_zero c B h hjk
  -- if `j` and `k` are orthogonal, the pairs `k, i` and `i, j` are not
  have h' (l : ι) : P.pairing i l + P.pairing j l + P.pairing k l = 0 := by
    simpa only [map_add, P.root_coroot'_eq_pairing, map_zero] using congrArg (P.coroot' l) h
  have hkj : P.pairing k j = 0 := P.pairing_eq_zero_iff.1 hjk
  have hij : P.pairing i j ≠ 0 := by
    have := h' j
    rw [P.pairing_same] at this
    omega
  have hki : P.pairing k i ≠ 0 := by
    have := h' k
    rw [P.pairing_same] at this
    rw [ne_eq, P.pairing_eq_zero_iff]
    omega
  exact (structConst_mul_rootValue_of_pairing_ne_zero c B (by rw [← h]; abel) hki).symm.trans
    (structConst_mul_rootValue_of_pairing_ne_zero c B (by rw [← h]; abel) hij).symm

/-! ### The form on the Chevalley Lie algebra -/

/-- The part of an invariant form that belongs to the root vectors, in the coordinates with respect to them: the
coordinates at `i` and at `-i` are multiplied, with the factor `c_i`. -/
noncomputable def InvariantLieForm.rootForm (B : InvariantLieForm K P) : LinearMap.BilinForm K (ι →₀ K) :=
  Finsupp.linearCombination K fun i ↦ B.rootValue i • FunLike.evalLinearMap K (ι →₀ K) (P.reflectionPerm i i)

/-- The bilinear form on the Lie algebra `K ⊗ ChevalleyLieAlgebra c` that belongs to an invariant form `B` in terms of
the root datum. It is `b` on `t = K ⊗ Y`, and its value on `e_i` and `e_{-i}` is `c_i`. All root vectors are orthogonal
to `t`, and two root vectors are orthogonal if their roots are not opposite. -/
noncomputable def InvariantLieForm.toBilinForm (B : InvariantLieForm K P) :
    LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c) :=
  B.torusForm.compl₁₂ (LinearMap.fst K _ _ ∘ₗ (baseChangeEquiv c K).toLinearMap)
    (LinearMap.fst K _ _ ∘ₗ (baseChangeEquiv c K).toLinearMap) +
  B.rootForm.compl₁₂ (LinearMap.snd K _ _ ∘ₗ (baseChangeEquiv c K).toLinearMap)
    (LinearMap.snd K _ _ ∘ₗ (baseChangeEquiv c K).toLinearMap)

/-- The value of `InvariantLieForm.rootForm` on a multiple of the root vector of `i`. -/
theorem InvariantLieForm.rootForm_single (B : InvariantLieForm K P) (f : ι →₀ K) (i : ι) (a : K) :
    B.rootForm f (Finsupp.single i a) = B.rootValue i * f (P.reflectionPerm i i) * a := by
  classical
  have := Fintype.ofFinite ι
  have h (j : ι) : P.reflectionPerm j j = i ↔ j = P.reflectionPerm i i := by
    constructor <;> rintro rfl <;> simp
  simp only [rootForm, Finsupp.linearCombination_apply, Finsupp.sum_fintype, zero_smul, implies_true,
    LinearMap.sum_apply, LinearMap.smul_apply, FunLike.evalLinearMap_apply, Finsupp.single_apply, h, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, B.rootValue_reflectionPerm]
  ring

/-- The value of the form on an element `h` of `t` depends only on the component in `t` of the other argument. -/
theorem InvariantLieForm.toBilinForm_cartan (B : InvariantLieForm K P) (x : K ⊗[ℤ] ChevalleyLieAlgebra c)
    (h : K ⊗[ℤ] Y) : B.toBilinForm c x ((ChevalleyLieAlgebra.cartan c).baseChange K h) =
      B.torusForm (baseChangeEquiv c K x).1 h := by
  simp [toBilinForm]

/-- The value of the form on a multiple of the root vector of `i` depends only on the coordinate at `-i` of the other
argument. -/
theorem InvariantLieForm.toBilinForm_root (B : InvariantLieForm K P) (x : K ⊗[ℤ] ChevalleyLieAlgebra c)
    (a : K) (i : ι) : B.toBilinForm c x (a ⊗ₜ ChevalleyLieAlgebra.root c i) =
      B.rootValue i * (baseChangeEquiv c K x).2 (P.reflectionPerm i i) * a := by
  simp [toBilinForm, B.rootForm_single]

/-- Induction on the elements of the Lie algebra whose coordinates at the roots outside a set `S` are zero. -/
private theorem levi_induction {S : Set ι} {p : K ⊗[ℤ] ChevalleyLieAlgebra c → Prop}
    (hc : ∀ h, p ((ChevalleyLieAlgebra.cartan c).baseChange K h))
    (hr : ∀ a, ∀ i ∈ S, p (a ⊗ₜ ChevalleyLieAlgebra.root c i)) (hadd : ∀ x y, p x → p y → p (x + y))
    {x : K ⊗[ℤ] ChevalleyLieAlgebra c} (hx : ∀ i ∉ S, (baseChangeEquiv c K x).2 i = 0) : p x := by
  have h0 : p 0 := by simpa using hc 0
  rw [← (baseChangeEquiv c K).symm_apply_apply x, ← Prod.mk.eta (p := baseChangeEquiv c K x),
    ChevalleyLieAlgebra.baseChangeEquiv_symm_apply]
  exact hadd _ _ (hc _) (Finset.sum_induction _ p hadd h0 fun i hi ↦
    hr _ i (by_contra fun h ↦ Finsupp.mem_support_iff.1 hi (hx i h)))

/-- Induction on the elements of the Lie algebra, for a property of elements of `t` and of multiples of root vectors. -/
private theorem chevalley_induction {p : K ⊗[ℤ] ChevalleyLieAlgebra c → Prop}
    (hc : ∀ h, p ((ChevalleyLieAlgebra.cartan c).baseChange K h)) (hr : ∀ a i, p (a ⊗ₜ ChevalleyLieAlgebra.root c i))
    (hadd : ∀ x y, p x → p y → p (x + y)) (x : K ⊗[ℤ] ChevalleyLieAlgebra c) : p x :=
  levi_induction c (S := Set.univ) hc (fun a i _ ↦ hr a i) hadd (by simp)

/-- The bilinear form on the Lie algebra is symmetric. -/
theorem InvariantLieForm.toBilinForm_isSymm (B : InvariantLieForm K P) : (B.toBilinForm c).IsSymm := by
  classical
  refine ⟨fun x y ↦ ?_⟩
  induction x using chevalley_induction with
  | hc h =>
    induction y using chevalley_induction with
    | hc h' => simp [toBilinForm_cartan, B.isSymm.eq h h']
    | hr b j => simp [toBilinForm_cartan, toBilinForm_root]
    | hadd y z hy hz => simp [hy, hz]
  | hr a i =>
    induction y using chevalley_induction with
    | hc h' => simp [toBilinForm_cartan, toBilinForm_root]
    | hr b j =>
      rcases eq_or_ne j (P.reflectionPerm i i) with rfl | h
      · simp [toBilinForm_root, B.rootValue_reflectionPerm, mul_assoc, mul_comm a b]
      · have h' : i ≠ P.reflectionPerm j j := by rintro rfl; simp at h
        simp [toBilinForm_root, h.symm, h'.symm]
    | hadd y z hy hz => simp [hy, hz]
  | hadd x z hx hz => simp [hx, hz]

omit [Finite ι] in
/-- The form on a multiple of a coroot. -/
private theorem torusForm_tmul_coroot (B : InvariantLieForm K P) (a : K) (i : ι) (h : K ⊗[ℤ] Y) :
    B.torusForm (a ⊗ₜ P.coroot i) h = B.rootValue i * ((P.root' i).baseChange K h * a) := by
  rw [B.isSymm.eq, ← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, B.torusForm_coroot, smul_eq_mul]
  ring

/-- The bracket of a root vector with an element of the torus part. -/
private theorem tmul_root_lie_cartan (a : K) (i : ι) (h : K ⊗[ℤ] Y) :
    ⁅a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, (ChevalleyLieAlgebra.cartan c).baseChange K h⁆ =
      -(((P.root' i).baseChange K h * a) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) := by
  rw [← lie_skew, ChevalleyLieAlgebra.baseChange_cartan_lie_root]

/-- The bilinear form on the Lie algebra is invariant for the bracket. For three root vectors this is
`InvariantLieForm.structConst_mul_rootValue`, and for two opposite root vectors and an element of `t` it is the equation
`b(h, α^∨) = c_α α(h)`. -/
theorem InvariantLieForm.toBilinForm_lieInvariant (B : InvariantLieForm K P) :
    (B.toBilinForm c).lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c) := by
  classical
  intro x y z
  rw [(B.toBilinForm_isSymm c).eq y]
  induction x using chevalley_induction with
  | hadd x x' hx hx' => simp only [map_add, add_lie, LinearMap.add_apply, hx, hx', neg_add]
  | hc h =>
    induction y using chevalley_induction with
    | hadd y y' hy hy' => simp only [map_add, lie_add, LinearMap.add_apply, hy, hy', neg_add]
    | hc h' =>
      induction z using chevalley_induction with
      | hadd z z' hz hz' => simp only [map_add, lie_add, LinearMap.add_apply, hz, hz', neg_add]
      | hc h'' => simp
      | hr d k => simp [toBilinForm_cartan]
    | hr b j =>
      induction z using chevalley_induction with
      | hadd z z' hz hz' => simp only [map_add, lie_add, LinearMap.add_apply, hz, hz', neg_add]
      | hc h'' => simp [toBilinForm_cartan]
      | hr d k =>
        rcases eq_or_ne j (P.reflectionPerm k k) with rfl | h
        · simp [toBilinForm_root, B.rootValue_reflectionPerm]
          ring
        · have h' : k ≠ P.reflectionPerm j j := by rintro rfl; simp at h
          simp [toBilinForm_root, h.symm, h'.symm]
  | hr a i =>
    induction y using chevalley_induction with
    | hadd y y' hy hy' => simp only [map_add, lie_add, LinearMap.add_apply, hy, hy', neg_add]
    | hc h' =>
      induction z using chevalley_induction with
      | hadd z z' hz hz' => simp only [map_add, lie_add, LinearMap.add_apply, hz, hz', neg_add]
      | hc h'' => simp [toBilinForm_cartan, tmul_root_lie_cartan]
      | hr d k =>
        have hik : P.root i + P.root k = 0 ↔ i = P.reflectionPerm k k := by
          rw [add_eq_zero_iff_eq_neg, P.root_eq_neg_iff]
        rcases eq_or_ne i (P.reflectionPerm k k) with rfl | h
        · simp [toBilinForm_root, toBilinForm_cartan, tmul_root_lie_cartan, torusForm_tmul_coroot,
            TensorProduct.tmul_neg]
          ring
        · simp [toBilinForm_root, toBilinForm_cartan, tmul_root_lie_cartan, hik, h, h.symm]
    | hr b j =>
      induction z using chevalley_induction with
      | hadd z z' hz hz' => simp only [map_add, lie_add, LinearMap.add_apply, hz, hz', neg_add]
      | hc h'' =>
        have hij : P.root i + P.root j = 0 ↔ i = P.reflectionPerm j j := by
          rw [add_eq_zero_iff_eq_neg, P.root_eq_neg_iff]
        rcases eq_or_ne i (P.reflectionPerm j j) with rfl | h
        · simp [toBilinForm_root, toBilinForm_cartan, tmul_root_lie_cartan, torusForm_tmul_coroot,
            TensorProduct.tmul_neg]
          ring
        · simp [toBilinForm_root, toBilinForm_cartan, tmul_root_lie_cartan, hij, h, h.symm]
      | hr d k =>
        have hk : -P.root k = P.root i + P.root j ↔ P.root i + P.root j + P.root k = 0 := by
          rw [add_eq_zero_iff_eq_neg, eq_comm]
        have hj : -P.root j = P.root i + P.root k ↔ P.root i + P.root j + P.root k = 0 := by
          rw [add_right_comm, add_eq_zero_iff_eq_neg, eq_comm]
        by_cases h : P.root i + P.root j + P.root k = 0
        · have := B.structConst_mul_rootValue c h
          simp [toBilinForm_root, hj, hk, h, c.structConst_swap k i]
          linear_combination a * b * d * this
        · simp [toBilinForm_root, hj, hk, h]

/-- The bilinear form on the Lie algebra is nondegenerate if and only if it is nondegenerate on `t` and its value on
every pair of opposite root vectors is not zero. -/
theorem InvariantLieForm.toBilinForm_nondegenerate_iff (B : InvariantLieForm K P) :
    (B.toBilinForm c).Nondegenerate ↔ B.Nondegenerate := by
  rw [InvariantLieForm.Nondegenerate, LinearMap.BilinForm.Nondegenerate, LinearMap.BilinForm.Nondegenerate,
    (B.toBilinForm_isSymm c).isRefl.nondegenerate_iff_separatingRight,
    B.isSymm.isRefl.nondegenerate_iff_separatingRight]
  refine ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun i hi ↦ ?_⟩, fun h x hx ↦ ?_⟩
  · have := h ((ChevalleyLieAlgebra.cartan c).baseChange K y) fun x ↦ by rw [toBilinForm_cartan, hy]
    simpa using congrArg (fun z ↦ (baseChangeEquiv c K z).1) this
  · have := h (1 ⊗ₜ ChevalleyLieAlgebra.root c i) fun x ↦ by rw [toBilinForm_root, hi, zero_mul, zero_mul]
    simpa using congrArg (fun z ↦ (baseChangeEquiv c K z).2 i) this
  · refine (baseChangeEquiv c K).injective ?_
    rw [map_zero]
    refine Prod.ext (h.1 _ fun y ↦ ?_) (Finsupp.ext fun i ↦ ?_)
    · have := hx ((ChevalleyLieAlgebra.cartan c).baseChange K y)
      rwa [(B.toBilinForm_isSymm c).eq, toBilinForm_cartan, B.isSymm.eq] at this
    · have := hx (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i))
      rw [(B.toBilinForm_isSymm c).eq, toBilinForm_root] at this
      simpa [h.2] using this

/-! ### Invariance under the torus and the root groups -/

/-- **Invariance under the torus.** A point of the maximal torus is a homomorphism `τ` from the character lattice `X` to
`Kˣ`. It acts on the Lie algebra by the linear map `f` that is the identity on `t` and multiplies `e_i` by `τ(α_i)`. The
bilinear form that belongs to `B` is invariant under this map. -/
theorem InvariantLieForm.toBilinForm_isOrthogonal_torus (B : InvariantLieForm K P) (τ : Multiplicative X →* Kˣ)
    {f : End K (K ⊗[ℤ] ChevalleyLieAlgebra c)}
    (hf : ∀ y, f (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) = 1 ⊗ₜ ChevalleyLieAlgebra.cartan c y)
    (hf' : ∀ i, f (1 ⊗ₜ ChevalleyLieAlgebra.root c i) =
      (τ (.ofAdd (P.root i)) : K) • (1 ⊗ₜ ChevalleyLieAlgebra.root c i)) :
    (B.toBilinForm c).IsOrthogonal f := by
  classical
  have h : (B.toBilinForm c).compl₁₂ f f = B.toBilinForm c := by
    refine ChevalleyLieAlgebra.baseChange_linearMap_ext c
      (fun y ↦ ChevalleyLieAlgebra.baseChange_linearMap_ext c (fun z ↦ ?_) fun j ↦ ?_)
      fun i ↦ ChevalleyLieAlgebra.baseChange_linearMap_ext c (fun z ↦ ?_) fun j ↦ ?_ <;>
      simp only [LinearMap.compl₁₂_apply, hf, hf', map_smul, LinearMap.smul_apply, toBilinForm_root, smul_eq_mul]
    · simp
    · rw [← LinearMap.baseChange_tmul, toBilinForm_cartan]
      simp
    · rcases eq_or_ne i (P.reflectionPerm j j) with rfl | hij
      · simp
      · simp [hij]
  exact fun x y ↦ LinearMap.congr_fun₂ h x y

/-- If the characteristic is not two and `f` is skew-adjoint for `Φ` with `f ^ 4 = 0`, then `exp f` preserves `Φ`. -/
private theorem isOrthogonal_exp {V : Type*} [AddCommGroup V] [Module K V] {Φ : LinearMap.BilinForm K V} {f : End K V}
    (hf : Φ.IsSkewAdjoint f) (h4 : f ^ 4 = 0) (h2 : (2 : K) ≠ 0) :
    Φ.IsOrthogonal (∑ n ∈ Finset.range 4, (n ! : K)⁻¹ • f ^ n : End K V) := by
  intro x y
  have hf (x y : V) : Φ (f x) y = -Φ x (f y) := by simpa using hf x y
  have h4 : f (f (f (f y))) = 0 := by simpa [pow_succ] using LinearMap.congr_fun h4 y
  -- in the product of `exp (-f)` and `exp f`, the terms of degree one and three cancel in every characteristic
  simp [Finset.sum_range_succ, pow_succ, Nat.factorial, hf, h4]
  linear_combination Φ x (f (f y)) * mul_inv_cancel₀ h2

/-- The operator `(ad e_i) ^ n` raises the eigenvalues of the coroot of `i` by `2 n`. -/
private theorem coroot_lie_ad_root_pow (i : ι) {m : ℤ} {x : ChevalleyLieAlgebra c}
    (hx : ⁅ChevalleyLieAlgebra.cartan c (P.coroot i), x⁆ = m • x) (n : ℕ) :
    ⁅ChevalleyLieAlgebra.cartan c (P.coroot i),
        (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (ChevalleyLieAlgebra.root c i) ^ n) x⁆ =
      (m + 2 * n) • (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (ChevalleyLieAlgebra.root c i) ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, leibniz_lie, ih, ChevalleyLieAlgebra.cartan_lie_root,
      P.root_coroot_eq_pairing, P.pairing_same, smul_lie, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- The eigenvalues of a coroot on the Lie algebra over `ℤ` are zero and Cartan integers, so they are at most three. -/
private theorem eq_zero_of_coroot_lie {i : ι} {m : ℤ} (hm : 3 < m) {x : ChevalleyLieAlgebra c}
    (hx : ⁅ChevalleyLieAlgebra.cartan c (P.coroot i), x⁆ = m • x) : x = 0 := by
  have := c.isReduced
  have : IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have h2 : (ChevalleyLieAlgebra.equivProd c x).2 = 0 := by
    ext k
    have h := congrArg (fun z ↦ (ChevalleyLieAlgebra.equivProd c z).2 k) hx
    have hk := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed k i
    simp only [RootPairing.pairingIn_eq_pairing, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hk
    simp only [ChevalleyLieAlgebra.equivProd_cartan_lie_snd, P.root_coroot_eq_pairing, map_smul, Prod.smul_snd,
      smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 (show (P.pairing k i - m) * _ = 0 by rw [sub_mul, h, sub_self])).resolve_left (by omega)
  have h1 : x = ChevalleyLieAlgebra.cartan c (ChevalleyLieAlgebra.equivProd c x).1 :=
    (ChevalleyLieAlgebra.equivProd c).injective (Prod.ext (by simp) (by simp [h2]))
  rw [h1, ChevalleyLieAlgebra.cartan_lie_cartan, ← map_smul, eq_comm,
    map_eq_zero_iff _ (ChevalleyLieAlgebra.cartan_injective c), smul_eq_zero] at hx
  rw [h1, hx.resolve_left (by omega), map_zero]

/-- The operator `(ad e_i) ^ n` on the Lie algebra over `ℤ` is zero if `⟨α_j, α_i^∨⟩ + 2 n > 3` for all roots `α_j`. So
`(ad e_i) ^ 4` is always zero, because the Cartan integers are at least `-3`. And `(ad e_i) ^ 3` is zero if no Cartan
integer `⟨α_j, α_i^∨⟩` is `-3`, for example if there is no component of type `G₂`. -/
theorem ad_root_pow_eq_zero {i : ι} {n : ℕ} (hn : ∀ j, 3 < P.pairing j i + 2 * n) :
    LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (ChevalleyLieAlgebra.root c i) ^ n = 0 := by
  refine ChevalleyLieAlgebra.linearMap_ext (fun y ↦ ?_) fun j ↦ ?_
  · have h := hn (P.reflectionPerm i i)
    rw [P.pairing_reflectionPerm_self_left, P.pairing_same] at h
    exact eq_zero_of_coroot_lie c (m := 0 + 2 * n) (by omega) (coroot_lie_ad_root_pow c i (by simp) n)
  · exact eq_zero_of_coroot_lie c (hn j) (coroot_lie_ad_root_pow c i (by simp [P.root_coroot_eq_pairing]) n)

/-- **Invariance under the root groups.** If the characteristic of `K` is not two, then a bilinear form on the Lie
algebra that is invariant for the bracket is also invariant under the map `∑ s ^ n (ad e_i) ^ n / n!`, for every root
vector `e_i` and every `s` in `K`. The sum ends with `n = 3`, because `(ad e_i) ^ 4 = 0` (`ad_root_pow_eq_zero`).

If the order of the Weyl group is not zero in `K`, this map is the action of the element with parameter `s` of the root
group of `i`; see the module docstring. In characteristic three, the term for `n = 3` is zero by Lean's convention for
the inverse of zero. This agrees with the action of the group if there is no component of type `G₂`. -/
theorem isOrthogonal_exp_ad_root (h2 : (2 : K) ≠ 0) {Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c)}
    (hΦ : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c)) (i : ι) (s : K) :
    Φ.IsOrthogonal (∑ n ∈ Finset.range 4, (n ! : K)⁻¹ •
      LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ ChevalleyLieAlgebra.root c i) ^ n :
        End K (K ⊗[ℤ] ChevalleyLieAlgebra c)) := by
  refine isOrthogonal_exp (fun x y ↦ (hΦ _ x y).trans (map_neg (Φ x) _).symm) ?_ h2
  -- the operator comes from the Lie algebra over `ℤ`
  have hs : LieAlgebra.ad K (K ⊗[ℤ] ChevalleyLieAlgebra c) (s ⊗ₜ ChevalleyLieAlgebra.root c i) =
      s • (LieAlgebra.ad ℤ (ChevalleyLieAlgebra c) (ChevalleyLieAlgebra.root c i)).baseChange K := by
    refine .trans ?_ (congrArg (s • ·) (LieModule.toEnd_baseChange ℤ K _ _ _))
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have := c.isReduced
  rw [hs, smul_pow, ← LinearMap.baseChange_pow, ad_root_pow_eq_zero c fun j ↦ ?_, LinearMap.baseChange_zero, smul_zero]
  have hj := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed j i
  simp only [RootPairing.pairingIn_eq_pairing, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hj
  omega

/-! ### Levi subalgebras and their centres -/

variable (K) in
/-- The Lie algebra of the standard Levi subgroup with the set `J` of simple roots: the sum of `t` and of the lines of
the root vectors for the roots in the span of `J` (`TauCeti.leviRoots`). -/
def leviSubalgebra (b : P.Base) (J : Set b.support) : LieSubalgebra K (K ⊗[ℤ] ChevalleyLieAlgebra c) where
  carrier := {x | ∀ i ∉ TauCeti.leviRoots P b J, (baseChangeEquiv c K x).2 i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := by simp
  smul_mem' a x hx i hi := by simp [hx i hi]
  lie_mem' {x y} hx hy := by
    classical
    refine levi_induction c (p := fun x ↦ ∀ i ∉ TauCeti.leviRoots P b J, (baseChangeEquiv c K ⁅x, y⁆).2 i = 0)
      (fun h i hi ↦ ?_) (fun a j hj i hi ↦ ?_) (fun x x' hx hx' i hi ↦ by simp [hx i hi, hx' i hi]) hx
    · refine levi_induction c
        (p := fun y ↦ (baseChangeEquiv c K ⁅(ChevalleyLieAlgebra.cartan c).baseChange K h, y⁆).2 i = 0)
        (fun h' ↦ by simp) (fun a j hj ↦ ?_) (fun y y' hy hy' ↦ ?_) hy
      · have : j ≠ i := by rintro rfl; exact hi hj
        simp [this]
      · rw [LieRing.lie_add, map_add, Prod.snd_add, add_apply, hy, hy', add_zero]
    · refine levi_induction c (p := fun y ↦ (baseChangeEquiv c K ⁅a ⊗ₜ ChevalleyLieAlgebra.root c j, y⁆).2 i = 0)
        (fun h' ↦ ?_) (fun a' k hk ↦ ?_) (fun y y' hy hy' ↦ ?_) hy
      · have : j ≠ i := by rintro rfl; exact hi hj
        simp [tmul_root_lie_cartan, this]
      · have : P.root i ≠ P.root j + P.root k := fun h ↦ hi (TauCeti.mem_leviRoots.2 (by
          rw [h]; exact add_mem (TauCeti.mem_leviRoots.1 hj) (TauCeti.mem_leviRoots.1 hk)))
        simp [this]
      · rw [LieRing.lie_add, map_add, Prod.snd_add, add_apply, hy, hy', add_zero]

/-- An element lies in the Levi subalgebra if and only if its coordinates at the roots outside the span of `J` are
zero. -/
theorem mem_leviSubalgebra (b : P.Base) (J : Set b.support) {x : K ⊗[ℤ] ChevalleyLieAlgebra c} :
    x ∈ leviSubalgebra K c b J ↔ ∀ i ∉ TauCeti.leviRoots P b J, (baseChangeEquiv c K x).2 i = 0 :=
  Iff.rfl

/-- The component in `t` of the bracket of `x` with `e_{-i}` is the coordinate of `x` at `i` times the coroot. -/
private theorem baseChangeEquiv_lie_root_reflectionPerm_fst (x : K ⊗[ℤ] ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c K ⁅x, (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c (P.reflectionPerm i i)⁆).1 =
      (baseChangeEquiv c K x).2 i ⊗ₜ[ℤ] P.coroot i := by
  classical
  induction x using chevalley_induction with
  | hc h => simp
  | hr a j =>
    rcases eq_or_ne j i with rfl | h
    · simp
    · have : P.root j + -P.root i ≠ 0 := by simpa [← sub_eq_add_neg, sub_eq_zero] using h
      simp [h, this]
  | hadd x y hx hy => simp [hx, hy, TensorProduct.add_tmul]

omit [Finite ι] in
/-- The roots of the Levi subalgebra vanish on `z_J`. -/
private theorem baseChange_root'_eq_zero {b : P.Base} {J : Set b.support} {h : K ⊗[ℤ] Y}
    (hh : h ∈ leviCenter K P (Subtype.val '' J)) {i : ι} (hi : i ∈ TauCeti.leviRoots P b J) :
    (P.root' i).baseChange K h = 0 := by
  have key (x : X) (hx : x ∈ Submodule.span ℤ (P.root '' (Subtype.val '' J))) :
      Module.Dual.baseChange K (P.toLinearMap x) h = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact mem_leviCenter.1 hh j hj
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul n x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]
  exact key _ (TauCeti.mem_leviRoots.1 hi)

/-- **The centre of a Levi subalgebra.** In every characteristic, the centre of the Lie algebra of the Levi subgroup
with the set `J` of simple roots is the subspace `z_J` of `t` on which the roots in `J` vanish. There are no other
central elements, because a root and its coroot are not both zero over `K`: they are not both divisible by two, since
their pairing is two. -/
theorem mem_center_leviSubalgebra_iff (b : P.Base) (J : Set b.support) {x : leviSubalgebra K c b J} :
    x ∈ LieAlgebra.center K (leviSubalgebra K c b J) ↔
      ∃ h ∈ leviCenter K P (Subtype.val '' J), (ChevalleyLieAlgebra.cartan c).baseChange K h = x := by
  classical
  constructor
  · intro hx
    -- `x` commutes with the torus part and with the root vectors of the Levi subalgebra
    have hlie (y) (hy : y ∈ leviSubalgebra K c b J) : ⁅y, (x : K ⊗[ℤ] ChevalleyLieAlgebra c)⁆ = 0 :=
      congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ _).1 hx ⟨y, hy⟩)
    have hcartan (y : Y) : (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y ∈ leviSubalgebra K c b J := fun i _ ↦ by simp
    have hroot {i : ι} (hi : i ∈ TauCeti.leviRoots P b J) :
        (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i ∈ leviSubalgebra K c b J := fun j hj ↦ by
      have : i ≠ j := by rintro rfl; exact hj hi
      simp [this]
    have hneg {i : ι} (hi : i ∈ TauCeti.leviRoots P b J) : P.reflectionPerm i i ∈ TauCeti.leviRoots P b J := by
      rw [TauCeti.mem_leviRoots] at hi ⊢
      simpa using neg_mem hi
    have h2 : (baseChangeEquiv c K (x : K ⊗[ℤ] ChevalleyLieAlgebra c)).2 = 0 := by
      ext i
      by_cases hi : i ∈ TauCeti.leviRoots P b J
      · refine P.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero i (fun y ↦ ?_) fun z ↦ ?_
        · rw [zsmul_eq_mul, ← ChevalleyLieAlgebra.baseChangeEquiv_tmul_cartan_lie_snd_apply, hlie _ (hcartan y),
            map_zero, Prod.snd_zero, zero_apply]
        · have h := baseChangeEquiv_lie_root_reflectionPerm_fst c (x : K ⊗[ℤ] ChevalleyLieAlgebra c) i
          rw [← lie_skew, hlie _ (hroot (hneg hi)), neg_zero, map_zero, Prod.fst_zero] at h
          simpa [RootPairing.coroot'] using congrArg (Module.Dual.baseChange K (P.toLinearMap z)) h.symm
      · exact x.2 i hi
    have h1 : (ChevalleyLieAlgebra.cartan c).baseChange K (baseChangeEquiv c K (x : K ⊗[ℤ] ChevalleyLieAlgebra c)).1 =
        x := (baseChangeEquiv c K).injective (by
      rw [ChevalleyLieAlgebra.baseChangeEquiv_cartan]; exact Prod.ext rfl h2.symm)
    refine ⟨_, mem_leviCenter.2 ?_, h1⟩
    rintro _ ⟨j, hj, rfl⟩
    have := hlie _ (hroot (TauCeti.coe_mem_leviRoots hj))
    rw [← h1, tmul_root_lie_cartan] at this
    simpa using congrArg (fun z ↦ (baseChangeEquiv c K z).2 j) this
  · rintro ⟨h, hh, hx⟩
    refine (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun y ↦ Subtype.ext ?_
    change ⁅(y : K ⊗[ℤ] ChevalleyLieAlgebra c), (x : K ⊗[ℤ] ChevalleyLieAlgebra c)⁆ = 0
    rw [← hx]
    refine levi_induction c (p := fun y ↦ ⁅y, (ChevalleyLieAlgebra.cartan c).baseChange K h⁆ = 0) (fun h' ↦ by simp)
      (fun a i hi ↦ ?_) (fun y y' hy hy' ↦ ?_) y.2
    · rw [tmul_root_lie_cartan, baseChange_root'_eq_zero hh hi, zero_mul, TensorProduct.zero_tmul, neg_zero]
    · rw [LieRing.add_lie, hy, hy', add_zero]

variable {c} in
/-- The restriction of a bilinear form on the Lie algebra to the Lie algebra `t = K ⊗ Y` of the torus. -/
noncomputable def restrictTorus (Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c)) :
    LinearMap.BilinForm K (K ⊗[ℤ] Y) :=
  Φ.comp ((ChevalleyLieAlgebra.cartan c).baseChange K) ((ChevalleyLieAlgebra.cartan c).baseChange K)

variable {c} in
/-- The restriction to `t` in terms of the inclusion of `t`. -/
@[simp]
theorem restrictTorus_apply (Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c)) (h h' : K ⊗[ℤ] Y) :
    restrictTorus Φ h h' =
      Φ ((ChevalleyLieAlgebra.cartan c).baseChange K h) ((ChevalleyLieAlgebra.cartan c).baseChange K h') :=
  rfl

/-- A bilinear form on the Lie algebra is nondegenerate on the centre of a Levi subalgebra if and only if its
restriction to `t` is nondegenerate on `z_J`. -/
theorem nondegenerate_restrict_center_leviSubalgebra_iff (b : P.Base) (J : Set b.support)
    (Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c)) :
    ((Φ.restrict (leviSubalgebra K c b J).toSubmodule).restrict
        (LieAlgebra.center K (leviSubalgebra K c b J)).toSubmodule).Nondegenerate ↔
      ((restrictTorus Φ).restrict (leviCenter K P (Subtype.val '' J))).Nondegenerate := by
  have hmem (h : K ⊗[ℤ] Y) : (ChevalleyLieAlgebra.cartan c).baseChange K h ∈ leviSubalgebra K c b J := fun i _ ↦ by simp
  let f : leviCenter K P (Subtype.val '' J) →ₗ[K] (LieAlgebra.center K (leviSubalgebra K c b J)).toSubmodule :=
    ((((ChevalleyLieAlgebra.cartan c).baseChange K).codRestrict (leviSubalgebra K c b J).toSubmodule hmem).domRestrict
      (leviCenter K P (Subtype.val '' J))).codRestrict _ fun h ↦
        (mem_center_leviSubalgebra_iff c b J).2 ⟨h, h.2, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun h h' hh ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · have := congrArg (fun z ↦ (baseChangeEquiv c K z.1.1).1) hh
      simpa [f] using this
    · obtain ⟨h, hh, hx⟩ := (mem_center_leviSubalgebra_iff c b J).1 x.2
      exact ⟨⟨h, hh⟩, Subtype.ext (Subtype.ext hx)⟩
  rw [← LinearMap.BilinForm.nondegenerate_congr_iff (LinearEquiv.ofBijective f hf).symm]
  exact iff_of_eq (congrArg _ (LinearMap.ext₂ fun x y ↦ rfl))

/-! ### From a form on the Lie algebra to the root datum -/

variable {c} {Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c)}

/-- The equation `b(h, α^∨) = c_α α(h)` for a form on the Lie algebra that is invariant for the bracket. -/
private theorem restrictTorus_coroot (hi : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c)) (h : K ⊗[ℤ] Y) (i : ι) :
    restrictTorus Φ h (1 ⊗ₜ P.coroot i) =
      Φ (1 ⊗ₜ ChevalleyLieAlgebra.root c i) (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i)) *
        (P.root' i).baseChange K h := by
  have := hi (1 ⊗ₜ ChevalleyLieAlgebra.root c i) ((ChevalleyLieAlgebra.cartan c).baseChange K h)
    (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i))
  rw [tmul_root_lie_cartan, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply, neg_inj] at this
  rw [mul_comm, ← smul_eq_mul, this]
  simp

/-- If the root `i` does not vanish on `t`, then `t` is orthogonal to the root vector of `i`. -/
private theorem apply_cartan_root (hi : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c)) (h : K ⊗[ℤ] Y) {i : ι}
    (h0 : (P.root' i).baseChange K ≠ 0) :
    Φ ((ChevalleyLieAlgebra.cartan c).baseChange K h) (1 ⊗ₜ ChevalleyLieAlgebra.root c i) = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h0
  have := hi ((ChevalleyLieAlgebra.cartan c).baseChange K y) ((ChevalleyLieAlgebra.cartan c).baseChange K h)
    (1 ⊗ₜ ChevalleyLieAlgebra.root c i)
  rw [ChevalleyLieAlgebra.baseChange_cartan_lie_cartan, ChevalleyLieAlgebra.baseChange_cartan_lie_root, map_zero,
    LinearMap.zero_apply, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, eq_comm, neg_eq_zero,
    smul_eq_zero] at this
  exact this.resolve_left hy

/-- If no root vanishes on `t`, two root vectors that do not belong to opposite roots are orthogonal. -/
private theorem apply_root_root (hi : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c))
    (h0 : ∀ i, (P.root' i).baseChange K ≠ 0) {i j : ι} (hij : i ≠ P.reflectionPerm j j) :
    Φ (1 ⊗ₜ ChevalleyLieAlgebra.root c i) (1 ⊗ₜ ChevalleyLieAlgebra.root c j) = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (h0 i)
  have := hi (1 ⊗ₜ ChevalleyLieAlgebra.root c i) ((ChevalleyLieAlgebra.cartan c).baseChange K y)
    (1 ⊗ₜ ChevalleyLieAlgebra.root c j)
  rw [tmul_root_lie_cartan, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply, neg_inj] at this
  -- the bracket of the root vectors is zero or a multiple of a root vector, so it is orthogonal to the torus part
  have h1 : Φ ((ChevalleyLieAlgebra.cartan c).baseChange K y)
      ⁅(1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i, (1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c j⁆ = 0 := by
    have hne : P.root i + P.root j ≠ 0 := by rwa [ne_eq, add_eq_zero_iff_eq_neg, P.root_eq_neg_iff]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, ChevalleyLieAlgebra.root_lie_root, mul_one]
    by_cases hmem : P.root i + P.root j ∈ Set.range P.root
    · obtain ⟨k, hk⟩ := hmem
      rw [ChevalleyLieAlgebra.rootBracket_of_root_eq_add c hk, TensorProduct.tmul_smul, map_zsmul,
        apply_cartan_root hi y (h0 k), smul_zero]
    · rw [ChevalleyLieAlgebra.rootBracket_of_notMem_of_add_ne_zero c hmem hne, TensorProduct.tmul_zero, map_zero]
  rw [h1, smul_eq_zero] at this
  exact this.resolve_left hy

/-- The invariant form in terms of the root datum that belongs to a symmetric bilinear form `Φ` on the Lie algebra, if
`Φ` is invariant for the bracket and its restriction to `t` is nondegenerate. It consists of this restriction and of
the values `Φ(e_i, e_{-i})`. -/
@[simps! torusForm rootValue]
noncomputable def InvariantLieForm.ofBilinForm (Φ : LinearMap.BilinForm K (K ⊗[ℤ] ChevalleyLieAlgebra c))
    (hs : Φ.IsSymm) (hi : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c)) (hn : (restrictTorus Φ).Nondegenerate) :
    InvariantLieForm K P :=
  .ofNondegenerate (restrictTorus Φ) ⟨fun _ _ ↦ hs.eq _ _⟩ hn
    (fun i ↦ Φ (1 ⊗ₜ ChevalleyLieAlgebra.root c i) (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm i i)))
    (by exact restrictTorus_coroot hi)

/-- A symmetric form on the Lie algebra that is invariant for the bracket and nondegenerate on `t` is the form that
belongs to its data in terms of the root datum. -/
theorem InvariantLieForm.toBilinForm_ofBilinForm (hs : Φ.IsSymm)
    (hi : Φ.lieInvariant (K ⊗[ℤ] ChevalleyLieAlgebra c)) (hn : (restrictTorus Φ).Nondegenerate) :
    (ofBilinForm Φ hs hi hn).toBilinForm c = Φ := by
  have h0 := baseChange_root'_ne_zero hn (restrictTorus_coroot hi)
  -- scalars can be taken out of the root vectors
  have hsmul (a : K) (i : ι) : a ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i = a • (1 ⊗ₜ ChevalleyLieAlgebra.root c i) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsymm (x y) : Φ x y = Φ y x := hs.eq x y
  refine LinearMap.ext₂ fun x y ↦ ?_
  induction y using chevalley_induction with
  | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
  | hc h =>
    rw [toBilinForm_cartan, ofBilinForm_torusForm, restrictTorus_apply]
    induction x using chevalley_induction with
    | hadd x x' hx hx' => simp [← hx, ← hx']
    | hc h' => simp
    | hr a i =>
      rw [hsmul, map_smul Φ, LinearMap.smul_apply, hsymm (1 ⊗ₜ ChevalleyLieAlgebra.root c i),
        apply_cartan_root hi h (h0 i)]
      simp
  | hr b j =>
    rw [toBilinForm_root, ofBilinForm_rootValue, hsmul b j, map_smul]
    induction x using chevalley_induction with
    | hadd x x' hx hx' => rw [map_add Φ, LinearMap.add_apply, smul_add, ← hx, ← hx']; simp; ring
    | hc h' => rw [apply_cartan_root hi h' (h0 j)]; simp
    | hr a i =>
      rw [hsmul a i, map_smul Φ, LinearMap.smul_apply]
      rcases eq_or_ne i (P.reflectionPerm j j) with rfl | h
      · simp [hsymm (1 ⊗ₜ ChevalleyLieAlgebra.root c j)]
        ring
      · rw [apply_root_root hi h0 h]
        simp [h]

variable (c) in
/-- The restriction to `t` of the bilinear form that belongs to `B` is the form `b` of `B`. -/
@[simp]
theorem InvariantLieForm.restrictTorus_toBilinForm (B : InvariantLieForm K P) :
    restrictTorus (B.toBilinForm c) = B.torusForm := by
  refine LinearMap.ext₂ fun h h' ↦ ?_
  rw [restrictTorus_apply, toBilinForm_cartan, ChevalleyLieAlgebra.baseChangeEquiv_cartan]

variable (c) in
/-- An invariant form `B` in terms of the root datum can be recovered from the bilinear form on the Lie algebra that
belongs to it. -/
theorem InvariantLieForm.ofBilinForm_toBilinForm (B : InvariantLieForm K P)
    (hn : (restrictTorus (B.toBilinForm c)).Nondegenerate) :
    ofBilinForm (B.toBilinForm c) (B.toBilinForm_isSymm c) (B.toBilinForm_lieInvariant c) hn = B := by
  classical
  ext i
  · simp
  · simp [toBilinForm_root, B.rootValue_reflectionPerm]

end Functoriality
