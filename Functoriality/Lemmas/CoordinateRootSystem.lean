/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Chain
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import Mathlib.Algebra.Order.Monoid.Submonoid
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic

/-!
# Root systems in simple root coordinates

For computations with the exceptional types, a root is a vector of integers, its coordinates with respect to the simple
roots. A `Functoriality.CoordinateRootSystem n` is a root system of rank `n` in this form: the Cartan matrix
`cartan i j = ⟨αᵢ, αⱼ^∨⟩`, the predicate `IsRoot` on `Fin n → ℤ`, and for each root the coordinates of its coroot with
respect to the simple coroots. The axioms are finite checks or follow from the integral quadratic form.

* `CoordinateRootSystem.Root`: the type of roots.
* `CoordinateRootSystem.rootPairing`: the root pairing over `ℤ` in the **simply connected** form: the coweights are the
  coroot lattice with the basis of the simple coroots, the weights are the dual lattice, and the pairing is the dot
  product. So the root `v` is the weight `v ᵥ* cartan`.
* `CoordinateRootSystem.base`: the base of the simple roots. The height of a root is the sum of its coordinates, and the
  positive roots are the nonnegative vectors.
* `CoordinateRootSystem.hasCartanType`: the comparison with the Dynkin types of TauCeti, whose Cartan matrices are those
  of Mathlib.
* `CoordinateRootSystem.ofPosDef`: the simply laced root systems. The Cartan matrix is symmetric and positive definite,
  the roots are the integral vectors of norm two, and a root and its coroot have the same coordinates.
* `CoordinateRootSystem.ofSymmetrizable`: the root systems with two root lengths. The roots are the integral vectors
  whose norm is that of a short root or that of a long root.
-/

@[expose] public section

open Function Matrix Set

namespace Functoriality

/-- A **root system in simple root coordinates**, with its Cartan matrix. -/
structure CoordinateRootSystem (n : ℕ) where
  /-- The Cartan matrix, `cartan i j = ⟨αᵢ, αⱼ^∨⟩`. -/
  cartan : Matrix (Fin n) (Fin n) ℤ
  /-- The vector `v` is a root, that is, `∑ᵢ vᵢ αᵢ` is a root. -/
  IsRoot : (Fin n → ℤ) → Prop
  /-- The coordinates of the coroot of a root with respect to the simple coroots. -/
  coroot : (Fin n → ℤ) → Fin n → ℤ
  /-- There are only finitely many roots. -/
  finite_isRoot : {v | IsRoot v}.Finite
  /-- The simple roots are roots. -/
  isRoot_single : ∀ i, IsRoot (Pi.single i 1)
  /-- The coroots of the simple roots are the simple coroots. -/
  coroot_single : ∀ i, coroot (Pi.single i 1) = Pi.single i 1
  /-- The entries of the Cartan matrix outside the diagonal are not positive. -/
  cartan_nonpos : ∀ i j, i ≠ j → cartan i j ≤ 0
  /-- The Cartan matrix is not singular. -/
  vecMul_cartan_injective : Injective fun v ↦ v ᵥ* cartan
  /-- Different roots have different coroots. -/
  coroot_injOn : InjOn coroot {v | IsRoot v}
  /-- The pairing of a root with its coroot is `2`. -/
  pairing_self : ∀ v, IsRoot v → v ᵥ* cartan ⬝ᵥ coroot v = 2
  /-- The reflection in a root maps roots to roots. -/
  isRoot_reflection : ∀ v w, IsRoot v → IsRoot w → IsRoot (w - (w ᵥ* cartan ⬝ᵥ coroot v) • v)
  /-- The coroot of a reflected root is the reflected coroot. -/
  coroot_reflection : ∀ v w, IsRoot v → IsRoot w →
    coroot (w - (w ᵥ* cartan ⬝ᵥ coroot v) • v) = coroot w - (v ᵥ* cartan ⬝ᵥ coroot w) • coroot v

namespace CoordinateRootSystem

variable {n : ℕ} (D : CoordinateRootSystem n)

/-- The type of roots of a root system in simple root coordinates. -/
abbrev Root : Type :=
  {v : Fin n → ℤ // D.IsRoot v}

/-- There are only finitely many roots. -/
instance : Finite D.Root :=
  D.finite_isRoot.to_subtype

/-! ### The root pairing -/

/-- The reflection in the root `v`, as a permutation of the roots: `w ↦ w - ⟨w, v^∨⟩ v`. -/
def reflectionPerm (v : D.Root) : Equiv.Perm D.Root :=
  Involutive.toPerm (fun w ↦ ⟨w.1 - (w.1 ᵥ* D.cartan ⬝ᵥ D.coroot v) • v.1, D.isRoot_reflection v w v.2 w.2⟩) fun w ↦
    Subtype.ext <| by
      simp only [sub_vecMul, smul_vecMul, sub_dotProduct, smul_dotProduct, D.pairing_self v v.2, smul_eq_mul]
      module

/-- **The root pairing of a root system in coordinates**, in the simply connected form: the coweights are the integral
combinations of the simple coroots, and the pairing of weights and coweights is the dot product. -/
def rootPairing : RootPairing D.Root ℤ (Fin n → ℤ) (Fin n → ℤ) where
  toLinearMap := dotProductBilin ℤ ℤ
  root := ⟨fun v ↦ v.1 ᵥ* D.cartan, fun _ _ h ↦ Subtype.ext (D.vecMul_cartan_injective h)⟩
  coroot := ⟨fun v ↦ D.coroot v.1, fun v w h ↦ Subtype.ext (D.coroot_injOn v.2 w.2 h)⟩
  root_coroot_two v := D.pairing_self v v.2
  reflectionPerm := D.reflectionPerm
  reflectionPerm_root v w := by
    change w.1 ᵥ* D.cartan - (w.1 ᵥ* D.cartan ⬝ᵥ D.coroot v.1) • v.1 ᵥ* D.cartan =
      (w.1 - (w.1 ᵥ* D.cartan ⬝ᵥ D.coroot v.1) • v.1) ᵥ* D.cartan
    rw [sub_vecMul, smul_vecMul]
  reflectionPerm_coroot v w := (D.coroot_reflection v w v.2 w.2).symm

/-- The roots of the pairing in the basis of the fundamental weights: the coordinate `j` is the pairing with the simple
coroot `j`. -/
@[simp]
theorem root_rootPairing (v : D.Root) : D.rootPairing.root v = v.1 ᵥ* D.cartan :=
  rfl

/-- The coroots of the pairing in the basis of the simple coroots. -/
@[simp]
theorem coroot_rootPairing (v : D.Root) : D.rootPairing.coroot v = D.coroot v.1 :=
  rfl

/-- The pairing between the weights and the coweights is the standard one. -/
@[simp]
theorem toLinearMap_rootPairing (x y : Fin n → ℤ) : D.rootPairing.toLinearMap x y = x ⬝ᵥ y :=
  rfl

/-- The pairing of a root with a coroot in simple root coordinates. -/
theorem pairing_rootPairing (v w : D.Root) : D.rootPairing.pairing v w = v.1 ᵥ* D.cartan ⬝ᵥ D.coroot w.1 :=
  rfl

/-- The reflections in simple root coordinates. -/
@[simp]
theorem coe_reflectionPerm_rootPairing (v w : D.Root) :
    (D.rootPairing.reflectionPerm v w : Fin n → ℤ) = w.1 - (w.1 ᵥ* D.cartan ⬝ᵥ D.coroot v.1) • v.1 :=
  rfl

/-- The opposite root. -/
theorem coe_reflectionPerm_self (v : D.Root) : (D.rootPairing.reflectionPerm v v : Fin n → ℤ) = -v.1 := by
  rw [coe_reflectionPerm_rootPairing, D.pairing_self v v.2]
  module

/-- The opposite of a root is a root. -/
theorem isRoot_neg {v : Fin n → ℤ} (hv : D.IsRoot v) : D.IsRoot (-v) :=
  D.coe_reflectionPerm_self ⟨v, hv⟩ ▸ (D.rootPairing.reflectionPerm ⟨v, hv⟩ ⟨v, hv⟩).2

/-- Roots are not zero. -/
theorem ne_zero_of_isRoot {v : Fin n → ℤ} (hv : D.IsRoot v) : v ≠ 0 := by
  rintro rfl
  simpa using D.pairing_self 0 hv

/-- A root is the sum of two roots if and only if this holds for the simple root coordinates. -/
theorem root_eq_add_iff {u v w : D.Root} :
    D.rootPairing.root u = D.rootPairing.root v + D.rootPairing.root w ↔ u.1 = v.1 + w.1 := by
  simp only [root_rootPairing, ← add_vecMul]
  exact D.vecMul_cartan_injective.eq_iff

/-- Two roots are opposite if and only if this holds for the simple root coordinates. -/
theorem root_add_eq_zero_iff {v w : D.Root} :
    D.rootPairing.root v + D.rootPairing.root w = 0 ↔ v.1 + w.1 = 0 := by
  simp only [root_rootPairing, ← add_vecMul]
  exact D.vecMul_cartan_injective.eq_iff' (zero_vecMul _)

/-- The sum of two roots is a root if and only if this holds for the simple root coordinates. -/
theorem root_add_mem_range_iff {v w : D.Root} :
    D.rootPairing.root v + D.rootPairing.root w ∈ range D.rootPairing.root ↔ D.IsRoot (v.1 + w.1) :=
  ⟨fun ⟨u, hu⟩ ↦ D.root_eq_add_iff.mp hu ▸ u.2, fun h ↦ ⟨⟨_, h⟩, D.root_eq_add_iff.mpr rfl⟩⟩

/-- The vector `w - q v` is a root if and only if this holds for the simple root coordinates. -/
theorem root_sub_nsmul_mem_range_iff {v w : D.Root} {q : ℕ} :
    D.rootPairing.root w - q • D.rootPairing.root v ∈ range D.rootPairing.root ↔ D.IsRoot (w.1 - q • v.1) := by
  have h : D.rootPairing.root w - q • D.rootPairing.root v = (w.1 - q • v.1) ᵥ* D.cartan := by
    rw [root_rootPairing, root_rootPairing, sub_vecMul, smul_vecMul]
  rw [h]
  refine ⟨fun ⟨u, hu⟩ ↦ D.vecMul_cartan_injective hu ▸ u.2, fun hu ↦ ⟨⟨_, hu⟩, rfl⟩⟩

/-- The lower length of the root string through `w` in the direction `v`, if `v + w` is a root: the number `q` for which
`w - q v` is a root and `w - (q + 1) v` is not. -/
theorem chainBotCoeff_eq [D.rootPairing.IsReduced] {v w : D.Root} (hvw : D.IsRoot (v.1 + w.1)) {q : ℕ}
    (hq : D.IsRoot (w.1 - q • v.1)) (hq' : ¬ D.IsRoot (w.1 - (q + 1) • v.1)) :
    D.rootPairing.chainBotCoeff v w = q := by
  have h := D.rootPairing.linearIndependent_of_add_mem_range_root' (D.root_add_mem_range_iff.mpr hvw)
  have h₁ := (D.rootPairing.root_sub_nsmul_mem_range_iff_le_chainBotCoeff h).mp (D.root_sub_nsmul_mem_range_iff.mpr hq)
  have h₂ := mt (D.rootPairing.root_sub_nsmul_mem_range_iff_le_chainBotCoeff h).mpr
    (mt D.root_sub_nsmul_mem_range_iff.mp hq')
  omega

/-! ### The base -/

/-- The simple roots. -/
def simpleRoot (i : Fin n) : D.Root :=
  ⟨Pi.single i 1, D.isRoot_single i⟩

/-- The simple root `i` has the standard basis vector as its coordinates. -/
@[simp]
theorem coe_simpleRoot (i : Fin n) : (D.simpleRoot i : Fin n → ℤ) = Pi.single i 1 :=
  rfl

/-- The simple roots are different from each other. -/
theorem simpleRoot_injective : Injective D.simpleRoot := fun i j h ↦ by
  simpa [Pi.single_apply] using congrFun (Subtype.ext_iff.mp h) i

/-- A root is the combination of the simple roots with its coordinates. -/
theorem root_eq_sum (v : D.Root) :
    D.rootPairing.root v = ∑ i, v.1 i • D.rootPairing.root (D.simpleRoot i) := by
  simp only [root_rootPairing, coe_simpleRoot]
  ext j
  simp [vecMul, dotProduct]

/-- A coroot is the combination of the simple coroots with its coordinates. -/
theorem coroot_eq_sum (v : D.Root) :
    D.rootPairing.coroot v = ∑ i, D.coroot v.1 i • D.rootPairing.coroot (D.simpleRoot i) := by
  simp only [coroot_rootPairing, coe_simpleRoot, D.coroot_single]
  exact (pi_eq_sum_univ' _)

/-- The pairings of the simple roots and coroots are the entries of the Cartan matrix. -/
theorem pairing_simpleRoot (i j : Fin n) :
    D.rootPairing.pairing (D.simpleRoot i) (D.simpleRoot j) = D.cartan i j := by
  simp [pairing_rootPairing, D.coroot_single]

/-- The simple roots are linearly independent. -/
private theorem linearIndependent_simpleRoot : LinearIndependent ℤ (D.rootPairing.root ∘ D.simpleRoot) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ congrFun (D.vecMul_cartan_injective ?_)
  refine Eq.trans ?_ (hc.trans (zero_vecMul _).symm)
  ext j
  simp [vecMul, dotProduct]

/-- **The base of the simple roots.** -/
noncomputable def base : D.rootPairing.Base :=
  RootPairing.Base.mkOfPairwiseLEZero D.rootPairing (s := Finset.univ.image D.simpleRoot)
    (by
      rw [Finset.coe_image, Finset.coe_univ, image_univ, linearIndepOn_range_iff D.simpleRoot_injective]
      exact D.linearIndependent_simpleRoot)
    (by
      intro v hv w hw hvw
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hv hw
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hw
      rw [RootPairing.pairingIn_eq_pairing, pairing_simpleRoot]
      exact D.cartan_nonpos i j fun h ↦ hvw (h ▸ rfl))
    (fun v ↦ by
      rw [D.coroot_eq_sum]
      exact sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span (mem_image_of_mem _ (by simp))) _)
    (fun v ↦ by
      rw [D.root_eq_sum]
      exact sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span (mem_image_of_mem _ (by simp))) _)

/-- The simple roots of the base are the roots `D.simpleRoot i`. -/
@[simp]
theorem support_base : D.base.support = Finset.univ.image D.simpleRoot :=
  RootPairing.Base.mkOfPairwiseLEZero_support _ _ _ _ _

/-- A root is simple for the base if and only if it is one of the roots `D.simpleRoot i`. -/
theorem mem_support_base_iff {v : D.Root} : v ∈ D.base.support ↔ ∃ i, D.simpleRoot i = v := by
  simp

/-- The height of a root is the sum of its coordinates. -/
@[simp]
theorem height_base (v : D.Root) : D.base.height v = ∑ i, v.1 i := by
  have hexp : D.rootPairing.root v = ∑ w ∈ D.base.support, (v.1 ⬝ᵥ w.1) • D.rootPairing.root w := by
    rw [support_base, Finset.sum_image D.simpleRoot_injective.injOn, D.root_eq_sum]
    simp
  rw [RootPairing.Base.height_eq_sum hexp, support_base, Finset.sum_image D.simpleRoot_injective.injOn]
  simp

/-- The coordinates of a root are all nonnegative or all nonpositive. -/
theorem nonneg_or_nonpos (v : D.Root) : 0 ≤ v.1 ∨ v.1 ≤ 0 := by
  have key {x : Fin n → ℤ} (hx : x ᵥ* D.cartan ∈
      AddSubmonoid.closure (D.rootPairing.root '' D.base.support)) : 0 ≤ x := by
    have hle : AddSubmonoid.closure (D.rootPairing.root '' D.base.support) ≤
        (AddSubmonoid.nonneg (Fin n → ℤ)).map (vecMulLinear D.cartan).toAddMonoidHom := by
      rw [AddSubmonoid.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, rfl⟩ := D.mem_support_base_iff.mp hw
      exact ⟨Pi.single i 1, by simp, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    exact D.vecMul_cartan_injective hyx ▸ hy
  refine (D.base.root_mem_or_neg_mem v).imp key fun h ↦ ?_
  rw [root_rootPairing, ← neg_vecMul] at h
  exact neg_nonneg.mp (key h)

/-- The positive roots are the roots with nonnegative coordinates. -/
@[simp]
theorem isPos_base_iff (v : D.Root) : D.base.IsPos v ↔ 0 ≤ v.1 := by
  constructor
  · intro h
    rw [RootPairing.Base.isPos_iff, height_base] at h
    exact (D.nonneg_or_nonpos v).resolve_right fun hv ↦ h.not_ge (Finset.sum_nonpos fun i _ ↦ hv i)
  · intro h
    rw [RootPairing.Base.isPos_iff', height_base]
    exact Finset.sum_nonneg fun i _ ↦ h i

/-- The simple roots are the roots of height one. -/
theorem isRoot_and_sum_eq_one_iff {v : Fin n → ℤ} : D.IsRoot v ∧ ∑ i, v i = 1 ↔ ∃ i, Pi.single i 1 = v := by
  constructor
  · rintro ⟨hv, h⟩
    have hpos : 0 ≤ v := (D.nonneg_or_nonpos ⟨v, hv⟩).resolve_right fun h' ↦ by
      have : ∑ i, v i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h' i
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := v) (by rw [h]; exact one_ne_zero)
    refine ⟨i, funext fun j ↦ ?_⟩
    have h₁ := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    have h₂ (k) : 0 ≤ v k := hpos k
    have h₃ : 0 ≤ ∑ k ∈ Finset.univ.erase i, v k := Finset.sum_nonneg fun k _ ↦ h₂ k
    have h₄ := h₂ i
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hj]
      have h₅ := Finset.single_le_sum (f := v) (fun k _ ↦ h₂ k) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have h₆ := h₂ j
      omega
  · rintro ⟨i, rfl⟩
    exact ⟨D.isRoot_single i, by simp⟩

/-- **The Cartan type.** If the Cartan matrix of `D` is the standard one of the Dynkin type `t` after a renumbering `e`
of the nodes, then the base of the simple roots has the type `t`. -/
theorem hasCartanType {t : TauCeti.DynkinType} (e : Fin t.rank ≃ Fin n)
    (h : ∀ i j, D.cartan (e i) (e j) = t.cartanMatrix i j) : TauCeti.HasCartanType D.rootPairing D.base t := by
  refine TauCeti.hasCartanType_of_pairing_eq (e := D.simpleRoot ∘ e) (D.simpleRoot_injective.comp e.injective) ?_
    fun i j ↦ (D.pairing_simpleRoot _ _).trans (h i j)
  ext v
  rw [D.mem_support_base_iff, TauCeti.mem_simpleSupport, e.exists_congr_left]
  simp

/-- A root system in coordinates is reduced if no root is twice another one. -/
theorem isReduced_of_not_isRoot_two_smul (h : ∀ v, D.IsRoot v → ¬ D.IsRoot ((2 : ℤ) • v)) :
    D.rootPairing.IsReduced := by
  refine ⟨fun v w hvw ↦ ?_⟩
  have hwv : ¬ LinearIndependent ℤ ![D.rootPairing.root w, D.rootPairing.root v] := by
    rwa [LinearIndependent.pair_symm_iff]
  -- For linearly dependent roots `v` and `w`, the integers `a = ⟨w, v^∨⟩` and `b = ⟨v, w^∨⟩` have the product `4`.
  have key {v w : D.Root} (hvw : ¬ LinearIndependent ℤ ![D.rootPairing.root v, D.rootPairing.root w]) :
      ∃ a : ℤ, a • v.1 = (2 : ℤ) • w.1 := by
    have h := D.rootPairing.pairing_smul_root_eq_of_not_linearIndependent hvw
    refine ⟨D.rootPairing.pairing w v, D.vecMul_cartan_injective ?_⟩
    simp only [smul_vecMul]
    exact h
  obtain ⟨a, ha⟩ := key hvw
  obtain ⟨b, hb⟩ := key hwv
  have hab : a * b = 4 := by
    have h1 : (a * b - 4) • v.1 = 0 := by
      rw [sub_smul, mul_comm, mul_smul, ha, smul_comm, hb, smul_smul, sub_eq_zero]
      norm_num
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right (D.ne_zero_of_isRoot v.2))
  have ha4 : a ≤ 4 := Int.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
  have ha4' : -4 ≤ a := neg_le.mp (Int.le_of_dvd (by norm_num) ⟨-b, by rw [neg_mul_neg, hab]⟩)
  have hi (i : Fin n) : a * v.1 i = 2 * w.1 i := congrFun ha i
  -- The products `(1, 4)` and `(4, 1)` are excluded by the assumption, up to signs.
  have hv {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : ∀ i, v.1 i = ε * (2 * w.1 i)) : False := by
    refine h w.1 w.2 ?_
    obtain rfl | rfl := hε
    · exact (funext fun i ↦ by simpa using hx i : v.1 = (2 : ℤ) • w.1) ▸ v.2
    · exact (funext fun i ↦ by simp [hx i] : -v.1 = (2 : ℤ) • w.1) ▸ D.isRoot_neg v.2
  have hw {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : ∀ i, w.1 i = ε * (2 * v.1 i)) : False := by
    refine h v.1 v.2 ?_
    obtain rfl | rfl := hε
    · exact (funext fun i ↦ by simpa using hx i : w.1 = (2 : ℤ) • v.1) ▸ w.2
    · exact (funext fun i ↦ by simp [hx i] : -w.1 = (2 : ℤ) • v.1) ▸ D.isRoot_neg w.2
  interval_cases a
  · exact (hw (.inr rfl) fun i ↦ by have := hi i; omega).elim
  · omega
  · exact .inr (by
      rw [root_rootPairing, root_rootPairing, ← neg_vecMul]
      exact congrArg (· ᵥ* D.cartan) (funext fun i ↦ by have := hi i; rw [Pi.neg_apply]; omega))
  · exact (hv (.inr rfl) fun i ↦ by have := hi i; omega).elim
  · omega
  · exact (hv (.inl rfl) fun i ↦ by have := hi i; omega).elim
  · exact .inl (congrArg (· ᵥ* D.cartan) (funext fun i ↦ by have := hi i; omega))
  · omega
  · exact (hw (.inl rfl) fun i ↦ by have := hi i; omega).elim

/-! ### The simply laced types -/

/-- **The simply laced root systems.** The Cartan matrix is symmetric and positive definite with diagonal entries `2`,
the roots are the integral vectors of norm two, and the coroot of a root has the same coordinates as the root. -/
def ofPosDef (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.PosDef) (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) : CoordinateRootSystem n where
  cartan := C
  IsRoot v := v ⬝ᵥ C *ᵥ v = 2
  coroot v := v
  finite_isRoot := by exact hC.finite_normTwoShell.subset fun _ ↦ mem_normTwoShell.mpr
  isRoot_single i := by simp [hdiag]
  coroot_single _ := rfl
  cartan_nonpos := hoff
  vecMul_cartan_injective := by
    simpa [hC.isHermitian.isSymm.eq, ← mulVec_transpose] using hC.mulVec_injective
  coroot_injOn _ _ _ _ h := h
  pairing_self v hv := by rwa [← dotProduct_mulVec]
  isRoot_reflection v w hv hw := by
    rw [← dotProduct_mulVec]
    exact mem_normTwoShell.mp (hC.isHermitian.isSymm.sub_smul_mem_normTwoShell (mem_normTwoShell.mpr hv)
      (mem_normTwoShell.mpr hw))
  coroot_reflection v w _ _ := by
    rw [← dotProduct_mulVec, ← dotProduct_mulVec, hC.isHermitian.isSymm.dotProduct_mulVec_comm]

/-- A simply laced root system is reduced. -/
theorem isReduced_ofPosDef {C : Matrix (Fin n) (Fin n) ℤ} (hC : C.PosDef) (hdiag) (hoff) :
    (ofPosDef C hC hdiag hoff).rootPairing.IsReduced := by
  refine isReduced_of_not_isRoot_two_smul _ fun v hv h2v ↦ ?_
  have hv : v ⬝ᵥ C *ᵥ v = 2 := hv
  have h2v : ((2 : ℤ) • v) ⬝ᵥ C *ᵥ ((2 : ℤ) • v) = 2 := h2v
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hv] at h2v
  norm_num at h2v

/-! ### The types with two root lengths -/

section TwoLengths

variable {C : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ} {m : ℤ} {q : (Fin n → ℤ) → ℤ}

/-- The norm of a multiple. -/
private theorem norm_smul (hq : ∀ v, v ⬝ᵥ (C * diagonal d) *ᵥ v = 2 * q v) (a : ℤ) (v : Fin n → ℤ) :
    q (a • v) = a * a * q v := by
  have h := hq (a • v)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hq, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- The coordinates of the coroot of a root are integers. -/
private theorem ediv_mul_norm (hlong : ∀ v, q v = m → ∀ i, m ∣ v i * d i) {v : Fin n → ℤ} (hv : q v = 1 ∨ q v = m)
    (i : Fin n) : v i * d i / q v * q v = v i * d i := by
  refine Int.ediv_mul_cancel ?_
  obtain h | h := hv
  · exact h ▸ one_dvd _
  · exact h ▸ hlong v h i

/-- The pairing of a root with a coroot in terms of the form. -/
private theorem vecMul_dotProduct_mul_norm (hlong : ∀ v, q v = m → ∀ i, m ∣ v i * d i) {v : Fin n → ℤ}
    (hv : q v = 1 ∨ q v = m) (w : Fin n → ℤ) :
    w ᵥ* C ⬝ᵥ (fun i ↦ v i * d i / q v) * q v = w ⬝ᵥ (C * diagonal d) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec w C, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ediv_mul_norm hlong hv, mulVec_diagonal, mul_comm (d i)]

/-- The norm of a reflected vector. -/
private theorem norm_sub_smul (hC : (C * diagonal d).PosDef) (hq : ∀ v, v ⬝ᵥ (C * diagonal d) *ᵥ v = 2 * q v)
    {v w : Fin n → ℤ} {a : ℤ} (ha : a * q v = w ⬝ᵥ (C * diagonal d) *ᵥ v) : q (w - a • v) = q w := by
  have h := hq (w - a • v)
  have hsymm : v ⬝ᵥ (C * diagonal d) *ᵥ w = w ⬝ᵥ (C * diagonal d) *ᵥ v := hC.isHermitian.isSymm.dotProduct_mulVec_comm
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hq, hsymm, ← ha] at h
  linarith

/-- **The root systems with two root lengths.** Here `C` is the Cartan matrix, `d i` is the norm of the simple root
`αᵢ`, and `q` is the norm; the matrix `C * diagonal d` with the entries `2 (αᵢ, αⱼ)` is symmetric and positive definite.
The short roots are the integral vectors of norm `1`, and the long roots are those of norm `m`. The coroot of a root `v`
has the coordinates `vᵢ dᵢ / q v`; the condition `hlong` says that they are integers for the long roots. -/
def ofSymmetrizable (C : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (m : ℤ) (q : (Fin n → ℤ) → ℤ)
    (hC : (C * diagonal d).PosDef) (hq : ∀ v, v ⬝ᵥ (C * diagonal d) *ᵥ v = 2 * q v) (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, d i = 1 ∨ d i = m) (hm : 0 < m)
    (hlong : ∀ v, q v = m → ∀ i, m ∣ v i * d i) : CoordinateRootSystem n where
  cartan := C
  IsRoot v := q v = 1 ∨ q v = m
  coroot v i := v i * d i / q v
  finite_isRoot := by
    refine (hC.finite_setOfPred_dotProduct_mulVec_le (2 * (m + 1))).subset fun v hv ↦ ?_
    have hv : q v = 1 ∨ q v = m := hv
    simp only [mem_ofPred_eq, hq]
    omega
  isRoot_single i := by
    have h := hq (Pi.single i 1)
    simp only [mulVec_single_one, single_one_dotProduct, col_apply, mul_diagonal, hdiag] at h
    have := hd i
    omega
  coroot_single i := by
    have h := hq (Pi.single i 1)
    simp only [mulVec_single_one, single_one_dotProduct, col_apply, mul_diagonal, hdiag] at h
    have hdi : d i ≠ 0 := by have := hd i; omega
    funext j
    obtain rfl | hj := eq_or_ne j i
    · rw [Pi.single_eq_same, one_mul, ← mul_left_cancel₀ two_ne_zero h, Int.ediv_self hdi]
    · rw [Pi.single_eq_of_ne hj, zero_mul, Int.zero_ediv]
  cartan_nonpos := hoff
  vecMul_cartan_injective v w h := by
    refine sub_eq_zero.mp (hC.mulVec_injective ?_)
    rw [mulVec_zero, ← vecMul_transpose, hC.isHermitian.isSymm.eq, ← vecMul_vecMul, sub_vecMul, sub_eq_zero.mpr h,
      zero_vecMul]
  coroot_injOn v hv w hw h := by
    have hv0 : q v ≠ 0 := by have : q v = 1 ∨ q v = m := hv; omega
    have hw0 : q w ≠ 0 := by have : q w = 1 ∨ q w = m := hw; omega
    -- The vectors `v` and `w` are proportional.
    have h1 : q v • w = q w • v := by
      funext i
      have hdi : d i ≠ 0 := by have := hd i; omega
      have hi : v i * d i / q v = w i * d i / q w := congrFun h i
      have hvi := ediv_mul_norm hlong hv i
      have hwi := ediv_mul_norm hlong hw i
      refine mul_right_cancel₀ hdi ?_
      rw [hi] at hvi
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination q w * hvi - q v * hwi
    -- So they have the same norm.
    have h2 := congrArg q h1
    rw [norm_smul hq, norm_smul hq, mul_assoc, mul_comm (q v) (q w), ← mul_assoc, mul_comm (q v) (q w), mul_assoc,
      mul_assoc] at h2
    have h3 : q v = q w := mul_right_cancel₀ hv0 (mul_left_cancel₀ hw0 h2)
    rw [h3] at h1
    exact (smul_right_injective _ hw0 h1).symm
  pairing_self v hv := by
    have hv0 : q v ≠ 0 := by have : q v = 1 ∨ q v = m := hv; omega
    exact mul_right_cancel₀ hv0 ((vecMul_dotProduct_mul_norm hlong hv v).trans (hq v))
  isRoot_reflection v w hv hw := by
    rwa [norm_sub_smul hC hq (vecMul_dotProduct_mul_norm hlong hv w)]
  coroot_reflection v w hv hw := by
    have hw0 : q w ≠ 0 := by have : q w = 1 ∨ q w = m := hw; omega
    have h := norm_sub_smul hC hq (vecMul_dotProduct_mul_norm hlong hv w)
    have h1 := vecMul_dotProduct_mul_norm (C := C) hlong hv w
    have h2 := vecMul_dotProduct_mul_norm (C := C) hlong hw v
    rw [hC.isHermitian.isSymm.dotProduct_mulVec_comm, ← h1] at h2
    funext i
    have h3 := ediv_mul_norm hlong (v := w - (w ᵥ* C ⬝ᵥ fun i ↦ v i * d i / q v) • v) (by rwa [h]) i
    refine mul_right_cancel₀ hw0 ?_
    rw [h] at h3
    simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    linear_combination h3 - ediv_mul_norm hlong hw i + v i * d i / q v * h2 +
      (w ᵥ* C ⬝ᵥ fun i ↦ v i * d i / q v) * ediv_mul_norm hlong hv i

/-- A root system with two root lengths is reduced, because the ratio of the norms is less than four. -/
theorem isReduced_ofSymmetrizable (hC : (C * diagonal d).PosDef) (hq) (hdiag) (hoff) (hd) (hm : 0 < m) (hlong)
    (hm4 : m < 4) : (ofSymmetrizable C d m q hC hq hdiag hoff hd hm hlong).rootPairing.IsReduced := by
  refine isReduced_of_not_isRoot_two_smul _ fun v hv h2v ↦ ?_
  have hv : q v = 1 ∨ q v = m := hv
  have h2v : q ((2 : ℤ) • v) = 1 ∨ q ((2 : ℤ) • v) = m := h2v
  rw [norm_smul hq] at h2v
  omega

end TwoLengths

end CoordinateRootSystem

end Functoriality
