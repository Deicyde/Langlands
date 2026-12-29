/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Determinant
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Sigma
import TauCeti.LinearAlgebra.PiTensorProduct.SumSplit
import TauCeti.Logic.Equiv.Prod
import TauCeti.RepresentationTheory.Dual

/-!
# Invariants in tensor products of exterior powers

Let a group `G` act on finitely many vector spaces `V c` of finite dimension over a field `K`, and let `m c` be natural
numbers. This file gives three conditions under which the tensor product of `m c` copies of `⋀ᵈ V c`, for all `c`,
contains a nonzero vector that is fixed by `G`:

* `invariants_piTensorProduct_exteriorPower_ne_bot_of_selfDual`: every `V c` is isomorphic to its dual and has dimension
  at least `d`, and every `m c` is even;
* `invariants_piTensorProduct_exteriorPower_ne_bot_of_involutive`: more generally, the spaces have dimension at least
  `d` and the factors can be matched in pairs of dual representations;
* `invariants_piTensorProduct_exteriorPower_ne_bot_of_finrank_dvd`: every element of `G` acts on every `V c` with
  determinant `1`, and every `m c` is a multiple of the dimension of `⋀ᵈ V c`.

All of this holds over every field. It is used for Theorem 33.3, with `d = 2`.

*Proof.*
* Let `W` be a nonzero representation of finite dimension. The identity map of `W` is a nonzero invariant of `W* ⊗ W`.
  If the factors of a tensor product are matched in dual pairs, then the product is of this form, where `W` is the
  tensor product of one factor from every pair: `invariants_piTensorProduct_ne_bot_of_involutive`. If `V` is the dual
  of `V'`, then `⋀ᵈ V` is the dual of `⋀ᵈ V'` by `exteriorPowerDualEquiv`.
* Let `W` be a representation of finite dimension `n` with trivial determinant. The antisymmetrization of
  `e₁ ⊗ ⋯ ⊗ eₙ`, for a basis `e₁, …, eₙ` of `W`, is a nonzero invariant of the `n`-th tensor power of `W`, and the
  tensor product of nonzero invariants is one: `invariants_piTensorProduct_ne_bot_of_finrank_dvd`. The determinant of
  `⋀ᵈ g` is a power of the determinant of `g`, by the theorem of Sylvester and Franke.
-/

@[expose] public section

open Module PiTensorProduct
open Representation hiding exteriorPower
open scoped TensorProduct

namespace Functoriality

variable {K G : Type*} [Field K] [Group G]

/-! ### Moving invariants along isomorphisms -/

/-- An injective equivariant map carries nonzero invariants to nonzero invariants. -/
private theorem invariants_ne_bot_of_injective {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {ρ : Representation K G M} {τ : Representation K G N} (f : M →ₗ[K] N) (hf : Function.Injective f)
    (h : ∀ g x, f (ρ g x) = τ g (f x)) (hρ : ρ.invariants ≠ ⊥) : τ.invariants ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hρ
  refine (Submodule.ne_bot_iff _).2 ⟨f x, fun g ↦ ?_, fun h0 ↦ hx0 (hf (h0.trans (map_zero f).symm))⟩
  rw [← h, hx g]

/-- Nonzero invariants of a tensor product can be found after renaming the factors. -/
private theorem invariants_ne_bot_of_reindex {ι κ : Type*} {M : κ → Type*} [∀ j, AddCommGroup (M j)]
    [∀ j, Module K (M j)] {ρ : ∀ j, Representation K G (M j)} (e : ι ≃ κ)
    (h : (piTensorProduct fun i ↦ ρ (e i)).invariants ≠ ⊥) : (piTensorProduct ρ).invariants ≠ ⊥ := by
  refine invariants_ne_bot_of_injective (reindex K M e.symm).symm.toLinearMap
    (reindex K M e.symm).symm.injective (fun g x ↦ ?_) h
  simp only [piTensorProduct_apply]
  exact (map_reindex_symm (fun j ↦ ρ j g) e.symm x).symm

/-- Nonzero invariants of a tensor product can be found after splitting the factors into two blocks. -/
private theorem invariants_ne_bot_of_sum {ι κ : Type*} {M : ι ⊕ κ → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] {ρ : ∀ i, Representation K G (M i)}
    (h : ((piTensorProduct fun i ↦ ρ (.inl i)).tprod (piTensorProduct fun i ↦ ρ (.inr i))).invariants ≠ ⊥) :
    (piTensorProduct ρ).invariants ≠ ⊥ := by
  refine invariants_ne_bot_of_injective (tmulEquivDep K M).toLinearMap (tmulEquivDep K M).injective (fun g x ↦ ?_) h
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [tprod_apply, TensorProduct.map_tmul, piTensorProduct_apply]
    exact (TauCeti.PiTensorProduct.map_tmulEquivDep (fun i ↦ ρ i g) a b).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A finite tensor product of tensor products has a nonzero invariant if every one of these has a nonzero invariant.
The factors are numbered by the pairs `(i, j)` with `j` in a set that may depend on `i`. -/
theorem invariants_piTensorProduct_sigma_ne_bot {ι : Type*} [Finite ι] {κ : ι → Type*} {M : ∀ i, κ i → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)] (ρ : ∀ i j, Representation K G (M i j))
    (h : ∀ i, (piTensorProduct (ρ i)).invariants ≠ ⊥) :
    (piTensorProduct fun p : Σ i, κ i ↦ ρ p.1 p.2).invariants ≠ ⊥ := by
  choose x hx hx0 using fun i ↦ (Submodule.ne_bot_iff _).1 (h i)
  refine (Submodule.ne_bot_iff _).2 ⟨sigmaEquiv (tprod K x), fun g ↦ ?_, ?_⟩
  · rw [piTensorProduct_apply, ← sigmaEquiv_map (fun i j ↦ ρ i j g), map_tprod]
    exact congrArg _ (congrArg _ (funext fun i ↦ by simpa only [piTensorProduct_apply] using hx i g))
  · rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact tprod_ne_zero hx0

/-! ### Representations matched in dual pairs -/

/-- If `E` identifies a representation `τ` with the dual of a nonzero representation `ρ` of finite dimension, then
`τ ⊗ ρ` has a nonzero invariant: the one that corresponds to the identity map. -/
private theorem invariants_tprod_ne_bot {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [Nontrivial M] [AddCommGroup N] [Module K N] {ρ : Representation K G M} {τ : Representation K G N}
    (E : N ≃ₗ[K] Dual K M) (hE : ∀ g x, E (τ g x) = ρ.dual g (E x)) : (τ.tprod ρ).invariants ≠ ⊥ := by
  have hinj : Function.Injective (dualTensorHom K M M) := dualTensorHom_bijective.1
  obtain ⟨x, hx⟩ := dualTensorHom_bijective.2 (LinearMap.id : M →ₗ[K] M)
  have hinv (g : G) : ρ.dual.tprod ρ g x = x :=
    (mem_invariants_dual_tprod_iff hinj).2 (fun g v ↦ by rw [hx, LinearMap.id_apply, LinearMap.id_apply]) g
  have hE' (g : G) (y : Dual K M ⊗[K] M) :
      τ.tprod ρ g (E.symm.rTensor M y) = E.symm.rTensor M (ρ.dual.tprod ρ g y) := by
    induction y using TensorProduct.inductionOn with
    | tmul f m =>
      have h : E.symm (ρ.dual g f) = τ g (E.symm f) := by rw [E.symm_apply_eq, hE, E.apply_symm_apply]
      simp [← h]
    | add y z hy hz => simp only [map_add, hy, hz]
  refine (Submodule.ne_bot_iff _).2 ⟨E.symm.rTensor M x, fun g ↦ by rw [hE', hinv], fun h0 ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  rw [LinearEquiv.map_eq_zero_iff] at h0
  exact hv (by simpa [h0] using (LinearMap.congr_fun hx v).symm)

/-- **Dual pairs.** Let `σ` be an involution without fixed points of a finite set, and let `ρ i` be nonzero
representations of finite dimension such that `ρ (σ i)` is isomorphic to the dual of `ρ i` for every `i`. Then the
tensor product of all `ρ i` has a nonzero invariant. -/
theorem invariants_piTensorProduct_ne_bot_of_involutive {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)] [∀ i, Nontrivial (M i)]
    (ρ : ∀ i, Representation K G (M i)) {σ : ι → ι} (hσ : Function.Involutive σ) (hne : ∀ i, σ i ≠ i)
    (h : ∀ i, Nonempty ((ρ (σ i)).Equiv (ρ i).dual)) : (piTensorProduct ρ).invariants ≠ ⊥ := by
  classical
  -- Number the index set. The set `S` of all `i` with `i < σ i` contains one element of every pair `{i, σ i}`.
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hc (i : ι) : decide (e (σ i) < e (σ (σ i))) ≠ decide (e i < e (σ i)) := by
    rcases lt_or_gt_of_ne (e.injective.ne (hne i)) with hi | hi <;> simp [hσ i, hi, hi.not_gt]
  let S := {i : ι // decide (e i < e (σ i)) = true}
  let f : S ⊕ S → ι := Sum.elim (fun s ↦ σ s) (fun s ↦ s)
  have hf : Function.Bijective f := by
    have : f = hσ.prodBoolEquiv hc ∘ (Equiv.boolProdEquivSum S).symm.trans (Equiv.prodComm Bool S) := by
      ext (s | s)
      · exact (hσ.prodBoolEquiv_apply_false hc s).symm
      · exact (hσ.prodBoolEquiv_apply_true hc s).symm
    rw [this]
    exact (Equiv.bijective _).comp (Equiv.bijective _)
  -- The tensor product is `B ⊗ A`, where `A` is the product over `S` and `B` is the product over `σ S`.
  refine invariants_ne_bot_of_reindex (.ofBijective f hf) (invariants_ne_bot_of_sum ?_)
  change ((piTensorProduct fun s : S ↦ ρ (σ s)).tprod (piTensorProduct fun s : S ↦ ρ s)).invariants ≠ ⊥
  have : Nontrivial (⨂[K] s : S, M s) := by
    choose v hv using fun s : S ↦ exists_ne (0 : M s)
    exact ⟨tprod K v, 0, tprod_ne_zero hv⟩
  have := Fintype.ofFinite S
  -- The dual of a tensor product is the tensor product of the duals, so `B` is the dual of `A`.
  let E : (⨂[K] s : S, M (σ s)) ≃ₗ[K] Dual K (⨂[K] s : S, M s) :=
    (PiTensorProduct.congr fun s : S ↦ (h s).some.toLinearEquiv).trans dualDistribEquiv
  have hE (v : ∀ s : S, M (σ s)) (w : ∀ s : S, M s) :
      E (tprod K v) (tprod K w) = ∏ s : S, (h s).some (v s) (w s) := by
    change dualDistrib (PiTensorProduct.congr (fun s : S ↦ (h s).some.toLinearEquiv) (tprod K v)) (tprod K w) = _
    rw [congr_tprod, dualDistrib_apply]
    rfl
  have hdual (s : S) (g : G) (v : M (σ s)) (w : M s) :
      (h s).some (ρ (σ s) g v) w = (h s).some v (ρ s g⁻¹ w) :=
    LinearMap.congr_fun (IntertwiningMap.isIntertwining _ _ (h s).some.toIntertwiningMap g v) w
  refine invariants_tprod_ne_bot E fun g x ↦ ?_
  have key : E.toLinearMap ∘ₗ (piTensorProduct fun s : S ↦ ρ (σ s)) g =
      (piTensorProduct fun s : S ↦ ρ s).dual g ∘ₗ E.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ PiTensorProduct.ext (MultilinearMap.ext fun w ↦ ?_))
    simp [hE, hdual, Dual.transpose_apply]
  exact LinearMap.congr_fun key x

/-! ### Representations with trivial determinant -/

/-- If `W` has dimension `n` and every group element acts with determinant `1`, then the `n`-th tensor power of `W`
has a nonzero invariant: the antisymmetrization of the tensor product of a basis. -/
private theorem invariants_tensorPower_finrank_ne_bot {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ρ : Representation K G W} (hdet : ∀ g, LinearMap.det (ρ g) = 1) :
    (piTensorProduct fun _ : Fin (finrank K W) ↦ ρ).invariants ≠ ⊥ := by
  let x := exteriorPower.ιMulti K (finrank K W) (finBasis K W)
  have hx : x ≠ 0 := (exteriorPower.ιMulti_ne_zero_iff _).2 (finBasis K W).linearIndependent
  refine (Submodule.ne_bot_iff _).2 ⟨exteriorPower.toTensorPower K W _ x, fun g ↦ ?_, fun h0 ↦ hx ?_⟩
  · have h := LinearMap.congr_fun (exteriorPower.toTensorPower_comp_map (finrank K W) (ρ g)) x
    rw [LinearMap.map_exteriorPower_finrank_eq_det_smul, hdet, one_smul, LinearMap.comp_id] at h
    rw [piTensorProduct_apply]
    exact h.symm
  · exact exteriorPower.toTensorPower_injective_of_flat (h0.trans (map_zero _).symm)

/-- **Multiples of the dimension.** Let `ρ c` be finitely many representations of finite dimension such that every
group element acts with determinant `1`. If `m c` is a multiple of the dimension of `ρ c` for every `c`, then the
tensor product of `m c` copies of `ρ c`, for all `c`, has a nonzero invariant. -/
theorem invariants_piTensorProduct_ne_bot_of_finrank_dvd {C : Type*} [Finite C] {W : C → Type*}
    [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)] [∀ c, FiniteDimensional K (W c)]
    (ρ : ∀ c, Representation K G (W c)) (m : C → ℕ) (hdet : ∀ c g, LinearMap.det (ρ c g) = 1)
    (hm : ∀ c, finrank K (W c) ∣ m c) :
    (piTensorProduct fun p : Σ c, Fin (m c) ↦ ρ p.1).invariants ≠ ⊥ := by
  refine invariants_piTensorProduct_sigma_ne_bot (fun c (_ : Fin (m c)) ↦ ρ c) fun c ↦ ?_
  -- Divide the `m c` factors into `k` blocks of length `dim W c`.
  obtain ⟨k, hk⟩ := hm c
  let e : (Σ _ : Fin k, Fin (finrank K (W c))) ≃ Fin (m c) :=
    (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (by rw [hk, mul_comm])))
  exact invariants_ne_bot_of_reindex e <| invariants_piTensorProduct_sigma_ne_bot
    (fun (_ : Fin k) (_ : Fin (finrank K (W c))) ↦ ρ c) fun _ ↦ invariants_tensorPower_finrank_ne_bot (hdet c)

/-! ### Exterior powers -/

section ExteriorPower

/-- The exterior power of the dual of a representation of finite dimension is isomorphic to the dual of the exterior
power, by the pairing of `φ₁ ∧ ⋯ ∧ φ_d` with `v₁ ∧ ⋯ ∧ v_d` to the determinant of the matrix of all `φⱼ vᵢ`. -/
noncomputable def exteriorPowerDualEquiv {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (d : ℕ) : (ρ.dual.exteriorPower d).Equiv (ρ.exteriorPower d).dual :=
  .mk (exteriorPower.pairingDualEquiv K V d) fun g ↦ by
    rw [exteriorPower.toLinearMap_pairingDualEquiv, exteriorPower_apply, dual_apply, dual_apply, exteriorPower_apply]
    exact exteriorPower.pairingDual_comp_map_dualMap d (ρ g⁻¹)

/-- The isomorphism `exteriorPowerDualEquiv` is the pairing `exteriorPower.pairingDual`. -/
@[simp]
theorem exteriorPowerDualEquiv_apply {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (d : ℕ) (x : ⋀[K]^d (Dual K V)) :
    exteriorPowerDualEquiv ρ d x = exteriorPower.pairingDual K V d x :=
  congrFun (exteriorPower.coe_pairingDualEquiv d) x

/-- **Exterior powers in dual pairs.** Let `ρ i` be finitely many representations of finite dimension at least `d`, and
let `σ` be an involution without fixed points of the index set such that `ρ (σ i)` is isomorphic to the dual of `ρ i`
for every `i`. Then the tensor product of the `d`-th exterior powers of all `ρ i` has a nonzero invariant. -/
theorem invariants_piTensorProduct_exteriorPower_ne_bot_of_involutive {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i, Representation K G (V i)) (d : ℕ) (hdim : ∀ i, d ≤ finrank K (V i)) {σ : ι → ι}
    (hσ : Function.Involutive σ) (hne : ∀ i, σ i ≠ i) (h : ∀ i, Nonempty ((ρ (σ i)).Equiv (ρ i).dual)) :
    invariants (V := ⨂[K] i, ⋀[K]^d (V i)) (piTensorProduct fun i : ι ↦ (ρ i).exteriorPower d) ≠ ⊥ := by
  have (i : ι) : Nontrivial (⋀[K]^d (V i)) := by
    rw [← finrank_pos_iff (R := K), exteriorPower.finrank_eq]
    exact Nat.choose_pos (hdim i)
  exact invariants_piTensorProduct_ne_bot_of_involutive _ hσ hne fun i ↦
    ⟨((h i).some.exteriorPower d).trans (exteriorPowerDualEquiv (ρ i) d)⟩

variable {C : Type*} [Finite C] {V : C → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
  [∀ c, FiniteDimensional K (V c)] (ρ : ∀ c, Representation K G (V c)) (d : ℕ) (m : C → ℕ)

/-- **Exterior powers of self-dual representations.** Let `ρ c` be finitely many representations of finite dimension at
least `d` that are isomorphic to their duals, and let all `m c` be even. Then the tensor product of `m c` copies of the
`d`-th exterior power of `ρ c`, for all `c`, has a nonzero invariant. -/
theorem invariants_piTensorProduct_exteriorPower_ne_bot_of_selfDual (hdim : ∀ c, d ≤ finrank K (V c))
    (hdual : ∀ c, Nonempty ((ρ c).Equiv (ρ c).dual)) (hm : ∀ c, Even (m c)) :
    invariants (V := ⨂[K] p : Σ c, Fin (m c), ⋀[K]^d (V p.1))
      (piTensorProduct fun p : Σ c, Fin (m c) ↦ (ρ p.1).exteriorPower d) ≠ ⊥ := by
  -- Match the copies with the numbers `a` and `m c - 1 - a`.
  refine invariants_piTensorProduct_exteriorPower_ne_bot_of_involutive (fun p : Σ c, Fin (m c) ↦ ρ p.1) d
    (fun p ↦ hdim p.1) (σ := fun p ↦ ⟨p.1, p.2.rev⟩) (fun p ↦ by simp) (fun p hp ↦ ?_) fun p ↦ hdual p.1
  have h : p.2.rev = p.2 := eq_of_heq (Sigma.ext_iff.1 hp).2
  obtain ⟨k, hk⟩ := hm p.1
  have := congrArg Fin.val h
  rw [Fin.val_rev] at this
  omega

/-- **Exterior powers and multiples of the dimension.** Let `ρ c` be finitely many representations of finite dimension
such that every group element acts with determinant `1`. If `m c` is a multiple of the dimension of the `d`-th exterior
power of `ρ c` for every `c`, then the tensor product of `m c` copies of this exterior power, for all `c`, has a
nonzero invariant. -/
theorem invariants_piTensorProduct_exteriorPower_ne_bot_of_finrank_dvd (hdet : ∀ c g, LinearMap.det (ρ c g) = 1)
    (hm : ∀ c, finrank K (⋀[K]^d (V c)) ∣ m c) :
    invariants (V := ⨂[K] p : Σ c, Fin (m c), ⋀[K]^d (V p.1))
      (piTensorProduct fun p : Σ c, Fin (m c) ↦ (ρ p.1).exteriorPower d) ≠ ⊥ := by
  refine invariants_piTensorProduct_ne_bot_of_finrank_dvd (fun c ↦ (ρ c).exteriorPower d) m (fun c g ↦ ?_) hm
  rw [exteriorPower_apply]
  rcases d.eq_zero_or_pos with rfl | hd
  · have : exteriorPower.map 0 (ρ c g) = LinearMap.id := by
      ext v
      simp
    rw [this, LinearMap.det_id]
  · rw [LinearMap.det_exteriorPower_map _ hd, hdet, one_pow]

end ExteriorPower

end Functoriality
