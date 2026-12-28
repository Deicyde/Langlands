/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.LinearAlgebra.RootSystem.Component.DynkinType
import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
import TauCeti.LinearAlgebra.RootSystem.Weyl.FixedRank
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The primes that divide the order of a Weyl group

Let `P` be a finite reduced root datum with a base. The theorem `exists_typeA_of_dvd_card_weylGroup` says: if a prime
`p` divides the order of the Weyl group, then the Dynkin diagram of `P` contains a chain of type `A_{p - 1}`, or `p = 3`
and it contains the diagram of type `G₂`. This is used for Theorem 4.8 of the paper (page 48), in
`Functoriality.Lemmas.WeylGroupOrder`.

*Proof.* The orders of the Weyl groups are not needed, only the numbers of roots, which TauCeti has.

* By Cauchy's theorem, the Weyl group contains an element `w` of order `p`. It moves the coroot of some root. Let `C` be
  the component of this root, and `L` the span of the coroots of `C`. The rank of `L` is at most the rank of the Dynkin
  diagram of `C`.
* On `L` the element `w` still has order `p`. So its characteristic polynomial is divisible by the cyclotomic polynomial
  of degree `p - 1`, and the rank of `L` is at least `p - 1`. If it is equal to `p - 1`, then `w` has no nonzero fixed
  vector in `L`, so `w` permutes the roots of `C` without fixed points and `p` divides their number.
* So the diagram of `C` has rank at least `p - 1`, and in the case of equality `p` divides the number of roots of `C`.
  For every Dynkin diagram with these properties the claim is easy to check (`exists_typeA_of_dynkinType`).
-/

@[expose] public section

open Module Polynomial
open scoped TensorProduct

namespace Functoriality

/-- Let `K` be a field of characteristic `p`. An element of a free abelian group `L` that becomes zero in `K ⊗ L` is
divisible by `p`. For `p = 0` this says that it is zero. -/
theorem exists_eq_smul_of_one_tmul_eq_zero (K : Type*) [Field K] (p : ℕ) [CharP K p] {L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] {y : L} (h : (1 : K) ⊗ₜ[ℤ] y = 0) : ∃ z : L, y = (p : ℤ) • z := by
  let e := Module.Free.chooseBasis ℤ L
  have hy (i) : (p : ℤ) ∣ e.repr y i := by
    have := congrArg (fun v ↦ (e.baseChange K).repr v i) h
    simpa [CharP.intCast_eq_zero_iff K p] using this
  choose d hd using hy
  refine ⟨∑ i ∈ (e.repr y).support, d i • e i, ?_⟩
  conv_lhs => rw [← e.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← hd]

/-! ### Chains in the Dynkin diagrams -/

/-- The diagrams of type `E` contain a chain of every length that is smaller than the rank. -/
private theorem exists_typeA_of_typeE {m n : ℕ} (h : m < n) :
    ∃ f : Fin m → Fin n, ∀ k l, CartanMatrix.E n (f k) (f l) = CartanMatrix.A m k l := by
  refine ⟨fun k ↦ ⟨if (k : ℕ) = 0 then 0 else k + 1, by split_ifs <;> omega⟩, fun ⟨k, _⟩ ⟨l, _⟩ ↦ ?_⟩
  simp only [CartanMatrix.E, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  rcases k with _ | k <;> rcases l with _ | l <;> simp

/-- A prime `p = n + 1` does not divide `2 n ^ 2 (n - 1)`, so not the number of roots in types `B`, `C` and `D`. -/
private theorem le_of_dvd_numRoots {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (h1 : p - 1 ≤ n)
    (h2 : n = p - 1 → p ∣ 2 * n ^ 2 * (n - 1)) : p ≤ n := by
  by_contra h
  have hdvd {m : ℕ} (hm : 0 < m) (hm' : m < p) : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm hm'
  rcases hp.dvd_mul.1 (h2 (by omega)) with h' | h'
  · rcases hp.dvd_mul.1 h' with h' | h'
    · exact hdvd two_pos (by omega) h'
    · exact hdvd (by omega) (by omega) (hp.dvd_of_dvd_pow h')
  · exact hdvd (by omega) (by omega) h'

/-- The theorem for one Dynkin type, if its rank is at least `p - 1` and in case of equality `p` divides `numRoots`. -/
private theorem exists_typeA_of_dynkinType {t : TauCeti.DynkinType} (ht : t.Valid) {p : ℕ} (hp : p.Prime)
    (h1 : p - 1 ≤ t.rank) (h2 : t.rank = p - 1 → p ∣ t.numRoots) :
    (∃ f : Fin (p - 1) → Fin t.rank, ∀ k l, t.cartanMatrix (f k) (f l) = CartanMatrix.A (p - 1) k l) ∨
      p = 3 ∧ ∃ i j, t.cartanMatrix i j = -1 ∧ t.cartanMatrix j i = -3 := by
  have hp2 := hp.two_le
  cases t with
  | A n =>
    refine .inl ⟨fun k ↦ (⟨k, k.isLt.trans_le h1⟩ : Fin n), fun k l ↦ ?_⟩
    rw [TauCeti.DynkinType.cartanMatrix_A]
    simp [CartanMatrix.A, Fin.ext_iff]
  | B n =>
    have ht : 2 ≤ n := TauCeti.DynkinType.valid_B.1 ht
    have hn : p ≤ n := le_of_dvd_numRoots ht hp h1 fun h ↦ (h2 h).mul_right _
    refine .inl ⟨fun k ↦ (⟨k, by omega⟩ : Fin n), fun k l ↦ ?_⟩
    rw [TauCeti.DynkinType.cartanMatrix_B]
    have := l.isLt
    simp only [CartanMatrix.B, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  | C n =>
    have ht : 3 ≤ n := TauCeti.DynkinType.valid_C.1 ht
    have hn : p ≤ n := le_of_dvd_numRoots (by omega) hp h1 fun h ↦ (h2 h).mul_right _
    refine .inl ⟨fun k ↦ (⟨k, by omega⟩ : Fin n), fun k l ↦ ?_⟩
    rw [TauCeti.DynkinType.cartanMatrix_C]
    have := k.isLt
    simp only [CartanMatrix.C, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  | D n =>
    have ht : 4 ≤ n := TauCeti.DynkinType.valid_D.1 ht
    have hn : p ≤ n := le_of_dvd_numRoots (by omega) hp h1 fun h ↦ (h2 h).trans (Dvd.intro n (by
      change 2 * n * (n - 1) * n = _
      ring))
    refine .inl ⟨fun k ↦ (⟨k + 1, by omega⟩ : Fin n), fun k l ↦ ?_⟩
    rw [TauCeti.DynkinType.cartanMatrix_D]
    simp only [CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  | E6 =>
    have h1 : p - 1 ≤ 6 := h1
    have h2 : 6 = p - 1 → p ∣ 72 := h2
    have h3 : p ≤ 6 := by
      by_contra h
      obtain rfl : p = 7 := by omega
      exact absurd (h2 rfl) (by decide)
    rw [TauCeti.DynkinType.cartanMatrix_E6]
    exact .inl (exists_typeA_of_typeE (n := 6) (by omega))
  | E7 =>
    have h1 : p - 1 ≤ 7 := h1
    have h3 : p ≤ 7 := by
      by_contra h
      obtain rfl : p = 8 := by omega
      exact absurd hp (by decide)
    rw [TauCeti.DynkinType.cartanMatrix_E7]
    exact .inl (exists_typeA_of_typeE (n := 7) (by omega))
  | E8 =>
    have h1 : p - 1 ≤ 8 := h1
    have h3 : p ≤ 8 := by
      by_contra h
      obtain rfl : p = 9 := by omega
      exact absurd hp (by decide)
    rw [TauCeti.DynkinType.cartanMatrix_E8]
    exact .inl (exists_typeA_of_typeE (n := 8) (by omega))
  | F4 =>
    have h1 : p - 1 ≤ 4 := h1
    have h2 : 4 = p - 1 → p ∣ 48 := h2
    have h3 : p - 1 ≤ 2 := by
      by_contra h
      obtain rfl | rfl : p = 4 ∨ p = 5 := by omega
      · exact absurd hp (by decide)
      · exact absurd (h2 rfl) (by decide)
    have h4 : CartanMatrix.F₄.submatrix (Fin.castLE (show 2 ≤ 4 by decide)) (Fin.castLE (show 2 ≤ 4 by decide)) =
        CartanMatrix.A 2 := by decide
    rw [TauCeti.DynkinType.cartanMatrix_F4]
    refine .inl ⟨fun k ↦ (Fin.castLE (show 2 ≤ 4 by decide) (k.castLE h3) : Fin 4),
      fun k l ↦ (congrFun₂ h4 _ _).trans ?_⟩
    simp [CartanMatrix.A, Fin.ext_iff]
  | G2 =>
    have h1 : p - 1 ≤ 2 := h1
    rw [TauCeti.DynkinType.cartanMatrix_G2]
    obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
    · refine .inl ⟨fun _ ↦ (0 : Fin 2), fun k l ↦ ?_⟩
      rw [show k = l from Fin.ext (by omega)]
      simp [CartanMatrix.A, CartanMatrix.G₂]
    · exact .inr ⟨rfl, (0 : Fin 2), (1 : Fin 2), rfl, rfl⟩

/-! ### Elements of prime order -/

/-- A linear map of prime order `p` over `ℚ` needs dimension `p - 1`, and in this dimension it fixes only zero. -/
private theorem finrank_of_pow_eq_one {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {p : ℕ}
    (hp : p.Prime) {T : End ℚ U} (h : T ^ p = 1) (h1 : T ≠ 1) :
    p - 1 ≤ finrank ℚ U ∧ (finrank ℚ U = p - 1 → ∀ u, T u = u → u = 0) := by
  have := Fact.mk hp
  -- the cyclotomic polynomial divides the characteristic polynomial
  have hdvd : cyclotomic p ℚ ∣ T.charpoly := by
    refine .trans ?_ (LinearMap.minpoly_dvd_charpoly T)
    by_contra hn
    have hco := ((cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.2 hn).symm
    have : minpoly ℚ T ∣ cyclotomic p ℚ * (X - 1) := minpoly.dvd _ _ (by
      rw [cyclotomic_prime_mul_X_sub_one]; simp [h])
    refine h1 (sub_eq_zero.1 ?_)
    simpa using aeval_eq_zero_of_dvd_aeval_eq_zero (hco.dvd_of_dvd_mul_left this) (minpoly.aeval ℚ T)
  have hdeg : (cyclotomic p ℚ).natDegree = p - 1 := by rw [natDegree_cyclotomic, Nat.totient_prime hp]
  constructor
  · rw [← hdeg, ← LinearMap.charpoly_natDegree T]
    exact natDegree_le_of_dvd hdvd (LinearMap.charpoly_monic T).ne_zero
  · intro hU u hu
    have heq : cyclotomic p ℚ = T.charpoly :=
      eq_of_monic_of_associated (cyclotomic.monic p ℚ) (LinearMap.charpoly_monic T)
        (associated_of_dvd_of_natDegree_le hdvd (LinearMap.charpoly_monic T).ne_zero
          (by rw [hdeg, LinearMap.charpoly_natDegree, hU]))
    by_contra hne
    have := End.aeval_apply_of_hasEigenvector (p := cyclotomic p ℚ) (End.hasEigenvector_iff.2
      ⟨End.mem_eigenspace_iff.2 (by rw [hu, one_smul]), hne⟩ : T.HasEigenvector 1 u)
    rw [heq, LinearMap.aeval_self_charpoly, ← heq, eval_one_cyclotomic_prime] at this
    exact hne ((smul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast hp.ne_zero))

/-- An automorphism of prime order `p` of `ℤ ^ r` needs `r ≥ p - 1`, and for `r = p - 1` it fixes only zero. -/
private theorem finrank_int_of_pow_eq_one {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] {p : ℕ}
    (hp : p.Prime) {T : End ℤ L} (h : T ^ p = 1) (h1 : T ≠ 1) :
    p - 1 ≤ finrank ℤ L ∧ (finrank ℤ L = p - 1 → ∀ u, T u = u → u = 0) := by
  have hinj {x : L} (hx : (1 : ℚ) ⊗ₜ[ℤ] x = 0) : x = 0 := by
    obtain ⟨z, rfl⟩ := exists_eq_smul_of_one_tmul_eq_zero ℚ 0 hx
    simp
  have := finrank_of_pow_eq_one hp (T := T.baseChange ℚ)
    (by rw [← LinearMap.baseChange_pow, h, LinearMap.baseChange_one])
    (fun h2 ↦ h1 (LinearMap.ext fun x ↦ sub_eq_zero.1 (hinj (by
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      exact LinearMap.congr_fun h2 (1 ⊗ₜ x)))))
  rw [Module.finrank_baseChange] at this
  exact ⟨this.1, fun hr u hu ↦ hinj (this.2 hr _ (by rw [LinearMap.baseChange_tmul, hu]))⟩

/-! ### Elements of prime order in the Weyl group -/

open RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- The Weyl group preserves the span of the coroots of a component. -/
private theorem mem_corootComponentSpace_of_mem_closure {w : Y ≃ₗ[ℤ] Y}
    (hw : w ∈ Subgroup.closure (Set.range P.coreflection)) (C : P.Component) {y : Y}
    (hy : y ∈ P.corootComponentSpace C) : w y ∈ P.corootComponentSpace C := by
  have hrefl (i : ι) {y : Y} (hy : y ∈ P.corootComponentSpace C) :
      P.coreflection i y ∈ P.corootComponentSpace C := by
    rw [coreflection_apply]
    by_cases hi : P.componentOf i = C
    · exact sub_mem hy (Submodule.smul_mem _ _ (coroot_mem_corootComponentSpace_iff.2 hi))
    · have := root'_eq_zero_of_mem_corootComponentSpace hi hy
      rw [RootPairing.root'] at this
      rwa [this, zero_smul, sub_zero]
  induction hw using Subgroup.closure_induction'' generalizing y with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hrefl i hy
  | inv_mem w hw => obtain ⟨i, rfl⟩ := hw; exact hrefl i hy
  | one => exact hy
  | mul _ _ _ _ h₁ h₂ => exact h₁ (h₂ hy)

variable [Finite ι] [Module.Finite ℤ Y] [P.IsReduced]

/-- The rank of the span of the coroots of a component is at most the rank of its Dynkin type. -/
private theorem finrank_corootComponentSpace_le (b : P.Base) (C : P.Component) :
    finrank ℤ (P.corootComponentSpace C) ≤ (b.componentDynkinType C).rank := by
  let g : Fin (b.componentDynkinType C).rank → Y := fun k ↦ P.coroot ((b.componentSupportEquiv C).symm k)
  have hle : P.corootComponentSpace C ≤ Submodule.span ℤ (Set.range g) := by
    rw [corootComponentSpace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [b.coroot_eq_sum_componentIndexEquiv C ⟨j, hj⟩]
    refine sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_⟩)
    rw [Base.val_componentIndexEquiv_symm_simpleIndex]
  calc finrank ℤ (P.corootComponentSpace C) ≤ finrank ℤ (Submodule.span ℤ (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ (b.componentDynkinType C).rank := (finrank_range_le_card g).trans_eq (Fintype.card_fin _)

/-- **Primes dividing the order of a Weyl group.** If a prime `p` divides the order of the Weyl group, then the Dynkin
diagram contains a chain of type `A_{p - 1}`, that is, there are simple roots `f 0, …, f (p - 2)` whose Cartan matrix is
the one of type `A_{p - 1}`; or `p = 3`, and there are two simple roots whose Cartan matrix is the one of type `G₂`. The
module docstring explains the proof. -/
theorem exists_typeA_of_dvd_card_weylGroup (b : P.Base) {p : ℕ} (hp : p.Prime) (h : p ∣ Nat.card P.weylGroup) :
    (∃ f : Fin (p - 1) → b.support, ∀ k l, b.cartanMatrix (f k) (f l) = CartanMatrix.A (p - 1) k l) ∨
      p = 3 ∧ ∃ i j, b.cartanMatrix i j = -1 ∧ b.cartanMatrix j i = -3 := by
  classical
  have := Fact.mk hp
  have := Fintype.ofFinite ι
  have : Finite P.weylGroup := P.finite_weylGroup_of_isAnisotropic
  have : IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  -- an element `w` of order `p` of the Weyl group, acting on the cocharacters
  rw [Nat.card_congr P.weylGroupMulEquivCoreflectionGroup.toEquiv] at h
  obtain ⟨⟨w, hw⟩, hwp⟩ := exists_prime_orderOf_dvd_card' p h
  have hw1 : w ≠ 1 := by
    rintro rfl
    exact hp.one_lt.ne ((orderOf_one).symm.trans hwp)
  have hwp : w ^ p = 1 := by
    have := pow_orderOf_eq_one (⟨w, hw⟩ : Subgroup.closure (Set.range P.coreflection))
    rw [hwp] at this
    exact congrArg Subtype.val this
  obtain ⟨π, -, hπ⟩ := P.exists_root'_apply_eq_and_apply_coroot_eq_of_mem_closure_range_coreflection hw
  -- it moves a coroot, in a component `C`
  obtain ⟨i, hi⟩ : ∃ i, w (P.coroot i) ≠ P.coroot i := by
    by_contra! hfix
    obtain ⟨w', hw'⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection hw
    have h1 : w' = 1 := weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ (hw' _).trans (hfix i)
    exact hw1 (LinearEquiv.ext fun z ↦ by rw [← hw', h1, one_smul]; rfl)
  let C := P.componentOf i
  -- its restriction `T` to the span `L` of the coroots of `C`
  let L := P.corootComponentSpace C
  have hL (y : Y) (hy : y ∈ L) : w y ∈ L := mem_corootComponentSpace_of_mem_closure hw C hy
  let T : End ℤ L := w.toLinearMap.restrict hL
  have hT (y : L) : (T y : Y) = w y := rfl
  have hTn (n : ℕ) (y : L) : ((T ^ n) y : Y) = (w ^ n) y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, hT, ih, mul_apply_eq_comp]
  have hTp : T ^ p = 1 := LinearMap.ext fun y ↦ Subtype.ext (by rw [hTn, hwp]; rfl)
  have hT1 : T ≠ 1 := fun h1 ↦ hi (congrArg Subtype.val
    (LinearMap.congr_fun h1 ⟨P.coroot i, coroot_mem_corootComponentSpace i⟩))
  obtain ⟨hr, hfix⟩ := finrank_int_of_pow_eq_one hp hTp hT1
  have hrank := finrank_corootComponentSpace_le b C
  -- if the rank is `p - 1`, then `w` permutes the roots of `C` without fixed points
  have hcard : (b.componentDynkinType C).rank = p - 1 → p ∣ (b.componentDynkinType C).numRoots := by
    intro hr'
    have hfix := hfix (le_antisymm (hrank.trans_eq hr') hr)
    have hπC (j : C.supp) : π j ∈ C.supp := by
      have hj := mem_corootComponentSpace_of_mem_closure (inv_mem hw) C (coroot_mem_corootComponentSpace_iff.2 j.2)
      rw [← hπ j] at hj
      exact coroot_mem_corootComponentSpace_iff.1 (by simpa using hj)
    let σ : C.supp → C.supp := fun j ↦ ⟨π j, hπC j⟩
    have hσ (n : ℕ) (j : C.supp) : (w ^ n) (P.coroot (σ^[n] j)) = P.coroot j := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', pow_succ, mul_apply_eq_comp, hπ, ih]
    have hσp : σ^[p ^ 1] = id := funext fun j ↦ Subtype.ext (P.coroot.injective (by
      have := hσ p j
      rwa [hwp, ← pow_one p] at this))
    have hempty : IsEmpty (Function.fixedPoints σ) := ⟨fun ⟨j, hj⟩ ↦ P.flip.ne_zero (j : ι) (congrArg Subtype.val
      (hfix ⟨P.coroot j, coroot_mem_corootComponentSpace_iff.2 j.2⟩ (Subtype.ext (by
        have := hπ j
        rwa [show π j = j from congrArg Subtype.val hj] at this))))⟩
    have := Equiv.Perm.card_fixedPoints_modEq hσp
    rwa [Fintype.card_congr (b.componentIndexEquiv C), Fintype.card_fin,
      Fintype.card_eq_zero (α := Function.fixedPoints σ), Nat.modEq_zero_iff_dvd] at this
  -- so there is a chain in the Dynkin diagram of `C`
  have hcartan (k l) : b.cartanMatrix ((b.componentSupportEquiv C).symm k) ((b.componentSupportEquiv C).symm l) =
      (b.componentDynkinType C).cartanMatrix k l := by
    rw [← b.cartanMatrix_componentSupportEquiv C, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases exists_typeA_of_dynkinType (b.valid_componentDynkinType C) hp (hr.trans hrank) hcard with
    ⟨f, hf⟩ | ⟨h3, i, j, hij, hji⟩
  · exact .inl ⟨fun k ↦ (b.componentSupportEquiv C).symm (f k), fun k l ↦ (hcartan _ _).trans (hf k l)⟩
  · exact .inr ⟨h3, _, _, (hcartan _ _).trans hij, (hcartan _ _).trans hji⟩

end Functoriality
