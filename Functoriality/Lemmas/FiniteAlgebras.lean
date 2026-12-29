/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.RingTheory.MvPolynomial.Quotient.Local

/-!
# Finite algebras and their modules

Small statements about finite algebras that the proof uses to identify a module or a finite scheme by a count of
dimensions.
-/

@[expose] public section

open MvPolynomial

namespace Functoriality

/-! ### An algebra of rank 27 -/

/-- The ideal `(u (y² + c u²), y (y² + c u²) + u¹²)` of the polynomial ring in `u = X 0` and `y = X 1`. -/
noncomputable def ideal27 {A : Type*} [CommRing A] (c : A) : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span {X 0 * (X 1 ^ 2 + C c * X 0 ^ 2), X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12}

/-- The coordinates of `uᵃ yᵇ` in the basis of `exists_basis_ideal27`, by `u y² = -c u³` and `y³ = -c u² y - u¹²`. -/
private noncomputable def coord27 {A : Type*} [CommRing A] (c : A) : ℕ → ℕ → (Fin 3 ⊕ Fin 12 × Fin 2 →₀ A)
  | 0, 0 => .single (.inl 0) 1
  | 0, 1 => .single (.inl 1) 1
  | 0, 2 => .single (.inl 2) 1
  | 0, b + 3 => -c • coord27 c 2 (b + 1) - coord27 c 12 b
  | a + 1, 0 => if h : a < 12 then .single (.inr (⟨a, h⟩, 0)) 1 else 0
  | a + 1, 1 => if h : a < 12 then .single (.inr (⟨a, h⟩, 1)) 1 else 0
  | a + 1, b + 2 => -c • coord27 c (a + 3) b

/-- The coordinates of a multiple of `u¹³` are zero. -/
private theorem coord27_add_thirteen {A : Type*} [CommRing A] (c : A) : ∀ a b, coord27 c (a + 13) b = 0
  | a, 0 | a, 1 => by simp [coord27]
  | a, b + 2 => by rw [coord27, coord27_add_thirteen c (a + 2) b, smul_zero]

/-- Over any commutative ring the algebra `A[u, y] / (u (y² + c u²), y (y² + c u²) + u¹²)` is free of rank `27`, with
the basis `1, y, y²` and `uᵃ, uᵃ y` for `1 ≤ a ≤ 12`. Used for Theorem 21.10. -/
theorem exists_basis_ideal27 {A : Type*} [CommRing A] (c : A) :
    ∃ b : Module.Basis (Fin 3 ⊕ Fin 12 × Fin 2) A (MvPolynomial (Fin 2) A ⧸ ideal27 c),
      (∀ j, b (.inl j) = Ideal.Quotient.mk _ (X 1 ^ (j : ℕ))) ∧
        ∀ a j, b (.inr (a, j)) = Ideal.Quotient.mk _ (X 0 ^ ((a : ℕ) + 1) * X 1 ^ (j : ℕ)) := by
  -- the basis `T (a, b) = uᵃ yᵇ` of the polynomial ring
  let T := (basisMonomials (Fin 2) A).reindex (finTwoArrowEquiv' ℕ)
  have hT a b : T (a, b) = X 0 ^ a * X 1 ^ b := by simp [T, monomial_fin_two]
  -- a linear map vanishes on the ideal if and only if it respects the rules `u y² = -c u³` and `y³ = -c u² y - u¹²`
  let J := (ideal27 c).restrictScalars A
  have hJ {W : Type _} [AddCommGroup W] [Module A W] (L : MvPolynomial (Fin 2) A →ₗ[A] W) :
      J ≤ LinearMap.ker L ↔ ∀ a b, L (T (a + 1, b + 2)) = -c • L (T (a + 3, b)) ∧
        L (T (a, b + 3)) = -c • L (T (a + 2, b + 1)) - L (T (a + 12, b)) := by
    have h₁ a b : T (a, b) * (X 0 * (X 1 ^ 2 + C c * X 0 ^ 2)) = T (a + 1, b + 2) - -c • T (a + 3, b) := by
      simp only [hT, smul_eq_C_mul, map_neg]
      ring
    have h₂ a b : T (a, b) * (X 1 * (X 1 ^ 2 + C c * X 0 ^ 2) + X 0 ^ 12) =
        T (a, b + 3) - (-c • T (a + 2, b + 1) - T (a + 12, b)) := by
      simp only [hT, smul_eq_C_mul, map_neg]
      ring
    rw [show J = _ from (Submodule.span_smul_of_span_eq_top T.span_eq _).symm, Submodule.span_le, Set.smul_subset_iff]
    simp [h₁, h₂, sub_eq_zero, -sub_neg_eq_add]
  -- the map `F` that sends `uᵃ yᵇ` to its coordinates respects them
  let F := T.constr A fun t ↦ coord27 c t.1 t.2
  have hF : J ≤ LinearMap.ker F := (hJ F).2 fun a b ↦ by cases a <;> simp [F, coord27, coord27_add_thirteen]
  -- so does the quotient map; the two rules for `u y³` then give `u¹³ = 0`
  have h := (hJ J.mkQ).1 J.ker_mkQ.ge
  have h₀ a b (ha : ¬ a < 12) : J.mkQ (T (a + 1, b)) = 0 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ha)
    exact sub_eq_self.1 ((h (a + 1) b).2.symm.trans (h a (b + 1)).1)
  -- hence modulo the ideal `uᵃ yᵇ` is the combination `G` with these coordinates
  let G := Finsupp.linearCombination A
    (Sum.elim (fun j : Fin 3 ↦ J.mkQ (T (0, j))) fun i : Fin 12 × Fin 2 ↦ J.mkQ (T (i.1 + 1, i.2)))
  have hG a b : G (coord27 c a b) = J.mkQ (T (a, b)) := by
    fun_induction coord27 c a b with
    | case4 b ih₁ ih₂ => rw [map_sub, map_smul, ih₁, ih₂, (h 0 b).2]
    | case6 a ha | case8 a ha => rw [map_zero, h₀ a _ ha]
    | case9 a b ih => rw [map_smul, ih, (h a b).1]
    | _ => simp [G]
  -- so `F` and `G` induce inverse maps
  let e : (MvPolynomial (Fin 2) A ⧸ J) ≃ₗ[A] _ := .ofLinearMap (J.liftQ F hF) G
    (by ext (j | ⟨a, j⟩) <;> fin_cases j <;> simp [F, G, coord27])
    (Submodule.linearMap_qext _ (T.ext fun t ↦ by simp [F, hG]))
  exact ⟨(Module.Basis.ofRepr e).map (Submodule.Quotient.restrictScalarsEquiv A _),
    fun j ↦ by simp [e, G, J, hT], fun a j ↦ by simp [e, G, J, hT]⟩

/-- Over a field the algebra of rank `27` is local, so it is the coordinate ring of a point of length `27`. Used for
Theorem 31.6. -/
theorem isLocalRing_quotient_ideal27 {k : Type*} [Field k] (c : k) :
    IsLocalRing (MvPolynomial (Fin 2) k ⧸ ideal27 c) := by
  -- both generators have constant term zero
  have hI : ideal27 c ≤ idealOfVars (Fin 2) k := by
    simp [ideal27, Ideal.span_le, Set.insert_subset_iff, ← ker_constantCoeff, RingHom.mem_ker]
  -- modulo the ideal `u¹³` is zero, and `y³` is a multiple of `u`
  have h₀ : X 0 ∈ (ideal27 c).radical := ⟨13, Ideal.mem_span_pair.2 ⟨-X 1, X 0, by ring⟩⟩
  have h₁ : X 1 ^ 3 + X 0 * (C c * X 0 * X 1 + X 0 ^ 11) ∈ ideal27 c := Ideal.mem_span_pair.2 ⟨0, 1, by ring⟩
  have h₂ : X 1 ^ 3 ∈ (ideal27 c).radical :=
    (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ h₀)).1 (Ideal.le_radical h₁)
  exact isLocalRing_quotient_of_le_idealOfVars hI (Fin.forall_fin_two.2 ⟨h₀, Ideal.mem_radical_of_pow_mem h₂⟩)

/-! ### Modules over an exterior algebra -/

/-- A nonzero left ideal of the exterior algebra of a finite-dimensional vector space contains the top power. -/
private theorem mem_of_mem_exteriorPower_finrank {K B : Type*} [Field K] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] {I : Ideal (ExteriorAlgebra K B)} (hI : I ≠ ⊥) {ω : ExteriorAlgebra K B}
    (hω : ω ∈ ⋀[K]^(Module.finrank K B) B) : ω ∈ I := by
  obtain ⟨a, haI, ha⟩ := I.ne_bot_iff.1 hI
  -- The exterior algebra has the basis `e`, where `e s` is the ordered product of the vectors `b i` with `i ∈ s`.
  let b := Module.finBasis K B
  let e := b.ExteriorAlgebra
  -- The top exterior power is spanned by `e univ`, so it suffices to find `e univ` in `I`.
  obtain ⟨r, rfl⟩ : ∃ r : K, r • e Finset.univ = ω :=
    ⟨∑ t, (b.exteriorPower _).repr ⟨ω, hω⟩ t, by
      simpa [Finset.sum_smul] using congrArg Subtype.val ((b.exteriorPower _).sum_repr ⟨ω, hω⟩)⟩
  refine I.smul_of_tower_mem r ?_
  -- Let `s` be minimal among the index sets with a nonzero coordinate of `a`.
  obtain ⟨s, hs⟩ := exists_minimal_of_wellFoundedLT (e.repr a · ≠ 0) (Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 ha))
  -- In `e sᶜ * a` only the term of `s` is left, because `e sᶜ * e t = 0` unless `t ⊆ s`.
  have hmul : e sᶜ * a = e.repr a s • (e sᶜ * e s) := by
    conv_lhs => rw [← e.sum_repr a, Finset.mul_sum]
    simp only [mul_smul_comm]
    exact Fintype.sum_eq_single s fun t hts ↦ smul_eq_zero.2 <| or_iff_not_imp_left.2 fun h0 ↦
      ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨sᶜ, rfl⟩ ⟨t, rfl⟩ fun h ↦
        hts (hs.eq_of_le h0 (disjoint_compl_left_iff.1 h))
  -- Up to a nonzero factor this element of `I` is `e univ`.
  have h := I.mul_mem_left (e sᶜ) haI
  rw [hmul, I.smul_mem_iff hs.prop, ExteriorAlgebra.basis_mul_of_disjoint b ⟨sᶜ, rfl⟩ ⟨s, rfl⟩ disjoint_compl_left] at h
  simpa using h

/-- Let `B` be a vector space of dimension `n`. A module of dimension at most `2ⁿ` over the exterior algebra of `B` on
which the top exterior power does not act as zero is free of rank one. Used for Theorem 9.12. -/
theorem nonempty_linearEquiv_exteriorAlgebra {K B J : Type*} [Field K] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] [AddCommGroup J] [Module K J] [FiniteDimensional K J] [Module (ExteriorAlgebra K B) J]
    [IsScalarTower K (ExteriorAlgebra K B) J] (hdim : Module.finrank K J ≤ 2 ^ Module.finrank K B)
    (htop : ∃ ω ∈ ⋀[K]^(Module.finrank K B) B, ∃ x : J, ω • x ≠ 0) :
    Nonempty (J ≃ₗ[ExteriorAlgebra K B] ExteriorAlgebra K B) := by
  obtain ⟨ω, hω, x, hx⟩ := htop
  let f := LinearMap.toSpanSingleton (ExteriorAlgebra K B) J x
  -- The kernel of `a ↦ a • x` is a left ideal that does not contain `ω`, so it is zero.
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.1 (by_contra fun h ↦ hx (LinearMap.mem_ker.1 (mem_of_mem_exteriorPower_finrank h hω)))
  -- The exterior algebra has dimension `2 ^ n`, so the map is surjective too.
  have hsurj : Function.Surjective (f.restrictScalars K) := by
    refine LinearMap.range_eq_top.1 (Submodule.eq_of_le_of_finrank_le le_top ?_)
    rwa [finrank_top, LinearMap.finrank_range_of_inj (f := f.restrictScalars K) hinj,
      TauCeti.ExteriorAlgebra.finrank_eq_two_pow]
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

/-! ### Binary forms -/

/-- A homogeneous binary form of degree `d` that vanishes at more than `d` points of `ℙ¹(K)` is zero. -/
private theorem exists_smul_eq_of_eval_eq_eq_zero {K : Type*} [Field K] {d : ℕ} {F : MvPolynomial (Fin 2) K}
    (hF : F.IsHomogeneous d) (S : Finset (Projectivization K (Fin 2 → K))) (hS : d < S.card)
    (h : ∀ x ∈ S, eval x.rep F = 0) : F = 0 := by
  classical
  let P : Polynomial K := aeval ![Polynomial.X, 1] F
  have hμd (μ : Fin 2 →₀ ℕ) (hμ : μ ∈ F.support) : μ 0 + μ 1 = d := by
    have hw := hF (mem_support_iff.1 hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simpa using hw
  have hP_eq : P = ∑ μ ∈ F.support, Polynomial.monomial (μ 0) (F.coeff μ) := by
    change aeval ![Polynomial.X, 1] F = _
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hP_coeff (k : ℕ) : P.coeff k = ∑ μ ∈ F.support, if μ 0 = k then F.coeff μ else 0 := by
    change Polynomial.lcoeff K k P = _
    rw [hP_eq, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [Finsupp.single_apply, eq_comm]
  have hP_gt (k : ℕ) (hk : d < k) : P.coeff k = 0 := by
    rw [hP_coeff]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have := hμd μ hμ
    have hne : μ 0 ≠ k := by omega
    simp [hne]
  have hP_deg : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 hP_gt
  have hP_top : P.coeff d = eval ![1, 0] F := by
    rw [hP_coeff]
    conv_rhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hd := hμd μ hμ
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    by_cases h0 : μ 0 = d
    · have h1 : μ 1 = 0 := by omega
      simp [h0, h1]
    · have h1 : μ 1 ≠ 0 := by omega
      simp [h0, zero_pow h1]
  have hP_eval (t : K) : Polynomial.eval t P = eval ![t, 1] F := by
    change Polynomial.aeval t (aeval ![Polynomial.X, 1] F) = aeval ![t, 1] F
    rw [← AlgHom.comp_apply]
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) F
    fin_cases i <;> simp
  by_contra hF0
  have hP0 : P ≠ 0 := by
    intro hP0
    obtain ⟨μ, hμ⟩ := support_nonempty.2 hF0
    have hc := congrArg (fun q : Polynomial K ↦ q.coeff (μ 0)) hP0
    rw [Polynomial.coeff_zero, hP_coeff] at hc
    rw [Finset.sum_eq_single μ] at hc
    · exact (mem_support_iff.1 hμ) (by simpa using hc)
    · intro ν hν hνμ
      have h0ne : ν 0 ≠ μ 0 := fun h0 ↦ hνμ <| by
        have h1 : ν 1 = μ 1 := by have := hμd μ hμ; have := hμd ν hν; omega
        ext i
        fin_cases i
        · exact h0
        · exact h1
      simp [h0ne]
    · intro hnot
      exact False.elim (hnot hμ)
  let S₁ := S.filter fun x ↦ x.rep 1 ≠ 0
  let S₀ := S.filter fun x ↦ ¬ x.rep 1 ≠ 0
  have hcard_split : S₁.card + S₀.card = S.card := Finset.card_filter_add_card_filter_not _
  let t : Projectivization K (Fin 2 → K) → K := fun x ↦ x.rep 0 / x.rep 1
  have ht_inj : Set.InjOn t S₁ := by
    intro x hx y hy hxy
    have hx1 : x.rep 1 ≠ 0 := (Finset.mem_filter.1 hx).2
    have hy1 : y.rep 1 ≠ 0 := (Finset.mem_filter.1 hy).2
    have hscale : (x.rep 1 / y.rep 1) • y.rep = x.rep := by
      ext i
      fin_cases i
      · change (x.rep 1 / y.rep 1) * y.rep 0 = x.rep 0
        have : x.rep 0 / x.rep 1 = y.rep 0 / y.rep 1 := hxy
        calc (x.rep 1 / y.rep 1) * y.rep 0 = x.rep 1 * (y.rep 0 / y.rep 1) := by ring
          _ = x.rep 1 * (x.rep 0 / x.rep 1) := by rw [← this]
          _ = x.rep 0 := mul_div_cancel₀ _ hx1
      · change (x.rep 1 / y.rep 1) * y.rep 1 = x.rep 1
        exact div_mul_cancel₀ _ hy1
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨x.rep 1 / y.rep 1, hscale⟩
  have ht_roots : (S₁.image t).val ⊆ P.roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
    have hx1 : x.rep 1 ≠ 0 := (Finset.mem_filter.1 hx).2
    have hrep : x.rep = x.rep 1 • ![t x, 1] := by
      ext i
      fin_cases i <;> simp [t, mul_div_cancel₀ _ hx1]
    have hev := h x hxS
    rw [hrep, hF.eval_smul] at hev
    have ht0 : eval ![t x, 1] F = 0 := (mul_eq_zero.1 hev).resolve_left (pow_ne_zero d hx1)
    exact (Polynomial.mem_roots hP0).2 (by rw [Polynomial.IsRoot, hP_eval, ht0])
  have hS1_le : S₁.card ≤ P.natDegree := by
    rw [← Finset.card_image_of_injOn ht_inj]
    exact Polynomial.card_le_degree_of_subset_roots ht_roots
  by_cases hS0 : S₀.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS0
    have hrep0_ne (y : Projectivization K (Fin 2 → K)) (hy : y ∈ S₀) : y.rep 0 ≠ 0 := by
      have hy1 : y.rep 1 = 0 := not_not.1 (Finset.mem_filter.1 hy).2
      intro hy0
      refine y.rep_ne_zero ?_
      ext i
      fin_cases i
      · exact hy0
      · exact hy1
    have hS0_sub : S₀ ⊆ {x₀} := by
      intro y hy
      rw [Finset.mem_singleton]
      have hy1 : y.rep 1 = 0 := not_not.1 (Finset.mem_filter.1 hy).2
      have hx01 : x₀.rep 1 = 0 := not_not.1 (Finset.mem_filter.1 hx₀).2
      have hx00 : x₀.rep 0 ≠ 0 := hrep0_ne x₀ hx₀
      rw [← y.mk_rep, ← x₀.mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨y.rep 0 / x₀.rep 0, ?_⟩
      ext i
      fin_cases i
      · change (y.rep 0 / x₀.rep 0) * x₀.rep 0 = y.rep 0
        exact div_mul_cancel₀ _ hx00
      · change (y.rep 0 / x₀.rep 0) * x₀.rep 1 = y.rep 1
        simp [hx01, hy1]
    have hS0_card : S₀.card ≤ 1 := (Finset.card_le_card hS0_sub).trans (by simp)
    have htop0 : P.coeff d = 0 := by
      rw [hP_top]
      have hx0S : x₀ ∈ S := (Finset.mem_filter.1 hx₀).1
      have hx01 : x₀.rep 1 = 0 := not_not.1 (Finset.mem_filter.1 hx₀).2
      have hx00 : x₀.rep 0 ≠ 0 := hrep0_ne x₀ hx₀
      have hrep0 : x₀.rep = x₀.rep 0 • ![1, 0] := by
        ext i
        fin_cases i <;> simp [hx01]
      have hev := h x₀ hx0S
      rw [hrep0, hF.eval_smul] at hev
      exact (mul_eq_zero.1 hev).resolve_left (pow_ne_zero d hx00)
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine hP0 ?_
      ext k
      rw [Polynomial.coeff_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact htop0
      · exact hP_gt k hk_pos
    · have hP_deg' : P.natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
        by_cases hkd : k = d
        · exact hkd ▸ htop0
        · exact hP_gt k (by omega)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS0
    rw [hS0, Finset.card_empty, add_zero] at hcard_split
    omega

/-- Let `p` and `q` be nonzero binary forms of degrees `e` and `f` without a common factor, and let `M` and `H` be
binary forms of the same degrees. If `M q` and `H p` agree at more than `e + f` points of the projective line, then `(M,
H)` is a multiple of `(p, q)`. Used for Theorem 26.14. -/
theorem exists_smul_eq_of_eval_eq {K : Type*} [Field K] {e f : ℕ} {p q M H : MvPolynomial (Fin 2) K} (hp : p ≠ 0)
    (hq : q ≠ 0) (hpq : IsRelPrime p q) (hpe : p.IsHomogeneous e) (hqf : q.IsHomogeneous f) (hM : M.IsHomogeneous e)
    (hH : H.IsHomogeneous f) (S : Finset (Projectivization K (Fin 2 → K))) (hS : e + f < S.card)
    (h : ∀ x ∈ S, eval x.rep (M * q) = eval x.rep (H * p)) : ∃ c : K, M = c • p ∧ H = c • q := by
  have _ := hq
  have hHp : (H * p).IsHomogeneous (e + f) := Nat.add_comm f e ▸ hH.mul hpe
  have hF0 : M * q - H * p = 0 := exists_smul_eq_of_eval_eq_eq_zero ((hM.mul hqf).sub hHp) S hS fun x hx ↦ by
    simp [h x hx]
  have hMq : M * q = H * p := sub_eq_zero.1 hF0
  obtain ⟨r, hr⟩ : p ∣ M := hpq.dvd_of_dvd_mul_right ⟨H, hMq.trans (mul_comm H p)⟩
  have hMr : M = (r.coeff 0) • p := by
    calc M = homogeneousComponent e M := (homogeneousComponent_eq_self hM).symm
      _ = homogeneousComponent e (∑ i ∈ Finset.range (r.totalDegree + 1), p * homogeneousComponent i r) := by
          conv_lhs => rw [hr, ← sum_homogeneousComponent r, Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (r.totalDegree + 1), homogeneousComponent e (p * homogeneousComponent i r) :=
          map_sum _ _ _
      _ = homogeneousComponent e (p * homogeneousComponent 0 r) := by
          refine Finset.sum_eq_single 0 (fun i _ hi0 ↦ ?_) (by simp)
          rw [homogeneousComponent_of_mem (hpe.mul (homogeneousComponent_isHomogeneous i r))]
          simp [hi0]
      _ = p * homogeneousComponent 0 r := by
          rw [homogeneousComponent_of_mem (by simpa using hpe.mul (homogeneousComponent_isHomogeneous 0 r))]
          simp
      _ = (r.coeff 0) • p := by
          rw [homogeneousComponent_zero, mul_comm, smul_eq_C_mul]
  refine ⟨r.coeff 0, hMr, ?_⟩
  apply mul_right_cancel₀ hp
  calc H * p = M * q := hMq.symm
    _ = ((r.coeff 0) • p) * q := by rw [hMr]
    _ = ((r.coeff 0) • q) * p := by rw [smul_mul_assoc, mul_comm p q, ← smul_mul_assoc]

end Functoriality
