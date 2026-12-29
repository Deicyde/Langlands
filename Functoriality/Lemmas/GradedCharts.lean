/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-!
# Charts of graded rings and polynomials of even degree

Let `A` be a ring that is graded by the natural numbers, and let `f` be a homogeneous element of positive degree `d`.
The chart `f ≠ 0` of the projective spectrum of `A` is the spectrum of the ring of all fractions `a / f ^ n`, where `a`
is homogeneous of degree `n d`. We show that this ring is the image of the Veronese subalgebra of `A`, that is, of all
sums of homogeneous elements whose degrees are divisible by `d`, in the quotient of `A` by `f - 1` (`awayEquivMap`). So
one may compute charts of weighted projective varieties by setting the coordinate `f` equal to one.

If `A` is a polynomial ring with its standard grading and `d` is two, then this Veronese subalgebra consists of all
sums of homogeneous polynomials of even degree. We show that these are the polynomials in the products of two variables
(`veronese_two_eq_adjoin`), and that they are the invariants of the simultaneous sign change of all variables if two is
not a zero divisor (`mem_veronese_two_iff`).

These results are used for Theorem 25.8, see the file `Functoriality.Lemmas.WeightedHypersurface`.
-/

@[expose] public section

open HomogeneousLocalization MvPolynomial TauCeti.GradedAlgebra

namespace Functoriality

variable {S : Type*} [CommRing S]

/-! ### Charts of graded rings -/

section Graded

variable {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B] {𝒜 : ℕ → Submodule S A} [GradedAlgebra 𝒜]
  {f : A} {d : ℕ}

/-- Let `f` be homogeneous of positive degree in a graded ring. If a homogeneous element `a` is a multiple of `f - 1`,
then it is annihilated by a power of `f`. -/
private theorem exists_pow_mul_eq_zero (hd : 0 < d) (hf : f ∈ 𝒜 d) {a : A} {m : ℕ} (ha : a ∈ 𝒜 m)
    (h : a ∈ Ideal.span {f - 1}) : ∃ k, f ^ k * a = 0 := by
  classical
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h
  -- compare the homogeneous components in the equation `b = f b - a`
  have hc (i : ℕ) : (DirectSum.decompose 𝒜 b i : A) =
      (if d ≤ i then f * DirectSum.decompose 𝒜 b (i - d) else 0) - if i = m then a else 0 := by
    have h₁ : b = f * b - a := by rw [← hb]; ring
    conv_lhs => rw [h₁, DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      DirectSum.coe_decompose_mul_of_left_mem _ _ hf]
    congr 1
    split_ifs with hi
    · rw [hi, DirectSum.decompose_of_mem_same _ ha]
    · rw [DirectSum.decompose_of_mem_ne _ ha (Ne.symm hi)]
  -- the components of degree less than `m` are zero
  have h₀ (i : ℕ) (hi : i < m) : (DirectSum.decompose 𝒜 b i : A) = 0 := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rw [hc, ite_eq_right hi.ne, sub_zero]
      split_ifs with hdi
      · rw [ih _ (by omega) (by omega), mul_zero]
      · rfl
  have h₂ (k : ℕ) : (DirectSum.decompose 𝒜 b (m + k * d) : A) = -(f ^ k * a) := by
    induction k with
    | zero =>
      rw [zero_mul, add_zero, hc, ite_eq_left rfl]
      split_ifs with hdi
      · rw [h₀ _ (by omega)]; simp
      · simp
    | succ k ih =>
      rw [hc, ite_eq_left (by lia), ite_eq_right (by lia), show m + (k + 1) * d - d = m + k * d by lia, ih]
      ring
  -- almost all components of `b` are zero
  obtain ⟨N, hN⟩ := (DirectSum.decompose 𝒜 b).support.exists_nat_subset_range
  refine ⟨N, neg_eq_zero.1 ((h₂ N).symm.trans ?_)⟩
  have : m + N * d ∉ (DirectSum.decompose 𝒜 b).support := fun h ↦ by
    have := Finset.mem_range.1 (hN h)
    nlinarith
  simpa using this

/-- The homomorphism from the ring of all fractions `a / f ^ n` that sends `a / f ^ n` to `φ a`, if `φ f = 1`. -/
private noncomputable def awayHom (𝒜 : ℕ → Submodule S A) [GradedAlgebra 𝒜] (φ : A →ₐ[S] B) (hφ : φ f = 1) :
    Away 𝒜 f →ₐ[S] B where
  __ := Away.lift 𝒜 φ.toRingHom (f := f) (by simp [hφ])
  commutes' r := (Away.lift_algebraMap _ _ (algebraMap S (𝒜 0) r)).trans (φ.commutes r)

/-- The formula for `awayHom`. -/
private theorem awayHom_mk (φ : A →ₐ[S] B) (hφ : φ f = 1) (hf : f ∈ 𝒜 d) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayHom 𝒜 φ hφ (.mk 𝒜 hf n a ha) = φ a := by
  have hu : (by simp [hφ] : IsUnit (φ.toRingHom f)).unit = 1 := Units.ext hφ
  exact (Away.lift_mk _ _ hf n a ha).trans (by rw [hu]; simp)

/-- The image of `awayHom` is the image of the Veronese subalgebra. -/
private theorem range_awayHom (φ : A →ₐ[S] B) (hφ : φ f = 1) (hf : f ∈ 𝒜 d) :
    (awayHom 𝒜 φ hφ).range = (veronese 𝒜 d).map φ := by
  refine le_antisymm ?_ (Subalgebra.map_le.2 (veronese_le_iff.2 fun k a ha ↦ ?_))
  · rintro _ ⟨z, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
    exact ⟨a, mem_veronese_of_mem (k := n) (by rwa [mul_comm]), (awayHom_mk φ hφ hf n a ha).symm⟩
  · exact ⟨.mk 𝒜 hf k a (by rwa [smul_eq_mul, mul_comm]), awayHom_mk φ hφ hf k a _⟩

/-- A homomorphism whose kernel is generated by `f - 1` sends `f` to one. -/
private theorem map_eq_one {φ : A →ₐ[S] B} (hφ : RingHom.ker φ.toRingHom = Ideal.span {f - 1}) : φ f = 1 := by
  have : f - 1 ∈ RingHom.ker φ.toRingHom := hφ ▸ Ideal.mem_span_singleton_self _
  exact sub_eq_zero.1 (by rwa [RingHom.mem_ker, map_sub, map_one] at this)

/-- **Charts of graded rings.** Let `𝒜` be an `ℕ`-graded algebra, let `f` be homogeneous of positive degree `d`, and let
`φ` be a homomorphism whose kernel is generated by `f - 1`. Then the ring of all fractions `a / f ^ n`, where `a` is
homogeneous of degree `n d`, is isomorphic to the image under `φ` of the Veronese subalgebra of all elements whose
components have degrees divisible by `d`. The isomorphism sends `a / f ^ n` to `φ a`, see `coe_awayEquivMap_mk`. Used
for Theorem 25.8. -/
@[no_expose] noncomputable def awayEquivMap (hd : 0 < d) (hf : f ∈ 𝒜 d) (φ : A →ₐ[S] B)
    (hφ : RingHom.ker φ.toRingHom = Ideal.span {f - 1}) : Away 𝒜 f ≃ₐ[S] (veronese 𝒜 d).map φ :=
  (AlgEquiv.ofInjective (awayHom 𝒜 φ (map_eq_one hφ)) <| (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
    rw [awayHom_mk] at hz
    exact (Away.mk_eq_zero_iff hf ha).2 (exists_pow_mul_eq_zero hd hf ha (hφ ▸ hz))).trans
  (Subalgebra.equivOfEq _ _ (range_awayHom φ (map_eq_one hφ) hf))

/-- The isomorphism `awayEquivMap` sends `a / f ^ n` to `φ a`. -/
@[simp]
theorem coe_awayEquivMap_mk (hd : 0 < d) (hf : f ∈ 𝒜 d) (φ : A →ₐ[S] B)
    (hφ : RingHom.ker φ.toRingHom = Ideal.span {f - 1}) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    (awayEquivMap hd hf φ hφ (.mk 𝒜 hf n a ha) : B) = φ a :=
  awayHom_mk φ (map_eq_one hφ) hf n a ha

end Graded

/-! ### Polynomials of even degree -/

section Even

variable {σ : Type*}

/-- A polynomial lies in the `d`-th Veronese subalgebra, that is, it is a sum of homogeneous polynomials whose degrees
are divisible by `d`, if and only if the degree of each of its monomials is divisible by `d`. -/
theorem mem_veronese_homogeneousSubmodule_iff {d : ℕ} {p : MvPolynomial σ S} :
    p ∈ veronese (homogeneousSubmodule σ S) d ↔ ∀ m, p.coeff m ≠ 0 → d ∣ m.degree := by
  refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
  · contrapose hm
    rw [mem_veronese] at h
    induction h using Submodule.iSup_induction' with
    | mem k q hq =>
      by_contra hc
      exact hm ⟨k, by rw [Finsupp.degree_eq_weight_one]; exact hq hc⟩
    | zero => rfl
    | add q r _ _ hq hr => simp [hq, hr]
  · rw [← sum_homogeneousComponent p]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : d ∣ i
    · obtain ⟨k, rfl⟩ := hi
      exact mem_veronese_of_mem (homogeneousComponent_mem _ _)
    · have (m) (hm : m ∈ p.support) : m.degree ≠ i := by
        rintro rfl
        exact hi (h m (mem_support_iff.1 hm))
      rw [homogeneousComponent_eq_zero' _ _ this]
      exact zero_mem _

/-- The sums of homogeneous polynomials of even degree are the polynomials in the products of two variables. This holds
over every commutative ring. Used for Theorem 25.8. -/
theorem veronese_two_eq_adjoin : veronese (homogeneousSubmodule σ S) 2 =
    Algebra.adjoin S (Set.range fun p : σ × σ ↦ (X p.1 * X p.2 : MvPolynomial σ S)) := by
  refine le_antisymm (fun p hp ↦ ?_) (Algebra.adjoin_le ?_)
  · -- a monomial of positive degree is the product of a variable and a monomial
    have hX (n : ℕ) (m : σ →₀ ℕ) (hm : m.degree = n + 1) : ∃ i m', m = .single i 1 + m' ∧ m'.degree = n := by
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h
        simp [show m = 0 from Finsupp.ext h] at hm
      have h : .single i 1 + (m - .single i 1) = m :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
      refine ⟨i, m - .single i 1, h.symm, ?_⟩
      rw [← h, map_add, Finsupp.degree_single] at hm
      omega
    have h (n : ℕ) (m : σ →₀ ℕ) (hm : m.degree = 2 * n) :
        monomial m (1 : S) ∈ Algebra.adjoin S (Set.range fun p : σ × σ ↦ (X p.1 * X p.2 : MvPolynomial σ S)) := by
      induction n generalizing m with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff m).1 hm]
        exact one_mem _
      | succ n ih =>
        obtain ⟨i, m₁, rfl, h₁⟩ := hX (2 * n + 1) m hm
        obtain ⟨j, m₂, rfl, h₂⟩ := hX (2 * n) m₁ h₁
        rw [← add_assoc, ← one_mul (1 : S), ← monomial_mul_monomial, ← one_mul (1 : S), ← monomial_mul_monomial,
          one_mul]
        exact mul_mem (Algebra.subset_adjoin ⟨(i, j), rfl⟩) (ih m₂ h₂)
    rw [p.as_sum]
    refine sum_mem fun m hm ↦ ?_
    obtain ⟨n, hn⟩ := mem_veronese_homogeneousSubmodule_iff.1 hp m (mem_support_iff.1 hm)
    rw [← mul_one (p.coeff m), ← smul_eq_mul, ← smul_monomial]
    exact Subalgebra.smul_mem _ (h n m hn) _
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact mem_veronese_of_mem (k := 1) ((isHomogeneous_X S i).mul (isHomogeneous_X S j))

/-- If two is not a zero divisor, then the sums of homogeneous polynomials of even degree are the polynomials that do
not change if the signs of all variables are changed. Used for Theorem 25.8. -/
theorem mem_veronese_two_iff (h₂ : (2 : S) ∈ nonZeroDivisors S) {p : MvPolynomial σ S} :
    p ∈ veronese (homogeneousSubmodule σ S) 2 ↔ aeval (fun i ↦ -X i) p = p := by
  have h (m : σ →₀ ℕ) : (aeval (fun i ↦ -X i : σ → MvPolynomial σ S) p).coeff m = (-1) ^ m.degree * p.coeff m := by
    induction p using MvPolynomial.induction_on' with
    | monomial n c =>
      have : aeval (fun i ↦ -X i : σ → MvPolynomial σ S) (monomial n c) = monomial n ((-1) ^ n.degree * c) := by
        have h₁ (i : σ) (k : ℕ) : (-X i : MvPolynomial σ S) ^ k = (-1) ^ k * X i ^ k := neg_pow _ _
        rw [aeval_monomial, monomial_eq, MvPolynomial.algebraMap_eq]
        simp only [Finsupp.prod, h₁, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, C_mul,
          C_pow, C_neg, C_1]
        ring
      classical
      rw [this, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    | add q r hq hr => simp [hq, hr, mul_add]
  rw [mem_veronese_homogeneousSubmodule_iff, MvPolynomial.ext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [h]
  rcases Nat.even_or_odd m.degree with hm | hm
  · simp [hm.neg_one_pow, hm.two_dvd]
  · have h₃ : -p.coeff m = p.coeff m ↔ p.coeff m = 0 := by
      refine ⟨fun h ↦ (mem_nonZeroDivisors_iff.1 h₂).1 _ ?_, fun h ↦ by simp [h]⟩
      linear_combination -h
    rw [hm.neg_one_pow, neg_one_mul, h₃]
    simp [hm.not_two_dvd_nat]

end Even

end Functoriality
