/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.RingTheory.MvPolynomial.DiagonalPairing
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.WeightFiltration
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# The Fischer form and free modules over polynomial rings

Let `k` be a field of characteristic zero, and let `R` be the ring of polynomials over `k` in finitely many variables.
Let `q s` be finitely many homogeneous polynomials in `R` with rational coefficients. This file gives a criterion for
`R` to be a free module over the polynomial ring in the `q s`, together with a canonical linear complement of the ideal
of the `q s`.

* `fischerForm` is the symmetric bilinear form on `R` which sends `f` and `g` to the constant term of `f(∂) g`. The
  adjoint of a linear substitution is the substitution by the transposed matrix (`fischerForm_linearSubst`).
* `isCompl_orthogonal_fischerForm`: the orthogonal complement `H` of the ideal of the `q s` is a linear complement of
  this ideal.
* `bijective_lsum_mulLeft_prod_pow`: suppose that for some weights of the variables the leading terms of the `q s` are
  multiples of products of two variables, and that all these variables are different. Then every polynomial is in a
  unique way a sum `∑ₐ q ^ a * h a` with coefficients `h a` in `H`.

## The proof

*Uniqueness.* The linear map that replaces the leading terms of the `q s` by the `q s` in all monomials is triangular,
hence bijective. It follows that a linear relation between the monomials in the `q s` is trivial if its coefficients lie
in a space that meets the ideal of the `q s` only in zero.

*Existence.* Over `ℚ` the Fischer form is positive definite. Therefore the ideal of the `q s` and its orthogonal
complement are complements of each other, and an induction on the degree gives the expansion.

Every graded complement of the ideal would do instead of `H`. The orthogonal complement has the advantage that it is
stable under all groups of linear substitutions that preserve the ideal and that are closed under the transposition of
matrices. Therefore no complete reducibility is needed in the application to the Gram quadrics of a symmetric form in
`Functoriality.Lemmas.BoundedWidth.Quadrics`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix MvPolynomial TauCeti TauCeti.MvPolynomial

namespace Functoriality

/-! ### The Fischer form -/

section Fischer

variable {σ k : Type*} [Field k]

variable (σ k) in
/-- The symmetric bilinear form on polynomials for which the monomials are orthogonal and `X ^ m` pairs with itself to
`m!`. So `fischerForm σ k f g` is the constant term of `f(∂) g`. -/
noncomputable def fischerForm : LinearMap.BilinForm k (MvPolynomial σ k) :=
  monomialDiagonalPairing fun m ↦ m.prod fun _ n ↦ (n.factorial : k)

/-- The Fischer form in terms of TauCeti's pairing with formal power series. -/
private theorem fischerForm_apply_eq_jetPairing (f g : MvPolynomial σ k) :
    fischerForm σ k f g = jetPairing f (g : MvPowerSeries σ k) :=
  (jetPairing_eq_monomialDiagonalPairing f g).symm

/-- The Fischer form is symmetric. -/
theorem fischerForm_isSymm : (fischerForm σ k).IsSymm := monomialDiagonalPairing_isSymm _

/-- For the Fischer form, the adjoint of a linear substitution is the substitution by the transposed matrix. -/
theorem fischerForm_linearSubst [Fintype σ] (A : Matrix σ σ k) (f g : MvPolynomial σ k) :
    fischerForm σ k f (linearSubst A g) = fischerForm σ k (linearSubst Aᵀ f) g := by
  rw [fischerForm_apply_eq_jetPairing, fischerForm_apply_eq_jetPairing, jetPairing_linearSubst]

/-- Forms of different degrees are orthogonal. -/
private theorem fischerForm_eq_zero_of_isHomogeneous {f g : MvPolynomial σ k} {m n : ℕ} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous n) (h : m ≠ n) : fischerForm σ k f g = 0 := by
  rw [fischerForm, monomialDiagonalPairing_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have h1 : d.degree = m := by
    by_contra h'
    exact (mem_support_iff.1 hd) (hf.coeff_eq_zero h')
  beta_reduce
  rw [hg.coeff_eq_zero (h1.trans_ne h), mul_zero, mul_zero]

variable [CharZero k]

/-- The application of a `ℚ`-linear form to all coefficients of a polynomial. -/
private noncomputable def mapCoeff (φ : k →ₗ[ℚ] ℚ) : MvPolynomial σ k →+ MvPolynomial σ ℚ where
  toFun f := .ofCoeff (f.coeff.mapRange φ φ.map_zero)
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp

/-- The definition of `mapCoeff`, evaluated. -/
private theorem coeff_mapCoeff (φ : k →ₗ[ℚ] ℚ) (f : MvPolynomial σ k) (m : σ →₀ ℕ) :
    (mapCoeff φ f).coeff m = φ (f.coeff m) := by
  simp [mapCoeff]

/-- The map `mapCoeff φ` is linear over the polynomials with rational coefficients. -/
private theorem mapCoeff_mul (φ : k →ₗ[ℚ] ℚ) (p : MvPolynomial σ ℚ) (f : MvPolynomial σ k) :
    mapCoeff φ (map (algebraMap ℚ k) p * f) = p * mapCoeff φ f := by
  classical
  ext m
  rw [coeff_mapCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_map, ← Algebra.smul_def, map_smul, coeff_mapCoeff, smul_eq_mul]

/-- The map `mapCoeff φ` is compatible with the Fischer forms. -/
private theorem fischerForm_mapCoeff (φ : k →ₗ[ℚ] ℚ) (p : MvPolynomial σ ℚ) (f : MvPolynomial σ k) :
    fischerForm σ ℚ p (mapCoeff φ f) = φ (fischerForm σ k (map (algebraMap ℚ k) p) f) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    have h : (a : k) * ((m.prod fun _ n ↦ (n.factorial : k)) * f.coeff m) =
        (a * m.prod fun _ n ↦ (n.factorial : ℚ)) • f.coeff m := by
      rw [Algebra.smul_def, map_mul, map_finsuppProd]
      simp [mul_assoc]
    simp only [fischerForm, monomialDiagonalPairing_monomial_left, map_monomial, coeff_mapCoeff, eq_ratCast]
    rw [h, map_smul, smul_eq_mul, mul_assoc]

variable {S : Type*} [Finite S] {q : S → MvPolynomial σ k}

/-- An ideal that is generated by polynomials with rational coefficients meets its orthogonal complement only in zero.
Over `ℚ` this holds because the Fischer form is positive definite. -/
private theorem eq_zero_of_orthogonal (hrat : ∀ s, q s ∈ Set.range (map (algebraMap ℚ k))) {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span (Set.range q)) (h : ∀ p ∈ Ideal.span (Set.range q), fischerForm σ k p f = 0) : f = 0 := by
  have := Fintype.ofFinite S
  choose p hp using hrat
  obtain rfl : (fun s ↦ map (algebraMap ℚ k) (p s)) = q := funext hp
  ext m
  rw [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  rw [← coeff_mapCoeff]
  suffices mapCoeff φ f = 0 by simp [this]
  -- `mapCoeff φ f` lies in the ideal over `ℚ` and is orthogonal to it
  have h1 : mapCoeff φ f ∈ Ideal.span (Set.range p) := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
    rw [map_sum]
    refine sum_mem fun s _ ↦ ?_
    rw [mul_comm, mapCoeff_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩)
  have h2 (x : MvPolynomial σ ℚ) (hx : x ∈ Ideal.span (Set.range p)) : fischerForm σ ℚ x (mapCoeff φ f) = 0 := by
    rw [fischerForm_mapCoeff, h, map_zero]
    have := Ideal.mem_map_of_mem (map (algebraMap ℚ k)) hx
    rwa [Ideal.map_span, ← Set.range_comp] at this
  by_contra hne
  have := jetPairing_self_pos hne
  rw [← fischerForm_apply_eq_jetPairing, h2 _ h1] at this
  exact this.false

omit [CharZero k] [Finite S] in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- An ideal that is generated by homogeneous polynomials is homogeneous. -/
private theorem homogeneousComponent_mem_span (hq : ∀ s, ∃ n, (q s).IsHomogeneous n) {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span (Set.range q)) (d : ℕ) : homogeneousComponent d f ∈ Ideal.span (Set.range q) := by
  refine homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ ?_) hf d
  rintro _ ⟨s, rfl⟩
  exact hq s

variable [Finite σ]

/-- Let an ideal be generated by homogeneous polynomials with rational coefficients. Every form is the sum of a form
that is orthogonal to the ideal and a form in the ideal, all of the same degree. -/
private theorem exists_add_of_isHomogeneous (hrat : ∀ s, q s ∈ Set.range (map (algebraMap ℚ k)))
    (hq : ∀ s, ∃ n, (q s).IsHomogeneous n) {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∃ x ∈ Ideal.span (Set.range q), x.IsHomogeneous d ∧
      ∃ y ∈ (fischerForm σ k).orthogonal ((Ideal.span (Set.range q)).restrictScalars k), f = y + x := by
  have : Module.Finite k (homogeneousSubmodule σ k d) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ d)
  let I : Submodule k (MvPolynomial σ k) := (Ideal.span (Set.range q)).restrictScalars k
  let B := (fischerForm σ k).restrict (homogeneousSubmodule σ k d)
  let W := I.comap (homogeneousSubmodule σ k d).subtype
  have hB (p : MvPolynomial σ k) (x : homogeneousSubmodule σ k d) :
      fischerForm σ k p x = fischerForm σ k (homogeneousComponent d p) x := by
    conv_lhs => rw [← sum_homogeneousComponent p, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single d (fun e _ he ↦ fischerForm_eq_zero_of_isHomogeneous
      (homogeneousComponent_isHomogeneous e p) x.2 he)]
    intro hd
    rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero, LinearMap.zero_apply]
  -- in degree `d`, orthogonality to the ideal can be tested in degree `d`
  have hW (x : homogeneousSubmodule σ k d) (hx : x ∈ B.orthogonal W) :
      (x : MvPolynomial σ k) ∈ (fischerForm σ k).orthogonal I := by
    intro p hp
    have := hx ⟨homogeneousComponent d p, homogeneousComponent_isHomogeneous d p⟩
      (homogeneousComponent_mem_span hq hp d)
    exact (hB p x).trans this
  have hdis : Disjoint W (B.orthogonal W) := Submodule.disjoint_def.2 fun x hx hx' ↦
    Subtype.ext (eq_zero_of_orthogonal hrat hx fun p hp ↦ hW x hx' p hp)
  have hcompl := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    ((fischerForm_isSymm.restrict _).isRefl)).2 hdis
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hcompl.codisjoint.eq_top.ge (Submodule.mem_top (x := ⟨f, hf⟩)))
  exact ⟨x, hx, x.2, y, hW y hy, by rw [add_comm]; exact (congrArg Subtype.val hxy).symm⟩

/-- **The orthogonal complement of a homogeneous ideal.** Let an ideal be generated by finitely many homogeneous
polynomials with rational coefficients. Its orthogonal complement for the Fischer form is a linear complement of the
ideal. -/
theorem isCompl_orthogonal_fischerForm (hrat : ∀ s, q s ∈ Set.range (map (algebraMap ℚ k)))
    (hq : ∀ s, ∃ n, (q s).IsHomogeneous n) :
    IsCompl ((fischerForm σ k).orthogonal ((Ideal.span (Set.range q)).restrictScalars k))
      ((Ideal.span (Set.range q)).restrictScalars k) := by
  refine ⟨Submodule.disjoint_def.2 fun f hf hf' ↦ eq_zero_of_orthogonal hrat hf' fun p hp ↦ hf p hp, ?_⟩
  rw [codisjoint_iff_le_sup]
  intro f _
  rw [← sum_homogeneousComponent f]
  refine sum_mem fun d _ ↦ ?_
  obtain ⟨x, hx, -, y, hy, hxy⟩ := exists_add_of_isHomogeneous hrat hq (homogeneousComponent_isHomogeneous d f)
  rw [hxy]
  exact Submodule.add_mem_sup hy hx

end Fischer

/-! ### Polynomials with leading terms in disjoint pairs of variables -/

section Triangular

variable {σ S k : Type*} [Field k]

/-- The exponent of the monomial `∏ₛ (X_{u s} X_{v s}) ^ b s`. -/
private noncomputable def pairExp (u v : S → σ) : (S →₀ ℕ) →+ (σ →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom u + Finsupp.mapDomain.addMonoidHom v

/-- The largest `b` such that the monomial with the exponent `pairExp u v b` divides `X ^ m`. -/
private noncomputable def pairPart [Finite S] (u v : S → σ) (m : σ →₀ ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s ↦ min (m (u s)) (m (v s))

variable {u v : S → σ}

/-- The definition of `pairExp`, evaluated. -/
private theorem pairExp_apply (b : S →₀ ℕ) (i : σ) :
    pairExp u v b i = b.mapDomain u i + b.mapDomain v i := rfl

/-- The exponent of the variable `X_{u s}`. -/
private theorem pairExp_left (huv : Function.Injective (Sum.elim u v)) (b : S →₀ ℕ) (s : S) :
    pairExp u v b (u s) = b s := by
  obtain ⟨hu, -, h⟩ := Sum.elim_injective.1 huv
  rw [pairExp_apply, Finsupp.mapDomain_apply_of_injective hu,
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨t, ht⟩ ↦ h s t ht.symm, add_zero]

/-- The exponent of the variable `X_{v s}`. -/
private theorem pairExp_right (huv : Function.Injective (Sum.elim u v)) (b : S →₀ ℕ) (s : S) :
    pairExp u v b (v s) = b s := by
  obtain ⟨-, hv, h⟩ := Sum.elim_injective.1 huv
  rw [pairExp_apply, Finsupp.mapDomain_apply_of_injective hv,
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨t, ht⟩ ↦ h t s ht, zero_add]

/-- Multiplication by the monomial with the exponent `pairExp u v b` adds `b` to `pairPart`. -/
private theorem pairPart_add [Finite S] (huv : Function.Injective (Sum.elim u v)) (m : σ →₀ ℕ) (b : S →₀ ℕ) :
    pairPart u v (m + pairExp u v b) = pairPart u v m + b := by
  ext s
  simp [pairPart, pairExp_left huv, pairExp_right huv, min_add_add_right]

/-- The monomial with the exponent `pairExp u v (pairPart u v m)` divides `X ^ m`. -/
private theorem pairExp_pairPart_le [Finite S] (huv : Function.Injective (Sum.elim u v)) (m : σ →₀ ℕ) :
    pairExp u v (pairPart u v m) ≤ m := by
  intro i
  by_cases hu : i ∈ Set.range u
  · obtain ⟨s, rfl⟩ := hu
    simp [pairExp_left huv, pairPart]
  by_cases hv : i ∈ Set.range v
  · obtain ⟨s, rfl⟩ := hv
    simp [pairExp_right huv, pairPart]
  simp [pairExp_apply, Finsupp.mapDomain_of_notMem_range _ _ hu, Finsupp.mapDomain_of_notMem_range _ _ hv]

/-- The polynomial `f` is `a X ^ m` plus terms of smaller weight. -/
private def Lead (w : σ → ℕ) (f : MvPolynomial σ k) (m : σ →₀ ℕ) (a : k) : Prop :=
  f - monomial m a ∈ weightFiltrationLT k w (Finsupp.weight w m)

variable {w : σ → ℕ}

/-- The weight of a polynomial is the weight of its leading term. -/
private theorem Lead.mem {f : MvPolynomial σ k} {m : σ →₀ ℕ} {a : k} (h : Lead w f m a) :
    f ∈ weightFiltration k w (Finsupp.weight w m) := by
  have := add_mem (weightFiltrationLT_le_weightFiltration _ h) (monomial_mem_weightFiltration_iff.2 (.inl le_rfl) :
    monomial m a ∈ weightFiltration k w (Finsupp.weight w m))
  simpa using this

/-- Weights add up in products. -/
private theorem mul_mem_weightFiltrationLT {f g : MvPolynomial σ k} {a b : ℕ} (hf : f ∈ weightFiltrationLT k w a)
    (hg : g ∈ weightFiltration k w b) : f * g ∈ weightFiltrationLT k w (a + b) := by
  classical
  rw [mem_weightFiltrationLT_iff] at hf ⊢
  rw [mem_weightFiltration_iff] at hg
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul f g hm)
  rw [map_add]
  have := hf x hx
  have := hg y hy
  omega

/-- The leading term of a product. -/
private theorem Lead.mul {f g : MvPolynomial σ k} {m n : σ →₀ ℕ} {a b : k} (hf : Lead w f m a) (hg : Lead w g n b) :
    Lead w (f * g) (m + n) (a * b) := by
  have h : f * g - monomial (m + n) (a * b) = (f - monomial m a) * g + (g - monomial n b) * monomial m a := by
    rw [← monomial_mul_monomial]; ring
  rw [Lead, h, map_add]
  refine add_mem (mul_mem_weightFiltrationLT hf hg.mem) ?_
  rw [add_comm]
  exact mul_mem_weightFiltrationLT hg (monomial_mem_weightFiltration_iff.2 (.inl le_rfl))

/-- A monomial is its own leading term. -/
private theorem lead_monomial (m : σ →₀ ℕ) (a : k) : Lead w (monomial m a) m a := by simp [Lead]

/-- The leading term of a power. -/
private theorem Lead.pow {f : MvPolynomial σ k} {m : σ →₀ ℕ} {a : k} (h : Lead w f m a) (n : ℕ) :
    Lead w (f ^ n) (n • m) (a ^ n) := by
  induction n with
  | zero => simpa using lead_monomial (w := w) (0 : σ →₀ ℕ) (1 : k)
  | succ n ih => simpa [pow_succ, succ_nsmul] using ih.mul h

/-- The coefficient of the leading monomial. -/
private theorem Lead.coeff_self {f : MvPolynomial σ k} {m : σ →₀ ℕ} {a : k} (h : Lead w f m a) : f.coeff m = a := by
  classical
  by_contra hne
  refine lt_irrefl _ (mem_weightFiltrationLT_iff.1 h m ?_)
  rw [mem_support_iff]
  simpa [sub_eq_zero] using hne

/-- The other monomials that are not smaller than the leading monomial do not occur. -/
private theorem Lead.coeff_eq_zero {f : MvPolynomial σ k} {m n : σ →₀ ℕ} {a : k} (h : Lead w f m a) (hne : n ≠ m)
    (hn : Finsupp.weight w m ≤ Finsupp.weight w n) : f.coeff n = 0 := by
  classical
  by_contra hne'
  refine hn.not_gt (mem_weightFiltrationLT_iff.1 h n ?_)
  rw [mem_support_iff]
  simpa [coeff_monomial, hne] using hne'

variable {q : S → MvPolynomial σ k} {c : S → k}

/-- The leading term of a product of powers of the `q s`. -/
private theorem lead_prod (hq : ∀ s, Lead w (q s) (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) (c s))
    (hc : ∀ s, c s ≠ 0) (b : S →₀ ℕ) : ∃ a ≠ 0, Lead w (b.prod fun s n ↦ q s ^ n) (pairExp u v b) a := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, by simpa using lead_monomial (w := w) (0 : σ →₀ ℕ) (1 : k)⟩
  | add x y hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [Finsupp.prod_add_index' (by simp) fun s ↦ pow_add (q s), map_add]
    exact hx.mul hy
  | single s n =>
    refine ⟨c s ^ n, pow_ne_zero n (hc s), ?_⟩
    have h : pairExp u v (Finsupp.single s n) = n • (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) := by
      simp [pairExp]
    rw [Finsupp.prod_single_index (by simp), h]
    exact (hq s).pow n

variable [Finite S]

variable (u v q) in
/-- The linear map that replaces as many factors `X_{u s} X_{v s}` of every monomial as possible by `q s`. -/
private noncomputable def substPairs : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (basisMonomials σ k).constr k fun m ↦
    ((pairPart u v m).prod fun s n ↦ q s ^ n) * monomial (m - pairExp u v (pairPart u v m)) 1

/-- The definition of `substPairs`, evaluated. -/
private theorem substPairs_monomial (m : σ →₀ ℕ) : substPairs u v q (monomial m 1) =
    ((pairPart u v m).prod fun s n ↦ q s ^ n) * monomial (m - pairExp u v (pairPart u v m)) 1 := by
  simpa [substPairs] using (basisMonomials σ k).constr_basis k (fun m ↦
    ((pairPart u v m).prod fun s n ↦ q s ^ n) * monomial (m - pairExp u v (pairPart u v m)) 1) m

/-- The map `substPairs` multiplies the leading monomial by a constant. -/
private theorem lead_substPairs (huv : Function.Injective (Sum.elim u v))
    (hq : ∀ s, Lead w (q s) (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) (c s)) (hc : ∀ s, c s ≠ 0)
    (m : σ →₀ ℕ) : ∃ a ≠ 0, Lead w (substPairs u v q (monomial m 1)) m a := by
  obtain ⟨a, ha, h⟩ := lead_prod hq hc (pairPart u v m)
  refine ⟨a, ha, ?_⟩
  have := h.mul (lead_monomial (w := w) (m - pairExp u v (pairPart u v m)) 1)
  rwa [add_tsub_cancel_of_le (pairExp_pairPart_le huv m), mul_one, ← substPairs_monomial] at this

/-- The map `substPairs` is injective, because it is triangular. -/
private theorem substPairs_injective (huv : Function.Injective (Sum.elim u v))
    (hq : ∀ s, Lead w (q s) (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) (c s)) (hc : ∀ s, c s ≠ 0) :
    Function.Injective (substPairs u v q) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w) (support_nonempty.2 hne)
  obtain ⟨a, ha, h⟩ := lead_substPairs huv hq hc m
  have hsum : (substPairs u v q f).coeff m = f.coeff m * a := by
    have h' (n : σ →₀ ℕ) : substPairs u v q (monomial n (f.coeff n)) =
        f.coeff n • substPairs u v q (monomial n 1) := by
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    simp_rw [h']
    rw [Finset.sum_eq_single_of_mem m hm]
    · simp [h.coeff_self]
    · intro n hn hnm
      obtain ⟨b, -, h'⟩ := lead_substPairs huv hq hc n
      simp [h'.coeff_eq_zero hnm.symm (hmax n hn)]
  rw [hf] at hsum
  simp only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply, zero_eq_mul] at hsum
  exact hsum.elim (mem_support_iff.1 hm) ha

/-- The map `substPairs` is surjective, because it is triangular. -/
private theorem substPairs_surjective (huv : Function.Injective (Sum.elim u v))
    (hq : ∀ s, Lead w (q s) (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) (c s)) (hc : ∀ s, c s ≠ 0) :
    Function.Surjective (substPairs u v q) := by
  have h (N : ℕ) : weightFiltrationLT k w N ≤ LinearMap.range (substPairs u v q) := by
    induction N with
    | zero => simp
    | succ N ih =>
      intro f hf
      rw [f.as_sum]
      refine sum_mem fun m hm ↦ ?_
      have hmN := mem_weightFiltrationLT_iff.1 hf m hm
      obtain ⟨a, ha, h⟩ := lead_substPairs huv hq hc m
      have hlow : substPairs u v q (monomial m 1) - monomial m a ∈ weightFiltrationLT k w N := by
        refine mem_weightFiltrationLT_iff.2 fun n hn ↦ ?_
        have := mem_weightFiltrationLT_iff.1 h n hn
        omega
      have h2 := sub_mem (LinearMap.mem_range_self (substPairs u v q) (monomial m 1)) (ih hlow)
      rw [sub_sub_cancel] at h2
      have h3 := Submodule.smul_mem _ (f.coeff m * a⁻¹) h2
      simpa [smul_monomial, ha] using h3
  intro f
  refine h (weightedTotalDegree w f + 1) ?_
  rw [weightFiltrationLT_succ]
  exact mem_weightFiltration_iff_weightedTotalDegree_le.2 le_rfl

/-- The map `substPairs` turns products of the `X_{u s} X_{v s}` into products of the `q s`. -/
private theorem substPairs_monomial_mul (huv : Function.Injective (Sum.elim u v)) (b : S →₀ ℕ)
    (f : MvPolynomial σ k) : substPairs u v q (monomial (pairExp u v b) 1 * f) =
      (b.prod fun s n ↦ q s ^ n) * substPairs u v q f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]
  | monomial m a =>
    have h : m + pairExp u v b - pairExp u v (pairPart u v m + b) = m - pairExp u v (pairPart u v m) := by
      rw [map_add, add_tsub_add_eq_tsub_right]
    have h' : substPairs u v q (monomial (pairExp u v b) 1 * monomial m 1) =
        (b.prod fun s n ↦ q s ^ n) * substPairs u v q (monomial m 1) := by
      rw [monomial_mul_monomial, one_mul, add_comm, substPairs_monomial, substPairs_monomial, pairPart_add huv, h,
        Finsupp.prod_add_index' (by simp) fun s ↦ pow_add (q s)]
      ring
    have ha : monomial m a = a • monomial m (1 : k) := by simp [smul_monomial]
    rw [ha, mul_smul_comm, map_smul, map_smul, h', mul_smul_comm]

/-- Let the leading terms of the polynomials `q s` be nonzero multiples of the products `X_{u s} X_{v s}` of pairwise
different variables. If a linear space `H` meets the ideal of the `q s` only in zero, then every linear relation
between the products of the `q s`, with coefficients in `H`, is trivial. -/
private theorem eq_zero_of_sum_eq_zero (huv : Function.Injective (Sum.elim u v))
    (hq : ∀ s, Lead w (q s) (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) (c s)) (hc : ∀ s, c s ≠ 0)
    {H : Submodule k (MvPolynomial σ k)} (hH : ∀ f ∈ H, f ∈ Ideal.span (Set.range q) → f = 0)
    (h : (S →₀ ℕ) →₀ MvPolynomial σ k) (hh : ∀ b, h b ∈ H)
    (h0 : h.sum (fun b f ↦ (b.prod fun s n ↦ q s ^ n) * f) = 0) : h = 0 := by
  classical
  have hinj := substPairs_injective (q := q) huv hq hc
  choose g hg using fun b ↦ substPairs_surjective (q := q) huv hq hc (h b)
  -- the relation, transported to a relation between monomials
  have hg0 : ∑ b ∈ h.support, monomial (pairExp u v b) 1 * g b = 0 := by
    refine hinj ?_
    rw [map_sum, map_zero, ← h0, Finsupp.sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [substPairs_monomial_mul huv, hg]
  suffices ∀ N : ℕ, ∀ b : S →₀ ℕ, b.degree = N → h b = 0 from Finsupp.ext fun b ↦ this _ b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rintro b rfl
  refine hH _ (hh b) ?_
  -- every monomial of `g b` is divisible by some `X_{u s} X_{v s}`
  have hpart (m : σ →₀ ℕ) (hm : m ∈ (g b).support) : pairPart u v m ≠ 0 := by
    intro hm0
    have hb : b ∈ h.support := by
      rw [Finsupp.mem_support_iff]
      intro hb
      have : g b = 0 := hinj (by rw [hg, hb, map_zero])
      simp [this] at hm
    have hcoeff := congrArg (fun f ↦ f.coeff (m + pairExp u v b)) hg0
    simp only [coeff_sum] at hcoeff
    rw [Finset.sum_eq_single_of_mem b hb, add_comm m, coeff_monomial_mul, one_mul] at hcoeff
    · exact mem_support_iff.1 hm (by simpa using hcoeff)
    intro b' hb' hne
    rw [coeff_monomial_mul']
    split_ifs with hle
    · have hle' : b' ≤ b := fun s ↦ by
        have h1 := hle (u s)
        have h2 := hle (v s)
        have h3 := DFunLike.congr_fun hm0 s
        simp only [_root_.add_apply, pairExp_left huv, pairExp_right huv] at h1 h2
        simp only [pairPart, Finsupp.equivFunOnFinite_symm_apply_apply, FunLike.coe_zero, Pi.zero_apply] at h3
        omega
      have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne hle' hne)
      have : g b' = 0 := hinj (by rw [hg, ih _ hlt b' rfl, map_zero])
      simp [this]
    · rfl
  rw [← hg b, (g b).as_sum, map_sum]
  refine sum_mem fun m hm ↦ ?_
  have ha : monomial m ((g b).coeff m) = (g b).coeff m • monomial m (1 : k) := by simp [smul_monomial]
  rw [ha, map_smul, substPairs_monomial]
  refine Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ ?_)
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 (hpart m hm)
  rw [Finsupp.prod]
  exact Ideal.mem_of_dvd _ ((dvd_pow_self _ hs).trans (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 hs)))
    (Ideal.subset_span ⟨s, rfl⟩)

end Triangular

/-! ### The criterion for free modules -/

section FreeModule

variable {σ S k : Type*} [Field k] {q : S → MvPolynomial σ k}

variable (q) in
/-- The linear map `h ↦ ∑ₐ q ^ a h a` from the finitely supported families of elements of `H`. -/
private noncomputable def expand (H : Submodule k (MvPolynomial σ k)) :
    ((S →₀ ℕ) →₀ H) →ₗ[k] MvPolynomial σ k :=
  Finsupp.lsum k fun a ↦ LinearMap.mulLeft k (a.prod fun s n ↦ q s ^ n) ∘ₗ H.subtype

/-- The range of `expand q H` is stable under the multiplication by the `q s`. -/
private theorem mul_mem_range_expand {H : Submodule k (MvPolynomial σ k)} (s : S) {f : MvPolynomial σ k}
    (hf : f ∈ LinearMap.range (expand q H)) : f * q s ∈ LinearMap.range (expand q H) := by
  obtain ⟨h, rfl⟩ := hf
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | single a h =>
    refine ⟨Finsupp.single (a + Finsupp.single s 1) h, ?_⟩
    simp only [expand, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply]
    rw [Finsupp.prod_add_index' (by simp) fun s ↦ pow_add (q s), Finsupp.prod_single_index (by simp), pow_one]
    ring

variable [CharZero k] [Finite S] [Finite σ]

/-- Let an ideal be generated by forms `q s` of positive degree with rational coefficients. The products of the `q s`
and the polynomials that are orthogonal to the ideal span the ring of polynomials. -/
private theorem expand_surjective (hrat : ∀ s, q s ∈ Set.range (map (algebraMap ℚ k)))
    (hq : ∀ s, ∃ n > 0, (q s).IsHomogeneous n) : Function.Surjective
      (expand q ((fischerForm σ k).orthogonal ((Ideal.span (Set.range q)).restrictScalars k))) := by
  have := Fintype.ofFinite S
  set H := (fischerForm σ k).orthogonal ((Ideal.span (Set.range q)).restrictScalars k)
  suffices h : ∀ d, ∀ f : MvPolynomial σ k, f.IsHomogeneous d → f ∈ LinearMap.range (expand q H) by
    intro f
    change f ∈ LinearMap.range _
    rw [← sum_homogeneousComponent f]
    exact sum_mem fun d _ ↦ h d _ (homogeneousComponent_isHomogeneous d f)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro f hf
  obtain ⟨x, hx, hxd, y, hy, rfl⟩ := exists_add_of_isHomogeneous hrat (fun s ↦ (hq s).imp fun _ h ↦ h.2) hf
  refine add_mem ⟨Finsupp.single 0 ⟨y, hy⟩, by simp [expand]⟩ ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx
  rw [← homogeneousComponent_eq_self hxd, ← hc, map_sum]
  refine sum_mem fun s _ ↦ ?_
  obtain ⟨n, hn, hqs⟩ := hq s
  rw [hqs.homogeneousComponent_mul_right]
  split_ifs with hnd
  · exact mul_mem_range_expand s (ih (d - n) (by omega) _ (homogeneousComponent_isHomogeneous _ _))
  · exact zero_mem _

/-- **A criterion for free modules over polynomial rings.** Let `q s` be finitely many homogeneous polynomials of
positive degree with rational coefficients, in finitely many variables. Suppose that for some weights `w` of the
variables the leading term of `q s` is a nonzero multiple of a product `X_{u s} X_{v s}`: all other terms have smaller
weight. Suppose also that the variables `X_{u s}` and `X_{v s}` are pairwise different. Let `H` be the orthogonal
complement of the ideal of the `q s` for the Fischer form. Then every polynomial is in a unique way a finite sum
`∑ₐ q ^ a * h a` with coefficients `h a` in `H`, over the exponents `a` of the monomials in the `q s`. In other words, a
linear basis of `H` is a basis of the ring of polynomials as a module over the polynomial ring in the `q s`. -/
theorem bijective_lsum_mulLeft_prod_pow (hrat : ∀ s, q s ∈ Set.range (map (algebraMap ℚ k)))
    (hq : ∀ s, ∃ n > 0, (q s).IsHomogeneous n) {u v : S → σ} (huv : Function.Injective (Sum.elim u v)) {w : σ → ℕ}
    (hlead : ∀ s, ∃ c ≠ 0, q s - monomial (Finsupp.single (u s) 1 + Finsupp.single (v s) 1) c ∈
      weightFiltrationLT k w (Finsupp.weight w (Finsupp.single (u s) 1 + Finsupp.single (v s) 1))) :
    Function.Bijective (Finsupp.lsum k fun a : S →₀ ℕ ↦ LinearMap.mulLeft k (a.prod fun s n ↦ q s ^ n) ∘ₗ
      ((fischerForm σ k).orthogonal ((Ideal.span (Set.range q)).restrictScalars k)).subtype) := by
  refine ⟨?_, expand_surjective hrat hq⟩
  rw [injective_iff_map_eq_zero]
  intro h h0
  choose c hc0 hc using hlead
  have hdis := (isCompl_orthogonal_fischerForm hrat fun s ↦ (hq s).imp fun _ h ↦ h.2).disjoint
  have := eq_zero_of_sum_eq_zero huv hc hc0
    (fun f hf hf' ↦ Submodule.disjoint_def.1 hdis f hf hf') (h.mapRange (Submodule.subtype _) (map_zero _))
    (fun b ↦ (h b).2) (by
      rw [Finsupp.sum_mapRange_index (by simp), ← h0]
      simp [Finsupp.sum])
  ext b : 2
  exact DFunLike.congr_fun this b

end FreeModule

end Functoriality
