/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.GradedCharts
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Charts of a cubic hypersurface in a weighted projective space

Let `S` be a commutative ring and let `C` be a binary cubic form over `S`. Give the variables `p₋, p₊, x, y` the weight
one and the variables `l₋, l₊` the weight two. Then the equation

  `p₋ l₊ - p₊ l₋ = C(x, y)`

defines a hypersurface in the weighted projective space for these weights. Its open part `l₊ ≠ 0` is the spectrum of the
ring of all fractions `f / l₊ ^ n`, where `f` is weighted homogeneous of degree `2 n`. We show that this ring is the
polynomial ring in one variable `l₋` over the ring of polynomials of even degree in `p₊, x, y` (`plusChartEquiv`): set
`l₊ = 1` and solve the equation for `p₋`. In the same way, the coordinate ring of the open part `l₋ ≠ 0` is the
polynomial ring in `l₊` over the ring of polynomials of even degree in `p₋, x, y` (`minusChartEquiv`).

If two is not a zero divisor in `S`, then the polynomials of even degree in three variables are the invariants of the
simultaneous sign change of the variables (`mem_veronese_two_iff`). So each of the two charts is the product of an
affine line and the quotient of the three-dimensional affine space by the sign change. This is used for Theorem 25.8,
for the cubic form `C = b y ^ 3 + e x ^ 3` in characteristic three.
-/

@[expose] public section

open HomogeneousLocalization MvPolynomial TauCeti.GradedAlgebra

namespace Functoriality.WeightedHypersurface

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {S : Type*} [CommRing S]

/-! ### The hypersurface -/

/-- The weights of the coordinates `p₋, p₊, x, y, l₋, l₊`. -/
def weight : Fin 6 → ℕ := ![1, 1, 1, 1, 2, 2]

/-- The form `p₋ l₊ - p₊ l₋ - C(x, y)` in the coordinates `p₋, p₊, x, y, l₋, l₊`. -/
noncomputable def form (C : MvPolynomial (Fin 2) S) : MvPolynomial (Fin 6) S :=
  X 0 * X 5 - X 1 * X 4 - rename ![2, 3] C

/-- For a cubic form `C`, the form `p₋ l₊ - p₊ l₋ - C(x, y)` is weighted homogeneous of degree three. -/
theorem isWeightedHomogeneous_form {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) :
    (form C).IsWeightedHomogeneous weight 3 := by
  refine (((isWeightedHomogeneous_X S _ 0).mul (isWeightedHomogeneous_X S _ 5)).sub
    ((isWeightedHomogeneous_X S _ 1).mul (isWeightedHomogeneous_X S _ 4))).sub ?_
  exact IsWeightedHomogeneous.rename (w := 1) hC _ fun i ↦ by fin_cases i <;> rfl

/-- The homogeneous ideal of the hypersurface `p₋ l₊ - p₊ l₋ = C(x, y)` in the weighted projective space. -/
noncomputable def ideal {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) :
    HomogeneousIdeal (weightedHomogeneousSubmodule S weight) :=
  ⟨Ideal.span {form C}, Ideal.homogeneous_span _ _ fun _ h ↦
    h ▸ ⟨3, (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_form hC)⟩⟩

/-! ### The charts of the hypersurface -/

section Charts

variable (C : MvPolynomial (Fin 2) S)

/-- The parametrization of the affine part `l₊ = 1` of the hypersurface: the coordinates `p₋, p₊, x, y, l₋, l₊` are sent
to the polynomials `p₊ l₋ + C(x, y), p₊, x, y, l₋, 1` in `l₋` with coefficients in the polynomial ring in `p₊, x, y`. -/
noncomputable def plusChart : MvPolynomial (Fin 6) S →ₐ[S] Polynomial (MvPolynomial (Fin 3) S) :=
  aeval ![.C (X 0) * .X + .C (rename ![1, 2] C), .C (X 0), .C (X 1), .C (X 2), .X, 1]

/-- The parametrization of the affine part `l₋ = 1` of the hypersurface: the coordinates `p₋, p₊, x, y, l₋, l₊` are sent
to the polynomials `p₋, p₋ l₊ - C(x, y), x, y, 1, l₊` in `l₊` with coefficients in the polynomial ring in `p₋, x, y`. -/
noncomputable def minusChart : MvPolynomial (Fin 6) S →ₐ[S] Polynomial (MvPolynomial (Fin 3) S) :=
  aeval ![.C (X 0), .C (X 0) * .X - .C (rename ![1, 2] C), .C (X 1), .C (X 2), 1, .X]

/-- Both parametrizations send `C(x, y)` to itself. -/
private theorem aeval_rename_cubic (g : Fin 6 → Polynomial (MvPolynomial (Fin 3) S)) (h₂ : g 2 = .C (X 1))
    (h₃ : g 3 = .C (X 2)) : aeval g (rename ![2, 3] C) = .C (rename ![1, 2] C) := by
  have : g ∘ ![2, 3] = fun i ↦ Polynomial.CAlgHom (R := S) (X (![1, 2] i)) := by
    funext i
    fin_cases i
    · exact h₂
    · exact h₃
  rw [aeval_rename, this, rename_eq_aeval]
  exact (DFunLike.congr_fun (comp_aeval (fun i ↦ X (![1, 2] i)) (Polynomial.CAlgHom (R := S))) C).symm

/-- The parametrization of the affine part `l₊ = 1` satisfies the equation of the hypersurface. -/
private theorem plusChart_form : plusChart C (form C) = 0 := by
  have := aeval_rename_cubic C ![.C (X 0) * .X + .C (rename ![1, 2] C), .C (X 0), .C (X 1), .C (X 2), .X, 1] rfl rfl
  simp [plusChart, form, this]

/-- The parametrization of the affine part `l₋ = 1` satisfies the equation of the hypersurface. -/
private theorem minusChart_form : minusChart C (form C) = 0 := by
  have := aeval_rename_cubic C ![.C (X 0), .C (X 0) * .X - .C (rename ![1, 2] C), .C (X 1), .C (X 2), 1, .X] rfl rfl
  simp [minusChart, form, this]

/-- Let `φ` be a homomorphism that sends the equation of the hypersurface to zero and the coordinate `j` to one. If `φ`
has a section up to these two equations, then the induced homomorphism on the coordinate ring has the kernel generated
by the difference of the coordinate `j` and one. -/
private theorem ker_liftₐ {B : Type*} [CommRing B] [Algebra S B] (j : Fin 6) (φ : MvPolynomial (Fin 6) S →ₐ[S] B)
    (h₀ : ∀ a ∈ Ideal.span {form C}, φ a = 0) (h₁ : φ (X j) = 1) (ψ : B →ₐ[S] MvPolynomial (Fin 6) S)
    (h : ∀ m, ψ (φ (X m)) - X m ∈ Ideal.span {form C, X j - 1}) :
    RingHom.ker (Ideal.Quotient.liftₐ (Ideal.span {form C}) φ h₀).toRingHom =
      Ideal.span {Ideal.Quotient.mk _ (X j) - 1} := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp : φ p = 0 := hz
    -- `φ` is injective modulo the two equations
    have h₂ : (Ideal.Quotient.mkₐ S (Ideal.span {form C, X j - 1})).comp (ψ.comp φ) =
        Ideal.Quotient.mkₐ S _ := algHom_ext fun m ↦ Ideal.Quotient.eq.2 (h m)
    have h₃ : p ∈ Ideal.span {form C, X j - 1} :=
      Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [hp, eq_comm] using DFunLike.congr_fun h₂ p)
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h₃
    refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ b, ?_⟩
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (form C))]
    simp
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact (map_sub (Ideal.Quotient.liftₐ _ φ h₀) _ _).trans (sub_eq_zero.2 (h₁.trans (map_one _).symm))

/-- The polynomials in one variable over `S[z₁, z₂, z₃]` such that the degrees of all monomials of the coefficients are
congruent to `k` modulo two. -/
private def paritySubmodule (S : Type*) [CommRing S] (k : ZMod 2) :
    Submodule S (Polynomial (MvPolynomial (Fin 3) S)) where
  carrier := {P | ∀ n, P.coeff n ∈ weightedHomogeneousSubmodule S (1 : Fin 3 → ZMod 2) k}
  zero_mem' n := by simp
  add_mem' hP hQ n := by simpa using add_mem (hP n) (hQ n)
  smul_mem' c P hP n := by simpa using Submodule.smul_mem _ c (hP n)

/-- The parity of the degree is additive. -/
private instance : SetLike.GradedMonoid (paritySubmodule S) where
  one_mem n := by
    rw [Polynomial.coeff_one]
    split_ifs
    · exact isWeightedHomogeneous_one S _
    · exact zero_mem _
  mul_mem i j P Q hP hQ n := by
    rw [Polynomial.coeff_mul]
    exact sum_mem fun a _ ↦ IsWeightedHomogeneous.mul (hP a.1) (hQ a.2)

/-- The parity of a homogeneous polynomial. -/
private theorem C_mem_paritySubmodule {p : MvPolynomial (Fin 3) S} {n : ℕ} (hp : p.IsHomogeneous n) :
    Polynomial.C p ∈ paritySubmodule S n := fun m ↦ by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact IsWeightedHomogeneous.comp_weight (w := 1) hp (Nat.castAddMonoidHom (ZMod 2))
  · exact zero_mem _

/-- The variable of the outer polynomial ring is even. -/
private theorem X_mem_paritySubmodule : (Polynomial.X : Polynomial (MvPolynomial (Fin 3) S)) ∈ paritySubmodule S 0 :=
  fun m ↦ by
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isWeightedHomogeneous_one S _
    · exact zero_mem _

/-- The subring of all polynomials in one variable whose coefficients are polynomials of even degree. -/
private noncomputable abbrev evenSubalgebra (S : Type*) [CommRing S] :
    Subalgebra S (Polynomial (MvPolynomial (Fin 3) S)) :=
  (Polynomial.mapAlgHom (veronese (homogeneousSubmodule (Fin 3) S) 2).val).range

/-- The coefficients of a polynomial are of even degree if and only if its parity is zero. -/
private theorem mem_evenSubalgebra {P : Polynomial (MvPolynomial (Fin 3) S)} :
    P ∈ evenSubalgebra S ↔ P ∈ paritySubmodule S 0 := by
  have h (m : Fin 3 →₀ ℕ) : Finsupp.weight (1 : Fin 3 → ZMod 2) m = 0 ↔ 2 ∣ m.degree := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]
  refine Iff.trans ?_ (forall_congr' fun n ↦ (mem_veronese_homogeneousSubmodule_iff.trans <|
    forall_congr' fun m ↦ imp_congr_right fun _ ↦ (h m).symm))
  refine (Polynomial.lifts_iff_coeff_lifts (f := (veronese (homogeneousSubmodule (Fin 3) S) 2).val.toRingHom) P).trans
    (forall_congr' fun n ↦ ?_)
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

/-- Let `φ` be a homomorphism that preserves parities and sends the coordinate `i` of weight two to the variable `l` and
three coordinates of weight one to `z₁, z₂, z₃`. Then the image under `φ` of the Veronese subalgebra of the coordinate
ring of the hypersurface consists of all polynomials whose coefficients are polynomials of even degree. -/
private theorem map_liftₐ_veronese {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3)
    (φ : MvPolynomial (Fin 6) S →ₐ[S] Polynomial (MvPolynomial (Fin 3) S))
    (h₀ : ∀ a ∈ (ideal hC).toIdeal, φ a = 0)
    (h₁ : ∀ m, φ (X m) ∈ paritySubmodule S (weight m)) (i : Fin 6) (hi : weight i = 2)
    (h₂ : φ (X i) = Polynomial.X) (e : Fin 3 → Fin 6) (he : ∀ r, weight (e r) = 1)
    (h₃ : ∀ r, φ (X (e r)) = Polynomial.C (X r)) :
    (veronese (ideal hC).quotientGrading 2).map (Ideal.Quotient.liftₐ _ φ h₀) = evenSubalgebra S := by
  refine le_antisymm (Subalgebra.map_le.2 (veronese_le_iff.2 fun k a ha ↦ ?_)) ?_
  · obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ _).1 ha
    have h := IsWeightedHomogeneous.aeval_mem (𝒜 := paritySubmodule S)
      (hp.comp_weight (Nat.castAddMonoidHom (ZMod 2))) (g := φ ∘ X) h₁
    rw [← aeval_unique φ] at h
    have : φ p ∈ paritySubmodule S 0 := by simpa [show (2 : ZMod 2) = 0 from rfl] using h
    exact mem_evenSubalgebra.2 this
  · set M := (veronese (ideal hC).quotientGrading 2).map (Ideal.Quotient.liftₐ _ φ h₀)
    have hM {p : MvPolynomial (Fin 6) S} {k : ℕ} (hp : p.IsWeightedHomogeneous weight (2 * k)) :
        φ p ∈ M :=
      ⟨Ideal.Quotient.mk _ p, mem_veronese_of_mem (𝒜 := (ideal hC).quotientGrading)
        (mk_mem_quotientPiece _ _ hp), rfl⟩
    have hX : Polynomial.X ∈ M := h₂ ▸ hM (k := 1) (hi.symm ▸ isWeightedHomogeneous_X S weight i :)
    have hCM : veronese (homogeneousSubmodule (Fin 3) S) 2 ≤ M.comap Polynomial.CAlgHom :=
      veronese_le_iff.2 fun k a ha ↦ by
        have h : φ (rename e a) = Polynomial.CAlgHom (R := S) a := by
          have : (φ.comp (rename e)) = Polynomial.CAlgHom := algHom_ext fun r ↦ by simpa using h₃ r
          exact DFunLike.congr_fun this a
        change Polynomial.CAlgHom (R := S) a ∈ M
        exact h ▸ hM (IsWeightedHomogeneous.rename (w := 1) ha e he)
    rintro _ ⟨P, rfl⟩
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial n a =>
      have : Polynomial.mapAlgHom (veronese (homogeneousSubmodule (Fin 3) S) 2).val (Polynomial.monomial n a) =
          Polynomial.CAlgHom (R := S) (a : MvPolynomial (Fin 3) S) * Polynomial.X ^ n := by
        simp [Polynomial.C_mul_X_pow_eq_monomial]
      exact this ▸ mul_mem (hCM a.2) (pow_mem hX n)

/-- The isomorphism between a chart of the hypersurface and the polynomial ring in one variable over the ring of all
polynomials of even degree in three variables that is induced by a parametrization `φ` of the chart. -/
private noncomputable def chartEquiv {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) (j : Fin 6)
    (hj : weight j = 2) (φ : MvPolynomial (Fin 6) S →ₐ[S] Polynomial (MvPolynomial (Fin 3) S))
    (h₀ : ∀ a ∈ (ideal hC).toIdeal, φ a = 0)
    (hφ : RingHom.ker (Ideal.Quotient.liftₐ (ideal hC).toIdeal φ h₀).toRingHom =
      Ideal.span {Ideal.Quotient.mk _ (X j) - 1})
    (h : (veronese (ideal hC).quotientGrading 2).map (Ideal.Quotient.liftₐ _ φ h₀) = evenSubalgebra S) :
    Away (ideal hC).quotientGrading (Ideal.Quotient.mk (ideal hC).toIdeal (X j)) ≃ₐ[S]
      Polynomial (veronese (homogeneousSubmodule (Fin 3) S) 2) :=
  ((awayEquivMap two_pos (mk_mem_quotientPiece _ _ (hj ▸ isWeightedHomogeneous_X S weight j :)) _ hφ).trans
    (Subalgebra.equivOfEq _ _ h)).trans
    (AlgEquiv.ofInjective _ (Polynomial.map_injective _ Subtype.val_injective)).symm

/-- The isomorphism `chartEquiv` is given by the parametrization. -/
private theorem map_chartEquiv_mk {C : MvPolynomial (Fin 2) S} {hC : C.IsHomogeneous 3} {j : Fin 6}
    {hj : weight j = 2} {φ : MvPolynomial (Fin 6) S →ₐ[S] Polynomial (MvPolynomial (Fin 3) S)} {h₀ hφ h}
    (hX : Ideal.Quotient.mk _ (X j) ∈ (ideal hC).quotientGrading 2) {n : ℕ} {p : MvPolynomial (Fin 6) S}
    (hp : Ideal.Quotient.mk _ p ∈ (ideal hC).quotientGrading (n • 2)) :
    (chartEquiv hC j hj φ h₀ hφ h (.mk _ hX n _ hp)).map
      (veronese (homogeneousSubmodule (Fin 3) S) 2).val.toRingHom = φ p := by
  have h₁ := AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective
    (Polynomial.mapAlgHom (veronese (homogeneousSubmodule (Fin 3) S) 2).val)
    (Polynomial.map_injective _ Subtype.val_injective)) (Subalgebra.equivOfEq _ _ h (awayEquivMap two_pos hX _ hφ
      (.mk _ hX n _ hp)))
  exact (congrArg Subtype.val h₁).trans (coe_awayEquivMap_mk two_pos hX _ hφ _ _ _)

/-- The composition of the two renamings of the variables of `C`. -/
private theorem comp_eq (a : Fin 6) : (![a, 2, 3] ∘ ![1, 2] : Fin 2 → Fin 6) = ![2, 3] := by
  funext i
  fin_cases i <;> rfl

/-- A homomorphism that sends the equation of the hypersurface to zero vanishes on the ideal of the hypersurface. -/
private theorem forall_mem_ideal {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) {B : Type*}
    [CommRing B] [Algebra S B] {φ : MvPolynomial (Fin 6) S →ₐ[S] B} (h : φ (form C) = 0) :
    ∀ a ∈ (ideal hC).toIdeal, φ a = 0 := fun a ha ↦ by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, h, mul_zero]

/-- The parametrization of the affine part `l₊ = 1` has a section up to the equations of this part. -/
private theorem section_plusChart (m : Fin 6) :
    Polynomial.eval₂AlgHom (rename ![1, 2, 3]) (X 4) (fun _ ↦ Commute.all _ _) (plusChart C (X m)) - X m ∈
      Ideal.span {form C, X 5 - 1} := by
  rw [Ideal.mem_span_pair]
  fin_cases m
  · refine ⟨-1, X 0, ?_⟩
    simp [plusChart, form, rename_rename, comp_eq]
    ring
  · exact ⟨0, 0, by simp [plusChart]⟩
  · exact ⟨0, 0, by simp [plusChart]⟩
  · exact ⟨0, 0, by simp [plusChart]⟩
  · exact ⟨0, 0, by simp [plusChart]⟩
  · exact ⟨0, -1, by simp [plusChart]⟩

/-- The parametrization of the affine part `l₋ = 1` has a section up to the equations of this part. -/
private theorem section_minusChart (m : Fin 6) :
    Polynomial.eval₂AlgHom (rename ![0, 2, 3]) (X 5) (fun _ ↦ Commute.all _ _) (minusChart C (X m)) - X m ∈
      Ideal.span {form C, X 4 - 1} := by
  rw [Ideal.mem_span_pair]
  fin_cases m
  · exact ⟨0, 0, by simp [minusChart]⟩
  · refine ⟨1, X 1, ?_⟩
    simp [minusChart, form, rename_rename, comp_eq]
    ring
  · exact ⟨0, 0, by simp [minusChart]⟩
  · exact ⟨0, 0, by simp [minusChart]⟩
  · exact ⟨0, -1, by simp [minusChart]⟩
  · exact ⟨0, 0, by simp [minusChart]⟩

/-- The parametrization of the affine part `l₊ = 1` preserves parities. -/
private theorem plusChart_mem_paritySubmodule {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) (m : Fin 6) :
    plusChart C (X m) ∈ paritySubmodule S (weight m) := by
  have h₀ (r) : Polynomial.C (X r) ∈ paritySubmodule S 1 := by
    simpa using C_mem_paritySubmodule (S := S) (isHomogeneous_X S r)
  have h₁ : Polynomial.C (rename ![1, 2] C) ∈ paritySubmodule S 1 :=
    C_mem_paritySubmodule (n := 3) (hC.rename_isHomogeneous)
  have h₂ : Polynomial.C (X 0) * Polynomial.X ∈ paritySubmodule S 1 :=
    SetLike.mul_mem_graded (h₀ 0) X_mem_paritySubmodule
  fin_cases m
  · simpa [plusChart, weight] using add_mem h₂ h₁
  · simpa [plusChart, weight] using h₀ 0
  · simpa [plusChart, weight] using h₀ 1
  · simpa [plusChart, weight] using h₀ 2
  · simpa [plusChart, weight, show (2 : ZMod 2) = 0 from rfl] using X_mem_paritySubmodule
  · simpa [plusChart, weight, show (2 : ZMod 2) = 0 from rfl] using
      SetLike.GradedOne.one_mem (A := paritySubmodule S)

/-- The parametrization of the affine part `l₋ = 1` preserves parities. -/
private theorem minusChart_mem_paritySubmodule {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) (m : Fin 6) :
    minusChart C (X m) ∈ paritySubmodule S (weight m) := by
  have h₀ (r) : Polynomial.C (X r) ∈ paritySubmodule S 1 := by
    simpa using C_mem_paritySubmodule (S := S) (isHomogeneous_X S r)
  have h₁ : Polynomial.C (rename ![1, 2] C) ∈ paritySubmodule S 1 :=
    C_mem_paritySubmodule (n := 3) (hC.rename_isHomogeneous)
  have h₂ : Polynomial.C (X 0) * Polynomial.X ∈ paritySubmodule S 1 :=
    SetLike.mul_mem_graded (h₀ 0) X_mem_paritySubmodule
  fin_cases m
  · simpa [minusChart, weight] using h₀ 0
  · simpa [minusChart, weight] using sub_mem h₂ h₁
  · simpa [minusChart, weight] using h₀ 1
  · simpa [minusChart, weight] using h₀ 2
  · simpa [minusChart, weight, show (2 : ZMod 2) = 0 from rfl] using
      SetLike.GradedOne.one_mem (A := paritySubmodule S)
  · simpa [minusChart, weight, show (2 : ZMod 2) = 0 from rfl] using X_mem_paritySubmodule

/-- **The chart `l₊ ≠ 0`.** The ring of all fractions `f / l₊ ^ n` on the hypersurface `p₋ l₊ - p₊ l₋ = C(x, y)`, where
`f` is weighted homogeneous of degree `2 n`, is isomorphic to the polynomial ring in `l₋` over the ring of polynomials
of even degree in `p₊, x, y`. The isomorphism sends `f / l₊ ^ n` to `f(p₊ l₋ + C(x, y), p₊, x, y, l₋, 1)`, see
`map_plusChartEquiv_mk`. Used for Theorem 25.8. -/
@[no_expose] noncomputable def plusChartEquiv {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) :
    Away (ideal hC).quotientGrading (Ideal.Quotient.mk (ideal hC).toIdeal (X 5)) ≃ₐ[S]
      Polynomial (veronese (homogeneousSubmodule (Fin 3) S) 2) :=
  have h₀ := forall_mem_ideal hC (plusChart_form C)
  chartEquiv hC 5 rfl (plusChart C) h₀ (ker_liftₐ C 5 _ h₀ (by simp [plusChart]) _ (section_plusChart C))
    (map_liftₐ_veronese hC _ h₀ (plusChart_mem_paritySubmodule hC) 4 rfl (by simp [plusChart]) ![1, 2, 3]
      (fun r ↦ by fin_cases r <;> rfl) fun r ↦ by fin_cases r <;> simp [plusChart])

/-- The isomorphism `plusChartEquiv` is given by the parametrization `plusChart` of the affine part `l₊ = 1`. -/
theorem map_plusChartEquiv_mk {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3)
    (hX : Ideal.Quotient.mk _ (X 5) ∈ (ideal hC).quotientGrading 2) {n : ℕ} {p : MvPolynomial (Fin 6) S}
    (hp : Ideal.Quotient.mk _ p ∈ (ideal hC).quotientGrading (n • 2)) :
    (plusChartEquiv hC (.mk _ hX n _ hp)).map (veronese (homogeneousSubmodule (Fin 3) S) 2).val.toRingHom =
      plusChart C p :=
  map_chartEquiv_mk (hj := rfl) hX hp

/-- **The chart `l₋ ≠ 0`.** The ring of all fractions `f / l₋ ^ n` on the hypersurface `p₋ l₊ - p₊ l₋ = C(x, y)`, where
`f` is weighted homogeneous of degree `2 n`, is isomorphic to the polynomial ring in `l₊` over the ring of polynomials
of even degree in `p₋, x, y`. The isomorphism sends `f / l₋ ^ n` to `f(p₋, p₋ l₊ - C(x, y), x, y, 1, l₊)`, see
`map_minusChartEquiv_mk`. Used for Theorem 25.8. -/
@[no_expose] noncomputable def minusChartEquiv {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3) :
    Away (ideal hC).quotientGrading (Ideal.Quotient.mk (ideal hC).toIdeal (X 4)) ≃ₐ[S]
      Polynomial (veronese (homogeneousSubmodule (Fin 3) S) 2) :=
  have h₀ := forall_mem_ideal hC (minusChart_form C)
  chartEquiv hC 4 rfl (minusChart C) h₀ (ker_liftₐ C 4 _ h₀ (by simp [minusChart]) _ (section_minusChart C))
    (map_liftₐ_veronese hC _ h₀ (minusChart_mem_paritySubmodule hC) 5 rfl (by simp [minusChart]) ![0, 2, 3]
      (fun r ↦ by fin_cases r <;> rfl) fun r ↦ by fin_cases r <;> simp [minusChart])

/-- The isomorphism `minusChartEquiv` is given by the parametrization `minusChart` of the affine part `l₋ = 1`. -/
theorem map_minusChartEquiv_mk {C : MvPolynomial (Fin 2) S} (hC : C.IsHomogeneous 3)
    (hX : Ideal.Quotient.mk _ (X 4) ∈ (ideal hC).quotientGrading 2) {n : ℕ} {p : MvPolynomial (Fin 6) S}
    (hp : Ideal.Quotient.mk _ p ∈ (ideal hC).quotientGrading (n • 2)) :
    (minusChartEquiv hC (.mk _ hX n _ hp)).map (veronese (homogeneousSubmodule (Fin 3) S) 2).val.toRingHom =
      minusChart C p :=
  map_chartEquiv_mk (hj := rfl) hX hp

end Charts

end Functoriality.WeightedHypersurface
