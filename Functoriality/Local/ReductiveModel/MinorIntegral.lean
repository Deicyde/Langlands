/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Minor
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import Functoriality.Group.CocharacterBaseChange
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# A faithful minor detects integral unipotent points

Let `f` be a faithful minor for a cocharacter `ψ` of a smooth model `𝒢` over the valuation ring `𝒪[F]` of a local field.
Let `A` be a valuation ring over `𝒪[F]` with the fraction field `Ω`, and let `n` be a point of `U(-ψ)` over `Ω`. If the
function `x ↦ f (x * n)` on `𝒢` over `Ω` has integral coefficients, that is, if it comes from `A ⊗ 𝒪[F][𝒢]`, then `n` is
integral, that is, it comes from a point over `A`. The same holds for the function `x ↦ f (u * x)` with `u ∈ U(ψ)(Ω)`.

The functions `x ↦ f (x * n)` and `x ↦ f (u * x)` on `𝒢` over `Ω` are the translates
`HopfAlgebra.rightTranslationAlgHom` and `HopfAlgebra.leftTranslationAlgEquiv` of `1 ⊗ f`. By
`IsMinor.rightTranslationAlgHom_eq_smul` and `IsMinor.leftTranslationAlgEquiv_eq_smul` the translates by points of
`P(ψ)` and of `P(-ψ)` are multiples of `1 ⊗ f`. The lemmas `baseChangePointsMulEquiv_mapValue_map` and
`map_rightTranslationAlgHom` say that values and right translates are compatible with a change of the coefficients.

## The proof

One can replace `Ω` by an algebraic closure and `A` by a valuation ring that dominates it. The points `ψ(X)⁻¹ n ψ(X)`
extend over the origin to a point `E(X)` over `Ω[X]` with `E(0) = 1`. The function `x ↦ f (x * E(X))` is
`f (ψ(X)) f (x ψ(X)⁻¹ n)`, so it has coefficients in `A[X]`, and its constant coefficient is `f`. If `n` is not
integral, then some coefficient of `E(X)` is not integral, and there is an `s` in the maximal ideal of `A` such that
`E(s)` is integral with a nontrivial reduction. But the reduction fixes `f` by right translation, because
`x ↦ f (x * E(s))` reduces to the constant coefficient `f`. This contradicts that `f` is faithful.

The function `x ↦ f x⁻¹` is a faithful minor for `-ψ` (`IsMinor.antipode` and `IsFaithfulMinor.antipode`), so the
statement for left translates follows from the statement for right translates.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

section Translation

variable {R A Ω : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing Ω] [Algebra R Ω]

/-- The value of a function at the image of a point under a homomorphism of value rings. -/
private theorem mapValue_ofConv_apply {B B' : Type*} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (j : B →ₐ[R] B') (x : WithConv (A →ₐ[R] B)) (a : A) : (AlgHom.mapValue j x).ofConv a = j (x.ofConv a) := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- The right translate of a function `f` on `G` by a point `g` over `Ω` is the value of `f` at the product of the
universal point and `g`. -/
private theorem rightTranslationAlgHom_one_tmul (g : WithConv (A →ₐ[R] Ω)) (f : A) :
    HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) g) (1 ⊗ₜ f) =
      (toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] Ω ⊗[R] A) *
        AlgHom.mapValue ((Algebra.ofId Ω (Ω ⊗[R] A)).restrictScalars R) g).ofConv f := by
  have h := congrArg (fun x ↦ x.ofConv (1 ⊗ₜ f))
    (HopfAlgebra.toConv_rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) g))
  refine h.trans ((AlgHom.baseChangePointsMulEquiv_symm_apply _ f).symm.trans ?_)
  rw [map_mul, AlgHom.baseChangePointsMulEquiv_symm_mapValue, MulEquiv.symm_apply_apply]
  rfl

/-- The left translate of a function `f` on `G` by a point `g` over `Ω` is the value of `f` at the product of `g` and
the universal point. -/
private theorem leftTranslationAlgEquiv_one_tmul (g : WithConv (A →ₐ[R] Ω)) (f : A) :
    HopfAlgebra.leftTranslationAlgEquiv (AlgHom.baseChangePointsMulEquiv (K := Ω) g) (1 ⊗ₜ f) =
      (AlgHom.mapValue ((Algebra.ofId Ω (Ω ⊗[R] A)).restrictScalars R) g *
        toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] Ω ⊗[R] A)).ofConv f := by
  have h := congrArg (fun x ↦ x.ofConv (1 ⊗ₜ f))
    (HopfAlgebra.toConv_leftTranslationAlgEquiv (AlgHom.baseChangePointsMulEquiv (K := Ω) g))
  refine h.trans ((AlgHom.baseChangePointsMulEquiv_symm_apply _ f).symm.trans ?_)
  rw [map_mul, AlgHom.baseChangePointsMulEquiv_symm_mapValue, MulEquiv.symm_apply_apply]
  rfl

/-- **Values of functions and change of coefficients.** Let `i : S → Ω` be a homomorphism, let `x` be a point over an
`S`-algebra `B`, and let `j : B → B'` be a homomorphism over `i` to an `Ω`-algebra. The value of the image of a function
`a` with coefficients in `S` at the image of `x` is the image of the value. -/
theorem baseChangePointsMulEquiv_mapValue_map {S B B' : Type*} [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B] [CommRing B'] [Algebra R B'] [Algebra Ω B'] [IsScalarTower R Ω B']
    (i : S →ₐ[R] Ω) (j : B →ₐ[R] B') (hj : ∀ s : S, j (algebraMap S B s) = algebraMap Ω B' (i s))
    (x : WithConv (A →ₐ[R] B)) (a : S ⊗[R] A) :
    (AlgHom.baseChangePointsMulEquiv (K := Ω) (AlgHom.mapValue j x)).ofConv
        (Algebra.TensorProduct.map i (AlgHom.id R A) a) =
      j ((AlgHom.baseChangePointsMulEquiv (K := S) x).ofConv a) := by
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul s a => simp [Algebra.smul_def, hj]

/-- **Right translations and change of coefficients.** Let `j : S → Ω` be a homomorphism. The image of the right
translate of a function `a` by a point `x` over `S` is the right translate of the image of `a` by the image of `x`. -/
theorem map_rightTranslationAlgHom {S : Type*} [CommRing S] [Algebra R S] (j : S →ₐ[R] Ω)
    (x : WithConv (A →ₐ[R] S)) (a : S ⊗[R] A) :
    Algebra.TensorProduct.map j (AlgHom.id R A)
        (HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := S) x) a) =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) (AlgHom.mapValue j x))
        (Algebra.TensorProduct.map j (AlgHom.id R A) a) := by
  rw [HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv,
    HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv, AlgHom.mapValue_apply]
  exact LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint A j x.ofConv) a

/-- For the antipode `S`, the right translate of `f ∘ S` by `u⁻¹` is `(f (u * ·)) ∘ S`. -/
private theorem rightTranslationAlgHom_inv_one_tmul_antipode (u : WithConv (A →ₐ[R] Ω)) (f : A) :
    HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) u⁻¹)
        (1 ⊗ₜ HopfAlgebra.antipode R f) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (HopfAlgebra.antipodeAlgHom R A)
        (HopfAlgebra.leftTranslationAlgEquiv (AlgHom.baseChangePointsMulEquiv (K := Ω) u) (1 ⊗ₜ f)) := by
  set σ := Algebra.TensorProduct.map (AlgHom.id R Ω) (HopfAlgebra.antipodeAlgHom R A) with hσ
  have h₁ : AlgHom.mapValue σ (toConv Algebra.TensorProduct.includeRight) =
      (toConv Algebra.TensorProduct.includeRight : WithConv (A →ₐ[R] Ω ⊗[R] A))⁻¹ := by
    ext c
    rw [mapValue_ofConv_apply, WithConv.algHom_inv_apply]
    simp [hσ]
  have h₂ : AlgHom.mapValue σ (AlgHom.mapValue ((Algebra.ofId Ω (Ω ⊗[R] A)).restrictScalars R) u) =
      AlgHom.mapValue ((Algebra.ofId Ω (Ω ⊗[R] A)).restrictScalars R) u := by
    ext c
    simp [hσ]
  rw [rightTranslationAlgHom_one_tmul, leftTranslationAlgEquiv_one_tmul, ← WithConv.algHom_inv_apply, mul_inv_rev,
    map_inv, inv_inv, ← h₁, ← h₂, ← map_mul, mapValue_ofConv_apply, h₂]

end Translation

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]} {f : 𝒢.coord}

section Minor

variable {Ω : Type} [CommRing Ω] [Algebra 𝒪[F] Ω]

/-- The right translate of a minor for `ψ` by a point `p` of `P(ψ)` is the multiple of the minor by its value at `p`. -/
theorem IsMinor.rightTranslationAlgHom_eq_smul (hf : IsMinor 𝒢 ψ f) {p : WithConv (𝒢.coord →ₐ[𝒪[F]] Ω)}
    (hp : p ∈ Cocharacter.parabolic Ω ψ) :
    HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) p) (1 ⊗ₜ f) =
      p.ofConv f • (1 ⊗ₜ f) := by
  have hp' := Subgroup.mem_comap.mp
    (Cocharacter.parabolic_le_comap ((Algebra.ofId Ω (Ω ⊗[𝒪[F]] 𝒢.coord)).restrictScalars 𝒪[F]) hp)
  refine (rightTranslationAlgHom_one_tmul p f).trans ((hf.apply_mul _ _ _ hp').trans ?_)
  rw [mul_comm, AlgHom.mapValue_apply]
  exact (Algebra.smul_def (p.ofConv f) ((1 : Ω) ⊗ₜ[𝒪[F]] f)).symm

/-- The left translate of a minor for `ψ` by a point `p` of `P(-ψ)` is the multiple of the minor by its value at `p`. -/
theorem IsMinor.leftTranslationAlgEquiv_eq_smul (hf : IsMinor 𝒢 ψ f) {p : WithConv (𝒢.coord →ₐ[𝒪[F]] Ω)}
    (hp : p ∈ Cocharacter.parabolic Ω ψ.oppositeCocharacter) :
    HopfAlgebra.leftTranslationAlgEquiv (AlgHom.baseChangePointsMulEquiv (K := Ω) p) (1 ⊗ₜ f) =
      p.ofConv f • (1 ⊗ₜ f) := by
  have hp' := Subgroup.mem_comap.mp
    (Cocharacter.parabolic_le_comap ((Algebra.ofId Ω (Ω ⊗[𝒪[F]] 𝒢.coord)).restrictScalars 𝒪[F]) hp)
  refine (leftTranslationAlgEquiv_one_tmul p f).trans ((hf.mul_apply _ _ hp' _).trans ?_)
  rw [AlgHom.mapValue_apply]
  exact (Algebra.smul_def (p.ofConv f) ((1 : Ω) ⊗ₜ[𝒪[F]] f)).symm

/-- If `f` is a minor for `ψ`, then `g ↦ f g⁻¹` is a minor for `-ψ`. -/
theorem IsMinor.antipode (hf : IsMinor 𝒢 ψ f) :
    IsMinor 𝒢 ψ.oppositeCocharacter (HopfAlgebra.antipode 𝒪[F] f) where
  counit_eq_one := (HopfAlgebra.counit_antipode f).trans hf.counit_eq_one
  apply_mul B _ _ g p hp := by
    simp only [← WithConv.algHom_inv_apply]
    rw [mul_inv_rev, hf.mul_apply B _ ((Cocharacter.parabolic B ψ.oppositeCocharacter).inv_mem hp), mul_comm]
  mul_apply B _ _ p hp g := by
    rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp
    simp only [← WithConv.algHom_inv_apply]
    rw [mul_inv_rev, hf.apply_mul B _ _ ((Cocharacter.parabolic B ψ).inv_mem hp), mul_comm]

/-- If `f` is faithful for `ψ`, then `g ↦ f g⁻¹` is faithful for `-ψ`. -/
theorem IsFaithfulMinor.antipode (hf : IsFaithfulMinor 𝒢 ψ f) :
    IsFaithfulMinor 𝒢 ψ.oppositeCocharacter (HopfAlgebra.antipode 𝒪[F] f) where
  eq_one_of_apply_mul_eq k _ _ _ n hn h := by
    rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hn
    refine inv_eq_one.mp (hf.eq_one_of_mul_apply_eq k _ ((Cocharacter.unipotent k ψ).inv_mem hn) fun g ↦ ?_)
    have h₁ := h g⁻¹
    rwa [← WithConv.algHom_inv_apply, ← WithConv.algHom_inv_apply, mul_inv_rev, inv_inv] at h₁
  eq_one_of_mul_apply_eq k _ _ _ u hu h := by
    refine inv_eq_one.mp (hf.eq_one_of_apply_mul_eq k _
      ((Cocharacter.unipotent k ψ.oppositeCocharacter).inv_mem hu) fun g ↦ ?_)
    have h₁ := h g⁻¹
    rwa [← WithConv.algHom_inv_apply, ← WithConv.algHom_inv_apply, mul_inv_rev, inv_inv] at h₁

end Minor

section Points

variable {R C B B' : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing B] [Algebra R B] [CommRing B']
  [Algebra R B'] {l : C →ₐc[R] LaurentPolynomial R}

/-- For `n` in `U(l)` the extension of the points `l(X) n l(X)⁻¹` over the origin lies in `U(l)`. -/
private theorem extend_mem_unipotent {n : WithConv (C →ₐ[R] B)} (hn : n ∈ Cocharacter.unipotent B l) :
    Cocharacter.extend B l ⟨n, Cocharacter.unipotent_le_parabolic hn⟩ ∈ Cocharacter.unipotent (Polynomial B) l := by
  refine (mapValue_mem_unipotent_iff (φ := Polynomial.toLaurentAlg.restrictScalars R)
    Polynomial.toLaurent_injective).mp ?_
  rw [← Cocharacter.ofPolyPoint_def, Cocharacter.ofPolyPoint_extend]
  exact Cocharacter.conjugate_mem_unipotent hn

/-- The value at `b` of a point over a polynomial ring, in terms of functions. -/
private theorem mapValue_aeval_ofConv_apply (b : B) (P : WithConv (C →ₐ[R] Polynomial B)) (c : C) :
    (AlgHom.mapValue ((Polynomial.aeval b).restrictScalars R) P).ofConv c = (P.ofConv c).eval b := by
  rw [mapValue_ofConv_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]

/-- Evaluation of a point over a polynomial ring commutes with a change of the coefficients. -/
private theorem mapValue_aeval_mapValue_mapAlgHom (j : B →ₐ[R] B') (b : B) (P : WithConv (C →ₐ[R] Polynomial B)) :
    AlgHom.mapValue ((Polynomial.aeval (j b)).restrictScalars R) (AlgHom.mapValue (Polynomial.mapAlgHom j) P) =
      AlgHom.mapValue j (AlgHom.mapValue ((Polynomial.aeval b).restrictScalars R) P) := by
  ext c
  rw [mapValue_aeval_ofConv_apply, mapValue_ofConv_apply, mapValue_ofConv_apply, mapValue_aeval_ofConv_apply]
  exact Polynomial.eval_map_apply (f := (j : B →+* B')) b

/-- A constant point over the polynomial ring has the same value everywhere. -/
private theorem mapValue_aeval_constPolyPoint (b : B) (g : WithConv (C →ₐ[R] B)) :
    AlgHom.mapValue ((Polynomial.aeval b).restrictScalars R) (Cocharacter.constPolyPoint B g) = g := by
  ext c
  simp [Cocharacter.constPolyPoint_apply]

/-- The value of `f` at `h * n`, for a point `n` over `B`, is the value at `h` of the right translate of `f` by `n`. -/
private theorem mul_mapValue_apply [Algebra B B'] [IsScalarTower R B B'] (h : WithConv (C →ₐ[R] B'))
    (n : WithConv (C →ₐ[R] B)) (f : C) :
    (h * AlgHom.mapValue (IsScalarTower.toAlgHom R B B') n).ofConv f =
      (AlgHom.baseChangePointsMulEquiv (K := B) h).ofConv
        (HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := B) n) (1 ⊗ₜ f)) := by
  have h₁ := congrArg (fun x ↦ x.ofConv (1 ⊗ₜ f)) (HopfAlgebra.comp_rightTranslationAlgHom
    (AlgHom.baseChangePointsMulEquiv (K := B) h) (AlgHom.baseChangePointsMulEquiv (K := B) n))
  refine Eq.trans ?_ h₁.symm
  rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, map_mul, MulEquiv.symm_apply_apply,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue, MulEquiv.symm_apply_apply]
  rfl

/-- A point over `B'` comes from the subring `B` if the values of `c - c(1)` do, for the `c` in a generating set. -/
private theorem exists_mapValue_eq_of_forall_mem {j : B →ₐ[R] B'} (hj : Function.Injective j) {S : Set C}
    (hS : Algebra.adjoin R S = ⊤) {x : WithConv (C →ₐ[R] B')}
    (hx : ∀ c : S, x.ofConv (c - algebraMap R C (Coalgebra.counit (R := R) (c : C))) ∈ j.range) :
    ∃ y : WithConv (C →ₐ[R] B), AlgHom.mapValue j y = x := by
  refine MonoidHom.mem_mrange.mp ((AlgHom.mem_mrange_mapValue_iff hj).mpr fun c ↦ ?_)
  have h : Algebra.adjoin R S ≤ j.range.comap x.ofConv := Algebra.adjoin_le fun c hc ↦ by
    have h := add_mem (hx ⟨c, hc⟩) (j.range.algebraMap_mem (Coalgebra.counit (R := R) c))
    rwa [← AlgHom.commutes x.ofConv, ← map_add, sub_add_cancel] at h
  exact h (hS ▸ Algebra.mem_top)

end Points

section ValuationRing

open Polynomial IsLocalRing

/-- Finitely many elements `w j` of an algebraically closed field, not all in the valuation ring `A`, with exponents
`e j ≥ 1`: a suitable `s` in the maximal ideal makes all `w j * s ^ e j` integral and one of them equal to `1`. -/
private theorem exists_pow_mul_eq_one {A Ω J : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field Ω] [Algebra A Ω]
    [IsFractionRing A Ω] [IsAlgClosed Ω] [Finite J] (w : J → Ω) (e : J → ℕ) (he : ∀ j, e j ≠ 0) {j₀ : J}
    (hj₀ : w j₀ ∉ (algebraMap A Ω).range) :
    ∃ s ∈ maximalIdeal A, (∀ j, w j * algebraMap A Ω s ^ e j ∈ (algebraMap A Ω).range) ∧
      ∃ j, w j * algebraMap A Ω s ^ e j = 1 := by
  choose r hr using fun j ↦ IsAlgClosed.exists_pow_nat_eq (w j) (Nat.pos_of_ne_zero (he j))
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨j₁, hj₁⟩ := Finite.exists_max fun j ↦ ValuationRing.valuation A Ω (r j)
  have hint (x : Ω) : x ∈ (algebraMap A Ω).range ↔ ValuationRing.valuation A Ω x ≤ 1 := by
    rw [← ValuationRing.range_algebraMap_eq]
    rfl
  have hr₀ : 1 < ValuationRing.valuation A Ω (r j₀) := by
    refine lt_of_not_ge fun h ↦ hj₀ ?_
    rw [← hr]
    exact pow_mem ((hint _).mpr h) _
  have hr₁ : 1 < ValuationRing.valuation A Ω (r j₁) := hr₀.trans_le (hj₁ j₀)
  have hne : r j₁ ≠ 0 := by
    rintro h
    simp [h] at hr₁
  obtain ⟨s, hs⟩ := (hint (r j₁)⁻¹).mpr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hr₁.le)
  refine ⟨s, fun h ↦ ?_, fun j ↦ ?_, j₁, ?_⟩
  · obtain ⟨u, rfl⟩ := h
    refine hr₁.not_ge ((hint _).mp ⟨(u⁻¹ : Aˣ), ?_⟩)
    rw [← inv_inv (r j₁), ← hs]
    simp
  · rw [hs, ← hr, ← mul_pow]
    refine pow_mem ((hint _).mpr ?_) _
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hj₁ j) zero_le
  · rw [hs, ← hr, ← mul_pow, mul_inv_cancel₀ hne, one_pow]

/-- Finitely many polynomials without constant term over an algebraically closed field have coefficients in the
valuation ring `A` if all their values at points of the maximal ideal, as soon as they are integral, lie in the maximal
ideal. -/
private theorem coeff_mem_range_of_eval_mem {A Ω ι : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field Ω]
    [Algebra A Ω] [IsFractionRing A Ω] [IsAlgClosed Ω] [Finite ι] (p : ι → Polynomial Ω) (h₀ : ∀ i, (p i).coeff 0 = 0)
    (h : ∀ s ∈ maximalIdeal A, ∀ y : ι → A, (∀ i, algebraMap A Ω (y i) = (p i).eval (algebraMap A Ω s)) →
      ∀ i, y i ∈ maximalIdeal A) (i : ι) (d : ℕ) : (p i).coeff d ∈ (algebraMap A Ω).range := by
  by_contra hid
  have hd {i : ι} {d : ℕ} (hd : d ∈ (p i).support) : d ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hd (h₀ i)
  have hid' : d ∈ (p i).support := mem_support_iff.mpr fun h ↦ hid (h ▸ zero_mem _)
  -- rescale the variable: the coefficients become integral, one of them equal to `1`
  obtain ⟨s, hs, hint, ⟨i₁, d₁, hd₁⟩, h₁⟩ := exists_pow_mul_eq_one (A := A) (J := Σ i, (p i).support)
    (fun j ↦ (p j.1).coeff j.2) (fun j ↦ j.2) (fun j ↦ hd j.2.2) (j₀ := ⟨i, d, hid'⟩) hid
  have hlift (i : ι) : ∃ q : A[X], q.map (algebraMap A Ω) = (p i).comp (C (algebraMap A Ω s) * X) := by
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun d ↦ ?_)
    rw [comp_C_mul_X_coeff]
    by_cases hd : d ∈ (p i).support
    · exact hint ⟨i, d, hd⟩
    · rw [notMem_support_iff.mp hd, zero_mul]
      exact ⟨0, map_zero _⟩
  choose q hq using hlift
  have := TauCeti.ValuationRing.isAlgClosed_residueField A Ω
  -- over the residue field one of the polynomials is not zero, so it has a value different from zero
  have hq₁ : (q i₁).map (residue A) ≠ 0 := by
    intro h
    have h₂ : (q i₁).coeff d₁ = 1 := by
      refine IsFractionRing.injective A Ω ?_
      rw [← coeff_map, hq, comp_C_mul_X_coeff, h₁, map_one]
    have h₃ := congrArg (fun r ↦ r.coeff d₁) h
    simp [h₂] at h₃
  obtain ⟨t, ht⟩ : ∃ t, ((q i₁).map (residue A)).eval t ≠ 0 := by
    by_contra! h
    exact hq₁ (Polynomial.funext fun t ↦ (h t).trans eval_zero.symm)
  obtain ⟨t, rfl⟩ := residue_surjective t
  rw [eval_map_apply] at ht
  refine ht ((residue_eq_zero_iff _).mpr
    (h (s * t) (Ideal.mul_mem_right _ _ hs) (fun i ↦ (q i).eval t) (fun i ↦ ?_) i₁))
  rw [← eval_map_apply, hq]
  simp

end ValuationRing

section Core

variable {R C A Ω : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing A] [CommRing Ω] [Algebra A Ω]
  [Algebra R A] [Algebra R Ω] [IsScalarTower R A Ω] {l : C →ₐc[R] LaurentPolynomial R} {f : C}

/-- **The family `x ↦ f (x * E(X))`.** For `n` in `P(-l)` let `E(X)` be the point over the polynomial ring that extends
the points `l(X)⁻¹ n l(X)` over the origin. Let `ι : S → S'` be a homomorphism over `A → Ω`, where `S` is an `A`-algebra
and `S'` is an `Ω`-algebra. If the function `x ↦ f (x * n)` has coefficients in `A`, then for every point `g` over `S`
the polynomial `f (g * E(X))` over `S'` has coefficients in the image of `S`. -/
private theorem coeff_constPolyPoint_mul_extend_mem_range
    (hmul : ∀ (B : Type) [CommRing B] [Algebra R B] (g : WithConv (C →ₐ[R] B)), ∀ p ∈ Cocharacter.parabolic B l,
      (g * p).ofConv f = g.ofConv f * p.ofConv f)
    {n : WithConv (C →ₐ[R] Ω)} {a : A ⊗[R] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Ω) (AlgHom.id R C) a =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) n) (1 ⊗ₜ f))
    {S S' : Type} [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S] [CommRing S'] [Algebra R S']
    [Algebra Ω S'] [IsScalarTower R Ω S'] (ι : S →ₐ[R] S')
    (hι : ∀ a : A, ι (algebraMap A S a) = algebraMap Ω S' (algebraMap A Ω a)) (g : WithConv (C →ₐ[R] S))
    (hn : AlgHom.mapValue (IsScalarTower.toAlgHom R Ω S') n ∈ Cocharacter.parabolic S' l.oppositeCocharacter) (d : ℕ) :
    ((Cocharacter.constPolyPoint S' (AlgHom.mapValue ι g) *
      Cocharacter.extend S' l.oppositeCocharacter ⟨_, hn⟩).ofConv f).coeff d ∈ Set.range ι := by
  -- over the Laurent polynomials the family is `f (g * l(T)⁻¹ * n) * f (l(T))`
  set q := Cocharacter.genericPoint S l with hq
  have hq' : Cocharacter.genericPoint S' l = AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ ι) q :=
    (Cocharacter.mapValue_genericPoint ι l).symm
  have h₂ : Cocharacter.genericPoint S' l ∈ Cocharacter.parabolic (LaurentPolynomial S') l :=
    Cocharacter.levi_le_parabolic (Cocharacter.genericPoint_mem_levi l)
  have h₁ : Cocharacter.constPoint S' (AlgHom.mapValue (IsScalarTower.toAlgHom R Ω S') n) =
      AlgHom.mapValue (IsScalarTower.toAlgHom R Ω (LaurentPolynomial S')) n := by
    ext c
    rw [Cocharacter.constPoint_ofConv_apply, mapValue_ofConv_apply, mapValue_ofConv_apply]
    rfl
  obtain ⟨y, hy⟩ : ∃ y : LaurentPolynomial S, AddMonoidAlgebra.mapAlgHom ℤ ι y =
      (Cocharacter.ofPolyPoint S' (Cocharacter.constPolyPoint S' (AlgHom.mapValue ι g) *
        Cocharacter.extend S' l.oppositeCocharacter ⟨_, hn⟩)).ofConv f := by
    refine ⟨(AlgHom.baseChangePointsMulEquiv (K := A) (Cocharacter.constPoint S g * q⁻¹)).ofConv a * q.ofConv f, ?_⟩
    rw [map_mul (Cocharacter.ofPolyPoint S'), Cocharacter.ofPolyPoint_constPolyPoint, Cocharacter.ofPolyPoint_extend,
      Cocharacter.conjugate_apply, Cocharacter.genericPoint_oppositeCocharacter, inv_inv, ← mul_assoc, ← mul_assoc,
      hmul _ _ _ h₂, h₁, hq', ← Cocharacter.mapValue_constPoint, ← map_inv, ← map_mul, mul_mapValue_apply, ← ha,
      baseChangePointsMulEquiv_mapValue_map _ _ ?_, map_mul (AddMonoidAlgebra.mapAlgHom ℤ ι), mapValue_ofConv_apply]
    intro b
    simp [hι]
  refine ⟨y.coeff d, ?_⟩
  have h₃ := congrArg (fun p ↦ p.coeff (d : ℤ)) hy
  simp only [AddMonoidAlgebra.coeff_mapAlgHom] at h₃
  rw [h₃, Cocharacter.ofPolyPoint_apply]
  exact LaurentPolynomial.coeff_toLaurent_natCast _ d

/-- Let `n` lie in `U(-l)` over `Ω` and let `E(X)` be the extension of the points `l(X)⁻¹ n l(X)` over the origin. If
`x ↦ f (x * n)` has coefficients in `A`, and the value `x` of `E` at `s : A` is a point over `A`, then
`f (g * x) = f g` for the points `g` over all `A`-algebras where `s` becomes zero. -/
private theorem apply_mul_mapValue_eq [Module.Flat R C] [FaithfulSMul A Ω]
    (hmul : ∀ (B : Type) [CommRing B] [Algebra R B] (g : WithConv (C →ₐ[R] B)), ∀ p ∈ Cocharacter.parabolic B l,
      (g * p).ofConv f = g.ofConv f * p.ofConv f)
    {n : WithConv (C →ₐ[R] Ω)} (hn : n ∈ Cocharacter.unipotent Ω l.oppositeCocharacter) {a : A ⊗[R] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Ω) (AlgHom.id R C) a =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) n) (1 ⊗ₜ f))
    {s : A} {x : WithConv (C →ₐ[R] A)}
    (hx : AlgHom.mapValue (IsScalarTower.toAlgHom R A Ω) x =
      AlgHom.mapValue ((Polynomial.aeval (algebraMap A Ω s)).restrictScalars R)
        (Cocharacter.extend Ω l.oppositeCocharacter ⟨n, Cocharacter.unipotent_le_parabolic hn⟩))
    {k : Type} [CommRing k] [Algebra R k] [Algebra A k] [IsScalarTower R A k] (hs : algebraMap A k s = 0)
    (g : WithConv (C →ₐ[R] k)) :
    (g * AlgHom.mapValue (IsScalarTower.toAlgHom R A k) x).ofConv f = g.ofConv f := by
  -- the universal point, over `A ⊗ C`, and its image over `Ω ⊗ C`
  set ι : A ⊗[R] C →ₐ[R] Ω ⊗[R] C := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Ω) (AlgHom.id R C) with hι
  have hιinj : Function.Injective ι := Module.Flat.rTensor_preserves_injective_linearMap (M := C)
    (IsScalarTower.toAlgHom R A Ω).toLinearMap (FaithfulSMul.algebraMap_injective A Ω)
  set g₀ : WithConv (C →ₐ[R] A ⊗[R] C) := toConv Algebra.TensorProduct.includeRight with hg₀
  have hn' : AlgHom.mapValue (IsScalarTower.toAlgHom R Ω (Ω ⊗[R] C)) n ∈
      Cocharacter.unipotent (Ω ⊗[R] C) l.oppositeCocharacter := Cocharacter.unipotent_le_comap _ hn
  have hcoeff := coeff_constPolyPoint_mul_extend_mem_range hmul ha ι (fun b ↦ by simp [hι]) g₀
    (Cocharacter.unipotent_le_parabolic hn')
  set P := Cocharacter.constPolyPoint (Ω ⊗[R] C) (AlgHom.mapValue ι g₀) *
    Cocharacter.extend (Ω ⊗[R] C) l.oppositeCocharacter ⟨_, Cocharacter.unipotent_le_parabolic hn'⟩ with hP
  obtain ⟨φ, hφ⟩ : ∃ φ : Polynomial (A ⊗[R] C), φ.map (ι : A ⊗[R] C →+* Ω ⊗[R] C) = P.ofConv f :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff)
  have hval (b : A ⊗[R] C) : ι (φ.eval b) =
      (AlgHom.mapValue ((Polynomial.aeval (ι b)).restrictScalars R) P).ofConv f := by
    have h := Polynomial.eval_map_apply (p := φ) (f := (ι : A ⊗[R] C →+* Ω ⊗[R] C)) b
    rw [hφ] at h
    rw [mapValue_aeval_ofConv_apply]
    exact h.symm
  -- the value of the family at `s` is `f (g₀ * x)`, the value at the origin is `f g₀`
  have h₁ : φ.eval (algebraMap A (A ⊗[R] C) s) =
      (g₀ * AlgHom.mapValue (IsScalarTower.toAlgHom R A (A ⊗[R] C)) x).ofConv f := by
    refine hιinj ?_
    have hs : ι (algebraMap A (A ⊗[R] C) s) = IsScalarTower.toAlgHom R Ω (Ω ⊗[R] C) (algebraMap A Ω s) := by
      simp [hι]
    have hE := Cocharacter.extend_mapValue (IsScalarTower.toAlgHom R Ω (Ω ⊗[R] C))
      ⟨n, Cocharacter.unipotent_le_parabolic hn⟩
    have hx' : AlgHom.mapValue (IsScalarTower.toAlgHom R Ω (Ω ⊗[R] C))
        (AlgHom.mapValue (IsScalarTower.toAlgHom R A Ω) x) =
          AlgHom.mapValue ι (AlgHom.mapValue (IsScalarTower.toAlgHom R A (A ⊗[R] C)) x) := by
      ext c
      simp [hι]
    rw [hval, hP, map_mul, mapValue_aeval_constPolyPoint, hE, hs, mapValue_aeval_mapValue_mapAlgHom, ← hx, hx',
      ← map_mul, mapValue_ofConv_apply]
  have h₀ : φ.eval 0 = g₀.ofConv f := by
    refine hιinj ?_
    rw [hval, map_zero, ← Cocharacter.evalZeroPoint_def, hP, map_mul, Cocharacter.evalZeroPoint_constPolyPoint,
      ← Cocharacter.limit_apply, (Cocharacter.mem_unipotent_iff.mp hn').2, mul_one, mapValue_ofConv_apply]
  -- specialize the universal point to `g`
  set γ : A ⊗[R] C →ₐ[R] k := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A k) g.ofConv with hγ
  have hγ₁ : AlgHom.mapValue γ g₀ = g := by
    ext c
    simp [hγ, hg₀]
  have hγ₂ : AlgHom.mapValue γ (AlgHom.mapValue (IsScalarTower.toAlgHom R A (A ⊗[R] C)) x) =
      AlgHom.mapValue (IsScalarTower.toAlgHom R A k) x := by
    ext c
    simp [hγ]
  have h₂ : γ (φ.eval (algebraMap A (A ⊗[R] C) s)) = γ (φ.eval 0) := by
    have h := Polynomial.eval_map_apply (p := φ) (f := (γ : A ⊗[R] C →+* k))
    refine (h _).symm.trans (Eq.trans ?_ (h _))
    congr 1
    simp [hγ, hs]
  rw [h₀, h₁] at h₂
  rw [← hγ₂, ← hγ₁, ← map_mul, mapValue_ofConv_apply, mapValue_ofConv_apply]
  exact h₂

end Core

section AlgClosed

variable {R C A Ω : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing A] [Field Ω] [Algebra A Ω]
  [IsFractionRing A Ω] [Algebra R A] [Algebra R Ω] [IsScalarTower R A Ω] {l : C →ₐc[R] LaurentPolynomial R} {f : C}

/-- The theorem over an algebraically closed field `Ω`, for a function `f` which is multiplicative for right
translations by `P(l)`, and which is not fixed by any `n ≠ 1` in `U(-l)` on the geometric fibres. -/
private theorem exists_mapValue_eq_of_isAlgClosed [IsDomain A] [ValuationRing A] [Algebra.FiniteType R C]
    [Module.Flat R C] [IsAlgClosed Ω]
    (hmul : ∀ (B : Type) [CommRing B] [Algebra R B] (g : WithConv (C →ₐ[R] B)), ∀ p ∈ Cocharacter.parabolic B l,
      (g * p).ofConv f = g.ofConv f * p.ofConv f)
    (hfix : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra R k], ∀ n ∈ Cocharacter.unipotent k l.oppositeCocharacter,
      (∀ g : WithConv (C →ₐ[R] k), (g * n).ofConv f = g.ofConv f) → n = 1)
    {n : WithConv (C →ₐ[R] Ω)} (hn : n ∈ Cocharacter.unipotent Ω l.oppositeCocharacter) {a : A ⊗[R] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Ω) (AlgHom.id R C) a =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) n) (1 ⊗ₜ f)) :
    ∃ x : WithConv (C →ₐ[R] A), AlgHom.mapValue (IsScalarTower.toAlgHom R A Ω) x = n := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := C)
  set E := Cocharacter.extend Ω l.oppositeCocharacter ⟨n, Cocharacter.unipotent_le_parabolic hn⟩ with hE
  -- the functions `c - c(1)`, for the generators `c`
  set z : S → C := fun c ↦ c - algebraMap R C (Coalgebra.counit (R := R) (c : C)) with hz
  have hz₀ {B : Type} [CommRing B] [Algebra R B] (c : S) : (1 : WithConv (C →ₐ[R] B)).ofConv (z c) = 0 := by
    simp [hz, AlgHom.convOne_apply]
  have hcoeff := coeff_mem_range_of_eval_mem (A := A) (fun c ↦ E.ofConv (z c)) (fun c ↦ ?_) fun s hs y hy c ↦ ?_
  · -- the value of `E` at `1` is `n`
    refine exists_mapValue_eq_of_forall_mem (IsFractionRing.injective A Ω) hS fun c ↦ ?_
    have h₁ := congrArg (fun x ↦ x.ofConv (z c))
      (Cocharacter.toConv_aeval_one_comp_extend ⟨n, Cocharacter.unipotent_le_parabolic hn⟩)
    have h₂ : n.ofConv (z c) = (E.ofConv (z c)).eval 1 := h₁.symm.trans (by simp [hE, Polynomial.coe_aeval_eq_eval])
    change n.ofConv (z c) ∈ _
    rw [h₂, Polynomial.eval_eq_sum]
    exact sum_mem fun d _ ↦ by simpa using hcoeff c d
  · -- the value at the origin is `1`
    have h := congrArg (fun x ↦ x.ofConv (z c)) (Cocharacter.mem_unipotent_iff.mp hn).2
    simp only [hz₀, Cocharacter.limit_apply, Cocharacter.evalZeroPoint_def] at h
    rw [Polynomial.coeff_zero_eq_eval_zero, ← mapValue_aeval_ofConv_apply]
    exact h
  · -- if the value at `s` is integral, then its reduction fixes `f`, so it is trivial
    obtain ⟨x, hx⟩ := exists_mapValue_eq_of_forall_mem (j := IsScalarTower.toAlgHom R A Ω)
      (IsFractionRing.injective A Ω) hS (x := AlgHom.mapValue ((Polynomial.aeval _).restrictScalars R) E)
      fun c ↦ ⟨y c, (hy c).trans (mapValue_aeval_ofConv_apply _ _ _).symm⟩
    have hxU : x ∈ Cocharacter.unipotent A l.oppositeCocharacter := by
      refine (mapValue_mem_unipotent_iff (φ := IsScalarTower.toAlgHom R A Ω) (IsFractionRing.injective A Ω)).mp ?_
      rw [hx]
      exact Cocharacter.unipotent_le_comap _ (extend_mem_unipotent hn)
    have := TauCeti.ValuationRing.isAlgClosed_residueField A Ω
    have h₁ := hfix (IsLocalRing.ResidueField A) _
      (Cocharacter.unipotent_le_comap (IsScalarTower.toAlgHom R A (IsLocalRing.ResidueField A)) hxU)
      fun g ↦ apply_mul_mapValue_eq hmul hn ha hx ((IsLocalRing.residue_eq_zero_iff s).mpr hs) g
    have h₂ := congrArg (fun x ↦ x.ofConv (z c)) h₁
    simp only [hz₀] at h₂
    have h₃ : x.ofConv (z c) = y c := by
      have h := congrArg (fun x ↦ x.ofConv (z c)) hx
      simp only [mapValue_ofConv_apply _ x] at h
      exact IsFractionRing.injective A Ω (h.trans ((mapValue_aeval_ofConv_apply _ _ _).trans (hy c).symm))
    rw [mapValue_ofConv_apply, h₃] at h₂
    exact (IsLocalRing.residue_eq_zero_iff _).mp h₂

end AlgClosed

section General

variable {R C A Ω : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing A] [IsDomain A] [ValuationRing A]
  [Field Ω] [Algebra A Ω] [IsFractionRing A Ω] [Algebra R A] [Algebra R Ω] [IsScalarTower R A Ω]
  {l : C →ₐc[R] LaurentPolynomial R} {f : C}

/-- The theorem for a function `f` which is multiplicative for right translations by `P(l)`, and which is not fixed by
any `n ≠ 1` in `U(-l)` on the geometric fibres. -/
private theorem exists_mapValue_eq [Algebra.FiniteType R C] [Module.Flat R C]
    (hmul : ∀ (B : Type) [CommRing B] [Algebra R B] (g : WithConv (C →ₐ[R] B)), ∀ p ∈ Cocharacter.parabolic B l,
      (g * p).ofConv f = g.ofConv f * p.ofConv f)
    (hfix : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra R k], ∀ n ∈ Cocharacter.unipotent k l.oppositeCocharacter,
      (∀ g : WithConv (C →ₐ[R] k), (g * n).ofConv f = g.ofConv f) → n = 1)
    {n : WithConv (C →ₐ[R] Ω)} (hn : n ∈ Cocharacter.unipotent Ω l.oppositeCocharacter) {a : A ⊗[R] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A Ω) (AlgHom.id R C) a =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) n) (1 ⊗ₜ f)) :
    ∃ x : WithConv (C →ₐ[R] A), AlgHom.mapValue (IsScalarTower.toAlgHom R A Ω) x = n := by
  -- a valuation ring `B` of the algebraic closure that dominates `A`
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap A (AlgebraicClosure Ω))
  let : Algebra A B := ((algebraMap A (AlgebraicClosure Ω)).codRestrict B.toSubring hB).toAlgebra
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B (AlgebraicClosure Ω) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B (AlgebraicClosure Ω) := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A (AlgebraicClosure Ω)]
    rfl)
  set j := IsScalarTower.toAlgHom R Ω (AlgebraicClosure Ω) with hj
  have hn' : AlgHom.mapValue j n ∈ Cocharacter.unipotent (AlgebraicClosure Ω) l.oppositeCocharacter :=
    Cocharacter.unipotent_le_comap j hn
  have ha' : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B (AlgebraicClosure Ω)) (AlgHom.id R C)
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R C) a) =
        HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := AlgebraicClosure Ω)
          (AlgHom.mapValue j n)) (1 ⊗ₜ f) := by
    have h := map_rightTranslationAlgHom j n (1 ⊗ₜ f)
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
    rw [← h, ← ha]
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  obtain ⟨x, hx⟩ := exists_mapValue_eq_of_isAlgClosed hmul hfix hn' ha'
  -- an element of `Ω` that lies in `B` lies in `A`
  refine MonoidHom.mem_mrange.mp ((AlgHom.mem_mrange_mapValue_iff (IsFractionRing.injective A Ω)).mpr fun c ↦ ?_)
  have hc : (x.ofConv c : AlgebraicClosure Ω) = algebraMap Ω _ (n.ofConv c) := by
    have h := congrArg (fun x ↦ x.ofConv c) hx
    simp only [mapValue_ofConv_apply] at h
    exact h
  obtain h | ⟨t, ht⟩ := ValuationRing.isInteger_or_isInteger A (n.ofConv c)
  · exact h
  · by_cases h₀ : n.ofConv c = 0
    · exact h₀ ▸ zero_mem _
    have ht' : IsUnit (algebraMap A B t) := by
      refine IsUnit.of_mul_eq_one (x.ofConv c) (Subtype.ext ?_)
      change algebraMap A (AlgebraicClosure Ω) t * (x.ofConv c : AlgebraicClosure Ω) = 1
      rw [hc, IsScalarTower.algebraMap_apply A Ω, ht, ← map_mul, inv_mul_cancel₀ h₀, map_one]
    obtain ⟨u, rfl⟩ := hloc.map_nonunit t ht'
    refine ⟨(u⁻¹ : Aˣ), ?_⟩
    rw [← inv_inv (n.ofConv c), ← ht]
    exact map_units_inv (algebraMap A Ω) u

end General

variable {A Ω : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field Ω] [Algebra A Ω] [IsFractionRing A Ω]
  [Algebra 𝒪[F] A] [Algebra 𝒪[F] Ω] [IsScalarTower 𝒪[F] A Ω]

/-- **A faithful minor detects integral points of `U(-ψ)`.** Let `A` be a valuation ring with the fraction field `Ω`. A
point `n` of `U(-ψ)` over `Ω` is integral if the right translate `x ↦ f (x * n)` of a faithful minor `f` is. -/
theorem IsFaithfulMinor.exists_mapValue_eq_of_rightTranslation (hf : IsMinor 𝒢 ψ f) (hf' : IsFaithfulMinor 𝒢 ψ f)
    {n : WithConv (𝒢.coord →ₐ[𝒪[F]] Ω)} (hn : n ∈ Cocharacter.unipotent Ω ψ.oppositeCocharacter)
    {a : A ⊗[𝒪[F]] 𝒢.coord}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom 𝒪[F] A Ω) (AlgHom.id 𝒪[F] 𝒢.coord) a =
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) n) (1 ⊗ₜ f)) :
    ∃ x : WithConv (𝒢.coord →ₐ[𝒪[F]] A), AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] A Ω) x = n := by
  have := 𝒢.smooth
  exact exists_mapValue_eq hf.apply_mul hf'.eq_one_of_apply_mul_eq hn ha

/-- **A faithful minor detects integral points of `U(ψ)`.** Let `A` be a valuation ring with the fraction field `Ω`. A
point `u` of `U(ψ)` over `Ω` is integral if the left translate `x ↦ f (u * x)` of a faithful minor `f` is. -/
theorem IsFaithfulMinor.exists_mapValue_eq_of_leftTranslation (hf : IsMinor 𝒢 ψ f) (hf' : IsFaithfulMinor 𝒢 ψ f)
    {u : WithConv (𝒢.coord →ₐ[𝒪[F]] Ω)} (hu : u ∈ Cocharacter.unipotent Ω ψ) {a : A ⊗[𝒪[F]] 𝒢.coord}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom 𝒪[F] A Ω) (AlgHom.id 𝒪[F] 𝒢.coord) a =
      HopfAlgebra.leftTranslationAlgEquiv (AlgHom.baseChangePointsMulEquiv (K := Ω) u) (1 ⊗ₜ f)) :
    ∃ x : WithConv (𝒢.coord →ₐ[𝒪[F]] A), AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] A Ω) x = u := by
  -- the function `g ↦ f g⁻¹` and the point `u⁻¹` satisfy the hypotheses for `-ψ`
  have hu' : u⁻¹ ∈ Cocharacter.unipotent Ω ψ.oppositeCocharacter.oppositeCocharacter := by
    rw [BialgHom.oppositeCocharacter_oppositeCocharacter]
    exact (Cocharacter.unipotent Ω ψ).inv_mem hu
  have ha' : Algebra.TensorProduct.map (IsScalarTower.toAlgHom 𝒪[F] A Ω) (AlgHom.id 𝒪[F] 𝒢.coord)
      (Algebra.TensorProduct.map (AlgHom.id 𝒪[F] A) (HopfAlgebra.antipodeAlgHom 𝒪[F] 𝒢.coord) a) =
        HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := Ω) u⁻¹)
          (1 ⊗ₜ HopfAlgebra.antipode 𝒪[F] f) := by
    rw [rightTranslationAlgHom_inv_one_tmul_antipode, ← ha]
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  obtain ⟨x, hx⟩ := hf'.antipode.exists_mapValue_eq_of_rightTranslation hf.antipode hu' ha'
  exact ⟨x⁻¹, by rw [map_inv, hx, inv_inv]⟩

end Functoriality
