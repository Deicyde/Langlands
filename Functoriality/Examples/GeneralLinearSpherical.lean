/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinearHecke
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
import Functoriality.Examples.GeneralLinearHyperspecial
import Functoriality.Examples.GeneralLinearModulus
import Functoriality.Examples.GeneralLinearSatake
import Functoriality.Lemmas.CyclicRepresentation
import Functoriality.Local.SatakeClass
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The Satake parameter of a spherical representation of `GL_n`

Let `F_v` be the completion of a global function field at a place `v`, with the ring of integers `𝒪_v`, and let `σ` be
an irreducible smooth representation of `GL_n(F_v)` with a nonzero vector that is fixed by a hyperspecial subgroup. Then
there is also a nonzero vector `w` that is fixed by `GL_n(𝒪_v)`, because the hyperspecial subgroups are conjugate
(`Functoriality.Examples.GeneralLinearHyperspecial`). This file proves that `σ` has a Satake parameter.

* `exists_injective_intertwiningMap_principalSeries_generalLinear`: `σ` is isomorphic to a subrepresentation of the
  normalized principal series of unramified characters of `F_vˣ`.
* `exists_isSatakeParameter_generalLinear`: so `σ` has a Satake parameter of the form `diag(x₁, …, xₙ) ⋊ Φ`. The theorem
  `exists_isSatakeParameter` gives a parameter for every group, but without this form.
* `exists_forall_isSatakeParameter_generalLinear_iff`: together with the uniqueness from
  `Functoriality.Examples.GeneralLinearHecke`, the Satake parameters of `σ` are the elements of exactly one conjugacy
  class under the dual group.
* `isSatakeParameter_generalLinearParameter_iff_glnHeckePolynomial`: the element `diag(x₁, …, xₙ) ⋊ Φ` is a Satake
  parameter of `σ` exactly if the numbers `√q ^ (n - 1) xᵢ` are the roots, with multiplicities, of the Hecke polynomial
  of `w`, where `q` is the number of elements of the residue field. Its coefficients are given by the eigenvalues of the
  Hecke operators on `w`, see `Functoriality.Examples.GeneralLinearHecke`.

## The proof

Let `N` be the group of upper triangular matrices over `F_v` with diagonal entries `1`, and `T = (F_vˣ)ⁿ` the group of
diagonal matrices. The Jacquet module of `σ` is the quotient `W_N` of the space `W` of `σ` by the vectors `σ(u) y - y`,
for `u ∈ N`. The group `T` acts on it.

* The image of `w` in `W_N` is not zero. TauCeti proves this for every nonzero vector that is fixed by the matrices in
  `GL_n(𝒪_v)` whose reduction is upper triangular with diagonal entries `1`
  (`Representation.iwahoriInvariantsToJacquetInvariants_injective`).
* The image of `w` generates `W_N` as a representation of `T`: the vectors `σ(g) w` span `W`, because `σ` is
  irreducible, and `g` is the product of an upper triangular matrix and an element of `GL_n(𝒪_v)`. The elements of `T`
  whose entries have order zero fix the image of `w`. So `W_N` is a cyclic module over the group algebra of
  `T / T(𝒪_v) = ℤⁿ`, and by the Nullstellensatz it has a quotient of dimension one
  (`exists_character_of_span_range_eq_top`).
* The quotient gives a linear form `l` on `W` with `l(w) = 1` and `l(σ(b) y) = χ(b) l(y)`, for an unramified character
  `χ` of the group of upper triangular matrices. The embedding sends a vector `y` to the function `g ↦ l(σ(g) y)`. The
  principal series is normalized, so its characters are the quotient of `χ` by the square root of the modulus character.

## References

* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed under an Iwahori
  subgroup*, Invent. Math. 35 (1976), 233–259.
* W. Casselman, *The unramified principal series of `p`-adic groups I. The spherical function*, Compositio Math. 40
  (1980), 387–406.
-/

@[expose] public section

open TauCeti Matrix
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F} {W : Type} [AddCommGroup W]
  [Module ℂ W] {σ : Representation ℂ (Points (generalLinear F n) v.Completion) W}

/-- A diagonal matrix whose entries have order zero is an integral point. -/
private theorem diagonal_mem_generalLinearIntegralPoints {t : Fin n → v.Completionˣ}
    (ht : ∀ i, v.completionPlace.ord (t i : v.Completion) = 0) :
    (generalLinearPoints F n v.Completion).symm (GeneralLinearGroup.diagonal t) ∈ generalLinearIntegralPoints n v := by
  rw [mem_generalLinearIntegralPoints_iff_forall, ← generalLinearPoints_apply, ContinuousMulEquiv.apply_symm_apply,
    GeneralLinearGroup.coe_diagonal_apply]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · obtain rfl | hij := eq_or_ne i j
    · rw [diagonal_apply_eq]
      exact v.completionPlace.mem_integers_iff_ord_nonneg.mpr (ht i).ge
    · rw [diagonal_apply_ne _ hij]
      exact zero_mem _
  · rw [det_diagonal, Place.ord_prod _ _ fun i _ ↦ (t i).ne_zero]
    exact Finset.sum_eq_zero fun i _ ↦ ht i

variable [IsGlobalFunctionField k F]

/-- The image in the Jacquet module of a nonzero vector that is fixed by the integral points is not zero. -/
private theorem coinvariantsMk_ne_zero (ρ : Representation ℂ (GL (Fin n) v.Completion) W) [ρ.IsSmooth] {w : W}
    (hw₀ : w ≠ 0) (hw : ∀ u ∈ HeckeRing.GLn.integralGL v.completionPlace.integers v.Completion (Fin n), ρ u w = w) :
    Representation.Coinvariants.mk (ρ.comp (upperUnitriangularGroup (Fin n) v.Completion).subtype) w ≠ 0 := by
  -- the ring of integers in the notation of the theorem in TauCeti
  have h𝒪 : v.completionPlace.integers = (Valued.v (R := v.Completion)).valuationSubring :=
    SetLike.coe_injective v.coe_completionPlace_integers
  rw [h𝒪] at hw
  have : CompactSpace (Valued.v (R := v.Completion)).valuationSubring := h𝒪 ▸ Adele.compactSpace_integers v
  have : CompactSpace ((iwahoriOne (Fin n) (Valued.v (R := v.Completion)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ v.Completion))) := isCompact_iff_compactSpace.mp isCompact_map_iwahoriOne
  -- an element of order `1` is a uniformizer
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have hv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := v.Completion))
  have ha' : Valued.v a = WithZero.exp (-1 : ℤ) := by
    rw [← v.completionPlace_valuation]
    exact (v.completionPlace.ord_eq_iff_valuation_eq_exp_neg ha).mp hϖ
  have h := Representation.iwahoriInvariantsToJacquetInvariants_injective ρ (hasUnitProOrder_of_algebra ℚ)
    (ϖ := .mk0 a ha) (hv.lt_one_iff_lt_one.mp (by rw [Units.val_mk0, ha']; exact WithZero.exp_lt_exp.mpr (by norm_num)))
    fun x hx ↦ hv.le_iff_le.mp (by
      rw [Units.val_mk0, ha']; exact lt_one_iff_le_exp_neg_one.mp (hv.lt_one_iff_lt_one.mpr hx))
  refine fun h' ↦ hw₀ (congrArg Subtype.val (h (a₁ := ⟨w, ?_⟩) (a₂ := 0) (Subtype.ext ?_)))
  · rintro ⟨_, u, -, rfl⟩
    exact hw _ ⟨u, rfl⟩
  · rw [Representation.coe_iwahoriInvariantsToJacquetInvariants_apply, map_zero]
    exact h'

/-- An irreducible smooth representation of `GL_n(F_v)` with a nonzero vector `w` fixed by the integral points has a
linear form `l` with `l(w) = 1` on which the upper triangular matrices act through an unramified character. -/
private theorem exists_linearForm (hσ : σ.IsIrreducible) (hs : σ.IsSmooth) {w : W} (hw₀ : w ≠ 0)
    (hw : ∀ u ∈ generalLinearIntegralPoints n v, σ u w = w) : ∃ (x : Fin n → ℂˣ) (l : W →ₗ[ℂ] ℂ), l w = 1 ∧
      ∀ (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) (y : W),
        l (σ b y) = generalLinearBorelCharacter (fun i ↦ unramifiedCharacter v.Completion (x i)) b * l y := by
  let e := generalLinearPoints F n v.Completion
  let ρ : Representation ℂ (GL (Fin n) v.Completion) W := σ.comp e.symm.toMulEquiv.toMonoidHom
  have : ρ.IsSmooth := Representation.IsSmooth.comp e.symm.continuous
  let pr := Representation.Coinvariants.mk (ρ.comp (upperUnitriangularGroup (Fin n) v.Completion).subtype)
  -- the group `B(F_v)` acts on the Jacquet module through the diagonal
  have hB (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) (y : W) :
      pr (σ b y) = ρ.jacquetRep (generalLinearBorelDiagonal n v b) (pr y) := by
    let d := generalLinearBorelDiagonal n v b
    let u := generalLinearBorelPoints n v b * (UpperTriangularGroup.diagonalHom d)⁻¹
    have hu : (u : GL (Fin n) v.Completion) ∈ upperUnitriangularGroup (Fin n) v.Completion := by
      refine UpperTriangularGroup.diag_eq_one_iff.mp ?_
      rw [map_mul, map_inv, UpperTriangularGroup.diag_diagonalHom]
      exact mul_inv_cancel d
    have h₁ : (u : GL (Fin n) v.Completion) * GeneralLinearGroup.diagonal d = e b := by
      rw [← UpperTriangularGroup.coe_diagonalHom, ← Subgroup.coe_mul, inv_mul_cancel_right]
      rfl
    have h₂ : σ b y = ρ u (ρ (GeneralLinearGroup.diagonal d) y) := by
      rw [← mul_apply_eq_comp, ← map_mul, h₁]
      exact congrArg (σ · y) (e.symm_apply_apply _).symm
    rw [h₂]
    exact (Representation.Coinvariants.mk_self_apply (ρ.comp (upperUnitriangularGroup (Fin n) v.Completion).subtype)
      ⟨u, hu⟩ _).trans (ρ.jacquetRep_apply_mk _ _).symm
  -- the action of a diagonal matrix on the image of `w` depends only on the orders of the entries
  obtain ⟨a, ha, hϖ⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  let ϖ : v.Completionˣ := .mk0 a ha
  let τ : Multiplicative (Fin n → ℤ) →* (Fin n → v.Completionˣ) :=
    { toFun := fun y i ↦ ϖ ^ y.toAdd i
      map_one' := funext fun i ↦ zpow_zero ϖ
      map_mul' := fun y y' ↦ funext fun i ↦ zpow_add ϖ _ _ }
  let o (t : Fin n → v.Completionˣ) : Multiplicative (Fin n → ℤ) :=
    .ofAdd fun i ↦ v.completionPlace.ord (t i : v.Completion)
  have hτ (t : Fin n → v.Completionˣ) : ρ.jacquetRep t (pr w) = ρ.jacquetRep (τ (o t)) (pr w) := by
    have h₁ (i : Fin n) : v.completionPlace.ord ((t / τ (o t)) i : v.Completion) = 0 := by
      have h₂ : ((t / τ (o t)) i : v.Completion) =
          (t i : v.Completion) / a ^ v.completionPlace.ord (t i : v.Completion) := by simp [τ, o, ϖ]
      rw [h₂, Place.ord_div _ (t i).ne_zero (zpow_ne_zero _ ha), Place.ord_zpow, hϖ, mul_one, sub_self]
    have h₂ : ρ.jacquetRep (t / τ (o t)) (pr w) = pr w :=
      (ρ.jacquetRep_apply_mk _ _).trans (congrArg pr (hw _ (diagonal_mem_generalLinearIntegralPoints h₁)))
    calc ρ.jacquetRep t (pr w) = ρ.jacquetRep (τ (o t) * (t / τ (o t))) (pr w) := by rw [mul_div_cancel]
      _ = _ := by rw [map_mul, mul_apply_eq_comp, h₂]
  -- so the Jacquet module is spanned by the images of this vector under `ℤⁿ`
  have hspan : Submodule.span ℂ (Set.range fun y ↦ (ρ.jacquetRep.comp τ) y (pr w)) = ⊤ := by
    have h₁ : LinearMap.range pr = ⊤ := LinearMap.range_eq_top.mpr (Representation.Coinvariants.mk_surjective _)
    rw [← top_le_iff, ← h₁, LinearMap.range_eq_map, ← hσ.span_range_apply_eq_top hw₀, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨b, u, hu, rfl⟩ := exists_eq_mul_generalLinearIntegralPoints g
    refine Submodule.subset_span ⟨o (generalLinearBorelDiagonal n v b), ?_⟩
    simp only [map_mul, mul_apply_eq_comp, hw u hu]
    exact ((hB b w).trans (hτ _)).symm
  obtain ⟨ξ, l, hlw, hl⟩ := exists_character_of_span_range_eq_top (ρ.jacquetRep.comp τ) (coinvariantsMk_ne_zero ρ hw₀
    fun u ⟨u', hu'⟩ ↦ hw _ ⟨u', hu'.trans (e.apply_symm_apply u).symm⟩) hspan
  -- the action of a diagonal matrix on all of the Jacquet module depends only on the orders of the entries
  have hT (t : Fin n → v.Completionˣ) : ρ.jacquetRep t = ρ.jacquetRep (τ (o t)) := by
    refine LinearMap.ext_on_range hspan fun y ↦ ?_
    change ρ.jacquetRep t (ρ.jacquetRep (τ y) (pr w)) = ρ.jacquetRep (τ (o t)) (ρ.jacquetRep (τ y) (pr w))
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm t, mul_comm (τ (o t)), map_mul,
      map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hτ]
  refine ⟨fun i ↦ ξ (.ofAdd (Pi.single i 1)), l.comp pr, hlw, fun b y ↦ ?_⟩
  rw [LinearMap.comp_apply, hB, hT]
  refine (hl _ _).trans (congrArg (fun c : ℂˣ ↦ (c : ℂ) * l (pr y)) ?_)
  -- the values of the character `ξ` of `ℤⁿ`
  have h₁ (y : Fin n → ℤ) : Multiplicative.ofAdd y = ∏ i, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ y i := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
  refine (congrArg ξ (h₁ _)).trans ((map_prod ξ _ _).trans ?_)
  rw [generalLinearBorelCharacter_apply]
  exact Finset.prod_congr rfl fun i _ ↦ (map_zpow ξ _ _).trans (unramifiedCharacter_completion_apply _ _).symm

/-- **Spherical representations are subrepresentations of principal series.** Let `σ` be an irreducible smooth
representation of `GL_n(F_v)` with a nonzero vector that is fixed by a hyperspecial subgroup. There are unramified
characters `χ₁, …, χₙ` of `F_vˣ` with an injective homomorphism from `σ` to their normalized principal series. In the
statement they are given by their values `xᵢ` at the uniformizers. -/
theorem exists_injective_intertwiningMap_principalSeries_generalLinear (hσ : σ.IsIrreducible) (hs : σ.IsSmooth)
    (h : ∃ K, IsHyperspecial (generalLinear F n) v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ (x : Fin n → ℂˣ) (f : σ.IntertwiningMap (principalSeries (generalLinearBorel n v)
      (generalLinearBorelCharacter fun i ↦ unramifiedCharacter v.Completion (x i))).toRepresentation),
        Function.Injective f := by
  obtain ⟨w, hw₀, hw⟩ := exists_forall_mem_generalLinearIntegralPoints_apply_eq h
  obtain ⟨x, l, hlw, hl⟩ := exists_linearForm hσ hs hw₀ hw
  -- divide the character by the square root of the modulus character
  let c (i : Fin n) : ℂˣ := sqrtResidueCard v ^ (2 * (i : ℤ) + 1 - n)
  have hc (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
      (generalLinearBorelCharacter (fun i ↦ unramifiedCharacter v.Completion (x i)) b : ℂ) =
        (Real.sqrt (MeasureTheory.Measure.modularCharacter b) : ℂ) *
          generalLinearBorelCharacter (fun i ↦ unramifiedCharacter v.Completion (x i / c i)) b := by
    rw [sqrt_modularCharacter_generalLinearBorel, ← Units.val_mul]
    simp only [generalLinearBorelCharacter_apply]
    rw [← Finset.prod_mul_distrib]
    refine congrArg Units.val (Finset.prod_congr rfl fun i _ ↦ ?_)
    simp only [MonoidHom.coe_ofClass, unramifiedCharacter_completion_apply]
    rw [← mul_zpow, mul_div_cancel]
  -- a vector `y` gives the function `g ↦ l(σ(g) y)`
  let f₀ : σ.IntertwiningMap (rightTranslation (Points (generalLinear F n) v.Completion)) :=
    { toLinearMap := LinearMap.pi fun g ↦ l.comp (σ g)
      isIntertwining' := fun h ↦ LinearMap.ext fun y ↦ funext fun g ↦
        congrArg l (DFunLike.congr_fun (map_mul σ g h) y).symm }
  let f := f₀.codRestrict (principalSeries (generalLinearBorel n v)
    (generalLinearBorelCharacter fun i ↦ unramifiedCharacter v.Completion (x i / c i))) fun y ↦
      ⟨Representation.mem_smoothVectors_iff.mpr (Subgroup.isOpen_mono (f₀.stabilizer_le y) (hs.isOpen_stabilizer y)),
        fun b g ↦ by
          rw [← hc]
          exact (congrArg l (DFunLike.congr_fun (map_mul σ _ g) y)).trans (hl b _)⟩
  refine ⟨fun i ↦ x i / c i, f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun h ↦ ?_⟩
  -- the homomorphism is not zero, because the function that belongs to `w` has the value `1` at `1`
  have h₁ : (f w).1 1 = 1 := (congrFun (f₀.codRestrict_apply_coe _ _ w) 1).trans
    ((congrArg l (DFunLike.congr_fun (map_one σ) w)).trans hlw)
  rw [h] at h₁
  exact zero_ne_one h₁

/-- **Existence of the Satake parameter for `GL_n`**: an irreducible smooth representation of `GL_n(F_v)` with a nonzero
vector that is fixed by a hyperspecial subgroup has a Satake parameter of the form `diag(x₁, …, xₙ) ⋊ Φ`. This is the
statement of `exists_isSatakeParameter` for `GL_n`. -/
theorem exists_isSatakeParameter_generalLinear (Φ : GeometricFrobenius v) (hσ : σ.IsIrreducible) (hs : σ.IsSmooth)
    (h : ∃ K, IsHyperspecial (generalLinear F n) v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) : ∃ x : Fin n → ℂˣ,
      IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element) := by
  obtain ⟨x, f, hf⟩ := exists_injective_intertwiningMap_principalSeries_generalLinear hσ hs h
  exact ⟨x, isSatakeParameter_generalLinearParameter_iff.mpr ⟨h, 1, .of_injective f hf⟩⟩

/-- **The Satake parameters of a spherical representation of `GL_n(F_v)`** are the elements of one conjugacy class: for
an irreducible smooth representation `σ` with a nonzero vector that is fixed by a hyperspecial subgroup, there is an
element `diag(x₁, …, xₙ) ⋊ Φ` such that the Satake parameters of `σ` are its conjugates under the dual group. -/
theorem exists_forall_isSatakeParameter_generalLinear_iff (Φ : GeometricFrobenius v) (hσ : σ.IsIrreducible)
    (hs : σ.IsSmooth) (h : ∃ K, IsHyperspecial (generalLinear F n) v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w) :
    ∃ x : Fin n → ℂˣ, ∀ y : (generalLinearDualGroup F n).LGroup k,
      IsSatakeParameter (generalLinearDualGroup F n) Φ σ y ↔ ∃ g : (generalLinearDualGroup F n).Points,
        y = SemidirectProduct.inl g * generalLinearParameter x Φ.element * (SemidirectProduct.inl g)⁻¹ := by
  obtain ⟨x, hx⟩ := exists_isSatakeParameter_generalLinear Φ hσ hs h
  exact ⟨x, fun y ↦ ⟨hx.exists_conj_generalLinear, fun ⟨g, hg⟩ ↦ hg ▸ hx.conj g⟩⟩

/-- **The Satake parameter and the Hecke eigenvalues.** Let `σ` be an irreducible smooth representation of `GL_n(F_v)`
and `w ≠ 0` a vector that is fixed by the integral points. Let `T j` be the eigenvalue on `w` of the operator of the
double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries `ϖ`, for `j = 0, …, n`. Then `diag(x₁, …, xₙ) ⋊ Φ` is a
Satake parameter of `σ` exactly if the Hecke polynomial `∑ⱼ (-1) ^ j q ^ (j (j - 1) / 2) (T j) X ^ (n - j)` is the
product of the factors `X - √q ^ (n - 1) xᵢ`. -/
theorem isSatakeParameter_generalLinearParameter_iff_glnHeckePolynomial (Φ : GeometricFrobenius v)
    (hσ : σ.IsIrreducible) (hs : σ.IsSmooth) {w : W} (hw₀ : w ≠ 0)
    (hw : ∀ u ∈ generalLinearIntegralPoints n v, σ u w = w) {ϖ : v.Completionˣ}
    (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) {T : Fin (n + 1) → ℂ}
    (hT : ∀ j : Fin (n + 1),
      σ.doubleCosetOperator (generalLinearIntegralPoints n v) (generalLinearHeckeElement n ϖ j) w = T j • w)
    {x : Fin n → ℂˣ} :
    IsSatakeParameter (generalLinearDualGroup F n) Φ σ (generalLinearParameter x Φ.element) ↔
      glnHeckePolynomial n (Nat.card v.ResidueField : ℂ) T =
        ∏ i, (Polynomial.X - Polynomial.C ((sqrtResidueCard v : ℂ) ^ (n - 1) * x i)) := by
  refine ⟨fun hx ↦ hx.glnHeckePolynomial_eq_prod_X_sub_C hw₀ hw hϖ hT, fun hx ↦ ?_⟩
  -- compare with a parameter `y`, which exists: the entries are the roots of the same polynomial
  obtain ⟨y, hy⟩ := exists_isSatakeParameter_generalLinear Φ hσ hs
    ⟨_, isHyperspecial_generalLinearIntegralPoints, w, hw₀, hw⟩
  obtain ⟨s, hs⟩ := Polynomial.exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C
    ((hy.glnHeckePolynomial_eq_prod_X_sub_C hw₀ hw hϖ hT).symm.trans hx)
  have h₁ : x = y ∘ s := funext fun i ↦ Units.ext
    (mul_left_cancel₀ (pow_ne_zero (n - 1) (sqrtResidueCard v).ne_zero) (hs i))
  exact h₁ ▸ hy.generalLinearParameter_comp_perm s

end Functoriality
