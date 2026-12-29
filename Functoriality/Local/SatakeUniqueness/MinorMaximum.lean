/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Minor
public import Functoriality.Local.SatakeUniqueness.Basic
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Group.MaximalTorus.Cocharacter
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Local.ReductiveModel.Iwasawa
import Functoriality.Local.ReductiveModel.MinorIntegral
import Functoriality.Local.ReductiveModel.Weights
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# The largest value of a minor on a double coset

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`, let `K = 𝒢(𝒪)`, let `T`
be a maximal split torus of `𝒢`, let `ϖ` be a uniformizer, and let `ψ` be a regular cocharacter of `T`. For a
cocharacter `y` in the closed chamber of `ψ` let `f` be a minor for `y` (`IsMinor`). It is an integral function with
`f (p g) = f p * f g` for `p ∈ P(y⁻¹)` and `f (g p) = f g * f p` for `p ∈ P(y)`.

* `IsRegularCocharacter.exists_ofConv_eq_mul`: if `lam` is antidominant for `ψ`, then the value of `f` at a point of the
  double coset `K lam(ϖ) K` is an integral multiple of its value at `lam(ϖ)`.
* `IsRegularCocharacter.mem_integralPoints_of_forall_ofConv_mem`: a point `n` of `U(ψ)(F)` is integral if the minor
  `adjointMinor (T.cocharacter ψ)` has integral values on the coset `n K`.
* `MaximalSplitTorus.IsDominant.inv`: if `μ` is dominant for `ψ`, then `μ⁻¹` is dominant for `ψ⁻¹`.

The uniqueness in the Cartan decomposition and the triangularity of the Satake transform follow from these facts in
`Functoriality.Local.SatakeUniqueness.Dominant`.

## The proof

**Opposite cocharacters.** The definition of dominance is only about the weights of the split torus that are positive on
`ψ`, and it is not obvious that the inverse of a weight is a weight. But `μ` is dominant for the regular cocharacter `ψ`
if and only if `P(ψ) ⊆ P(μ)`. Over the algebraic closure `ψ` and `μ` are cocharacters of the maximal torus `Z(ψ)`, and
the inverse of a root is a root, so `P(ψ⁻¹) ⊆ P(μ⁻¹)`.

**The double coset.** Let `t = lam(ϖ)`. If `x = p n` with integral points `p` of `P(ψ⁻¹)` and `n` of `U(ψ)`, then
`x t x' = p t (t⁻¹ n t) x'` for `x' ∈ K`, and `t⁻¹ n t` is integral, because `lam` is antidominant. So
`f (x t x') = f p * f t * f (t⁻¹ n t x')`, and the claim holds for `x`.

Not every point `x ∈ K` is of this form. We take for `p` and `n` the universal points, with values in the coordinate
ring `B` of `P(ψ⁻¹) × U(ψ)`. This algebra is flat over `𝒪`. In the special fibre the big cell `P(ψ⁻¹) U(ψ)` is dense, so
`ϖ` divides a function on `𝒢` if it divides its value at `p n`. Hence a function on the generic fibre is a function on
`𝒢` if its value at `p n` lies in `B`. By the computation above this holds for the function `x ↦ f (x t x') / f t`, so
this function has integral values at all points `x ∈ K`.

**The unipotent radical.** Let `n⁻¹ = k p` be the Iwasawa decomposition for `P(ψ⁻¹)`, with `k ∈ K` and `p ∈ P(ψ⁻¹)(F)`.
The function `g ↦ f (p n g)` is integral, because `p n = k⁻¹`, and it is the product of `f p` with the function
`g ↦ f (n g)`. The inverse of `f p` is `f (p⁻¹) = f (n k)`, which is integral by assumption. So the function
`g ↦ f (n g)` is integral, and `n` is integral, because the minor is faithful (`IsFaithfulMinor`).
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

/-! ### The universal point of the big cell -/

section Universal

variable {R C B : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing B] [Algebra R B]
  (l : C →ₐc[R] LaurentPolynomial R)

/-- A homomorphism from the coordinate ring of `P(l)` gives a point of `P(l)`. -/
private theorem toConv_comp_mk_mem_parabolic
    (g : C ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal →ₐ[R] B) :
    toConv (g.comp (Ideal.Quotient.mkₐ R _)) ∈ Cocharacter.parabolic B l := by
  rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro c hc
  exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc))).trans (map_zero g)

/-- A homomorphism from the coordinate ring of `U(l)` gives a point of `U(l)`. -/
private theorem toConv_comp_mk_mem_unipotent
    (g : C ⧸ l.unipotentDefiningHopfIdeal.toIdeal →ₐ[R] B) :
    toConv (g.comp (Ideal.Quotient.mkₐ R _)) ∈ Cocharacter.unipotent B l := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro c hc
  exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc))).trans (map_zero g)

/-- **The big cell is dense.** Let `l` be a cocharacter of a smooth connected affine group over a field. There are a
point `p` of `P(-l)` and a point `n` of `U(l)` with values in some algebra such that only the function `0` vanishes at
`p * n`. -/
private theorem exists_forall_apply_eq_zero {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B), ∃ p ∈ Cocharacter.parabolic B l.oppositeCocharacter,
      ∃ n ∈ Cocharacter.unipotent B l, ∀ c : H, (p * n).ofConv c = 0 → c = 0 := by
  let I := Cocharacter.parabolicDefiningHopfIdeal l.oppositeCocharacter
  let J := l.unipotentDefiningHopfIdeal
  let i₁ : H ⧸ I.toIdeal →ₐ[k] (H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal) := Algebra.TensorProduct.includeLeft
  let i₂ : H ⧸ J.toIdeal →ₐ[k] (H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal) := Algebra.TensorProduct.includeRight
  have h : toConv l.parabolicBigCellCoordinateMap =
      toConv (i₁.comp (Ideal.Quotient.mkₐ k _)) * toConv (i₂.comp (Ideal.Quotient.mkₐ k _)) :=
    l.toConv_comp_parabolicBigCellCoordinateMap (.id k _)
  refine ⟨(H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal), inferInstance, inferInstance, _, toConv_comp_mk_mem_parabolic _ i₁, _,
    toConv_comp_mk_mem_unipotent _ i₂, fun c hc ↦ ?_⟩
  rw [← h] at hc
  have hinj := l.injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul
  rw [← l.parabolicBigCellCoordinateMap_toLinearMap] at hinj
  exact hinj (hc.trans (map_zero _).symm)

/-- **The universal point of the big cell.** Let `l` be a cocharacter of a smooth affine group over a local ring `R`
whose maximal ideal is generated by `ϖ`, and let the special fibre be connected. There are a point `p` of `P(-l)` and a
point `n` of `U(l)` with values in some flat `R`-algebra such that a function is divisible by `ϖ` as soon as its value
at `p * n` is. -/
private theorem exists_flat_forall_dvd [IsLocalRing R] [Algebra.Smooth R C]
    [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] C))] {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ}) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Module.Flat R B ∧
      ∃ p ∈ Cocharacter.parabolic B l.oppositeCocharacter, ∃ n ∈ Cocharacter.unipotent B l,
        ∀ c : C, algebraMap R B ϖ ∣ (p * n).ofConv c → algebraMap R C ϖ ∣ c := by
  let I := Cocharacter.parabolicDefiningHopfIdeal l.oppositeCocharacter
  let J := l.unipotentDefiningHopfIdeal
  let i₁ : C ⧸ I.toIdeal →ₐ[R] (C ⧸ I.toIdeal) ⊗[R] (C ⧸ J.toIdeal) := Algebra.TensorProduct.includeLeft
  let i₂ : C ⧸ J.toIdeal →ₐ[R] (C ⧸ I.toIdeal) ⊗[R] (C ⧸ J.toIdeal) := Algebra.TensorProduct.includeRight
  refine ⟨(C ⧸ I.toIdeal) ⊗[R] (C ⧸ J.toIdeal), inferInstance, inferInstance, inferInstance, _,
    toConv_comp_mk_mem_parabolic _ i₁, _, toConv_comp_mk_mem_unipotent _ i₂, fun c hc ↦ ?_⟩
  -- the point `p' * n'` of the big cell of the special fibre is the image of `p * n`
  obtain ⟨B', _, _, p', hp', n', hn', h⟩ := exists_forall_apply_eq_zero (l.baseChangeCocharacter (ResidueField R))
  let _ : Algebra R B' := ((algebraMap (ResidueField R) B').comp (algebraMap R (ResidueField R))).toAlgebra
  have : IsScalarTower R (ResidueField R) B' := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨p₁, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := ResidueField R) (A := C) (R := B')).surjective p'
  obtain ⟨n₁, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := ResidueField R) (A := C) (R := B')).surjective n'
  rw [← baseChangeCocharacter_oppositeCocharacter, Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    at hp'
  rw [Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff,
    ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hn'
  let g : (C ⧸ I.toIdeal) ⊗[R] (C ⧸ J.toIdeal) →ₐ[R] B' := Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ I.toIdeal p₁.ofConv hp') (Ideal.Quotient.liftₐ J.toIdeal n₁.ofConv hn') fun _ _ ↦ .all _ _
  have hg : AlgHom.mapValue g (toConv (i₁.comp (Ideal.Quotient.mkₐ R _)) * toConv (i₂.comp (Ideal.Quotient.mkₐ R _))) =
      p₁ * n₁ := by
    rw [map_mul]
    congr 1
    · ext c
      simp only [g, i₁, AlgHom.mapValue_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · ext c
      simp only [g, i₂, AlgHom.mapValue_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
  obtain ⟨b, hb⟩ := hc
  have hϖ₀ : algebraMap R B' ϖ = 0 := by
    rw [IsScalarTower.algebraMap_apply R (ResidueField R) B', ResidueField.algebraMap_eq,
      (residue_eq_zero_iff ϖ).mpr (hϖ ▸ Ideal.mem_span_singleton_self ϖ), map_zero]
  have h₁ : (p₁ * n₁).ofConv c = 0 := by
    rw [← hg, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hb, map_mul, AlgHom.commutes, hϖ₀, zero_mul]
  have h₂ := h (1 ⊗ₜ c) (by
    rwa [← map_mul, ← AlgHom.baseChangePointsMulEquiv_symm_apply, MulEquiv.symm_apply_apply])
  have h₃ : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R C)) c = 0 :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C (maximalIdeal R)).injective (h₂.trans (map_zero _).symm)
  rwa [Ideal.Quotient.eq_zero_iff_mem, hϖ, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h₃

end Universal

/-- **Functions with integral values at the universal point are integral.** Let `R` be a discrete valuation ring with
the uniformizer `ϖ` and the fraction field `K`, and let `x : C → B` be a homomorphism to a flat `R`-algebra such that
`ϖ` divides an element of `C` if it divides its image. If the image of `z ∈ K ⊗ C` comes from `B`, then `z` comes from
`C`. -/
private theorem exists_eq_one_tmul {R K C B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing C] [Algebra R C] [CommRing B] [Algebra R B] [Module.Flat R B] {ϖ : R}
    (hϖ : Irreducible ϖ) {x : C →ₐ[R] B} (hx : ∀ c, algebraMap R B ϖ ∣ x c → algebraMap R C ϖ ∣ c) {z : K ⊗[R] C}
    {b : B} (hz : Algebra.TensorProduct.map (.id K K) x z = 1 ⊗ₜ b) : ∃ c : C, z = 1 ⊗ₜ c := by
  have hϖ₀ : algebraMap R K ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  have hinj : Function.Injective fun b : B ↦ (1 : K) ⊗ₜ[R] b :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  -- a multiple of `z` by a power of `ϖ` comes from `C`
  have key (n : ℕ) (a : C) (ha : ϖ ^ n • z = 1 ⊗ₜ a) : ∃ c : C, z = 1 ⊗ₜ c := by
    induction n generalizing a with
    | zero => exact ⟨a, by rwa [pow_zero, one_smul] at ha⟩
    | succ n ih =>
      have h₁ : x a = ϖ ^ (n + 1) • b := hinj (by
        have h := congrArg ((Algebra.TensorProduct.map (.id K K) x).restrictScalars R) ha
        rw [map_smul] at h
        simpa [hz] using h.symm)
      obtain ⟨a', rfl⟩ := hx a ⟨ϖ ^ n • b, by rw [h₁, pow_succ', mul_smul, Algebra.smul_def]⟩
      refine ih a' (smul_right_injective _ hϖ₀ ?_)
      simp only [algebraMap_smul]
      rw [← mul_smul, ← pow_succ', ha, ← Algebra.smul_def, tmul_smul]
  have := (isLocalizedModule_iff_isBaseChange (nonZeroDivisors R) K (TensorProduct.mk R K C 1)).mpr
    (TensorProduct.isBaseChange R C K)
  obtain ⟨⟨a, d⟩, had⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K C 1) z
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero d) hϖ
  refine key n ((w⁻¹ : Rˣ) • a) ?_
  have h : (d : R) • z = 1 ⊗ₜ a := had
  rw [hw, mul_smul] at h
  rw [Units.smul_def, tmul_smul, ← h, ← mul_smul, Units.inv_mul, one_smul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}

/-! ### Opposite cocharacters -/

/-- The pairing of the inverse of a character with a cocharacter. -/
private theorem pairing_inv_left {X : Type*} [CommGroup X] (χ : X) (ψ : X →* Multiplicative ℤ) :
    DiagonalizableGroup.pairing χ⁻¹ ψ = -DiagonalizableGroup.pairing χ ψ := by
  rw [DiagonalizableGroup.pairing_def, map_inv, toAdd_inv, DiagonalizableGroup.pairing_def]

/-- **The opposites of dominant cocharacters**: if `μ` lies in the closed chamber of the regular cocharacter `ψ`, then
`μ⁻¹` lies in the closed chamber of `ψ⁻¹`. In other words, the weights of the split torus that are negative on `ψ` are
not positive on `μ`. -/
theorem MaximalSplitTorus.IsDominant.inv (h𝒢 : 𝒢.IsReductive) {ψ μ : T.CocharacterGroup}
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hμ : T.IsDominant ψ μ) : T.IsDominant ψ⁻¹ μ⁻¹ := by
  let k := AlgebraicClosure F
  let A := FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord
  have hH : reductiveCommHopfAlgProperty k A :=
    ((reductiveCommHopfAlgPropertyOver_iff _ _).mp h𝒢.reductiveCommHopfAlgPropertyOver).2 k
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  -- over the algebraic closure `Z(ψ)` is a maximal torus `S`, and `ψ` and `μ` are cocharacters of `S`
  have h₁ := hψ k
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal, ← T.cocharacter_fiberMap] at h₁
  obtain ⟨S, hS⟩ := HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus h₁
  obtain ⟨ψ', hψ', -⟩ := exists_cocharacter_eq_of_definingIdeal_eq hH S hS
  obtain ⟨μ', hμ'⟩ := exists_cocharacter_eq_of_ker_le S.surjective (l := (T.fiberMap k).cocharacter μ) fun x hx ↦
    (T.fiberMap k).ker_le_ker_cocharacter μ ((T.fiberMap k).leviDefiningHopfIdeal_cocharacter_le_ker ψ
      (HopfIdeal.mem_toIdeal.mpr
        (hS ▸ (S.mem_definingIdeal x).mpr (BialgHom.mem_ker_toAlgHom_toRingHom.mp hx))))
  -- so `P(ψ) ⊆ P(μ)` implies `P(ψ⁻¹) ⊆ P(μ⁻¹)`, because the inverse of a root is a root
  have h₂ := (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := A) (T.fiberMap k) ψ μ).mpr fun χ hχ h ↦ by
    rw [T.nontrivialAdjointWeights_fiberMap k] at hχ
    exact hμ χ hχ (h.lt_of_ne' ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ))
  rw [← hψ', ← hμ', BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff] at h₂
  have h₃ := (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := A) S.coordinateMap.hom ψ'⁻¹ μ'⁻¹).mpr
    fun α hα h ↦ by
      have h₄ := h₂ α⁻¹ (inv_mem_nontrivialAdjointWeights hH S hα)
      rw [pairing_inv_left, pairing_inv_left] at h₄
      rw [DiagonalizableGroup.pairing_inv_right] at h ⊢
      exact h₄ h
  rw [BialgHom.cocharacter_inv, BialgHom.cocharacter_inv, hψ', hμ', ← BialgHom.cocharacter_inv,
    ← BialgHom.cocharacter_inv] at h₃
  exact fun χ hχ h ↦ (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := A) (T.fiberMap k) ψ⁻¹ μ⁻¹).mp h₃ χ
    ((T.nontrivialAdjointWeights_fiberMap k).symm ▸ hχ) h.le

/-! ### The largest value on a double coset -/

section Translate

variable {R C A B : Type} [CommRing R] [CommRing C] [HopfAlgebra R C] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B]

/-- Conjugation with the value `l(a)` of a cocharacter is defined on `P(l)` for every element `a` of the ring of values,
also if `a` becomes invertible only in a larger ring. -/
private theorem exists_mapValue_eq_conj (j : B →ₐ[R] A) {l : C →ₐc[R] LaurentPolynomial R} {n : WithConv (C →ₐ[R] B)}
    (hn : n ∈ Cocharacter.parabolic B l) {b : B} {u : Aˣ} (hu : (u : A) = j b) :
    ∃ n' : WithConv (C →ₐ[R] B), AlgHom.mapValue j n' =
      Cocharacter.pointsHom A l u * AlgHom.mapValue j n * (Cocharacter.pointsHom A l u)⁻¹ := by
  refine ⟨toConv (((Polynomial.aeval b).restrictScalars R).comp (Cocharacter.extend B l ⟨n, hn⟩).ofConv), ?_⟩
  rw [← Cocharacter.toConv_aeval_unit_comp_extend ⟨_, Subgroup.mem_comap.mp (Cocharacter.parabolic_le_comap j hn)⟩,
    Cocharacter.extend_mapValue j ⟨n, hn⟩]
  ext c
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hu]
  exact Polynomial.map_aeval_eq_aeval_map (φ := (j : B →+* A)) (ψ := (j : B →+* A)) rfl _ b

/-- The value of a function at the image of a point under a homomorphism of value rings. -/
private theorem mapValue_ofConv_apply (j : B →ₐ[R] A) (x : WithConv (C →ₐ[R] B)) (c : C) :
    (AlgHom.mapValue j x).ofConv c = j (x.ofConv c) := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-- The extension of the scalars of the homomorphism that is given by a point. -/
private theorem baseChangePointsMulEquiv_mapValue_includeRight (x : WithConv (C →ₐ[R] B)) :
    (AlgHom.baseChangePointsMulEquiv (K := A)
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) x)).ofConv =
        Algebra.TensorProduct.map (.id A A) x.ofConv :=
  Algebra.TensorProduct.ext' fun s c ↦ by
    simp [smul_tmul']

/-- The value of `f` at `h * n`, for a point `n` over `B`, is the value at `h` of the right translate of `f` by `n`. -/
private theorem mul_mapValue_apply [Algebra A B] [IsScalarTower R A B] (h : WithConv (C →ₐ[R] B))
    (n : WithConv (C →ₐ[R] A)) (f : C) :
    (h * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) n).ofConv f =
      (AlgHom.baseChangePointsMulEquiv (K := A) h).ofConv
        (HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := A) n) (1 ⊗ₜ f)) := by
  have h₁ := congrArg (fun x ↦ x.ofConv (1 ⊗ₜ f)) (HopfAlgebra.comp_rightTranslationAlgHom
    (AlgHom.baseChangePointsMulEquiv (K := A) h) (AlgHom.baseChangePointsMulEquiv (K := A) n))
  refine Eq.trans ?_ h₁.symm
  rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, map_mul, MulEquiv.symm_apply_apply,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue, MulEquiv.symm_apply_apply]
  rfl

end Translate

variable {ψ : T.CocharacterGroup}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse of a regular cocharacter of the split torus is regular. -/
private theorem IsRegularCocharacter.inv (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) :
    IsRegularCocharacter 𝒢 (T.cocharacter ψ⁻¹) := by
  rw [MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv]
  exact hψ.oppositeCocharacter

/-- If `y` is dominant for a regular `ψ`, then `P(ψ) ⊆ P(y)` for the points of the model with values in every algebra
over `F`. -/
private theorem IsRegularCocharacter.parabolic_le (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {y : T.CocharacterGroup} (hy : T.IsDominant ψ y) (A : Type) [CommRing A] [Algebra 𝒪[F] A] [Algebra F A]
    [IsScalarTower 𝒪[F] F A] :
    Cocharacter.parabolic A (T.cocharacter ψ) ≤ Cocharacter.parabolic A (T.cocharacter y) := by
  intro g hg
  obtain ⟨g, rfl⟩ := (genericPointsEquiv 𝒢 A).surjective g
  rw [genericPointsEquiv_mem_parabolic_iff, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg ⊢
  exact CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (hy.parabolicDefiningHopfIdeal_le h𝒢 hψ) _ hg

/-- **The largest value of a minor on a double coset.** Let `ψ` be a regular cocharacter of the split torus, let `y` be
dominant and let `lam` be antidominant for `ψ`. The value of a minor `f` for `y` at a point `x lam(ϖ) x'` of the double
coset `K lam(ϖ) K` is an integral multiple of its value at `lam(ϖ)`. -/
theorem IsRegularCocharacter.exists_ofConv_eq_mul (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {y lam : T.CocharacterGroup} (hy : T.IsDominant ψ y) (hlam : T.IsDominant ψ lam⁻¹) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
    {u : Fˣ} (hu : (u : F) = ϖ) {f : 𝒢.coord} (hf : IsMinor 𝒢 (T.cocharacter y) f) {x x' : WithConv (H →ₐ[F] F)}
    (hx : x ∈ 𝒢.integralPoints) (hx' : x' ∈ 𝒢.integralPoints) :
    ∃ b ∈ 𝒪[F], (genericPointsEquiv 𝒢 F (x * Cocharacter.pointsHom F (T.generic lam) u * x')).ofConv f =
      (genericPointsEquiv 𝒢 F (Cocharacter.pointsHom F (T.generic lam) u)).ofConv f * b := by
  have := 𝒢.smooth
  have := h𝒢.isDomain_tensorProduct_coord (ResidueField 𝒪[F])
  -- the universal point `p * n` of the big cell `P(-ψ) U(ψ)`
  obtain ⟨B, _, _, _, p, hp, n, hn, hdvd⟩ := exists_flat_forall_dvd (T.cocharacter ψ) hϖ.maximalIdeal_eq
  obtain ⟨x₀, hx₀⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hx
  obtain ⟨x₀', hx₀'⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hx'
  rw [map_mul, map_mul, genericPointsEquiv_pointsHom, ← hx₀, ← hx₀']
  set t := Cocharacter.pointsHom F (T.cocharacter lam) u with ht
  let i : F →ₐ[𝒪[F]] F ⊗[𝒪[F]] B := IsScalarTower.toAlgHom 𝒪[F] F (F ⊗[𝒪[F]] B)
  let j : B →ₐ[𝒪[F]] F ⊗[𝒪[F]] B := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective 𝒪[F] F)
  -- the point `n' = t⁻¹ n t` is integral, because `U(ψ) ⊆ P(ψ) ⊆ P(lam⁻¹)`
  obtain ⟨n', hn'⟩ := exists_mapValue_eq_conj j ((mapValue_mem_parabolic_iff hj).mp
    (hψ.parabolic_le h𝒢 hlam _ (Cocharacter.parabolic_le_comap j (Cocharacter.unipotent_le_parabolic hn))))
    (b := algebraMap 𝒪[F] B ϖ) (u := Units.map i.toMonoidHom u)
    ((congrArg i hu).trans ((i.commutes ϖ).trans (j.commutes ϖ).symm))
  have ht' : AlgHom.mapValue i t = Cocharacter.pointsHom _ (T.cocharacter lam) (Units.map i.toMonoidHom u) :=
    Cocharacter.mapValue_pointsHom i _ u
  have ht'' : Cocharacter.pointsHom _ (T.cocharacter lam⁻¹) (Units.map i.toMonoidHom u) =
      (AlgHom.mapValue i t)⁻¹ := by
    rw [ht', MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv, Cocharacter.pointsHom_oppositeCocharacter,
      map_inv]
  rw [ht'', inv_inv] at hn'
  -- so `f (p n t x') = f (p) f (t) f (n' x')`, and `f (p) f (n' x')` is integral
  have hopp : (T.cocharacter y).oppositeCocharacter = T.cocharacter y⁻¹ := (BialgHom.cocharacter_inv _ _).symm
  have hp' : AlgHom.mapValue j p ∈ Cocharacter.parabolic _ (T.cocharacter y).oppositeCocharacter := by
    rw [hopp]
    rw [← BialgHom.cocharacter_inv] at hp
    exact hψ.inv.parabolic_le h𝒢 (hy.inv h𝒢 hψ) _ (Cocharacter.parabolic_le_comap j hp)
  have htp : AlgHom.mapValue i t ∈ Cocharacter.parabolic _ (T.cocharacter y).oppositeCocharacter := by
    rw [hopp, ht']
    exact Cocharacter.levi_le_parabolic (MaximalSplitTorus.pointsHom_cocharacter_mem_levi _ _ _)
  have ht₀ : t.ofConv f ≠ 0 := fun h ↦ by
    have h₁ := hf.mul_apply F t⁻¹ (by
      rw [hopp]
      exact inv_mem (Cocharacter.levi_le_parabolic (MaximalSplitTorus.pointsHom_cocharacter_mem_levi _ _ _))) t
    rw [inv_mul_cancel, hf.apply_one, h, mul_zero] at h₁
    exact one_ne_zero h₁
  have key : (AlgHom.mapValue j (p * n) * AlgHom.mapValue i (t * AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x₀')).ofConv f =
      i (t.ofConv f) * j (p.ofConv f * (n' * AlgHom.mapValue (Algebra.ofId 𝒪[F] B) x₀').ofConv f) := by
    have h₁ : AlgHom.mapValue j (p * n) * AlgHom.mapValue i (t * AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x₀') =
        AlgHom.mapValue j p * (AlgHom.mapValue i t *
          AlgHom.mapValue j (n' * AlgHom.mapValue (Algebra.ofId 𝒪[F] B) x₀')) := by
      rw [map_mul, map_mul, map_mul, hn', AlgHom.mapValue_mapValue_ofId, AlgHom.mapValue_mapValue_ofId]
      group
    rw [h₁, hf.mul_apply _ _ hp', hf.mul_apply _ _ htp, mapValue_ofConv_apply, mapValue_ofConv_apply,
      mapValue_ofConv_apply, map_mul]
    ring
  -- so the right translate of `f` by `t x'`, divided by `f (t)`, has coefficients in `𝒪[F]`
  obtain ⟨c, hc⟩ := exists_eq_one_tmul (K := F) hϖ hdvd (z := (t.ofConv f)⁻¹ • HopfAlgebra.rightTranslationAlgHom
      (AlgHom.baseChangePointsMulEquiv (K := F) (t * AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x₀')) (1 ⊗ₜ f))
      (b := p.ofConv f * (n' * AlgHom.mapValue (Algebra.ofId 𝒪[F] B) x₀').ofConv f) (by
    rw [map_smul, ← baseChangePointsMulEquiv_mapValue_includeRight, ← mul_mapValue_apply]
    refine (congrArg _ key).trans ?_
    have h₂ (a : F) (b : F ⊗[𝒪[F]] B) : i a * b = a • b := (Algebra.smul_def a b).symm
    rw [h₂, smul_smul, inv_mul_cancel₀ ht₀, one_smul]
    rfl)
  refine ⟨x₀.ofConv c, (x₀.ofConv c).2, ?_⟩
  have h₃ := mul_mapValue_apply (AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x₀)
    (t * AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x₀') f
  have hid : IsScalarTower.toAlgHom 𝒪[F] F F = .id 𝒪[F] F := AlgHom.ext fun _ ↦ rfl
  rw [(inv_smul_eq_iff₀ ht₀).mp hc, map_smul, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul,
    mapValue_ofConv_apply, smul_eq_mul, hid, AlgHom.mapValue_id, MonoidHom.id_apply, ← mul_assoc] at h₃
  exact h₃

/-! ### Integral points of the unipotent radical -/

/-- **A point `n` of `U(ψ)` over `F` is integral if the minor of `ψ` is integral on `n K`**, for a regular cocharacter
`ψ` of the split torus. -/
theorem IsRegularCocharacter.mem_integralPoints_of_forall_ofConv_mem (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {n : WithConv (H →ₐ[F] F)}
    (hn : n ∈ Cocharacter.unipotent F (T.generic ψ))
    (h : ∀ k ∈ 𝒢.integralPoints, (genericPointsEquiv 𝒢 F (n * k)).ofConv (adjointMinor (T.cocharacter ψ)) ∈ 𝒪[F]) :
    n ∈ 𝒢.integralPoints := by
  set f := adjointMinor (T.cocharacter ψ)
  have hf : IsMinor 𝒢 (T.cocharacter ψ) f := isMinor_adjointMinor _
  -- the Iwasawa decomposition `n⁻¹ = k p` for the opposite Borel subgroup
  obtain ⟨k, hk, p, hp, hkp⟩ := hψ.inv.exists_eq_integralPoints_mul_parabolic h𝒢 n⁻¹
  have hpn : p * n = k⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← inv_inj, mul_inv_rev, mul_inv_rev, hkp]; group
  -- the value of the minor at `p` has an integral inverse, the value at `p⁻¹ = n k`
  have hp' := (genericPointsEquiv_mem_parabolic_iff _).mpr hp
  rw [MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv] at hp'
  have hn' := (genericPointsEquiv_mem_unipotent_iff _).mpr hn
  obtain ⟨a, ha⟩ : ∃ a : 𝒪[F], (a : F) * (genericPointsEquiv 𝒢 F p).ofConv f = 1 := by
    have h₁ := h k hk
    rw [show n * k = p⁻¹ by rw [eq_inv_iff_mul_eq_one, mul_assoc, ← hkp, mul_inv_cancel], map_inv] at h₁
    refine ⟨⟨_, h₁⟩, (hf.mul_apply F _ (inv_mem hp') _).symm.trans ?_⟩
    rw [inv_mul_cancel, hf.apply_one]
  -- so the left translate of the minor by `n` is integral, as a multiple of the left translate by `p n = k⁻¹`
  obtain ⟨x, hx⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp (hpn ▸ inv_mem hk)
  have h₁ : HopfAlgebra.leftTranslationAlgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := F) (genericPointsEquiv 𝒢 F (p * n))) (1 ⊗ₜ f) =
        (1 : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f := by
    have h₀ := DFunLike.congr_fun (AlgHom.pointsBaseChange_def (k := 𝒪[F]) (A := 𝒢.coord) F) x
    rw [← HopfAlgebra.leftTranslationAlgEquiv_pointsBaseChange_tmul, h₀, ← hx]
    rfl
  rw [map_mul, map_mul, HopfAlgebra.leftTranslationAlgEquiv_mul, AlgEquiv.mul_apply,
    hf.leftTranslationAlgEquiv_eq_smul hp', map_smul] at h₁
  -- the minor is faithful, so `n` is integral
  obtain ⟨y, hy⟩ := (hψ.isFaithfulMinor_adjointMinor h𝒢).exists_mapValue_eq_of_leftTranslation (A := 𝒪[F]) hf hn'
    (a := a ⊗ₜ HopfAlgebra.leftTranslationAlgEquiv x f) (by
      have h₃ : ((a : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f : F ⊗[𝒪[F]] 𝒢.coord) =
          (a : F) • ((1 : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [Algebra.TensorProduct.map_tmul]
      refine h₃.trans ?_
      rw [← h₁, smul_smul, ha, one_smul])
  exact (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨y, hy⟩

end Functoriality
