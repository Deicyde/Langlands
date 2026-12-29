/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Minor
public import TauCeti.NumberTheory.LocalField.Unramified.Points
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Local.ReductiveModel.MinorIntegral
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The Iwasawa decomposition over the completed maximal unramified extension

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field `F`, and let `ψ` be a regular cocharacter
of `𝒢`. The completion `Breve F` of the maximal unramified extension of `F` is the fraction field of
the complete discrete valuation ring `𝒪[Breve F]`, whose residue field is algebraically closed. This file proves
`𝒢(Breve F) = 𝒢(𝒪[Breve F]) · P(ψ)(Breve F)`. The file `Functoriality.Local.ReductiveModel.Iwasawa` deduces the
decomposition over `F` from this.

* `IsFaithfulMinor.exists_eq_mapValue_mul`: the decomposition `𝒢(L) = 𝒢(R) · P(ψ)(L)` for the fraction field `L` of any
  complete discrete valuation ring `R` over `𝒪[F]` with an algebraically closed residue field, if there is a faithful
  minor for the cocharacter `ψ` and if the two fibres of `𝒢` over `R` are integral.
* `IsRegularCocharacter.exists_eq_mapValue_mul`: the decomposition over `Breve F`, for a regular cocharacter `ψ`.

## The proof

Let `f` be a faithful minor for `ψ`, and let `h ≠ 0` be a function on `𝒢` over `L` such that all points of `𝒢` over `L`
where `h` is not zero lie in the big cell `U(-ψ) P(ψ)`. For `g ∈ 𝒢(L)` a multiple of the function `x ↦ f (x * g)` has
integral coefficients and a nonzero reduction, and the same is true for the function `x ↦ h (x * g)`. The special fibre
is integral, and its points over the residue field lift to points over `R`. So there is a point `x ∈ 𝒢(R)` at which both
reductions do not vanish. Then `x * g = n * p` with `n ∈ U(-ψ)(L)` and `p ∈ P(ψ)(L)`, and `f p` is the scalar by which
one divides `x ↦ f (x * g)`, up to a unit. So `y ↦ f (y * n)` is integral, and `n ∈ 𝒢(R)` because `f` is faithful, by
`IsFaithfulMinor.exists_mapValue_eq_of_rightTranslation`. Hence `g` is the product of `x⁻¹ * n ∈ 𝒢(R)` and of `p`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

section BigCell

open AlgebraicGeometry

/-- A point of an affine scheme over `k` lifts along an open immersion of affine schemes over `k` if its value at some
function `h` is not zero, where `h ≠ 0` depends only on the immersion. -/
private theorem exists_ne_zero_forall_exists_comp_eq_of_isOpenImmersion {k H B : Type} [Field k] [CommRing H]
    [Algebra k H] [CommRing B] [Algebra k B] [Nontrivial B] (φ : H →ₐ[k] B)
    (hφ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))) :
    ∃ h : H, h ≠ 0 ∧ ∀ y : H →ₐ[k] k, y h ≠ 0 → ∃ z : B →ₐ[k] k, z.comp φ = y := by
  set j := Spec.map (CommRingCat.ofHom φ.toRingHom) with hj
  -- a nonempty basic open subset of the image
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  obtain ⟨_, ⟨h, rfl⟩, hP, hsub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := H)).exists_subset_of_mem_open
    (show j P ∈ Set.range j from ⟨P, rfl⟩) j.isOpenEmbedding.isOpen_range
  refine ⟨h, fun h₀ ↦ ?_, fun y hy ↦ ?_⟩
  · subst h₀
    simp at hP
    exact hP
  -- the point `y` of `Spec H` lies in the image, so it lifts to a point of `Spec B`
  set g := Spec.map (CommRingCat.ofHom y.toRingHom) with hg
  have hrange : Set.range g ⊆ Set.range j := by
    rintro _ ⟨Q, rfl⟩
    refine hsub fun hQ ↦ Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hQ (Ne.isUnit hy))
  obtain ⟨z, hz⟩ := Spec.map_surjective (IsOpenImmersion.lift j g hrange)
  have hzφ : z.hom.comp φ.toRingHom = y.toRingHom := by
    have h₁ : Spec.map (CommRingCat.ofHom φ.toRingHom ≫ z) = Spec.map (CommRingCat.ofHom y.toRingHom) := by
      rw [Spec.map_comp, hz, ← hj, IsOpenImmersion.lift_fac]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₁)
  refine ⟨{ z.hom with commutes' := fun c ↦ ?_ }, AlgHom.ext fun x ↦ RingHom.congr_fun hzφ x⟩
  have h₂ := RingHom.congr_fun hzφ (algebraMap k H c)
  simpa using h₂

/-- **The big cell.** For a cocharacter `l` of a smooth affine group `G` over a field `k` there is a function `h ≠ 0`
on `G` such that every element of `G(k)` where `h` does not vanish lies in the big cell `U(-l) * P(l)`. -/
private theorem exists_ne_zero_forall_exists_eq_mul {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ h : H, h ≠ 0 ∧ ∀ y : WithConv (H →ₐ[k] k), y.ofConv h ≠ 0 →
      ∃ n ∈ Cocharacter.unipotent k l.oppositeCocharacter, ∃ p ∈ Cocharacter.parabolic k l, y = n * p := by
  set l' := l.oppositeCocharacter with hl'
  let I := l'.unipotentDefiningHopfIdeal
  let J := Cocharacter.parabolicDefiningHopfIdeal l'.oppositeCocharacter
  have : Nontrivial ((H ⧸ I.toIdeal) ⊗[k] (H ⧸ J.toIdeal)) := Bialgebra.nontrivial k
  obtain ⟨h, h₀, hh⟩ := exists_ne_zero_forall_exists_comp_eq_of_isOpenImmersion l'.bigCellCoordinateMap
    l'.isOpenImmersion_specMap_bigCellCoordinateMap
  refine ⟨h, h₀, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hh y.ofConv hy
  have h₁ := l'.toConv_comp_bigCellCoordinateMap z
  rw [hz, toConv_ofConv] at h₁
  refine ⟨_, ?_, _, ?_, h₁⟩
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := k) l',
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro c hc
    change z (Ideal.Quotient.mk I.toIdeal c ⊗ₜ (1 : H ⧸ J.toIdeal)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc), zero_tmul, map_zero]
  · have hl : Cocharacter.parabolic k l = Cocharacter.parabolic k l'.oppositeCocharacter := by
      rw [hl', BialgHom.oppositeCocharacter_oppositeCocharacter]
    rw [hl, ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := k) l'.oppositeCocharacter,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro c hc
    change z ((1 : H ⧸ I.toIdeal) ⊗ₜ Ideal.Quotient.mk J.toIdeal c) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hc), tmul_zero, map_zero]

end BigCell

/-- The change of coefficients along `j : B → B'` is semilinear. -/
private theorem map_id_smul {O C B B' : Type} [CommRing O] [CommRing C] [Algebra O C] [CommRing B] [Algebra O B]
    [CommRing B'] [Algebra O B'] (j : B →ₐ[O] B') (b : B) (a : B ⊗[O] C) :
    Algebra.TensorProduct.map j (AlgHom.id O C) (b • a) = j b • Algebra.TensorProduct.map j (AlgHom.id O C) a := by
  simp [Algebra.smul_def]

section Reduction

variable {O R C : Type} [CommRing O] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing C]
  [HopfAlgebra O C]

/-- Every element of `L ⊗ C`, for the fraction field `L` of `R`, has a multiple by a nonzero element of `R` that comes
from `R ⊗ C`. -/
private theorem exists_smul_eq_map {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] [Algebra O L]
    [IsScalarTower O R L] (z : L ⊗[O] C) :
    ∃ d : R, d ≠ 0 ∧ ∃ a : R ⊗[O] C,
      algebraMap R L d • z = Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R L) (AlgHom.id O C) a := by
  induction z with
  | add x y hx hy =>
    obtain ⟨d, hd, a, ha⟩ := hx
    obtain ⟨e, he, b, hb⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, e • a + d • b, ?_⟩
    rw [map_add, map_id_smul, map_id_smul, ← ha, ← hb, map_mul, smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    rfl
  | tmul x c =>
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    refine ⟨s, nonZeroDivisors.ne_zero hs, r ⊗ₜ c, ?_⟩
    have hs' : algebraMap R L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [smul_tmul', smul_eq_mul, mul_div_cancel₀ _ hs']
    rfl

/-- An element of `R ⊗ C` that is zero over the residue field of the discrete valuation ring `R` is divisible by the
uniformizer. -/
private theorem dvd_of_map_residue_eq_zero {ϖ : R} (hϖ : Irreducible ϖ) {a : R ⊗[O] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R (ResidueField R)) (AlgHom.id O C) a = 0) :
    algebraMap R (R ⊗[O] C) ϖ ∣ a := by
  have h := Algebra.TensorProduct.rTensor_ker (R := O) (C := C) (IsScalarTower.toAlgHom O R (ResidueField R))
    residue_surjective
  have hker : RingHom.ker (IsScalarTower.toAlgHom O R (ResidueField R) : R →+* ResidueField R) = Ideal.span {ϖ} :=
    ker_residue.trans hϖ.maximalIdeal_eq
  rw [hker, Ideal.map_span, Set.image_singleton] at h
  exact Ideal.mem_span_singleton.mp (h ▸ RingHom.mem_ker.mpr ha)

/-- **Primitive multiples.** A nonzero element of `L ⊗ C` is a nonzero multiple of an element of `R ⊗ C` that is not
zero over the residue field of `R`. -/
private theorem exists_eq_smul_map {L : Type} [Field L] [Algebra R L] [IsFractionRing R L] [Algebra O L]
    [IsScalarTower O R L] [Algebra.Smooth O C] [IsDomain (L ⊗[O] C)] {z : L ⊗[O] C} (hz : z ≠ 0) :
    ∃ α : L, α ≠ 0 ∧ ∃ a : R ⊗[O] C,
      z = α • Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R L) (AlgHom.id O C) a ∧
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R (ResidueField R)) (AlgHom.id O C) a ≠ 0 := by
  obtain ⟨d, hd, a₀, ha₀⟩ := exists_smul_eq_map (R := R) z
  have hd' : algebraMap R L d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hd
  set J := Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R L) (AlgHom.id O C) with hJ
  have hJinj : Function.Injective J := Module.Flat.rTensor_preserves_injective_linearMap (M := C)
    (IsScalarTower.toAlgHom O R L).toLinearMap (IsFractionRing.injective R L)
  -- `R ⊗ C` is a noetherian domain in which the uniformizer is not a unit
  have : IsDomain (R ⊗[O] C) := hJinj.isDomain (J : R ⊗[O] C →+* L ⊗[O] C)
  have : IsNoetherianRing (R ⊗[O] C) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hunit : ¬ IsUnit (algebraMap R (R ⊗[O] C) ϖ) := fun h ↦ hϖ.not_isUnit (by
    have h₁ := h.map (AlgHom.baseChangePointsMulEquiv (K := R) (1 : WithConv (C →ₐ[O] R))).ofConv
    rwa [AlgHom.commutes] at h₁)
  have ha₀' : a₀ ≠ 0 := by
    rintro rfl
    exact smul_ne_zero hd' hz (ha₀.trans (map_zero J))
  obtain ⟨n, a, hna, rfl⟩ := WfDvdMonoid.max_power_factor' ha₀' hunit
  have hϖ' : algebraMap R L ϖ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hϖ.ne_zero
  refine ⟨(algebraMap R L d)⁻¹ * algebraMap R L ϖ ^ n, mul_ne_zero (inv_ne_zero hd') (pow_ne_zero n hϖ'), a, ?_,
    fun h ↦ hna (dvd_of_map_residue_eq_zero hϖ h)⟩
  rw [← map_pow, ← Algebra.smul_def, map_id_smul] at ha₀
  rw [mul_smul, ← map_pow]
  exact (inv_smul_eq_iff₀ hd').mpr ha₀.symm |>.symm

/-- Let `R` be complete with an algebraically closed residue field. Then two elements of `R ⊗ C` that are not zero over
the residue field have a common point over `R` where their values are units. -/
private theorem exists_isUnit_and_isUnit [Algebra.Smooth O C] [IsAdicComplete (maximalIdeal R) R]
    [IsAlgClosed (ResidueField R)] [IsDomain (ResidueField R ⊗[O] C)] {a b : R ⊗[O] C}
    (ha : Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R (ResidueField R)) (AlgHom.id O C) a ≠ 0)
    (hb : Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R (ResidueField R)) (AlgHom.id O C) b ≠ 0) :
    ∃ x : WithConv (C →ₐ[O] R), IsUnit ((AlgHom.baseChangePointsMulEquiv (K := R) x).ofConv a) ∧
      IsUnit ((AlgHom.baseChangePointsMulEquiv (K := R) x).ofConv b) := by
  obtain ⟨y, hy⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := ResidueField R) (K := ResidueField R)
    (mul_ne_zero ha hb)
  obtain ⟨x, hx⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := maximalIdeal R)
    ((y.restrictScalars O).comp Algebra.TensorProduct.includeRight)
  have key (c : R ⊗[O] C) : residue R ((AlgHom.baseChangePointsMulEquiv (K := R) (toConv x)).ofConv c) =
      y (Algebra.TensorProduct.map (IsScalarTower.toAlgHom O R (ResidueField R)) (AlgHom.id O C) c) := by
    induction c with
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul r c =>
      have h₁ : residue R (x c) = y (1 ⊗ₜ c) := DFunLike.congr_fun hx c
      have h₂ : residue R r ⊗ₜ[O] c = residue R r • ((1 : ResidueField R) ⊗ₜ[O] c) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      change residue R (r * x c) = y (residue R r ⊗ₜ c)
      rw [h₂, map_smul, smul_eq_mul, map_mul, h₁]
  rw [map_mul] at hy
  refine ⟨toConv x, (residue_ne_zero_iff_isUnit _).mp ?_, (residue_ne_zero_iff_isUnit _).mp ?_⟩
  · rw [key]
    exact left_ne_zero_of_mul hy
  · rw [key]
    exact right_ne_zero_of_mul hy

end Reduction

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]} {f : 𝒢.coord}

/-- **Iwasawa decomposition over a complete discrete valuation ring `R` with algebraically closed residue field.** If
there is a faithful minor for `ψ`, then every point of `𝒢` over the fraction field `L` of `R` is a product of a point
over `R` and of a point of `P(ψ)`. The coordinate rings of the two fibres over `R` have to be domains. -/
theorem IsFaithfulMinor.exists_eq_mapValue_mul {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra 𝒪[F] R] [Algebra 𝒪[F] L] [IsScalarTower 𝒪[F] R L] [IsDomain (L ⊗[𝒪[F]] 𝒢.coord)]
    [IsDomain (ResidueField R ⊗[𝒪[F]] 𝒢.coord)] (hf : IsMinor 𝒢 ψ f) (hf' : IsFaithfulMinor 𝒢 ψ f)
    (g : WithConv (𝒢.coord →ₐ[𝒪[F]] L)) :
    ∃ k : WithConv (𝒢.coord →ₐ[𝒪[F]] R), ∃ p ∈ Cocharacter.parabolic L ψ,
      g = AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] R L) k * p := by
  have := 𝒢.smooth
  set e := AlgHom.baseChangePointsMulEquiv (k := 𝒪[F]) (K := L) (A := 𝒢.coord) (R := L) with he
  set J := Algebra.TensorProduct.map (IsScalarTower.toAlgHom 𝒪[F] R L) (AlgHom.id 𝒪[F] 𝒢.coord) with hJ
  -- a function `h` that vanishes outside the big cell, and primitive multiples of the translates of `f` and `h`
  obtain ⟨h, h₀, hh⟩ := exists_ne_zero_forall_exists_eq_mul (ψ.baseChangeCocharacter L)
  have hf₀ : (1 : L) ⊗ₜ[𝒪[F]] f ≠ 0 := fun h ↦ by
    have h₁ := congrArg (e 1).ofConv h
    rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, map_zero, one_smul, hf.apply_one] at h₁
    exact one_ne_zero h₁
  have hinj := HopfAlgebra.rightTranslationAlgHom_injective (e g)
  obtain ⟨α, hα, a, ha, ha'⟩ := exists_eq_smul_map (R := R) ((map_ne_zero_iff _ hinj).mpr hf₀)
  obtain ⟨β, hβ, b, hb, hb'⟩ := exists_eq_smul_map (R := R) ((map_ne_zero_iff _ hinj).mpr h₀)
  -- an integral point `x` where both do not vanish modulo the maximal ideal
  obtain ⟨x, ⟨v, hv⟩, ⟨w, hw⟩⟩ := exists_isUnit_and_isUnit ha' hb'
  set y := AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] R L) x with hy
  have hval (c : L ⊗[𝒪[F]] 𝒢.coord) :
      (e (y * g)).ofConv c = (e y).ofConv (HopfAlgebra.rightTranslationAlgHom (e g) c) := by
    rw [map_mul, HopfAlgebra.ofConv_rightTranslationAlgHom]
  have hJy (c : R ⊗[𝒪[F]] 𝒢.coord) :
      (e y).ofConv (J c) = algebraMap R L ((AlgHom.baseChangePointsMulEquiv (K := R) x).ofConv c) :=
    baseChangePointsMulEquiv_mapValue_map _ _ (fun _ ↦ rfl) x c
  have hunit (v : Rˣ) : algebraMap R L v ≠ 0 := (v.isUnit.map (algebraMap R L)).ne_zero
  have hyg : (y * g).ofConv f = α * algebraMap R L v := by
    rw [← one_smul L ((y * g).ofConv f), ← AlgHom.baseChangePointsMulEquiv_apply_tmul (K := L), ← he, hval, ha,
      map_smul, hJy, ← hv, smul_eq_mul]
  -- so `y * g` lies in the big cell
  obtain ⟨n', hn', p', hp', hnp⟩ := hh (e (y * g)) (by
    rw [hval, hb, map_smul, hJy, ← hw]
    exact smul_ne_zero hβ (hunit w))
  obtain ⟨n, rfl⟩ := e.surjective n'
  obtain ⟨p, rfl⟩ := e.surjective p'
  rw [← baseChangeCocharacter_oppositeCocharacter, Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff] at hn'
  rw [Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff] at hp'
  rw [← map_mul, e.injective.eq_iff] at hnp
  -- the scalar is the value of `f` at `p`, up to a unit
  have hpf : p.ofConv f = α * algebraMap R L v := by
    rw [← hyg, hnp, hf.apply_mul _ _ _ hp', hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter hn', one_mul]
  have hp₁ := (Cocharacter.parabolic L ψ).inv_mem hp'
  have hpf' : (p⁻¹).ofConv f = (algebraMap R L v)⁻¹ * α⁻¹ := by
    have h₁ := hf.apply_mul L p _ hp₁
    rw [mul_inv_cancel, hf.apply_one, hpf] at h₁
    rw [← mul_inv, mul_comm]
    exact eq_inv_of_mul_eq_one_right h₁.symm
  -- so the right translate of `f` by `n` is integral, and `n` is integral because `f` is faithful
  have hint : J (((v⁻¹ : Rˣ) : R) •
      HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := R) x) a) =
        HopfAlgebra.rightTranslationAlgHom (e n) (1 ⊗ₜ f) := by
    have hn : n = y * (g * p⁻¹) := by rw [← mul_assoc, hnp, mul_inv_cancel_right]
    have h₁ : HopfAlgebra.rightTranslationAlgHom (e g) (p⁻¹.ofConv f • (1 ⊗ₜ f)) = (algebraMap R L v)⁻¹ • J a := by
      rw [map_smul, ha, smul_smul, hpf', inv_mul_cancel_right₀ hα]
    rw [hn, map_mul, map_mul, map_mul, map_mul, AlgHom.mul_apply, AlgHom.mul_apply,
      hf.rightTranslationAlgHom_eq_smul hp₁, h₁, map_smul (HopfAlgebra.rightTranslationAlgHom (e y)),
      ← map_units_inv (algebraMap R L) v]
    exact (map_id_smul _ _ _).trans (congrArg _ (map_rightTranslationAlgHom _ x a))
  obtain ⟨k, hk⟩ := hf'.exists_mapValue_eq_of_rightTranslation hf hn' hint
  exact ⟨x⁻¹ * k, p, hp', by rw [map_mul, map_inv, hk, mul_assoc, ← hnp, inv_mul_cancel_left]⟩

open MaxUnramifiedCompletion in
/-- **Iwasawa decomposition over the completed maximal unramified extension `Breve F`.** For a regular cocharacter `ψ`
of a reductive model `𝒢`, every point of `𝒢` over `Breve F` is a product of a point over the valuation ring of `Breve F`
and of a point of the Borel subgroup `P(ψ)`. -/
theorem IsRegularCocharacter.exists_eq_mapValue_mul [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) (g : WithConv (𝒢.coord →ₐ[𝒪[F]] Breve F)) :
    ∃ k : WithConv (𝒢.coord →ₐ[𝒪[F]] 𝒪[Breve F]), ∃ p ∈ Cocharacter.parabolic (Breve F) ψ,
      g = AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] 𝒪[Breve F] (Breve F)) k * p := by
  have := h𝒢.isDomain_tensorProduct_coord (Breve F)
  have := h𝒢.isDomain_tensorProduct_coord (ResidueField 𝒪[Breve F])
  exact (hψ.isFaithfulMinor_adjointMinor h𝒢).exists_eq_mapValue_mul (isMinor_adjointMinor ψ) g

end Functoriality
