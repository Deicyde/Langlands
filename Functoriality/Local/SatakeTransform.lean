/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import Functoriality.Local.ReductiveModel.Compact
import Functoriality.Local.ReductiveModel.Iwasawa

/-!
# The Satake transform

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`, let `G` be the group
over `F`, which need not be split, and let `K = 𝒢(𝒪)`. Let `T` be a maximal split torus of `𝒢` with the group
`Y₀ = T.CocharacterGroup` of cocharacters, let `ψ` be a regular cocharacter of `T`, so that `P(ψ)` is a Borel subgroup,
and let `u` be a uniformizer. The Satake transform is a homomorphism from the Hecke algebra of `K`, which consists of
the functions on `K \ G(F) / K` with finite support, to the group algebra `ℂ[Y₀]`.

* `T.iwasawaCocharacter u ψ x`: the cocharacter `μ` in the Iwasawa decomposition `x = n μ(u) k` with `n ∈ U(ψ)(F)` and
  `k ∈ K`. It is unique (`MaximalSplitTorus.iwasawaCocharacter_mul_mul`).
* `T.sphericalFunction u ψ`: the function `φ` with `φ (n μ(u) k) = δ(μ(u)) ^ (1/2) • μ` and values in `ℂ[Y₀]`, where `δ`
  is the modulus character of `P(ψ)`.
* `T.satakeTransform u ψ f`: the sum of `f x • φ x` over the cosets `x K`.
* `MaximalSplitTorus.satakeTransform_one` and `MaximalSplitTorus.satakeTransform_mul`: the Satake transform is a
  homomorphism of algebras.
* `MaximalSplitTorus.heckeOp_rightRegular_eq_smul`: let `A` be a commutative algebra over `ℂ` and let `θ : Y₀ → A` be
  multiplicative. A function `φ` with values in `A` that satisfies `φ (n μ(u) k) = δ(μ(u)) ^ (1/2) • θ μ * φ 1` is an
  eigenvector of all Hecke operators, and the eigenvalue of `f` is the value of `θ` on the Satake transform of `f`.
* `MaximalSplitTorus.coeff_satakeTransform_indicatorDoubleCoset`: the transform of the indicator function of a double
  coset `K g K` has the coefficients `T.satakeCoefficient u ψ g μ` of `Functoriality.Local.SatakeUniqueness.Basic`.
* `MaximalSplitTorus.satakeTransform_eq_of_irreducible`: the transform does not depend on the uniformizer.

The transform does not depend on `ψ` either, and it is an isomorphism onto the algebra of the invariants of the relative
Weyl group. This is the Satake isomorphism, see `Functoriality.Local.SatakeIsomorphism`.

## The usual definition

Let `t = μ(u)`. The coefficient of the transform of `f` at `μ` is `δ(t) ^ (1/2)` times the sum of `f x` over the cosets
`x K` with a representative `x ∈ t U(ψ)(F)`. This sum is the integral of `f (t n)` over `n ∈ U(ψ)(F)`, for the Haar
measure that gives the group `U(ψ)(F) ∩ K` the measure `1`. So the coefficient is the value at `t` of the Satake
transform in the usual normalization. We use sums, because then no measures are needed.

## The proof

The Hecke algebra acts by right translation on the functions on `G(F)` with values in `A`. This action commutes with
left translation. So the Hecke operator of `f` maps a function `φ` with the property
`φ (n μ(u) k) = δ(μ(u)) ^ (1/2) • θ μ * φ 1` to a function with the same property. Such a function is determined by its
value at `1`, and the value at `1` of the image is the sum of `f x • φ x` over the cosets `x K`, which is the product of
`φ 1` and the value of `θ` on the transform of `f`. This proves the statement on eigenvalues. We apply it to the
function `T.sphericalFunction u ψ`, with `A = ℂ[Y₀]`. The operator of `f * f'` is the composition of the operators of
`f` and `f'`, so the eigenvalues are multiplicative.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped Pointwise TauCeti.PointTopology

namespace Functoriality.MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢} {ϖ ϖ' : 𝒪[F]} {u u' : Fˣ}
  {ψ : T.CocharacterGroup}

/-! ### The Iwasawa decomposition -/

variable (T) in
/-- The cocharacter `μ` in the **Iwasawa decomposition** `x = n μ(u) k` of a point `x` of the group over `F`, where `n`
is a point of `U(ψ)` over `F` and `k` is an integral point. If `x` has no such decomposition, then the value is `1`. For
a reductive model, a regular cocharacter `ψ` and a uniformizer `u` every point has one. -/
noncomputable def iwasawaCocharacter (u : Fˣ) (ψ : T.CocharacterGroup) (x : WithConv (H →ₐ[F] F)) :
    T.CocharacterGroup :=
  open scoped Classical in
  if h : ∃ μ : T.CocharacterGroup, ∃ n ∈ Cocharacter.unipotent F (T.generic ψ), ∃ k ∈ 𝒢.integralPoints,
    x = n * Cocharacter.pointsHom F (T.generic μ) u * k then h.choose else 1

/-- **The cocharacter in the Iwasawa decomposition is unique**: a point `n μ(u) k` with `n ∈ U(ψ)(F)` and an integral
point `k` has the cocharacter `μ`. -/
theorem iwasawaCocharacter_mul_mul (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {n k : WithConv (H →ₐ[F] F)}
    (hn : n ∈ Cocharacter.unipotent F (T.generic ψ)) (hk : k ∈ 𝒢.integralPoints) (μ : T.CocharacterGroup) :
    T.iwasawaCocharacter u ψ (n * Cocharacter.pointsHom F (T.generic μ) u * k) = μ := by
  have h : ∃ μ' : T.CocharacterGroup, ∃ n' ∈ Cocharacter.unipotent F (T.generic ψ), ∃ k' ∈ 𝒢.integralPoints,
      n * Cocharacter.pointsHom F (T.generic μ) u * k = n' * Cocharacter.pointsHom F (T.generic μ') u * k' :=
    ⟨μ, n, hn, k, hk, rfl⟩
  rw [iwasawaCocharacter, dite_eq_left h]
  obtain ⟨n', hn', k', hk', h'⟩ := h.choose_spec
  set μ' := h.choose
  -- the product of `t = (μ⁻¹ μ')(u)` and of a point of `U(ψ)(F)` is integral
  have hZ (y : T.CocharacterGroup) : Cocharacter.pointsHom F (T.generic y) u ∈ Cocharacter.levi F (T.generic ψ) :=
    pointsHom_generic_mem_levi y ψ u
  have h₁ : Cocharacter.pointsHom F (T.generic (μ⁻¹ * μ')) u * ((Cocharacter.pointsHom F (T.generic μ') u)⁻¹ *
      (n⁻¹ * n') * (Cocharacter.pointsHom F (T.generic μ') u)⁻¹⁻¹) ∈ 𝒢.integralPoints := by
    convert mul_mem hk (inv_mem hk') using 1
    rw [pointsHom_generic_mul, pointsHom_generic_inv, eq_mul_inv_iff_mul_eq, ← mul_right_inj (n * _), h']
    group
  exact (inv_mul_eq_one.mp (eq_one_of_pointsHom_mem_integralPoints hϖ hu (mem_integralPoints_of_mul_mem (hZ _)
    (Cocharacter.conj_mem_unipotent (Cocharacter.levi_le_parabolic (inv_mem (hZ μ'))) (mul_mem (inv_mem hn) hn'))
    h₁))).symm

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-! ### The transform -/

variable (T) in
/-- The function on the points of the group over `F` with values in the group algebra of the cocharacters that has the
value `δ(μ(u)) ^ (1/2) • μ` at `n μ(u) k`, for a point `n` of `U(ψ)` over `F` and an integral point `k`. Here `δ` is the
modulus character of `P(ψ)`. The homomorphisms from the group algebra to `ℂ` map it to the spherical functions in the
unramified principal series. -/
noncomputable def sphericalFunction (u : Fˣ) (ψ : T.CocharacterGroup) (x : WithConv (H →ₐ[F] F)) :
    MonoidAlgebra ℂ T.CocharacterGroup :=
  .single (T.iwasawaCocharacter u ψ x) (Real.sqrt (T.modulus u ψ (T.iwasawaCocharacter u ψ x)))

/-- The sums over the cosets that define Hecke operators are finite. -/
private theorem finsum_smul_eq_sum {M : Type*} [Group M] {K : Subgroup M} (f : K.HeckeFunctionAlgebra ℂ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (b : M ⧸ K → V) :
    ∑ᶠ q, f q.out • b q = ∑ q ∈ f.isHeckeFunction.finite_support.toFinset, f q.out • b q :=
  finsum_eq_sum_of_support_subset _ fun _ hq ↦ (Set.Finite.mem_toFinset _).mpr (left_ne_zero_of_smul hq)

variable (T) in
/-- The **Satake transform** of a function `f` in the Hecke algebra of the group `K` of integral points, for the Borel
subgroup `P(ψ)` and a uniformizer `u`: the sum of `f x • T.sphericalFunction u ψ x` over the cosets `x K`. Its
coefficient at `μ` is the product of `δ(μ(u)) ^ (1/2)` and the sum of `f x` over the cosets `x K` with
`x ∈ μ(u) U(ψ)(F)`. -/
noncomputable def satakeTransform (u : Fˣ) (ψ : T.CocharacterGroup) :
    𝒢.integralPoints.HeckeFunctionAlgebra ℂ →ₗ[ℂ] MonoidAlgebra ℂ T.CocharacterGroup where
  toFun f := ∑ᶠ q : _ ⧸ 𝒢.integralPoints, f q.out • T.sphericalFunction u ψ q.out
  map_add' f f' := by
    simp only [FunLike.coe_add, Pi.add_apply, add_smul]
    exact finsum_add_distrib (f.isHeckeFunction.finite_support.subset fun _ ↦ left_ne_zero_of_smul)
      (f'.isHeckeFunction.finite_support.subset fun _ ↦ left_ne_zero_of_smul)
  map_smul' c f := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum c _).symm

/-- **The Satake transform gives the eigenvalues of the Hecke operators.** Let `θ` be a homomorphism from the group of
cocharacters to a commutative algebra `A` over `ℂ`, and let `φ` be a function with values in `A` that satisfies
`φ (n μ(u) k) = δ(μ(u)) ^ (1/2) • (θ μ * φ 1)` for `n ∈ U(ψ)(F)` and integral points `k`. Then the Hecke operator of
`f`, for the action by right translation, multiplies `φ` by the value of `θ` on the Satake transform of `f`. -/
theorem heckeOp_rightRegular_eq_smul (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {A : Type*} [CommRing A] [Algebra ℂ A] {θ : T.CocharacterGroup →* A}
    {φ : WithConv (H →ₐ[F] F) → A}
    (hφ : ∀ n ∈ Cocharacter.unipotent F (T.generic ψ), ∀ μ : T.CocharacterGroup, ∀ k ∈ 𝒢.integralPoints,
      φ (n * Cocharacter.pointsHom F (T.generic μ) u * k) = (Real.sqrt (T.modulus u ψ μ) : ℂ) • (θ μ * φ 1))
    (f : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ) :
    (Representation.rightRegular ℂ _ A).heckeOp 𝒢.integralPoints f φ =
      MonoidAlgebra.lift ℂ A _ θ (T.satakeTransform u ψ f) • φ := by
  let ρ := Representation.rightRegular ℂ (WithConv (H →ₐ[F] F)) A
  have hx (x) := hψ.exists_eq_unipotent_mul_pointsHom_mul_integralPoints h𝒢 hϖ hu x
  -- the values of `φ` at products
  have hφ' {n} (hn : n ∈ Cocharacter.unipotent F (T.generic ψ)) (μ : T.CocharacterGroup) (x) :
      φ (n * Cocharacter.pointsHom F (T.generic μ) u * x) = (Real.sqrt (T.modulus u ψ μ) : ℂ) • (θ μ * φ x) := by
    obtain ⟨n', hn', μ', k, hk, rfl⟩ := hx x
    have h := Cocharacter.conj_mem_unipotent (Cocharacter.levi_le_parabolic (pointsHom_generic_mem_levi μ ψ u)) hn'
    have h' : n * Cocharacter.pointsHom F (T.generic μ) u * (n' * Cocharacter.pointsHom F (T.generic μ') u * k) =
        n * (Cocharacter.pointsHom F (T.generic μ) u * n' * (Cocharacter.pointsHom F (T.generic μ) u)⁻¹) *
          Cocharacter.pointsHom F (T.generic (μ * μ')) u * k := by
      rw [pointsHom_generic_mul]
      group
    rw [h', hφ _ (mul_mem hn h) _ _ hk, hφ n' hn' μ' k hk, modulus_mul, Real.sqrt_mul (T.modulus_pos u ψ μ).le,
      map_mul, Complex.ofReal_mul, mul_smul, mul_smul_comm, mul_assoc]
  -- the function `φ` and its image under the operator are invariant under right translation with `K`
  have hφK (k) (hk : k ∈ 𝒢.integralPoints) : ρ k φ = φ := funext fun x ↦ by
    obtain ⟨n, hn, μ, k', hk', rfl⟩ := hx x
    rw [Representation.rightRegular_apply, mul_assoc _ k', hφ n hn μ _ (mul_mem hk' hk), hφ n hn μ k' hk']
  have hρ (x) : ρ.heckeOp 𝒢.integralPoints f φ x =
      ∑ q ∈ f.isHeckeFunction.finite_support.toFinset, f q.out • φ (x * q.out) := by
    rw [Representation.heckeOp_def, finsum_smul_eq_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ ↦ congrArg _ (Representation.rightRegular_apply _ _ _)
  have h₁ : ρ.heckeOp 𝒢.integralPoints f φ 1 = MonoidAlgebra.lift ℂ A _ θ (T.satakeTransform u ψ f) * φ 1 := by
    rw [hρ, satakeTransform, LinearMap.coe_mk, AddHom.coe_mk, finsum_smul_eq_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨n, hn, μ, k, hk, h⟩ := hx q.out
    rw [one_mul, map_smul, sphericalFunction, h, iwasawaCocharacter_mul_mul hϖ hu hn hk, MonoidAlgebra.lift_single,
      hφ n hn μ k hk, smul_mul_assoc, smul_mul_assoc]
  funext x
  obtain ⟨n, hn, μ, k, hk, rfl⟩ := hx x
  have hk' := congrFun (ρ.heckeOp_mem_fixed f.isHeckeFunction hφK hk) 1
  rw [Representation.rightRegular_apply, one_mul] at hk'
  rw [Pi.smul_apply, smul_eq_mul, hφ n hn μ k hk]
  calc ρ.heckeOp 𝒢.integralPoints f φ (n * Cocharacter.pointsHom F (T.generic μ) u * k)
      = (Real.sqrt (T.modulus u ψ μ) : ℂ) • (θ μ * ρ.heckeOp 𝒢.integralPoints f φ k) := by
        simp only [hρ, mul_assoc (n * _) k, hφ' hn, Finset.mul_sum, Finset.smul_sum, mul_smul_comm,
          smul_comm (Real.sqrt _ : ℂ)]
    _ = _ := by rw [hk', h₁, mul_smul_comm, mul_left_comm]

/-- The values of `T.sphericalFunction u ψ`. -/
theorem sphericalFunction_mul_mul (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {n k : WithConv (H →ₐ[F] F)}
    (hn : n ∈ Cocharacter.unipotent F (T.generic ψ)) (hk : k ∈ 𝒢.integralPoints) (μ : T.CocharacterGroup) :
    T.sphericalFunction u ψ (n * Cocharacter.pointsHom F (T.generic μ) u * k) =
      .single μ (Real.sqrt (T.modulus u ψ μ)) := by
  rw [sphericalFunction, iwasawaCocharacter_mul_mul hϖ hu hn hk]

/-- The function `T.sphericalFunction u ψ` has the value `1` at `1`. -/
theorem sphericalFunction_one (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) : T.sphericalFunction u ψ 1 = 1 := by
  have h := sphericalFunction_mul_mul hϖ hu (T := T) (ψ := ψ) (one_mem _) (one_mem _) 1
  rwa [pointsHom_generic_one, one_mul, one_mul, modulus_one, Real.sqrt_one, Complex.ofReal_one] at h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The values of a cocharacter of the split torus at the units of `𝒪[F]` are integral points. -/
private theorem pointsHom_generic_mem_integralPoints (μ : T.CocharacterGroup) (e : 𝒪[F]ˣ) :
    Cocharacter.pointsHom F (T.generic μ) (Units.map (Algebra.ofId 𝒪[F] F).toMonoidHom e) ∈ 𝒢.integralPoints :=
  (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨Cocharacter.pointsHom 𝒪[F] (T.cocharacter μ) e,
    (Cocharacter.mapValue_pointsHom _ _ _).trans (genericPointsEquiv_pointsHom _ _).symm⟩

/-- **The Satake transform does not depend on the uniformizer.** -/
theorem satakeTransform_eq_of_irreducible (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (hϖ' : Irreducible ϖ') (hu' : (u' : F) = ϖ') :
    T.satakeTransform u ψ = T.satakeTransform u' ψ := by
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_of_irreducible _ hϖ hϖ'
  have he' : u' = u * Units.map (Algebra.ofId 𝒪[F] F).toMonoidHom e := Units.ext <| by
    rw [hu', ← he, Units.val_mul, hu]
    rfl
  -- the values of a cocharacter at `u` and at `u'` differ by an integral point
  have h : T.sphericalFunction u ψ = T.sphericalFunction u' ψ := funext fun x ↦ by
    obtain ⟨n, hn, μ, k, hk, rfl⟩ := hψ.exists_eq_unipotent_mul_pointsHom_mul_integralPoints h𝒢 hϖ' hu' x
    rw [sphericalFunction_mul_mul hϖ' hu' hn hk, he', map_mul, ← mul_assoc, mul_assoc _ _ k,
      sphericalFunction_mul_mul hϖ hu hn (mul_mem (pointsHom_generic_mem_integralPoints μ e) hk), ← he', modulus,
      modulus, hu, hu', normalizedAbsoluteValue_irreducible hϖ, normalizedAbsoluteValue_irreducible hϖ']
  simp only [satakeTransform, h]

/-- The Hecke operators multiply the function `T.sphericalFunction u ψ` and its multiples by the Satake transform. -/
private theorem heckeOp_smul_sphericalFunction (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (f : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ)
    (a : MonoidAlgebra ℂ T.CocharacterGroup) :
    (Representation.rightRegular ℂ _ _).heckeOp 𝒢.integralPoints f (a • T.sphericalFunction u ψ) =
      T.satakeTransform u ψ f • a • T.sphericalFunction u ψ := by
  have h : MonoidAlgebra.lift ℂ _ _ (MonoidAlgebra.of ℂ T.CocharacterGroup) = .id ℂ _ := by ext; simp
  refine (heckeOp_rightRegular_eq_smul h𝒢 hψ hϖ hu (θ := MonoidAlgebra.of ℂ _) (fun n hn μ k hk ↦ ?_) f).trans ?_
  · rw [Pi.smul_apply, Pi.smul_apply, sphericalFunction_mul_mul hϖ hu hn hk, sphericalFunction_one hϖ hu, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm a, MonoidAlgebra.of_apply, ← smul_mul_assoc, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  · rw [h, AlgHom.id_apply]

/-- The function `T.sphericalFunction u ψ` is invariant under right translation with integral points. -/
private theorem rightRegular_sphericalFunction (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (k : WithConv (H →ₐ[F] F)) (hk : k ∈ 𝒢.integralPoints) :
    Representation.rightRegular ℂ _ _ k (T.sphericalFunction u ψ) = T.sphericalFunction u ψ := funext fun x ↦ by
  obtain ⟨n, hn, μ, k', hk', rfl⟩ := hψ.exists_eq_unipotent_mul_pointsHom_mul_integralPoints h𝒢 hϖ hu x
  rw [Representation.rightRegular_apply, mul_assoc _ k', sphericalFunction_mul_mul hϖ hu hn (mul_mem hk' hk),
    sphericalFunction_mul_mul hϖ hu hn hk']

/-- The Satake transform maps the unit element of the Hecke algebra, the indicator function of `K`, to `1`. -/
theorem satakeTransform_one (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) : T.satakeTransform u ψ 1 = 1 := by
  have h := congrFun (heckeOp_smul_sphericalFunction h𝒢 hψ hϖ hu 1 1) 1
  rw [one_smul, Subgroup.HeckeFunctionAlgebra.coe_one, Representation.heckeOp_indicator_one _
    (rightRegular_sphericalFunction h𝒢 hψ hϖ hu)] at h
  simpa [sphericalFunction_one hϖ hu] using h.symm

/-- **The Satake transform is multiplicative**: it maps the product in the Hecke algebra, the convolution, to the
product in the group algebra. -/
theorem satakeTransform_mul (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (f f' : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ) :
    T.satakeTransform u ψ (f * f') = T.satakeTransform u ψ f * T.satakeTransform u ψ f' := by
  have h (f) := heckeOp_smul_sphericalFunction h𝒢 hψ hϖ hu f 1
  simp only [one_smul] at h
  have h₁ := h (f * f')
  rw [Subgroup.HeckeFunctionAlgebra.heckeOp_mul _ _ _ (rightRegular_sphericalFunction h𝒢 hψ hϖ hu), h,
    heckeOp_smul_sphericalFunction h𝒢 hψ hϖ hu] at h₁
  simpa [sphericalFunction_one hϖ hu] using (congrFun h₁ 1).symm

/-- **The Satake transform of a double coset**: for the indicator function of `K g K` the coefficient at `μ` is
`T.satakeCoefficient u ψ g μ`, the number of the cosets `x K` in `K g K` with `x ∈ μ(u) U(ψ)(F)`, multiplied by the
square root of the modulus character at `μ(u)`. -/
theorem coeff_satakeTransform_indicatorDoubleCoset (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (g : WithConv (H →ₐ[F] F))
    [(ConjAct.toConjAct g • 𝒢.integralPoints).IsFiniteRelIndex 𝒢.integralPoints] (μ : T.CocharacterGroup) :
    (T.satakeTransform u ψ (Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset 𝒢.integralPoints ℂ g)).coeff μ =
      T.satakeCoefficient u ψ g μ := by
  classical
  set f := Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset 𝒢.integralPoints ℂ g
  have hf (x) : f x ≠ 0 ↔ x ∈ DoubleCoset.doubleCoset g (𝒢.integralPoints : Set _) 𝒢.integralPoints := by simp [f]
  have hZ := Cocharacter.levi_le_parabolic (pointsHom_generic_mem_levi (F := F) μ ψ u)
  -- the cosets with a representative in `μ(u) U(ψ)(F)` are those with the cocharacter `μ` in the Iwasawa decomposition
  have h : cosetCount 𝒢.integralPoints (Cocharacter.unipotent F (T.generic ψ)) g
      (Cocharacter.pointsHom F (T.generic μ) u) =
        (f.isHeckeFunction.finite_support.toFinset.filter fun q ↦ T.iwasawaCocharacter u ψ q.out = μ).card := by
    rw [cosetCount, ← Set.ncard_coe_finset]
    congr 1
    ext q
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨by rwa [Set.mem_ofPred_eq, f.apply_out, hf], ?_⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul 𝒢.integralPoints x
      have h' := iwasawaCocharacter_mul_mul hϖ hu (Cocharacter.conj_mem_unipotent hZ hx') k.2 μ
      rwa [mul_inv_cancel_left, inv_mul_cancel_right, ← hk] at h'
    · rintro ⟨hq, hμ⟩
      obtain ⟨n, hn, μ', k, hk, hx⟩ := hψ.exists_eq_unipotent_mul_pointsHom_mul_integralPoints h𝒢 hϖ hu q.out
      rw [hx, iwasawaCocharacter_mul_mul hϖ hu hn hk] at hμ
      subst hμ
      refine ⟨n * Cocharacter.pointsHom F (T.generic μ') u, ⟨?_, ?_⟩, ?_⟩
      · rw [← mul_inv_eq_iff_eq_mul.mpr hx]
        exact DoubleCoset.mul_mem_doubleCoset_of_mem_right ((hf _).mp hq) (inv_mem hk)
      · simpa [mul_assoc] using Cocharacter.conj_mem_unipotent (inv_mem hZ) hn
      · rw [← QuotientGroup.mk_mul_of_mem _ hk, ← hx, QuotientGroup.out_eq']
  rw [satakeCoefficient, h, satakeTransform, LinearMap.coe_mk, AddHom.coe_mk, finsum_smul_eq_sum,
    MonoidAlgebra.coeff_sum, sum_apply, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have h₁ : f q.out = 1 := by simp [f, (hf _).mp ((Set.Finite.mem_toFinset _).mp hq)]
  by_cases h₂ : T.iwasawaCocharacter u ψ q.out = μ <;> simp [h₁, h₂, sphericalFunction]

end Functoriality.MaximalSplitTorus
