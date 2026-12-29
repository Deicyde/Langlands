/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Compact subgroups of `P(ψ)(F)` and the integral points of the torus

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field, with a split torus `T`, and let `ψ` be a
regular cocharacter of `T`.

* `MaximalSplitTorus.eq_one_of_pointsHom_mem_integralPoints`: for a uniformizer `ϖ` and a cocharacter `y` of the split
  torus, `y(ϖ)` is an integral point only if `y = 1`.
* `limit_mem_integralPoints_of_isCompact`: the limit homomorphism `P(ψ)(F) → Z(ψ)(F)` maps every compact subgroup to
  integral points. So a character of `P(ψ)(F)` that is trivial on `U(ψ)(F)` and on the integral points of `Z(ψ)(F)` is
  trivial on every compact subgroup.

## The proof

A function on the model that restricts to the character `χ` of the split torus has the value `ϖ ^ ⟨χ, y⟩` at `y(ϖ)`. If
this is integral for `χ` and for `χ⁻¹`, then `⟨χ, y⟩ = 0`. For the second statement let `b` be an element of a compact
subgroup and of `P(ψ)(F)`. The integral points are open, so a power `b ^ n` with `n > 0` is integral, and then so is its
limit. Write the limit of `b` as `y(ϖ) t₀` with `t₀` integral. Since `Z(ψ)(F)` is commutative, `(y ^ n)(ϖ)` is integral,
and so `y ^ n = 1` and `y = 1`.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}

/-- A function on the model that restricts to the character `χ` of the split torus has the value `u ^ ⟨χ, y⟩` at the
point `y(u)`. -/
private theorem pointsHom_cocharacter_apply {B : Type} [CommRing B] [Algebra 𝒪[F] B] (y : T.CocharacterGroup)
    (u : Bˣ) {a : 𝒢.coord} {χ : T.CharacterGroup} (ha : T.coordinateMap a = MonoidAlgebra.single χ 1) :
    (Cocharacter.pointsHom B (T.cocharacter y) u).ofConv a = ((u ^ DiagonalizableGroup.pairing χ y : Bˣ) : B) := by
  have h : T.cocharacter y a = LaurentPolynomial.T (DiagonalizableGroup.pairing χ y) := by
    rw [MaximalSplitTorus.cocharacter, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply, ha,
      BialgHom.cocharacter_id_single, DiagonalizableGroup.pairing_def]
    rfl
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, h]
  simp

/-- **The value of a cocharacter `y` of the split torus at a uniformizer is an integral point only for `y = 1`.** -/
theorem MaximalSplitTorus.eq_one_of_pointsHom_mem_integralPoints {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ}
    (hu : (u : F) = ϖ) {y : T.CocharacterGroup}
    (h : Cocharacter.pointsHom F (T.generic y) u ∈ 𝒢.integralPoints) : y = 1 := by
  -- the pairing of `y` with every character is nonnegative
  have key (χ : T.CharacterGroup) : 0 ≤ (y χ).toAdd := by
    obtain ⟨a, ha⟩ := T.surjective (MonoidAlgebra.single χ 1)
    have h₁ := genericPointsEquiv_apply_mem h a
    rw [genericPointsEquiv_pointsHom, pointsHom_cocharacter_apply y u ha, Valuation.mem_integer_iff,
      Units.val_zpow_eq_zpow_val, map_zpow₀, hu, DiagonalizableGroup.pairing_def] at h₁
    exact (zpow_le_one_iff_right_of_lt_one₀ (Valuation.integer.v_irreducible_pos hϖ)
      (Valuation.integer.v_irreducible_lt_one hϖ)).mp h₁
  refine MonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective (le_antisymm ?_ (key χ))
  simpa using key χ⁻¹

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The limit homomorphism `P(ψ)(F) → Z(ψ)(F)` maps compact subgroups to integral points**, for a regular cocharacter
`ψ` of the split torus: if an element `b` of `P(ψ)(F)` lies in a compact subgroup of `G(F)`, then its limit is an
integral point. -/
theorem limit_mem_integralPoints_of_isCompact (h𝒢 : 𝒢.IsReductive) {ψ : T.CocharacterGroup}
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {C : Subgroup (WithConv (H →ₐ[F] F))}
    (hC : IsCompact (C : Set (WithConv (H →ₐ[F] F)))) {b : WithConv (H →ₐ[F] F)} (hb : b ∈ C)
    (hP : b ∈ Cocharacter.parabolic F (T.generic ψ)) :
    Cocharacter.limit F (T.generic ψ) ⟨b, hP⟩ ∈ 𝒢.integralPoints := by
  -- a power of `b` is integral, since the integral points are open
  obtain ⟨n, hn, -, hbn, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact 𝒢.isOpen_integralPoints hC) hb
  -- write the limit of `b` as `y(ϖ) * t₀` with an integral point `t₀`
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, (u : F) = ϖ := ⟨Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero), rfl⟩
  have hlim := Cocharacter.limit_mem_levi (A := F) ⟨b, hP⟩
  obtain ⟨y, t₀, ht₀, h⟩ := hψ.exists_eq_pointsHom_mul_integralPoints h𝒢 hϖ hu hlim
  have hy := MaximalSplitTorus.pointsHom_generic_mem_levi y ψ u
  have ht₀' : t₀ ∈ Cocharacter.levi F (T.generic ψ) := by
    rw [← inv_mul_eq_iff_eq_mul.mpr h]
    exact mul_mem ((Cocharacter.levi F (T.generic ψ)).inv_mem hy) hlim
  -- the group `Z(ψ)(F)` is commutative, so `(y ^ n)(ϖ)` is integral
  have hpow : Cocharacter.pointsHom F (T.generic (y ^ n)) u ∈ 𝒢.integralPoints := by
    have h₁ := limit_mem_integralPoints hbn ((Cocharacter.parabolic F (T.generic ψ)).pow_mem hP n)
    have h₂ : Cocharacter.limit F (T.generic ψ) ⟨b ^ n, (Cocharacter.parabolic F (T.generic ψ)).pow_mem hP n⟩ =
        Cocharacter.pointsHom F (T.generic y) u ^ n * t₀ ^ n := by
      rw [← Commute.mul_pow (hψ.mul_comm_of_mem_levi hy ht₀'), ← h, ← map_pow]
      rfl
    rw [h₂] at h₁
    rw [MaximalSplitTorus.pointsHom_generic_pow]
    exact (Subgroup.mul_mem_cancel_right _ (pow_mem ht₀ n)).mp h₁
  -- so `y` is trivial, since the values of `y` have no torsion
  have hy1 : y = 1 := MonoidHom.ext fun χ ↦ (pow_eq_one_iff_left hn.ne').mp
    (DFunLike.congr_fun (MaximalSplitTorus.eq_one_of_pointsHom_mem_integralPoints hϖ hu hpow) χ)
  rwa [h, hy1, MaximalSplitTorus.pointsHom_generic_one, one_mul]

end Functoriality
