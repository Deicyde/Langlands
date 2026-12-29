/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.WallWeights
import Functoriality.Local.ReductiveModel.Compact
import Functoriality.Local.ReductiveModel.Iwasawa
import Functoriality.Local.ReductiveModel.Weights
import Functoriality.Local.SatakeUniqueness.Contraction
import Functoriality.Local.SatakeUniqueness.Inversion
import Functoriality.Local.SatakeUniqueness.Modulus
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Crossing a wall

Let `𝒢` be a reductive model over the ring of integers of a nonarchimedean local field `F`, let `K` be the group of
integral points, let `T` be a maximal split torus of `𝒢`, and let `ϖ` be a uniformizer. This file compares the
coefficients at `μ` of the Satake transforms of a double coset `K g K` for two cocharacters `ψ` and `ψ'` on opposite
sides of a cocharacter `lam`.

* `MaximalSplitTorus.satakeCoefficient_eq_of_isOpposite`: if every weight that vanishes on `lam` has opposite signs on
  `ψ` and on `μ`, then the two coefficients are equal.

So `μ` does not lie on the walls that contain `lam`, and it lies on the side of `ψ'`. In
`Functoriality.Local.SatakeUniqueness.Chamber` this is applied to the points `lam` where a line in the direction of `μ`
meets walls.

## The proof

Let `t = μ(ϖ)`, let `M = Z(lam)(F)` and `U = U(lam)(F)`, and let `N = U(ψ)(F) ∩ M` and `N' = U(ψ')(F) ∩ M`. For `m ∈ M`
let `f m` be the number of the cosets `x K ⊆ K g K` with a representative `x ∈ (m⁻¹ t m) U`.

1. The group `U(ψ)(F)` is the semidirect product of `N` and `U`. So the number of cosets for `ψ` at `t` is the sum over
   `n ∈ N / (N ∩ K)` of the numbers of the cosets with a representative in `t n U`. The weights of `N` are negative on
   `μ`, so that the conjugation with `t⁻¹` contracts `N`. Hence the elements `t n` can be replaced by the conjugates
   `n⁻¹ t n` (`cosetSum_conj`), and the number for `ψ` is the sum of `f` over `N / (N ∩ K)`
   (`cosetCount_unipotent_eq_cosetSum`).
2. The function `f` is invariant under right multiplication with elements of `M ∩ K`, and under left multiplication with
   the values at `ϖ` of the cocharacters of `T`, because these commute with `t`. By the Iwasawa decompositions of `M`
   for `ψ` and for `ψ'`, the sums of `f` over `N / (N ∩ K)` and over `N' / (N' ∩ K)` are equal
   (`cosetSum_unipotent_inf_levi_eq`).
3. The conjugation with `t⁻¹` expands `N'`, but the conjugation with `t` contracts it. So step 1 applies to `ψ'` and to
   the elements `g⁻¹` and `t⁻¹`. The passage to the inverse elements changes the numbers of cosets for `ψ'` and for
   `lam` by the values `δ'` and `δ₀` at `t` of the modulus characters of `P(ψ')` and `P(lam)`
   (`cosetCount_unipotent_inv_inv`).

Together these steps show that `δ'` times the number of cosets for `ψ'` is `δ₀` times the number of cosets for `ψ`. If
`δ` is the value of the modulus character of `P(ψ)` at `t`, then `δ₀ ^ 2 = δ * δ'`
(`Functoriality.Local.SatakeUniqueness.WallWeights`), so that the factors `δ ^ (1/2)` and `δ' ^ (1/2)` in the definition
of the coefficients make them equal.
-/

@[expose] public section

open CategoryTheory Filter TauCeti Topology ValuativeRel WithConv
open Cocharacter (levi pointsHom unipotent)
open DiagonalizableGroup (pairing)
open scoped NNReal TauCeti.PointTopology

namespace Functoriality.MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}
  {lam μ ψ ψ' z : T.CocharacterGroup} {ϖ : 𝒪[F]} {u : Fˣ}

/-! ### The subgroups of a cocharacter -/

/-- Let every weight that vanishes on `lam` and is positive on `ψ` be positive on `z`. Then the points of `U(ψ)(F)` that
commute with `lam` lie in `U(z)(F)`. -/
private theorem unipotent_inf_levi_le (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, pairing χ lam = 0 → 0 < pairing χ ψ → 0 < pairing χ z) :
    unipotent F (T.generic ψ) ⊓ levi F (T.generic lam) ≤ unipotent F (T.generic z) := by
  intro n hn
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul lam ψ
  obtain ⟨b, hb⟩ := exists_forall_pairing_pow_mul lam z
  refine (mem_unipotent_generic_pow_mul_iff b hn.2).mp (unipotent_generic_le h𝒢 (fun χ hχ hpos ↦ ?_)
    ((mem_unipotent_generic_pow_mul_iff a hn.2).mpr hn.1))
  exact (hb b le_rfl χ hχ).1.mpr (((ha a le_rfl χ hχ).1.mp hpos).imp_right fun h' ↦ ⟨h'.1, h χ hχ h'.1 h'.2⟩)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation with an element of `Z(ψ)(F)` preserves `U(ψ)(F)`. -/
private theorem conj_mem_unipotent_of_mem_levi {m n : WithConv (H →ₐ[F] F)} (hm : m ∈ levi F (T.generic ψ))
    (hn : n ∈ unipotent F (T.generic ψ)) : m * n * m⁻¹ ∈ unipotent F (T.generic ψ) :=
  Cocharacter.conj_mem_unipotent (Cocharacter.levi_le_parabolic hm) hn

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation with a value of a cocharacter of the torus preserves the group of the points of `U(ψ)(F)` that commute
with `lam`. -/
private theorem conj_mem_unipotent_inf_levi {n : WithConv (H →ₐ[F] F)}
    (hn : n ∈ unipotent F (T.generic ψ) ⊓ levi F (T.generic lam)) (z : T.CocharacterGroup) (u : Fˣ) :
    pointsHom F (T.generic z) u * n * (pointsHom F (T.generic z) u)⁻¹ ∈
      unipotent F (T.generic ψ) ⊓ levi F (T.generic lam) :=
  have h := pointsHom_generic_mem_levi z lam u
  ⟨conj_mem_unipotent_of_mem_levi (pointsHom_generic_mem_levi z ψ u) hn.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ h hn.2) (Subgroup.inv_mem _ h)⟩

/-! ### The Levi part of a unipotent group -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The number of cosets for `U(lam)(F)` does not change if the element is multiplied by integral points on both sides
and the point on the right commutes with `lam`. -/
private theorem cosetCount_unipotent_mul_mul {k k' : WithConv (H →ₐ[F] F)} (hk : k ∈ 𝒢.integralPoints)
    (hk' : k' ∈ 𝒢.integralPoints) (hk'' : k' ∈ levi F (T.generic lam)) (g t : WithConv (H →ₐ[F] F)) :
    cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (k * t * k') =
      cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g t := by
  have h := cosetCount_mul_mul_inv (N := unipotent F (T.generic lam)) (N' := unipotent F (T.generic lam)) hk
    (inv_mem hk') (fun x ↦ ⟨fun h ↦ ?_, conj_mem_unipotent_of_mem_levi (inv_mem hk'')⟩) g t
  · rwa [inv_inv] at h
  · have h₁ := conj_mem_unipotent_of_mem_levi hk'' h
    rwa [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h₁

/-- Let `lam` lie in the closure of the chamber of `ψ`. Then `U(ψ)(F)` is the semidirect product of its subgroup `N` of
the points that commute with `lam`, and of `U(lam)(F)`. So the number of the cosets for `U(ψ)(F)` at a point `t` is the
sum over `n ∈ N`, modulo integral points, of the number of the cosets for `U(lam)(F)` at `t n`. This sum has finite
support. -/
private theorem cosetCount_unipotent_eq_cosetSum_mul (h𝒢 : 𝒢.IsReductive)
    (h₁ : ∀ χ ∈ T.weights, 0 < pairing χ lam → 0 < pairing χ ψ)
    (h₂ : ∀ χ ∈ T.weights, 0 < pairing χ ψ → 0 ≤ pairing χ lam) (g t : WithConv (H →ₐ[F] F)) :
    (Function.support fun q : (unipotent F (T.generic ψ) ⊓ levi F (T.generic lam) : Subgroup _) ⧸
        𝒢.integralPoints.subgroupOf (unipotent F (T.generic ψ) ⊓ levi F (T.generic lam)) ↦
      (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (t * (q.out : _)) : ℝ)).Finite ∧
    (cosetCount 𝒢.integralPoints (unipotent F (T.generic ψ)) g t : ℝ) =
      cosetSum 𝒢.integralPoints (unipotent F (T.generic ψ) ⊓ levi F (T.generic lam)) fun n ↦
        (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (t * n) : ℝ) := by
  refine cosetCount_eq_cosetSum inf_le_left (unipotent_generic_le h𝒢 h₁) (fun p hp ↦ ?_)
    (fun n hn v ↦ conj_mem_unipotent_of_mem_levi hn.2) (fun n hn v ↦ mem_integralPoints_of_mul_mem hn.2)
    (finite_image_doubleCoset 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints g) t
  -- the component of `p` in `N` is the limit of `p` along `lam`
  have hp' := unipotent_generic_le_parabolic_generic h𝒢 h₂ hp
  refine ⟨Cocharacter.limit F (T.generic lam) ⟨p, hp'⟩, ⟨limit_mem_unipotent_generic hp' hp,
    Cocharacter.limit_mem_levi _⟩, ?_⟩
  have h := conj_mem_unipotent_of_mem_levi (inv_mem (Cocharacter.limit_mem_levi (A := F) ⟨p, hp'⟩))
    (Cocharacter.mul_limit_inv_mem_unipotent hp')
  rwa [inv_inv, ← mul_assoc, inv_mul_cancel_right] at h

/-- **The Levi part of a unipotent group.** Let `lam` lie in the closure of the chamber of `ψ`, and let every weight
that vanishes on `lam` and is positive on `ψ` be negative on `μ`. Then the number of the cosets for `U(ψ)(F)` at `μ(ϖ)`
is the sum over the points `n` of `U(ψ)(F)` that commute with `lam`, modulo integral points, of the number of the cosets
for `U(lam)(F)` at the conjugate `n⁻¹ μ(ϖ) n`. -/
private theorem cosetCount_unipotent_eq_cosetSum (h𝒢 : 𝒢.IsReductive) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (h₁ : ∀ χ ∈ T.weights, 0 < pairing χ lam → 0 < pairing χ ψ)
    (h₂ : ∀ χ ∈ T.weights, 0 < pairing χ ψ → 0 ≤ pairing χ lam)
    (h₃ : ∀ χ ∈ T.weights, pairing χ lam = 0 → 0 < pairing χ ψ → pairing χ μ < 0) (g : WithConv (H →ₐ[F] F)) :
    (cosetCount 𝒢.integralPoints (unipotent F (T.generic ψ)) g (pointsHom F (T.generic μ) u) : ℝ) =
      cosetSum 𝒢.integralPoints (unipotent F (T.generic ψ) ⊓ levi F (T.generic lam)) fun n ↦
        (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (n⁻¹ * pointsHom F (T.generic μ) u * n) : ℝ) := by
  have hK := 𝒢.isCompact_integralPoints
  have hK' := 𝒢.isOpen_integralPoints
  obtain ⟨hfin, h⟩ := cosetCount_unipotent_eq_cosetSum_mul h𝒢 h₁ h₂ g (pointsHom F (T.generic μ) u)
  rw [h]
  -- the conjugation with `μ(ϖ)⁻¹` contracts the group of the points of `U(ψ)(F)` that commute with `lam`
  have hs : pointsHom F (T.generic μ) u = (pointsHom F (T.generic μ⁻¹) u)⁻¹ := by rw [← pointsHom_generic_inv, inv_inv]
  let P : ParabolicSubgroup H := ⟨T.generic μ⁻¹⟩
  have hP : unipotent F (T.generic ψ) ⊓ levi F (T.generic lam) ≤ P.unipotentPoints F :=
    unipotent_inf_levi_le h𝒢 fun χ hχ h h' ↦ by
      rw [DiagonalizableGroup.pairing_inv_right]
      exact neg_pos_of_neg (h₃ χ hχ h h')
  simp only [hs] at hfin ⊢
  refine (cosetSum_conj (f := fun t ↦ (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g t : ℝ))
    (fun x ↦ ?_) (fun n hn ↦ conj_mem_unipotent_inf_levi hn _ _) (fun n hn hn' ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    (fun n hn k hk hk' ↦ ?_) (fun n hn k hk hk' ↦ ?_) hfin).symm
  · exact Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hK'
      (((Homeomorph.mulLeft x).trans (Homeomorph.mulRight x⁻¹)).isCompact_preimage.mpr hK)
  · exact pointsHom_mul_mul_inv_mem_integralPoints hn' (Cocharacter.unipotent_le_parabolic (hP hn)) hu
  · filter_upwards [P.eventually_forall_pow_conj_mem hϖ hu (hK'.mem_nhds (one_mem _)) isCompact_singleton
      (Set.singleton_subset_iff.mpr (hP hn))] with j hj using hj n rfl
  · have hV : {x | n⁻¹ * x * n ∈ 𝒢.integralPoints} ∈ 𝓝 1 :=
      (hK'.preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds (by simp [one_mem])
    filter_upwards [P.eventually_forall_pow_conj_mem hϖ hu hV (hK.inter_right (P.isClosed_unipotentPoints F))
      Set.inter_subset_right] with j hj b hb hb' using hj b ⟨hb', hP hb⟩
  · have h := cosetCount_unipotent_mul_mul (one_mem _) hk' hk.2 g ((pointsHom F (T.generic μ⁻¹) u)⁻¹ * n)
    rw [one_mul] at h
    exact congrArg Nat.cast h
  · have h := cosetCount_unipotent_mul_mul (T := T) (lam := lam) hk' (one_mem _) (one_mem _) g
      ((pointsHom F (T.generic μ⁻¹) u)⁻¹ * n)
    rw [mul_one] at h
    exact congrArg Nat.cast h

/-! ### The comparison of the two sides of a wall -/

/-- The Iwasawa decomposition of `Z(lam)(F)`, with the values of the cocharacters of the torus at a uniformizer. -/
private theorem exists_eq_pointsHom_mul_mul (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) {m : WithConv (H →ₐ[F] F)} (hm : m ∈ levi F (T.generic lam)) :
    ∃ y : T.CocharacterGroup, ∃ n ∈ unipotent F (T.generic ψ) ⊓ levi F (T.generic lam), ∃ k ∈ 𝒢.integralPoints,
      m = pointsHom F (T.generic y) u * n * k := by
  obtain ⟨k, hk, t, ht, v, hv, h⟩ := hψ.exists_eq_integralPoints_mul_levi_mul_unipotent h𝒢 (inv_mem hm)
  obtain ⟨y, t₀, ht₀, h'⟩ := hψ.exists_eq_pointsHom_mul_integralPoints h𝒢 hϖ hu (inv_mem ht)
  refine ⟨y, _, conj_mem_unipotent_inf_levi (inv_mem hv) y⁻¹ u, t₀ * k⁻¹, mul_mem ht₀ (inv_mem hk.1), ?_⟩
  rw [← inv_inv m, h, mul_inv_rev, mul_inv_rev, h', pointsHom_generic_inv]
  group

/-- The sum over the points `n` of `U(ψ)(F)` that commute with `lam` in `cosetCount_unipotent_eq_cosetSum` is the same
for all regular cocharacters `ψ`. It is a sum over the conjugates of `μ(ϖ)` in `Z(lam)(F)`. -/
private theorem cosetSum_unipotent_inf_levi_eq (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ')) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (lam μ : T.CocharacterGroup) (g : WithConv (H →ₐ[F] F)) :
    (cosetSum 𝒢.integralPoints (unipotent F (T.generic ψ) ⊓ levi F (T.generic lam)) fun n ↦
        (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (n⁻¹ * pointsHom F (T.generic μ) u * n) : ℝ)) =
      cosetSum 𝒢.integralPoints (unipotent F (T.generic ψ') ⊓ levi F (T.generic lam)) fun n ↦
        (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g (n⁻¹ * pointsHom F (T.generic μ) u * n) : ℝ) := by
  -- the group `A` of the values of the cocharacters at the uniformizer
  let A : Subgroup (WithConv (H →ₐ[F] F)) := (MonoidHom.mk' (fun y : T.CocharacterGroup ↦ pointsHom F (T.generic y) u)
    fun y y' ↦ pointsHom_generic_mul y y' u).range
  have hA {φ : T.CocharacterGroup} (hφ : IsRegularCocharacter 𝒢 (T.cocharacter φ)) :
      ∀ m ∈ levi F (T.generic lam), ∃ a ∈ A, ∃ n ∈ unipotent F (T.generic φ) ⊓ levi F (T.generic lam),
        ∃ k ∈ 𝒢.integralPoints, m = a * n * k := fun m hm ↦ by
    obtain ⟨y, h⟩ := exists_eq_pointsHom_mul_mul h𝒢 hφ hϖ hu hm
    exact ⟨_, ⟨y, rfl⟩, h⟩
  have hA' (φ : T.CocharacterGroup) : ∀ a ∈ A, ∀ n ∈ unipotent F (T.generic φ) ⊓ levi F (T.generic lam),
      a⁻¹ * n * a ∈ unipotent F (T.generic φ) ⊓ levi F (T.generic lam) := by
    rintro _ ⟨y, rfl⟩ n hn
    have h := conj_mem_unipotent_inf_levi hn y⁻¹ u
    rwa [pointsHom_generic_inv, inv_inv] at h
  have hA'' (φ : T.CocharacterGroup) : ∀ a ∈ A, ∀ n ∈ unipotent F (T.generic φ) ⊓ levi F (T.generic lam),
      a * n ∈ 𝒢.integralPoints → a = 1 := by
    rintro _ ⟨y, rfl⟩ n hn h
    have h₁ := mem_integralPoints_of_mul_mem (pointsHom_generic_mem_levi y φ u) hn.1 h
    rw [eq_one_of_pointsHom_mem_integralPoints hϖ hu h₁]
    exact pointsHom_generic_one u
  refine cosetSum_eq_cosetSum (A := A) (M := levi F (T.generic lam)) ?_ inf_le_right inf_le_right (hA hψ) (hA hψ')
    (hA' ψ) (hA' ψ') (hA'' ψ) (hA'' ψ') ?_
  · rintro _ ⟨y, rfl⟩
    exact pointsHom_generic_mem_levi y lam u
  -- the summand is invariant under the left multiplication with `A`, which commutes with `μ(ϖ)`
  · rintro _ ⟨y, rfl⟩ m hm k hk hk'
    have h₁ : pointsHom F (T.generic μ) u * pointsHom F (T.generic y) u =
        pointsHom F (T.generic y) u * pointsHom F (T.generic μ) u := by
      rw [← pointsHom_generic_mul, ← pointsHom_generic_mul, mul_comm]
    have h₂ : (pointsHom F (T.generic y) u * m * k)⁻¹ * pointsHom F (T.generic μ) u *
        (pointsHom F (T.generic y) u * m * k) = k⁻¹ * (m⁻¹ * pointsHom F (T.generic μ) u * m) * k := by
      rw [mul_inv_rev, mul_inv_rev, mul_assoc, ← mul_assoc _ _ k, ← mul_assoc _ _ m, h₁]
      group
    refine congrArg Nat.cast ?_
    change cosetCount _ _ g ((pointsHom F (T.generic y) u * m * k)⁻¹ * pointsHom F (T.generic μ) u *
        (pointsHom F (T.generic y) u * m * k)) = _
    rw [h₂]
    exact cosetCount_unipotent_mul_mul (inv_mem hk) hk hk' g _

/-- Counting cosets and inversion for the parabolic subgroup of a cocharacter `ψ` of the torus: the modulus character is
expressed by the weights. The element is a conjugate `n⁻¹ μ(ϖ) n` with `n ∈ Z(ψ)(F)`. -/
private theorem cosetCount_unipotent_inv_inv (ψ μ : T.CocharacterGroup) (u : Fˣ) (g : WithConv (H →ₐ[F] F))
    {n : WithConv (H →ₐ[F] F)} (hn : n ∈ levi F (T.generic ψ)) :
    (cosetCount 𝒢.integralPoints (unipotent F (T.generic ψ)) g⁻¹ (n⁻¹ * pointsHom F (T.generic μ⁻¹) u * n) : ℝ) =
      T.modulus u ψ μ *
        cosetCount 𝒢.integralPoints (unipotent F (T.generic ψ)) g (n⁻¹ * pointsHom F (T.generic μ) u * n) := by
  let P : ParabolicSubgroup H := ⟨T.generic ψ⟩
  let p : P.points F := ⟨pointsHom F (T.generic μ) u, Cocharacter.levi_le_parabolic (pointsHom_generic_mem_levi μ ψ u)⟩
  let q : P.points F := ⟨n, Cocharacter.levi_le_parabolic hn⟩
  have h := cosetCount_inv_inv P 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints g (q⁻¹ * p * q)
  -- the modulus character is invariant under conjugation
  have h₁ : ((P.modulus F (q⁻¹ * p * q) : ℝ≥0) : ℝ) = T.modulus u ψ μ := by
    rw [← modulus_points_eq ψ μ u (p := p) rfl, mul_assoc, map_mul, mul_comm, ← map_mul, mul_inv_cancel_right]
  have h₂ : (((q⁻¹ * p * q : P.points F) : WithConv (H →ₐ[F] F)))⁻¹ = n⁻¹ * pointsHom F (T.generic μ⁻¹) u * n := by
    rw [pointsHom_generic_inv]
    simp [p, q, mul_assoc]
  rw [h₁, h₂] at h
  exact h

/-- **Crossing a wall.** Let `ψ` and `ψ'` be near the cocharacter `lam`, on opposite sides, and let every weight that
vanishes on `lam` have opposite signs on `ψ` and on `μ`. Then the coefficients at `μ` of the Satake transforms for `ψ`
and for `ψ'` are equal. -/
theorem satakeCoefficient_eq_of_isOpposite (h𝒢 : 𝒢.IsReductive) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ)
    (h : T.IsOpposite lam ψ ψ') (hμ : ∀ χ ∈ T.weights, pairing χ lam = 0 →
      0 < pairing χ ψ ∧ pairing χ μ < 0 ∨ pairing χ ψ < 0 ∧ 0 < pairing χ μ) (g : WithConv (H →ₐ[F] F)) :
    T.satakeCoefficient u ψ g μ = T.satakeCoefficient u ψ' g μ := by
  have hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ) := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ ↦ by
    have := h χ hχ
    omega
  have hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ') := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ ↦ by
    have := h χ hχ
    omega
  -- the numbers of cosets for `ψ` at `μ(ϖ)`, and for `ψ'` at the inverse of `μ(ϖ)`, are sums over the Levi parts
  have h₁ := cosetCount_unipotent_eq_cosetSum (ψ := ψ) (μ := μ) h𝒢 hϖ hu (fun χ hχ h₀ ↦ ((h χ hχ).1 h₀).1)
    (fun χ hχ _ ↦ by have := h χ hχ; omega) (fun χ hχ h₀ _ ↦ by have := hμ χ hχ h₀; omega) g
  have h₂ := cosetCount_unipotent_eq_cosetSum (ψ := ψ') (μ := μ⁻¹) h𝒢 hϖ hu (fun χ hχ h₀ ↦ ((h χ hχ).1 h₀).2)
    (fun χ hχ _ ↦ by have := h χ hχ; omega) (fun χ hχ h₀ _ ↦ by
      rw [DiagonalizableGroup.pairing_inv_right]
      have := h χ hχ
      have := hμ χ hχ h₀
      omega) g⁻¹
  -- the two sums are proportional
  have h₃ : cosetSum 𝒢.integralPoints (unipotent F (T.generic ψ') ⊓ levi F (T.generic lam)) (fun n ↦
        (cosetCount 𝒢.integralPoints (unipotent F (T.generic lam)) g⁻¹ (n⁻¹ * pointsHom F (T.generic μ⁻¹) u * n) : ℝ)) =
      T.modulus u lam μ * cosetCount 𝒢.integralPoints (unipotent F (T.generic ψ)) g (pointsHom F (T.generic μ) u) := by
    rw [h₁, cosetSum_unipotent_inf_levi_eq h𝒢 hψ hψ' hϖ hu, cosetSum, cosetSum, ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun q ↦ cosetCount_unipotent_inv_inv lam μ u g q.out.2.2
  have h₄ := cosetCount_unipotent_inv_inv ψ' μ u g (one_mem _)
  simp only [inv_one, one_mul, mul_one] at h₄
  rw [h₂, h₃] at h₄
  -- the value of the modulus character of `lam` is the geometric mean of those of `ψ` and `ψ'`
  have h₅ : T.modulus u lam μ = √(T.modulus u ψ' μ) * √(T.modulus u ψ μ) := by
    have h₀ : ((normalizedAbsoluteValue F u : ℚ≥0) : ℝ) ≠ 0 :=
      (NNRat.cast_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr u.ne_zero))).ne'
    rw [← Real.sqrt_mul (T.modulus_pos u ψ' μ).le, eq_comm, Real.sqrt_eq_iff_mul_self_eq
      (mul_pos (T.modulus_pos u ψ' μ) (T.modulus_pos u ψ μ)).le (T.modulus_pos u lam μ).le, modulus, modulus, modulus,
      ← zpow_add₀ h₀, ← zpow_add₀ h₀, ← two_mul, ← weightSum_add_weightSum h𝒢 h, add_comm]
  rw [h₅, mul_assoc] at h₄
  refine mul_left_cancel₀ (Real.sqrt_pos.mpr (T.modulus_pos u ψ' μ)).ne' (h₄.trans ?_)
  rw [satakeCoefficient, ← mul_assoc, Real.mul_self_sqrt (T.modulus_pos u ψ' μ).le]

end Functoriality.MaximalSplitTorus
