/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import Functoriality.Ported.TauCeti.BigCellLocalRing
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.FaithfullyFlatDescent
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.ZariskiDense

/-!
# Borel subgroups over a local field are conjugate under the rational points

Let `G` be a smooth connected affine algebraic group over a field `F`, and let `l` be a cocharacter of `G` over `F` such
that `P(l)` is a Borel subgroup. If `G(F)` is Zariski dense in `G`, then every Borel subgroup `B` of `G` over `F` is
conjugate to `P(l)` by a point of `G(F)` (`exists_eq_conjugate_parabolicDefiningHopfIdeal_of_vanishingIdeal_eq_bot`).
This applies to every nonarchimedean local field `F` (`exists_eq_conjugate_parabolicDefiningHopfIdeal`).

## The proof

Over the algebraic closure `F̄` the Borel subgroups are conjugate, `B = x P(l) x⁻¹` with `x ∈ G(F̄)`. The big cell
`U(l⁻¹) P(l)` is open and dense in `G`, and `G(F)` is Zariski dense. So after a conjugation of `B` by a point of `G(F)`
we may assume that `x = u p` with `u ∈ U(l⁻¹)(F̄)` and `p ∈ P(l)(F̄)`, hence `B = u P(l) u⁻¹`. This `u` is a point over
`F`. In fact, let `u₁` and `u₂` be the two images of `u` in `U(l⁻¹)(F̄ ⊗ F̄)`, where the tensor product is over `F`. As
`B` is defined over `F`, the point `z = u₂⁻¹ u₁` normalizes `P(l)`. So `z` conjugates the values of `l` into
`P(l) ∩ P(l⁻¹) = Z(l)`. Therefore `z` lies in `Z(l) ∩ U(l⁻¹) = 1`, and `u₁ = u₂`. An element `a` of `F̄` with
`a ⊗ 1 = 1 ⊗ a` lies in `F`.

The last step does not use the Galois group, because `F̄` is not separable over `F` in characteristic `p`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace Functoriality

/-- Membership in a closed subgroup may be tested after an injective change of the value algebra. -/
private theorem mapValue_mem_quotientPointsSubgroup_iff {k : Type} [Field k] {H : _root_.CommHopfAlgCat.{0} k}
    (J : HopfIdeal k H) {A A' : Type} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {φ : A →ₐ[k] A'}
    (hφ : Function.Injective φ) (y : WithConv (H →ₐ[k] A)) :
    AlgHom.mapValue φ y ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k A') ↔
      y ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k A) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  refine forall₂_congr fun h _ ↦ ?_
  rw [AlgHom.mapValue_apply]
  exact map_eq_zero_iff φ hφ

/-- Conjugation by `a⁻¹ b` and then by `a` is conjugation by `b`. -/
private theorem mul_inv_mul_mul_mul_inv_mul_inv {G : Type*} [Group G] (a b x : G) :
    a * (a⁻¹ * b * x * (a⁻¹ * b)⁻¹) * a⁻¹ = b * x * b⁻¹ := by
  group

/-- **Descent of the conjugating point.** Let `J` define a closed subgroup `B` of an affine group `G` over a field `k`,
and let `w` be a point of `G` over an extension `K` of `k` with `B = w P(l) w⁻¹`. If the two images `w₁` and `w₂` of `w`
over `K ⊗ K` satisfy `w₂⁻¹ w₁ ∈ U(l⁻¹)`, then `w` is a point over `k`. -/
private theorem exists_eq_conjugate_of_inv_mul_mem_unipotent {k K : Type} [Field k] [Field K] [Algebra k K]
    {H : _root_.CommHopfAlgCat.{0} k} {J : HopfIdeal k H} {l : H →ₐc[k] LaurentPolynomial k} {w : WithConv (H →ₐ[k] K)}
    (hw : ∀ (A : Type) [CommRing A] [Algebra k A] (φ : K →ₐ[k] A) (y : WithConv (H →ₐ[k] A)),
      AlgHom.mapValue φ w * y * (AlgHom.mapValue φ w)⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k A) ↔ y ∈ Cocharacter.parabolic A l)
    (hu : (AlgHom.mapValue (Algebra.TensorProduct.includeRight : K →ₐ[k] K ⊗[k] K) w)⁻¹ *
      AlgHom.mapValue (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] K) w ∈
        Cocharacter.unipotent (K ⊗[k] K) l.oppositeCocharacter) :
    ∃ g : WithConv (H →ₐ[k] k), J = (Cocharacter.parabolicDefiningHopfIdeal l).conjugate g := by
  set i₁ : K →ₐ[k] K ⊗[k] K := Algebra.TensorProduct.includeLeft
  set i₂ : K →ₐ[k] K ⊗[k] K := Algebra.TensorProduct.includeRight
  set z := (AlgHom.mapValue i₂ w)⁻¹ * AlgHom.mapValue i₁ w with hz
  set c := IsScalarTower.toAlgHom k (K ⊗[k] K) (LaurentPolynomial (K ⊗[k] K))
  have hconst : Cocharacter.constPoint _ z = AlgHom.mapValue c z := by
    rw [Cocharacter.constPoint_apply, AlgHom.mapValue_apply]
  -- `z` conjugates the values of `l⁻¹` into `P(l) ∩ P(l⁻¹) = Z(l)`
  have hlevi : Cocharacter.constPoint _ z * Cocharacter.genericPoint _ l.oppositeCocharacter *
      (Cocharacter.constPoint _ z)⁻¹ ∈ Cocharacter.levi _ l.oppositeCocharacter := by
    have hgen := Cocharacter.genericPoint_mem_levi (A := K ⊗[k] K) l.oppositeCocharacter
    rw [Cocharacter.levi_oppositeCocharacter, ← Cocharacter.parabolic_inf_oppositeCocharacter, Subgroup.mem_inf]
    constructor
    · rw [Cocharacter.levi_oppositeCocharacter] at hgen
      have h := (hw _ (c.comp i₁) _).mpr (Cocharacter.levi_le_parabolic hgen)
      refine (hw _ (c.comp i₂) _).mp ?_
      convert h using 1
      rw [hconst, hz, map_mul, map_inv, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue]
      exact mul_inv_mul_mul_mul_inv_mul_inv _ _ _
    · have h := Cocharacter.unipotent_le_parabolic (Cocharacter.constPoint_mem_unipotent hu)
      exact mul_mem (mul_mem h (Cocharacter.levi_le_parabolic hgen)) (inv_mem h)
  -- so `z = 1`, and `w` comes from a point `g` over `k`
  have hz₁ : z = 1 := Cocharacter.eq_one_of_mem_unipotent_of_mem_levi hu
    ((BialgHom.conj_genericPoint_mem_levi_iff _ (Cocharacter.unipotent_le_parabolic hu)).mp hlevi)
  have hmem : w ∈ AlgHom.descentSubgroup (R := k) (H := H) k K :=
    (AlgHom.mem_descentSubgroup_iff_mapValue_eq k K w).mpr (inv_mul_eq_one.mp hz₁).symm
  set g := (AlgHom.faithfullyFlatDescentMulEquiv (R := k) (H := H) k K).symm ⟨w, hmem⟩
  have hgw : AlgHom.mapValue (Algebra.ofId k K) g = w := by
    rw [AlgHom.mapValue_apply]
    exact AlgHom.mapValue_faithfullyFlatDescentMulEquiv_symm_apply k K ⟨w, hmem⟩
  refine ⟨g, HopfIdeal.eq_conjugate_of_forall_mem_iff g fun A y ↦ ?_⟩
  -- compare the points over `A` with the points over `K ⊗ A`
  let j : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have h := hw (K ⊗[k] A) Algebra.TensorProduct.includeLeft (AlgHom.mapValue j y)
  rw [← hgw, AlgHom.mapValue_mapValue_ofId, ← AlgHom.mapValue_mapValue_ofId j, ← map_inv, ← map_mul, ← map_mul,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := CommAlgCat.of k (K ⊗[k] A))] at h
  exact ((mapValue_mem_quotientPointsSubgroup_iff J hj _).symm.trans h).trans
    (mapValue_mem_quotientPointsSubgroup_iff _ hj y)

/-- Two Borel subgroups of `G` over a field `k` are conjugate by a point of `G` over any algebraically closed field `K`
that contains `k`. -/
private theorem exists_forall_mul_mul_inv_mem_iff {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    [IsAlgClosed K] {H : FiniteTypeCommHopfAlgCat.{0, 0} k} {I J : HopfIdeal k H.obj} (hI : I.IsBorelOver k H.obj)
    (hJ : J.IsBorelOver k H.obj) :
    ∃ x : WithConv (H →ₐ[k] K), ∀ (A : Type) [CommRing A] [Algebra k A] (φ : K →ₐ[k] A) (y : WithConv (H →ₐ[k] A)),
      AlgHom.mapValue φ x * y * (AlgHom.mapValue φ x)⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k A) ↔
          y ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k A) := by
  obtain ⟨x, hx⟩ := HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq (hI.geometricFiber K) (hJ.geometricFiber K)
  refine ⟨(AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H.obj) (R := K)).symm x, fun A _ _ φ y ↦ ?_⟩
  let : Algebra K A := φ.toRingHom.toAlgebra
  have : IsScalarTower k K A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hφ : (Algebra.ofId K A).restrictScalars k = φ := rfl
  have h := AlgHom.mapValue_baseChangePointsMulEquiv (Algebra.ofId K A)
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H.obj) (R := K)).symm x)
  rw [MulEquiv.apply_symm_apply, hφ] at h
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := K) (R := A) J,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := K) (R := A) I, map_mul, map_mul,
    map_inv, ← h, ← hx]
  exact CommHopfAlgCat.pointConjugation_mem_conjugate_iff _ x (CommAlgCat.of K A) _

/-- Conjugation of `a⁻¹ x a` by `b a` is conjugation of `x` by `b`. -/
private theorem mul_mul_inv_mul_mul_mul_mul_inv {G : Type*} [Group G] (a b x : G) :
    b * a * (a⁻¹ * x * a) * (b * a)⁻¹ = b * x * b⁻¹ := by
  group

/-- **Rational conjugacy of Borel subgroups.** Let `P(l)` be a Borel subgroup of a smooth connected group `G` over a
field `F`, for a cocharacter `l` over `F`, and let the group `G(F)` be Zariski dense in `G`. Then every Borel subgroup
of `G` over `F` is conjugate to `P(l)` by a point of `G(F)`. -/
theorem exists_eq_conjugate_parabolicDefiningHopfIdeal_of_vanishingIdeal_eq_bot {F : Type} [Field F]
    {H : FiniteTypeCommHopfAlgCat.{0, 0} F} [Algebra.Smooth F H.obj] [ConnectedSpace (PrimeSpectrum H.obj)]
    (hdense : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[F] F))) = ⊥) {l : H →ₐc[F] LaurentPolynomial F}
    (hl : (Cocharacter.parabolicDefiningHopfIdeal l).IsBorelOver F H.obj) {B : HopfIdeal F H.obj}
    (hB : B.IsBorelOver F H.obj) :
    ∃ g : WithConv (H →ₐ[F] F), B = (Cocharacter.parabolicDefiningHopfIdeal l).conjugate g := by
  -- over the algebraic closure `B = x P(l) x⁻¹`, and `x = γ u p` by the density of the rational points
  obtain ⟨x, hx⟩ := exists_forall_mul_mul_inv_mem_iff (AlgebraicClosure F) hl hB
  obtain ⟨γ, -, u, hu, p, hp, h⟩ := exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot l.oppositeCocharacter hdense x
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp
  refine exists_eq_conjugate_of_inv_mul_mem_unipotent (H := H.obj) (w := AlgHom.mapValue (Algebra.ofId F _) γ * u)
    (fun A _ _ φ y ↦ ?_) ?_
  · -- the factor `p` normalizes `P(l)`
    have hpA : AlgHom.mapValue φ p ∈ Cocharacter.parabolic A l := Cocharacter.parabolic_le_comap φ hp
    have hyp := hx A φ ((AlgHom.mapValue φ p)⁻¹ * y * AlgHom.mapValue φ p)
    rw [Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := CommAlgCat.of F A),
      mul_mem_cancel_right hpA, mul_mem_cancel_left (inv_mem hpA), ← h, map_mul _ _ p] at hyp
    rw [← hyp]
    exact iff_of_eq (congrArg (· ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of F A))
      (mul_mul_inv_mul_mul_mul_mul_inv _ _ _).symm)
  · -- the factor `γ` has the same two images over the tensor square
    rw [map_mul, map_mul, AlgHom.mapValue_mapValue_ofId, AlgHom.mapValue_mapValue_ofId, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
    exact mul_mem (inv_mem (Cocharacter.unipotent_le_comap _ hu)) (Cocharacter.unipotent_le_comap _ hu)

/-- **Borel subgroups over a local field are conjugate under the rational points.** Let `P(l)` be a Borel subgroup of a
smooth connected group `G` over a nonarchimedean local field `F`, for a cocharacter `l` over `F`. Then every Borel
subgroup of `G` over `F` is conjugate to `P(l)` by a point of `G(F)`. -/
theorem exists_eq_conjugate_parabolicDefiningHopfIdeal {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} [Algebra.Smooth F H.obj]
    [ConnectedSpace (PrimeSpectrum H.obj)] {l : H →ₐc[F] LaurentPolynomial F}
    (hl : (Cocharacter.parabolicDefiningHopfIdeal l).IsBorelOver F H.obj) {B : HopfIdeal F H.obj}
    (hB : B.IsBorelOver F H.obj) :
    ∃ g : WithConv (H →ₐ[F] F), B = (Cocharacter.parabolicDefiningHopfIdeal l).conjugate g :=
  exists_eq_conjugate_parabolicDefiningHopfIdeal_of_vanishingIdeal_eq_bot
    (HopfIdeal.vanishingIdeal_eq_bot_of_isOpen_of_isNonarchimedeanLocalField (by simp)) hl hB

end Functoriality
