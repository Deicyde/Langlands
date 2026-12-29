/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Cyclic
import Functoriality.Group.RootSpaces.Levi.Points
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Subcomodule
import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Semi-invariant functionals and weight vectors

Let `M` be a representation of an affine group `G` over an algebraically closed field `k`. A functional `φ : M → k` is
semi-invariant under a subgroup if every point `b` of the subgroup multiplies it by a scalar, that is,
`φ (b • v) = c * φ v` for all `v`, with a scalar `c` that depends on `b`. This file collects what is needed about such
functionals, and about vectors that span a stable line, for the comparison of Borel subgroups in
`Functoriality.Group.RootSpaces.Levi.UnipotentIntersection`.

## Main results

* `exists_dual_ne_zero_forall_exists_apply_eq_mul`: a smooth connected solvable subgroup has a semi-invariant functional
  `φ ≠ 0` on every finite-dimensional representation `M ≠ 0`. This is the theorem of Lie and Kolchin for the dual
  representation.
* `exists_mem_cocharacterWeightSpace_of_forall_pointsHom`: a vector `v ≠ 0` that spans a line stable under a cocharacter
  is a weight vector for this cocharacter.
* `apply_cocharacterWeightProj_of_forall_pointsHom`: a functional that is semi-invariant under a cocharacter and does
  not vanish at some vector of weight `n` factors through the projection onto the vectors of weight `n`.
* `apply_basePointsRepresentation_ne_zero_of_cyclic_eq_top`: let `G` be smooth and connected, let `m` generate `M`, let
  the unipotent group `U(l)` of a cocharacter `l` stabilize the line of `g • m`, and let `φ ≠ 0` be semi-invariant under
  the parabolic group `P(-l)`. Then `φ` does not vanish at `g • m`. Otherwise the function `x ↦ φ (x • g • m)` would
  vanish on the products `p u` with `p` in `P(-l)` and `u` in `U(l)`. These products are dense in `G`, so `φ` would
  vanish on all translates of `m`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 16.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Comodule WithConv
open scoped TensorProduct

namespace Functoriality

universe u

variable {k M : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [AddCommGroup M] [Module k M]
  [Comodule k H M]

attribute [local instance] Comodule.dual in
/-- **The theorem of Lie and Kolchin for functionals.** Over an algebraically closed field, a smooth connected solvable
subgroup has a nonzero semi-invariant functional on every nonzero finite-dimensional representation. -/
theorem exists_dual_ne_zero_forall_exists_apply_eq_mul [Algebra.FiniteType k H] [Module.Finite k M] [Nontrivial M]
    {B : HopfIdeal k H} (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B) :
    ∃ φ : Module.Dual k M, φ ≠ 0 ∧ ∀ b ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k),
      ∃ c : k, ∀ v, φ (basePointsRepresentation M b v) = c * φ v := by
  let S := CommHopfAlgCat.quotient H B
  let q : H →ₐc[k] S := (CommHopfAlgCat.mkQuotient H B).hom
  let _ : Comodule k S M := Corestrict q.toCoalgHom
  have : Algebra.Smooth k S := (smoothCommHopfAlgProperty_iff _).mp hB.smooth
  have : IsReduced S := isReduced_of_smooth k S
  have : ConnectedSpace (PrimeSpectrum S) := hB.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (S →ₐ[k] k)) := hB.geometricallySolvable.isSolvable
  obtain ⟨φ, c, hφ, -, hφc⟩ := (hasNonzeroWeightVector_iff (k := k) (C := S) (M := Module.Dual k M)).mp
    hasNonzeroWeightVector_of_isSolvable
  refine ⟨φ, hφ, fun b hb ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (CommHopfAlgCat.range_mapDomain_mkQuotient H B (A := k)).ge hb
  refine ⟨(z⁻¹).ofConv c, fun v ↦ ?_⟩
  have h := basePointsRepresentation_dual_apply (H := S) z⁻¹ φ v
  rw [inv_inv, basePointsRepresentation_corestrict, basePointsRepresentation_apply_eq_tensorComponent, hφc] at h
  rw [← h]
  simp

/-- Over an algebraically closed field, distinct integers are the exponents of distinct characters of the multiplicative
group. -/
private theorem exists_zpow_ne_zpow (k : Type*) [Field k] [IsAlgClosed k] {i j : ℤ} (h : i ≠ j) :
    ∃ t : kˣ, ((t ^ i : kˣ) : k) ≠ ((t ^ j : kˣ) : k) := by
  by_contra! hcon
  have hpos : 0 < (i - j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr h)
  refine Set.infinite_univ (α := k)
    (((Polynomial.nthRootsFinset (i - j).natAbs (1 : k)).finite_toSet.insert 0).subset fun x _ ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · exact Set.mem_insert _ _
  · have hu : Units.mk0 x hx ^ (i - j).natAbs = 1 := pow_natAbs_eq_one.mpr <| by
      rw [zpow_sub, Units.ext (hcon (Units.mk0 x hx)), mul_inv_cancel]
    exact Set.mem_insert_of_mem _ (by simpa [Polynomial.mem_nthRootsFinset hpos] using congrArg Units.val hu)

variable {l : H →ₐc[k] LaurentPolynomial k}

omit [IsAlgClosed k] in
/-- The action of a cocharacter on the components of a vector. -/
private theorem cocharacterWeightProj_pointsHom (t : kˣ) (i : ℤ) (v : M) :
    l.cocharacterWeightProj M i (basePointsRepresentation M (pointsHom k l t) v) =
      ((t ^ i : kˣ) : k) • l.cocharacterWeightProj M i v := by
  have hv : v ∈ ⨆ j, l.cocharacterWeightSpace M j := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, smul_add, hv, hw]
  | mem j v hv =>
    rw [l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hv, map_smul]
    by_cases h : i = j
    · rw [h]
    · rw [l.cocharacterWeightProj_of_mem_of_ne h hv, smul_zero, smul_zero]

/-- Over an algebraically closed field, a nonzero vector that spans a line stable under a cocharacter is a weight vector
for the cocharacter. -/
theorem exists_mem_cocharacterWeightSpace_of_forall_pointsHom {v : M} (hv₀ : v ≠ 0)
    (hv : ∀ t : kˣ, ∃ c : k, basePointsRepresentation M (pointsHom k l t) v = c • v) :
    ∃ n, v ∈ l.cocharacterWeightSpace M n := by
  obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj v).exists
  obtain ⟨n, hns, hn⟩ : ∃ n ∈ s, l.cocharacterWeightProj M n v ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [hs])
  refine ⟨n, ?_⟩
  -- If `t` acts on `v` by `c`, then `t ^ i = c` for every weight `i` that occurs in `v`.
  have hi (i : ℤ) (hin : i ≠ n) : l.cocharacterWeightProj M i v = 0 := by
    obtain ⟨t, ht⟩ := exists_zpow_ne_zpow k hin
    obtain ⟨c, hc⟩ := hv t
    have h (j : ℤ) : (((t ^ j : kˣ) : k) - c) • l.cocharacterWeightProj M j v = 0 := by
      rw [sub_smul, ← cocharacterWeightProj_pointsHom, hc, map_smul, sub_self]
    refine (smul_eq_zero.mp (h i)).resolve_left ?_
    exact sub_ne_zero.mpr (sub_eq_zero.mp ((smul_eq_zero.mp (h n)).resolve_right hn) ▸ ht)
  rw [Finset.sum_eq_single_of_mem n hns fun i _ hin ↦ hi i hin] at hs
  exact hs ▸ l.cocharacterWeightProj_mem n v

/-- Over an algebraically closed field, a functional that is semi-invariant under a cocharacter and does not vanish at a
vector of weight `n` only sees the component of weight `n`. -/
theorem apply_cocharacterWeightProj_of_forall_pointsHom {φ : Module.Dual k M}
    (hφ : ∀ t : kˣ, ∃ c : k, ∀ v, φ (basePointsRepresentation M (pointsHom k l t) v) = c * φ v) {n : ℤ} {w : M}
    (hw : w ∈ l.cocharacterWeightSpace M n) (hφw : φ w ≠ 0) (v : M) : φ (l.cocharacterWeightProj M n v) = φ v := by
  have hv : v ∈ ⨆ j, l.cocharacterWeightSpace M j := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, hv, hw]
  | mem i v hv =>
    rcases eq_or_ne i n with rfl | hin
    · rw [l.cocharacterWeightProj_of_mem hv]
    -- Some `t` with `t ^ i ≠ t ^ n` acts on `φ` by `t ^ n`, so `φ` vanishes on vectors of weight `i`.
    obtain ⟨t, ht⟩ := exists_zpow_ne_zpow k hin
    obtain ⟨c, hc⟩ := hφ t
    have h {j : ℤ} {x : M} (hx : x ∈ l.cocharacterWeightSpace M j) : (((t ^ j : kˣ) : k) - c) * φ x = 0 := by
      rw [sub_mul, ← hc, l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hx, map_smul,
        smul_eq_mul, sub_self]
    rw [l.cocharacterWeightProj_of_mem_of_ne hin.symm hv, map_zero]
    refine ((mul_eq_zero.mp (h hv)).resolve_left ?_).symm
    exact sub_ne_zero.mpr (sub_eq_zero.mp ((mul_eq_zero.mp (h hw)).resolve_right hφw) ▸ ht)

/-- A nonzero function on a smooth connected group does not vanish at some product `p * u` of a point `p` of the
parabolic subgroup of `-l` and a point `u` of the unipotent subgroup of `l`. -/
private theorem exists_mem_parabolic_mul_unipotent_apply_ne_zero [Algebra.FiniteType k H] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k) {f : H} (hf : f ≠ 0) :
    ∃ p ∈ parabolic k l.oppositeCocharacter, ∃ u ∈ unipotent k l, (p * u).ofConv f ≠ 0 := by
  let A₁ := H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal
  let A₂ := H ⧸ l.unipotentDefiningHopfIdeal.toIdeal
  have : Algebra.Smooth k (A₁ ⊗[k] A₂) := .comp k A₁ _
  have : IsReduced (A₁ ⊗[k] A₂) := isReduced_of_smooth k _
  have hcf : l.parabolicBigCellCoordinateMap f ≠ 0 := fun h ↦ hf <|
    l.injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul <| by
      rw [map_zero, ← l.parabolicBigCellCoordinateMap_toLinearMap]
      exact h
  have : Algebra.FiniteType k (A₁ ⊗[k] A₂) := .trans (S := A₁) inferInstance inferInstance
  obtain ⟨x, hx⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := k) fun h ↦ hcf h.eq_zero
  refine ⟨toConv ((x.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ k _)), ?_,
    toConv ((x.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ k _)), ?_, ?_⟩
  · rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal l.oppositeCocharacter]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← l.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← l.toConv_comp_parabolicBigCellCoordinateMap]
    exact hx

/-- Let a representation `M` of a smooth connected group `G` over an algebraically closed field be generated by `m`, let
the translate `g • m` span a line that is stable under the unipotent subgroup of the cocharacter `l`, and let `φ ≠ 0` be
a functional that is semi-invariant under the parabolic subgroup of `-l`. Then `φ` does not vanish at `g • m`, since the
big cell of `l` is dense. -/
theorem apply_basePointsRepresentation_ne_zero_of_cyclic_eq_top [Algebra.FiniteType k H] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] {φ : Module.Dual k M} (hφ₀ : φ ≠ 0)
    (hφ : ∀ p ∈ parabolic k l.oppositeCocharacter, ∃ c : k, ∀ v, φ (basePointsRepresentation M p v) = c * φ v)
    {m : M} (hm : Subcomodule.cyclic k H m = ⊤) {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ u ∈ unipotent k l, ∃ c : k, basePointsRepresentation M u (basePointsRepresentation M g m) =
      c • basePointsRepresentation M g m) :
    φ (basePointsRepresentation M g m) ≠ 0 := by
  have : IsReduced H := isReduced_of_smooth k H
  intro h₀
  -- Otherwise the matrix coefficient of `φ` at `g • m` vanishes on the big cell, so it is zero.
  have hcoeff : matrixCoefficient (C := H) φ (basePointsRepresentation M g m) = 0 := by
    by_contra hne
    obtain ⟨p, hp, u, hu, hpu⟩ := exists_mem_parabolic_mul_unipotent_apply_ne_zero l hne
    obtain ⟨c, hc⟩ := hφ p hp
    obtain ⟨d, hd⟩ := hg u hu
    exact hpu (by rw [apply_matrixCoefficient, map_mul, mul_apply_eq_comp, hc, hd, map_smul, h₀, smul_zero, mul_zero])
  -- So `φ` vanishes on all translates of `m`, which span `M`.
  refine hφ₀ (LinearMap.ext fun v ↦ ?_)
  have hv : v ∈ (Subcomodule.cyclic k H m).toSubmodule := by simp [hm]
  rw [Subcomodule.cyclic_toSubmodule_eq_span] at hv
  refine Submodule.span_le (p := LinearMap.ker φ) |>.mpr (Set.range_subset_iff.mpr fun h ↦ LinearMap.mem_ker.mpr ?_) hv
  have hh := apply_matrixCoefficient (h * g⁻¹) φ (basePointsRepresentation M g m)
  rwa [hcoeff, map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, eq_comm] at hh

end Functoriality
