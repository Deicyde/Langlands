/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import Functoriality.Group.RootSpaces.Levi.Points
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosureOrder
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Closed orbits of the centralizer of a cocharacter

Let `G` be a smooth affine group over an algebraically closed field `k`, let `l` be a cocharacter of `G`, and let `Z(l)`
be its centralizer. Let `m` be a weight vector for `l` in a finite-dimensional representation `M` of `G`. If the orbit
of the line `[m]` under `G` is closed in the projective space of lines in `M`, then its orbit under `Z(l)` is closed as
well (`isClosed_range_projectiveOrbitMap_leviDefiningHopfIdeal`).

This holds in every characteristic, and `G` does not have to be reductive. For a Borel subgroup `B` of a reductive group
`G` there is a line with stabilizer `B` and a closed orbit. If `l` is a cocharacter of a torus in `B`, then the theorem
gives a closed orbit of `Z(l)`, on which the connected solvable subgroups of `Z(l)` have fixed points. This is how
`Functoriality.Group.RootSpaces.Levi.Reductive` uses it.

## The proof

Let `[w]` be a line in the closure of the orbit of `[m]` under `Z(l)`.

* The translates of `m` under `Z(l)` have the same weight `n` as `m`. So `w` has weight `n` too.
* The line `[w]` lies in the closed orbit of `[m]` under `G`. So this is also the orbit of `[w]`.
* The big cell `U(-l) × Z(l) × U(l) → G` is an open immersion, and the map from `G` to an orbit is open. So `[w]` has an
  open neighbourhood in the orbit that consists of lines `[a z b • w]`, with `a`, `z`, `b` in the three factors
  (`exists_isOpen_forall_exists_span_eq`). This neighbourhood contains a line `[z₀ • m]` with `z₀` in `Z(l)`.
* Let `[a z b • w] = [z₀ • m]`. Multiply by `a⁻¹` and compare the components of weight `n`. The result is
  `[z • w] = [z₀ • m]` (`span_basePointsRepresentation_eq_of_mul_mul`). So `[w]` lies in the orbit of `[m]` under
  `Z(l)`.

## Main results

* `isClosed_range_projectiveOrbitMap_leviDefiningHopfIdeal`: the theorem above.
* `exists_span_basePointsRepresentation_eq_of_mem_closure_corestrict`: if the orbit of `[m]` under `G` is closed and
  `L → G` is a homomorphism, then the lines in the closure of the orbit of `[m]` under `L` are translates of `[m]` under
  `G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13, for the subgroups of a cocharacter and the big cell.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Comodule TopologicalSpace WithConv
open scoped TensorProduct

namespace Functoriality

universe u

variable {k M : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [AddCommGroup M] [Module k M] [Comodule k H M]

section Weight

/-- A rational point of the parabolic subgroup of a cocharacter `l` moves a vector `v` of weight `n` to a vector whose
component of weight `n` is the translate of `v` by the limit of the point. -/
private theorem cocharacterWeightProj_basePointsRepresentation {l : H →ₐc[k] LaurentPolynomial k}
    (g : parabolic k l) {n : ℤ} {v : M} (hv : v ∈ l.cocharacterWeightSpace M n) :
    l.cocharacterWeightProj M n (basePointsRepresentation M (g : WithConv (H →ₐ[k] k)) v) =
      basePointsRepresentation M (limit k l g) v := by
  have he (a : WithConv (H →ₐ[k] k)) :
      endOfPoint M a.ofConv (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] basePointsRepresentation M a v := by
    rw [basePointsRepresentation_apply]
    exact ((TensorProduct.lid k M).symm_apply_apply _).symm
  have h := l.baseChange_cocharacterWeightProj_endOfPoint g
    (Submodule.tmul_mem_baseChange_of_mem (1 : k) (l.cocharacterWeightSpace_le_weightFiltration M le_rfl hv))
  rw [he, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, l.cocharacterWeightProj_of_mem hv, he] at h
  simpa using congrArg (TensorProduct.lid k M) h

/-- The projections onto the weight spaces of the opposite cocharacter. -/
private theorem cocharacterWeightProj_oppositeCocharacter (l : H →ₐc[k] LaurentPolynomial k) (n : ℤ) (v : M) :
    l.oppositeCocharacter.cocharacterWeightProj M (-n) v = l.cocharacterWeightProj M n v := by
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace M i := by simp
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, hv, hw]
  | mem i v hv =>
    have hv' : v ∈ l.oppositeCocharacter.cocharacterWeightSpace M (-i) := by
      rwa [BialgHom.cocharacterWeightSpace_oppositeCocharacter, neg_neg]
    by_cases h : n = i
    · rw [h, BialgHom.cocharacterWeightProj_of_mem _ hv', l.cocharacterWeightProj_of_mem hv]
    · rw [BialgHom.cocharacterWeightProj_of_mem_of_ne _ (neg_injective.ne h) hv',
        l.cocharacterWeightProj_of_mem_of_ne h hv]

/-- Let `w` and `v` have weight `n` for the cocharacter `l`. If `a z b • w` spans the line of `v` with `z` in the
centralizer of `l` and `a`, `b` in the unipotent subgroups of `-l` and `l`, then `z • w` spans it as well. -/
private theorem span_basePointsRepresentation_eq_of_mul_mul {l : H →ₐc[k] LaurentPolynomial k} {n : ℤ} {v w : M}
    (hv : v ∈ l.cocharacterWeightSpace M n) (hw : w ∈ l.cocharacterWeightSpace M n)
    {a z b : WithConv (H →ₐ[k] k)} (ha : a ∈ unipotent k l.oppositeCocharacter) (hz : z ∈ levi k l)
    (hb : b ∈ unipotent k l) (h : k ∙ basePointsRepresentation M (a * z * b) w = k ∙ v) :
    k ∙ basePointsRepresentation M z w = k ∙ v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨hbp, hb₁⟩ := mem_unipotent_iff.mp hb
  obtain ⟨hap, ha₁⟩ := mem_unipotent_iff.mp (inv_mem ha)
  have h' : basePointsRepresentation M (z * b) w = c • basePointsRepresentation M a⁻¹ v := by
    rw [← map_smul, hc, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel_left]
  have hl := cocharacterWeightProj_basePointsRepresentation (⟨z, levi_le_parabolic hz⟩ * ⟨b, hbp⟩ : parabolic k l) hw
  have hr := cocharacterWeightProj_basePointsRepresentation (l := l.oppositeCocharacter) ⟨a⁻¹, hap⟩ (n := -n) (v := v)
    (by rwa [BialgHom.cocharacterWeightSpace_oppositeCocharacter, neg_neg])
  rw [map_mul, hb₁, mul_one, limit_of_mem_levi hz] at hl
  rw [ha₁, map_one, one_apply_eq_self, cocharacterWeightProj_oppositeCocharacter] at hr
  have hz' : basePointsRepresentation M z w = c • v := by
    rw [← hl, ← hr, ← map_smul]
    exact congrArg _ h'
  rcases eq_or_ne c 0 with rfl | hc₀
  · have hw₀ : w = 0 := by
      rw [zero_smul] at hz'
      simpa using congrArg (basePointsRepresentation M z⁻¹) hz'
    rw [← h, hw₀, map_zero, map_zero]
  · rw [hz', Submodule.span_singleton_smul_eq hc₀.isUnit]

end Weight

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Finite k M]

/-- The orbit map of a line is open onto the orbit. -/
private theorem exists_isOpen_image_projectiveOrbitMap_eq [IsReduced H] (m : M) (hm : Module.IsUnimodular k m)
    {U : Set (Spec (.of H))} (hU : IsOpen U) :
    ∃ V : Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))), IsOpen V ∧
      projectiveOrbitMap (H := H) m hm '' U = V ∩ Set.range (projectiveOrbitMap (H := H) m hm) := by
  have : LocallyOfFinitePresentation (toProjectiveOrbit (H := H) m hm) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨V, hV, hVU⟩ := (projectiveOrbitι (H := H) m hm).isEmbedding.isOpen_iff.mp
    ((toProjectiveOrbit (H := H) m hm).isOpenMap _ hU)
  refine ⟨V, hV, ?_⟩
  have hcomp : (projectiveOrbitMap (H := H) m hm : _ → _) =
      projectiveOrbitι (H := H) m hm ∘ toProjectiveOrbit (H := H) m hm := by
    rw [← toProjectiveOrbit_projectiveOrbitι]
    rfl
  rw [← range_projectiveOrbitι, hcomp, Set.image_comp, ← hVU, Set.image_preimage_eq_inter_range]

/-- A closed point in the image under the orbit map of a scheme of finite type over `G` comes from a rational point of
this scheme. -/
private theorem exists_projectiveOrbitMap_kernelPoint_comp_eq {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (f : H →ₐ[k] A) (m : M) (hm : Module.IsUnimodular k m)
    {x : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))} (hx : x ∈ closedPoints _)
    (hx' : x ∈ projectiveOrbitMap (H := H) m hm '' Set.range (Spec.map (CommRingCat.ofHom f.toRingHom))) :
    ∃ p : A →ₐ[k] k, projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (p.comp f)) = x := by
  let φ := Spec.map (CommRingCat.ofHom f.toRingHom)
  have : LocallyOfFiniteType φ := HasRingHomProperty.Spec_iff.mpr
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap k H) (by
      have h : f.toRingHom.comp (algebraMap k H) = algebraMap k A := f.comp_algebraMap
      simpa only [CommRingCat.hom_ofHom, h] using RingHom.finiteType_algebraMap.mpr inferInstance))
  have hx₂ : x ∈ Set.range (φ ≫ projectiveOrbitMap (H := H) m hm) ∩ closedPoints _ := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx'
    exact ⟨⟨y, hy⟩, hx⟩
  rw [← Scheme.Hom.image_closedPoints_eq_range_inter_closedPoints,
    ← range_kernelPoint_eq_closedPoints (k := k) (A := A)] at hx₂
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hx₂
  refine ⟨p, ?_⟩
  rw [← hp, ← AlgHom.comap_kernelPoint]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- For a representation restricted along `q`, the orbit map at a rational point is the original orbit map at the image
of the point. -/
private theorem projectiveOrbitMap_corestrict_kernelPoint {L : CommHopfAlgCat.{u} k} (q : H →ₐc[k] L) (m : M)
    (hm : Module.IsUnimodular k m) (z : WithConv (L →ₐ[k] k)) :
    (letI : Comodule k L M := Corestrict q.toCoalgHom
     projectiveOrbitMap (H := L) m hm (AlgHom.kernelPoint z.ofConv)) =
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (BialgHom.mapDomain q z).ofConv) := by
  rw [BialgHom.projectiveOrbitMap_corestrict, BialgHom.mapDomain_apply]
  exact congrArg (projectiveOrbitMap (H := H) m hm) (AlgHom.comap_kernelPoint z.ofConv q.toAlgHom)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- For a representation restricted along `q`, the orbit map at the unit is the original orbit map at the unit. -/
private theorem projectiveOrbitMap_corestrict_counit {L : CommHopfAlgCat.{u} k} (q : H →ₐc[k] L) (m : M)
    (hm : Module.IsUnimodular k m) :
    (letI : Comodule k L M := Corestrict q.toCoalgHom
     projectiveOrbitMap (H := L) m hm (AlgHom.kernelPoint (Bialgebra.counitAlgHom k L))) =
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) := by
  have h := projectiveOrbitMap_corestrict_kernelPoint q m hm 1
  rw [map_one] at h
  exact h

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The orbit map of a translate at the unit is the orbit map at the translating point. -/
private theorem projectiveOrbitMap_basePointsRepresentation_counit (m : M) (hm : Module.IsUnimodular k m)
    (g : WithConv (H →ₐ[k] k)) (hgm : Module.IsUnimodular k (basePointsRepresentation M g m)) :
    projectiveOrbitMap (H := H) _ hgm (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) =
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) := by
  refine (projectiveOrbitMap_kernelPoint_eq_iff_span_eq _ hgm m hm 1 g).mpr ?_
  rw [map_one, one_apply_eq_self]

omit [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M] [IsAlgClosed k] in
/-- The big cell of a cocharacter, as an open subscheme `Spec A` that contains the unit and has only products of points
of the three factors as rational points. -/
private theorem exists_bigCell [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A) (c : H →ₐ[k] A),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom c.toRingHom)) ∧
      (∃ e : A →ₐ[k] k, e.comp c = Bialgebra.counitAlgHom k H) ∧
      ∀ p : A →ₐ[k] k, ∃ a ∈ unipotent k l.oppositeCocharacter, ∃ z ∈ levi k l, ∃ b ∈ unipotent k l,
        toConv (p.comp c) = a * z * b := by
  have hft (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
      [Algebra.FiniteType k B] : Algebra.FiniteType k (A ⊗[k] B) := .trans (S := A) inferInstance inferInstance
  have := hft (H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) (H ⧸ (leviDefiningHopfIdeal l).toIdeal)
  refine ⟨l.TripleBigCellRing, inferInstance, inferInstance, hft _ _, l.tripleBigCellCoordinateMap,
    l.isOpenImmersion_specMap_tripleBigCellCoordinateMap,
    ⟨_, l.counitAlgHom_comp_tripleBigCellCoordinateMap⟩, fun p ↦ ⟨_, ?_, _, ?_, _, ?_,
      l.toConv_comp_tripleBigCellCoordinateMap p⟩⟩
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of k k)]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _
  · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact toConv_comp_mkₐ_mem_quotientPointsSubgroup _ _

/-- Near `[w]`, the orbit of `[w]` consists of translates of `[w]` under the big cell of a cocharacter. -/
private theorem exists_isOpen_forall_exists_span_eq [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) (w : M)
    (hw : Module.IsUnimodular k w) :
    ∃ V : Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))), IsOpen V ∧
      projectiveOrbitMap (H := H) w hw (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈ V ∧
        ∀ (v : M) (hv : Module.IsUnimodular k v),
          projectiveOrbitMap (H := H) v hv (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
            V ∩ Set.range (projectiveOrbitMap (H := H) w hw) →
          ∃ a ∈ unipotent k l.oppositeCocharacter, ∃ z ∈ levi k l, ∃ b ∈ unipotent k l,
            k ∙ basePointsRepresentation M (a * z * b) w = k ∙ v := by
  have : IsReduced H := isReduced_of_smooth k H
  obtain ⟨A, _, _, _, c, _, ⟨e, he⟩, hc⟩ := exists_bigCell l
  obtain ⟨V, hV, hVc⟩ := exists_isOpen_image_projectiveOrbitMap_eq (H := H) w hw
    (Spec.map (CommRingCat.ofHom c.toRingHom)).isOpenEmbedding.isOpen_range
  refine ⟨V, hV, ?_, fun v hv hvV ↦ ?_⟩
  · refine (hVc.subset ⟨_, ⟨AlgHom.kernelPoint e, rfl⟩, ?_⟩).1
    rw [← he, ← AlgHom.comap_kernelPoint]
    rfl
  · obtain ⟨p, hp⟩ := exists_projectiveOrbitMap_kernelPoint_comp_eq c w hw
      (projectiveOrbitMap_kernelPoint_mem_closedPoints v hv _) (hVc.superset hvV)
    obtain ⟨a, ha, z, hz, b, hb, h⟩ := hc p
    refine ⟨a, ha, z, hz, b, hb, ?_⟩
    have h' := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq w hw v hv (toConv (p.comp c)) 1).mp hp
    rwa [map_one, one_apply_eq_self, h] at h'

/-- Over an algebraically closed field, let the orbit of the line `[m]` under `G` be closed, and let `L → G` be a
homomorphism. Then the lines in the closure of the orbit of `[m]` under `L` are translates of `[m]` under `G`. -/
theorem exists_span_basePointsRepresentation_eq_of_mem_closure_corestrict {L : CommHopfAlgCat.{u} k} (q : H →ₐc[k] L)
    {m : M} (hm : Module.IsUnimodular k m) (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)))
    {w : M} (hw : Module.IsUnimodular k w)
    (h : letI : Comodule k L M := Corestrict q.toCoalgHom
      projectiveOrbitMap (H := L) w hw (AlgHom.kernelPoint (Bialgebra.counitAlgHom k L)) ∈
        closure (Set.range (projectiveOrbitMap (H := L) m hm))) :
    ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ w := by
  let _ : Comodule k L M := Corestrict q.toCoalgHom
  have hrange : Set.range (projectiveOrbitMap (H := L) m hm) ⊆ Set.range (projectiveOrbitMap (H := H) m hm) := by
    rw [BialgHom.projectiveOrbitMap_corestrict]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  exact exists_span_basePointsRepresentation_eq_of_mem_range m hm w hw
    (projectiveOrbitMap_corestrict_counit q w hw ▸ closure_minimal hrange hclosed h)

/-- **Closed orbits of the centralizer of a cocharacter.** Let `l` be a cocharacter of a smooth affine group `G` over an
algebraically closed field and let `m` be a weight vector for `l` in a finite-dimensional representation of `G`. If the
orbit of the line of `m` under `G` is closed, then so is its orbit under the centralizer of `l`. -/
theorem isClosed_range_projectiveOrbitMap_leviDefiningHopfIdeal [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) {m : M} (hm : Module.IsUnimodular k m) {n : ℤ}
    (hmn : m ∈ l.cocharacterWeightSpace M n) (hclosed : IsClosed (Set.range (projectiveOrbitMap (H := H) m hm))) :
    letI : Comodule k (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) M :=
      Corestrict (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal l)).hom.toCoalgHom
    IsClosed (Set.range (projectiveOrbitMap (H := CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) m hm)) := by
  let L := CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)
  let q : H →ₐc[k] L := (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal l)).hom
  let _ : Comodule k L M := Corestrict q.toCoalgHom
  have hq (z : WithConv (L →ₐ[k] k)) : BialgHom.mapDomain q z ∈ levi k l := by
    rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of k k), BialgHom.mapDomain_apply]
    exact ⟨z, CommHopfAlgCat.quotientPointsHom_apply H (leviDefiningHopfIdeal l) (CommAlgCat.of k k) z⟩
  have hρ (z : WithConv (L →ₐ[k] k)) :
      basePointsRepresentation (H := L) M z = basePointsRepresentation (H := H) M (BialgHom.mapDomain q z) :=
    basePointsRepresentation_corestrict q z
  have hmz (z : WithConv (L →ₐ[k] k)) :
      basePointsRepresentation (H := H) M (BialgHom.mapDomain q z) m ∈ l.cocharacterWeightSpace M n := by
    rw [← limit_of_mem_levi (hq z), ← cocharacterWeightProj_basePointsRepresentation _ hmn]
    exact l.cocharacterWeightProj_mem _ _
  refine isClosed_range_projectiveOrbitMap_of_forall_mem_closure m hm fun w hw hcl ↦ ?_
  suffices h : ∃ z : WithConv (L →ₐ[k] k), k ∙ basePointsRepresentation (H := L) M z m = k ∙ w by
    obtain ⟨z, hz⟩ := h
    rw [range_projectiveOrbitMap_eq_of_span_basePointsRepresentation_eq hm hw hz]
  -- The line `[w]` consists of vectors of weight `n`, and it lies in the closed orbit of `[m]` under `G`.
  have hwn : w ∈ l.cocharacterWeightSpace M n := by
    by_contra hwn
    obtain ⟨φ, hφw, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwn inferInstance
    refine hφw ?_
    have h := (projectiveOrbitMap_mem_closure_range_iff (H := L) m hm w hw).mp hcl 1
      (SymmetricAlgebra.ι k (Module.Dual k M) φ) (SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ φ) fun z ↦ by
        rw [SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, hρ]
        exact (Submodule.mem_bot k).mp (hφ ▸ Submodule.mem_map_of_mem (hmz z))
    simpa using h
  obtain ⟨g, hg⟩ := exists_span_basePointsRepresentation_eq_of_mem_closure_corestrict q hm hclosed hw hcl
  have hO := range_projectiveOrbitMap_eq_of_span_basePointsRepresentation_eq hm hw hg
  -- Near `[w]`, the orbit consists of translates of `[w]` under the big cell. Such a neighbourhood contains the line of
  -- `z₀ • m` for a point `z₀` of the centralizer.
  obtain ⟨V, hV, hwV, hVw⟩ := exists_isOpen_forall_exists_span_eq l w hw
  obtain ⟨_, hxV, x, rfl⟩ := mem_closure_iff.mp hcl V hV (projectiveOrbitMap_corestrict_counit q w hw ▸ hwV)
  obtain ⟨z₀, hz₀⟩ := (denseRange_kernelPoint (k := k) (A := L)).exists_mem_open
    (hV.preimage (projectiveOrbitMap (H := L) m hm).continuous) ⟨x, hxV⟩
  replace hz₀ : projectiveOrbitMap (H := L) m hm (AlgHom.kernelPoint z₀) ∈ V := hz₀
  rw [projectiveOrbitMap_corestrict_kernelPoint q m hm (toConv z₀)] at hz₀
  have hz₀m := (isUnimodular_basePointsRepresentation_iff (BialgHom.mapDomain q (toConv z₀)) m).mpr hm
  -- So `z₀ • m` spans the line of `a z b • w` with `a z b` in the big cell. Compare the components of weight `n`.
  obtain ⟨a, ha, z, hz, b, hb, h⟩ := hVw _ hz₀m (by
    rw [projectiveOrbitMap_basePointsRepresentation_counit m hm]
    exact ⟨hz₀, hO ▸ Set.mem_range_self _⟩)
  have h' := span_basePointsRepresentation_eq_of_mul_mul (hmz _) hwn ha hz hb h
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of k k)] at hz
  obtain ⟨z₁, hz₁⟩ := hz
  replace hz₁ : BialgHom.mapDomain q z₁ = z := by
    rw [← hz₁, BialgHom.mapDomain_apply]
    exact (CommHopfAlgCat.quotientPointsHom_apply H (leviDefiningHopfIdeal l) (CommAlgCat.of k k) z₁).symm
  refine ⟨z₁⁻¹ * toConv z₀, ?_⟩
  have h'' := congrArg (Submodule.map (basePointsRepresentation (H := H) M z⁻¹)) h'
  rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton,
    Representation.inv_self_apply] at h''
  rw [hρ, map_mul, map_inv, hz₁, map_mul, mul_apply_eq_comp, h'']

end Functoriality
