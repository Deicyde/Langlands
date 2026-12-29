/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Idele.CentralLattice
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# The topology of the group of ideles

Let `F` be a global function field. This file has the facts about the topology of the ideles of `F` that class field
theory needs.

* `Idele.box S E`, for a finite set `S` of places: the ideles whose components at the places `v ∈ S` lie in a given
  subgroup `E v` of `F_vˣ`, and whose components at the other places are units of the ring of integers. It is open if
  the groups `E v` are open (`Idele.isOpen_box`).
* `Idele.unitIdeles k F`: the ideles whose components are units of the ring of integers at all places. This is the
  group `box S E` for the empty set `S` (`Idele.box_empty`). It is compact and open (`Idele.isCompact_unitIdeles`,
  `Idele.isOpen_unitIdeles`).
* `Idele.continuous_degree`: the degree of ideles is continuous.
* `Idele.eventually_forall_ofLocal_mem`: an open subgroup contains the units of the ring of integers of `F_v` for almost
  all `v`. So a continuous character of the ideles is trivial on them, that is, unramified, at almost all places
  (`Idele.eventually_forall_apply_ofLocal_eq_one`).
* `Idele.isClosed_range_rational`: the group `Fˣ` is closed in the ideles. Its elements in `unitIdeles k F` are the
  constants (`Idele.rational_mem_unitIdeles_iff`), so there are only finitely many of them.
* `Idele.exists_isCompact_forall_exists_mul_rational`: the ideles of a given degree lie in the product of `Fˣ` and a
  compact set, because there are only finitely many divisor classes of this degree.
* `Idele.finiteIndex_of_isOpen`: for the same reason, an open subgroup that contains `Fˣ` and an idele whose degree is
  not zero has finite index.
* `IdeleClass k F`: the quotient `𝔸ˣ/Fˣ` of the group `𝔸ˣ` of ideles, that is, the group of idele classes of `F`.
-/

@[expose] public section

open TauCeti Filter

namespace Functoriality.Idele

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The group of ideles is commutative. The instance for the units of a commutative monoid gives the same, but the
search for the multiplication of the adeles takes so long that it often fails. With this instance, Lean also knows at
once that all subgroups of the ideles are normal. -/
noncomputable instance : CommGroup (Idele k F) := @Units.instCommGroupUnits (Adele k F) CommRing.toCommMonoid

variable [IsGlobalFunctionField k F]

/-- The order at `v` of an element of `Fˣ` as an idele. -/
theorem ord_toLocal_rational (v : Place k F) (a : Fˣ) :
    v.completionPlace.ord (toLocal v (rational k a) : v.Completion) = v.ord (a : F) := by
  simp [toLocal_rational, v.algebraMap_completion]

/-! ### Boxes and unit ideles -/

/-- The ideles whose components at the places `v ∈ S` lie in `E v` and whose components at the other places are units of
the ring of integers. -/
def box (S : Finset (Place k F)) (E : ∀ v : Place k F, Subgroup v.Completionˣ) : Subgroup (Idele k F) where
  carrier := {x | (∀ v ∈ S, toLocal v x ∈ E v) ∧ ∀ v ∉ S, v.completionPlace.ord (toLocal v x : v.Completion) = 0}
  one_mem' := ⟨fun v _ ↦ map_one (toLocal v) ▸ one_mem _, fun v _ ↦ map_one (toLocal v) ▸ v.completionPlace.ord_one⟩
  mul_mem' hx hy := ⟨fun v hv ↦ map_mul (toLocal v) _ _ ▸ mul_mem (hx.1 v hv) (hy.1 v hv),
    fun v hv ↦ map_mul (toLocal v) _ _ ▸ Place.ord_mul_eq_zero (hx.2 v hv) (hy.2 v hv)⟩
  inv_mem' hx := ⟨fun v hv ↦ map_inv (toLocal v) _ ▸ inv_mem (hx.1 v hv),
    fun v hv ↦ map_inv (toLocal v) _ ▸ Place.ord_inv_eq_zero (hx.2 v hv)⟩

/-- The ideles in `box S E`, by their components. -/
theorem mem_box_iff {S : Finset (Place k F)} {E : ∀ v : Place k F, Subgroup v.Completionˣ} {x : Idele k F} :
    x ∈ box S E ↔
      (∀ v ∈ S, toLocal v x ∈ E v) ∧ ∀ v ∉ S, v.completionPlace.ord (toLocal v x : v.Completion) = 0 := Iff.rfl

/-- Let `N` be a closed subgroup of the ideles that contains, for every `v ∈ S`, the elements of `E v`, and for every
other place the units of the ring of integers. Then `N` contains `box S E`. -/
theorem box_le {S : Finset (Place k F)} {E : ∀ v : Place k F, Subgroup v.Completionˣ} {N : Subgroup (Idele k F)}
    (hN : IsClosed (N : Set (Idele k F))) (h₁ : ∀ v ∈ S, ∀ x ∈ E v, ofLocal v x ∈ N)
    (h₂ : ∀ v ∉ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → ofLocal v x ∈ N) :
    box S E ≤ N := fun x hx ↦ mem_of_forall_ofLocal_toLocal_mem hN fun v ↦ by
  by_cases hv : v ∈ S
  · exact h₁ v hv _ (hx.1 v hv)
  · exact h₂ v hv _ (hx.2 v hv)

variable (k F) in
/-- The **unit ideles**: the ideles whose components are units of the rings of integers at all places. -/
noncomputable def unitIdeles : Subgroup (Idele k F) :=
  (IdeleGroup.unitIdeles k F).comap (equivIdeleGroup k F).toMulEquiv.toMonoidHom

/-- An idele is a unit idele exactly if all its components have the order zero. -/
theorem mem_unitIdeles_iff {x : Idele k F} :
    x ∈ unitIdeles k F ↔ ∀ v : Place k F, v.completionPlace.ord (toLocal v x : v.Completion) = 0 :=
  IdeleGroup.mem_unitIdeles_iff_ord_eq_zero.trans <| forall_congr' fun v ↦ by rw [← equivIdeleGroup_apply]; rfl

/-- If `S` is empty, then `box S E` is the group of unit ideles. -/
@[simp]
theorem box_empty (E : ∀ v : Place k F, Subgroup v.Completionˣ) : box ∅ E = unitIdeles k F := by
  ext x
  simp [mem_box_iff, mem_unitIdeles_iff]

/-- The units of the ring of integers of `F_v` are the first step of the filtration of `F_vˣ`. -/
private theorem unitGroup_eq_unitFiltration (v : Place k F) :
    v.completionPlace.integers.unitGroup = unitFiltration v.Completion 0 := by
  ext x
  rw [← ker_normalizedValuation, MonoidHom.mem_ker, Place.normalizedValuation_completion, ofAdd_eq_one,
    ← Place.mem_unitGroup_iff_ord_eq_zero]

open Classical in
/-- The ideles in `box S E`, as a box in the restricted product of the groups `F_vˣ`. -/
private theorem coe_box (S : Finset (Place k F)) (E : ∀ v : Place k F, Subgroup v.Completionˣ) :
    (box S E : Set (Idele k F)) = (equivIdeleGroup k F).toHomeomorph ⁻¹' RestrictedProduct.box
      fun v : Place k F ↦ ((if v ∈ S then E v else v.completionPlace.integers.unitGroup : Subgroup v.Completionˣ) :
        Set v.Completionˣ) := by
  ext x
  refine mem_box_iff.trans (.trans ?_ RestrictedProduct.mem_box.symm)
  rw [← forall_and]
  refine forall_congr' fun v ↦ ?_
  change _ ↔ equivIdeleGroup k F x v ∈ (_ : Subgroup _)
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, false_imp_iff, not_false_eq_true, true_imp_iff, true_and, ite_false, equivIdeleGroup_apply,
      Place.mem_unitGroup_iff_ord_eq_zero]

/-- If the groups `E v` are open, then `box S E` is open. -/
theorem isOpen_box {S : Finset (Place k F)} {E : ∀ v : Place k F, Subgroup v.Completionˣ}
    (hE : ∀ v ∈ S, IsOpen (E v : Set v.Completionˣ)) : IsOpen (box S E : Set (Idele k F)) := by
  classical
  rw [coe_box, Homeomorph.isOpen_preimage]
  refine RestrictedProduct.isOpen_box (fun v ↦ ?_) ?_
  · split_ifs with hv
    exacts [hE v hv, unitGroup_eq_unitFiltration v ▸ isOpen_unitFiltration 0]
  · filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [ite_eq_right (Finset.mem_coe.not.1 hv)]

variable (k F) in
/-- The group of unit ideles is open. -/
theorem isOpen_unitIdeles : IsOpen (unitIdeles k F : Set (Idele k F)) :=
  box_empty (k := k) (F := F) (fun _ ↦ ⊤) ▸ isOpen_box (by simp)

variable (k F) in
/-- The group of unit ideles is compact. -/
theorem isCompact_unitIdeles : IsCompact (unitIdeles k F : Set (Idele k F)) := by
  rw [← box_empty fun _ ↦ ⊤, coe_box, Homeomorph.isCompact_preimage]
  simp only [Finset.notMem_empty, ite_false]
  exact RestrictedProduct.isCompact_box (fun v ↦ unitGroup_eq_unitFiltration v ▸ isCompact_unitFiltration 0)
    (.of_forall fun v ↦ subset_rfl)

/-- The degree is continuous, because it is trivial on the open group of unit ideles. -/
theorem continuous_degree : Continuous (degree : Idele k F →* Multiplicative ℤ) :=
  degree.continuous_of_isOpen_ker <| Subgroup.isOpen_mono (fun x hx ↦ (Multiplicative.toAdd.injective
    ((degree_eq_finsum x).trans (by simp [mem_unitIdeles_iff.1 hx])) : degree x = 1)) (isOpen_unitIdeles k F)

/-! ### Characters of the ideles -/

omit [IsGlobalFunctionField k F] in
/-- An open subgroup of the ideles contains the units of the ring of integers of `F_v` for almost all places `v`. -/
theorem eventually_forall_ofLocal_mem {N : Subgroup (Idele k F)} (hN : IsOpen (N : Set (Idele k F))) :
    ∀ᶠ v : Place k F in cofinite,
      ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → ofLocal v x ∈ N := by
  classical
  let e := equivIdeleGroup k F
  filter_upwards [Subgroup.eventually_le_comap_mulSingle (N.comap e.symm.toMulEquiv.toMonoidHom)
    (hN.preimage e.symm.continuous)] with v hv x hx
  exact hv ((v.completionPlace.mem_unitGroup_iff_ord_eq_zero x).2 hx)

/-- A continuous character of the ideles is unramified at almost all places: it is trivial on the units of the ring of
integers there. -/
theorem eventually_forall_apply_ofLocal_eq_one (χ : Idele k F →ₜ* ℂˣ) : ∀ᶠ v : Place k F in cofinite,
    ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → χ (ofLocal v x) = 1 :=
  -- the kernel is open, because `ℂˣ` has no small subgroups
  eventually_forall_ofLocal_mem (N := χ.ker) (χ.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ))

/-- A continuous character of the ideles is trivial on the group that is generated by `Fˣ` and `box S E`, if it is
trivial on `Fˣ`, on `E v` for `v ∈ S`, and on the units of the ring of integers at the other places. -/
theorem rational_sup_box_le_ker {χ : Idele k F →ₜ* ℂˣ} {S : Finset (Place k F)}
    {E : ∀ v : Place k F, Subgroup v.Completionˣ} (hχ : ∀ a : Fˣ, χ (rational k a) = 1)
    (h₁ : ∀ v ∈ S, ∀ x ∈ E v, χ (ofLocal v x) = 1)
    (h₂ : ∀ v ∉ S, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → χ (ofLocal v x) = 1) :
    (rational k : Fˣ →* Idele k F).range ⊔ box S E ≤ χ.ker := by
  refine sup_le ?_ (box_le χ.isClosed_ker h₁ h₂)
  rintro _ ⟨a, rfl⟩
  exact hχ a

/-! ### The group `Fˣ` in the ideles -/

/-- An element of `Fˣ` is a unit idele exactly if it is a constant. -/
theorem rational_mem_unitIdeles_iff {a : Fˣ} :
    rational k a ∈ unitIdeles k F ↔ ∃ b : kˣ, Units.map (algebraMap k F : k →* F) b = a := by
  have h : rational k a ∈ unitIdeles k F ↔ ∃ b : k, algebraMap k F b = a := by
    rw [← Divisor.principal_eq_zero_iff (IsGlobalFunctionField.isFunctionField k F)
      (IsGlobalFunctionField.isIntegrallyClosedIn k F), ← IdeleGroup.divisor_unitEmbedding,
      IdeleGroup.divisor_eq_zero_iff, ← equivIdeleGroup_rational]
    rfl
  refine h.trans ⟨?_, fun ⟨b, hb⟩ ↦ ⟨b, congrArg Units.val hb⟩⟩
  rintro ⟨b, hb⟩
  exact ⟨.mk0 b fun h₀ ↦ a.ne_zero (by rw [← hb, h₀, map_zero]), Units.ext hb⟩

variable (k F) in
/-- The group `Fˣ` is closed in the ideles, because it contains only finitely many unit ideles. -/
theorem isClosed_range_rational : IsClosed ((rational k : Fˣ →* Idele k F).range : Set (Idele k F)) := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hfin : (((rational k : Fˣ →* Idele k F).range : Set (Idele k F)) ∩ unitIdeles k F).Finite := by
    refine ((Set.finite_range (Units.map (algebraMap k F : k →* F))).image (rational k)).subset ?_
    rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, rational_mem_unitIdeles_iff.1 ha, rfl⟩
  exact Subgroup.isClosed_of_isLocallyClosedAt _ (one_mem _)
    ⟨_, (isOpen_unitIdeles k F).mem_nhds (one_mem _), _, hfin.isClosed,
      by rw [Set.inter_left_comm, Set.inter_self, Set.inter_comm]⟩

/-- **Compactness of the set of idele classes of a given degree**: up to `Fˣ`, all ideles of the degree `n` lie in one
compact set, because there are only finitely many divisor classes of this degree. -/
theorem exists_isCompact_forall_exists_mul_rational (n : Multiplicative ℤ) :
    ∃ K : Set (Idele k F), IsCompact K ∧ ∀ x, degree x = n → ∃ y ∈ K, ∃ a : Fˣ, y * rational k a = x := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hF := IsGlobalFunctionField.isFunctionField k F
  let e := equivIdeleGroup k F
  -- representatives `r c` of the divisor classes
  let cl (y : IdeleGroup k F) : (Place.orderSystem hF).ClassGroup :=
    (Place.orderSystem hF).divisorClass (IdeleGroup.divisor y)
  have hcl : Function.Surjective cl :=
    (Place.orderSystem hF).divisorClass_surjective.comp IdeleGroup.divisor_surjective
  choose r hr using hcl.comp e.surjective
  have hS := Divisor.finite_preimage_degreeClass_singleton hF (Divisor.finite_ker_degreeClass hF) n.toAdd
  refine ⟨⋃ c ∈ Divisor.degreeClass hF ⁻¹' {n.toAdd}, (r c * ·) '' unitIdeles k F, hS.isCompact_biUnion fun c _ ↦
    (isCompact_unitIdeles k F).image (continuous_const_mul _), fun x hx ↦ ?_⟩
  -- the quotient of `x` and the representative of its class is the product of a unit idele and an element of `Fˣ`
  have hc : cl (e ((r (cl (e x)))⁻¹ * x)) = 0 := by
    have h := hr (cl (e x))
    simp only [Function.comp_apply, cl] at h ⊢
    rw [map_mul, map_inv, IdeleGroup.divisor_mul, IdeleGroup.divisor_inv, map_add, map_neg, h, neg_add_cancel]
  obtain ⟨u, hu, a, h⟩ :=
    (IdeleGroup.exists_principal_eq_divisor_iff hF).1 ((Divisor.divisorClass_eq_zero_iff hF).1 hc)
  have h₁ : Divisor.degreeClass hF (cl (e x)) = n.toAdd := by
    rw [← hx]
    simp [degree, e, cl]
  have h₂ : e (e.symm u) ∈ IdeleGroup.unitIdeles k F := by rwa [e.apply_symm_apply]
  have h₃ : e.symm u * rational k a = (r (cl (e x)))⁻¹ * x :=
    e.injective (by rw [map_mul, e.apply_symm_apply, equivIdeleGroup_rational, h])
  exact ⟨_, Set.mem_biUnion h₁ ⟨e.symm u, h₂, rfl⟩, a, by rw [mul_assoc, h₃, mul_inv_cancel_left]⟩

/-- An open subgroup of the ideles that contains `Fˣ` and an idele whose degree is not zero has finite index, because
the group of unit ideles is compact and the number of divisor classes of degree zero is finite. -/
theorem finiteIndex_of_isOpen {U : Subgroup (Idele k F)} (hU : IsOpen (U : Set (Idele k F)))
    (h : ∀ a : Fˣ, rational k a ∈ U) {x : Idele k F} (hx : x ∈ U) (hdeg : degree x ≠ 1) : U.FiniteIndex := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  have : Finite k := IsGlobalFunctionField.finite F
  let e := equivIdeleGroup k F
  let π := QuotientGroup.mk' (IdeleGroup.unitEmbedding hF).range
  let V : Subgroup (IdeleGroup k F) := U.comap e.symm.toMulEquiv.toMonoidHom
  have hmem (y : Idele k F) : e y ∈ V ↔ y ∈ U := by simp [V]
  have hV : V.relIndex (IdeleGroup.unitIdeles k F) ≠ 0 := by
    rw [Subgroup.relIndex_comap]
    exact Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU
      ((Subgroup.map_equiv_eq_comap_symm e.symm.toMulEquiv _).symm ▸ isCompact_unitIdeles k F)
  -- the class of `x` generates a lattice in the group of idele classes
  have hx' : IdeleGroup.degreeClass hF (π (e x)) ≠ 1 := (IdeleGroup.degreeClass_mk hF _).trans_ne hdeg
  have := ((IdeleClassGroup.isCentralLattice_zpowers_iff hF).2 hx').finiteIndex_map_sup
    (Divisor.finite_ker_degreeClass hF) hV
  rw [sup_eq_left.2 (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem _ ((hmem x).2 hx)))] at this
  have hπ : π.ker ≤ V := by
    rw [QuotientGroup.ker_mk']
    rintro _ ⟨a, rfl⟩
    exact equivIdeleGroup_rational (k := k) a ▸ (hmem _).2 (h a)
  refine ⟨?_⟩
  rw [← Subgroup.index_comap_of_surjective U (f := e.symm.toMulEquiv.toMonoidHom) e.symm.surjective]
  exact (Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) hπ).symm.trans_ne this.index_ne_zero

end Functoriality.Idele

namespace Functoriality

/-- The group `𝔸ˣ/Fˣ` of **idele classes** of `F`, with the quotient topology. TauCeti has the same quotient for its own
group of ideles as `IdeleClassGroup`. The two groups of ideles are isomorphic by `Idele.equivIdeleGroup`. -/
abbrev IdeleClass (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] : Type :=
  Idele k F ⧸ (Idele.rational k : Fˣ →* Idele k F).range

end Functoriality
