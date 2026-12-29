/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Global
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import Functoriality.Weil.Character
import Functoriality.Weil.Topology
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.FieldTheory.KrullTopology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Group.OpenKerHom.Character

/-!
# The abelianized Weil group and its characters

Let `F` be a global function field. The abelianized Weil group is the quotient of the Weil group of `F` by the closure
of its commutator subgroup (`TopologicalAbelianization`). The continuous characters of the Weil group with values in
`ℂˣ` are the ones of the abelianized Weil group, by `TopologicalAbelianization.lift`.

* `exists_continuousMonoidHom_apply_ne_one`: a group with a basis of open subgroups at `1` has enough continuous
  characters with values in `ℂˣ`, namely for every closed subgroup that contains the commutators and every element
  outside this subgroup.
* `WeilGroup.abelianization_ext`: so the characters separate the points of the abelianized Weil group.
* `WeilGroup.degreeAbelianization k F`: the degree on the abelianized Weil group. It is a proper map
  (`WeilGroup.isProperMap_degreeAbelianization`).
* `WeilGroup.isOfFinOrder_iff_exists_apply_toGalois_eq`: the characters of finite order of the Weil group are the
  restrictions of the characters of the absolute Galois group.
* `WeilGroup.exists_isOfFinOrder_forall_apply_eq`: every character of the Weil group agrees with a character of finite
  order on the elements of degree zero.
-/

@[expose] public section

open TauCeti

namespace Functoriality

/-- **Characters separate the points**: let `N` be a closed subgroup of a group `G` with a basis of open subgroups at
`1`, and let `N` contain the commutators. Then for every `g ∉ N` there is a continuous character of `G` with values in
`ℂˣ` that is trivial on `N` but not at `g`. -/
theorem exists_continuousMonoidHom_apply_ne_one {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {N : Subgroup G} (hN : IsClosed (N : Set G)) (h : commutator G ≤ N) {g : G} (hg : g ∉ N) :
    ∃ χ : G →ₜ* ℂˣ, (∀ x ∈ N, χ x = 1) ∧ χ g ≠ 1 := by
  have := Subgroup.Normal.of_commutator_le G h
  let _ : CommGroup (G ⧸ N) := { mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 h).is_comm.comm }
  -- a character with values in `ℚ/ℤ`
  obtain ⟨χ, hχ, hle, hne⟩ := (QuotientGroup.mk' N).exists_isOpen_ker_apply_ne_one_of_notMem_ker g
    (by rwa [QuotientGroup.ker_mk']) (by rwa [QuotientGroup.ker_mk'])
  rw [QuotientGroup.ker_mk'] at hle
  -- the embedding of `ℚ/ℤ` in `ℂˣ`
  let e : Multiplicative (AddCircle (1 : ℚ)) →* ℂˣ := Circle.toUnits.comp expCircleToCircle.toMonoidHom
  have he (y) : e y = 1 ↔ y = 1 := by
    rw [← Units.val_eq_one, ← ofAdd_toAdd y, ofAdd_eq_one, ← expCircle_eq_one_iff, ← coe_expCircleToCircle]
    rfl
  have hker : (e.comp χ).ker = χ.ker := Subgroup.ext fun x ↦ he _
  exact ⟨⟨e.comp χ, (e.comp χ).continuous_of_isOpen_ker (hker ▸ hχ)⟩, fun x hx ↦ (he _).2 (hle hx), mt (he _).1 hne⟩

namespace WeilGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The continuous characters of the Weil group separate the points of the abelianized Weil group. -/
theorem abelianization_ext {x y : TopologicalAbelianization (WeilGroup k F)}
    (h : ∀ c : WeilGroup k F →ₜ* ℂˣ, TopologicalAbelianization.lift c x = TopologicalAbelianization.lift c y) :
    x = y := by
  by_contra hxy
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (x * y⁻¹)
  obtain ⟨c, -, hc⟩ := exists_continuousMonoidHom_apply_ne_one (g := w)
    (commutator (WeilGroup k F)).isClosed_topologicalClosure (Subgroup.le_topologicalClosure _)
    (by rwa [← QuotientGroup.eq_one_iff, hw, mul_inv_eq_one])
  rw [← TopologicalAbelianization.lift_mk c, hw, map_mul, map_inv, h, mul_inv_cancel] at hc
  exact hc rfl

variable (k F) in
/-- The **degree on the abelianized Weil group**. -/
noncomputable def degreeAbelianization : TopologicalAbelianization (WeilGroup k F) →ₜ* Multiplicative ℤ :=
  TopologicalAbelianization.lift ⟨degree k F, continuous_degree k F⟩

/-- The degree of the class of `w` is the degree of `w`. -/
@[simp]
theorem degreeAbelianization_mk (w : WeilGroup k F) :
    degreeAbelianization k F (w : TopologicalAbelianization (WeilGroup k F)) = degree k F w :=
  TopologicalAbelianization.lift_mk _ w

variable (k F) in
/-- The degree is a proper map on the abelianized Weil group, because it is one on the Weil group. -/
theorem isProperMap_degreeAbelianization : IsProperMap (degreeAbelianization k F) :=
  isProperMap_of_comp_of_surj QuotientGroup.continuous_mk (map_continuous (degreeAbelianization k F))
    ((funext degreeAbelianization_mk : degreeAbelianization k F ∘ _ = degree k F) ▸ isProperMap_degree k F)
    QuotientGroup.mk_surjective

/-- **Characters of finite order**: a continuous character of the Weil group has finite order exactly if it is the
restriction of a continuous character of the absolute Galois group. -/
theorem isOfFinOrder_iff_exists_apply_toGalois_eq {c : WeilGroup k F →ₜ* ℂˣ} :
    IsOfFinOrder c ↔ ∃ f : Field.absoluteGaloisGroup F →ₜ* ℂˣ, ∀ w, f (toGalois k F w) = c w := by
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    -- `c` is trivial at an element of degree `n`
    obtain ⟨w, hw⟩ := surjective_degree k F (.ofAdd 1)
    exact exists_apply_toGalois_eq_of_apply_eq_one (w₀ := w ^ n) (by simp [hw, ← ofAdd_nsmul, hn.ne'])
      ((map_pow c w n).trans ((pow_apply c n w).symm.trans (DFunLike.congr_fun h w)))
  · rintro ⟨f, hf⟩
    -- the kernel of `f` is an open subgroup of a compact group
    have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
    have h := (f : Field.absoluteGaloisGroup F →* ℂˣ).isOfFinOrder_of_isOpen_ker
      (f.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ))
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ContinuousMonoidHom.ext fun w ↦ ?_⟩
    rw [pow_apply, ← hf]
    exact DFunLike.congr_fun h _

/-- Every continuous character of the Weil group agrees on the elements of degree zero with a character of finite
order. -/
theorem exists_isOfFinOrder_forall_apply_eq (c : WeilGroup k F →ₜ* ℂˣ) :
    ∃ c' : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c' ∧ ∀ w, degree k F w = 1 → c' w = c w := by
  -- up to a power of the degree, `c` is a character `f` of the Galois group
  obtain ⟨z, f, hf⟩ := exists_eq_zpow_degree_mul c
  refine ⟨f.comp ⟨toGalois k F, continuous_toGalois k F⟩,
    isOfFinOrder_iff_exists_apply_toGalois_eq.2 ⟨f, fun _ ↦ rfl⟩, fun w hw ↦ ?_⟩
  rw [hf, hw, toAdd_one, zpow_zero, one_mul]
  rfl

end WeilGroup

end Functoriality
