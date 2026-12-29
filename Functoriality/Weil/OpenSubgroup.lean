/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.FiniteExtension
public import Functoriality.Weil.FiniteExtension
public import Functoriality.Weil.Unramified
import Functoriality.Weil.Density
import TauCeti.FieldTheory.Galois.Quotient

/-!
# Open subgroups of finite index in the Weil group

Let `F` be a global function field with the field of constants `k`. For a finite separable extension `F'` of `F` with
the field of constants `k'`, the Weil group of `F'` is an open subgroup of finite index in the Weil group of `F`
(`Functoriality/Weil/FiniteExtension.lean`). This file has the converse.

* `WeilGroup.exists_openSubgroup_comap_toGalois_eq`: an open subgroup of finite index in the Weil group is the preimage
  of an open subgroup of the absolute Galois group.
* `WeilGroup.exists_range_extend_eq`: an open subgroup of finite index in the Weil group of `F` is the image of the Weil
  group of a finite extension `E` of `F` in the separable closure of `F`. The field of constants of `E` is the algebraic
  closure of `k` in `E`, by the instance in `Functoriality/FunctionField/FiniteExtension.lean`.
* `WeilGroupOutside.exists_openSubgroup_comap_toGalois_le`: an open subgroup of finite index in the Weil group of an
  open curve contains the preimage of an open subgroup of the fundamental group of the curve.

*Proof of the first two statements.* Let `K` be such a subgroup. It contains the preimage of some open subgroup `V` of
the absolute Galois group. The image of the Weil group in the absolute Galois group is dense, so the closure `C` of the
image of `K` contains `V`. Hence `C` is open. If the image of an element `w` of the Weil group lies in `C`, then it is
congruent modulo `V` to the image of an element of `K`, so `w` lies in `K`. Hence `K` is the preimage of `C`, and `E` is
the fixed field of `C`.
-/

@[expose] public section

open TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### The Weil group of a function field -/

namespace WeilGroup

/-- An open subgroup `K` of finite index in the Weil group is the preimage of an open subgroup of the absolute Galois
group, namely of the closure of the image of `K`. -/
theorem exists_openSubgroup_comap_toGalois_eq {K : Subgroup (WeilGroup k F)} [K.FiniteIndex]
    (hK : IsOpen (K : Set (WeilGroup k F))) :
    ∃ U : OpenSubgroup (Field.absoluteGaloisGroup F), U.toSubgroup.comap (toGalois k F) = K := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_comap_toGalois_le hK
  let C : Subgroup (Field.absoluteGaloisGroup F) := (K.map (toGalois k F)).topologicalClosure
  -- the Weil group is dense, so `C` contains `V`
  have hVC : V.toSubgroup ≤ C := fun σ hσ ↦ by
    refine closure_mono ?_ ((denseRange_toGalois (k := k)).open_subset_closure_inter V.isOpen hσ)
    rintro _ ⟨hw, w, rfl⟩
    exact ⟨w, hV hw, rfl⟩
  refine ⟨⟨C, Subgroup.isOpen_mono hVC V.isOpen⟩, le_antisymm (fun w hw ↦ ?_) fun w hw ↦
    Subgroup.le_topologicalClosure _ ⟨w, hw, rfl⟩⟩
  -- the neighbourhood `toGalois w • V` of the point `toGalois w` of the closure contains the image of some `γ ∈ K`
  obtain ⟨_, hγ, γ, hγK, rfl⟩ := mem_closure_iff.1 hw _ (V.isOpen.leftCoset (toGalois k F w))
    ⟨1, one_mem V, mul_one _⟩
  have : w⁻¹ * γ ∈ K := hV (by simpa [Set.mem_smul_set_iff_inv_smul_mem] using hγ)
  simpa using mul_mem hγK (inv_mem this)

/-- **Open subgroups of finite index are Weil groups of finite extensions**: every open subgroup `K` of finite index in
the Weil group of `F` is the image of the Weil group of a finite extension `E` of `F` in the separable closure. -/
theorem exists_range_extend_eq {K : Subgroup (WeilGroup k F)} [K.FiniteIndex]
    (hK : IsOpen (K : Set (WeilGroup k F))) :
    ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E),
      (extend k (algebraicClosure k E) E.val).toMonoidHom.range = K := by
  obtain ⟨U, rfl⟩ := exists_openSubgroup_comap_toGalois_eq hK
  let e := absoluteGaloisGroupRestrictEquiv F
  let U' : OpenSubgroup (AbsoluteGaloisGroup F) := U.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous
  let E : IntermediateField F (SeparableClosure F) := IntermediateField.fixedField U'.toSubgroup
  have : FiniteDimensional F E := finiteDimensional_fixedField_toSubgroup U'
  refine ⟨E, this, ?_⟩
  rw [range_extend]
  congr 1
  ext σ
  rw [mem_range_absoluteGaloisGroupExtend_iff, ← OpenSubgroup.mem_toSubgroup, galoisSubgroup_toSubgroup,
    IntermediateField.fieldRange_val, ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := U') rfl]
  exact iff_of_eq (congrArg (· ∈ U) (e.symm_apply_apply σ))

end WeilGroup

/-! ### The Weil group of an open curve -/

namespace WeilGroupOutside

variable {S : Set (Place k F)}

/-- An element of the absolute Galois group whose restriction to `F_S` comes from an element `w` of the Weil group of an
open curve comes from an element of the Weil group of `F` over `w`. -/
private theorem exists_restrictOutside_eq {w : WeilGroupOutside S} {σ : Field.absoluteGaloisGroup F}
    (h : galoisRestrictOutside S σ = toGalois S w) :
    ∃ w' : WeilGroup k F, WeilGroup.restrictOutside S w' = w ∧ WeilGroup.toGalois k F w' = σ := by
  have h' : constantAction k F σ = constantFrobenius k F ^ (degree S w).toAdd := by
    rw [← constantActionOutside_galoisRestrictOutside_eq_zpow_iff (S := S), h]
    exact w.constantActionOutside_toGalois
  exact ⟨⟨(σ, degree S w), h'⟩, WeilGroupOutside.ext h rfl, rfl⟩

/-- An open subgroup `K` of finite index in the Weil group of an open curve contains the preimage of an open subgroup of
the fundamental group. -/
theorem exists_openSubgroup_comap_toGalois_le {K : Subgroup (WeilGroupOutside S)} [K.FiniteIndex]
    (hK : IsOpen (K : Set (WeilGroupOutside S))) :
    ∃ V : OpenSubgroup (GaloisGroupOutside S), V.toSubgroup.comap (toGalois S) ≤ K := by
  -- the Weil group of `F` has this property, and the restriction from the absolute Galois group to `F_S` is open
  obtain ⟨V, hV⟩ := WeilGroup.exists_openSubgroup_comap_toGalois_le
    (K := K.comap (WeilGroup.restrictOutside S : WeilGroup k F →* WeilGroupOutside S))
    (hK.preimage (WeilGroup.restrictOutside S).continuous_toFun)
  have hopen : IsOpenMap (galoisRestrictOutside S) := isOpenMap_restrictNormalHom _
  refine ⟨⟨V.toSubgroup.map (galoisRestrictOutside S : Field.absoluteGaloisGroup F →* GaloisGroupOutside S),
    hopen _ V.isOpen⟩, ?_⟩
  rintro w ⟨σ, hσ, hw⟩
  obtain ⟨w', rfl, rfl⟩ := exists_restrictOutside_eq hw
  exact hV hσ

end WeilGroupOutside

end Functoriality
