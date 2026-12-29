/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.GlobalCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
import TauCeti.NumberTheory.ClassFieldTheory.Local.Units
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Extension

/-!
# Characters of the Weil group with given restrictions to inertia groups

Let `F` be a global function field. For every place `v` and every embedding `i` of the algebraic closures there is a
homomorphism `weilRestriction i` from the Weil group of `F_v` to the one of `F`. This file constructs continuous
characters `c` of the Weil group of `F` with given restrictions to the Weil groups or to the inertia groups of the
fields `F_v`, for finitely many places `v`. The restrictions are given for all embeddings `i` at the same time, because
a character has the same value at conjugate elements.

* `WeilGroup.exists_comp_weilRestriction_eq`: every continuous character of the Weil group of `F_v` is the restriction
  of some `c`. In `WeilGroup.exists_comp_weilRestriction_eq_of_ne` this `c` has at most tame ramification at one more
  place `u`, and it is trivial on inertia at all other places.
* `WeilGroup.exists_isOfFinOrder_apply_inertiaToWeil_eq`: characters `c` of finite order with given restrictions to the
  inertia groups at the places of a finite set `S`. The given characters must have the same value at elements that are
  conjugate in the Weil group of `F_v`. Then `c` has at most tame ramification at one more place `u`, and it is trivial
  on inertia at all other places. The place `u ∉ S` is arbitrary, and there is always one, because there are infinitely
  many places. For one place there is `WeilGroup.exists_isOfFinOrder_apply_inertiaToWeil_eq_of_ne`.
* `WeilGroup.exists_isOfFinOrder_apply_weilRestriction_eq`: the same, if the characters are given on the Weil groups. In
  `WeilGroup.exists_isOfFinOrder_apply_weilRestriction_eq_of_prod_eq_one` the given characters satisfy the condition on
  the constants, and `c` is trivial on inertia at all places outside `S`.
* `characterConductorExp_ideleCharacterAt_le_one_iff`: the component of `c` at `v` is trivial on the principal units
  exactly if `c` is trivial on wild inertia at `v`.

*Proof.* The local Artin map translates the statements into the ones on characters of the groups `F_vˣ` in
`Functoriality/ClassField/GlobalCharacter.lean`. The units of the ring of integers belong to inertia, and the principal
units to wild inertia.
-/

@[expose] public section

open TauCeti ClassFieldTheory

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- **Tame ramification**: the component of `c` at `v` is trivial on the principal units exactly if `c` is trivial on
wild inertia at `v`. -/
theorem characterConductorExp_ideleCharacterAt_le_one_iff (c : WeilGroup k F →ₜ* ℂˣ) {v : Place k F}
    (i : PlaceEmbedding v) : characterConductorExp v.Completion (ideleCharacterAt v c) ≤ 1 ↔
      ∀ σ : wildInertiaSubgroup v.Completion, c (weilRestriction i (wildInertiaToWeil v.Completion σ)) = 1 := by
  have h := map_artinMap_unitFiltration_one v.Completion
  -- the Artin symbols in the Weil group and in the Galois group
  have key {x : v.Completionˣ} {σ : wildInertiaSubgroup v.Completion}
      (hσ : (σ.val : Field.absoluteGaloisGroupAbelianization v.Completion) = artinMap v.Completion x) :
      ideleCharacterAt v c x = (c (weilRestriction i (wildInertiaToWeil v.Completion σ)))⁻¹ :=
    ideleCharacterAt_apply c i <| injective_weilToAbsoluteAbelianization v.Completion <| by
      rw [weilToAbsoluteAbelianization_mk, wildInertiaToWeil_apply, weilToAbsolute_inertiaToWeil,
        weilToAbsoluteAbelianization_weilArtinMap]
      exact hσ
  rw [characterConductorExp_le_iff]
  refine ⟨fun hc σ ↦ ?_, fun hc x hx ↦ ?_⟩
  · obtain ⟨x, hx, hσ⟩ := h.ge ⟨_, σ.property, rfl⟩
    exact inv_eq_one.1 ((key hσ.symm).symm.trans (hc hx))
  · obtain ⟨σ, hσ, hx'⟩ := h.le ⟨x, hx, rfl⟩
    exact (key (σ := ⟨σ, hσ⟩) hx').trans (inv_eq_one.2 (hc _))

/-- The character of `F_vˣ` that belongs to a character `χ` of the Weil group of `F_v`, in the geometric normalization.
Its value at `x` is `χ(w)⁻¹` for the elements `w` that represent the Artin symbol of `x`. -/
private noncomputable def localCharacter {v : Place k F} (χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ) :
    v.Completionˣ →ₜ* ℂˣ :=
  ((TopologicalAbelianization.lift χ).comp ⟨weilArtinMap v.Completion, continuous_weilArtinMap v.Completion⟩)⁻¹

/-- If the component of `c` at `v` agrees with the character that belongs to `χ` at an element `x`, then `c` agrees with
`χ` at the elements that represent the Artin symbol of `x`. -/
private theorem apply_weilRestriction_eq {c : WeilGroup k F →ₜ* ℂˣ} {v : Place k F}
    {χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ} {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) = weilArtinMap v.Completion x)
    (h : ideleCharacterAt v c x = localCharacter χ x) (i : PlaceEmbedding v) : c (weilRestriction i w) = χ w := by
  have h' : localCharacter χ x = (χ w)⁻¹ := by simp [localCharacter, ← hw]
  rwa [ideleCharacterAt_apply c i hw, h', inv_inj] at h

/-- If the component of `c` at `v` is the character that belongs to `χ`, then the restriction of `c` is `χ`. -/
private theorem comp_weilRestriction_eq {c : WeilGroup k F →ₜ* ℂˣ} {v : Place k F}
    {χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ} (h : ideleCharacterAt v c = localCharacter χ)
    (i : PlaceEmbedding v) : c.comp (weilRestriction i) = χ := by
  ext1 w
  obtain ⟨x, hx⟩ := surjective_weilArtinMap v.Completion (w : TopologicalAbelianization _)
  exact apply_weilRestriction_eq hx.symm (DFunLike.congr_fun h x) i

/-- If the component of `c` at `v` agrees with the character that belongs to `χ` on the units of the ring of integers,
then `c` agrees with `χ` on inertia at `v`. -/
private theorem apply_weilRestriction_eq_of_weilDegree_eq_one {c : WeilGroup k F →ₜ* ℂˣ} {v : Place k F}
    {χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ}
    (h : ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
      ideleCharacterAt v c x = localCharacter χ x) (i : PlaceEmbedding v)
    {w : ClassFieldTheory.WeilGroup v.Completion} (hw : weilDegree v.Completion w = 1) :
    c (weilRestriction i w) = χ w := by
  obtain ⟨x, hx⟩ := surjective_weilArtinMap v.Completion (w : TopologicalAbelianization _)
  exact apply_weilRestriction_eq hx.symm
    (h x (by simpa [hw] using (weilDegree_of_mk_eq_weilArtinMap hx.symm).symm)) i

/-- **Every continuous character of the Weil group of `F_v` is the restriction of a continuous character of the Weil
group of `F`**, along all embeddings of the algebraic closures. -/
theorem WeilGroup.exists_comp_weilRestriction_eq {v : Place k F}
    (χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, ∀ i : PlaceEmbedding v, c.comp (weilRestriction i) = χ := by
  obtain ⟨c, hc⟩ := surjective_ideleCharacterAt v (localCharacter χ)
  exact ⟨c, comp_weilRestriction_eq hc⟩

/-- Let `χ` be a continuous character of the Weil group of `F_v`, and let `u ≠ v` be one more place. Then `χ` is the
restriction of a continuous character `c` of the Weil group of `F` that is trivial on wild inertia at `u` and on inertia
at all places other than `u` and `v`. -/
theorem WeilGroup.exists_comp_weilRestriction_eq_of_ne {u v : Place k F} (huv : u ≠ v)
    (χ : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, (∀ i : PlaceEmbedding v, c.comp (weilRestriction i) = χ) ∧
      (∀ (i : PlaceEmbedding u) (σ : wildInertiaSubgroup u.Completion),
        c (weilRestriction i (wildInertiaToWeil u.Completion σ)) = 1) ∧
      ∀ v' ≠ v, v' ≠ u → ∀ w, IsInertiaElement v' w → c w = 1 := by
  classical
  obtain ⟨c, hc, -, htame, hunr⟩ := exists_ideleCharacterAt_eq (S := {v})
    (Function.update (fun _ ↦ 1) v (localCharacter χ)) (Finset.mem_singleton_self v) (Finset.notMem_singleton.2 huv)
  exact ⟨c, comp_weilRestriction_eq (hc.trans (Function.update_self ..)),
    fun i ↦ (characterConductorExp_ideleCharacterAt_le_one_iff c i).1 htame,
    fun v' hv' ↦ hunr v' (Finset.notMem_singleton.2 hv')⟩

/-- **Characters of the Weil group with given restrictions to inertia groups**. Let `χ_v`, for `v` in a finite set `S`
of places, be continuous characters of the Weil groups of the fields `F_v`. For every constant `a ∈ kˣ` let the product
over `v ∈ S` of the values of `χ_v` at the Artin symbol of `a` be `1`. Then there is a continuous character `c` of the
Weil group of `F` of finite order such that
* `c` agrees with `χ_v` on inertia at every `v ∈ S`, along all embeddings of the algebraic closures,
* `c` is trivial on inertia at all places outside `S`. -/
theorem WeilGroup.exists_isOfFinOrder_apply_weilRestriction_eq_of_prod_eq_one {S : Finset (Place k F)}
    {χ : ∀ v : Place k F, ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ}
    (hχ : ∀ a : kˣ, ∏ v ∈ S, TopologicalAbelianization.lift (χ v)
      (weilArtinMap v.Completion (Units.map (algebraMap k v.Completion : k →* v.Completion) a)) = 1) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ v ∈ S, ∀ (i : PlaceEmbedding v) (w : ClassFieldTheory.WeilGroup v.Completion),
        weilDegree v.Completion w = 1 → c (weilRestriction i w) = χ v w) ∧
      ∀ v ∉ S, ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain ⟨c, hord, hc, hunr⟩ := exists_isOfFinOrder_ideleCharacterAt_eq_of_prod_eq_one (S := S)
    (χ := fun v ↦ localCharacter (χ v)) fun a ↦ by
      rw [← inv_inj, ← Finset.prod_inv_distrib, inv_one, ← hχ a]
      exact Finset.prod_congr rfl fun v _ ↦ inv_inv _
  exact ⟨c, hord, fun v hv i w hw ↦ apply_weilRestriction_eq_of_weilDegree_eq_one (hc v hv) i hw, hunr⟩

/-- **Characters of the Weil group with given restrictions to inertia groups**, without a condition on the given
characters. Let `χ_v`, for `v` in a finite set `S` of places, be continuous characters of the Weil groups of the fields
`F_v`, and let `u ∉ S` be one more place. Then there is a continuous character `c` of the Weil group of `F` of finite
order such that
* `c` agrees with `χ_v` on inertia at every `v ∈ S`, along all embeddings of the algebraic closures,
* `c` is trivial on wild inertia at `u`,
* `c` is trivial on inertia at all other places. -/
theorem WeilGroup.exists_isOfFinOrder_apply_weilRestriction_eq {S : Finset (Place k F)}
    (χ : ∀ v : Place k F, ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ) {u : Place k F} (hu : u ∉ S) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ v ∈ S, ∀ (i : PlaceEmbedding v) (w : ClassFieldTheory.WeilGroup v.Completion),
        weilDegree v.Completion w = 1 → c (weilRestriction i w) = χ v w) ∧
      (∀ (i : PlaceEmbedding u) (σ : wildInertiaSubgroup u.Completion),
        c (weilRestriction i (wildInertiaToWeil u.Completion σ)) = 1) ∧
      ∀ v ∉ S, v ≠ u → ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain ⟨c, hord, hc, htame, hunr⟩ := exists_isOfFinOrder_ideleCharacterAt_eq (fun v ↦ localCharacter (χ v)) hu
  exact ⟨c, hord, fun v hv i w hw ↦ apply_weilRestriction_eq_of_weilDegree_eq_one (hc v hv) i hw,
    fun i ↦ (characterConductorExp_ideleCharacterAt_le_one_iff c i).1 htame, hunr⟩

/-- A continuous character of the inertia group of a nonarchimedean local field extends to the Weil group if it has the
same value at elements that are conjugate in the Weil group. -/
private theorem exists_apply_inertiaToWeil_eq {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {χ : inertiaSubgroup K →ₜ* ℂˣ}
    (hχ : ∀ σ τ : inertiaSubgroup K, IsConj (inertiaToWeil K σ) (inertiaToWeil K τ) → χ σ = χ τ) :
    ∃ χ' : ClassFieldTheory.WeilGroup K →ₜ* ℂˣ, ∀ σ, χ' (inertiaToWeil K σ) = χ σ := by
  -- the value at some Frobenius element can be `1`
  obtain ⟨f, hf⟩ := exists_isArithFrobeniusLift_weilToAbsolute (K := K)
  refine ⟨weilGroupLift hf χ 1 fun σ ↦ ?_, weilGroupLift_inertiaToWeil hf χ 1 _⟩
  rw [one_mul, inv_one, mul_one]
  refine (hχ _ _ (isConj_iff.2 ⟨f, ?_⟩)).symm
  rw [← weilGroupExtension_inl, GroupExtension.inl_conjAct_comm]

/-- **Characters of the Weil group with given restrictions to inertia groups**, for characters of the inertia groups.
Let `χ_v`, for `v` in a finite set `S` of places, be continuous characters of the inertia groups of the fields `F_v`
that have the same value at elements that are conjugate in the Weil group of `F_v`. Let `u ∉ S` be one more place.
Then there is a continuous character `c` of the Weil group of `F` of finite order such that
* the restriction of `c` to inertia at every `v ∈ S` is `χ_v`, along all embeddings of the algebraic closures,
* `c` is trivial on wild inertia at `u`,
* `c` is trivial on inertia at all other places. -/
theorem WeilGroup.exists_isOfFinOrder_apply_inertiaToWeil_eq {S : Finset (Place k F)}
    {χ : ∀ v : Place k F, inertiaSubgroup v.Completion →ₜ* ℂˣ}
    (hχ : ∀ v ∈ S, ∀ σ τ : inertiaSubgroup v.Completion,
      IsConj (inertiaToWeil v.Completion σ) (inertiaToWeil v.Completion τ) → χ v σ = χ v τ)
    {u : Place k F} (hu : u ∉ S) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ v ∈ S, ∀ (i : PlaceEmbedding v) (σ : inertiaSubgroup v.Completion),
        c (weilRestriction i (inertiaToWeil v.Completion σ)) = χ v σ) ∧
      (∀ (i : PlaceEmbedding u) (σ : wildInertiaSubgroup u.Completion),
        c (weilRestriction i (wildInertiaToWeil u.Completion σ)) = 1) ∧
      ∀ v ∉ S, v ≠ u → ∀ w, IsInertiaElement v w → c w = 1 := by
  -- extend the characters to the Weil groups
  have h (v : Place k F) : ∃ χ' : ClassFieldTheory.WeilGroup v.Completion →ₜ* ℂˣ, v ∈ S →
      ∀ σ, χ' (inertiaToWeil v.Completion σ) = χ v σ := by
    by_cases hv : v ∈ S
    · exact (exists_apply_inertiaToWeil_eq (hχ v hv)).imp fun _ h _ ↦ h
    · exact ⟨1, fun h ↦ (hv h).elim⟩
  choose χ' hχ' using h
  obtain ⟨c, hord, hc, h⟩ := WeilGroup.exists_isOfFinOrder_apply_weilRestriction_eq χ' hu
  exact ⟨c, hord, fun v hv i σ ↦ (hc v hv i _ (weilDegree_inertiaToWeil σ)).trans (hχ' v hv σ), h⟩

/-- The case of one place `v`: let `χ` be a continuous character of the inertia group of `F_v` that has the same value
at elements that are conjugate in the Weil group of `F_v`, and let `u ≠ v` be one more place. Then there is a
continuous character `c` of the Weil group of `F` of finite order such that
* the restriction of `c` to inertia at `v` is `χ`, along all embeddings of the algebraic closures,
* `c` is trivial on wild inertia at `u`,
* `c` is trivial on inertia at all other places. -/
theorem WeilGroup.exists_isOfFinOrder_apply_inertiaToWeil_eq_of_ne {u v : Place k F} (huv : u ≠ v)
    {χ : inertiaSubgroup v.Completion →ₜ* ℂˣ}
    (hχ : ∀ σ τ, IsConj (inertiaToWeil v.Completion σ) (inertiaToWeil v.Completion τ) → χ σ = χ τ) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, IsOfFinOrder c ∧
      (∀ (i : PlaceEmbedding v) (σ : inertiaSubgroup v.Completion),
        c (weilRestriction i (inertiaToWeil v.Completion σ)) = χ σ) ∧
      (∀ (i : PlaceEmbedding u) (σ : wildInertiaSubgroup u.Completion),
        c (weilRestriction i (wildInertiaToWeil u.Completion σ)) = 1) ∧
      ∀ v' ≠ v, v' ≠ u → ∀ w, IsInertiaElement v' w → c w = 1 := by
  classical
  obtain ⟨c, hord, hc, htame, hunr⟩ := exists_isOfFinOrder_apply_inertiaToWeil_eq (S := {v})
    (χ := Function.update (fun _ ↦ 1) v χ) (fun v' hv' ↦ by
      obtain rfl := Finset.mem_singleton.1 hv'
      simpa using hχ) (Finset.notMem_singleton.2 huv)
  exact ⟨c, hord, fun i σ ↦ by simpa using hc v (Finset.mem_singleton_self v) i σ, htame,
    fun v' hv' ↦ hunr v' (Finset.notMem_singleton.2 hv')⟩

end Functoriality
