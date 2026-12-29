/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Functoriality.FunctionField.IdeleNorm
public import Functoriality.Weil.FiniteExtension
import Functoriality.Chebotarev.Dense
import Functoriality.ClassField.NormFunctoriality
import Functoriality.FunctionField.IdeleTopology
import Functoriality.Weil.Character
import Functoriality.Weil.Density
import Functoriality.Weil.PlaceExtension
import Functoriality.Weil.Topology
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.GroupExtension.Int
import TauCeti.GroupTheory.GroupExtension.Of.Surjective

/-!
# Descent of characters along an extension of the constants

Let `F' = F k'` be an extension of the constants of a global function field `F`, and let `χ` be a character of the
ideles of `F`. If `χ ∘ N` belongs to a character `c'` of the Weil group of `F'`, then `c'` extends to a character `c` of
the Weil group of `F` (`exists_comp_extend_eq`). So `χ` and the character that belongs to `c` agree on the norms from
the ideles of `F'` (`exists_ideleCharacter_comp_norm_eq`).

*Proof.* The Weil group of `F'` consists of the elements of the Weil group of `F` whose degree is a multiple of
`[k' : k]`. So it is a normal subgroup with a cyclic quotient. Let `v` be a place of `F` such that `χ` is trivial on the
units of the ring of integers of `F_v`. All geometric Frobenius elements at `v` that lie in the Weil group of `F'` have
the same value under `c'`, namely the value of `χ` at a uniformizer of `F_v`. A conjugate of a geometric Frobenius
element at `v` is a geometric Frobenius element at `v` as well. By the density theorem it follows that `c'` is invariant
under the conjugation with the elements of the Weil group of `F`. Since the quotient is cyclic and `ℂˣ` is divisible, an
invariant character extends.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k k' F F' : Type} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
  [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
  [IsGlobalFunctionField k F] [IsGlobalFunctionField k' F'] (ι : F' →ₐ[F] SeparableClosure F)

/-- Let `c'` belong to `χ ∘ N`, and let `u` be an element of the Weil group of `F'` that comes from an element `g` of
the Weil group of `F_v`. If `χ` is trivial on the units of the ring of integers of `F_v`, then `c'(u) = χ(x)⁻¹` for
every `x ∈ F_vˣ` whose Artin symbol is represented by `g`.

*Proof.* The element `g` comes from the Weil group of `F'_w`, for some place `w` above `v`, and represents there the
Artin symbol of some `y`. Then `x` and the norm of `y` have the same Artin symbol, so they have the same order at `v`,
and `χ` has the same value at both. (In fact `x` is the norm of `y`, because the local Artin map is injective. But
`injective_weilArtinMap_completion` is a consequence of the existence theorem, so it is not used here.) -/
private theorem apply_eq_inv_of_extend_eq_weilRestriction {χ : Idele k F →ₜ* ℂˣ} {c' : WeilGroup k' F' →ₜ* ℂˣ}
    (hc' : ideleCharacter c' = χ.comp (Idele.norm k k' F F')) {v : Place k F}
    (hχ : ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → χ (Idele.ofLocal v x) = 1)
    (i : PlaceEmbedding v) {g : ClassFieldTheory.WeilGroup v.Completion} {u : WeilGroup k' F'}
    (hu : WeilGroup.extend k k' ι u = weilRestriction i g) {x : v.Completionˣ}
    (hx : (g : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion x) : c' u = (χ (Idele.ofLocal v x))⁻¹ := by
  -- `u` and `g` come from an element `a` of the Weil group of `F'_w`, which represents the Artin symbol of some `y`
  obtain ⟨w, i', j, a, rfl, rfl⟩ := exists_weilRestriction_eq_of_extend_eq hu
  obtain ⟨y, hy⟩ := ClassFieldTheory.surjective_weilArtinMap w.val.Completion a
  let z := completionNorm w.property y
  have hz : (ClassFieldTheory.weilTransfer v.Completion w.val.Completion j a :
      TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
        ClassFieldTheory.weilArtinMap v.Completion z := mk_weilTransfer_eq_weilArtinMap j hy.symm
  have hc : (c' (weilRestriction i' a))⁻¹ = χ (Idele.ofLocal v z) := by
    rw [← ideleCharacterAt_apply c' i' hy.symm, ← ideleCharacter_ofLocal, hc', ← Idele.norm_ofLocal]
    rfl
  -- the norm `z` of `y` and `x` have the same order, namely the degree of `g`
  have ho : v.completionPlace.ord (z : v.Completion) = v.completionPlace.ord (x : v.Completion) :=
    Multiplicative.ofAdd.injective ((weilDegree_of_mk_eq_weilArtinMap hz).symm.trans
      (weilDegree_of_mk_eq_weilArtinMap hx))
  rw [← inv_inj, inv_inv, hc, ← div_eq_one, ← map_div, ← map_div]
  refine hχ _ ?_
  rw [Units.val_div_eq_div_val, Place.ord_div _ z.ne_zero x.ne_zero, ho, sub_self]

/-- Let `c'` belong to `χ ∘ N`, and let `v` be a place such that `χ` is trivial on the units of the ring of integers of
`F_v`. Then `c'` has the same value at all elements that are geometric Frobenius elements of `F` at `v`. -/
private theorem apply_eq_apply_of_extend_eq_element {χ : Idele k F →ₜ* ℂˣ} {c' : WeilGroup k' F' →ₜ* ℂˣ}
    (hc' : ideleCharacter c' = χ.comp (Idele.norm k k' F F')) {v : Place k F}
    (hχ : ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → χ (Idele.ofLocal v x) = 1)
    {Φ₁ Φ₂ : GeometricFrobenius v} {u₁ u₂ : WeilGroup k' F'} (h₁ : WeilGroup.extend k k' ι u₁ = Φ₁.element)
    (h₂ : WeilGroup.extend k k' ι u₂ = Φ₂.element) : c' u₁ = c' u₂ := by
  -- the value at such an element is `χ(x)⁻¹` for some `x ∈ F_vˣ` of order `-1`
  have key {Φ : GeometricFrobenius v} {u : WeilGroup k' F'} (hu : WeilGroup.extend k k' ι u = Φ.element) :
      ∃ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = -1 ∧ c' u = (χ (Idele.ofLocal v x))⁻¹ := by
    obtain ⟨x, hx⟩ := ClassFieldTheory.surjective_weilArtinMap v.Completion Φ.localElement
    refine ⟨x, Multiplicative.ofAdd.injective ?_, apply_eq_inv_of_extend_eq_weilRestriction ι hc' hχ Φ.embedding
      (hu.trans (isWeilRestriction_iff.1 Φ.isWeilRestriction).symm) hx.symm⟩
    exact (weilDegree_of_mk_eq_weilArtinMap hx.symm).symm.trans Φ.weilDegree_localElement
  obtain ⟨x₁, hx₁, e₁⟩ := key h₁
  obtain ⟨x₂, hx₂, e₂⟩ := key h₂
  -- two elements of the same order differ by a unit
  have hx : χ (Idele.ofLocal v (x₁ / x₂)) = 1 := hχ _ (by
    rw [Units.val_div_eq_div_val, Place.ord_div _ x₁.ne_zero x₂.ne_zero, hx₁, hx₂, sub_self])
  rw [map_div, map_div, div_eq_one] at hx
  rw [e₁, e₂, hx]

/-- A character of the Weil group of `F'` is trivial if, for almost all places `v` of `F`, it is trivial at the elements
that are geometric Frobenius elements of `F` at `v`. -/
private theorem eq_one_of_eventually_extend_eq_element {ψ : WeilGroup k' F' →ₜ* ℂˣ}
    (hψ : ∀ᶠ v : Place k F in cofinite, ∀ (Φ : GeometricFrobenius v) (u : WeilGroup k' F'),
      WeilGroup.extend k k' ι u = Φ.element → ψ u = 1) : ψ = 1 := by
  -- by the density theorem for `F`, these elements are dense in the absolute Galois group of `F'`
  have hd : Dense {σ | ∃ u, ψ u = 1 ∧ WeilGroup.degree k' F' u ≠ 1 ∧ WeilGroup.toGalois k' F' u = σ} := by
    have hi := injective_absoluteGaloisGroupExtend F F' ι
    have ho : Topology.IsOpenEmbedding (absoluteGaloisGroupExtend F F' ι) :=
      ⟨((continuous_absoluteGaloisGroupExtend F F' ι).isClosedEmbedding hi).isEmbedding,
        isOpen_range_absoluteGaloisGroupExtend F F' ι⟩
    refine ((dense_setOf_toGalois_geometricFrobenius (eventually_cofinite.1 hψ)).preimage ho.isOpenMap).mono ?_
    rintro σ ⟨v, hv, Φ, hΦ⟩
    obtain ⟨u, hu⟩ := (WeilGroup.mem_range_extend_iff_toGalois (k' := k') ι).2 ⟨σ, hΦ.symm⟩
    refine ⟨u, not_not.1 hv Φ u hu, fun h ↦ Φ.degree_element_ne_one ?_, hi ?_⟩
    · rw [← hu, WeilGroup.degree_extend, h, one_pow]
    · rw [← WeilGroup.toGalois_extend (k := k) (k' := k'), hu, hΦ]
  -- so `ψ` comes from a character of this group, and that character is trivial
  obtain ⟨_, u₀, h₀, hdeg, -⟩ := hd.nonempty
  obtain ⟨f, hf⟩ := WeilGroup.exists_apply_toGalois_eq_of_apply_eq_one hdeg h₀
  have hf₁ : ⇑f = 1 := (map_continuous f).ext_on hd continuous_const (by
    rintro _ ⟨u, hu, -, rfl⟩
    exact (hf u).trans hu)
  exact ContinuousMonoidHom.ext fun u ↦ (hf u).symm.trans (congrFun hf₁ _)

/-- Let `F' = F k'`. If `c'` belongs to `χ ∘ N`, then `c'` is invariant under the conjugation with the elements of the
Weil group of `F`. -/
private theorem apply_eq_apply_of_extend_eq_conj (h : constantCompositum F k' F' = ⊤) {χ : Idele k F →ₜ* ℂˣ}
    {c' : WeilGroup k' F' →ₜ* ℂˣ} (hc' : ideleCharacter c' = χ.comp (Idele.norm k k' F F')) (w : WeilGroup k F)
    {u₁ u₂ : WeilGroup k' F'} (hu : WeilGroup.extend k k' ι u₂ = w * WeilGroup.extend k k' ι u₁ * w⁻¹) :
    c' u₂ = c' u₁ := by
  have he := WeilGroup.extend_injective (k := k) (k' := k') ι
  -- the conjugation with `w` is a continuous homomorphism `φ` from the Weil group of `F'` to itself
  have hφ (u : WeilGroup k' F') : ∃ u', WeilGroup.extend k k' ι u' = w * WeilGroup.extend k k' ι u * w⁻¹ := by
    have hd : WeilGroup.degree k F (w * WeilGroup.extend k k' ι u * w⁻¹) =
        WeilGroup.degree k F (WeilGroup.extend k k' ι u) := by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    rw [WeilGroup.mem_range_extend_iff_dvd_degree ι h, hd]
    exact (WeilGroup.mem_range_extend_iff_dvd_degree ι h).1 ⟨u, rfl⟩
  choose φ hφ using hφ
  let φ : WeilGroup k' F' →ₜ* WeilGroup k' F' :=
    { toFun := φ
      map_one' := he (by rw [hφ, map_one, mul_one, mul_inv_cancel])
      map_mul' u u' := he (by simp only [map_mul, hφ, mul_assoc, inv_mul_cancel_left])
      continuous_toFun := (WeilGroup.isOpenEmbedding_extend ι).isInducing.continuous_iff.2 <|
        (((map_continuous (WeilGroup.extend k k' ι)).const_mul w).mul_const w⁻¹).congr fun u ↦ (hφ u).symm }
  -- it maps the geometric Frobenius elements of `F` at `v` to such elements, so `c' ∘ φ` and `c'` agree there
  have hψ : c'.comp φ / c' = 1 := by
    refine eq_one_of_eventually_extend_eq_element ι
      ((Idele.eventually_forall_apply_ofLocal_eq_one χ).mono fun v hv Φ u hu ↦ ?_)
    obtain ⟨Φ', hΦ'⟩ := Φ.exists_toGalois_eq_conj (WeilGroup.toGalois k F w)
    refine div_eq_one.2 (apply_eq_apply_of_extend_eq_element ι hc' hv (Φ₁ := Φ') ?_ hu)
    refine (hφ u).trans (WeilGroup.toGalois_injective ?_)
    rw [hΦ', map_mul, map_mul, map_inv, hu]
  rw [he (hu.trans (hφ u₁).symm)]
  exact DFunLike.congr_fun (div_eq_one.1 hψ) u₁

/-- Let `F' = F k'`. A character of the Weil group of `F'` that belongs to `χ ∘ N`, for some character `χ` of the ideles
of `F`, extends to the Weil group of `F`. -/
theorem exists_comp_extend_eq (h : constantCompositum F k' F' = ⊤) {χ : Idele k F →ₜ* ℂˣ}
    {c' : WeilGroup k' F' →ₜ* ℂˣ} (hc' : ideleCharacter c' = χ.comp (Idele.norm k k' F F')) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, c.comp (WeilGroup.extend k k' ι) = c' := by
  have : Finite k' := IsGlobalFunctionField.finite F'
  have hM : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  -- let `t` be an element of degree one, and `s` the element of the Weil group of `F'` that is `t ^ [k' : k]`
  obtain ⟨t, ht⟩ := WeilGroup.surjective_degree k F (.ofAdd 1)
  obtain ⟨s, hs⟩ := (WeilGroup.mem_range_extend_iff_dvd_degree ι h (w := t ^ Module.finrank k k')).2 (by simp [ht])
  have hs₁ : WeilGroup.degree k' F' s = .ofAdd 1 :=
    pow_left_injective hM (by simp only [← WeilGroup.degree_extend ι s, hs, map_pow, ht])
  -- the Weil group of `F` is an extension of `ℤ` by the elements of degree zero of the Weil group of `F'`
  let N := (WeilGroup.degree k' F').ker
  let S : GroupExtension N (WeilGroup k F) (Multiplicative ℤ) :=
    { inl := (WeilGroup.extend k k' ι : WeilGroup k' F' →* WeilGroup k F).comp N.subtype
      rightHom := WeilGroup.degree k F
      inl_injective := (WeilGroup.extend_injective ι).comp Subtype.val_injective
      range_inl_eq_ker_rightHom := by
        ext w
        refine ⟨?_, fun hw ↦ ?_⟩
        · rintro ⟨u, rfl⟩
          exact (WeilGroup.degree_extend ι u.1).trans (by rw [MonoidHom.mem_ker.1 u.2, one_pow])
        · obtain ⟨u, rfl⟩ := (WeilGroup.mem_range_extend_iff_dvd_degree ι h (w := w)).2
            (by simp [MonoidHom.mem_ker.1 hw])
          exact ⟨⟨u, pow_left_injective hM (by simpa [WeilGroup.degree_extend] using hw)⟩, rfl⟩
      rightHom_surjective := WeilGroup.surjective_degree k F }
  -- since `c'` is invariant under `t`, there is a homomorphism `c` that agrees with `c'` on `N` and maps `t` to an
  -- element `z` with `z ^ [k' : k] = c'(s)`
  obtain ⟨z, hz⟩ := IsRootableBy.surjective_pow ℂˣ ℕ hM (c' s)
  let c : WeilGroup k F →* ℂˣ := S.liftOfInt ht ((c' : WeilGroup k' F' →* ℂˣ).comp N.subtype) z fun n ↦ by
    rw [mul_inv_cancel_comm]
    exact apply_eq_apply_of_extend_eq_conj ι h hc' t S.inl_conjAct_comm
  -- it extends `c'`, because `N` and `s` generate the Weil group of `F'`
  have hc : c.comp (WeilGroup.extend k k' ι : WeilGroup k' F' →* WeilGroup k F) = c' := by
    refine (GroupExtension.ofSurjective (WeilGroup.surjective_degree k' F')).monoidHom_ext_of_int (t := s)
      (by rwa [GroupExtension.ofSurjective_rightHom]) ?_ ?_
    · rw [GroupExtension.ofSurjective_inl]
      exact MonoidHom.ext fun n ↦ S.liftOfInt_inl ht _ z _ n
    · refine (congrArg c hs).trans ?_
      rw [map_pow, S.liftOfInt_apply_self ht]
      exact hz
  -- it is continuous, because `c'` is continuous and the Weil group of `F'` is an open subgroup
  refine ⟨⟨c, continuous_of_continuousAt_one c ?_⟩, ContinuousMonoidHom.ext fun u ↦ DFunLike.congr_fun hc u⟩
  rw [← map_one (WeilGroup.extend k k' ι), ← (WeilGroup.isOpenEmbedding_extend ι).continuousAt_iff]
  exact (map_continuous c').continuousAt.congr (.of_forall fun u ↦ (DFunLike.congr_fun hc u).symm)

/-- Let `F' = F k'`. If `χ ∘ N` belongs to a character of the Weil group of `F'`, then some character `c` of the Weil
group of `F` belongs to a character of the ideles of `F` that agrees with `χ` on the norms from the ideles of `F'`. -/
theorem exists_ideleCharacter_comp_norm_eq (h : constantCompositum F k' F' = ⊤) {χ : Idele k F →ₜ* ℂˣ}
    (hχ : χ.comp (Idele.norm k k' F F') ∈ (ideleCharacter (k := k') (F := F')).range) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, (ideleCharacter c).comp (Idele.norm k k' F F') = χ.comp (Idele.norm k k' F F') := by
  obtain ⟨c', hc'⟩ := hχ
  -- the extension `F' / F` is separable, so there is an embedding of `F'` in the separable closure of `F`
  have : Finite k := IsGlobalFunctionField.finite F
  have : Finite k' := IsGlobalFunctionField.finite F'
  have : Algebra.IsSeparable F F' := isSeparable_of_constantCompositum_eq_top (k := k) (k' := k') h
  let ι : F' →ₐ[F] SeparableClosure F := IsSepClosed.lift
  obtain ⟨c, rfl⟩ := exists_comp_extend_eq ι h hc'
  exact ⟨c, (ideleCharacter_comp_extend ι c).symm.trans hc'⟩

end Functoriality
