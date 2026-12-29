/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Idele
public import Functoriality.Weil.Character
public import Functoriality.Weil.LocalRestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import Functoriality.ClassField.Reciprocity
import Mathlib.Algebra.Module.CharacterModule
import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# The characters of the ideles that belong to characters of the Weil group

Let `F` be a global function field. Class field theory attaches to a continuous character `c : W_F → ℂˣ` of the Weil
group a continuous character of the ideles of `F` that is trivial on `Fˣ`. Its component at a place `v` is `c` composed
with the local Artin map. The normalization is geometric: if `c` is trivial on inertia at `v`, then a uniformizer of
`F_v` goes to `c(Φ)` for a geometric Frobenius element `Φ` at `v`. For number fields and characters of the Galois group
TauCeti has `ContinuousMonoidHom.ideleClassCharacter`, which has the arithmetic normalization.

* `ideleCharacterAt v c`: the component at `v`. Its value at `x ∈ F_vˣ` is `c(w)⁻¹` for every element `w` of the Weil
  group of `F_v` that represents the Artin symbol of `x` (`ideleCharacterAt_apply`). We need the inverse, because the
  local Artin map of TauCeti sends a uniformizer to an arithmetic Frobenius element.
* `forall_ideleCharacterAt_eq_one_iff`, `ideleCharacterAt_eq_zpow`: the component at `v` is trivial on the units of the
  ring of integers exactly if `c` is trivial on inertia at `v`, and then it is the character `x ↦ c(Φ) ^ ord_v(x)`.
* `characterConductorExp_ideleCharacterAt_le_iff`: the conductor of the component at `v`, in terms of the restriction
  of `c` to the ramification groups of `F_v`.
* `ideleCharacter c`: the character of the ideles, the product of these components. The map `c ↦ ideleCharacter c` is a
  homomorphism.
* `ideleCharacter_degreeCharacter`: the character `w ↦ z ^ deg(w)` of the Weil group belongs to the character
  `x ↦ z ^ (-deg(x))` of the ideles.
* `ideleCharacter_rational`: the character of the ideles is trivial on `Fˣ`. This is the reciprocity law.
* `ideleCharacter_eq_of_eventually`: a character of the ideles that is trivial on `Fˣ` belongs to `c` if its values at
  uniformizers of almost all places are the values of `c` at geometric Frobenius elements.

*Construction.* The restriction of `c` to the Weil group of `F_v` factors through the abelianized group. At almost all
places it is trivial on inertia (`WeilGroup.eventually_apply_isInertiaElement_eq_one`), so the components are trivial on
the units of the ring of integers there, and their product is a continuous character of the ideles. It does not depend
on the embeddings of the algebraic closures (`exists_weilRestriction_eq_conj`).

*Reciprocity.* The character `c` is the product of a power of the degree and of the restriction of a character `f` of
the absolute Galois group (`WeilGroup.exists_eq_zpow_degree_mul`). The first factor gives a power of the degree of an
idele, and the elements of `Fˣ` have the degree zero. For the second factor we compose `f` with the homomorphisms from
`ℂˣ` to `ℚ/ℤ`, which separate the elements of `ℂˣ`, and apply Artin's reciprocity law
(`finsum_apply_artinMap_eq_zero`).
-/

@[expose] public section

open TauCeti ClassFieldTheory Filter
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}
  {c : WeilGroup k F →ₜ* ℂˣ}

/-- The **component at `v`** of the character of the ideles that belongs to a character `c` of the Weil group: the
inverse of `c` on the Weil group of `F_v`, composed with the local Artin map. The definition uses some embedding of the
algebraic closure of `F` in the one of `F_v`; by `ideleCharacterAt_apply` every embedding gives the same character. -/
noncomputable def ideleCharacterAt (v : Place k F) : (WeilGroup k F →ₜ* ℂˣ) →* (v.Completionˣ →ₜ* ℂˣ) where
  toFun c := ((TopologicalAbelianization.lift (c.comp (weilRestriction IsAlgClosed.lift))).comp
    ⟨weilArtinMap v.Completion, continuous_weilArtinMap v.Completion⟩)⁻¹
  map_one' := by
    ext x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
    simp [← hw]
  map_mul' c c' := by
    ext x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
    simp [← hw, mul_comm]

/-- The value of the component at `x ∈ F_vˣ` is `c(w)⁻¹`, for every embedding `i` and every element `w` of the Weil
group of `F_v` that represents the Artin symbol of `x`. -/
theorem ideleCharacterAt_apply (c : WeilGroup k F →ₜ* ℂˣ) (i : PlaceEmbedding v) {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) = weilArtinMap v.Completion x) :
    ideleCharacterAt v c x = (c (weilRestriction i w))⁻¹ := by
  -- a conjugation in the Weil group of `F` preserves `c`
  obtain ⟨u, hu⟩ := exists_weilRestriction_eq_conj IsAlgClosed.lift i
  obtain ⟨w', hw', h⟩ := hu w
  rw [h, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  simp [ideleCharacterAt, ← hw, ← hw']

/-- **Components at unramified places**: if `c` is trivial on inertia at `v`, then the component at `v` is the character
`x ↦ c(Φ) ^ ord_v(x)`, for every geometric Frobenius element `Φ` at `v`. -/
theorem ideleCharacterAt_eq_zpow (hv : ∀ w, IsInertiaElement v w → c w = 1) (Φ : GeometricFrobenius v)
    (x : v.Completionˣ) : ideleCharacterAt v c x = c Φ.element ^ v.completionPlace.ord (x : v.Completion) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  -- the product of the power of the Frobenius element and `w` has the degree zero
  have h : c (weilRestriction Φ.embedding (Φ.localElement ^ v.completionPlace.ord (x : v.Completion) * w)) = 1 := by
    refine hv _ ⟨Φ.embedding, _, ?_, isWeilRestriction_iff.2 rfl⟩
    rw [map_mul, map_zpow, Φ.weilDegree_localElement, weilDegree_of_mk_eq_weilArtinMap hw, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  rw [ideleCharacterAt_apply c Φ.embedding hw, inv_eq_iff_mul_eq_one, mul_comm]
  simpa [isWeilRestriction_iff.1 Φ.isWeilRestriction] using h

/-- The component at `v` is trivial on the units of the ring of integers exactly if `c` is trivial on inertia at `v`. -/
theorem forall_ideleCharacterAt_eq_one_iff : (∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 →
    ideleCharacterAt v c x = 1) ↔ ∀ w, IsInertiaElement v w → c w = 1 := by
  refine ⟨?_, fun hv x hx ↦ ?_⟩
  · rintro h w ⟨i, w', hw', hw⟩
    obtain ⟨x, hx⟩ := surjective_weilArtinMap v.Completion (w' : TopologicalAbelianization _)
    have := h x (by simpa [hw'] using (weilDegree_of_mk_eq_weilArtinMap hx.symm).symm)
    rwa [ideleCharacterAt_apply c i hx.symm, isWeilRestriction_iff.1 hw, inv_eq_one] at this
  · obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    rw [ideleCharacterAt_eq_zpow hv Φ, hx, zpow_zero]

/-- **Conductors**: the exponent of the conductor of the component at `v` is at most `n` exactly if `c` is trivial on
the `n`-th ramification group of `F_v` in the upper numbering. This group lies in the Weil group of `F_v`. -/
theorem characterConductorExp_ideleCharacterAt_le_iff (c : WeilGroup k F →ₜ* ℂˣ) (i : PlaceEmbedding v) {n : ℕ} :
    characterConductorExp v.Completion (ideleCharacterAt v c) ≤ n ↔ ∀ w : ClassFieldTheory.WeilGroup v.Completion,
      weilToAbsolute v.Completion w ∈
        localAbsoluteUpperRamificationGroup v.Completion ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ →
      c (weilRestriction i w) = 1 := by
  have h := map_artinMap_unitFiltration_eq_upper v.Completion n
  -- the Artin symbols in the Weil group and in the Galois group
  have key {x : v.Completionˣ} {w : ClassFieldTheory.WeilGroup v.Completion}
      (hw : (weilToAbsolute v.Completion w : Field.absoluteGaloisGroupAbelianization v.Completion) =
        artinMap v.Completion x) : ideleCharacterAt v c x = (c (weilRestriction i w))⁻¹ :=
    ideleCharacterAt_apply c i <| injective_weilToAbsoluteAbelianization v.Completion <| by
      rw [weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  rw [characterConductorExp_le_iff]
  refine ⟨fun hc w hw ↦ ?_, fun hc x hx ↦ ?_⟩
  · obtain ⟨x, hx, hxw⟩ := h.ge ⟨_, hw, rfl⟩
    exact inv_eq_one.1 ((key hxw.symm).symm.trans (hc hx))
  · obtain ⟨σ, hσ, hσx⟩ := h.le ⟨x, hx, rfl⟩
    have hw := weilToAbsolute_inertiaToWeil (K := v.Completion)
      ⟨σ, localAbsoluteUpperRamificationGroup_le_inertiaSubgroup v.Completion (Nat.cast_nonneg n) hσ⟩
    exact (key ((congrArg _ hw).trans hσx)).trans (inv_eq_one.2 (hc _ (hw ▸ hσ)))

/-- At almost all places the component of an idele has the value `1`. -/
theorem hasFiniteMulSupport_ideleCharacterAt (c : WeilGroup k F →ₜ* ℂˣ) (x : Idele k F) :
    (fun v ↦ ideleCharacterAt v c (Idele.toLocal v x)).HasFiniteMulSupport :=
  eventually_cofinite.1 <| ((WeilGroup.eventually_apply_isInertiaElement_eq_one c).and
    (Idele.eventually_ord_toLocal_eq_zero x)).mono fun _ h ↦ forall_ideleCharacterAt_eq_one_iff.2 h.1 _ h.2

/-- The ideles at which all components have the value `1` form an open set. -/
private theorem isOpen_setOf_forall_ideleCharacterAt_eq_one (c : WeilGroup k F →ₜ* ℂˣ) :
    IsOpen {x : Idele k F | ∀ v, ideleCharacterAt v c (Idele.toLocal v x) = 1} := by
  have h : ∀ᶠ v : Place k F in cofinite, (v.completionPlace.integers.unitGroup : Set v.Completionˣ) ⊆
      (ideleCharacterAt v c).ker := (WeilGroup.eventually_apply_isInertiaElement_eq_one c).mono fun v hv x hx ↦
    forall_ideleCharacterAt_eq_one_iff.2 hv x ((v.completionPlace.mem_unitGroup_iff_ord_eq_zero x).1 hx)
  -- the kernels of the components are open, because `ℂˣ` has no small subgroups
  convert (RestrictedProduct.isOpen_box (fun v ↦ (ideleCharacterAt v c).isOpen_ker_of_nonarchimedean
    (hasNoSmallSubgroups_units ℂ)) h).preimage (Idele.equivIdeleGroup k F).continuous using 1
  ext x
  simp

/-- **The character of the ideles** that belongs to a continuous character `c` of the Weil group: the product of the
components `ideleCharacterAt v c`. -/
noncomputable def ideleCharacter : (WeilGroup k F →ₜ* ℂˣ) →* (Idele k F →ₜ* ℂˣ) where
  toFun c :=
    let χ : Idele k F →* ℂˣ :=
      { toFun x := ∏ᶠ v, ideleCharacterAt v c (Idele.toLocal v x)
        map_one' := by simp
        map_mul' x y := by
          simp only [map_mul]
          exact finprod_mul_distrib (hasFiniteMulSupport_ideleCharacterAt c x)
            (hasFiniteMulSupport_ideleCharacterAt c y) }
    ⟨χ, χ.continuous_of_isOpen_ker <| by
      exact χ.ker.isOpen_of_mem_nhds (g := 1) <| mem_of_superset
        ((isOpen_setOf_forall_ideleCharacterAt_eq_one c).mem_nhds (by simp)) fun _ ↦ finprod_eq_one_of_forall_eq_one⟩
  map_one' := by
    ext x
    simp
  map_mul' c c' := by
    ext x
    simp [finprod_mul_distrib (hasFiniteMulSupport_ideleCharacterAt c x) (hasFiniteMulSupport_ideleCharacterAt c' x)]

/-- The value at an idele `x` is the product of the values of the components of `c` at the components of `x`. Almost all
factors are `1` (`hasFiniteMulSupport_ideleCharacterAt`). -/
theorem ideleCharacter_apply (c : WeilGroup k F →ₜ* ℂˣ) (x : Idele k F) :
    ideleCharacter c x = ∏ᶠ v, ideleCharacterAt v c (Idele.toLocal v x) := rfl

/-- The value at an idele that is concentrated at the place `v`. -/
@[simp]
theorem ideleCharacter_ofLocal (c : WeilGroup k F →ₜ* ℂˣ) (x : v.Completionˣ) :
    ideleCharacter c (Idele.ofLocal v x) = ideleCharacterAt v c x := by
  rw [ideleCharacter_apply, finprod_eq_single _ v fun u hu ↦ by rw [Idele.toLocal_ofLocal_of_ne hu, map_one],
    Idele.toLocal_ofLocal_same]

/-- A finite product in `Multiplicative A` is a finite sum in `A`. -/
private theorem finprod_ofAdd {ι A : Type*} [AddCommMonoid A] (f : ι → A) :
    ∏ᶠ i, Multiplicative.ofAdd (f i) = .ofAdd (∑ᶠ i, f i) := by
  by_cases hf : f.HasFiniteSupport
  · rw [finsum_eq_sum f hf, ofAdd_sum]
    exact finprod_eq_prod (fun i ↦ Multiplicative.ofAdd (f i)) hf
  · rw [finsum_of_infinite_support hf]
    exact finprod_of_infinite_mulSupport (f := fun i ↦ Multiplicative.ofAdd (f i)) hf

/-- **Powers of the degree**: the character `w ↦ z ^ deg(w)` of the Weil group belongs to the character
`x ↦ z ^ (-deg(x))` of the ideles. The sign is negative, because the degree on the Weil group is positive at arithmetic
Frobenius elements, and a uniformizer goes to the value at a geometric one. -/
theorem ideleCharacter_degreeCharacter (z : ℂˣ) (x : Idele k F) :
    ideleCharacter (WeilGroup.degreeCharacter k F z) x = z ^ (-(Idele.degree x).toAdd) := by
  have h (v : Place k F) : ideleCharacterAt v (WeilGroup.degreeCharacter k F z) (Idele.toLocal v x) =
      (zpowersHom ℂˣ z)⁻¹ (.ofAdd (v.completionPlace.ord (Idele.toLocal v x : v.Completion) * v.degree)) := by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion (Idele.toLocal v x))
    rw [ideleCharacterAt_apply _ IsAlgClosed.lift hw, WeilGroup.degreeCharacter_apply,
      degree_weilRestriction_of_mk_eq_weilArtinMap _ hw]
    rfl
  rw [ideleCharacter_apply, finprod_congr h, ← MonoidHom.map_finprod, finprod_ofAdd, ← Idele.degree_eq_finsum]
  · simp
  · exact (eventually_cofinite.1 (Idele.eventually_ord_toLocal_eq_zero x)).subset fun v hv hx ↦ hv (by simp [hx])

/-- **Reciprocity** for a character `c` of the Weil group that extends to a character `f` of the Galois group. -/
private theorem ideleCharacter_rational_of_forall_eq {f : Field.absoluteGaloisGroup F →ₜ* ℂˣ}
    (hf : ∀ w, c w = f (WeilGroup.toGalois k F w)) (a : Fˣ) : ideleCharacter c (Idele.rational k a) = 1 := by
  -- it is enough to consider the image under a homomorphism `e : ℂˣ → ℚ/ℤ`
  refine Additive.ofMul.injective (CharacterModule.eq_zero_of_character_apply fun e ↦ ?_)
  -- the character `χ = e ∘ f` with values in `ℚ/ℤ` has an open kernel
  let r := absoluteGaloisGroupRestrictEquiv F
  let g : AbsoluteGaloisGroup F →ₜ* ℂˣ := f.comp r.symm.toContinuousMonoidHom
  let χ : GaloisCharacter F := e.comp (g : AbsoluteGaloisGroup F →* ℂˣ).toAdditive
  have hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F))) := by
    have : NonarchimedeanGroup (AbsoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
    exact AddSubgroup.isOpen_mono (H₁ := g.ker.toAddSubgroup)
      (fun σ hσ ↦ (congrArg (fun z ↦ e (.ofMul z)) (show g σ.toMul = 1 from hσ)).trans (map_zero e))
      ((g.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)).preimage continuous_toMul)
  have hχf (σ : Field.absoluteGaloisGroup F) : χ (.ofMul (r σ)) = e (.ofMul (f σ)) :=
    congrArg (fun σ ↦ e (.ofMul (f σ))) (r.symm_apply_apply σ)
  choose w hw using fun v : Place k F ↦
    QuotientGroup.mk_surjective (weilArtinMap v.Completion (Idele.toLocal v (Idele.rational k a)))
  let i (v : Place k F) : PlaceEmbedding v := IsAlgClosed.lift
  have hσ (v : Place k F) : (weilToAbsolute v.Completion (w v) : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion (Units.map (algebraMap F v.Completion) a) := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap, Idele.toLocal_rational]
  have key (v : Place k F) : e (.ofMul (ideleCharacterAt v c (Idele.toLocal v (Idele.rational k a)))) =
      -χ (.ofMul (r (decompositionHom (i v) (weilToAbsolute v.Completion (w v))))) := by
    rw [ideleCharacterAt_apply c (i v) (hw v), ofMul_inv, map_neg, hf, toGalois_weilRestriction, hχf]
  have h := (AddMonoidHom.toMultiplicativeRight e).map_finprod
    (hasFiniteMulSupport_ideleCharacterAt c (Idele.rational k a))
  refine Multiplicative.ofAdd.injective (h.trans ((finprod_ofAdd _).trans (congrArg _ ?_)))
  exact (finsum_congr key).trans (by rw [finsum_neg_distrib, finsum_apply_artinMap_eq_zero χ hχ a i hσ, neg_zero])

/-- **Reciprocity**: the character of the ideles that belongs to a character of the Weil group is trivial on `Fˣ`. -/
theorem ideleCharacter_rational (c : WeilGroup k F →ₜ* ℂˣ) (a : Fˣ) : ideleCharacter c (Idele.rational k a) = 1 := by
  obtain ⟨z, f, h⟩ := WeilGroup.exists_eq_zpow_degree_mul c
  have h' := ideleCharacter_rational_of_forall_eq (c := (WeilGroup.degreeCharacter k F z)⁻¹ * c) (f := f)
    (fun w ↦ inv_mul_eq_iff_eq_mul.2 (h w)) a
  have h₀ := ideleCharacter_degreeCharacter z (Idele.rational k a)
  rw [Idele.degree_rational, toAdd_one, neg_zero, zpow_zero] at h₀
  rw [map_mul, map_inv] at h'
  exact h₀ ▸ (inv_mul_eq_one.1 h').symm

/-- **Comparison at almost all places**: a continuous character `χ` of the ideles that is trivial on `Fˣ` belongs to `c`
if, for almost all places `v`, it has the value `c(Φ)` at some uniformizer of `F_v`, where `Φ` is some geometric
Frobenius element at `v`. -/
theorem ideleCharacter_eq_of_eventually {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1)
    (h : ∀ᶠ v : Place k F in cofinite, ∃ (ϖ : v.Completionˣ) (Φ : GeometricFrobenius v),
      v.completionPlace.ord (ϖ : v.Completion) = 1 ∧ χ (Idele.ofLocal v ϖ) = c Φ.element) : ideleCharacter c = χ :=
  Idele.character_ext (fun a ↦ (ideleCharacter_rational c a).trans (hχ a).symm) <|
    ((WeilGroup.eventually_apply_isInertiaElement_eq_one c).and h).mono fun v ⟨hv, ϖ, Φ, hϖ, h⟩ ↦
      ⟨ϖ, hϖ, by rw [ideleCharacter_ofLocal, ideleCharacterAt_eq_zpow hv Φ, hϖ, zpow_one, h]⟩

end Functoriality
