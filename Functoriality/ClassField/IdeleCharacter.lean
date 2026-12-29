/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.FunctionField.Adele
public import Functoriality.Weil.LocalRestriction
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
import Functoriality.ClassField.Reciprocity
import Functoriality.Weil.Character
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.Units

/-!
# The idele characters of the characters of the Weil group

Let `F` be a global function field. Class field theory attaches to a continuous character `c : W_F → ℂˣ` of the Weil
group a character of the ideles of `F` with an open kernel that is trivial on `Fˣ`. Its local component at a place `v`
is `c` composed with the local Artin map. The normalization is geometric: a uniformizer of `F_v` corresponds to a
geometric Frobenius element.

* `ideleCharacter c hc`: the character of the ideles.
* `isOpen_ker_ideleCharacter`, `ideleCharacter_algebraMap`: its kernel is open and contains `Fˣ`.
* `ideleCharacter_eq_of_forall_ne`: its local components.
* `ideleCharacter_eq_one_of_ord_eq_zero`, `ideleCharacter_eq_apply_geometricFrobenius`: its values at the units and at
  the uniformizers of `F_v`, if `c` is trivial on inertia at `v`.

*Construction.* The restriction of `c` to the Weil group of `F_v` factors through the abelianized group, so its inverse,
composed with the arithmetically normalized local Artin map, is a character of `F_vˣ`. The kernel of this character is
open, because `ℂˣ` has no small subgroups. At almost all places it is trivial on the units of the ring of integers,
because `c` is trivial on inertia there (`WeilGroup.finite_setOf_ramified`). So the product over all places is a
character of the ideles with an open kernel. It does not depend on the embeddings of the algebraic closures
(`exists_weilRestriction_eq_conj`).

*Reciprocity.* The character `c` is the product of a power of the degree and of a character of finite order
(`WeilGroup.exists_eq_zpow_degree_mul`). The first factor is trivial on `Fˣ`, because principal divisors have degree
zero, and the second one by the reciprocity law (`finsum_apply_artinMap_eq_zero`).
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension RestrictedProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- On the separable closures, `decompositionHom i` is the restriction along the embedding that `i` induces. -/
private theorem absoluteGaloisGroupRestrictEquiv_decompositionHom {v : Place k F} (i : PlaceEmbedding v)
    (σ : Field.absoluteGaloisGroup v.Completion) :
    absoluteGaloisGroupRestrictEquiv F (decompositionHom i σ) =
      absoluteGaloisGroupMap i.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv v.Completion σ) :=
  ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff i).2 fun x ↦ (apply_decompositionHom_smul i σ x).symm).symm

variable [IsGlobalFunctionField k F]

section Product

open Filter

/-- Local characters with open kernels, almost all trivial on the integral units, have a product with an open kernel. -/
private theorem exists_monoidHom_eq_finprod {A : Type*} [CommGroup A] (f : ∀ v : Place k F, v.Completionˣ →* A)
    (hf : ∀ v, IsOpen ((f v).ker : Set v.Completionˣ))
    (hf' : ∀ᶠ v in cofinite, ∀ x : v.Completionˣ, v.completionPlace.ord (x : v.Completion) = 0 → f v x = 1) :
    ∃ χ : (Adele k F)ˣ →* A, IsOpen (χ.ker : Set (Adele k F)ˣ) ∧
      ∀ x, χ x = ∏ᶠ v, f v (Units.map (Adele.eval v : Adele k F →* v.Completion) x) := by
  have h : ∀ᶠ v in cofinite, ((Submonoid.ofClass v.completionPlace.integers).units : Set v.Completionˣ) ⊆
      (f v).ker := hf'.mono fun v hv x hx ↦ hv x <| by
    have h₁ : 0 ≤ v.completionPlace.ord (x : v.Completion) := (Place.mem_integers_iff_ord_nonneg _).1 hx.1
    have h₂ : 0 ≤ v.completionPlace.ord ((x⁻¹ : v.Completionˣ) : v.Completion) :=
      (Place.mem_integers_iff_ord_nonneg _).1 hx.2
    rw [Units.val_inv_eq_inv_val, Place.ord_inv] at h₂
    omega
  have hfin (x : (Adele k F)ˣ) :
      (fun v ↦ f v (Units.map (Adele.eval v : Adele k F →* v.Completion) x)).HasFiniteMulSupport :=
    eventually_cofinite.1 <| (h.and (RestrictedProduct.unitsEquiv _ x).eventually).mono fun v hv ↦ hv.1 hv.2
  let χ : (Adele k F)ˣ →* A :=
    { toFun x := ∏ᶠ v, f v (Units.map (Adele.eval v : Adele k F →* v.Completion) x)
      map_one' := by simp
      map_mul' x y := by simp only [map_mul, finprod_mul_distrib (hfin x) (hfin y)] }
  -- the kernel contains the open set of the ideles whose components lie in the kernels of the `f v`
  have ho := (RestrictedProduct.isOpen_box hf h).preimage
    (RestrictedProduct.continuous_unitsEquiv fun v ↦ v.isOpen_completionPlace_integers)
  exact ⟨χ, χ.ker.isOpen_of_mem_nhds (g := 1) <| mem_of_superset
    (ho.mem_nhds <| RestrictedProduct.mem_box.2 fun v ↦ one_mem (f v).ker) fun x hx ↦
      finprod_eq_one_of_forall_eq_one <| RestrictedProduct.mem_box.1 hx, fun _ ↦ rfl⟩

/-- If a finite sum of elements `f i` is zero, then the product of their images `e (f i)` is finite and equal to one. -/
private theorem finprod_apply_ofAdd_eq_one {ι A M : Type*} [AddCommMonoid A] [CommMonoid M] (e : Multiplicative A →* M)
    {f : ι → A} (hf : f.HasFiniteSupport) (h : ∑ᶠ i, f i = 0) :
    (fun i ↦ e (.ofAdd (f i))).HasFiniteMulSupport ∧ ∏ᶠ i, e (.ofAdd (f i)) = 1 := by
  have hs : (fun i ↦ e (.ofAdd (f i))).mulSupport ⊆ f.support := fun i hi h ↦ hi (by simp [h])
  refine ⟨hf.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun i hi ↦ hf.mem_toFinset.2 (hs hi), ← map_prod,
    ← ofAdd_sum, ← finsum_eq_sum f hf, h, ofAdd_zero, map_one]

end Product

section LocalComponent

open ClassFieldTheory

variable {c : WeilGroup k F →* ℂˣ} {v : Place k F}

/-- An element of the Weil group of `F_v` that represents the Artin symbol of `x` has degree `ord x`. -/
private theorem weilDegree_eq_ofAdd_ord {x : v.Completionˣ} {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) = weilArtinMap v.Completion x) :
    weilDegree v.Completion w = .ofAdd (v.completionPlace.ord (x : v.Completion)) := by
  rw [← weilDegreeAbelianization_mk, hw, weilDegreeAbelianization_weilArtinMap, Place.normalizedValuation_completion]

/-- If `c` is trivial on inertia at `v`, then it is trivial at the elements of degree zero of the local Weil group. -/
private theorem apply_weilRestriction_eq_one (hv : ∀ w, IsInertiaElement v w → c w = 1) (i : PlaceEmbedding v)
    {w : ClassFieldTheory.WeilGroup v.Completion} (hw : weilDegree v.Completion w = 1) :
    c (weilRestriction i w) = 1 :=
  hv _ ⟨i, w, hw, isWeilRestriction_iff.2 rfl⟩

variable (hc : Continuous c)

/-- The **local component** at `v`: the inverse of `c` on the Weil group of `F_v`, composed with the local Artin map. -/
private noncomputable def ideleCharacterAt (v : Place k F) : v.Completionˣ →ₜ* ℂˣ :=
  ((TopologicalAbelianization.lift (.comp ⟨c, hc⟩ (weilRestriction IsAlgClosed.lift))).comp
    ⟨weilArtinMap v.Completion, continuous_weilArtinMap v.Completion⟩)⁻¹

/-- Every embedding `i` gives the same local component, because a conjugation in the Weil group of `F` preserves `c`. -/
private theorem ideleCharacterAt_apply (i : PlaceEmbedding v) {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) = weilArtinMap v.Completion x) :
    ideleCharacterAt hc v x = (c (weilRestriction i w))⁻¹ := by
  obtain ⟨u, hu⟩ := exists_weilRestriction_eq_conj IsAlgClosed.lift i
  obtain ⟨w', hw', h⟩ := hu w
  rw [h, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  refine congrArg Inv.inv (.trans ?_ (TopologicalAbelianization.lift_mk (.comp ⟨c, hc⟩ (weilRestriction _)) w'))
  rw [hw', hw]
  rfl

/-- If `c` is trivial on inertia at `v`, then the local component is trivial on the integral units. -/
private theorem ideleCharacterAt_eq_one (hv : ∀ w, IsInertiaElement v w → c w = 1) {x : v.Completionˣ}
    (hx : v.completionPlace.ord (x : v.Completion) = 0) : ideleCharacterAt hc v x = 1 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  rw [ideleCharacterAt_apply hc IsAlgClosed.lift hw, apply_weilRestriction_eq_one hv, inv_one]
  rw [weilDegree_eq_ofAdd_ord hw, hx, ofAdd_zero]

/-- **Reciprocity**: the product of the local components is trivial on `Fˣ`. -/
private theorem finprod_ideleCharacterAt_eq_one (a : Fˣ) :
    ∏ᶠ v : Place k F, ideleCharacterAt hc v (Units.map (algebraMap F v.Completion) a) = 1 := by
  have hF := IsGlobalFunctionField.isFunctionField k F
  let i (v : Place k F) : PlaceEmbedding v := IsAlgClosed.lift
  choose w hw using fun v : Place k F ↦
    QuotientGroup.mk_surjective (weilArtinMap v.Completion (Units.map (algebraMap F v.Completion) a))
  have hσ (v : Place k F) : (weilToAbsolute v.Completion (w v) : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion (Units.map (algebraMap F v.Completion) a) := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  -- the powers of the degree have the product one, by the product formula
  obtain ⟨z, e, χ, hχ, h⟩ := WeilGroup.exists_eq_zpow_degree_mul hc
  obtain ⟨h₁, h₁'⟩ := finprod_apply_ofAdd_eq_one (zpowersHom ℂˣ z)
    ((Place.finite_setOf_ord_ne_zero hF (a : F)).subset fun v hv ha ↦ hv (by simp [ha]))
      (Divisor.finsum_ord_mul_degree hF a)
  -- the values of the character of finite order have the product one, by Artin reciprocity
  obtain ⟨h₂, h₂'⟩ := finprod_apply_ofAdd_eq_one e
    (hasFiniteSupport_apply_artinMap χ hχ a (fun v ↦ (i v).restrictSeparableClosure) hσ)
      (finsum_apply_artinMap_eq_zero χ hχ a _ hσ)
  rw [finprod_congr fun v ↦ (ideleCharacterAt_apply hc (i v) (hw v)).trans (congrArg _ ?_), finprod_inv_distrib,
    finprod_mul_distrib h₁ h₂, h₁', h₂', mul_one, inv_one]
  rw [h, toGalois_weilRestriction, absoluteGaloisGroupRestrictEquiv_decompositionHom, degree_weilRestriction,
    weilDegree_eq_ofAdd_ord (hw v), Units.coe_map, MonoidHom.coe_ofClass, Place.algebraMap_completion,
    Place.ord_completionEmbedding, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_comm (v.degree : ℤ), zpowersHom_apply,
    toAdd_ofAdd]

end LocalComponent

/-- **Class field theory for the characters of the Weil group**: a continuous character `c` of the Weil group of `F`
with values in `ℂˣ` gives a character of the ideles that has an open kernel and is trivial on `Fˣ`. At an idele that is
concentrated at a place `v` it has the value of `c` at the inverse of the arithmetic Artin symbol. -/
theorem exists_ideleCharacter {c : WeilGroup k F →* ℂˣ} (hc : Continuous c) :
    ∃ χ : (Adele k F)ˣ →* ℂˣ, IsOpen (χ.ker : Set (Adele k F)ˣ) ∧
      (∀ a : Fˣ, χ (Units.map (algebraMap F (Adele k F)) a) = 1) ∧
      ∀ (v : Place k F) (x : (Adele k F)ˣ), (∀ u ≠ v, Adele.eval u (x : Adele k F) = 1) →
        ∀ (i : PlaceEmbedding v) (w : ClassFieldTheory.WeilGroup v.Completion),
          (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
            ClassFieldTheory.weilArtinMap v.Completion (Units.map (Adele.eval v : Adele k F →* v.Completion) x) →
          χ x = (c (weilRestriction i w))⁻¹ := by
  obtain ⟨χ, hχ, h⟩ := exists_monoidHom_eq_finprod (fun v ↦ (ideleCharacterAt hc v : v.Completionˣ →* ℂˣ))
    (fun v ↦ (ideleCharacterAt hc v).isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ))
      ((Filter.eventually_cofinite.2 (WeilGroup.finite_setOf_ramified hc)).mono fun v hv _ ↦
        ideleCharacterAt_eq_one hc hv)
  refine ⟨χ, hχ, fun a ↦ ?_, fun v x hx i w hw ↦ ?_⟩
  · refine (h _).trans (.trans (finprod_congr fun v ↦ ?_) (finprod_ideleCharacterAt_eq_one hc a))
    exact congrArg (ideleCharacterAt hc v) (Units.ext ((Adele.eval v).commutes a))
  · refine (h x).trans ((finprod_eq_single _ v fun u hu ↦ ?_).trans (ideleCharacterAt_apply hc i hw))
    exact (congrArg (ideleCharacterAt hc u) (Units.ext (hx u hu))).trans (map_one _)

/-- The **character of the ideles** that belongs to a continuous character of the Weil group. -/
noncomputable def ideleCharacter (c : WeilGroup k F →* ℂˣ) (hc : Continuous c) : (Adele k F)ˣ →* ℂˣ :=
  (exists_ideleCharacter hc).choose

variable {c : WeilGroup k F →* ℂˣ} (hc : Continuous c)

theorem isOpen_ker_ideleCharacter : IsOpen ((ideleCharacter c hc).ker : Set (Adele k F)ˣ) :=
  (exists_ideleCharacter hc).choose_spec.1

/-- **Reciprocity**: the character of the ideles is trivial on `Fˣ`. -/
theorem ideleCharacter_algebraMap (a : Fˣ) : ideleCharacter c hc (Units.map (algebraMap F (Adele k F)) a) = 1 :=
  (exists_ideleCharacter hc).choose_spec.2.1 a

/-- **The local components**: at an idele `x` that is concentrated at the place `v`, the character has the value
`c(w)⁻¹` for every element `w` of the Weil group of `F_v` that represents the arithmetic Artin symbol of `x`. -/
theorem ideleCharacter_eq_of_forall_ne {v : Place k F} {x : (Adele k F)ˣ}
    (hx : ∀ u ≠ v, Adele.eval u (x : Adele k F) = 1) (i : PlaceEmbedding v)
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion (Units.map (Adele.eval v : Adele k F →* v.Completion) x)) :
    ideleCharacter c hc x = (c (weilRestriction i w))⁻¹ :=
  (exists_ideleCharacter hc).choose_spec.2.2 v x hx i w hw

/-- If `c` is trivial on inertia at `v`, then the character of the ideles is trivial on the units of the ring of
integers at `v`. -/
theorem ideleCharacter_eq_one_of_ord_eq_zero {v : Place k F} (hv : ∀ w, IsInertiaElement v w → c w = 1)
    {x : (Adele k F)ˣ} (hx : ∀ u ≠ v, Adele.eval u (x : Adele k F) = 1)
    (h : v.completionPlace.ord (Adele.eval v (x : Adele k F)) = 0) : ideleCharacter c hc x = 1 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective
    (ClassFieldTheory.weilArtinMap v.Completion (Units.map (Adele.eval v : Adele k F →* v.Completion) x))
  rw [ideleCharacter_eq_of_forall_ne hc hx IsAlgClosed.lift hw, ← ideleCharacterAt_apply hc _ hw]
  exact ideleCharacterAt_eq_one hc hv h

/-- If `c` is trivial on inertia at `v`, then the character of the ideles has the value `c(Φ)` at a uniformizer of
`F_v`, for every geometric Frobenius element `Φ` at `v`. -/
theorem ideleCharacter_eq_apply_geometricFrobenius {v : Place k F} (hv : ∀ w, IsInertiaElement v w → c w = 1)
    {x : (Adele k F)ˣ} (hx : ∀ u ≠ v, Adele.eval u (x : Adele k F) = 1)
    (h : v.completionPlace.ord (Adele.eval v (x : Adele k F)) = 1) (Φ : GeometricFrobenius v) :
    ideleCharacter c hc x = c Φ.element := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective
    (ClassFieldTheory.weilArtinMap v.Completion (Units.map (Adele.eval v : Adele k F →* v.Completion) x))
  -- the product of the Frobenius element and `w` has degree zero
  have hd : ClassFieldTheory.weilDegree v.Completion (Φ.localElement * w) = 1 := by
    rw [map_mul, Φ.weilDegree_localElement, weilDegree_eq_ofAdd_ord hw, ← ofAdd_add]
    exact congrArg (fun n : ℤ ↦ Multiplicative.ofAdd (-1 + n)) h
  have hΦ := apply_weilRestriction_eq_one hv Φ.embedding hd
  rw [map_mul, map_mul, isWeilRestriction_iff.1 Φ.isWeilRestriction] at hΦ
  rw [ideleCharacter_eq_of_forall_ne hc hx Φ.embedding hw, inv_eq_of_mul_eq_one_left hΦ]

end Functoriality
