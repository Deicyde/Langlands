/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.GroupTheory.Coset.Basic

/-!
# The Hecke algebra of a factor of a group

Let `𝒢` be the product of a group `A` and another group, and let the subgroup `K` of `𝒢` be the product of a subgroup of
`A` and a subgroup of the other factor. Then the Hecke algebra of the factor of `K` in `A` embeds in the Hecke algebra
of `K`. In Theorem 4.4 of the paper this is used for `A = G(F_u)` and `𝒢 = G(𝔸)`, see
`Functoriality.Hecke.LocalAlgebra`.

In `IsProductAlong i p K` the homomorphism `i : A → 𝒢` is a section of `p : 𝒢 → A` whose image commutes with the kernel
of `p`, and `K` contains `i (p g)` for each of its elements `g`. So `𝒢` is the product of `A` and `ker p`, and `K` is
the product of its factor `K.comap i` and a subgroup of `ker p`.

* `IsProductAlong.heckeAlgHom` is the homomorphism from the Hecke algebra of the factor to the Hecke algebra of `K`. It
  is injective and sends the double coset of `a` to the double coset of `i a` (`heckeAlgHom_indicatorDoubleCoset`). On
  vectors fixed by `K` a Hecke function and its image have the same operator (`heckeOp_heckeAlgHom`). If the Hecke
  algebra of the factor is commutative, the image is central (`range_heckeAlgHom_le_center`).
* `IsProductAlong.slice` gives the functions `a ↦ F (b * i a)` on `A` for a Hecke function `F` of level `K` and an
  element `b` of `ker p`. They are Hecke functions, and they determine `F`. Convolution of `F` with the image of `f`,
  from the left or from the right, is convolution with `f` in each slice (`slice_heckeAlgHom_mul`,
  `slice_mul_heckeAlgHom`). This is the reason why the image is central, and it replaces the tensor product
  decomposition of the Hecke algebra.

TauCeti has such a homomorphism, and the tensor product decomposition, for the double coset Hecke rings of a product
`G × G'` (`HeckeCosetModule.inlAlgHom`, `HeckeCosetModule.tensorTopAlgEquiv`). There the subgroups have to be
commensurated by the groups. Here `𝒢` need not be given as a product, the elements of the Hecke algebra are functions,
as in the definition of Hecke operators and spherical characters, and `K` can be any subgroup.
-/

@[expose] public section

open Representation Subgroup
open scoped Pointwise

namespace Functoriality

/-- Let `i : A → 𝒢` be a section of `p : 𝒢 → A` whose image commutes with the kernel of `p`, so that `𝒢` is the product
of `A` and `ker p`. A subgroup `K` of `𝒢` is a **product along** `i` and `p` if it contains `i (p g)` for each of its
elements `g`. Then `K` is the product of its factor `K.comap i` in `A` and a subgroup of `ker p`. -/
structure IsProductAlong {A 𝒢 : Type*} [Group A] [Group 𝒢] (i : A →* 𝒢) (p : 𝒢 →* A) (K : Subgroup 𝒢) : Prop where
  /-- The homomorphism `i` is a section of `p`. -/
  leftInverse (a : A) : p (i a) = a
  /-- The image of `i` commutes with the kernel of `p`. -/
  commute (a : A) (b : 𝒢) : p b = 1 → Commute (i a) b
  /-- The group `K` contains the `A`-components of its elements. -/
  map_map_mem (g : 𝒢) : g ∈ K → i (p g) ∈ K

namespace IsProductAlong

section Algebra

variable {A 𝒢 R : Type*} [Group A] [Group 𝒢] [CommSemiring R] {i : A →* 𝒢} {p : 𝒢 →* A} {K : Subgroup 𝒢}

/-- Every element of `𝒢` is the product of an element of the kernel of `p` and an element of `A`. -/
theorem exists_eq_mul (h : IsProductAlong i p K) (g : 𝒢) : ∃ b a, p b = 1 ∧ g = b * i a :=
  ⟨g * (i (p g))⁻¹, p g, by simp [h.leftInverse], by simp⟩

/-- The group `K` is the product of a subgroup of the kernel of `p` and its factor `K.comap i`. -/
theorem mul_mem_iff (h : IsProductAlong i p K) {b : 𝒢} (hb : p b = 1) {a : A} :
    b * i a ∈ K ↔ b ∈ K ∧ a ∈ K.comap i := by
  refine ⟨fun hba ↦ ?_, fun ⟨hb, ha⟩ ↦ K.mul_mem hb ha⟩
  have ha : i a ∈ K := by simpa [hb, h.leftInverse] using h.map_map_mem _ hba
  exact ⟨by simpa using K.mul_mem hba (K.inv_mem ha), ha⟩

/-- The multiplication of `𝒢` in terms of the two factors. -/
theorem mul_map_mul_mul_map (h : IsProductAlong i p K) (b : 𝒢) {b' : 𝒢} (hb' : p b' = 1) (a a' : A) :
    b * i a * (b' * i a') = b * b' * i (a * a') := by
  rw [map_mul, mul_assoc, ← mul_assoc (i a), (h.commute a b' hb').eq]
  group

/-- The component `g * (i (p g))⁻¹` of `g = b * i a` in the kernel of `p` is `b`. -/
theorem mul_map_mul_inv (h : IsProductAlong i p K) {b : 𝒢} (hb : p b = 1) (a : A) :
    b * i a * (i (p (b * i a)))⁻¹ = b := by
  simp [hb, h.leftInverse]

/-- The map from the cosets of the factor to the cosets of `K`. -/
private noncomputable def cosetMap (i : A →* 𝒢) (K : Subgroup 𝒢) (q : A ⧸ K.comap i) : 𝒢 ⧸ K := i q.out

/-- The map on cosets sends the coset of `a` to the coset of `i a`. -/
private theorem cosetMap_mk (a : A) : cosetMap i K a = i a := by
  obtain ⟨⟨k, hk⟩, ha⟩ := QuotientGroup.mk_out_eq_mul (K.comap i) a
  rw [cosetMap, ha, map_mul, QuotientGroup.eq]
  simpa using hk

/-- The map on cosets is injective. -/
private theorem cosetMap_injective : Function.Injective (cosetMap i K) := fun q q' h ↦ by
  induction q using QuotientGroup.induction_on with | H a
  induction q' using QuotientGroup.induction_on with | H a'
  rw [cosetMap_mk, cosetMap_mk, QuotientGroup.eq] at h
  exact QuotientGroup.eq.2 (by simpa using h)

/-- The coset of `b * i a` for `b` in `K` is the coset of `i a`. -/
private theorem cosetMap_eq (h : IsProductAlong i p K) {b : 𝒢} (hb : p b = 1) (hbK : b ∈ K) (a : A) :
    cosetMap i K a = (b * i a : 𝒢) := by
  rw [cosetMap_mk, ← (h.commute a b hb).eq, QuotientGroup.eq]
  simpa using hbK

/-- A sum over the cosets of `K` is a sum over the cosets of its factor in `A`, if its terms vanish at `b * i a` for
each `b` in the kernel of `p` that is not in `K`. -/
private theorem finsum_out_eq (h : IsProductAlong i p K) {M : Type*} [AddCommMonoid M] {Φ : 𝒢 → M}
    (hΦ : ∀ g, ∀ k ∈ K, Φ (g * k) = Φ g) (hK : ∀ b a, p b = 1 → Φ (b * i a) ≠ 0 → b ∈ K) :
    ∑ᶠ q : 𝒢 ⧸ K, Φ q.out = ∑ᶠ q : A ⧸ K.comap i, Φ (i q.out) := by
  calc ∑ᶠ q : 𝒢 ⧸ K, Φ q.out = ∑ᶠ q ∈ Set.range (cosetMap i K), Φ q.out := by
        rw [← finsum_mem_univ]
        refine finsum_mem_inter_support_eq' _ _ _ fun q hq ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
        obtain ⟨b, a, hb, hg⟩ := h.exists_eq_mul q.out
        rw [Function.mem_support, hg] at hq
        exact ⟨a, by rw [h.cosetMap_eq hb (hK b a hb hq), ← hg, QuotientGroup.out_eq']⟩
    _ = ∑ᶠ q : A ⧸ K.comap i, Φ (i q.out) := by
        rw [finsum_mem_range cosetMap_injective]
        exact finsum_congr fun q ↦ QuotientGroup.apply_out_mk hΦ _

/-! #### The slices of a Hecke function -/

/-- The **slice** of a Hecke function `F` of level `K` through `g`: the function `a ↦ F (b * i a)` on `A`, where
`b = g * (i (p g))⁻¹` is the component of `g` in the kernel of `p`. It is a Hecke function for the factor of `K`. -/
def slice (h : IsProductAlong i p K) (g : 𝒢) :
    K.HeckeFunctionAlgebra R →ₗ[R] (K.comap i).HeckeFunctionAlgebra R where
  toFun F := ⟨fun a ↦ F (g * (i (p g))⁻¹ * i a), by
    obtain ⟨b, a₀, hb, rfl⟩ := h.exists_eq_mul g
    simp only [h.mul_map_mul_inv hb]
    refine isHeckeFunction_iff.2 ⟨?_, fun a k hk ↦ ⟨?_, ?_⟩⟩
    · refine .of_finite_image (f := fun q ↦ ((b * i q.out : 𝒢) : 𝒢 ⧸ K))
        (F.isHeckeFunction.finite_support.subset ?_) fun q _ q' _ hq ↦
          cosetMap_injective (QuotientGroup.eq.2 (by simpa [mul_assoc] using QuotientGroup.eq.1 hq))
      rintro _ ⟨q, hq, rfl⟩
      rwa [Set.mem_ofPred_eq, F.apply_out]
    · rw [i.map_mul, ← mul_assoc, ← (h.commute k b hb).eq, mul_assoc, F.isHeckeFunction.mul_left _ hk]
    · rw [i.map_mul, ← mul_assoc, F.isHeckeFunction.mul_right _ hk]⟩
  map_add' F F' := by ext a; simp
  map_smul' c F := by ext a; simp

/-- The slice through an element `b` of the kernel of `p` is the function `a ↦ F (b * i a)`. -/
theorem slice_apply (h : IsProductAlong i p K) {b : 𝒢} (hb : p b = 1) (F : K.HeckeFunctionAlgebra R) (a : A) :
    h.slice b F a = F (b * i a) := by
  change F (b * (i (p b))⁻¹ * i a) = _
  simp [hb]

/-- The slice through `g` depends only on the component of `g` in the kernel of `p`. -/
theorem slice_mul_map (h : IsProductAlong i p K) (g : 𝒢) (a : A) (F : K.HeckeFunctionAlgebra R) :
    h.slice (g * i a) F = h.slice g F := by
  obtain ⟨b, a₀, hb, rfl⟩ := h.exists_eq_mul g
  ext a'
  change F (b * i a₀ * i a * (i (p (b * i a₀ * i a)))⁻¹ * i a') = F (b * i a₀ * (i (p (b * i a₀)))⁻¹ * i a')
  rw [mul_assoc b, ← i.map_mul, h.mul_map_mul_inv hb, h.mul_map_mul_inv hb]

/-- The slices through `g` and `k * g` are equal for `k` in `K`. -/
theorem slice_mul_left (h : IsProductAlong i p K) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) (F : K.HeckeFunctionAlgebra R) :
    h.slice (k * g) F = h.slice g F := by
  obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul g
  obtain ⟨b', a', hb', rfl⟩ := h.exists_eq_mul k
  ext a''
  rw [h.mul_map_mul_mul_map _ hb, slice_mul_map, slice_mul_map, h.slice_apply (by simp [hb, hb']), h.slice_apply hb,
    mul_assoc, F.isHeckeFunction.mul_left _ ((h.mul_mem_iff hb').1 hk).1]

/-- The slices through `g` and `g * k` are equal for `k` in `K`. -/
theorem slice_mul_right (h : IsProductAlong i p K) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) (F : K.HeckeFunctionAlgebra R) :
    h.slice (g * k) F = h.slice g F := by
  obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul g
  obtain ⟨b', a', hb', rfl⟩ := h.exists_eq_mul k
  ext a''
  rw [h.mul_map_mul_mul_map _ hb', slice_mul_map, slice_mul_map, h.slice_apply (by simp [hb, hb']), h.slice_apply hb,
    mul_assoc, ← (h.commute a'' b' hb').eq, ← mul_assoc, F.isHeckeFunction.mul_right _ ((h.mul_mem_iff hb').1 hk).1]

/-- A Hecke function of level `K` is determined by its slices. -/
theorem ext_slice (h : IsProductAlong i p K) {F F' : K.HeckeFunctionAlgebra R}
    (hF : ∀ b, p b = 1 → h.slice b F = h.slice b F') : F = F' := by
  ext g
  obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul g
  rw [← h.slice_apply hb, ← h.slice_apply hb, hF b hb]

/-! #### The homomorphism between the Hecke algebras -/

open scoped Classical in
/-- The value at `b * i a` of the function on `𝒢` attached to a function `f` on `A`. -/
private theorem lift_mul (h : IsProductAlong i p K) (f : A → R) {b : 𝒢} (hb : p b = 1) (a : A) :
    (if b * i a * (i (p (b * i a)))⁻¹ ∈ K then f (p (b * i a)) else 0) = if b ∈ K then f a else 0 := by
  simp [hb, h.leftInverse]

open scoped Classical in
/-- The function on `𝒢` attached to a Hecke function on `A`, as a Hecke function. -/
private noncomputable def lift (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) :
    K.HeckeFunctionAlgebra R :=
  ⟨fun g ↦ if g * (i (p g))⁻¹ ∈ K then f (p g) else 0, by
    have hf := f.isHeckeFunction
    refine isHeckeFunction_iff.2 ⟨(hf.finite_support.image (cosetMap i K)).subset fun q hq ↦ ?_, fun g k hk ↦ ?_⟩
    · obtain ⟨b, a, hb, hg⟩ := h.exists_eq_mul q.out
      rw [Set.mem_ofPred_eq, hg, h.lift_mul f hb] at hq
      obtain ⟨hbK, ha⟩ := ite_ne_right_iff.1 hq
      exact ⟨a, by rwa [Set.mem_ofPred_eq, f.apply_out], by rw [h.cosetMap_eq hb hbK, ← hg, QuotientGroup.out_eq']⟩
    · obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul g
      obtain ⟨b', a', hb', rfl⟩ := h.exists_eq_mul k
      obtain ⟨hbK, ha⟩ := (h.mul_mem_iff hb').1 hk
      have hbb : p (b' * b) = 1 ∧ p (b * b') = 1 := by simp [hb, hb']
      rw [h.mul_map_mul_mul_map _ hb, h.mul_map_mul_mul_map _ hb', h.lift_mul f hbb.1, h.lift_mul f hbb.2,
        h.lift_mul f hb, hf.mul_left a ha, hf.mul_right a ha, K.mul_mem_cancel_left hbK, K.mul_mem_cancel_right hbK]
      exact ⟨rfl, rfl⟩⟩

open scoped Classical in
/-- The slices of the function attached to `f` are `f` and `0`. -/
private theorem slice_lift (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) {b : 𝒢}
    (hb : p b = 1) : h.slice b (h.lift f) = if b ∈ K then f else 0 := by
  ext a
  rw [slice_apply h hb]
  refine (h.lift_mul f hb a).trans ?_
  split_ifs <;> simp

/-- The function attached to `f` restricts to `f` on `A`. -/
private theorem lift_map (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) (a : A) :
    h.lift f (i a) = f a := by
  have ha := h.lift_mul f (map_one p) a
  rwa [ite_eq_left K.one_mem, one_mul] at ha

/-- The function attached to `f` vanishes at `b * i a` for each `b` in the kernel of `p` that is not in `K`. -/
private theorem mem_of_lift_ne_zero (h : IsProductAlong i p K) {f : (K.comap i).HeckeFunctionAlgebra R} {b : 𝒢}
    (hb : p b = 1) {a : A} (hne : h.lift f (b * i a) ≠ 0) : b ∈ K := by
  by_contra hbK
  exact hne ((h.lift_mul f hb a).trans (ite_eq_right hbK))

/-- Convolution from the left with the function attached to `f` is convolution with `f` in each slice. -/
private theorem slice_lift_mul (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R)
    (F : K.HeckeFunctionAlgebra R) (g : 𝒢) : h.slice g (h.lift f * F) = f * h.slice g F := by
  obtain ⟨b, a₀, hb, rfl⟩ := h.exists_eq_mul g
  rw [slice_mul_map, slice_mul_map]
  ext a
  rw [h.slice_apply hb, HeckeFunctionAlgebra.mul_apply, HeckeFunctionAlgebra.mul_apply,
    h.finsum_out_eq (Φ := fun g ↦ h.lift f g * F (g⁻¹ * (b * i a))) (fun g k hk ↦ ?_) fun b' a' hb' hne ↦
      h.mem_of_lift_ne_zero hb' (left_ne_zero_of_mul hne)]
  · refine finsum_congr fun q ↦ ?_
    rw [h.lift_map, h.slice_apply hb, i.map_mul, i.map_inv, ← mul_assoc, ← mul_assoc,
      (h.commute q.out b hb).inv_left.eq]
  · rw [(h.lift f).isHeckeFunction.mul_right g hk, mul_inv_rev, mul_assoc, F.isHeckeFunction.mul_left _ (K.inv_mem hk)]

/-- The convolution product after the substitution `y ↦ x * y`. -/
private theorem mul_apply_eq_finsum {G : Type*} [Group G] {K : Subgroup G} (F F' : K.HeckeFunctionAlgebra R) (x : G) :
    (F * F') x = ∑ᶠ q : G ⧸ K, F (x * q.out) * F' q.out⁻¹ := by
  rw [HeckeFunctionAlgebra.mul_apply,
    ← QuotientGroup.finsum_mulLeft_eq x (fun g ↦ F g * F' (g⁻¹ * x)) fun g k hk ↦ ?_]
  · exact finsum_congr fun q ↦ by group
  · rw [F.isHeckeFunction.mul_right g hk, mul_inv_rev, mul_assoc, F'.isHeckeFunction.mul_left _ (K.inv_mem hk)]

/-- Convolution from the right with the function attached to `f` is convolution with `f` in each slice. -/
private theorem slice_mul_lift (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R)
    (F : K.HeckeFunctionAlgebra R) (g : 𝒢) : h.slice g (F * h.lift f) = h.slice g F * f := by
  obtain ⟨b, a₀, hb, rfl⟩ := h.exists_eq_mul g
  rw [slice_mul_map, slice_mul_map]
  ext a
  rw [h.slice_apply hb, mul_apply_eq_finsum, mul_apply_eq_finsum, h.finsum_out_eq
    (Φ := fun g ↦ F (b * i a * g) * h.lift f g⁻¹) (fun g k hk ↦ ?_) fun b' a' hb' hne ↦ ?_]
  · refine finsum_congr fun q ↦ ?_
    rw [← i.map_inv, h.lift_map, h.slice_apply hb, i.map_mul, mul_assoc]
  · rw [← mul_assoc, F.isHeckeFunction.mul_right _ hk, mul_inv_rev,
      (h.lift f).isHeckeFunction.mul_left _ (K.inv_mem hk)]
  · rw [← (h.commute a' b' hb').eq, mul_inv_rev, ← map_inv] at hne
    simpa using h.mem_of_lift_ne_zero (by simp [hb']) (right_ne_zero_of_mul hne)

/-- **The Hecke algebra of a factor.** If `K` is a product along `i` and `p`, the Hecke algebra of its factor in `A`
maps to the Hecke algebra of `K`: a function `f` on `A` goes to the function on `𝒢` with value `f (p g)` where
`g * (i (p g))⁻¹` lies in `K`, and `0` elsewhere. The indicator function of the double coset of `a` goes to that of the
double coset of `i a` (`heckeAlgHom_indicatorDoubleCoset`). -/
noncomputable def heckeAlgHom (h : IsProductAlong i p K) (R : Type*) [CommSemiring R] :
    (K.comap i).HeckeFunctionAlgebra R →ₐ[R] K.HeckeFunctionAlgebra R :=
  open scoped Classical in
  .ofLinearMap
    { toFun f := ⟨fun g ↦ if g * (i (p g))⁻¹ ∈ K then f (p g) else 0, by exact (h.lift f).isHeckeFunction⟩
      map_add' f f' := by
        change h.lift (f + f') = h.lift f + h.lift f'
        exact h.ext_slice fun b hb ↦ by simp only [map_add, h.slice_lift _ hb]; split_ifs <;> simp
      map_smul' c f := by
        change h.lift (c • f) = c • h.lift f
        exact h.ext_slice fun b hb ↦ by simp only [map_smul, h.slice_lift _ hb]; split_ifs <;> simp }
    (by
      classical
      ext g
      obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul g
      refine (h.lift_mul _ hb a).trans ?_
      simp only [HeckeFunctionAlgebra.coe_one, Set.indicator_apply, SetLike.mem_coe, h.mul_mem_iff hb, ite_and,
        Pi.one_apply])
    fun f f' ↦ by
      change h.lift (f * f') = h.lift f * h.lift f'
      exact h.ext_slice fun b hb ↦ by simp only [slice_lift_mul, h.slice_lift _ hb, mul_ite, mul_zero]

open scoped Classical in
/-- The values of the image of a Hecke function `f` on `A`. -/
theorem heckeAlgHom_apply (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) (g : 𝒢) :
    h.heckeAlgHom R f g = if g * (i (p g))⁻¹ ∈ K then f (p g) else 0 := rfl

/-- The image of a Hecke function `f` on `A` restricts to `f` on `A`. -/
@[simp]
theorem heckeAlgHom_apply_map (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) (a : A) :
    h.heckeAlgHom R f (i a) = f a :=
  h.lift_map f a

/-- The Hecke algebra of a factor of `K` embeds in the Hecke algebra of `K`. -/
theorem heckeAlgHom_injective (h : IsProductAlong i p K) : Function.Injective (h.heckeAlgHom R) := fun f f' hf ↦ by
  ext a
  simpa using DFunLike.congr_fun hf (i a)

open scoped Classical in
/-- The slice of the image of `f` through an element `b` of the kernel of `p` is `f` if `b` lies in `K`, and `0`
otherwise. -/
theorem slice_heckeAlgHom (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R) {b : 𝒢}
    (hb : p b = 1) : h.slice b (h.heckeAlgHom R f) = if b ∈ K then f else 0 :=
  h.slice_lift f hb

/-- The slices of a product with the image of `f` from the left are the products of `f` and the slices. -/
theorem slice_heckeAlgHom_mul (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R)
    (F : K.HeckeFunctionAlgebra R) (g : 𝒢) : h.slice g (h.heckeAlgHom R f * F) = f * h.slice g F :=
  h.slice_lift_mul f F g

/-- The slices of a product with the image of `f` from the right are the products of the slices and `f`. -/
theorem slice_mul_heckeAlgHom (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R)
    (F : K.HeckeFunctionAlgebra R) (g : 𝒢) : h.slice g (F * h.heckeAlgHom R f) = h.slice g F * f :=
  h.slice_mul_lift f F g

/-- Convolution from the left with the image of `f` is a sum over the cosets of the factor. -/
theorem heckeAlgHom_mul_apply (h : IsProductAlong i p K) (f : (K.comap i).HeckeFunctionAlgebra R)
    (F : K.HeckeFunctionAlgebra R) (x : 𝒢) :
    (h.heckeAlgHom R f * F) x = ∑ᶠ q : A ⧸ K.comap i, f q.out * F ((i q.out)⁻¹ * x) := by
  obtain ⟨b, a, hb, rfl⟩ := h.exists_eq_mul x
  rw [← h.slice_apply hb, slice_heckeAlgHom_mul, HeckeFunctionAlgebra.mul_apply]
  refine finsum_congr fun q ↦ ?_
  rw [h.slice_apply hb, i.map_mul, i.map_inv, ← mul_assoc, ← mul_assoc, (h.commute q.out b hb).inv_left.eq]

/-- For `b` in the kernel of `p`, the element `b * i a'` lies in the double coset of `i a` if and only if `b` lies in
`K` and `a'` in the double coset of `a`. -/
private theorem mul_mem_doubleCoset_iff (h : IsProductAlong i p K) {b : 𝒢} (hb : p b = 1) (a a' : A) :
    b * i a' ∈ DoubleCoset.doubleCoset (i a) (K : Set 𝒢) K ↔
      b ∈ K ∧ a' ∈ DoubleCoset.doubleCoset a (K.comap i : Set A) (K.comap i) := by
  simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨k₁, h₁, k₂, h₂, hk⟩
    obtain ⟨b₁, a₁, hb₁, rfl⟩ := h.exists_eq_mul k₁
    obtain ⟨b₂, a₂, hb₂, rfl⟩ := h.exists_eq_mul k₂
    obtain ⟨hK₁, ha₁⟩ := (h.mul_mem_iff hb₁).1 h₁
    obtain ⟨hK₂, ha₂⟩ := (h.mul_mem_iff hb₂).1 h₂
    rw [mul_assoc b₁, ← i.map_mul, h.mul_map_mul_mul_map _ hb₂] at hk
    have ha' : a' = a₁ * a * a₂ := by simpa [hb, hb₁, hb₂, h.leftInverse] using congrArg p hk
    rw [ha', mul_left_inj] at hk
    exact ⟨hk ▸ K.mul_mem hK₁ hK₂, a₁, ha₁, a₂, ha₂, ha'⟩
  · rintro ⟨hbK, a₁, h₁, a₂, h₂, rfl⟩
    exact ⟨b * i a₁, K.mul_mem hbK h₁, i a₂, h₂, by simp only [i.map_mul, mul_assoc]⟩

/-- The homomorphism between the Hecke algebras sends the double coset of `a` to the double coset of `i a`. -/
theorem heckeAlgHom_indicatorDoubleCoset (h : IsProductAlong i p K) (a : A)
    [(ConjAct.toConjAct a • K.comap i).IsFiniteRelIndex (K.comap i)]
    [(ConjAct.toConjAct (i a) • K).IsFiniteRelIndex K] :
    h.heckeAlgHom R (HeckeFunctionAlgebra.indicatorDoubleCoset (K.comap i) R a) =
      HeckeFunctionAlgebra.indicatorDoubleCoset K R (i a) := by
  classical
  ext g
  obtain ⟨b, a', hb, rfl⟩ := h.exists_eq_mul g
  refine (h.lift_mul _ hb a').trans ?_
  simp only [HeckeFunctionAlgebra.coe_indicatorDoubleCoset, Set.indicator_apply, h.mul_mem_doubleCoset_iff hb, ite_and,
    Pi.one_apply]

/-- **The operators of the factor.** On a vector fixed by `K`, the image of a Hecke function `f` on `A` acts as `f` does
for the restriction of the representation to `A`. -/
theorem heckeOp_heckeAlgHom (h : IsProductAlong i p K) {V : Type*} [AddCommMonoid V] [Module R V]
    (ρ : Representation R 𝒢 V) (f : (K.comap i).HeckeFunctionAlgebra R) {v : V} (hv : ∀ k ∈ K, ρ k v = v) :
    ρ.heckeOp K (h.heckeAlgHom R f) v = heckeOp (ρ.comp i) (K.comap i) f v := by
  rw [heckeOp_def, heckeOp_def, h.finsum_out_eq (Φ := fun g ↦ h.heckeAlgHom R f g • ρ g v) (fun g k hk ↦ ?_)
    fun b a hb hne ↦ h.mem_of_lift_ne_zero (f := f) hb (left_ne_zero_of_smul hne)]
  · simp
  · rw [(h.heckeAlgHom R f).isHeckeFunction.mul_right g hk, map_mul, mul_apply_eq_comp, hv k hk]

/-- The image of a central Hecke function on `A` is central in the Hecke algebra of `K`. -/
theorem heckeAlgHom_mem_center (h : IsProductAlong i p K) {f : (K.comap i).HeckeFunctionAlgebra R}
    (hf : f ∈ Subalgebra.center R ((K.comap i).HeckeFunctionAlgebra R)) :
    h.heckeAlgHom R f ∈ Subalgebra.center R (K.HeckeFunctionAlgebra R) :=
  Subalgebra.mem_center_iff.2 fun F ↦ h.ext_slice fun b hb ↦ by
    rw [slice_mul_heckeAlgHom, slice_heckeAlgHom_mul, Subalgebra.mem_center_iff.1 hf]

/-- If the Hecke algebra of a factor of `K` is commutative, its image is central in the Hecke algebra of `K`. -/
theorem range_heckeAlgHom_le_center (h : IsProductAlong i p K) [IsMulCommutative ((K.comap i).HeckeFunctionAlgebra R)] :
    (h.heckeAlgHom R).range ≤ Subalgebra.center R (K.HeckeFunctionAlgebra R) := by
  rintro _ ⟨f, rfl⟩
  exact h.heckeAlgHom_mem_center (Subalgebra.mem_center_iff.2 fun f' ↦ mul_comm' f' f)

end Algebra

end IsProductAlong

end Functoriality
