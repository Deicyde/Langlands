/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.Smooth.Points

/-!
# Infinitesimal lifting of homomorphisms from diagonalizable groups

Let `G = Spec H` be a smooth affine group over a ring `R`, and let `D(M)` be the diagonalizable group with the character
group `M`, for example `𝔾ₘ` for `M = ℤ`. Let `S → S'` be a surjective homomorphism of `R`-algebras whose kernel `J` has
square zero. This file proves:

* every homomorphism `D(M) → G` over `S'` lifts to a homomorphism over `S` (`IsHomPoint.exists_coeffMap_eq`);
* two homomorphisms over `S` with the same reduction to `S'` are conjugate by a point of `G(S)` with trivial reduction.
  More generally, a point of `G(S')` that conjugates the reductions lifts to a point of `G(S)` that conjugates the
  homomorphisms (`IsHomPoint.exists_conj_eq`).

`Functoriality.Group.DiagonalizableLift` deduces the same statements for complete rings. The declarations are in the
namespace `Functoriality.DiagonalizableLift`, because they serve only this purpose.

## Homomorphisms as points

The coordinate ring of `D(M)` over `S` is the group algebra `S[M]`. So a morphism of schemes `D(M) → G` over `S` is a
point of `G` over `S[M]`, an element of the group `G(S[M])`. A homomorphism `α : M →* L` of character groups gives a
homomorphism `D(L) → D(M)`, and the composition with it is the homomorphism `push α : G(S[M]) → G(S[L])`. The base
change along `σ : S → S'` is `coeffMap M σ : G(S[M]) → G(S'[M])`. A morphism `f` is a homomorphism of groups if the
equation `f (x * y) = f x * f y` holds in the group `G(S[M × M])` (`IsHomPoint`).

## The proof

The obstructions are cohomology classes of `D(M)` with values in representations. They vanish because `D(M)` is linearly
reductive, which means that functions on `D(M)` have an invariant mean, the coefficient at the trivial character. We
apply the mean directly to points of `G`, so cocycles do not occur.

Let `K` be a commutative group with a homomorphism `π : K →* M`. It gives a homomorphism `D(M) → D(K)`, so `D(M)` acts
on `D(K)` by translations. The mean of a function `p` in `S[K]` over these translations is the part of `p` that is
supported on the kernel of `π`. This is not multiplicative in `p`. But it is multiplicative on the functions that are
invariant modulo `J`, because their coefficients outside the kernel lie in `J`, and the product of two such coefficients
vanishes. So a point of `G` over `S[K]` that is invariant modulo `J` has a mean, which is again a point of `G` over
`S[K]`, and the mean of a product of such points is the product of the means (`IsMean.mul`).

* *Existence.* By smoothness the given homomorphism lifts to a morphism `g`. Let `v x` be the mean of
  `g (x * y) * (g y)⁻¹` over `y`. It has the right reduction, and `v (x * y) = v x * v y` follows if one takes the means
  over `z` in the identity `g (x * y * z) * (g z)⁻¹ = (g (x * y * z) * (g (y * z))⁻¹) * (g (y * z) * (g z)⁻¹)`.
* *Conjugacy.* Let `f` and `g` be homomorphisms with the same reduction, and let `v` be the mean of `g y * (f y)⁻¹` over
  `y`, a point of `G(S)`. Then `g x * v * (f x)⁻¹ = v` follows if one takes the means over `y` in the identity
  `g x * (g y * (f y)⁻¹) * (f x)⁻¹ = g (x * y) * (f (x * y))⁻¹`.

## References

* [SGA3] M. Demazure, A. Grothendieck, *Schémas en groupes*, Exposé IX, Théorème 3.6.
-/

@[expose] public section

open WithConv

namespace Functoriality.DiagonalizableLift

/-! ### The mean of a function -/

section Mean

variable {R S S' K L M : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
  [CommGroup K] [CommGroup L] [CommGroup M]

/-- The part of an element of `S[K]` that is supported on the kernel of `π`. -/
private noncomputable def kerPart (S : Type*) [CommRing S] (π : K →* M) : MonoidAlgebra S K →+ MonoidAlgebra S K :=
  open Classical in
  { toFun p := .ofCoeff (p.coeff.filter fun k ↦ π k = 1)
    map_zero' := by ext; simp [Finsupp.filter_apply]
    map_add' p q := by ext; simp [Finsupp.filter_apply, ite_add_ite] }

/-- The coefficients of `kerPart S π p`. -/
private theorem coeff_kerPart [DecidableEq M] (π : K →* M) (p : MonoidAlgebra S K) (k : K) :
    (kerPart S π p).coeff k = if π k = 1 then p.coeff k else 0 := by
  simp [kerPart, Finsupp.filter_apply]

/-- `kerPart` keeps the elements of the kernel of `π` and kills the other elements of `K`. -/
private theorem kerPart_single [DecidableEq M] (π : K →* M) (k : K) (s : S) :
    kerPart S π (.single k s) = if π k = 1 then .single k s else 0 := by
  classical
  ext l
  rw [coeff_kerPart]
  by_cases h : k = l
  · subst h; split_ifs <;> simp
  · split_ifs <;> simp [h]

/-- `kerPart` is compatible with homomorphisms over `M`. -/
private theorem kerPart_mapDomain {α : K →* L} {π : K →* M} {ρ : L →* M} (h : ∀ k, ρ (α k) = π k)
    (p : MonoidAlgebra S K) :
    kerPart S ρ (MonoidAlgebra.mapDomainAlgHom S S α p) = MonoidAlgebra.mapDomainAlgHom S S α (kerPart S π p) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single k r => by_cases hk : π k = 1 <;> simp [kerPart_single, h, hk]

/-- The image of `kerPart S π p` only depends on the values of the homomorphism on the kernel of `π`. -/
private theorem mapDomain_kerPart_congr {α β : K →* L} {π : K →* M} (h : ∀ k, π k = 1 → α k = β k)
    (p : MonoidAlgebra S K) :
    MonoidAlgebra.mapDomainAlgHom S S α (kerPart S π p) = MonoidAlgebra.mapDomainAlgHom S S β (kerPart S π p) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | single k r => by_cases hk : π k = 1 <;> simp [kerPart_single, hk, h]

/-- `kerPart` is compatible with maps of the coefficients. -/
private theorem mapAlgHom_kerPart (σ : S →ₐ[R] S') (π : K →* M) (p : MonoidAlgebra S K) :
    MonoidAlgebra.mapAlgHom K σ (kerPart S π p) = kerPart S' π (MonoidAlgebra.mapAlgHom K σ p) := by
  classical
  ext k
  simp [coeff_kerPart, apply_ite σ]

/-- The elements of `S[K]` whose coefficients outside the kernel of `π` lie in the ideal `J`. -/
private def constModulo (R : Type*) [CommRing R] [Algebra R S] (J : Ideal S) (π : K →* M) :
    Subalgebra R (MonoidAlgebra S K) where
  carrier := {p | ∀ k, π k ≠ 1 → p.coeff k ∈ J}
  add_mem' hp hq k hk := by simpa using add_mem (hp k hk) (hq k hk)
  mul_mem' {p q} hp hq k hk := by
    rw [MonoidAlgebra.coeff_mul_apply_left]
    refine sum_mem fun l _ ↦ ?_
    by_cases hl : π l = 1
    · exact J.mul_mem_left _ (hq _ (by simpa [hl] using hk))
    · exact J.mul_mem_right _ (hp _ hl)
  algebraMap_mem' r k hk := by
    have : (1 : K) ≠ k := fun h ↦ hk (by simp [← h])
    simp [MonoidAlgebra.coe_algebraMap, this]

/-- `constModulo` is compatible with homomorphisms over `M`. -/
private theorem mapDomain_mem_constModulo {J : Ideal S} {α : K →* L} {π : K →* M} {ρ : L →* M}
    (h : ∀ k, ρ (α k) = π k) {p : MonoidAlgebra S K} (hp : p ∈ constModulo R J π) :
    MonoidAlgebra.mapDomainAlgHom R S α p ∈ constModulo R J ρ := by
  classical
  intro l hl
  simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]
  refine sum_mem fun k _ ↦ ?_
  by_cases hk : α k = l
  · simpa [hk] using hp k (by rwa [← h, hk])
  · simp [hk]

/-- If `J ^ 2 = 0`, then taking the part supported on the kernel of `π` is an algebra homomorphism on the elements that
are constant modulo `J`, because the product of two coefficients outside the kernel vanishes. -/
private noncomputable def kerPartAlgHom {J : Ideal S} (hJ : J * J = ⊥) (π : K →* M) :
    constModulo R J π →ₐ[R] MonoidAlgebra S K where
  toFun p := kerPart S π p
  map_zero' := map_zero _
  map_add' p q := map_add _ _ _
  map_one' := by classical simp [MonoidAlgebra.one_def, kerPart_single]
  commutes' r := by classical simp [MonoidAlgebra.coe_algebraMap, kerPart_single]
  map_mul' := by
    classical
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    ext k
    have h : (kerPart S π p).coeff.support ⊆ p.coeff.support := by
      intro l hl
      simp only [Finsupp.mem_support_iff, coeff_kerPart] at hl ⊢
      exact fun h ↦ hl (by simp [h])
    rw [coeff_kerPart, MulMemClass.mk_mul_mk, MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left,
      Finsupp.sum_of_support_subset _ h _ (by simp), Finsupp.sum]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : π l = 1
      · simp [coeff_kerPart, hl, hk]
      · have : p.coeff l * q.coeff (l⁻¹ * k) ∈ J * J :=
          Ideal.mul_mem_mul (hp l hl) (hq _ (by simpa [hk] using hl))
        simpa [coeff_kerPart, hl, hJ] using this
    · refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
      by_cases hl : π l = 1 <;> simp [coeff_kerPart, hl, hk]

end Mean

variable {R S S' H K L M : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
  [CommRing H] [HopfAlgebra R H] [CommGroup K] [CommGroup L] [CommGroup M]

/-! ### Points over group algebras -/

/-- The homomorphism `G(S[K]) → G(S[L])` that `α : K →* L` induces: the composition of morphisms `D(K) → G` with the
homomorphism `D(L) → D(K)`. -/
noncomputable def push (α : K →* L) :
    WithConv (H →ₐ[R] MonoidAlgebra S K) →* WithConv (H →ₐ[R] MonoidAlgebra S L) :=
  AlgHom.mapValue (MonoidAlgebra.mapDomainAlgHom R S α)

/-- The homomorphism `G(S[K]) → G(S'[K])` that `σ : S →ₐ[R] S'` induces: the base change of morphisms `D(K) → G`. -/
noncomputable def coeffMap (K : Type*) [CommGroup K] (σ : S →ₐ[R] S') :
    WithConv (H →ₐ[R] MonoidAlgebra S K) →* WithConv (H →ₐ[R] MonoidAlgebra S' K) :=
  AlgHom.mapValue (MonoidAlgebra.mapAlgHom K σ)

/-- The homomorphism `G(S) → G(S[M])` that takes a point to the constant morphism `D(M) → G`. -/
noncomputable def constHom (M : Type*) [CommGroup M] : WithConv (H →ₐ[R] S) →* WithConv (H →ₐ[R] MonoidAlgebra S M) :=
  AlgHom.mapValue MonoidAlgebra.singleOneAlgHom

/-- The values of `push α f`. -/
@[simp]
theorem push_apply (α : K →* L) (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) (a : H) :
    (push α f).ofConv a = MonoidAlgebra.mapDomainAlgHom R S α (f.ofConv a) := by
  simp [push, AlgHom.mapValue_apply]

/-- The values of `coeffMap K σ f`. -/
@[simp]
theorem coeffMap_apply (σ : S →ₐ[R] S') (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) (a : H) :
    (coeffMap K σ f).ofConv a = MonoidAlgebra.mapAlgHom K σ (f.ofConv a) := by
  simp [coeffMap, AlgHom.mapValue_apply]

/-- The values of `constHom M x`. -/
@[simp]
theorem constHom_apply (x : WithConv (H →ₐ[R] S)) (a : H) :
    (constHom M x).ofConv a = MonoidAlgebra.single 1 (x.ofConv a) := by
  simp [constHom, AlgHom.mapValue_apply]

/-- `push` of the identity is the identity. -/
theorem push_id (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) : push (MonoidHom.id K) f = f := by
  rw [push, MonoidAlgebra.mapDomainAlgHom_id, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- `push` is functorial. -/
theorem push_push {N : Type*} [CommGroup N] (β : L →* N) (α : K →* L) (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) :
    push β (push α f) = push (β.comp α) f := by
  rw [push, push, push, AlgHom.mapValue_mapValue, MonoidAlgebra.mapDomainAlgHom_comp]

/-- `coeffMap` is functorial. -/
theorem coeffMap_coeffMap {S'' : Type*} [CommRing S''] [Algebra R S''] (τ : S' →ₐ[R] S'') (σ : S →ₐ[R] S')
    (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) : coeffMap K τ (coeffMap K σ f) = coeffMap K (τ.comp σ) f := by
  rw [coeffMap, coeffMap, coeffMap, AlgHom.mapValue_mapValue, MonoidAlgebra.mapRangeAlgHom_comp]

/-- `push` and `coeffMap` commute. -/
theorem coeffMap_push (σ : S →ₐ[R] S') (α : K →* L) (f : WithConv (H →ₐ[R] MonoidAlgebra S K)) :
    coeffMap L σ (push α f) = push α (coeffMap K σ f) := by
  have h : (MonoidAlgebra.mapAlgHom L σ).comp (MonoidAlgebra.mapDomainAlgHom R S α) =
      (MonoidAlgebra.mapDomainAlgHom R S' α).comp (MonoidAlgebra.mapAlgHom K σ) := by
    ext <;> simp
  rw [push, push, coeffMap, coeffMap, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, h]

/-- Constant morphisms stay constant with the same value under `push`. -/
theorem push_constHom (α : K →* L) (x : WithConv (H →ₐ[R] S)) : push α (constHom K x) = constHom L x := by
  have h : (MonoidAlgebra.mapDomainAlgHom R S α).comp MonoidAlgebra.singleOneAlgHom =
      MonoidAlgebra.singleOneAlgHom := by
    ext
    simp
  rw [push, constHom, constHom, AlgHom.mapValue_mapValue, h]

/-- Constant morphisms are compatible with base change. -/
theorem coeffMap_constHom (σ : S →ₐ[R] S') (x : WithConv (H →ₐ[R] S)) :
    coeffMap M σ (constHom M x) = constHom M (AlgHom.mapValue σ x) := by
  have h : (MonoidAlgebra.mapAlgHom M σ).comp MonoidAlgebra.singleOneAlgHom =
      MonoidAlgebra.singleOneAlgHom.comp σ := by
    ext
    simp
  rw [coeffMap, constHom, constHom, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, h]

/-! ### The mean of a point -/

/-- The point `v` is the mean of the point `u` along `π : K →* M`: the values of `u` are constant along `π` modulo `J`,
and the values of `v` are the parts of the values of `u` that are supported on the kernel of `π`. -/
private def IsMean (J : Ideal S) (π : K →* M) (u v : WithConv (H →ₐ[R] MonoidAlgebra S K)) : Prop :=
  ∀ h, u.ofConv h ∈ constModulo R J π ∧ v.ofConv h = kerPart S π (u.ofConv h)

namespace IsMean

variable {J : Ideal S} {π : K →* M} {u v u' v' : WithConv (H →ₐ[R] MonoidAlgebra S K)}

/-- Each point that is constant modulo `J` has a mean if `J ^ 2 = 0`. -/
private theorem exists_of_mem (hJ : J * J = ⊥) (hu : ∀ h, u.ofConv h ∈ constModulo R J π) : ∃ v, IsMean J π u v :=
  ⟨toConv ((kerPartAlgHom hJ π).comp (u.ofConv.codRestrict _ hu)), fun h ↦ ⟨hu h, rfl⟩⟩

/-- A mean is unique. -/
private theorem unique (h : IsMean J π u v) (h' : IsMean J π u v') : v = v' :=
  ofConv_injective (AlgHom.ext fun a ↦ (h a).2.trans (h' a).2.symm)

/-- The mean of a product is the product of the means if `J ^ 2 = 0`. -/
private theorem mul (hJ : J * J = ⊥) (h : IsMean J π u v) (h' : IsMean J π u' v') : IsMean J π (u * u') (v * v') := by
  let u₀ : WithConv (H →ₐ[R] constModulo R J π) := toConv (u.ofConv.codRestrict _ fun a ↦ (h a).1)
  let u₀' : WithConv (H →ₐ[R] constModulo R J π) := toConv (u'.ofConv.codRestrict _ fun a ↦ (h' a).1)
  have hu : AlgHom.mapValue (constModulo R J π).val u₀ = u := AlgHom.mapValue_apply _ _
  have hu' : AlgHom.mapValue (constModulo R J π).val u₀' = u' := AlgHom.mapValue_apply _ _
  have hv : AlgHom.mapValue (kerPartAlgHom hJ π) u₀ = v :=
    (AlgHom.mapValue_apply _ _).trans (ofConv_injective (AlgHom.ext fun a ↦ (h a).2.symm))
  have hv' : AlgHom.mapValue (kerPartAlgHom hJ π) u₀' = v' :=
    (AlgHom.mapValue_apply _ _).trans (ofConv_injective (AlgHom.ext fun a ↦ (h' a).2.symm))
  rw [← hu, ← hu', ← hv, ← hv', ← map_mul, ← map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply]
  exact fun a ↦ ⟨((u₀ * u₀').ofConv a).2, rfl⟩

/-- Means are compatible with homomorphisms over `M`. -/
private theorem push {α : K →* L} {ρ : L →* M} (hα : ∀ k, ρ (α k) = π k) (h : IsMean J π u v) :
    IsMean J ρ (push α u) (push α v) :=
  fun a ↦ ⟨push_apply α u a ▸ mapDomain_mem_constModulo hα (h a).1, by
    simpa [(h a).2] using (kerPart_mapDomain hα (u.ofConv a)).symm⟩

/-- The image of a mean only depends on the values of the homomorphism on the kernel. -/
private theorem push_congr {α β : K →* L} (hαβ : ∀ k, π k = 1 → α k = β k) (h : IsMean J π u v) :
    DiagonalizableLift.push α v = DiagonalizableLift.push β v :=
  ofConv_injective (AlgHom.ext fun a ↦ by simpa [(h a).2] using mapDomain_kerPart_congr hαβ (u.ofConv a))

/-- If the reduction of the point `u` comes from the kernel of `π`, then `u` is constant along `π` modulo the kernel of
the reduction. -/
private theorem mem_of_coeffMap_eq {N : Type*} [CommGroup N] {α : N →* K} (hα : ∀ n, π (α n) = 1) {σ : S →ₐ[R] S'}
    {w : WithConv (H →ₐ[R] MonoidAlgebra S' N)} (hu : coeffMap K σ u = DiagonalizableLift.push α w) (a : H) :
    u.ofConv a ∈ constModulo R (RingHom.ker (σ : S →+* S')) π := by
  intro k hk
  have h := congr((($hu).ofConv a).coeff k)
  rwa [coeffMap_apply, push_apply, MonoidAlgebra.coeff_mapAlgHom, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, rfl⟩; exact hk (hα x))] at h

/-- A point that comes from the kernel of `π` is its own mean. -/
private theorem push_self {N : Type*} [CommGroup N] {α : N →* K} (hα : ∀ n, π (α n) = 1)
    (w : WithConv (H →ₐ[R] MonoidAlgebra S N)) :
    IsMean J π (DiagonalizableLift.push α w) (DiagonalizableLift.push α w) := by
  classical
  intro a
  have h : kerPart S (1 : N →* M) (w.ofConv a) = w.ofConv a := by
    ext
    simp [coeff_kerPart]
  have h' : kerPart S π ((DiagonalizableLift.push α w).ofConv a) = (DiagonalizableLift.push α w).ofConv a := by
    rw [push_apply]
    exact (kerPart_mapDomain (π := (1 : N →* M)) hα _).trans (congrArg _ h)
  refine ⟨fun k hk ↦ ?_, h'.symm⟩
  rw [← h', coeff_kerPart, ite_eq_right hk]
  exact J.zero_mem

/-- If the reduction of the point `u` comes from the kernel of `π`, then `u` and its mean have the same reduction. -/
private theorem coeffMap_eq {N : Type*} [CommGroup N] {α : N →* K} (hα : ∀ n, π (α n) = 1) (h : IsMean J π u v)
    {σ : S →ₐ[R] S'} {w : WithConv (H →ₐ[R] MonoidAlgebra S' N)} (hu : coeffMap K σ u = DiagonalizableLift.push α w) :
    coeffMap K σ v = DiagonalizableLift.push α w := by
  refine IsMean.unique (J := ⊤) (π := π) (u := DiagonalizableLift.push α w) (fun a ↦ ⟨fun _ _ ↦ trivial, ?_⟩)
    (push_self hα w)
  rw [← hu, coeffMap_apply, coeffMap_apply, (h a).2, mapAlgHom_kerPart]

end IsMean

/-! ### Homomorphisms -/

variable (M) in
/-- The diagonal homomorphism `M →* M × M`. On the diagonalizable groups it is the multiplication
`D(M) × D(M) → D(M)`. -/
abbrev diag : M →* M × M := (MonoidHom.id M).prod (MonoidHom.id M)

/-- The point `f` of `G` over `S[M]` is a homomorphism `D(M) → G` over `S`: the equation `f (x * y) = f x * f y` holds
in `G(S[M × M])`. -/
def IsHomPoint (f : WithConv (H →ₐ[R] MonoidAlgebra S M)) : Prop :=
  push (diag M) f = push (MonoidHom.inl M M) f * push (MonoidHom.inr M M) f

namespace IsHomPoint

variable {f g : WithConv (H →ₐ[R] MonoidAlgebra S M)}

/-- A homomorphism takes products of characters to products of points. -/
theorem push_mul (hf : IsHomPoint f) (α β : M →* K) : push (α * β) f = push α f * push β f := by
  have h := congrArg (push (α.coprod β)) hf
  rw [map_mul, push_push, push_push, push_push, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at h
  exact h

/-- The composition of a homomorphism with the trivial homomorphism is trivial. -/
theorem push_one (hf : IsHomPoint f) : push (1 : M →* K) f = 1 := by
  have h := hf.push_mul (1 : M →* K) 1
  rwa [mul_one, left_eq_mul] at h

/-- The base change of a homomorphism is a homomorphism. -/
protected theorem coeffMap (hf : IsHomPoint f) (σ : S →ₐ[R] S') : IsHomPoint (coeffMap M σ f) := by
  rw [IsHomPoint, ← coeffMap_push, ← coeffMap_push, ← coeffMap_push, ← map_mul, hf]

/-- The conjugates of a homomorphism are homomorphisms. -/
theorem conj (hf : IsHomPoint f) (x : WithConv (H →ₐ[R] S)) : IsHomPoint (constHom M x * f * (constHom M x)⁻¹) := by
  rw [IsHomPoint] at hf ⊢
  simp only [map_mul, map_inv, push_constHom, hf]
  group

/-- The quotient of two homomorphisms to a commutative group is a homomorphism. -/
protected theorem mul_inv [Coalgebra.IsCocomm R H] (hf : IsHomPoint f) (hg : IsHomPoint g) : IsHomPoint (f * g⁻¹) := by
  rw [IsHomPoint] at hf hg ⊢
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hf, hg, mul_inv, mul_mul_mul_comm]

/-! ### Lifting along a square-zero ideal -/

/-- The kernel of the map `S[M] → S'[M]` has square zero if the kernel of `S → S'` has. -/
private theorem isNilpotent_ker_mapAlgHom {σ : S →ₐ[R] S'}
    (hσ : RingHom.ker (σ : S →+* S') * RingHom.ker (σ : S →+* S') = ⊥) :
    IsNilpotent (RingHom.ker (MonoidAlgebra.mapAlgHom M σ : MonoidAlgebra S M →+* MonoidAlgebra S' M)) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  intro p hp q hq
  have h {p : MonoidAlgebra S M} (hp : MonoidAlgebra.mapAlgHom M σ p = 0) (k : M) :
      p.coeff k ∈ RingHom.ker (σ : S →+* S') := by
    simpa using congr(($hp).coeff k)
  ext k
  rw [MonoidAlgebra.coeff_mul_apply_left]
  exact Finset.sum_eq_zero fun l _ ↦ by simpa [hσ] using Ideal.mul_mem_mul (h hp l) (h hq (l⁻¹ * k))

/-- If `v` is the mean of `g (x * y) * (g y)⁻¹` over `y`, then `v` is a homomorphism of `x`. -/
private theorem isHomPoint_of_isMean {J : Ideal S} (hJ : J * J = ⊥) {v : WithConv (H →ₐ[R] MonoidAlgebra S (M × M))}
    (hv : IsMean J (MonoidHom.snd M M) (push (diag M) g * (push (MonoidHom.inr M M) g)⁻¹) v) :
    IsHomPoint (push (MonoidHom.fst M M) v) := by
  -- the homomorphisms of characters for the maps `(x * y, z)`, `(x, y * z)` and `(y, z)` of `(x, y, z)`
  let α : M × M →* M × (M × M) := (MonoidHom.fst M M).prod (.id _)
  let β : M × M →* M × (M × M) := (MonoidHom.fst M M).prod ((diag M).comp (MonoidHom.snd M M))
  let γ : M × M →* M × (M × M) := MonoidHom.inr M (M × M)
  let ρ : M × (M × M) →* M := (MonoidHom.snd M M).comp (MonoidHom.snd M (M × M))
  have h : push α (push (diag M) g * (push (MonoidHom.inr M M) g)⁻¹) =
      push β (push (diag M) g * (push (MonoidHom.inr M M) g)⁻¹) *
        push γ (push (diag M) g * (push (MonoidHom.inr M M) g)⁻¹) := by
    simp only [map_mul, map_inv, push_push]
    have h₁ : α.comp (diag M) = β.comp (diag M) := rfl
    have h₂ : α.comp (MonoidHom.inr M M) = γ.comp (MonoidHom.inr M M) := rfl
    have h₃ : β.comp (MonoidHom.inr M M) = γ.comp (diag M) := rfl
    rw [h₁, h₂, h₃, mul_assoc, inv_mul_cancel_left]
  -- take the means over `z`
  have hv' : push α v = push β v * push γ v := by
    have h' := (hv.push (ρ := ρ) (α := β) fun _ ↦ rfl).mul hJ (hv.push (ρ := ρ) (α := γ) fun _ ↦ rfl)
    rw [← h] at h'
    exact (hv.push (ρ := ρ) (α := α) fun _ ↦ rfl).unique h'
  -- now `z` can be dropped
  have h' := congrArg (push ((MonoidHom.id M).prodMap (MonoidHom.fst M M))) hv'
  have hβ : push (((MonoidHom.id M).prodMap (MonoidHom.fst M M)).comp β) v =
      push ((MonoidHom.inl M M).comp (MonoidHom.fst M M)) v := hv.push_congr fun k hk ↦ Prod.ext rfl hk
  rw [map_mul, push_push, push_push, push_push, hβ] at h'
  rw [IsHomPoint, push_push, push_push, push_push]
  exact h'

/-- **Infinitesimal lifting.** Let `G` be smooth, and let `σ : S → S'` be surjective with a kernel of square zero. Then
every homomorphism `D(M) → G` over `S'` lifts to a homomorphism over `S`. -/
theorem exists_coeffMap_eq [Algebra.FormallySmooth R H] {σ : S →ₐ[R] S'} (hσ : Function.Surjective σ)
    (hker : RingHom.ker (σ : S →+* S') * RingHom.ker (σ : S →+* S') = ⊥) {f : WithConv (H →ₐ[R] MonoidAlgebra S' M)}
    (hf : IsHomPoint f) : ∃ g : WithConv (H →ₐ[R] MonoidAlgebra S M), IsHomPoint g ∧ coeffMap M σ g = f := by
  -- lift `f` to a morphism `g`
  have hσ' : Function.Surjective (MonoidAlgebra.mapAlgHom M σ) := MonoidAlgebra.map_surjective (σ : S →+ S') hσ
  obtain ⟨g, hg⟩ : ∃ g, coeffMap M σ g = f :=
    AlgHom.mapValue_surjective_of_formallySmooth hσ' (isNilpotent_ker_mapAlgHom hker) f
  -- the reduction of `g (x * y) * (g y)⁻¹` is `f x`
  have hu : coeffMap _ σ (push (diag M) g * (push (MonoidHom.inr M M) g)⁻¹) = push (MonoidHom.inl M M) f := by
    rw [map_mul, map_inv, coeffMap_push, coeffMap_push, hg, mul_inv_eq_iff_eq_mul, hf]
  -- so the mean over `y` lifts `f`
  obtain ⟨v, hv⟩ := IsMean.exists_of_mem (π := MonoidHom.snd M M) hker (IsMean.mem_of_coeffMap_eq (fun _ ↦ rfl) hu)
  refine ⟨push (MonoidHom.fst M M) v, isHomPoint_of_isMean hker hv, ?_⟩
  rw [coeffMap_push, hv.coeffMap_eq (fun _ ↦ rfl) hu, push_push, MonoidHom.fst_comp_inl, push_id]

/-! ### Conjugacy along a square-zero ideal -/

/-- The homomorphism `G(S[M]) → G(S)` that takes a morphism `D(M) → G` to its value at the neutral element. -/
private noncomputable def evalOne : WithConv (H →ₐ[R] MonoidAlgebra S M) →* WithConv (H →ₐ[R] S) :=
  AlgHom.mapValue ((Bialgebra.counitAlgHom S (MonoidAlgebra S M)).restrictScalars R)

/-- The value at the neutral element is compatible with base change. -/
private theorem mapValue_evalOne (σ : S →ₐ[R] S') (f : WithConv (H →ₐ[R] MonoidAlgebra S M)) :
    AlgHom.mapValue σ (evalOne f) = evalOne (coeffMap M σ f) := by
  have h : σ.comp ((Bialgebra.counitAlgHom S (MonoidAlgebra S M)).restrictScalars R) =
      ((Bialgebra.counitAlgHom S' (MonoidAlgebra S' M)).restrictScalars R).comp (MonoidAlgebra.mapAlgHom M σ) := by
    ext <;> simp
  rw [coeffMap, evalOne, evalOne, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, h]

/-- The constant morphism with the value of `f` at the neutral element is the composition of `f` with the trivial
endomorphism of `D(M)`. -/
private theorem constHom_evalOne (f : WithConv (H →ₐ[R] MonoidAlgebra S M)) :
    constHom M (evalOne f) = push (1 : M →* M) f := by
  have h : MonoidAlgebra.singleOneAlgHom.comp ((Bialgebra.counitAlgHom S (MonoidAlgebra S M)).restrictScalars R) =
      MonoidAlgebra.mapDomainAlgHom R S (1 : M →* M) := by
    ext <;> simp
  rw [push, evalOne, constHom, AlgHom.mapValue_mapValue, h]

/-- Two homomorphisms with the same reduction are conjugate by a point with trivial reduction, the mean of
`g y * (f y)⁻¹` over `y`. -/
private theorem exists_conj_of_coeffMap_eq {σ : S →ₐ[R] S'}
    (hker : RingHom.ker (σ : S →+* S') * RingHom.ker (σ : S →+* S') = ⊥) (hf : IsHomPoint f) (hg : IsHomPoint g)
    (h : coeffMap M σ f = coeffMap M σ g) :
    ∃ x : WithConv (H →ₐ[R] S), AlgHom.mapValue σ x = 1 ∧ g * constHom M x = constHom M x * f := by
  let J := RingHom.ker (σ : S →+* S')
  let w := g * f⁻¹
  have hw : coeffMap M σ w = push (1 : M →* M) 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel, map_one]
  -- the mean `v` of `w`, a constant morphism
  obtain ⟨v, hv⟩ := IsMean.exists_of_mem (π := MonoidHom.id M) hker (IsMean.mem_of_coeffMap_eq (fun _ ↦ rfl) hw)
  have hv₁ : push (1 : M →* M) v = v := (hv.push_congr fun _ hk ↦ hk.symm).trans (push_id v)
  have hv₂ : constHom M (evalOne v) = v := (constHom_evalOne v).trans hv₁
  refine ⟨evalOne v, ?_, ?_⟩
  · rw [mapValue_evalOne, hv.coeffMap_eq (fun _ ↦ rfl) hw, map_one, map_one]
  · -- `g x * w y * (f x)⁻¹ = w (x * y)`, and so the same holds for the means over `y`
    have h₁ : push (MonoidHom.inl M M) g * push (MonoidHom.inr M M) w * push (MonoidHom.inl M M) f⁻¹ =
        push (diag M) w := by
      rw [IsHomPoint] at hf hg
      simp only [w, map_mul, map_inv, hf, hg]
      group
    have h₂ := ((IsMean.push_self (J := J) (α := MonoidHom.inl M M) (fun _ ↦ rfl) g).mul hker
      (hv.push (ρ := MonoidHom.snd M M) (α := MonoidHom.inr M M) fun _ ↦ rfl)).mul hker
      (IsMean.push_self (α := MonoidHom.inl M M) (fun _ ↦ rfl) f⁻¹)
    rw [h₁] at h₂
    have h₃ := congrArg (push (MonoidHom.fst M M))
      ((hv.push (ρ := MonoidHom.snd M M) (α := diag M) fun _ ↦ rfl).unique h₂)
    rw [map_mul, map_mul, push_push, push_push, push_push, push_push, MonoidHom.fst_comp_inl, MonoidHom.fst_comp_inr,
      hv₁, push_id, push_id] at h₃
    rw [hv₂, ← eq_mul_inv_iff_mul_eq.1 ((push_id v).symm.trans h₃)]

/-- **Infinitesimal conjugacy.** Let `G` be smooth, and let `σ : S → S'` be surjective with a kernel of square zero. If
`x` conjugates the reduction of the homomorphism `f` to the reduction of the homomorphism `g`, then `x` lifts to a point
of `G(S)` that conjugates `f` to `g`. -/
theorem exists_conj_eq [Algebra.FormallySmooth R H] {σ : S →ₐ[R] S'} (hσ : Function.Surjective σ)
    (hker : RingHom.ker (σ : S →+* S') * RingHom.ker (σ : S →+* S') = ⊥) (hf : IsHomPoint f) (hg : IsHomPoint g)
    {x : WithConv (H →ₐ[R] S')} (h : constHom M x * coeffMap M σ f * (constHom M x)⁻¹ = coeffMap M σ g) :
    ∃ y : WithConv (H →ₐ[R] S), AlgHom.mapValue σ y = x ∧ constHom M y * f * (constHom M y)⁻¹ = g := by
  -- lift `x` to a point `y` and correct it
  obtain ⟨y, rfl⟩ := AlgHom.mapValue_surjective_of_formallySmooth hσ ⟨2, by rw [pow_two, hker, Ideal.zero_eq_bot]⟩ x
  obtain ⟨z, hz, hz'⟩ := (hf.conj y).exists_conj_of_coeffMap_eq hker hg (by
    rw [map_mul, map_mul, map_inv, coeffMap_constHom, h])
  refine ⟨z * y, by rw [map_mul, hz, one_mul], ?_⟩
  rw [mul_inv_eq_iff_eq_mul, map_mul, ← mul_assoc, hz', mul_assoc, mul_assoc, inv_mul_cancel_right]

end IsHomPoint

end Functoriality.DiagonalizableLift
