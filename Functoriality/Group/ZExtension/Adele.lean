/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PointsMap
public import Functoriality.Group.ZExtension.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Functoriality.FunctionField.AdeleTopology
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.RingTheory.Localization.FinitePresentation
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Points of z-extensions over completions and adeles

Let `E → M` be a z-extension over a global function field `F`, that is, a central extension of `M` by an induced torus
such that the derived group of `E` is simply connected (see `Functoriality/Group/ZExtension/Basic.lean`). By Hilbert's
theorem 90 the homomorphism is surjective on points over every field that contains `F`. In particular `E(F) → M(F)`
(`IsZExtension.surjective_rational`) and `E(F_v) → M(F_v)` (`IsZExtension.surjective_completion`) are surjective. This
file adds the points over the adeles `𝔸` of `F`.

* `IsZExtension.surjective_adele`: the homomorphism `E(𝔸) → M(𝔸)` is surjective.
* `IsZExtension.isOpenQuotientMap_completion` and `IsZExtension.isOpenQuotientMap_adele`: the homomorphisms
  `E(F_v) → M(F_v)` and `E(𝔸) → M(𝔸)` are open. This follows from the surjectivity by the open mapping theorem.
* `IsZExtension.exists_comp_mapDomain_eq_iff`: the functions on `M(F) \ M(𝔸)` are the functions on `E(F) \ E(𝔸)` that
  are invariant under the kernel of `E(𝔸) → M(𝔸)`.

Because of the last two statements one can study automorphic forms on `M` as automorphic forms on `E`. Since
`E(𝔸) → M(𝔸)` is open, a function on `M(𝔸)` is right invariant under some open subgroup if and only if its pull-back to
`E(𝔸)` is.

## The proof

An adelic point of `M` is a family of points of the groups `M(F_v)` such that each regular function on `M` is integral
at almost all places. Local lifts exist, and they have to be chosen such that each regular function on `E` is integral
at almost all places. No integral model is needed for this. The theorem on rational points holds for all local
`F`-algebras, in particular for the local rings of `M`. Hence `E → M` has a section over a neighbourhood of every point
of `M` (`exists_forall_section_away`). Finitely many of these neighbourhoods, the open sets where a function `a ∈ t`
does not vanish, cover `M`. If a point of `M(F_v)` is integral, then one of the finitely many `a ∈ t` is a unit at this
point, and the section on this open set gives an integral lift, except for finitely many places where a denominator
occurs. This argument is `exists_finset_forall_exists_lift`. It is uniform in the place, and it gives the following
statement (`exists_finset_forall_exists_integral_lift`): for every finite set `c` of regular functions on `E` there is a
finite set `b` of regular functions on `M` such that for all places `v` each point of `M(F_v)` at which the functions in
`b` are integral has a lift to `E(F_v)` at which the functions in `c` are integral. If `c` consists of generators of
the coordinate ring of an integral model of `E`, then this says that all integral points of `M` lift to integral points
of `E`, at almost all places.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Sections on a Zariski covering -/

section

universe u

/-- **Sections on a Zariski covering.** Let `f : A → C` be a homomorphism of finite presentation that has a section over
every local ring of `A`. Then there are finitely many elements of `A` that generate the unit ideal such that `f` has a
section over the localization at each of them. -/
theorem exists_forall_section_away {A C : Type u} [CommRing A] [CommRing C] {f : A →+* C} (hf : f.FinitePresentation)
    (h : ∀ (P : Ideal A) [P.IsPrime], ∃ s : C →+* Localization.AtPrime P, s.comp f = algebraMap A _) :
    ∃ t : Finset A, Ideal.span (t : Set A) = ⊤ ∧
      ∀ a ∈ t, ∃ s : C →+* Localization.Away a, s.comp f = algebraMap A _ := by
  have hloc (P : Ideal A) [P.IsPrime] :
      ∃ a ∉ P, ∃ s : C →+* Localization.Away a, s.comp f = algebraMap A _ := by
    obtain ⟨s, hs⟩ := h P
    obtain ⟨a, s, hs, -⟩ := f.exists_factorization_localizationAway hf P.primeCompl (.id A) s hs
    exact ⟨a, a.2, s, hs⟩
  have htop : Ideal.span {a : A | ∃ s : C →+* Localization.Away a, s.comp f = algebraMap A _} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, haP, ha⟩ := hloc P
    exact haP (hle (Ideal.subset_span ha))
  obtain ⟨t, ht, htop⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  exact ⟨t, htop, fun a ha ↦ ht ha⟩

/-- **Integral lifts.** Let `f : A → C` be a homomorphism with sections over the localizations at finitely many
elements that generate the unit ideal, and let `c` be a finite subset of `C`. Then there is a finite subset `b` of `A`
with the following property. Let `m : A → K` be a homomorphism to a ring with a local subring `O`. If `m` maps `b` to
`O`, then `m` extends along `f` to a homomorphism `C → K` that maps `c` to `O`. -/
theorem exists_finset_forall_exists_lift {A C : Type u} [CommRing A] [CommRing C] {f : A →+* C} {t : Finset A}
    (ht : Ideal.span (t : Set A) = ⊤) (h : ∀ a ∈ t, ∃ s : C →+* Localization.Away a, s.comp f = algebraMap A _)
    (c : Finset C) :
    ∃ b : Finset A, ∀ (K : Type*) [CommRing K] (O : Subring K) [IsLocalRing O] (m : A →+* K),
      (∀ a ∈ b, m a ∈ O) → ∃ e : C →+* K, e.comp f = m ∧ ∀ x ∈ c, e x ∈ O := by
  classical
  choose s hs using fun a : t ↦ h a a.2
  -- `1` is a combination of the elements of `t`, and the values of the sections are fractions
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.1 ((Ideal.eq_top_iff_one _).1 ht)
  choose n y hy using fun (a : t) (x : C) ↦ IsLocalization.Away.surj (a : A) (s a x)
  refine ⟨t ∪ t.image g ∪ (t.attach ×ˢ c).image fun q ↦ y q.1 q.2, fun K _ O _ m hm ↦ ?_⟩
  have hma (a) (ha : a ∈ t) : m a ∈ O := hm a (by simp [ha])
  have hmg (a) (ha : a ∈ t) : m (g a) ∈ O :=
    hm _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g ha)))
  have hmy (a : t) (x) (hx : x ∈ c) : m (y a x) ∈ O :=
    hm _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, x), by simp [hx], rfl⟩))
  -- one of the elements of `t` becomes a unit of the local ring `O`
  obtain ⟨a, u, hu⟩ : ∃ (a : t) (u : Oˣ), ((u : O) : K) = m a := by
    let r (a : t) : O := ⟨m (g a), hmg a a.2⟩ * ⟨m a, hma a a.2⟩
    have hr : ∑ a ∈ t.attach, r a = 1 := by
      have h (a : t) : O.subtype (r a) = m (g a * a) := (map_mul m _ _).symm
      refine O.subtype_injective ?_
      rw [map_sum, map_one, Finset.sum_congr rfl fun a _ ↦ h a, ← map_sum, t.sum_attach fun a ↦ g a * a]
      simpa using congrArg m hg
    obtain ⟨a, -, ha⟩ := IsLocalRing.exists_of_isUnit_sum (hr ▸ isUnit_one)
    exact ⟨a, (isUnit_of_mul_isUnit_right ha).unit, rfl⟩
  have hunit : IsUnit (m a) := by
    rw [← hu]
    exact u.isUnit.map O.subtype
  -- the section on the open set where `a` does not vanish gives the lift
  let l : Localization.Away (a : A) →+* K := IsLocalization.Away.lift (a : A) hunit
  have hl (b : A) : l (algebraMap A _ b) = m b := IsLocalization.Away.lift_eq _ _ _
  refine ⟨l.comp (s a), ?_, fun x hx ↦ ?_⟩
  · rw [RingHom.comp_assoc, hs]
    exact RingHom.ext hl
  · have h : l (s a x) * (u ^ n a x : Oˣ) = m (y a x) := by
      rw [← hl, ← hy, map_mul, map_pow, hl, ← hu]
      simp
    have h' : l (s a x) = m (y a x) * ((u ^ n a x)⁻¹ : Oˣ) := by
      rw [← h, mul_assoc, ← O.coe_mul, Units.mul_inv, O.coe_one, mul_one]
    rw [RingHom.comp_apply, h']
    exact O.mul_mem (hmy a x hx) (Subtype.property _)

end

/-! ### Adelic points -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] {M E : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **Lifts of integral points.** Let `E → M` be a homomorphism of affine algebraic groups that is surjective on points
over all local `F`-algebras. For every finite set `c` of regular functions on `E` there is a finite set `b` of regular
functions on `M` with the following property: for all places `v`, a point of `M(F_v)` at which the functions in `b` are
integral has a lift to `E(F_v)` at which the functions in `c` are integral. -/
theorem exists_finset_forall_exists_integral_lift (f : M.obj →ₐc[F] E.obj)
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra F R],
      Function.Surjective (BialgHom.mapDomain f : Points E R →* Points M R)) (c : Finset E.obj) :
    ∃ b : Finset M.obj, ∀ (v : Place k F) (m : Points M v.Completion),
      (∀ a ∈ b, m.ofConv a ∈ v.completionPlace.integers) →
        ∃ e : Points E v.Completion, BialgHom.mapDomain f e = m ∧ ∀ x ∈ c, e.ofConv x ∈ v.completionPlace.integers := by
  have hE : Algebra.FiniteType F E.obj := E.property
  have hM : Algebra.FiniteType F M.obj := M.property
  -- there are sections of `E → M` on a Zariski covering of `M`
  have hf : (f.toAlgHom : M.obj →+* E.obj).FinitePresentation := by
    have := Algebra.FiniteType.isNoetherianRing F M.obj
    refine RingHom.FinitePresentation.of_finiteType.1 (.of_comp_finiteType (f := algebraMap F M.obj) ?_)
    rw [AlgHom.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2 hE
  obtain ⟨t, ht, hsec⟩ := exists_forall_section_away hf fun P _ ↦ by
    obtain ⟨s, hs⟩ := h (Localization.AtPrime P) (toConv (IsScalarTower.toAlgHom F M.obj (Localization.AtPrime P)))
    rw [BialgHom.mapDomain_apply] at hs
    exact ⟨s.ofConv, RingHom.ext fun a ↦ DFunLike.congr_fun (congrArg ofConv hs) a⟩
  obtain ⟨b, hb⟩ := exists_finset_forall_exists_lift ht hsec c
  refine ⟨b, fun v m hm ↦ ?_⟩
  have : IsLocalRing v.completionPlace.integers.toSubring := inferInstanceAs (IsLocalRing v.completionPlace.integers)
  obtain ⟨e, he, hec⟩ := hb v.Completion v.completionPlace.integers.toSubring m.ofConv.toRingHom hm
  have he' (a : M.obj) : e (f a) = m.ofConv a := DFunLike.congr_fun he a
  have hcomm (a : F) : e (algebraMap F E.obj a) = algebraMap F v.Completion a := by
    rw [← f.toAlgHom.commutes a]
    exact (he' _).trans (m.ofConv.commutes a)
  refine ⟨toConv { e with commutes' := hcomm }, ?_, hec⟩
  rw [BialgHom.mapDomain_apply]
  exact WithConv.ofConv_injective (AlgHom.ext he')

/-- **Open maps on points.** Let `R` be an `F`-algebra with a locally compact, second countable Hausdorff topology. If a
homomorphism `E → M` of affine algebraic groups is surjective on points over `R`, then `E(R) → M(R)` is open. This is
the open mapping theorem for topological groups. -/
theorem isOpenQuotientMap_mapDomain_of_surjective {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] (f : M.obj →ₐc[F] E.obj)
    (h : Function.Surjective (BialgHom.mapDomain f : Points E R →* Points M R)) :
    IsOpenQuotientMap (BialgHom.mapDomain f : Points E R →* Points M R) :=
  have : Algebra.FiniteType F E.obj := E.property
  have : Algebra.FiniteType F M.obj := M.property
  have hf := BialgHom.continuous_mapDomain (R := R) f
  ⟨h, hf, MonoidHom.isOpenMap_of_sigmaCompact _ h hf⟩

variable [IsGlobalFunctionField k F]

/-- **Surjectivity on adelic points.** A homomorphism of affine algebraic groups over a global function field `F` that
is surjective on points over all local `F`-algebras is surjective on points over the adeles of `F`. -/
theorem mapDomain_adele_surjective (f : M.obj →ₐc[F] E.obj)
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra F R],
      Function.Surjective (BialgHom.mapDomain f : Points E R →* Points M R)) :
    Function.Surjective (BialgHom.mapDomain f : Points E (Adele k F) →* Points M (Adele k F)) := by
  have hE : Algebra.FiniteType F E.obj := E.property
  -- local lifts, integral on generators at almost all places
  obtain ⟨c, hc⟩ := hE.out
  obtain ⟨b, hb⟩ := exists_finset_forall_exists_integral_lift (k := k) f h c
  intro m
  have hlift (v : Place k F) : ∃ e : Points E v.Completion, BialgHom.mapDomain f e = Points.toLocal M v m ∧
      ((∀ a ∈ b, (Points.toLocal M v m).ofConv a ∈ v.completionPlace.integers) →
        ∀ x ∈ c, e.ofConv x ∈ v.completionPlace.integers) := by
    by_cases hv : ∀ a ∈ b, (Points.toLocal M v m).ofConv a ∈ v.completionPlace.integers
    · obtain ⟨e, he, hec⟩ := hb v _ hv
      exact ⟨e, he, fun _ ↦ hec⟩
    · obtain ⟨e, he⟩ := h v.Completion (Points.toLocal M v m)
      exact ⟨e, he, fun hv' ↦ absurd hv' hv⟩
  choose e he hec using hlift
  -- the local lifts form an adelic point
  have hint (x : E.obj) : ∀ᶠ v in Filter.cofinite, (e v).ofConv x ∈ v.completionPlace.integers := by
    have hbm : ∀ᶠ v : Place k F in Filter.cofinite,
        ∀ a ∈ b, (Points.toLocal M v m).ofConv a ∈ v.completionPlace.integers :=
      (Filter.eventually_all_finset b).2 fun a _ ↦ by
        simp only [Points.toLocal_ofConv_apply]
        exact (m.ofConv a).2
    have hx : x ∈ Algebra.adjoin F (c : Set E.obj) := hc ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hbm.mono fun v hv ↦ hec v hv x hx
    | algebraMap r =>
      refine (Adele.eventually_mem_integers k F r).mono fun v hv ↦ ?_
      rwa [AlgHom.commutes, v.algebraMap_completion]
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy] with v hx hy
      exact map_add (e v).ofConv x y ▸ add_mem hx hy
    | mul x y _ _ hx hy =>
      filter_upwards [hx, hy] with v hx hy
      exact map_mul (e v).ofConv x y ▸ mul_mem hx hy
  refine ⟨Points.ofFamily e hint, Points.ext_toLocal fun v ↦ ?_⟩
  rw [← Points.mapDomain_toLocal, Points.toLocal_ofFamily, he]

namespace IsZExtension

variable {p : M ⟶ E}

omit [Field k] [Algebra k F] [IsGlobalFunctionField k F] in
/-- For a z-extension `E → M` the homomorphism `E(F) → M(F)` is surjective. -/
theorem surjective_rational (h : IsZExtension p) :
    Function.Surjective (BialgHom.mapDomain p.hom.hom : Points E F →* Points M F) :=
  h.mapDomain_surjective F

omit [IsGlobalFunctionField k F] in
/-- For a z-extension `E → M` the homomorphism `E(F_v) → M(F_v)` is surjective, for all places `v`. -/
theorem surjective_completion (h : IsZExtension p) (v : Place k F) :
    Function.Surjective (BialgHom.mapDomain p.hom.hom : Points E v.Completion →* Points M v.Completion) :=
  h.mapDomain_surjective v.Completion

omit [IsGlobalFunctionField k F] in
/-- For a z-extension `E → M` integral points lift to integral points, uniformly in the place: for every finite set `c`
of regular functions on `E` there is a finite set `b` of regular functions on `M` such that for all places `v` a point
of `M(F_v)` at which the functions in `b` are integral has a lift to `E(F_v)` at which the functions in `c` are
integral. -/
theorem exists_finset_forall_exists_integral_lift (h : IsZExtension p) (c : Finset E.obj) :
    ∃ b : Finset M.obj, ∀ (v : Place k F) (m : Points M v.Completion),
      (∀ a ∈ b, m.ofConv a ∈ v.completionPlace.integers) → ∃ e : Points E v.Completion,
        BialgHom.mapDomain p.hom.hom e = m ∧ ∀ x ∈ c, e.ofConv x ∈ v.completionPlace.integers :=
  Functoriality.exists_finset_forall_exists_integral_lift p.hom.hom (fun R _ _ _ ↦ h.mapDomain_surjective R) c

/-- **Adelic points of z-extensions.** For a z-extension `E → M` over a global function field `F` the homomorphism
`E(𝔸) → M(𝔸)` is surjective. -/
theorem surjective_adele (h : IsZExtension p) :
    Function.Surjective (BialgHom.mapDomain p.hom.hom : Points E (Adele k F) →* Points M (Adele k F)) :=
  mapDomain_adele_surjective p.hom.hom fun R _ _ _ ↦ h.mapDomain_surjective R

/-- For a z-extension `E → M` the homomorphism `E(F_v) → M(F_v)` is an open quotient map, for all places `v`. -/
theorem isOpenQuotientMap_completion (h : IsZExtension p) (v : Place k F) :
    IsOpenQuotientMap (BialgHom.mapDomain p.hom.hom : Points E v.Completion →* Points M v.Completion) :=
  isOpenQuotientMap_mapDomain_of_surjective _ (h.surjective_completion v)

/-- For a z-extension `E → M` over a global function field `F` the homomorphism `E(𝔸) → M(𝔸)` is an open quotient
map. -/
theorem isOpenQuotientMap_adele (h : IsZExtension p) :
    IsOpenQuotientMap (BialgHom.mapDomain p.hom.hom : Points E (Adele k F) →* Points M (Adele k F)) :=
  isOpenQuotientMap_mapDomain_of_surjective _ h.surjective_adele

/-- **Functions on `M(F) \ M(𝔸)`.** For a z-extension `E → M` over a global function field `F`, a function `φ` on `E(𝔸)`
is the pull-back of a function `ψ` on `M(𝔸)` that is left invariant under `M(F)` if and only if `φ` is left invariant
under `E(F)` and under the kernel of `E(𝔸) → M(𝔸)`. The function `ψ` is unique, since `E(𝔸) → M(𝔸)` is surjective. -/
theorem exists_comp_mapDomain_eq_iff (h : IsZExtension p) {X : Type*} {φ : Points E (Adele k F) → X} :
    (∃ ψ : Points M (Adele k F) → X, (∀ (γ : Points M F) x, ψ (Points.rational k M γ * x) = ψ x) ∧
      ψ ∘ BialgHom.mapDomain p.hom.hom = φ) ↔
    (∀ (γ : Points E F) x, φ (Points.rational k E γ * x) = φ x) ∧
      ∀ z ∈ (BialgHom.mapDomain p.hom.hom : Points E (Adele k F) →* Points M (Adele k F)).ker,
        ∀ x, φ (z * x) = φ x := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨fun γ x ↦ ?_, fun z hz x ↦ ?_⟩
    · rw [Function.comp_apply, map_mul, Points.mapDomain_rational, hψ, Function.comp_apply]
    · rw [Function.comp_apply, map_mul, MonoidHom.mem_ker.1 hz, one_mul, Function.comp_apply]
  · rintro ⟨hγ, hz⟩
    have hs := h.surjective_adele (k := k)
    -- `φ` is constant on the fibres
    obtain ⟨ψ, rfl⟩ : ∃ ψ, ψ ∘ BialgHom.mapDomain p.hom.hom = φ := by
      refine ⟨φ ∘ Function.surjInv hs, funext fun x ↦ ?_⟩
      have hx := hz (Function.surjInv hs (BialgHom.mapDomain p.hom.hom x) * x⁻¹)
        (by rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hs, mul_inv_cancel]) x
      rwa [inv_mul_cancel_right] at hx
    refine ⟨ψ, fun γ m ↦ ?_, rfl⟩
    obtain ⟨γ, rfl⟩ := h.surjective_rational γ
    obtain ⟨x, rfl⟩ := hs m
    rw [← Points.mapDomain_rational, ← map_mul]
    exact hγ γ x

end IsZExtension

end Functoriality
