/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
import Functoriality.Automorphic.Admissible
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Local components of irreducible admissible representations

The group `G(𝔸)` is the product of `G(F_v)` and the group of points over the adeles without the component at `v`. An
irreducible admissible representation of a product of two locally profinite groups is a tensor product, and so its
restriction to `G(F_v)` is a sum of copies of one irreducible representation. This is the part of Flath's theorem that
the statement of the main theorem uses.

TauCeti has the algebraic ingredients: restricted tensor products of representations
(`TauCeti.RepresentationTheory.Tensor.Restricted`) and the factorization of simple modules over a tensor product
(`TauCeti.RepresentationTheory.Irreducible.ExternalTensor`).

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33 (1979), Part 1,
  179–183.
-/

@[expose] public section

open TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

section Abstract

/-! ### The abstract argument

In this section `𝒢` is a group with a homomorphism `p : 𝒢 → A` and a section `i : A → 𝒢` whose image commutes with the
kernel of `p`, so `𝒢` is the product of `A` and `ker p`. The restriction to `A` of a representation `π` of `𝒢` is
`π.comp i`. -/

open Representation

variable {A 𝒢 V W : Type*} [Group A] [Group 𝒢] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ 𝒢 V} {i : A →* 𝒢} {p : 𝒢 →* A}

/-- Every element of `𝒢` is the product of an element of the kernel of `p` and an element of `A`. -/
private theorem exists_eq_mul (hpi : ∀ a, p (i a) = a) (g : 𝒢) : ∃ a b, p b = 1 ∧ g = b * i a :=
  ⟨p g, g * (i (p g))⁻¹, by simp [hpi], by simp⟩

/-- An irreducible representation of `𝒢` that contains `σ` over `A` is `σ`-isotypic over `A`. -/
private theorem isotypicComponent_comp_eq_top [π.IsIrreducible] (hpi : ∀ a, p (i a) = a)
    (hc : ∀ a b, p b = 1 → Commute (i a) b) {σ : Representation ℂ A W} {f : σ.IntertwiningMap (π.comp i)}
    (hf : f ≠ 0) : isotypicComponent (π.comp i) σ = ⊤ := by
  -- the translates of the image of `f` span the whole space
  have hf' : LinearMap.range f.toLinearMap ≠ ⊥ := fun h ↦ hf (IntertwiningMap.ext (LinearMap.range_eq_bot.1 h))
  rw [eq_top_iff, ← IsIrreducible.iSup_map_eq_top (ρ := π) hf']
  refine iSup_le fun g ↦ ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_mul hpi g
  -- `b` commutes with `A`, so `π b` is an intertwining map over `A`
  let e : IntertwiningMap (π.comp i) (π.comp i) := ⟨π b, fun a ↦ ((hc a b hb).map π).eq.symm⟩
  have h : π (b * i a) (f w) = e.comp f (σ a w) := by
    rw [map_mul]
    exact congrArg (π b) (f.isIntertwining _ _ a w).symm
  exact h ▸ apply_mem_isotypicComponent (e.comp f) (σ a w)

variable [TopologicalSpace A] [IsTopologicalGroup A]

/-- If a compact subgroup `U` of `A` fixes a nonzero vector, then also one in every nonzero `A`-stable subspace. -/
private theorem exists_mem_fixed_ne_zero [π.IsIrreducible] [IsSmooth (π.comp i)] (hpi : ∀ a, p (i a) = a)
    (hc : ∀ a b, p b = 1 → Commute (i a) b) {U : Subgroup A} [CompactSpace U] {x : V} (hx : x ≠ 0)
    (hxU : ∀ a ∈ U, π (i a) x = x) {P : Subrepresentation (π.comp i)} (hP : P ≠ ⊥) :
    ∃ y ∈ P, y ≠ 0 ∧ ∀ a ∈ U, π (i a) y = y := by
  -- the averaging projection `e` to the vectors fixed by `U` maps `P` to itself, so it suffices that `e ≠ 0` on `P`
  let e := smoothAverage ((π.comp i).comp U.subtype) (hasUnitProOrder_complex U)
  suffices h : ∃ y ∈ P, e y ≠ 0 by
    obtain ⟨y, hy, hey⟩ := h
    exact ⟨e y, smoothAverage_apply_mem _ _ (P.res U.subtype) hy, hey, fun a ha ↦
      apply_smoothAverage_apply (σ := (π.comp i).comp U.subtype) _ ⟨a, ha⟩ y⟩
  by_contra! he
  -- otherwise `e` vanishes on all translates of `P`, which span the whole space, and in particular `x = e x = 0`
  have hker : ⨆ g, P.toSubmodule.map (π g) ≤ LinearMap.ker e := iSup_le fun g ↦ by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_mul hpi g
    have hbe : Commute (π b) e := commute_smoothAverage _ _ fun a ↦ ((hc a b hb).map π).symm
    calc e (π (b * i a) y) = e (π b (π (i a) y)) := by rw [map_mul, mul_apply_eq_comp]
      _ = π b (e (π (i a) y)) := (LinearMap.congr_fun hbe.eq _).symm
      _ = 0 := (congrArg (π b) (he _ (P.apply_mem_toSubmodule a hy))).trans (map_zero _)
  rw [IsIrreducible.iSup_map_eq_top (Subrepresentation.toSubmodule_injective.ne hP)] at hker
  have hxe : e x = x := smoothAverage_apply_of_mem_invariants _ _ fun a ↦ hxU a a.2
  exact hx (hxe.symm.trans (hker Submodule.mem_top))

/-- The restriction to `A` of an irreducible admissible representation of `𝒢` contains an irreducible one. -/
private theorem exists_isAtom_comp [TopologicalSpace 𝒢] [NonarchimedeanGroup 𝒢] [WeaklyLocallyCompactSpace 𝒢]
    [T2Space 𝒢] [π.IsIrreducible] [π.IsAdmissible] (hi : Continuous i) (hp : Continuous p)
    (hpi : ∀ a, p (i a) = a) (hc : ∀ a b, p b = 1 → Commute (i a) b) :
    ∃ N : Subrepresentation (π.comp i), IsAtom N := by
  have : IsSmooth (π.comp i) := .comp hi
  have : Nontrivial V := IsIrreducible.nontrivial (ρ := π) inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  -- a compact open subgroup `K` that fixes `x` and contains `i (p g)` for each of its elements `g`
  obtain ⟨K₀, hK₀, hxK₀⟩ :=
    mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 (IsSmooth.mem_smoothVectors (ρ := π) x)
  let K : OpenSubgroup 𝒢 := K₀ ⊓ K₀.comap (i.comp p) (hi.comp hp)
  have hK : IsCompact (K : Set 𝒢) := hK₀.of_isClosed_subset K.isClosed inf_le_left
  have hxK : (K : Subgroup 𝒢) ≤ π.stabilizer x := inf_le_left.trans hxK₀
  have hKp (g : 𝒢) (hg : g ∈ K) : i (p g) ∈ K :=
    ⟨hg.2, show i (p (i (p g))) ∈ K₀ from (hpi (p g)).symm ▸ hg.2⟩
  have : CompactSpace ((K : Subgroup 𝒢).comap i) := isCompact_iff_compactSpace.1
    ((Function.LeftInverse.isClosedEmbedding hpi hp hi).isCompact_preimage hK)
  -- The space `M` of vectors fixed by `K` is finite-dimensional. Choose a nonzero `m` in `M` for which the `A`-stable
  -- subspace `N` generated by `m` has the smallest possible intersection with `M`.
  let M := invariants (π.comp (K : Subgroup 𝒢).subtype)
  have : Module.Finite ℂ M := IsAdmissible.finite_invariants K hK
  obtain ⟨m, hm, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun m : M ↦ m ≠ 0)
    (fun m ↦ (cyclicSubrepresentation (π.comp i) (m : V)).toSubmodule.comap M.subtype)
    ⟨⟨x, mem_invariants_comp_subtype_iff.2 hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩
  refine ⟨cyclicSubrepresentation (π.comp i) m, fun h ↦ hm (Subtype.ext ?_), fun P hP ↦ ?_⟩
  · simpa [h] using mem_cyclicSubrepresentation_self (ρ := π.comp i) (m : V)
  by_contra hP0
  -- a nonzero `P < N` contains a nonzero vector `y` that is fixed by `i⁻¹(K)`
  obtain ⟨y, hyP, hy, hyK⟩ := exists_mem_fixed_ne_zero (U := (K : Subgroup 𝒢).comap i) hpi hc hx (fun _ ha ↦ hxK ha) hP0
  -- `K` fixes `y`, because the elements of `K` in the kernel of `p` fix `N`
  have hyM : y ∈ M := fun ⟨g, hg⟩ ↦ by
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_mul hpi g
    have ha : i a ∈ K := by simpa [hb, hpi] using hKp _ hg
    have hbm : π b m = m := m.2 ⟨b, (K.mul_mem_cancel_right ha).1 hg⟩
    have hby : π b y = y := mem_of_mem_cyclicSubrepresentation (p := LinearMap.eqLocus (π b) .id) (fun a ↦
      (LinearMap.congr_fun ((hc a b hb).map π).eq.symm (m : V)).trans (congrArg (π (i a)) hbm)) (hP.le hyP)
    change π (b * i a) y = y
    rw [map_mul, mul_apply_eq_comp, hyK a ha, hby]
  -- so `m` lies in the `A`-stable subspace generated by `y`, by the choice of `m`, and hence in `P`
  have hle : cyclicSubrepresentation (π.comp i) y ≤ P := cyclicSubrepresentation_le_iff.2 hyP
  have hmy := hmin (j := ⟨y, hyM⟩) (fun h ↦ hy (congrArg Subtype.val h)) (Submodule.comap_mono (hle.trans hP.le))
    (mem_cyclicSubrepresentation_self (m : V))
  exact hP.not_ge (cyclicSubrepresentation_le_iff.2 (hle hmy))

end Abstract

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Points G (Adele k F)) V}

/-- **Standard result.** An irreducible admissible representation of `G(𝔸)` has a local component at every place. -/
theorem exists_isLocalComponent (hπ : π.IsIrreducible) (h : π.IsAdmissible) (v : Place k F) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (Points G v.Completion) W),
      IsLocalComponent π v σ := by
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  have hi := Points.continuous_ofLocal G v
  obtain ⟨N, hN⟩ := exists_isAtom_comp (π := π) hi (Points.continuous_toLocal G v) (Points.toLocal_ofLocal_same G v)
    fun a b hb ↦ Points.commute_ofLocal G hb a
  have : Representation.IsSmooth (π.comp (Points.ofLocal G v)) := .comp hi
  exact ⟨N.toSubmodule, inferInstance, inferInstance, N.toRepresentation,
    Representation.isIrreducible_toRepresentation_of_isAtom hN, inferInstance, N.subtype,
    (Subrepresentation.subtype_eq_zero_iff N).not.2 hN.1⟩

/-- **Standard result.** The local component of an irreducible admissible representation of `G(𝔸)` at a place is unique
up to isomorphism. -/
theorem IsLocalComponent.nonempty_equiv (hπ : π.IsIrreducible) (h : π.IsAdmissible) {v : Place k F}
    {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {σ : Representation ℂ (Points G v.Completion) W} {σ' : Representation ℂ (Points G v.Completion) W'}
    (hσ : IsLocalComponent π v σ) (hσ' : IsLocalComponent π v σ') : Nonempty (σ.Equiv σ') := by
  have _ := h -- not needed
  have := hσ.irreducible
  have := hσ'.irreducible
  have : Nontrivial W' := Representation.IsIrreducible.nontrivial (ρ := σ') inferInstance
  obtain ⟨f, hf⟩ := hσ.exists_ne_zero
  obtain ⟨f', hf'⟩ := hσ'.exists_ne_zero
  have htop := isotypicComponent_comp_eq_top (Points.toLocal_ofLocal_same G v)
    (fun a b hb ↦ Points.commute_ofLocal G hb a) hf
  -- `σ'` embeds in the restriction of `π`, which is `σ`-isotypic, so there is a nonzero map from `σ` to `σ'`
  obtain ⟨g, hg⟩ := Representation.exists_ne_zero_of_isotypicComponent_eq_top
    (Representation.isotypicComponent_eq_top_of_injective f'
      ((Representation.IsIrreducible.injective_or_eq_zero f').resolve_right hf') htop)
  exact ⟨g.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero g).resolve_right hg)⟩

/-- **Fixed vectors of local components.** Let `π` be an irreducible smooth representation of `G(𝔸)`. If a compact
subgroup `C` of `G(F_v)` fixes a nonzero vector of `π`, then it fixes a nonzero vector of every local component of `π`
at `v`. -/
theorem IsLocalComponent.exists_ne_zero_forall_apply_eq {v : Place k F} {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Points G v.Completion) W} (hσ : IsLocalComponent π v σ) (hπ : π.IsIrreducible)
    (hs : π.IsSmooth) {C : Subgroup (Points G v.Completion)} (hC : IsCompact (C : Set (Points G v.Completion)))
    (h : ∃ w ≠ 0, ∀ g ∈ C, π (Points.ofLocal G v g) w = w) : ∃ w ≠ 0, ∀ g ∈ C, σ g w = w := by
  obtain ⟨w, hw₀, hw⟩ := h
  obtain ⟨f, hf⟩ := hσ.exists_ne_zero
  have := hσ.irreducible
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have : Representation.IsSmooth (π.comp (Points.ofLocal G v)) := .comp (Points.continuous_ofLocal G v)
  have hinj : Function.Injective f := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  -- the image of `σ` in `π` is a nonzero subspace that is stable under `G(F_v)`
  have hP : f.range ≠ ⊥ := fun h ↦ hf (DFunLike.ext _ _ fun x ↦
    Subrepresentation.mem_bot.1 (h ▸ show f x ∈ f.range from ⟨x, rfl⟩))
  obtain ⟨_, ⟨y, rfl⟩, hy₀, hy⟩ := exists_mem_fixed_ne_zero (Points.toLocal_ofLocal_same G v)
    (fun a b hb ↦ Points.commute_ofLocal G hb a) hw₀ hw hP
  exact ⟨y, fun h ↦ hy₀ (h ▸ map_zero f), fun g hg ↦ hinj ((f.isIntertwining _ _ g y).trans (hy g hg))⟩

end Functoriality
