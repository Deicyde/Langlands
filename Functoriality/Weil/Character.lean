/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Statement
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Functoriality.Ramification
import Functoriality.Weil.Density
import Functoriality.Weil.Frobenius
import Functoriality.Weil.LocalRestriction
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.Topology.Algebra.Group.DenseExtension
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# The characters of the global Weil group

Let `F` be a global function field. A continuous character of its Weil group with values in `ℂˣ` is almost a character
of the absolute Galois group: it is the product of a power of the degree and the restriction of a continuous character
of the absolute Galois group (`WeilGroup.exists_eq_zpow_degree_mul`). It is trivial on inertia at almost all places
(`WeilGroup.eventually_apply_isInertiaElement_eq_one`).

* `WeilGroup.degreeCharacter k F z`: the character `w ↦ z ^ deg(w)`, for `z ∈ ℂˣ`.
* `WeilGroup.exists_apply_toGalois_eq`: a homomorphism whose kernel is open and of finite index extends to the absolute
  Galois group. The Weil group is dense there, and it has no other open subgroups of finite index than those induced
  from the Galois group.
* `WeilGroup.exists_apply_toGalois_eq_of_apply_eq_one`: every continuous character that is trivial at some element whose
  degree is not zero extends to the absolute Galois group.

The Weil group is a nonarchimedean group, so a continuous character has an open kernel, because `ℂˣ` has no small
subgroups.

*Proof of the first theorem.* Let `w₀` be an element of the Weil group of degree `d ≠ 0`, and choose `z` with
`z ^ d = c(w₀)`. Then the character `w ↦ c(w) * z ^ (-deg w)` is trivial at `w₀`, so it extends to the absolute Galois
group.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension Topology

namespace Functoriality.WeilGroup

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The open subgroups of the Weil group are a basis of the neighbourhoods of `1`. -/
instance : NonarchimedeanGroup (WeilGroup k F) :=
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  inferInstanceAs (NonarchimedeanGroup ↥(MonoidHom.eqLocus _ _))

variable (k F) in
/-- The **powers of the degree**: the character `w ↦ z ^ deg(w)` of the Weil group. -/
noncomputable def degreeCharacter (z : ℂˣ) : WeilGroup k F →ₜ* ℂˣ where
  __ := (zpowersHom ℂˣ z).comp (degree k F)
  continuous_toFun := (continuous_of_discreteTopology (f := zpowersHom ℂˣ z)).comp (continuous_degree k F)

/-- The value of `degreeCharacter k F z` at `w` is `z ^ deg(w)`. -/
@[simp]
theorem degreeCharacter_apply (z : ℂˣ) (w : WeilGroup k F) :
    degreeCharacter k F z w = z ^ (degree k F w).toAdd := rfl

/-- A homomorphism from the Weil group whose kernel is open and of finite index is the restriction of a homomorphism
from the absolute Galois group with an open kernel. -/
theorem exists_apply_toGalois_eq {J : Type*} [MulOneClass J] (φ : WeilGroup k F →* J) [φ.ker.FiniteIndex]
    (hφ : IsOpen (φ.ker : Set (WeilGroup k F))) :
    ∃ f : Field.absoluteGaloisGroup F →* J, IsOpen (f.ker : Set (Field.absoluteGaloisGroup F)) ∧
      ∀ w, f (toGalois k F w) = φ w := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_comap_toGalois_le hφ
  obtain ⟨f, hf, h⟩ := denseRange_toGalois.exists_isOpen_ker_comp_eq φ V.mem_nhds_one fun w hw ↦ hV hw
  exact ⟨f, hf, DFunLike.congr_fun h⟩

/-- A continuous character of the Weil group is trivial on the geometric Galois group of some finite extension
of `F`. -/
private theorem exists_forall_mem_fixingSubgroup (c : WeilGroup k F →ₜ* ℂˣ) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ ∀ w, degree k F w = 1 →
      toGalois k F w ∈ (E.fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)) → c w = 1 := by
  have hc : IsOpen (c.ker : Set (WeilGroup k F)) := c.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)
  have hind : Topology.IsInducing fun w : WeilGroup k F ↦ (toGalois k F w, degree k F w) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨T, hT, hTc⟩ := mem_comap.1 (hind.nhds_eq_comap 1 ▸ hc.mem_nhds (one_mem c.ker))
  obtain ⟨U, hU, Z, hZ, hUZ⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) U).1 hU
  exact ⟨E, hE, fun w hd hw ↦ hTc (hUZ ⟨hEU hw, by simpa [hd] using mem_of_mem_nhds hZ⟩)⟩

/-- A continuous character of the Weil group is trivial on inertia at almost all places. -/
theorem eventually_apply_isInertiaElement_eq_one (c : WeilGroup k F →ₜ* ℂˣ) :
    ∀ᶠ v : Place k F in cofinite, ∀ w, IsInertiaElement v w → c w = 1 := by
  obtain ⟨E, _, hE⟩ := exists_forall_mem_fixingSubgroup c
  exact (eventually_mem_fixingSubgroup E).mono fun v hv w hw ↦ hE w hw.degree_eq_one (hv w hw)

/-- Let `c` be a continuous character of the Weil group that is trivial at some element `w₀` whose degree is not zero.
Then `c` is the restriction of a continuous character of the absolute Galois group.

*Proof.* The character `c` is trivial on the geometric Galois group of some finite extension of `F`, so there is some
`M ≥ 1` with `c(u) ^ M = 1` for all `u` of degree zero. Let `d` be the degree of `w₀`. For an element `w` of degree `n`
take `u = w ^ d * w₀ ^ (-n)`. This gives `c(w) ^ (d * M) = 1`, so `c` has only finitely many values. -/
theorem exists_apply_toGalois_eq_of_apply_eq_one {c : WeilGroup k F →ₜ* ℂˣ} {w₀ : WeilGroup k F}
    (hw₀ : degree k F w₀ ≠ 1) (h₀ : c w₀ = 1) :
    ∃ f : Field.absoluteGaloisGroup F →ₜ* ℂˣ, ∀ w, f (toGalois k F w) = c w := by
  obtain ⟨E, _, hE⟩ := exists_forall_mem_fixingSubgroup c
  -- the Galois group of `E` has finite index, so it contains all `M`-th powers for some `M`
  obtain ⟨M, hM, h⟩ : ∃ M ≠ 0, ∀ γ : Gal(AlgebraicClosure F/F), γ ^ M ∈ E.fixingSubgroup := by
    have := E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
    exact ⟨_, Nat.factorial_ne_zero _, fun γ ↦
      Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero γ fun m ↦ Nat.dvd_factorial⟩
  -- so the values of `c` are `N`-th roots of unity for the product `N` of `M` and the degree of `w₀`
  let N := ((degree k F w₀).toAdd * M).natAbs
  have : NeZero N := ⟨by simpa [N, hM] using hw₀⟩
  have hN : (c : WeilGroup k F →* ℂˣ).range ≤ rootsOfUnity N ℂ := by
    rintro _ ⟨w, rfl⟩
    let u := w ^ (degree k F w₀).toAdd * w₀ ^ (-(degree k F w).toAdd)
    have hu : degree k F u = 1 := Multiplicative.toAdd.injective (by simp [u, mul_comm])
    have := hE (u ^ M) (by rw [map_pow, hu, one_pow]) (by rw [map_pow]; exact h _)
    rw [mem_rootsOfUnity, pow_natAbs_eq_one]
    simpa [u, h₀, zpow_mul] using this
  have : Finite (c : WeilGroup k F →* ℂˣ).range := .of_injective _ (Subgroup.inclusion_injective hN)
  obtain ⟨f, hf, hfc⟩ := exists_apply_toGalois_eq (c : WeilGroup k F →* ℂˣ)
    (c.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ))
  exact ⟨⟨f, f.continuous_of_isOpen_ker hf⟩, hfc⟩

/-- **The continuous characters of the Weil group** with values in `ℂˣ`: each is the product of a power of the degree
and the restriction of a continuous character of the absolute Galois group. -/
theorem exists_eq_zpow_degree_mul (c : WeilGroup k F →ₜ* ℂˣ) :
    ∃ (z : ℂˣ) (f : Field.absoluteGaloisGroup F →ₜ* ℂˣ), ∀ w, c w = z ^ (degree k F w).toAdd * f (toGalois k F w) := by
  -- some element `w₀` has a degree that is not zero, for example a Frobenius element at some place
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : WeilGroup k F, degree k F w₀ ≠ 1 := by
    obtain ⟨v⟩ := Place.nonempty (IsGlobalFunctionField.isFunctionField k F)
    obtain ⟨Φ⟩ := nonempty_geometricFrobenius v
    exact ⟨_, Φ.degree_element_ne_one⟩
  -- the power of the degree with the value `c(w₀)` at `w₀`
  obtain ⟨z, hz⟩ := IsRootableBy.surjective_pow ℂˣ ℤ (mt toAdd_eq_zero.1 hw₀) (c w₀)
  obtain ⟨f, hf⟩ := exists_apply_toGalois_eq_of_apply_eq_one (c := c / degreeCharacter k F z) hw₀
    (div_eq_one.2 hz.symm)
  exact ⟨z, f, fun w ↦ by rw [hf]; exact (mul_div_cancel _ _).symm⟩

end Functoriality.WeilGroup
