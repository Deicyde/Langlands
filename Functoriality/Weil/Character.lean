/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.CupClass
public import Functoriality.Statement
import Functoriality.Ramification
import Functoriality.Weil.Decomposition
import Functoriality.Weil.Density
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.Topology.Algebra.Group.DenseExtension
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# The characters of the global Weil group

Let `F` be a global function field. A continuous character of its Weil group with values in `ℂˣ` is almost a character
of the absolute Galois group: it is the product of a power of the degree and of a character of the absolute Galois group
of finite order (`WeilGroup.exists_eq_zpow_degree_mul`). It is trivial on inertia at almost all places
(`WeilGroup.finite_setOf_ramified`).

* `WeilGroup.isOpen_ker`: a continuous character has an open kernel, because `ℂˣ` has no small subgroups. So it is
  trivial on the geometric Galois group of some finite extension of `F`.
* `WeilGroup.exists_comp_toGalois_eq`: a homomorphism whose kernel is open and of finite index extends to the absolute
  Galois group. The Weil group is dense there, and it has no other open subgroups of finite index than those induced
  from the Galois group.
* `WeilGroup.exists_comp_toGalois_eq_of_apply_eq_one`: this applies to every continuous character that is trivial at
  some element whose degree is not zero.

*Proof of the first theorem.* Let `w₀` be an element of the Weil group of degree `d ≠ 0`, and choose `z` with
`z ^ d = c(w₀)`. Then the character `w ↦ c(w) * z ^ (-deg w)` is trivial at `w₀`, so it extends to a character of the
absolute Galois group with an open kernel. The values of this character are roots of unity, and `x ↦ exp(2πix)` is an
isomorphism of `ℚ/ℤ` with the group of all roots of unity.
-/

@[expose] public section

open TauCeti Filter
open scoped PlaceCompletionExtension Topology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- A continuous character of the Weil group has an open kernel, because `ℂˣ` has no small subgroups. -/
theorem WeilGroup.isOpen_ker {c : WeilGroup k F →* ℂˣ} (hc : Continuous c) :
    IsOpen (c.ker : Set (WeilGroup k F)) := by
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  have : NonarchimedeanGroup (WeilGroup k F) := inferInstanceAs (NonarchimedeanGroup ↥(MonoidHom.eqLocus _ _))
  exact ContinuousMonoidHom.isOpen_ker_of_nonarchimedean ⟨c, hc⟩ (hasNoSmallSubgroups_units ℂ)

/-- A continuous character of the Weil group is trivial on the geometric Galois group of some finite extension
of `F`. -/
private theorem WeilGroup.exists_forall_mem_fixingSubgroup {c : WeilGroup k F →* ℂˣ} (hc : Continuous c) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ ∀ w, degree k F w = 1 →
      toGalois k F w ∈ (E.fixingSubgroup : Subgroup Gal(AlgebraicClosure F/F)) → c w = 1 := by
  have hind : Topology.IsInducing fun w : WeilGroup k F ↦ (toGalois k F w, degree k F w) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨T, hT, hTc⟩ := mem_comap.1 (hind.nhds_eq_comap 1 ▸ (isOpen_ker hc).mem_nhds (one_mem c.ker))
  obtain ⟨U, hU, Z, hZ, hUZ⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) U).1 hU
  exact ⟨E, hE, fun w hd hw ↦ hTc (hUZ ⟨hEU hw, by simpa [hd] using mem_of_mem_nhds hZ⟩)⟩

/-- A homomorphism from the Weil group whose kernel is open and of finite index is the restriction of a homomorphism
from the absolute Galois group with an open kernel. -/
theorem WeilGroup.exists_comp_toGalois_eq {J : Type*} [MulOneClass J] (φ : WeilGroup k F →* J) [φ.ker.FiniteIndex]
    (hφ : IsOpen (φ.ker : Set (WeilGroup k F))) :
    ∃ f : Field.absoluteGaloisGroup F →* J, IsOpen (f.ker : Set (Field.absoluteGaloisGroup F)) ∧
      f.comp (toGalois k F) = φ := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_comap_toGalois_le hφ
  exact denseRange_toGalois.exists_isOpen_ker_comp_eq φ V.mem_nhds_one fun w hw ↦ hV hw

/-- Let `c` be a continuous character of the Weil group that is trivial at some element `w₀` whose degree is not zero.
Then `c` is the restriction of a character of the absolute Galois group with an open kernel.

*Proof.* The character `c` is trivial on the geometric Galois group of some finite extension of `F`, so there is some
`M ≥ 1` with `c(u) ^ M = 1` for all `u` of degree zero. Let `d` be the degree of `w₀`. For an element `w` of degree `n`
take `u = w ^ d * w₀ ^ (-n)`. This gives `c(w) ^ (d * M) = 1`, so `c` has only finitely many values. -/
theorem WeilGroup.exists_comp_toGalois_eq_of_apply_eq_one {c : WeilGroup k F →* ℂˣ} (hc : Continuous c)
    {w₀ : WeilGroup k F} (hw₀ : degree k F w₀ ≠ 1) (h₀ : c w₀ = 1) :
    ∃ f : Field.absoluteGaloisGroup F →* ℂˣ, IsOpen (f.ker : Set (Field.absoluteGaloisGroup F)) ∧
      f.comp (toGalois k F) = c := by
  obtain ⟨E, _, hE⟩ := exists_forall_mem_fixingSubgroup hc
  -- the Galois group of `E` has finite index, so it contains all `M`-th powers for some `M`
  obtain ⟨M, hM, h⟩ : ∃ M ≠ 0, ∀ γ : Gal(AlgebraicClosure F/F), γ ^ M ∈ E.fixingSubgroup := by
    have := E.fixingSubgroup.quotient_finite_of_isOpen E.fixingSubgroup_isOpen
    exact ⟨_, Nat.factorial_ne_zero _, fun γ ↦
      Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero γ fun m ↦ Nat.dvd_factorial⟩
  -- so the values of `c` are `N`-th roots of unity for the product `N` of `M` and the degree of `w₀`
  let N := ((degree k F w₀).toAdd * M).natAbs
  have : NeZero N := ⟨by simpa [N, hM] using hw₀⟩
  have hN : c.range ≤ rootsOfUnity N ℂ := by
    rintro _ ⟨w, rfl⟩
    let u := w ^ (degree k F w₀).toAdd * w₀ ^ (-(degree k F w).toAdd)
    have hu : degree k F u = 1 := Multiplicative.toAdd.injective (by simp [u, mul_comm])
    have := hE (u ^ M) (by rw [map_pow, hu, one_pow]) (by rw [map_pow]; exact h _)
    rw [mem_rootsOfUnity, pow_natAbs_eq_one]
    simpa [u, h₀, zpow_mul] using this
  have : Finite c.range := .of_injective _ (Subgroup.inclusion_injective hN)
  exact exists_comp_toGalois_eq c (isOpen_ker hc)

/-- A character of the absolute Galois group with an open kernel has the form `σ ↦ exp(2πi * χ(σ))`, for a character `χ`
with values in `ℚ/ℤ` and an open kernel. -/
private theorem exists_galoisCharacter_eq {f : Field.absoluteGaloisGroup F →* ℂˣ}
    (hf : IsOpen (f.ker : Set (Field.absoluteGaloisGroup F))) :
    ∃ (e : Multiplicative (AddCircle (1 : ℚ)) →* ℂˣ) (χ : GaloisCharacter F),
      IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F))) ∧
        ∀ σ, f σ = e (.ofAdd (χ (.ofMul (absoluteGaloisGroupRestrictEquiv F σ)))) := by
  let r := (absoluteGaloisGroupRestrictEquiv F).symm
  -- the values of `f` are roots of unity
  obtain ⟨n, hn, hfn⟩ := isOfFinOrder_iff_pow_eq_one.1 (f.isOfFinOrder_of_isOpen_ker hf)
  choose χ hχ using fun σ ↦ mem_range_expCircle_iff.2 ⟨n, hn.ne', congrArg Units.val (DFunLike.congr_fun hfn (r σ))⟩
  let χ' : GaloisCharacter F := AddMonoidHom.mk' (fun σ ↦ χ σ.toMul) fun a b ↦
    expCircle_injective (by simp [AddChar.map_add_eq_mul, hχ])
  refine ⟨expCircle.toMonoidHom.toHomUnits, χ', ?_, fun σ ↦ Units.ext ?_⟩
  · convert hf.preimage (r.continuous.comp continuous_toMul)
    ext σ
    change χ σ.toMul = 0 ↔ f (r σ.toMul) = 1
    rw [← expCircle_eq_one_iff, hχ, Units.val_eq_one]
  · simpa [r, χ'] using (hχ (absoluteGaloisGroupRestrictEquiv F σ)).symm

/-- **The continuous characters of the Weil group** with values in `ℂˣ`: each is the product of a power of the degree
and a character of the absolute Galois group of finite order. -/
theorem WeilGroup.exists_eq_zpow_degree_mul {c : WeilGroup k F →* ℂˣ} (hc : Continuous c) :
    ∃ (z : ℂˣ) (e : Multiplicative (AddCircle (1 : ℚ)) →* ℂˣ) (χ : GaloisCharacter F),
      IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F))) ∧ ∀ w, c w =
        z ^ (degree k F w).toAdd * e (.ofAdd (χ (.ofMul (absoluteGaloisGroupRestrictEquiv F (toGalois k F w))))) := by
  -- some element `w₀` of a decomposition group has a degree that is not zero
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : WeilGroup k F, degree k F w₀ ≠ 1 := by
    obtain ⟨v⟩ := Place.nonempty (IsGlobalFunctionField.isFunctionField k F)
    obtain ⟨d, g, hd, hg⟩ := exists_constantAction_decompositionHom_eq_pow (IsAlgClosed.lift : PlaceEmbedding v)
    exact ⟨⟨(_, .ofAdd (d : ℤ)), hg.trans (zpow_natCast _ _).symm⟩, fun h ↦ hd (Int.natCast_eq_zero.1 h)⟩
  -- the character `p` is the power of the degree with `p(w₀) = c(w₀)`
  obtain ⟨z, hz⟩ := IsRootableBy.surjective_pow ℂˣ ℤ (mt toAdd_eq_zero.1 hw₀) (c w₀)
  let p : WeilGroup k F →* ℂˣ := (zpowersHom ℂˣ z).comp (degree k F)
  have hp : Continuous p := (continuous_of_discreteTopology (f := zpowersHom ℂˣ z)).comp (continuous_degree k F)
  -- so `c / p` extends to the Galois group
  obtain ⟨f, hf, hfc⟩ := exists_comp_toGalois_eq_of_apply_eq_one (c := c / p) (hc.div' hp) hw₀ (div_eq_one.2 hz.symm)
  obtain ⟨e, χ, hχ, h⟩ := exists_galoisCharacter_eq hf
  refine ⟨z, e, χ, hχ, fun w ↦ ?_⟩
  rw [← h, ← MonoidHom.comp_apply, hfc]
  exact (mul_div_cancel (p w) (c w)).symm

/-- A continuous character of the Weil group is trivial on inertia at almost all places. -/
theorem WeilGroup.finite_setOf_ramified {c : WeilGroup k F →* ℂˣ} (hc : Continuous c) :
    {v : Place k F | ¬ ∀ w, IsInertiaElement v w → c w = 1}.Finite := by
  obtain ⟨E, _, hE⟩ := exists_forall_mem_fixingSubgroup hc
  exact (eventually_cofinite.1 (eventually_mem_fixingSubgroup (k := k) E)).subset fun v hv h ↦
    hv fun w hw ↦ hE w hw.degree_eq_one (h w hw)

end Functoriality
