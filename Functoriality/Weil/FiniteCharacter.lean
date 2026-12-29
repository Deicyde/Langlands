/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Characters that are finite on the geometric part

Let `Γ` be a topological group with a subgroup `P`, and let `K` be a topological field. The main example is the Weil
group of an open curve over a finite field, where `P` consists of the elements of degree zero, the geometric part.
`FiniteGeometricCharacters K P` says that every continuous character with values in `Kˣ` of an open subgroup `Γ'` of
finite index in `Γ` has only finitely many values on `Γ' ∩ P`. The property passes to quotients of `Γ`
(`FiniteGeometricCharacters.of_le_map`).

For the Weil group of an open curve over a finite field of characteristic `p` and for `K = ℚ̄_ℓ` this holds if `ℓ ≠ p`:
the open subgroups of finite index are the Weil groups of the finite coverings of the curve, their characters are
characters of idele class groups, and the idele classes of degree zero form a compact group that is, up to finite
groups, a pro-`p` group (`finiteGeometricCharacters_weilGroupOutside` in `Functoriality.ClassField.GeometricCharacter`).
For `ℓ = p` it is false in general, because the unit group `𝒪_vˣ` at a missing point `v` of the curve has infinitely
many independent continuous homomorphisms to `ℤ_p`.

The results on the monodromy groups of parameters (`Functoriality.Dual.Parameter.GeometricMonodromy` and the files that
use it) need only this property of the pair `(Γ, P)`, and no geometry.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
-/

@[expose] public section

namespace Functoriality

/-- Let `P` be a subgroup of a topological group `Γ`, and let `K` be a topological field. **Characters are finite on
`P`** if for every open subgroup `Γ'` of finite index in `Γ` and every continuous character `χ : Γ' → Kˣ` the group
`χ(Γ' ∩ P)` is finite. -/
def FiniteGeometricCharacters (K : Type*) [Field K] [TopologicalSpace K] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (P : Subgroup Γ) : Prop :=
  ∀ Γ' : Subgroup Γ, IsOpen (Γ' : Set Γ) → Γ'.FiniteIndex → ∀ χ : Γ' →ₜ* Kˣ,
    Finite ((P.subgroupOf Γ').map (χ : Γ' →* Kˣ))

/-- **Quotients.** Let `f` be a continuous homomorphism from `Γ₁` to `Γ`, and let `P₁` and `P` be subgroups of `Γ₁` and
`Γ` such that `P` is contained in the image of `P₁`. If characters are finite on `P₁`, then they are finite on `P`. -/
theorem FiniteGeometricCharacters.of_le_map {K : Type*} [Field K] [TopologicalSpace K] {Γ Γ₁ : Type*} [Group Γ]
    [TopologicalSpace Γ] [Group Γ₁] [TopologicalSpace Γ₁] {P : Subgroup Γ} {P₁ : Subgroup Γ₁}
    (h : FiniteGeometricCharacters K P₁) (f : Γ₁ →ₜ* Γ) (hf : P ≤ P₁.map (f : Γ₁ →* Γ)) :
    FiniteGeometricCharacters K P := by
  intro Γ' hΓ' _ χ
  let Γ₁' : Subgroup Γ₁ := Γ'.comap (f : Γ₁ →* Γ)
  let g : Γ₁' →ₜ* Γ' :=
    ⟨(f : Γ₁ →* Γ).subgroupComap Γ', ((map_continuous f).comp continuous_subtypeVal).subtype_mk _⟩
  have := h Γ₁' (hΓ'.preimage (map_continuous f)) inferInstance (χ.comp g)
  refine Finite.of_injective _ (Subgroup.inclusion_injective
    (K := (P₁.subgroupOf Γ₁').map (χ.comp g : Γ₁' →* Kˣ)) ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hf hx
  exact ⟨⟨y, (hyx ▸ x.2 : f y ∈ Γ')⟩, hy, congrArg χ (Subtype.ext hyx)⟩

end Functoriality
