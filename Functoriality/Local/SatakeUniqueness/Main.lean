/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.Satake
import Functoriality.Dual.WeylConjugacy
import Functoriality.Group.RationalBorel
import Functoriality.Lemmas.InvariantCharacters
import Functoriality.Local.ChangeOfBorel
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Torus
import Functoriality.Local.SatakeExistence.Main
import Functoriality.Local.SatakeIsomorphism
import Functoriality.Local.SatakeUniqueness.Eigenvalue
import Functoriality.Local.SatakeUniqueness.FrobeniusInvariants
import Functoriality.Local.SatakeUniqueness.Transport
import Functoriality.Local.SatakeUniqueness.WeylGroup
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField

/-!
# The Satake parameter is unique up to conjugation

Let `G` be a connected reductive group over a global function field `F`, and let `σ` be a representation of `G(F_v)`.
The theorem `exists_conj_of_isSatakeParameter` says that two Satake parameters of `σ` are conjugate under the dual group
of `G`. It is the main part of the proof of `Functoriality.IsSatakeParameter.exists_conj`. The representation need not
be irreducible.

## The proof

By definition a representation `σ` with a Satake parameter has a nonzero vector `w` that is fixed by a hyperspecial
subgroup `K`, and it is a constituent of the principal series of an unramified character of a Borel subgroup. Let `x`
and `y` be two parameters. We use the subgroup `K` that belongs to `x` for both.

**1. One Borel subgroup.** The group `K` is the group of integral points of a reductive model `𝒢`. This model has a
maximal split torus `T`, and `T` has a regular cocharacter `ψ`, so that `P(ψ)` is a Borel subgroup. All Borel subgroups
over `F_v` are conjugate to `P(ψ)` under `G(F_v)` (`Group.RationalBorel`). So we may assume that `x` and `y` come from
unramified characters `χ` and `χ'` of the same group `P(ψ)(F_v)`, and from points `τ` and `τ'` of the dual torus. Let
`Y₀` be the group of cocharacters of `T`, let `W₀` be the relative Weyl group, and let `ϖ` be a uniformizer.

**2. The characters are conjugate under `W₀`.** Every function `h` in the Hecke algebra of `K` acts on the vector `w` by
a scalar. This scalar is the value on the Satake transform of `h` of the homomorphism of algebras `ℂ[Y₀] → ℂ` that maps
`μ` to `χ (μ(ϖ))`, and the same is true for `χ'` (`SatakeUniqueness.Eigenvalue`). By the Satake isomorphism
(`Local.SatakeIsomorphism`) every element of `ℂ[Y₀]` that is invariant under `W₀` is the transform of a function `h`. So
the two homomorphisms from `ℂ[Y₀]` to `ℂ` agree on the invariants. Therefore the homomorphisms `μ ↦ χ (μ(ϖ))` and
`μ ↦ χ' (μ(ϖ))` differ by an element of `W₀` (`Lemmas.InvariantCharacters`).

**3. The dual side.** There is a homomorphism `f` from `Y₀` to the cocharacter lattice `Y` of the root datum of `G` such
that `μ` and `f μ` are conjugate over the algebraic closure of `F_v`. The condition on `τ` in the definition of the
Satake parameter says that `τ (f μ) = χ (μ(ϖ))`. The action of `W₀` on `Y₀` comes from the Weyl group of the root
datum (`SatakeUniqueness.Transport`), and the image of `f` is the group of the elements of `Y` that are fixed by the
Frobenius element `Φ` (`SatakeUniqueness.FrobeniusInvariants`). So there is an element `s` of the Weyl group with
`τ' = τ ∘ s` on the elements that are fixed by `Φ`, and then `t_τ ⋊ Φ` and `t_τ' ⋊ Φ` are conjugate under the dual group
(`Dual.WeylConjugacy`).

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, §§3–4.
* A. Borel, *Automorphic L-functions*, §§6–7.
-/

@[expose] public section

open CategoryTheory SemidirectProduct TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {v : Place k F}

/-- An irreducible element of the ring of integers of `F_v` has order `1`. -/
private theorem ord_eq_one_of_irreducible {ϖ : 𝒪[v.Completion]} (hϖ : Irreducible ϖ) :
    v.completionPlace.ord (ϖ : v.Completion) = 1 := by
  obtain ⟨t, ht⟩ := v.completionPlace.exists_isUniformizer
  obtain ⟨π, hπ, hπt⟩ := v.completionPlace.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_of_irreducible _ hπ
    ((MulEquiv.irreducible_iff v.integerCompletionEquiv).mpr hϖ)
  have h : (ϖ : v.Completion) = t * ((e : v.completionPlace.integers) : v.Completion) := by
    rw [← v.coe_integerCompletionEquiv ϖ, ← he, ← Units.val_mk0 ht.ne_zero, ← hπt]
    rfl
  have he₀ : ((e : v.completionPlace.integers) : v.Completion) ≠ 0 := by simp
  rw [h, v.completionPlace.ord_mul ht.ne_zero he₀, v.completionPlace.isUniformizer_iff_ord_eq_one.mp ht,
    (v.completionPlace.isUnit_iff_ord_eq_zero he₀).mp e.isUnit, add_zero]

variable [IsGlobalFunctionField k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {W : Type} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (Points G v.Completion) W}

/-- Two unramified characters of the Borel subgroup `P(ψ)(F_v)` whose principal series have a common constituent with a
vector fixed by the integral points are conjugate under the relative Weyl group on the split torus. -/
private theorem exists_mem_weylGroup_satakeCharacter_eq
    {𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v)} {T : MaximalSplitTorus 𝒢}
    (h𝒢 : 𝒢.IsReductive) {ψ : T.CocharacterGroup} (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {ϖ : 𝒪[v.Completion]} (hϖ : Irreducible ϖ) {u : v.Completionˣ} (hu : (u : v.Completion) = ϖ)
    {χ χ' : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) →* ℂˣ}
    (hχ : IsUnramifiedCharacter χ) (hχ' : IsUnramifiedCharacter χ') (hσ : IsConstituentOfPrincipalSeries χ σ)
    (hσ' : IsConstituentOfPrincipalSeries χ' σ) {w : W}
    (hw : ∀ g, localPointsEquiv G v g ∈ 𝒢.integralPoints → σ g w = w) (hw0 : w ≠ 0) :
    ∃ s ∈ T.weylGroup, ∀ μ, T.satakeCharacter ψ χ' u μ = T.satakeCharacter ψ χ u (s μ) := by
  refine exists_mem_eq_comp_of_forall_lift_eq (W := T.weylGroup) fun p hp ↦ ?_
  -- the invariant `p` is the Satake transform of a function `f`, and both values are the eigenvalue of `f` at `w`
  obtain ⟨f, hf⟩ := (MaximalSplitTorus.satakeEquiv h𝒢 hψ hϖ hu).surjective ⟨p, hp⟩
  obtain rfl : T.satakeTransform u ψ f = p := congrArg Subtype.val hf
  exact smul_left_injective ℂ hw0 ((MaximalSplitTorus.heckeOp_apply_eq_smul h𝒢 hψ hϖ hu hχ hσ hw f).symm.trans
    (MaximalSplitTorus.heckeOp_apply_eq_smul h𝒢 hψ hϖ hu hχ' hσ' hw f))

variable {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {Gd : DualGroup D}
  {Φ : GeometricFrobenius v}

/-- **The Satake parameter is unique up to conjugation**: two Satake parameters of the same representation are conjugate
under the dual group. The representation need not be irreducible. -/
theorem exists_conj_of_isSatakeParameter {x y : Gd.LGroup k} (hx : IsSatakeParameter Gd Φ σ x)
    (hy : IsSatakeParameter Gd Φ σ y) : ∃ g : Gd.Points, y = inl g * x * (inl g)⁻¹ := by
  -- a reductive model for the hyperspecial subgroup, its split torus, and the Borel subgroup `P(ψ)`
  obtain ⟨K, hK, w, hw0, hw⟩ := hx.exists_fixed
  obtain ⟨𝒢, h𝒢, hKG⟩ := hK.exists_smoothModel
  obtain ⟨T⟩ := nonempty_maximalSplitTorus h𝒢
  obtain ⟨ψ, hψ⟩ := T.exists_isRegularCocharacter
  have hG := h𝒢.genericFiber
  have := hG.smooth
  have := hG.geometricallyConnected.connectedSpace
  have hB (B' : HopfIdeal v.Completion (localGroup G v).obj)
      (hB' : B'.IsBorelOver v.Completion (localGroup G v).obj) : ∃ h : Points G v.Completion,
        B' = (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)).conjugate (localPointsEquiv G v h) := by
    obtain ⟨g, hg⟩ := exists_eq_conjugate_parabolicDefiningHopfIdeal (hψ.isBorelOver h𝒢) hB'
    exact ⟨(localPointsEquiv G v).symm g, by rw [hg, ContinuousMulEquiv.apply_symm_apply]⟩
  -- both parameters come from characters of `P(ψ)`
  obtain ⟨χ, τ, hχ, hσχ, ⟨a, rfl⟩, hτ⟩ := hx.exists_principalSeries_of_forall_conjugate _ hB
  obtain ⟨χ', τ', hχ', hσχ', ⟨a', rfl⟩, hτ'⟩ := hy.exists_principalSeries_of_forall_conjugate _ hB
  -- the characters are conjugate under the relative Weyl group
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.Completion]
  let u : v.Completionˣ := Units.mk0 (ϖ : v.Completion) (by simpa using hϖ.ne_zero)
  have hu : v.completionPlace.ord (u : v.Completion) = 1 := ord_eq_one_of_irreducible hϖ
  obtain ⟨s, hs, h⟩ := exists_mem_weylGroup_satakeCharacter_eq h𝒢 hψ hϖ (u := u) rfl hχ hχ' hσχ hσχ'
    (fun g hg ↦ hw g ((hKG g).mp hg)) hw0
  -- the element `r` of the Weyl group of the root datum that belongs to `s`
  obtain ⟨f, hf⟩ := exists_isCocharacterTransport (D := D) (i := Φ.embedding) h𝒢 hψ
  obtain ⟨r, hr, hsr⟩ := hf.exists_weylGroup h𝒢 hψ hs
  have hrange := hf.mem_range_iff h𝒢 hψ
  have hfs (μ : T.CocharacterGroup) : f (s μ) = .ofAdd (RootPairing.Equiv.autFlip D.rootDatum r • (f μ).toAdd) :=
    congrArg Multiplicative.ofAdd (hsr μ)
  -- the elements fixed by Frobenius come from the split torus, so `τ' = τ ∘ r` on these elements
  obtain ⟨g, hg⟩ := Gd.exists_conj_of_forall_weylGroup Φ.element hr (τ := τ) (τ' := τ')
    (fun y hy ↦ by
      obtain ⟨μ, hμ⟩ := (hrange y).mpr hy
      exact (hrange _).mp ⟨s μ, by rw [hfs, hμ, toAdd_ofAdd]⟩)
    (fun y hy ↦ by
      obtain ⟨μ, hμ⟩ := (hrange y).mpr hy
      rw [← hμ, ← hf.satakeCharacter_eq h𝒢 hψ hu hτ', h, hf.satakeCharacter_eq h𝒢 hψ hu hτ, hfs, hμ, toAdd_ofAdd])
  refine ⟨a' * g * a⁻¹, ?_⟩
  rw [hg]
  simp only [map_mul, map_inv]
  group

end Functoriality
