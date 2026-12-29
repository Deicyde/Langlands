/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootGroups.Cocharacter
import Functoriality.Group.RootGroups.OpenCell
import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Group.RootSpaces.Levi.Restrict
import Functoriality.Group.RootSpaces.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter

/-!
# Points that induce a reflection, written with root groups

Let `T` be a maximal torus of a connected reductive group `G` over an algebraically closed field, let `α` be a root, and
let `x`, `y : 𝔾ₐ → G` be closed immersions that `T` normalizes through `α` and `-α`. Let `ψ` be a cocharacter of `T`
with `⟨α, ψ⟩ = 2`, and let `n` be a point of `G` that normalizes `T` and acts on the characters by the reflection
`χ ↦ χ - ⟨χ, ψ⟩ α`. Then `n = x(b) y(c) t x(d)`, where `t` is a point of `T` and `b` and `c` are not zero
(`SplitMaximalTorus.exists_eq_mul_of_conjugatesBy`). For example, in `SL₂` the matrix with the rows `(0, 1)` and
`(-1, 0)` is `x(1) y(-1) x(1)`.

## The proof

There is a cocharacter `ψ₀` of `T` that is orthogonal to `±α` and to no other root. Its centralizer is a connected
reductive group with the maximal torus `T` and the roots `±α`. The point `n` is in it, and `x` and `y` factor through
it. So let `±α` be the only roots of `G`. Then the subgroups `U(ψ)`, `U(-ψ)` and `Z(ψ)` are the images of `x` and `y`
and the torus `T`, and every rational point of `G` is in `U(ψ) U(-ψ) Z(ψ) U(ψ)`. As `n` conjugates `ψ` to `-ψ`, the
first two factors of `n` are not trivial.

## References

* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.2 and 8.1.
-/

public section

open CategoryTheory TauCeti TauCeti.AdditiveGroup TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv

universe u

namespace Functoriality.SplitMaximalTorus

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The theorem of this file for a group with the roots `±α` and for a point `n` that conjugates `ψ` to `-ψ`. -/
private theorem exists_eq_mul_of_forall_eq_or_eq_inv
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hroots : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, β = α ∨ β = α⁻¹)
    {x y : H →ₐc[k] SymmetricAlgebra k k} (hx : x.HasConjugationWeight T.coordinateMap.hom α)
    (hx' : Function.Surjective x) (hy : y.HasConjugationWeight T.coordinateMap.hom α⁻¹) (hy' : Function.Surjective y)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ} (hψ : 0 < pairing α ψ)
    {n : WithConv (H →ₐ[k] k)} (hn : (T.coordinateMap.hom.cocharacter ψ).conjCocharacter n =
      (T.coordinateMap.hom.cocharacter ψ).oppositeCocharacter) :
    ∃ (b c d : k) (t : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k)),
      b ≠ 0 ∧ c ≠ 0 ∧ n = x⟪b⟫ * y⟪c⟫ * T.coordinateMap.hom.mapDomain t * x⟪d⟫ := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have hinv (β : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) : pairing β⁻¹ ψ = -pairing β ψ := by simp [pairing_def]
  -- The subgroups `U(ψ)`, `U(-ψ)` and `Z(ψ)` are the images of `x` and `y` and the torus.
  have hU {g} (hg : g ∈ unipotent k (T.coordinateMap.hom.cocharacter ψ)) : ∃ a : k, x⟪a⟫ = g :=
    hx.exists_mapDomain_eq_of_mem_unipotent hx' hψ (finrank_adjointWeightSpace_eq_one hH T hα)
      (fun β hβ hβψ ↦ (hroots β hβ).resolve_right fun h ↦ by rw [h, hinv] at hβψ; omega) hg
  have hU' {g} (hg : g ∈ unipotent k (T.coordinateMap.hom.cocharacter ψ).oppositeCocharacter) :
      ∃ a : k, y⟪a⟫ = g := by
    rw [← BialgHom.cocharacter_inv] at hg
    refine hy.exists_mapDomain_eq_of_mem_unipotent hy' (ψ := ψ⁻¹) ?_
      (finrank_adjointWeightSpace_eq_one hH T (inv_mem_nontrivialAdjointWeights hH T hα)) (fun β hβ hβψ ↦ ?_) hg
    · rwa [pairing_inv_right, hinv, neg_neg]
    · refine (hroots β hβ).resolve_left fun h ↦ ?_
      rw [h, pairing_inv_right] at hβψ
      omega
  have hZ {g} (hg : g ∈ levi k (T.coordinateMap.hom.cocharacter ψ)) : ∃ t, T.coordinateMap.hom.mapDomain t = g := by
    refine exists_mapDomain_eq_of_mem_quotientPointsSubgroup_definingIdeal T ?_
    rwa [← leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH T (ψ := ψ) fun β hβ ↦ ?_,
      quotientPointsSubgroup_leviDefiningHopfIdeal]
    rcases hroots β hβ with rfl | rfl
    · exact hψ.ne'
    · rw [hinv]
      omega
  obtain ⟨u, hu, v, hv, z, hz, u', hu', rfl⟩ :=
    exists_eq_unipotent_mul_opposite_mul_levi_mul_unipotent (T.coordinateMap.hom.cocharacter ψ) n
  -- The first two factors are not trivial, because `x(1)` is not trivial.
  have hx₁ : x⟪(1 : k)⟫ ≠ 1 := fun h ↦ one_ne_zero <| BialgHom.mapDomain_gaPointsMulEquiv_symm_injective hx' k <|
    h.trans (by simp only [ofAdd_zero, map_one])
  obtain ⟨hu₁, hv₁⟩ := ne_one_and_ne_one_of_conjCocharacter_eq_oppositeCocharacter hu hv hz hu' hn
    (hx.mapDomain_mem_unipotent hψ 1) hx₁
  obtain ⟨b, rfl⟩ := hU hu
  obtain ⟨c, rfl⟩ := hU' hv
  obtain ⟨t, rfl⟩ := hZ hz
  obtain ⟨d, rfl⟩ := hU hu'
  refine ⟨b, c, d, t, ?_, ?_, rfl⟩
  · rintro rfl
    exact hu₁ (by simp only [ofAdd_zero, map_one])
  · rintro rfl
    exact hv₁ (by simp only [ofAdd_zero, map_one])

/-- The theorem of this file for a point `n` that conjugates `ψ` to `-ψ` and centralizes a cocharacter `ψ₀` that is
orthogonal to `±α` and to no other root. -/
private theorem exists_eq_mul_of_mem_levi (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : H →ₐc[k] SymmetricAlgebra k k} (hx : x.HasConjugationWeight T.coordinateMap.hom α)
    (hx' : Function.Surjective x) (hy : y.HasConjugationWeight T.coordinateMap.hom α⁻¹) (hy' : Function.Surjective y)
    {ψ ψ₀ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ} (hψ : 0 < pairing α ψ)
    (hψ₀ : pairing α ψ₀ = 0)
    (hroots : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, pairing β ψ₀ = 0 → β = α ∨ β = α⁻¹)
    {n : WithConv (H →ₐ[k] k)} (hn : (T.coordinateMap.hom.cocharacter ψ).conjCocharacter n =
      (T.coordinateMap.hom.cocharacter ψ).oppositeCocharacter)
    (hn₀ : n ∈ levi k (T.coordinateMap.hom.cocharacter ψ₀)) :
    ∃ (b c d : k) (t : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k)),
      b ≠ 0 ∧ c ≠ 0 ∧ n = x⟪b⟫ * y⟪c⟫ * T.coordinateMap.hom.mapDomain t * x⟪d⟫ := by
  let I := leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ₀)
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective H I
  let S := splitMaximalTorusQuotient T (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ₀)
  have hS : S.coordinateMap.hom.comp q = T.coordinateMap.hom := splitMaximalTorusQuotient_coordinateMap_comp T _
  -- The homomorphisms `x` and `y` and the point `n` come from the centralizer of `ψ₀`.
  obtain ⟨x', rfl⟩ := hx.exists_comp_mkQuotient_leviDefiningHopfIdeal_eq hψ₀
  obtain ⟨y', rfl⟩ := hy.exists_comp_mkQuotient_leviDefiningHopfIdeal_eq (ψ := ψ₀) (by simpa [pairing_def] using hψ₀)
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal _ (CommAlgCat.of k k)] at hn₀
  obtain ⟨n', hn'⟩ := hn₀
  replace hn' : q.mapDomain n' = n := by
    rw [← hn', BialgHom.mapDomain_apply]
    exact (CommHopfAlgCat.quotientPointsHom_apply H _ (CommAlgCat.of k k) n').symm
  subst hn'
  have hn₁ : ((S.coordinateMap.hom.cocharacter ψ).conjCocharacter n').comp q =
      (S.coordinateMap.hom.cocharacter ψ).oppositeCocharacter.comp q := by
    rw [BialgHom.conjCocharacter_comp, ← BialgHom.oppositeCocharacter_comp, BialgHom.cocharacter_comp, hS]
    exact hn
  obtain ⟨b, c, d, t, hb, hc, h⟩ := exists_eq_mul_of_forall_eq_or_eq_inv
    (reductive_quotient_leviDefiningHopfIdeal_cocharacter hH T ψ₀) S (α := α)
    ((mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff T).mpr ⟨hα, hψ₀⟩)
    (fun β hβ ↦ by
      rw [mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff] at hβ
      exact hroots β hβ.1 hβ.2)
    (BialgHom.HasConjugationWeight.of_comp hq (by rw [hS]; exact hx)) (.of_comp (g := q) hx')
    (BialgHom.HasConjugationWeight.of_comp hq (by rw [hS]; exact hy)) (.of_comp (g := q) hy') hψ
    (DFunLike.ext _ _ (hq.forall.mpr fun f ↦ DFunLike.congr_fun hn₁ f))
  have ht : T.coordinateMap.hom.mapDomain t = q.mapDomain (S.coordinateMap.hom.mapDomain t) := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
    exact congrArg (fun f ↦ BialgHom.mapDomain f t) hS.symm
  refine ⟨b, c, d, t, hb, hc, ?_⟩
  rw [ht, BialgHom.mapDomain_comp, BialgHom.mapDomain_comp, h, map_mul, map_mul, map_mul]
  rfl

/-- **Points that induce a reflection.** Let `x` and `y` be closed immersions `𝔾ₐ → G` that a maximal torus `T` of the
connected reductive group `G` over an algebraically closed field normalizes through a root `α` and through `α⁻¹`. Let
`ψ` be a cocharacter of `T` with `⟨α, ψ⟩ = 2`, and let `n` be a point of `G` that normalizes `T` and acts on the
characters by the reflection `χ ↦ χ α ^ (-⟨χ, ψ⟩)`. Then `n = x(b) y(c) t x(d)` with a point `t` of `T` and nonzero `b`
and `c`. -/
theorem exists_eq_mul_of_conjugatesBy (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : H →ₐc[k] SymmetricAlgebra k k} (hx : x.HasConjugationWeight T.coordinateMap.hom α)
    (hx' : Function.Surjective x) (hy : y.HasConjugationWeight T.coordinateMap.hom α⁻¹) (hy' : Function.Surjective y)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ} (hψ : pairing α ψ = 2)
    {w : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hw : ∀ χ, w χ = χ * α ^ (-pairing χ ψ)) {n : WithConv (H →ₐ[k] k)}
    (hn : T.coordinateMap.hom.ConjugatesBy n w) :
    ∃ (b c d : k) (t : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k)),
      b ≠ 0 ∧ c ≠ 0 ∧ n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * T.coordinateMap.hom.mapDomain t *
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d)) := by
  have hw' (ψ' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (χ) :
      pairing χ (ψ'.comp w) = pairing χ ψ' - pairing χ ψ * pairing α ψ' := by
    rw [pairing_def, MonoidHom.comp_apply, ← pairing_def, hw, pairing_mul_left, pairing_zpow_left]
    ring
  obtain ⟨ψ₀, hψ₀, hroots⟩ := exists_pairing_eq_zero_forall_eq_or_eq_inv hH T hα
  refine exists_eq_mul_of_mem_levi hH T hα hx hx' hy hy' (ψ := ψ) (by omega) hψ₀ hroots ?_ (hn.mem_levi ?_)
  · -- The reflection inverts `ψ`.
    rw [hn.conjCocharacter_cocharacter, ← BialgHom.cocharacter_inv]
    refine congrArg _ (MonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective ?_)
    rw [← pairing_def, ← pairing_def, hw', hψ, pairing_inv_right]
    ring
  · -- The reflection fixes `ψ₀`.
    refine MonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective ?_
    rw [← pairing_def, ← pairing_def, hw', hψ₀, mul_zero, sub_zero]

end Functoriality.SplitMaximalTorus
