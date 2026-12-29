/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootGroups.ConjugationWeight
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Group.RootSpaces.Levi.Regular
import Functoriality.Group.RootSpaces.Levi.Restrict

/-!
# The root groups of a split reductive group

Let `G` be a connected reductive group over a field `k`, let `T` be a split maximal torus, and let `α` be a root, that
is, a nontrivial weight of `T` on the Lie algebra. The root space `𝔤_α` is a line. This file shows that for every vector
`e` of `𝔤_α` there is exactly one homomorphism `x : 𝔾ₐ → G` with

* `t x(a) t⁻¹ = x(α(t) a)` for the points `t` of `T`, and
* tangent vector `e`

(`SplitMaximalTorus.existsUnique_rootHom`), and that `x` is a closed immersion if and only if `e ≠ 0`
(`SplitMaximalTorus.surjective_iff_tangentVector_ne_zero`). The image of a closed immersion `x` is the root group `U_α`.
The field is arbitrary, for example finite, or imperfect, and of every characteristic.

## The proof

*Uniqueness.* The general result is `BialgHom.HasConjugationWeight.eq_of_tangentVector_eq`. It applies because `α` is
positive on some cocharacter, and no power `αⁿ` with `n ≥ 2` is a root. In characteristic `p` the tangent vector does
not see a term `aᵖ` in the homomorphism `x`. There is no such term, because `αᵖ` is not a root.

*Existence.* The centralizer `Z` of a suitable cocharacter is a connected reductive group with the maximal torus `T` and
the two roots `α` and `α⁻¹`. Let `ψ` be a cocharacter with `⟨α, ψ⟩ > 0`. In `Z` only the root `α` is positive on `ψ`, so
`exists_hasConjugationWeight_and_surjective` gives a closed immersion `𝔾ₐ → Z` of weight `α`. Its tangent vector spans
the line `𝔤_α`, and scaling `a` scales the tangent vector.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 4.1.4.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.3 and 8.1.
-/

public section

open CategoryTheory TauCeti

universe u

namespace Functoriality.SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- For every root `α` there is a closed immersion `𝔾ₐ → G` of weight `α`. -/
private theorem exists_surjective (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ x : H →ₐc[k] SymmetricAlgebra k k,
      x.HasConjugationWeight T.coordinateMap.hom α ∧ Function.Surjective x := by
  obtain ⟨ψ, hψ, -⟩ := exists_pairing_pos_forall_pairing_ne_zero T hα
  -- There is a cocharacter `ψ₀` such that `α` and `α⁻¹` are the only roots of the reductive group `Z(ψ₀)`.
  obtain ⟨ψ₀, hαψ₀, hψ₀⟩ := exists_pairing_eq_zero_forall_eq_or_eq_inv hH T hα
  let I := Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ₀)
  let T' := splitMaximalTorusQuotient T (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ₀)
  have hZ : Algebra.Smooth k (CommHopfAlgCat.quotient H I) :=
    (reductive_quotient_leviDefiningHopfIdeal_cocharacter hH T ψ₀).smooth
  have hpos : ∀ γ ∈ Derivation.nontrivialAdjointWeights T'.coordinateMap.hom,
      0 < DiagonalizableGroup.pairing γ ψ → γ = α := by
    intro γ hγ hγψ
    obtain ⟨hγ, hγψ₀⟩ := (mem_nontrivialAdjointWeights_splitMaximalTorusQuotient_leviDefiningHopfIdeal_iff T).mp hγ
    refine (hψ₀ γ hγ hγψ₀).resolve_right fun h ↦ ?_
    rw [h, ← zpow_neg_one, DiagonalizableGroup.pairing_zpow_left] at hγψ
    linarith
  obtain ⟨x, hx, hx'⟩ := exists_hasConjugationWeight_and_surjective hψ hpos
    ((finrank_adjointWeightSpace_splitMaximalTorusQuotient_leviDefiningHopfIdeal T hαψ₀).trans
      (finrank_adjointWeightSpace_eq_one hH T hα))
  refine ⟨x.comp (CommHopfAlgCat.mkQuotient H I).hom, ?_, hx'.comp (CommHopfAlgCat.mkQuotient_surjective H I)⟩
  have h := hx.comp (CommHopfAlgCat.mkQuotient H I).hom
  rwa [splitMaximalTorusQuotient_coordinateMap_comp] at h

/-- A homomorphism `𝔾ₐ → G` whose weight is a root is determined by its tangent vector. -/
private theorem eq_of_tangentVector_eq (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x y : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom α) (hy : y.HasConjugationWeight T.coordinateMap.hom α)
    (hxy : tangentVector x = tangentVector y) : x = y := by
  obtain ⟨ψ, hψ, -⟩ := exists_pairing_pos_forall_pairing_ne_zero T hα
  refine hx.eq_of_tangentVector_eq hy hψ (fun n hn ↦ ?_) hxy
  -- A power `α ^ n` that is a root is `α` or `α⁻¹`. The pairing with `ψ` shows that `n = 1`.
  have hn0 : (n : ℤ) ≠ 0 := by
    rintro h
    rw [Int.natCast_eq_zero.mp h, pow_zero] at hn
    exact (Derivation.mem_nontrivialAdjointWeights.mp hn).1 rfl
  have h1 := DiagonalizableGroup.pairing_zpow_left α n ψ
  rw [zpow_natCast] at h1
  rcases eq_or_eq_inv_of_zpow_eq_zpow hH T hα hn hn0 one_ne_zero (by rw [zpow_natCast, zpow_one]) with h | h
  · rw [h] at h1
    exact_mod_cast (mul_eq_right₀ hψ.ne').mp h1.symm
  · rw [h, ← zpow_neg_one, DiagonalizableGroup.pairing_zpow_left] at h1
    have h2 := mul_nonneg (Int.natCast_nonneg n) hψ.le
    linarith

/-- A homomorphism `𝔾ₐ → G` whose weight is a nontrivial character of a split maximal torus, for example a root, is a
closed immersion if and only if its tangent vector is not zero. -/
theorem surjective_iff_tangentVector_ne_zero (T : SplitMaximalTorus k H r)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} (hα : α ≠ 1) {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom α) : Function.Surjective x ↔ tangentVector x ≠ 0 :=
  hx.surjective_iff_tangentVector_ne_zero (not_isOfFinOrder_of_isMulTorsionFree hα)

/-- The image of the differential of a closed immersion `𝔾ₐ → G` whose weight is a root is the whole root space. -/
theorem range_dualCotangentMap_eq_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom α) (hx' : Function.Surjective x) :
    LinearMap.range (Derivation.dualCotangentMap x) = Derivation.adjointWeightSpace T.coordinateMap.hom α := by
  rw [range_dualCotangentMap_eq_span_tangentVector]
  exact hx.span_tangentVector_eq_adjointWeightSpace (tangentVector_ne_zero hx')
    (finrank_adjointWeightSpace_eq_one hH T hα)

/-- Every vector of the root space is a multiple of the tangent vector of a closed immersion `𝔾ₐ → G` whose weight is
the root. -/
private theorem exists_smul_tangentVector_eq (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom α) (hx' : Function.Surjective x)
    {e : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (he : e ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) : ∃ c : k, c • tangentVector x = e := by
  rwa [← range_dualCotangentMap_eq_adjointWeightSpace hH T hα hx hx', range_dualCotangentMap_eq_span_tangentVector,
    Submodule.mem_span_singleton] at he

/-- **Root groups.** Let `α` be a root of a split maximal torus `T` in a connected reductive group, and let `e` be a
vector of the root space of `α`. There is exactly one homomorphism `x : 𝔾ₐ → G` with `t x(a) t⁻¹ = x(α(t) a)` and with
tangent vector `e`. -/
theorem existsUnique_rootHom (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {e : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (he : e ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) :
    ∃! x : H →ₐc[k] SymmetricAlgebra k k, x.HasConjugationWeight T.coordinateMap.hom α ∧ tangentVector x = e := by
  obtain ⟨x, hx, hx'⟩ := exists_surjective hH T hα
  obtain ⟨c, hc⟩ := exists_smul_tangentVector_eq hH T hα hx hx' he
  have hcx := hx.gaScale_comp c
  have hcx' : tangentVector ((gaScale c).comp x) = e := (tangentVector_gaScale_comp x c).trans hc
  exact ⟨_, ⟨hcx, hcx'⟩, fun y hy ↦ eq_of_tangentVector_eq hH T hα hy.1 hcx (hy.2.trans hcx'.symm)⟩

/-- Every homomorphism `𝔾ₐ → G` whose weight is a root `α` is `a ↦ x(c a)` for exactly one scalar `c`, where `x` is a
fixed closed immersion of weight `α`. -/
theorem existsUnique_eq_gaScale_comp (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : H →ₐc[k] SymmetricAlgebra k k} (hx : x.HasConjugationWeight T.coordinateMap.hom α)
    (hx' : Function.Surjective x) (hy : y.HasConjugationWeight T.coordinateMap.hom α) :
    ∃! c : k, y = (gaScale c).comp x := by
  obtain ⟨c, hc⟩ := exists_smul_tangentVector_eq hH T hα hx hx' hy.tangentVector_mem_adjointWeightSpace
  refine ⟨c, eq_of_tangentVector_eq hH T hα hy (hx.gaScale_comp c) ?_, fun d hd ↦ ?_⟩
  · rw [tangentVector_gaScale_comp, hc]
  · refine smul_left_injective k (tangentVector_ne_zero hx') ?_
    dsimp only
    rw [hc, hd, tangentVector_gaScale_comp]

end Functoriality.SplitMaximalTorus
