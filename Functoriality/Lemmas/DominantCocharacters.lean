/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SubgroupPoints
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Generic and dominant cocharacters

Let `D` be a smooth connected affine group over an algebraically closed field `K`. A cocharacter `μ : 𝔾ₘ → D` has the
centralizer `Z_D(μ)` and the parabolic subgroup `P_μ` of the points `g` for which `μ(t) g μ(t)⁻¹` has a limit for
`t → 0`.

* `exists_cocharacter_forall_commute`: every torus `A` in `D` has a cocharacter `μ` with `Z_D(μ) = Z_D(A)`.
* `exists_eq_cocharacter`: a cocharacter of `D` with values in the diagonalizable group with the character group `X` is
  given by a homomorphism from `X` to `ℤ`.
* `exists_conjCocharacter_eq_cocharacter`: let `D` be reductive, with a maximal torus `T` and a Borel subgroup `B ⊇ T`,
  and let `K` have characteristic zero. Every cocharacter of `D` is conjugate to a dominant one, that is to a
  cocharacter `ψ` of `T` with `B ⊆ P_ψ`.

*Proofs.* The torus `A` acts on the Lie algebra of `D` with finitely many weights, so it has a cocharacter `μ` that is
nontrivial on every nontrivial weight. Then the weights of `A` on the Lie algebra of `Z_D(μ)` are trivial, and `A` is
central in the connected group `Z_D(μ)`.

For the last statement, the image of a cocharacter is a torus, so it lies in a maximal torus, and after conjugation in
`T`. Hence the cocharacter is a homomorphism `ψ₁` from the characters of `T` to `ℤ`. Let `ψ₀` be such a homomorphism
that does not vanish on any root. For large `N` the homomorphism `ψ₂ = N ψ₁ + ψ₀` does not vanish on any root either, so
`P_{ψ₂}` is a Borel subgroup, and `P_{ψ₂} ⊆ P_{ψ₁}`, because `ψ₁` is not negative on the roots on which `ψ₂` is
positive. The normalizer of `T` permutes the Borel subgroups that contain `T` transitively, so one of its points
conjugates `P_{ψ₂}` to `B` and `ψ₁` to a dominant cocharacter.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d, §17.b and Chapter 21.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups* (2015), §2.1.
-/

@[expose] public section

open TauCeti CategoryTheory TauCeti.Cocharacter TauCeti.CommHopfAlgCat

namespace Functoriality

universe u

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-! ### A generic cocharacter of a torus -/

/-- Let `ψ` be a cocharacter of a diagonalizable subgroup of `D` that is nontrivial on all nontrivial weights on the Lie
algebra of `D`. Then the diagonalizable group is central in the centralizer of `ψ`. -/
private theorem isCentralPoint_liftBialgHom {X : Type u} [CommGroup X] [Algebra.Smooth K H]
    [ConnectedSpace (PrimeSpectrum H)] (π : H →ₐc[K] MonoidAlgebra K X) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    HopfAlgebra.IsCentralPoint (.toConv (Bialgebra.Quotient.liftBialgHom
      (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal π
      (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)).toAlgHom) := by
  set I := leviDefiningHopfIdeal (π.cocharacter ψ)
  set πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  let f := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  have hf : Function.Surjective f := Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  have hπ : πI.comp f = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  have hc : geometricallyConnectedCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I).obj :=
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
  refine (BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty hc πI).mpr
    (Set.eq_empty_of_forall_notMem fun χ hχ ↦ ?_)
  -- the cocharacter `ψ` is central in its centralizer, so every weight `χ` on the Lie algebra of it is trivial on `ψ`
  have hbot : leviDefiningHopfIdeal (πI.cocharacter ψ) = ⊥ := by
    rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective f hf, BialgHom.cocharacter_comp, hπ,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hf, HopfIdeal.kerOfSurjective_mkBialgHom]
  have h₀ := (BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff hc πI ψ).mp hbot χ hχ
  -- but `χ` is also a weight on the Lie algebra of the whole group
  obtain ⟨hχ₁, hχ₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hχ
  obtain ⟨y, hy, hy₀⟩ := (Submodule.ne_bot_iff _).mp hχ₂
  refine hψ χ (Derivation.mem_nontrivialAdjointWeights.mpr ⟨hχ₁, (Submodule.ne_bot_iff _).mpr
    ⟨Derivation.dualCotangentMap f y, ?_, ?_⟩⟩) h₀
  · rw [← hπ]
    exact (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff f hf πI χ y).mpr hy
  · exact (map_ne_zero_iff _ (f.dualCotangentMap_injective_of_surjective hf)).mpr hy₀

/-- Every torus `A` in a smooth connected group `D` over an algebraically closed field has a cocharacter `μ` whose
centralizer `Z_D(μ)` is the centralizer of `A`: the points of `Z_D(μ)` commute with the points of `A`. -/
theorem exists_cocharacter_forall_commute [IsAlgClosed K] [Algebra.Smooth K H] [ConnectedSpace (PrimeSpectrum H)]
    {A : HopfIdeal K H} (hA : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H A)) :
    ∃ μ : H →ₐc[K] LaurentPolynomial K, A ≤ HopfIdeal.ker μ ∧ leviDefiningHopfIdeal μ ≤ A ∧
      ∀ a ∈ subgroupPoints A, ∀ x ∈ levi K μ, Commute a x := by
  -- a coordinate map of the split torus `A`
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff K _).mp (torusCommHopfAlgProperty.split K _ hA)
  obtain ⟨π, hπ, rfl⟩ : ∃ (π : H →ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = A := by
    let e : CommHopfAlgCat.quotient H.obj A ≅ _ := ((ObjectProperty.ι _).mapIso i).symm
    exact ⟨(CommHopfAlgCat.mkQuotient H.obj A ≫ e.hom).hom, CommHopfAlgCat.mkQuotient_comp_hom_surjective e,
      CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom e⟩
  -- a cocharacter that is nontrivial on the nontrivial weights of `A` on the Lie algebra
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero (Derivation.finite_nontrivialAdjointWeights π)
    fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl
  refine ⟨π.cocharacter ψ, fun x hx ↦ ?_, fun x hx ↦ ?_, fun a ha x hx ↦ ?_⟩
  · exact (HopfIdeal.mem_ker _).mpr (π.ker_le_ker_cocharacter ψ ((HopfIdeal.mem_kerOfSurjective π hπ).mp hx))
  · exact (HopfIdeal.mem_kerOfSurjective π hπ).mpr (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ hx)
  · obtain ⟨t, rfl⟩ := (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ (.of K K)).le ha
    obtain ⟨x, rfl⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mpr
      (mem_subgroupPoints_iff.mp ((quotientPointsSubgroup_leviDefiningHopfIdeal (π.cocharacter ψ) (.of K K)).ge hx))
    have h := (HopfAlgebra.isCentralPoint_def _).mp (isCentralPoint_liftBialgHom π hψ) t.ofConv x
    convert h.map (BialgHom.mapDomain (A := K)
      (Bialgebra.Quotient.mkBialgHom (R := K) (leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal)) using 1
    exact WithConv.ofConv_injective (AlgHom.ext fun c ↦ by simp)

/-! ### Dominant cocharacters -/

/-- A cocharacter with values in a closed diagonalizable subgroup with the character group `X` is given by a
homomorphism from `X` to `ℤ`. -/
theorem exists_eq_cocharacter {X : Type*} [CommGroup X] {π : H →ₐc[K] MonoidAlgebra K X} (hπ : Function.Surjective π)
    {μ : H →ₐc[K] LaurentPolynomial K} (h : HopfIdeal.kerOfSurjective π hπ ≤ HopfIdeal.ker μ) :
    ∃ ψ : X →* Multiplicative ℤ, μ = π.cocharacter ψ := by
  -- `μ` is the composition of `π` with a homomorphism `f` between group algebras
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ
  obtain ⟨f, hf⟩ : ∃ f : MonoidAlgebra K X →ₐc[K] MonoidAlgebra K (Multiplicative ℤ), ∀ x, f (π x) = e (μ x) := by
    let μ' := Bialgebra.Quotient.liftBialgHom (HopfIdeal.kerOfSurjective π hπ).toIdeal μ
      fun x hx ↦ (HopfIdeal.mem_ker μ).mp (h hx)
    refine ⟨(e.toBialgHom.comp μ').comp (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom, fun x ↦ ?_⟩
    simpa using Bialgebra.Quotient.liftBialgHom_mk ..
  -- and `f` is given by a homomorphism of the groups
  refine ⟨(MonoidAlgebra.mapDomainBialgHomMulEquiv (R := K)).symm (.toConv f), ?_⟩
  have h := congrArg WithConv.ofConv ((MonoidAlgebra.mapDomainBialgHomMulEquiv (R := K)).apply_symm_apply (.toConv f))
  ext x : 1
  apply e.injective
  have h' := DFunLike.congr_fun (BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter π
    ((MonoidAlgebra.mapDomainBialgHomMulEquiv (R := K)).symm (.toConv f))) x
  exact (hf x).symm.trans ((DFunLike.congr_fun h (π x)).symm.trans h'.symm)

/-- Let `S` be a finite set of nontrivial characters of a split torus. For every cocharacter `ψ` there is a cocharacter
that does not vanish on `S`, and that is negative on the characters in `S` on which `ψ` is negative. -/
private theorem exists_regular {σ : Type*} {S : Set (Multiplicative (σ →₀ ℤ))} (hS : S.Finite) (h₁ : 1 ∉ S)
    (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    ∃ ψ' : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ, (∀ χ ∈ S, DiagonalizableGroup.pairing χ ψ' ≠ 0) ∧
      ∀ χ ∈ S, 0 ≤ DiagonalizableGroup.pairing χ ψ' → 0 ≤ DiagonalizableGroup.pairing χ ψ := by
  obtain ⟨ψ₀, hψ₀⟩ := SplitTorus.exists_forall_pairing_ne_zero hS h₁
  obtain ⟨N, hN⟩ := (hS.image fun χ ↦ |DiagonalizableGroup.pairing χ ψ₀|).bddAbove
  have h (χ) (hχ : χ ∈ S) : |DiagonalizableGroup.pairing χ ψ₀| ≤ N := hN ⟨χ, hχ, rfl⟩
  have h' (χ) : DiagonalizableGroup.pairing χ (ψ ^ (N + 1) * ψ₀) =
      (N + 1) * DiagonalizableGroup.pairing χ ψ + DiagonalizableGroup.pairing χ ψ₀ := by
    rw [DiagonalizableGroup.pairing_mul_right, DiagonalizableGroup.pairing_zpow_right]
  -- where `ψ` does not vanish, `ψ ^ (N + 1) * ψ₀` has the sign of `ψ`
  refine ⟨ψ ^ (N + 1) * ψ₀, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩ <;> rw [h'] <;> obtain ⟨h₂, h₃⟩ := abs_le.mp (h χ hχ)
  · rcases lt_trichotomy (DiagonalizableGroup.pairing χ ψ) 0 with ha | ha | ha
    · exact ne_of_lt (by nlinarith)
    · simpa [ha] using hψ₀ χ hχ
    · exact ne_of_gt (by nlinarith)
  · intro h₀
    by_contra! ha
    nlinarith

/-- The image of a conjugate cocharacter is the conjugate of the image. -/
theorem ker_conjCocharacter (μ : H →ₐc[K] LaurentPolynomial K) (g : WithConv (H →ₐ[K] K)) :
    HopfIdeal.ker (μ.conjCocharacter g) = (HopfIdeal.ker μ).conjugate g := by
  ext x
  rw [HopfIdeal.mem_ker, HopfIdeal.mem_conjugate, HopfIdeal.mem_ker, BialgHom.conjCocharacter_apply]

/-- **Every cocharacter is conjugate to a dominant one.** Let `D` be connected and reductive over an algebraically
closed field of characteristic zero, with a maximal torus `T` and a Borel subgroup `B ⊇ T`. Every cocharacter of `D` is
conjugate to a cocharacter `ψ` of `T` whose parabolic subgroup `P_ψ` contains `B`. -/
theorem exists_conjCocharacter_eq_cocharacter [CharZero K] (hD : reductiveCommHopfAlgProperty K H) {r : ℕ}
    (T : SplitMaximalTorus K H.obj r) {B : HopfIdeal K H} (hB : HopfIdeal.IsBorelOverAlgClosed K H B)
    (hBT : B ≤ T.definingIdeal) (μ : H →ₐc[K] LaurentPolynomial K) :
    ∃ (g : WithConv (H →ₐ[K] K)) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      μ.conjCocharacter g = T.coordinateMap.hom.cocharacter ψ ∧
        parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤ B := by
  have : IsAlgClosed K := ((HopfIdeal.isBorelOverAlgClosed_iff K H B).mp hB).1
  have := hD.smooth
  have := hD.geometricallyConnected.connectedSpace
  have hT := T.isMaximalTorus_definingIdeal
  -- a conjugate of `μ` is a cocharacter `ψ₁` of `T`, because the image of `μ` lies in a maximal torus
  obtain ⟨T₁, hT₁, hT₁'⟩ := HopfIdeal.exists_isMaximalTorus_le H
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom μ))
  obtain ⟨g₁, hg₁⟩ := hT₁'.exists_conjugate_eq hT
  have h₁ : T.definingIdeal ≤ HopfIdeal.ker (μ.conjCocharacter g₁) := by
    rw [ker_conjCocharacter, ← hg₁]
    exact HopfIdeal.conjugate_mono g₁ hT₁
  obtain ⟨ψ₁, hψ₁⟩ := exists_eq_cocharacter T.surjective (T.definingIdeal_eq_kerOfSurjective ▸ h₁)
  -- the parabolic subgroup of `ψ₁` contains the Borel subgroup of a regular cocharacter `ψ₂` of `T`
  obtain ⟨ψ₂, hψ₂, h₂⟩ := exists_regular (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    (fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl) ψ₁
  have hP := (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff T.coordinateMap.hom ψ₂ ψ₁).mpr h₂
  -- which is conjugate to `B` by a point `n` of the normalizer of `T`
  obtain ⟨n, hn, rfl⟩ := hT.exists_mem_stabilizer_conjugate_eq
    (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hD hψ₂) hB
    ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ₂)) hBT
  have h₃ : T.definingIdeal ≤ HopfIdeal.ker (μ.conjCocharacter (n * g₁)) := by
    rw [← BialgHom.conjCocharacter_conjCocharacter, ker_conjCocharacter]
    exact (MulAction.mem_stabilizer_iff.mp hn).ge.trans (HopfIdeal.conjugate_mono n h₁)
  obtain ⟨ψ, hψ⟩ := exists_eq_cocharacter T.surjective (T.definingIdeal_eq_kerOfSurjective ▸ h₃)
  refine ⟨n * g₁, ψ, hψ, ?_⟩
  rw [← hψ, ← BialgHom.conjCocharacter_conjCocharacter, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, hψ₁]
  exact HopfIdeal.conjugate_mono n hP

end Functoriality
