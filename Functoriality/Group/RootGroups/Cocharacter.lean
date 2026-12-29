/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootGroups.Basic
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.Smooth

/-!
# Root groups and the subgroups of a cocharacter

Let a diagonalizable group `D(X) → G` normalize a homomorphism `x : 𝔾ₐ → G` through a character `α`, and let `ψ` be a
cocharacter of `D(X)`. Then `ψ(t) x(a) ψ(t)⁻¹ = x(t ^ ⟨α, ψ⟩ a)`. So the pairing `⟨α, ψ⟩` decides in which of the
subgroups of `ψ` the points of `x` lie, for values in every algebra:

* `BialgHom.HasConjugationWeight.mapDomain_mem_unipotent`: they lie in `U(ψ)` if `⟨α, ψ⟩ > 0`. So `x` vanishes on the
  ideal of this closed subgroup (`BialgHom.HasConjugationWeight.apply_eq_zero_of_mem_unipotentDefiningHopfIdeal`).
* `BialgHom.HasConjugationWeight.mapDomain_mem_levi`: they lie in the centralizer `Z(ψ)` if `⟨α, ψ⟩ = 0`. So `x` factors
  through this closed subgroup (`BialgHom.HasConjugationWeight.exists_comp_mkQuotient_leviDefiningHopfIdeal_eq`).

Over a field, let `α` be the only weight of `D(X)` on the Lie algebra of `G` that is positive on `ψ`, let its weight
space be a line, and let `x` be a closed immersion. Then `x` is an isomorphism onto `U(ψ)`
(`BialgHom.HasConjugationWeight.unipotentDefiningHopfIdeal_eq_kerOfSurjective`). Indeed the image of `x` and `U(ψ)` have
the same Lie algebra, the image is smooth, and `U(ψ)` is connected. The group `G` does not have to be reductive or
smooth, and the characteristic is arbitrary.
-/

public section

open CategoryTheory TauCeti TauCeti.AdditiveGroup TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv

universe u v w w₁ w₂

namespace Functoriality

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

section Ring

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} {ψ : X →* Multiplicative ℤ}

/-- A closed immersion from the additive group is injective on points. -/
theorem _root_.BialgHom.mapDomain_gaPointsMulEquiv_symm_injective (hx : Function.Surjective x) (A : Type w₂)
    [CommRing A] [Algebra R A] : Function.Injective fun a : A ↦ x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) :=
  (BialgHom.mapDomain_injective_of_surjective x hx).comp
    (gaPointsMulEquiv.symm.injective.comp Multiplicative.ofAdd.injective)

/-- The coordinate morphism of `x : 𝔾ₐ → G`, as a point of `G` over the coordinate ring of `𝔾ₐ`, is the point `x(a)`
for the coordinate `a` of `𝔾ₐ`. -/
theorem _root_.BialgHom.mapDomain_gaPointsMulEquiv_symm_ι (x : H →ₐc[R] SymmetricAlgebra R R) :
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (SymmetricAlgebra.ι R R 1))) =
      toConv (x : H →ₐ[R] SymmetricAlgebra R R) := by
  rw [← gaPointsMulEquiv_toConv_id, MulEquiv.symm_apply_apply, BialgHom.mapDomain_apply]
  exact congrArg toConv (AlgHom.id_comp _)

/-- The weight of a homomorphism from the additive group into a closed subgroup can be computed in the whole group. -/
theorem _root_.BialgHom.HasConjugationWeight.of_comp {H' : Type w₁} [CommRing H'] [HopfAlgebra R H'] {f : H' →ₐc[R] H}
    (hf : Function.Surjective f) (hx : (x.comp f).HasConjugationWeight (π.comp f) α) : x.HasConjugationWeight π α := by
  rw [BialgHom.hasConjugationWeight_iff] at hx ⊢
  apply BialgHom.mapDomain_injective_of_surjective f hf
  simpa only [map_mul, BialgHom.mapDomain_comp, MonoidHom.comp_apply] using hx

variable {A : Type w₂} [CommRing A] [Algebra R A]

/-- The constant point of `G` over `A[T;T⁻¹]` that is given by `x(a)`. -/
private theorem constPoint_mapDomain (x : H →ₐc[R] SymmetricAlgebra R R) (a : A) :
    constPoint A x⟪a⟫ = x⟪LaurentPolynomial.C a⟫ := by
  rw [constPoint_apply, ← AlgHom.mapValue_apply, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    LaurentPolynomial.C_eq_algebraMap, IsScalarTower.toAlgHom_apply]

/-- Conjugation by the generic point `T` of the cocharacter `ψ` multiplies the parameter of `x` by `T ^ ⟨α, ψ⟩`. -/
theorem _root_.BialgHom.HasConjugationWeight.conjugate_mapDomain (hx : x.HasConjugationWeight π α)
    (ψ : X →* Multiplicative ℤ) (a : A) :
    conjugate A (π.cocharacter ψ) (x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a))) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (LaurentPolynomial.T (pairing α ψ) * LaurentPolynomial.C a))) := by
  rw [conjugate_apply, genericPoint_eq_pointsHom, constPoint_mapDomain, hx.pointsHom_mul_mapDomain,
    mul_inv_cancel_right, LaurentPolynomial.genericUnit_zpow_val]

/-- A homomorphism `x : 𝔾ₐ → G` whose weight `α` is positive on the cocharacter `ψ` has its points in `U(ψ)`: the
conjugates `ψ(t) x(a) ψ(t)⁻¹ = x(t ^ ⟨α, ψ⟩ a)` have the limit `1` for `t → 0`. -/
theorem _root_.BialgHom.HasConjugationWeight.mapDomain_mem_unipotent (hx : x.HasConjugationWeight π α)
    (hψ : 0 < pairing α ψ) (a : A) :
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) ∈ unipotent A (π.cocharacter ψ) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hψ.le
  have hn₀ : n ≠ 0 := by omega
  -- The conjugate `x(T ^ n a)` extends over the origin, with value `x(0) = 1` there.
  have hF : ofPolyPoint A x⟪(Polynomial.X ^ n * Polynomial.C a : Polynomial A)⟫ =
      conjugate A (π.cocharacter ψ) x⟪a⟫ := by
    rw [hx.conjugate_mapDomain, ofPolyPoint_def, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, hn]
    simp
  have h₀ : ((Polynomial.aeval (0 : A)).restrictScalars R) (Polynomial.X ^ n * Polynomial.C a) = 0 := by simp [hn₀]
  refine mem_unipotent_iff.mpr ⟨mem_parabolic_of_eq hF, ?_⟩
  rw [limit_apply, extend_unique (g := ⟨_, mem_parabolic_of_eq hF⟩) hF, evalZeroPoint_def,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, h₀, ofAdd_zero, map_one, map_one]

/-- A homomorphism `x : 𝔾ₐ → G` whose weight pairs to zero with the cocharacter `ψ` has its points in the centralizer
of `ψ`. -/
theorem _root_.BialgHom.HasConjugationWeight.mapDomain_mem_levi (hx : x.HasConjugationWeight π α) (hψ : pairing α ψ = 0)
    (a : A) : x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) ∈ levi A (π.cocharacter ψ) := by
  rw [mem_levi_iff, hx.conjugate_mapDomain, hψ, LaurentPolynomial.T_zero, one_mul, constPoint_mapDomain]

end Ring

/-- A homomorphism `x : 𝔾ₐ → G` whose weight pairs to zero with the cocharacter `ψ` factors through the centralizer of
`ψ`. -/
theorem _root_.BialgHom.HasConjugationWeight.exists_comp_mkQuotient_leviDefiningHopfIdeal_eq {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} {X : Type w} [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}
    {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} {ψ : X →* Multiplicative ℤ} (hx : x.HasConjugationWeight π α)
    (hψ : pairing α ψ = 0) :
    ∃ x' : CommHopfAlgCat.quotient H (leviDefiningHopfIdeal (π.cocharacter ψ)) →ₐc[R] SymmetricAlgebra R R,
      x'.comp (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal (π.cocharacter ψ))).hom = x := by
  have h := hx.mapDomain_mem_levi hψ (SymmetricAlgebra.ι R R 1)
  rw [BialgHom.mapDomain_gaPointsMulEquiv_symm_ι, ← quotientPointsSubgroup_leviDefiningHopfIdeal _ (CommAlgCat.of R _),
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  exact ⟨Bialgebra.Quotient.liftBialgHom _ x h, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _⟩

/-- A homomorphism `x : 𝔾ₐ → G` whose weight is positive on the cocharacter `ψ` factors through `U(ψ)`. In terms of the
coordinate rings: `x` vanishes on the ideal of `U(ψ)`. -/
theorem _root_.BialgHom.HasConjugationWeight.apply_eq_zero_of_mem_unipotentDefiningHopfIdeal {R H : Type u} {X : Type w}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}
    {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} {ψ : X →* Multiplicative ℤ} (hx : x.HasConjugationWeight π α)
    (hψ : 0 < pairing α ψ) {f : H} (hf : f ∈ (π.cocharacter ψ).unipotentDefiningHopfIdeal) : x f = 0 := by
  have h := hx.mapDomain_mem_unipotent hψ (SymmetricAlgebra.ι R R 1)
  rw [BialgHom.mapDomain_gaPointsMulEquiv_symm_ι, ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  exact h f hf

/-- Let `α` be the only nontrivial weight on the Lie algebra that is positive on the cocharacter `ψ`. Then the Lie
algebra of `U(ψ)` is the weight space of `α`. -/
theorem _root_.BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule_eq {R H X : Type u}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X} {α : X}
    {ψ : X →* Multiplicative ℤ} (hψ : 0 < pairing α ψ)
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights π, 0 < pairing β ψ → β = α) :
    ((π.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule =
      (Derivation.adjointWeightSpace π α).map (Derivation.cotangentLinearEquiv (B := R)).toLinearMap := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule]
  congr 1
  refine le_antisymm (iSup₂_le fun β hβ ↦ ?_) (le_iSup₂_of_le α hψ le_rfl)
  by_cases hβ' : β ∈ Derivation.nontrivialAdjointWeights π
  · rw [h β hβ' hβ]
  · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights (by rintro rfl; simp at hβ) hβ']
    exact bot_le

section Field

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {x : H →ₐc[k] SymmetricAlgebra k k} {α : X} {ψ : X →* Multiplicative ℤ}

/-- **The unipotent group of a cocharacter with one positive root.** Let `α` be the only nontrivial weight on the Lie
algebra that is positive on the cocharacter `ψ`, and let its weight space be a line. Then a closed immersion
`x : 𝔾ₐ → G` of weight `α` is an isomorphism onto `U(ψ)`. -/
theorem _root_.BialgHom.HasConjugationWeight.unipotentDefiningHopfIdeal_eq_kerOfSurjective
    (hx : x.HasConjugationWeight π α) (hx' : Function.Surjective x) (hψ : 0 < pairing α ψ)
    (hα : Module.finrank k (Derivation.adjointWeightSpace π α) = 1)
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights π, 0 < pairing β ψ → β = α) :
    (π.cocharacter ψ).unipotentDefiningHopfIdeal = HopfIdeal.kerOfSurjective x hx' := by
  have : Algebra.Smooth k (H ⧸ (HopfIdeal.kerOfSurjective x hx').toIdeal) :=
    .of_equiv (HopfIdeal.kerLiftBialgEquiv x hx' : _ ≃ₐ[k] SymmetricAlgebra k k).symm
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected (K := _root_.CommHopfAlgCat.of k H)
    (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal _) (fun f hf ↦ ?_) ?_
  · -- The image of `x` lies in `U(ψ)`.
    exact (HopfIdeal.mem_kerOfSurjective ..).mpr (hx.apply_eq_zero_of_mem_unipotentDefiningHopfIdeal hψ hf)
  · -- The Lie algebra of `U(ψ)` is the weight space of `α`. This is the line of the tangent vector of `x`.
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule_eq hψ h, Submodule.map_le_iff_le_comap,
      ← hx.span_tangentVector_eq_adjointWeightSpace (tangentVector_ne_zero hx') hα,
      ← range_dualCotangentMap_eq_span_tangentVector]
    exact fun z hz ↦ (mem_range_dualCotangentMap_iff hx').mp hz

/-- Let `α` be the only nontrivial weight on the Lie algebra that is positive on the cocharacter `ψ`, let its weight
space be a line, and let `x : 𝔾ₐ → G` be a closed immersion of weight `α`. Then every rational point of `U(ψ)` is `x(a)`
for a scalar `a`. -/
theorem _root_.BialgHom.HasConjugationWeight.exists_mapDomain_eq_of_mem_unipotent (hx : x.HasConjugationWeight π α)
    (hx' : Function.Surjective x) (hψ : 0 < pairing α ψ)
    (hα : Module.finrank k (Derivation.adjointWeightSpace π α) = 1)
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights π, 0 < pairing β ψ → β = α) {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ unipotent k (π.cocharacter ψ)) : ∃ a : k, x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) = g := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    hx.unipotentDefiningHopfIdeal_eq_kerOfSurjective hx' hψ hα h,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range x hx' (CommAlgCat.of k k)] at hg
  obtain ⟨p, hp⟩ := hg
  exact ⟨(gaPointsMulEquiv p).toAdd, by rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]; exact hp⟩

end Field

end Functoriality
