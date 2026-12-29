/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Ported.TauCeti.OppositeRootRelation
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Ported.TauCeti.AdditiveGroupAdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# Homomorphisms from the additive group: scaling and tangent vectors

A homomorphism `x : 𝔾ₐ → G` into an affine group is given by its coordinate morphism
`x : H →ₐc[R] SymmetricAlgebra R R`. This file has the two operations on such homomorphisms that are used for root
groups.

* `gaScale c` is the endomorphism `a ↦ c a` of `𝔾ₐ`, so `(gaScale c).comp x` is the homomorphism `a ↦ x(c a)`
  (`mapDomain_gaScale_comp`). If a diagonalizable group normalizes `x` through a character, then it normalizes
  `(gaScale c).comp x` through the same character. If `x` and `y` satisfy the relation of `SL₂` with constant `a`, then
  `x` and `(gaScale s).comp y` satisfy it with constant `a s` (`BialgHom.HasOppositeRootRelation.gaScale_comp`).
* `tangentVector x` is the image of the unit tangent vector of `𝔾ₐ` under the differential of `x`. As everywhere in
  TauCeti's theory of weights, tangent vectors at the identity are linear forms on the cotangent space of `H`. The image
  of the differential is the line of this vector (`range_dualCotangentMap_eq_span_tangentVector`), and
  `(gaScale c).comp x` has the tangent vector `c • tangentVector x`. If a diagonalizable group normalizes `x` through
  `α`, then the tangent vector has weight `α` (`BialgHom.HasConjugationWeight.tangentVector_mem_adjointWeightSpace`).

So the condition that the homomorphism `x` has the differential `e` is written `tangentVector x = e`. In characteristic
`p` it does not determine `x` in general: the Frobenius endomorphism `a ↦ a ^ p` of `𝔾ₐ` has the tangent vector `0`.

A system of root groups in the sense of `TauCeti.SplitMaximalTorus.RootGroups` belongs to a torus `T` and a root datum
`P`. We show that the roots of `P` are then the nontrivial weights of `T` on the Lie algebra
(`TauCeti.SplitMaximalTorus.RootGroups.range_ofAdd_root`), so this need not be assumed in addition.
-/

@[expose] public section

open TauCeti TauCeti.AdditiveGroup TauCeti.Cocharacter WithConv

universe u v w

namespace Functoriality

/-! ### Multiplication by a scalar on the additive group -/

section Scale

variable {R : Type u} [CommRing R]

/-- The endomorphism `a ↦ c a` of the additive group. -/
noncomputable def gaScale (c : R) : SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  ofPrimitiveElem (SymmetricAlgebra.isPrimitiveElem_ι c)

/-- The coordinate of `𝔾ₐ` is multiplied by `c`. -/
@[simp]
theorem gaScale_ι (c r : R) : gaScale c (SymmetricAlgebra.ι R R r) = c • SymmetricAlgebra.ι R R r := by
  rw [gaScale, ofPrimitiveElem_ι, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A homomorphism of bialgebras from the coordinate ring of `𝔾ₐ` is determined by its value at the coordinate. -/
private theorem ext_ι {A : Type*} [CommRing A] [Bialgebra R A] {f g : SymmetricAlgebra R R →ₐc[R] A}
    (h : f (SymmetricAlgebra.ι R R 1) = g (SymmetricAlgebra.ι R R 1)) : f = g := by
  apply BialgHom.coe_toAlgHom_injective
  ext
  simpa using h

/-- Scaling by `1` is the identity. -/
@[simp]
theorem gaScale_one : gaScale (1 : R) = BialgHom.id R _ := ext_ι (by simp)

/-- Scaling by `c` and then by `d` is scaling by the product. -/
theorem gaScale_comp_gaScale (c d : R) : (gaScale c).comp (gaScale d) = gaScale (c * d) :=
  ext_ι (by simp [mul_smul, smul_comm c d])

variable {H : Type v} [CommRing H] [Bialgebra R H]

/-- The homomorphism `(gaScale c).comp x` sends `a` to `x(c a)`. -/
theorem mapDomain_gaScale_comp {A : Type*} [CommSemiring A] [Algebra R A] (x : H →ₐc[R] SymmetricAlgebra R R) (c : R)
    (a : A) :
    ((gaScale c).comp x).mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (algebraMap R A c * a))) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  congr 1
  rw [MulEquiv.eq_symm_apply, gaScale, gaPointsMulEquiv_mapDomain_ofPrimitiveElem, ← mul_one c, ← smul_eq_mul,
    map_smul, map_smul, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, smul_eq_mul, mul_one, Algebra.smul_def]

/-- A diagonalizable group that normalizes `x` through a character normalizes `a ↦ x(c a)` through the same
character. -/
theorem _root_.BialgHom.HasConjugationWeight.gaScale_comp {X : Type w} [CommGroup X] {x : H →ₐc[R] SymmetricAlgebra R R}
    {π : H →ₐc[R] MonoidAlgebra R X} {α : X} (hx : x.HasConjugationWeight π α) (c : R) :
    ((gaScale c).comp x).HasConjugationWeight π α := by
  refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_gaScale_comp, mapDomain_gaScale_comp, hx.mapDomain_mul_mapDomain, mul_left_comm]

/-- If `x` and `y` satisfy the relation of `SL₂` with constant `a`, then `x` and `v ↦ y(s v)` satisfy it with constant
`a s`. -/
theorem BialgHom.HasOppositeRootRelation.gaScale_comp {A : Type*} [CommRing A] [Algebra R A]
    {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R} {a : A}
    (h : BialgHom.HasOppositeRootRelation x y l a) (s : R) :
    BialgHom.HasOppositeRootRelation x ((gaScale s).comp y) l (a * algebraMap R A s) := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  rw [mapDomain_gaScale_comp, mapDomain_gaScale_comp, mul_left_comm _ _ v]
  exact BialgHom.hasOppositeRootRelation_iff.mp h u (algebraMap R A s * v) p (by rw [hp]; ring)

end Scale

/-! ### The tangent vector -/

section Tangent

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [Bialgebra R H]

/-- The **tangent vector** at the identity of a homomorphism `x : 𝔾ₐ → G`: the image of the unit tangent vector of `𝔾ₐ`
under the differential of `x`. Tangent vectors are linear forms on the cotangent space of the coordinate ring. -/
noncomputable def tangentVector (x : H →ₐc[R] SymmetricAlgebra R R) : Module.Dual R (Bialgebra.CotangentSpace R H) :=
  (Derivation.cotangentLinearEquiv (B := R)).symm
    (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1))

/-- The tangent vector, as a derivation at the identity. -/
theorem cotangentLinearEquiv_tangentVector (x : H →ₐc[R] SymmetricAlgebra R R) :
    Derivation.cotangentLinearEquiv (B := R) (tangentVector x) =
      derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) :=
  LinearEquiv.apply_symm_apply ..

variable (R) in
/-- The tangent vectors of `𝔾ₐ`, as linear forms on the cotangent space, are the scalars. -/
private noncomputable def gaDualEquiv : R ≃ₗ[R] Module.Dual R (Bialgebra.CotangentSpace R (SymmetricAlgebra R R)) :=
  (gaTangentLinearEquiv (R := R) (B := R)).symm.trans (Derivation.cotangentLinearEquiv (B := R)).symm

/-- The tangent vector of `𝔾ₐ` that belongs to the scalar `c`, by definition. -/
private theorem gaDualEquiv_apply (c : R) : gaDualEquiv R c =
    (Derivation.cotangentLinearEquiv (B := R)).symm ((gaTangentLinearEquiv (R := R) (B := R)).symm c) := rfl

/-- The tangent vector is the image of the unit tangent vector under the differential. -/
private theorem tangentVector_eq (x : H →ₐc[R] SymmetricAlgebra R R) :
    tangentVector x = Derivation.dualCotangentMap x (gaDualEquiv R 1) :=
  (Derivation.dualCotangentMap_cotangentLinearEquiv_symm x _).symm

/-- The differential of `a ↦ c a` is multiplication by `c`. -/
private theorem dualCotangentMap_gaScale (c : R) :
    Derivation.dualCotangentMap (gaScale c) (gaDualEquiv R 1) = c • gaDualEquiv R 1 := by
  rw [← map_smul, smul_eq_mul, mul_one, gaDualEquiv_apply, gaDualEquiv_apply,
    Derivation.dualCotangentMap_cotangentLinearEquiv_symm]
  congr 1
  apply (gaTangentLinearEquiv (R := R) (B := R)).injective
  rw [LinearEquiv.apply_symm_apply, gaTangentLinearEquiv_apply, algEquivSelf_derivationComp_apply,
    BialgHom.coe_toAlgHom, gaScale_ι, Derivation.map_smul, map_smul, ← gaTangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The tangent vector of a composite `𝔾ₐ → G → G'` is the image of the tangent vector under the differential of
`G → G'`. -/
theorem tangentVector_comp {H' : Type w} [CommRing H'] [Bialgebra R H'] (x : H →ₐc[R] SymmetricAlgebra R R)
    (f : H' →ₐc[R] H) : tangentVector (x.comp f) = Derivation.dualCotangentMap f (tangentVector x) := by
  rw [tangentVector_eq, tangentVector_eq, Derivation.dualCotangentMap_comp, LinearMap.comp_apply]

/-- The image of the differential of `x : 𝔾ₐ → G` is spanned by the tangent vector. -/
theorem range_dualCotangentMap_eq_span_tangentVector (x : H →ₐc[R] SymmetricAlgebra R R) :
    LinearMap.range (Derivation.dualCotangentMap x) = R ∙ tangentVector x := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, (tangentVector_eq x).symm⟩))
  rintro _ ⟨y, rfl⟩
  obtain ⟨c, rfl⟩ := (gaDualEquiv R).surjective y
  exact Submodule.mem_span_singleton.mpr ⟨c, by rw [tangentVector_eq, ← map_smul, ← map_smul, smul_eq_mul, mul_one]⟩

/-- The tangent vector of `a ↦ x(c a)`. -/
@[simp]
theorem tangentVector_gaScale_comp (x : H →ₐc[R] SymmetricAlgebra R R) (c : R) :
    tangentVector ((gaScale c).comp x) = c • tangentVector x := by
  rw [tangentVector_eq, tangentVector_eq, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
    dualCotangentMap_gaScale, map_smul]

/-- The tangent vector of a closed immersion `𝔾ₐ → G` is not zero. -/
theorem tangentVector_ne_zero [Nontrivial R] {x : H →ₐc[R] SymmetricAlgebra R R} (hx : Function.Surjective x) :
    tangentVector x ≠ 0 := by
  rw [Ne, ← (Derivation.cotangentLinearEquiv (B := R)).map_eq_zero_iff, cotangentLinearEquiv_tangentVector]
  exact derivationComp_gaTangentLinearEquiv_symm_one_ne_zero x (derivationComp_injective_of_surjective x hx)

end Tangent

/-- **The tangent vector has the weight of the homomorphism.** If a homomorphism `D(X) → G` normalizes `x : 𝔾ₐ → G`
through the character `α`, then the tangent vector of `x` is in the weight space of `α` in the Lie algebra. -/
theorem _root_.BialgHom.HasConjugationWeight.tangentVector_mem_adjointWeightSpace {R H X : Type u} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X}
    {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} (hx : x.HasConjugationWeight π α) :
    tangentVector x ∈ Derivation.adjointWeightSpace π α := by
  refine BialgHom.HasConjugationWeight.range_dualCotangentMap_le hx ?_
  rw [range_dualCotangentMap_eq_span_tangentVector]
  exact Submodule.mem_span_singleton_self _

/-- If a closed immersion `𝔾ₐ → G` has a nontrivial weight, then this is a weight of the Lie algebra of `G`. -/
theorem _root_.BialgHom.HasConjugationWeight.mem_nontrivialAdjointWeights {R H X : Type u} [CommRing R] [Nontrivial R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X}
    {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} (hx : x.HasConjugationWeight π α) (hx' : Function.Surjective x)
    (hα : α ≠ 1) : α ∈ Derivation.nontrivialAdjointWeights π :=
  Derivation.mem_nontrivialAdjointWeights.mpr ⟨hα, (Submodule.ne_bot_iff _).mpr
    ⟨_, hx.tangentVector_mem_adjointWeightSpace, tangentVector_ne_zero hx'⟩⟩

/-- If the weight space of `α` in the Lie algebra is a line, then it is spanned by the tangent vector of every
homomorphism `𝔾ₐ → G` of weight `α` for which this vector is not zero. -/
theorem _root_.BialgHom.HasConjugationWeight.span_tangentVector_eq_adjointWeightSpace {k H X : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommGroup X] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    {π : H →ₐc[k] MonoidAlgebra k X} {x : H →ₐc[k] SymmetricAlgebra k k} {α : X} (hx : x.HasConjugationWeight π α)
    (hx₀ : tangentVector x ≠ 0) (hα : Module.finrank k (Derivation.adjointWeightSpace π α) = 1) :
    k ∙ tangentVector x = Derivation.adjointWeightSpace π α :=
  (eq_span_singleton_of_mem_of_finrank_eq_one hα hx.tangentVector_mem_adjointWeightSpace hx₀).symm

/-! ### The roots of a system of root groups -/

/-- The differential of a homomorphism `D(X) → G` has its image in the weight space of the trivial character, because
`D(X)` is commutative. -/
private theorem range_dualCotangentMap_le_adjointWeightSpace_one {k H X : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommGroup X] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Finite k (Bialgebra.CotangentSpace k (MonoidAlgebra k X))] (π : H →ₐc[k] MonoidAlgebra k X) :
    LinearMap.range (Derivation.dualCotangentMap π) ≤ Derivation.adjointWeightSpace π 1 := by
  rintro _ ⟨v, rfl⟩
  have h : Derivation.adjointWeightSpace (BialgHom.id k (MonoidAlgebra k X)) 1 = ⊤ :=
    (Derivation.nontrivialAdjointWeights_eq_empty_iff _).mp (Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm _)
  exact BialgHom.dualCotangentMap_mem_adjointWeightSpace π (BialgHom.id k _) 1 (h ▸ Submodule.mem_top)

/-- **The roots of a system of root groups** are the nontrivial weights of the torus on the Lie algebra. -/
theorem _root_.TauCeti.SplitMaximalTorus.RootGroups.range_ofAdd_root {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {r : ℕ} {T : SplitMaximalTorus k H r} {ι : Type v} {Y : Type w} [AddCommGroup Y]
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) :
    Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  refine subset_antisymm ?_ fun α hα ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact (D.hasConjugationWeight i).mem_nontrivialAdjointWeights (D.rootHom_surjective i)
      fun h ↦ P.ne_zero i (ofAdd_eq_one.mp h)
  · -- The Lie algebra is the sum of the weight spaces of `1` and of the `α_i`.
    obtain ⟨hα₁, hα₀⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
    by_contra hαi
    refine hα₀ ((Derivation.iSup_adjointWeightSpace_eq_top_iff T.coordinateMap.hom
      (fun β ↦ β = 1 ∨ β ∈ Set.range fun i ↦ Multiplicative.ofAdd (P.root i))).mp ?_ α (not_or_intro hα₁ hαi))
    rw [eq_top_iff, ← D.range_sup_iSup_range_eq_top]
    refine sup_le ?_ (iSup_le fun i ↦ ?_)
    · exact le_iSup₂_of_le 1 (.inl rfl) (range_dualCotangentMap_le_adjointWeightSpace_one _)
    · exact le_iSup₂_of_le _ (.inr ⟨i, rfl⟩)
        (BialgHom.HasConjugationWeight.range_dualCotangentMap_le (D.hasConjugationWeight i))

end Functoriality
