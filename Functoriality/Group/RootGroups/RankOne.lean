/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.RootGroups.Basic
public import Functoriality.Ported.TauCeti.SplitRootDatum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import Functoriality.Group.RootGroups.Cocharacter
import Functoriality.Group.RootGroups.Reflection
import Functoriality.Ported.TauCeti.OppositeRootGroups
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# The relation of `SL₂` between opposite root groups of a split reductive group

Let `G` be a connected reductive group over a field `k`, let `T` be a split maximal torus, and let `α` be a root with
coroot `α^∨`. Let `x`, `y : 𝔾ₐ → G` be closed immersions that `T` normalizes through `α` and `-α`. Then there is exactly
one `a` in `kˣ` such that

`x(u) y(v) = y(v / p) α^∨(p) x(u / p)`, for `p = 1 + a u v` a unit,

on points with values in all `k`-algebras (`SplitMaximalTorus.existsUnique_hasOppositeRootRelation`). If `y` is replaced
by `v ↦ y(s v)`, then the constant is multiplied by `s`. So there is exactly one `s` for which the constant is `1`, as
in `SL₂` (`SplitMaximalTorus.existsUnique_hasOppositeRootRelation_gaScale_comp`). This is the normalization of the root
groups in `TauCeti.SplitMaximalTorus.RootGroups`. The field is arbitrary.

## The proof

*Over an algebraic closure `K`.* The reflection in `α` is induced by a point `n` of `G` over `K` that normalizes `T`. By
`SplitMaximalTorus.exists_eq_mul_of_conjugatesBy` it has the form `n = x(b) y(c) t x(d)`, where `t` is a point of `T`
and `b` and `c` are not zero. The point `n` inverts `α^∨`, so by
`Functoriality.BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul` the relation holds over all `K`-algebras
with the constant `a = -(b c)⁻¹`.

*Uniqueness.* The constant is unique, over every ring `A` of values
(`BialgHom.HasConjugationWeight.eq_of_hasOppositeRootRelation`). Indeed, multiplication is injective on the product of
`U(-α^∨)`, which contains the points of `y`, and `P(α^∨)`, which contains those of `α^∨` and `x`. So if the relation
holds with the constants `a` and `a'`, then for `u = v = X` over `A⟦X⟧` it gives
`X / (1 + a X ^ 2) = X / (1 + a' X ^ 2)`, and `a = a'`.

*Descent.* As `x`, `y` and `T` are defined over `k`, the relation holds with both images of `a` in `K ⊗[k] K`. So the
two images agree, and `a` is in `k`. The extension `K / k` need not be separable. For a `k`-algebra `A` the map
`A → K ⊗[k] A` is injective, so the relation holds over `A`.

## References

* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§7.2 and 8.1.
* B. Conrad, *Reductive Group Schemes* (2014), §4.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AdditiveGroup TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

universe u v w w₁

namespace Functoriality

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

/-- In a product `y(c) ψ(q) x(d)`, where `x` and `y` have the weights `α` and `α⁻¹` and `⟨α, ψ⟩ > 0`, the parameter `c`
is unique. -/
private theorem eq_of_mul_mul_eq {R : Type u} {H : Type v} {X : Type w₁} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α : X}
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π α⁻¹) (hy' : Function.Surjective y)
    {ψ : X →* Multiplicative ℤ} (hψ : 0 < pairing α ψ) {A : Type w} [CommRing A] [Algebra R A] {c c' d d' : A}
    {q q' : Aˣ}
    (h : y⟪c⟫ * pointsHom A (π.cocharacter ψ) q * x⟪d⟫ = y⟪c'⟫ * pointsHom A (π.cocharacter ψ) q' * x⟪d'⟫) :
    c = c' := by
  -- The points of `y` are in `U(-ψ)`, and those of `ψ` and `x` are in `P(ψ)`.
  have hU (c : A) : y⟪c⟫ ∈ unipotent A (π.cocharacter ψ).oppositeCocharacter := by
    rw [← BialgHom.cocharacter_inv]
    exact hy.mapDomain_mem_unipotent (by simpa [pairing_def] using hψ) c
  have hP (q : Aˣ) (d : A) : pointsHom A (π.cocharacter ψ) q * x⟪d⟫ ∈
      parabolic A (π.cocharacter ψ).oppositeCocharacter.oppositeCocharacter := by
    rw [BialgHom.oppositeCocharacter_oppositeCocharacter]
    exact mul_mem (levi_le_parabolic (pointsHom_mem_levi q))
      (unipotent_le_parabolic (hx.mapDomain_mem_unipotent hψ d))
  rw [mul_assoc, mul_assoc] at h
  have h' := Subgroup.mul_injective_of_disjoint
    (disjoint_unipotent_parabolic_oppositeCocharacter (π.cocharacter ψ).oppositeCocharacter)
    (a₁ := (⟨_, hU c⟩, ⟨_, hP q d⟩)) (a₂ := (⟨_, hU c'⟩, ⟨_, hP q' d'⟩)) h
  exact BialgHom.mapDomain_gaPointsMulEquiv_symm_injective hy' A
    (congrArg (fun p ↦ (p.1 : WithConv (H →ₐ[R] A))) h')

/-- **The constant in the relation of `SL₂` is unique.** Let a diagonalizable group normalize `x`, `y : 𝔾ₐ → G` through
`α` and `α⁻¹`, let `y` be a closed immersion, and let `ψ` be a cocharacter with `⟨α, ψ⟩ > 0`. If `x`, `y` and `ψ`
satisfy the relation with the constant `a` over all `A`-algebras, and also with the constant `a'`, then `a = a'`. The
base ring and the ring `A` are arbitrary. -/
theorem _root_.BialgHom.HasConjugationWeight.eq_of_hasOppositeRootRelation {R : Type u} {H : Type v} {X : Type w₁}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}
    {x y : H →ₐc[R] SymmetricAlgebra R R} {α : X} (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π α⁻¹) (hy' : Function.Surjective y) {ψ : X →* Multiplicative ℤ}
    (hψ : 0 < pairing α ψ) {A : Type w} [CommRing A] [Algebra R A] {a a' : A}
    (h : ∀ (B : Type w) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
      BialgHom.HasOppositeRootRelation x y (π.cocharacter ψ) (φ a))
    (h' : ∀ (B : Type w) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
      BialgHom.HasOppositeRootRelation x y (π.cocharacter ψ) (φ a')) : a = a' := by
  -- Compare the relations for `u = v = X` over `A⟦X⟧`.
  let f : A →ₐ[R] PowerSeries A := IsScalarTower.toAlgHom R A (PowerSeries A)
  let X : PowerSeries A := PowerSeries.X
  have hf (c : A) : IsUnit (1 + f c * (X * X)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [X]
  obtain ⟨p, hp⟩ := hf a
  obtain ⟨p', hp'⟩ := hf a'
  have key : ↑p⁻¹ * X = ↑p'⁻¹ * X := eq_of_mul_mul_eq hx hy hy' hψ <|
    (BialgHom.hasOppositeRootRelation_iff.mp (h _ f) X X p hp).symm.trans
      (BialgHom.hasOppositeRootRelation_iff.mp (h' _ f) X X p' hp')
  -- So `p' X = p X`. Compare the coefficients of `X ^ 3`.
  have hX : PowerSeries.C a * X ^ 3 = PowerSeries.C a' * X ^ 3 := by
    replace hp : (p : PowerSeries A) = 1 + PowerSeries.C a * (X * X) := hp
    replace hp' : (p' : PowerSeries A) = 1 + PowerSeries.C a' * (X * X) := hp'
    linear_combination -(p * p' : PowerSeries A) * key + p' * X * p.mul_inv - p * X * p'.mul_inv - X * hp + X * hp'
  simpa [X] using congrArg (PowerSeries.coeff 3) hX

section BaseChange

/-- The relation of `SL₂` can be tested after an injective homomorphism of the rings of values. -/
private theorem hasOppositeRootRelation_of_injective {R H A B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {x y : H →ₐc[R] SymmetricAlgebra R R}
    {l : H →ₐc[R] LaurentPolynomial R} {f : A →ₐ[R] B} (hf : Function.Injective f) {a : A}
    (h : BialgHom.HasOppositeRootRelation x y l (f a)) : BialgHom.HasOppositeRootRelation x y l a := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  have key : BialgHom.OppositeRootRelationAt x y l 1 u v p := by
    refine .of_map hf (BialgHom.oppositeRootRelationAt_iff.mpr ?_)
    rw [map_one, one_mul]
    exact BialgHom.hasOppositeRootRelation_iff.mp h _ _ _ (by simp [hp])
  simpa only [one_mul] using BialgHom.oppositeRootRelationAt_iff.mp key

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup X]

/-- The base change of a closed immersion `x : 𝔾ₐ → G` of weight `α` along `k → K` is a closed immersion of weight `α`,
and its points are the base changes of the points of `x`. -/
private theorem exists_hasConjugationWeight_baseChange {π : H →ₐc[k] MonoidAlgebra k X}
    {x : H →ₐc[k] SymmetricAlgebra k k} {α : X} (hx : x.HasConjugationWeight π α) (hx' : Function.Surjective x)
    (K : Type u) [Field K] [Algebra k K] :
    ∃ x' : K ⊗[k] H →ₐc[K] SymmetricAlgebra K K, x'.HasConjugationWeight (π.monoidAlgebraBaseChange K) α ∧
      Function.Surjective x' ∧ ∀ a : K, x'⟪a⟫ = AlgHom.baseChangePointsMulEquiv x⟪a⟫ := by
  have h : Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id K K) x) :=
    Algebra.TensorProduct.map_surjective (AlgHom.id k K) (x : H →ₐ[k] SymmetricAlgebra k k) Function.surjective_id hx'
  exact ⟨_, hx.baseChange K, (EquivLike.surjective gaScalarTensorBialgEquiv).comp h,
    x.mapDomain_gaPointsMulEquiv_symm_baseChange⟩

/-- The points of the base change of a homomorphism `D(X) → G` are the base changes of its points. -/
private theorem exists_mapDomain_baseChange_eq (π : H →ₐc[k] MonoidAlgebra k X) {K : Type u} [Field K] [Algebra k K]
    (t : WithConv (MonoidAlgebra K X →ₐ[K] K)) :
    ∃ t₀ : WithConv (MonoidAlgebra k X →ₐ[k] K),
      (π.monoidAlgebraBaseChange K).mapDomain t = AlgHom.baseChangePointsMulEquiv (π.mapDomain t₀) := by
  refine ⟨(AlgHom.baseChangePointsMulEquiv (k := k) (K := K)).symm
    ((MonoidAlgebra.scalarTensorBialgEquiv (G := X) k K).toBialgHom.mapDomain t), ?_⟩
  rw [BialgHom.monoidAlgebraBaseChange_def, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    BialgHom.baseChangePointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply]

end BaseChange

namespace SplitMaximalTorus

section RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {T : SplitMaximalTorus R H r} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- The relation of `SL₂` with constant `1` for the coroot `α_i^∨`, spelled out on points. This is the form of the last
field of `TauCeti.SplitMaximalTorus.RootGroups`. -/
theorem hasOppositeRootRelation_coroot_iff {i : ι} {x y : H →ₐc[R] SymmetricAlgebra R R} {A : Type*} [CommRing A]
    [Algebra R A] :
    BialgHom.HasOppositeRootRelation x y (T.cocharacter P (P.coroot i)) (1 : A) ↔
      ∀ (a b : A) (c : Aˣ), (c : A) = 1 + a * b →
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) * y.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) =
          y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * b))) * T.corootPoints P i c *
            x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * a))) := by
  rw [BialgHom.hasOppositeRootRelation_one_iff, T.corootPoints_def]

/-- The root groups of a split group for a root and its opposite satisfy the relation of `SL₂` with constant `1`, over
algebras in every universe. -/
theorem _root_.TauCeti.SplitMaximalTorus.RootGroups.hasOppositeRootRelation (D : T.RootGroups P) (i : ι) (A : Type*)
    [CommRing A] [Algebra R A] :
    BialgHom.HasOppositeRootRelation (D.rootHom i).hom (D.rootHom (P.reflectionPerm i i)).hom
      (T.cocharacter P (P.coroot i)) (1 : A) := by
  rw [hasOppositeRootRelation_coroot_iff]
  simpa only [D.rootPoints_ofAdd] using D.rootPoints_mul_opposite (A := A) i

end RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The relation of `SL₂` over the algebras of the algebraic closure of `k`, with a constant from the algebraic closure.
Here `ψ` is a cocharacter with `⟨α, ψ⟩ = 2` for which the reflection `χ ↦ χ α ^ (-⟨χ, ψ⟩)` is induced by a point over
the algebraic closure that normalizes the torus. -/
private theorem exists_forall_hasOppositeRootRelation_algebraicClosure
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : H →ₐc[k] SymmetricAlgebra k k} (hx : x.HasConjugationWeight T.coordinateMap.hom α)
    (hx' : Function.Surjective x) (hy : y.HasConjugationWeight T.coordinateMap.hom α⁻¹) (hy' : Function.Surjective y)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ} (hψ : pairing α ψ = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))} (hw : ∀ χ, w χ = χ * α ^ (-pairing χ ψ))
    (hw' : w ∈ BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (T.baseChange (AlgebraicClosure k)).surjective) :
    ∃ a : AlgebraicClosure k, a ≠ 0 ∧ ∀ (A : Type u) [CommRing A] [Algebra k A] (φ : AlgebraicClosure k →ₐ[k] A),
      BialgHom.HasOppositeRootRelation x y (T.coordinateMap.hom.cocharacter ψ) (φ a) := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).mp hw'
  rw [← BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom] at hg
  obtain ⟨n, hn⟩ := (AlgHom.baseChangePointsMulEquiv (k := k) (K := AlgebraicClosure k) (A := H)
    (R := AlgebraicClosure k)).surjective g⁻¹
  -- Decompose the point over the algebraic closure.
  have hT : (T.baseChange (AlgebraicClosure k)).coordinateMap.hom =
      T.coordinateMap.hom.monoidAlgebraBaseChange (AlgebraicClosure k) := by
    apply BialgHom.coe_toAlgHom_injective
    ext h
    simp
  obtain ⟨xK, hxK, hxK', hxK₀⟩ := exists_hasConjugationWeight_baseChange hx hx' (AlgebraicClosure k)
  obtain ⟨yK, hyK, hyK', hyK₀⟩ := exists_hasConjugationWeight_baseChange hy hy' (AlgebraicClosure k)
  rw [← hT] at hxK hyK
  obtain ⟨b, c, d, t, hb, hc, h⟩ := exists_eq_mul_of_conjugatesBy (hH.baseChange (K := AlgebraicClosure k))
    (T.baseChange (AlgebraicClosure k)) (T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k) ▸ hα)
    hxK hxK' hyK hyK' hψ hw hg
  obtain ⟨t₀, ht₀⟩ := exists_mapDomain_baseChange_eq T.coordinateMap.hom t
  -- Read this as a decomposition of the point `n` of `G` with values in the algebraic closure.
  rw [← hn, hT, hxK₀, hyK₀, hxK₀, ht₀, ← map_mul, ← map_mul, ← map_mul, MulEquiv.apply_eq_iff_eq] at h
  rw [← hn, BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff
    (T.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure k))] at hg
  have hψw : ψ.comp w.toMonoidHom = ψ⁻¹ := by
    refine MonoidHom.ext fun χ ↦ Multiplicative.toAdd.injective ?_
    have h' : pairing (w χ) ψ = -pairing χ ψ := by
      rw [hw, pairing_mul_left, pairing_zpow_left, hψ]
      ring
    simpa [pairing_def] using h'
  have hn₁ := hg.constPoint_mul_genericPoint ψ
  rw [hψw, BialgHom.cocharacter_inv] at hn₁
  exact ⟨-(b * c)⁻¹, neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hb hc)), fun A _ _ φ ↦
    BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul hx hy hψ hn₁ h (by field_simp) φ⟩

/-- **Opposite root groups satisfy the relation of `SL₂`.** Let `x` and `y` be closed immersions `𝔾ₐ → G` that a split
maximal torus `T` of the connected reductive group `G` normalizes through a root `α` and through `-α`. Then there is
exactly one nonzero constant `a` in `k` with which `x`, `y` and the coroot of `α` satisfy the relation over all
`k`-algebras. -/
theorem existsUnique_hasOppositeRootRelation (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom (.ofAdd ((rootDatum hH T).root i)))
    (hx' : Function.Surjective x)
    (hy : y.HasConjugationWeight T.coordinateMap.hom (.ofAdd (-(rootDatum hH T).root i)))
    (hy' : Function.Surjective y) :
    ∃! a : kˣ, ∀ (A : Type u) [CommRing A] [Algebra k A],
      BialgHom.HasOppositeRootRelation x y (T.cocharacter (rootDatum hH T) ((rootDatum hH T).coroot i))
        (algebraMap k A a) := by
  let K := AlgebraicClosure k
  let ψ := (rootDatum hH T).toLinearMap.coweightCocharacter ((rootDatum hH T).coroot i)
  have hψ : pairing (.ofAdd ((rootDatum hH T).root i)) ψ = 2 :=
    (LinearMap.pairing_coweightCocharacter ..).trans ((rootDatum hH T).root_coroot_two i)
  have hw (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
      MulDistribMulAction.toMulAut (rootDatum hH T).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (rootDatum hH T) i) χ =
          χ * .ofAdd ((rootDatum hH T).root i) ^ (-pairing χ ψ) := by
    refine (congrArg Multiplicative.ofAdd (RootPairing.Equiv.reflection_smul (rootDatum hH T) i χ.toAdd)).trans ?_
    rw [RootPairing.reflection_apply, sub_eq_add_neg, ← neg_smul, ofAdd_add, ofAdd_zsmul,
      LinearMap.pairing_coweightCocharacter]
    rfl
  rw [T.cocharacter_def]
  obtain ⟨a, ha, h⟩ := exists_forall_hasOppositeRootRelation_algebraicClosure hH T
    ((range_ofAdd_rootDatum_root hH T).subset (Set.mem_range_self i)) hx hx' hy hy' hψ hw
    (toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hH T i)
  -- The two images of `a` in `K ⊗[k] K` agree, so `a` is in `k`.
  have hK : (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] K) a = Algebra.TensorProduct.includeRight a :=
    hx.eq_of_hasOppositeRootRelation hy hy' (hψ ▸ two_pos)
      (fun B _ _ φ ↦ h B (φ.comp Algebra.TensorProduct.includeLeft))
      (fun B _ _ φ ↦ h B (φ.comp Algebra.TensorProduct.includeRight))
  obtain ⟨a₀, rfl⟩ : a ∈ Set.range (algebraMap k K) :=
    (Algebra.IsEffective.of_faithfullyFlat k K).eqLocus_includeLeft_includeRight ▸ hK
  have rel (A : Type u) [CommRing A] [Algebra k A] :
      BialgHom.HasOppositeRootRelation x y (T.coordinateMap.hom.cocharacter ψ) (algebraMap k A a₀) := by
    -- The map `A → K ⊗[k] A` is injective.
    refine hasOppositeRootRelation_of_injective (f := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A))
      (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective) ?_
    rw [AlgHom.commutes, ← (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A).commutes]
    exact h _ _
  exact ⟨.mk0 a₀ fun h₀ ↦ ha (by rw [h₀, map_zero]), rel, fun a' h' ↦ Units.ext <|
    hx.eq_of_hasOppositeRootRelation hy hy' (hψ ▸ two_pos)
      (fun B _ _ φ ↦ φ.commutes (a' : k) ▸ h' B) fun B _ _ φ ↦ φ.commutes a₀ ▸ rel B⟩

/-- **Normalization of opposite root groups.** Let `x` and `y` be closed immersions `𝔾ₐ → G` that a split maximal torus
`T` of the connected reductive group `G` normalizes through a root `α` and through `-α`. Then there is exactly one
nonzero scalar `s` such that `x`, `v ↦ y(s v)` and the coroot of `α` satisfy the relation of `SL₂` with constant `1`
over all `k`-algebras. -/
theorem existsUnique_hasOppositeRootRelation_gaScale_comp
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x y : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x.HasConjugationWeight T.coordinateMap.hom (.ofAdd ((rootDatum hH T).root i)))
    (hx' : Function.Surjective x)
    (hy : y.HasConjugationWeight T.coordinateMap.hom (.ofAdd (-(rootDatum hH T).root i)))
    (hy' : Function.Surjective y) :
    ∃! s : kˣ, ∀ (A : Type u) [CommRing A] [Algebra k A],
      BialgHom.HasOppositeRootRelation x ((gaScale (s : k)).comp y)
        (T.cocharacter (rootDatum hH T) ((rootDatum hH T).coroot i)) (1 : A) := by
  obtain ⟨a, ha, ha'⟩ := existsUnique_hasOppositeRootRelation hH T i hx hx' hy hy'
  refine ⟨a⁻¹, fun A _ _ ↦ ?_, fun s hs ↦ ?_⟩
  · have h := (ha A).gaScale_comp (↑a⁻¹ : k)
    rwa [← map_mul, a.mul_inv, map_one] at h
  · -- If `y` is rescaled by `s` and then by `s⁻¹`, the constant is `s⁻¹`. So `s⁻¹ = a`.
    rw [← ha' s⁻¹ fun A _ _ ↦ ?_, inv_inv]
    have h := (hs A).gaScale_comp (↑s⁻¹ : k)
    rwa [← BialgHom.comp_assoc, gaScale_comp_gaScale, s.inv_mul, gaScale_one, BialgHom.id_comp, one_mul] at h

end SplitMaximalTorus

end Functoriality
