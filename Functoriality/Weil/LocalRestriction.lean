/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Weil.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
import Functoriality.Weil.Density
import TauCeti.Algebra.Group.Pow

/-!
# The local Weil groups in the global one

Let `F` be a global function field and `v` a place. An embedding `i` of the algebraic closure of `F` in the one of `F_v`
gives a homomorphism from the Weil group of `F_v` to the one of `F`.

* `weilRestriction i`: the homomorphism. The relation `IsWeilRestriction i` is its graph (`isWeilRestriction_iff`).
* `degree_weilRestriction`: it multiplies the degree by the degree of `v`. So an element that represents the local Artin
  symbol of `x ∈ F_vˣ` goes to an element of the degree `ord_v(x) * deg(v)`
  (`degree_weilRestriction_of_mk_eq_weilArtinMap`), and a geometric Frobenius element at `v` has the degree `-deg(v)`
  (`GeometricFrobenius.degree_element`).
* `exists_weilRestriction_eq_conj`: for another embedding it changes by a conjugation in the Weil group of `F`, up to a
  change that is not visible in the abelianized Weil group of `F_v`.

*Proof of the last statement.* Two embeddings differ by an element of the Weil group of `F` and an element `g` of the
absolute Galois group of `F_v` (`PlaceEmbedding.exists_eq_smul`). Conjugation with `g` preserves the Weil group of
`F_v`, which is normal in this Galois group. It acts trivially on the abelianized Weil group, because this embeds in the
abelianized Galois group.
-/

@[expose] public section

open TauCeti
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}

/-- Let `g` act on the maximal unramified extension of `F_v` as the power `n ≥ 0` of the arithmetic Frobenius. Then `g`
raises the elements that are algebraic over the constants to the power `q ^ (deg v * n)`. -/
private theorem smul_eq_pow_of_isAlgebraic {g : Field.absoluteGaloisGroup v.Completion} {n : ℕ}
    (hg : restrictMaximalUnramifiedHom v.Completion g =
      maximalUnramifiedFrobenius v.Completion (AlgebraicClosure v.Completion) ^ n)
    {x : AlgebraicClosure v.Completion} (hx : IsAlgebraic k x) : g • x = x ^ Nat.card k ^ (v.degree * n) := by
  have : Finite k := IsGlobalFunctionField.finite F
  -- `x` is a root of `X ^ (q ^ r) - X`, so it lies in the maximal unramified extension
  obtain ⟨r, hr, h⟩ := exists_pow_natCard_pow_eq hx
  have key := restrictMaximalUnramifiedHom_eq_frobenius_pow_iff.1 hg x r hr
  rw [v.natCard_valuativeResidueField, ← pow_mul, ← pow_mul, mul_comm _ r, pow_mul] at key
  exact key (pow_pow_eq_self h _)

/-- An element of the Weil group of `F_v` of degree `n` acts on the constants as the power `n * deg v` of the
Frobenius. -/
theorem constantAction_decompositionHom_weilToAbsolute (i : PlaceEmbedding v)
    (w : ClassFieldTheory.WeilGroup v.Completion) :
    constantAction k F (decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w)) =
      constantFrobenius k F ^ (ClassFieldTheory.weilDegree v.Completion w ^ v.degree).toAdd := by
  -- the case of a degree `n ≥ 0`
  have key {w : ClassFieldTheory.WeilGroup v.Completion} {n : ℕ}
      (hw : (ClassFieldTheory.weilDegree v.Completion w).toAdd = n) :
      constantAction k F (decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w)) =
        constantFrobenius k F ^ (v.degree * n) := by
    ext x
    rw [constantFrobenius_pow_apply]
    refine (AlgEquiv.restrictNormal_commutes _ _ x).trans (i.injective ?_)
    refine (apply_decompositionHom_smul i _ x).trans ((smul_eq_pow_of_isAlgebraic ?_ ?_).trans (map_pow i _ _).symm)
    · rw [ClassFieldTheory.restrictMaximalUnramifiedHom_weilToAbsolute, hw, zpow_natCast]
    · exact (mem_algebraicClosure_iff.1 x.property).algHom (i.restrictScalars k)
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (ClassFieldTheory.weilDegree v.Completion w).toAdd
  · rw [key hn, ← zpow_natCast, toAdd_pow, hn, nsmul_eq_mul, Nat.cast_mul]
  · have h := key (w := w⁻¹) (n := n) (by rw [map_inv, toAdd_inv, hn, neg_neg])
    rw [map_inv, map_inv, map_inv, inv_eq_iff_eq_inv] at h
    rw [h, ← zpow_natCast, ← zpow_neg, toAdd_pow, hn, smul_neg, nsmul_eq_mul, Nat.cast_mul]

/-- The **restriction from the Weil group of `F_v` to the one of `F`**, along an embedding of algebraic closures. -/
noncomputable def weilRestriction (i : PlaceEmbedding v) :
    ClassFieldTheory.WeilGroup v.Completion →ₜ* WeilGroup k F where
  toFun w := ⟨(decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w),
    ClassFieldTheory.weilDegree v.Completion w ^ v.degree), constantAction_decompositionHom_weilToAbsolute i w⟩
  map_one' := Subtype.ext (by simp; rfl)
  map_mul' a b := Subtype.ext (by simp [mul_pow]; rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (map_continuous (decompositionHom i)).comp (ClassFieldTheory.continuous_weilToAbsolute v.Completion)
    · exact (ClassFieldTheory.continuous_weilDegree v.Completion).pow _

/-- On the absolute Galois groups, the restriction is `decompositionHom i`. -/
theorem toGalois_weilRestriction (i : PlaceEmbedding v) (w : ClassFieldTheory.WeilGroup v.Completion) :
    WeilGroup.toGalois k F (weilRestriction i w) =
      decompositionHom i (ClassFieldTheory.weilToAbsolute v.Completion w) := rfl

/-- The restriction multiplies the degree by the degree of the place. -/
theorem degree_weilRestriction (i : PlaceEmbedding v) (w : ClassFieldTheory.WeilGroup v.Completion) :
    WeilGroup.degree k F (weilRestriction i w) = ClassFieldTheory.weilDegree v.Completion w ^ v.degree := rfl

/-- An element of the Weil group of `F_v` that represents the local Artin symbol of `x` has the degree `ord_v(x)`. -/
theorem weilDegree_of_mk_eq_weilArtinMap {x : v.Completionˣ} {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion x) :
    ClassFieldTheory.weilDegree v.Completion w = .ofAdd (v.completionPlace.ord (x : v.Completion)) := by
  rw [← ClassFieldTheory.weilDegreeAbelianization_mk, hw, ClassFieldTheory.weilDegreeAbelianization_weilArtinMap,
    Place.normalizedValuation_completion]

/-- The restriction to `F` of an element that represents the local Artin symbol of `x` has the degree
`ord_v(x) * deg(v)`. -/
theorem degree_weilRestriction_of_mk_eq_weilArtinMap (i : PlaceEmbedding v) {x : v.Completionˣ}
    {w : ClassFieldTheory.WeilGroup v.Completion}
    (hw : (w : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) =
      ClassFieldTheory.weilArtinMap v.Completion x) :
    WeilGroup.degree k F (weilRestriction i w) = .ofAdd (v.completionPlace.ord (x : v.Completion) * v.degree) := by
  rw [degree_weilRestriction, weilDegree_of_mk_eq_weilArtinMap hw, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]

/-- The relation `IsWeilRestriction i` is the graph of the homomorphism `weilRestriction i`. -/
theorem isWeilRestriction_iff {i : PlaceEmbedding v} {w' : ClassFieldTheory.WeilGroup v.Completion}
    {w : WeilGroup k F} : IsWeilRestriction i w' w ↔ weilRestriction i w' = w := by
  refine ⟨fun h ↦ WeilGroup.toGalois_injective (AlgEquiv.ext fun x ↦ i.injective ?_), ?_⟩
  · exact (apply_decompositionHom_smul i _ x).trans (h x).symm
  · rintro rfl x
    exact apply_decompositionHom_smul i _ x

/-- A geometric Frobenius element at `v` has the degree `-deg(v)`. -/
theorem GeometricFrobenius.degree_element (Φ : GeometricFrobenius v) :
    WeilGroup.degree k F Φ.element = .ofAdd (-(v.degree : ℤ)) := by
  rw [← isWeilRestriction_iff.1 Φ.isWeilRestriction, degree_weilRestriction, Φ.weilDegree_localElement, ← ofAdd_nsmul,
    smul_neg, nsmul_one]

/-- The degree of a geometric Frobenius element is not zero. -/
theorem GeometricFrobenius.degree_element_ne_one (Φ : GeometricFrobenius v) : WeilGroup.degree k F Φ.element ≠ 1 := by
  have := v.one_le_degree_of_isFunctionField (IsGlobalFunctionField.isFunctionField k F)
  rw [Φ.degree_element, Ne, ofAdd_eq_one]
  omega

/-- For another embedding of the algebraic closures, the restriction changes by a conjugation in the Weil group of `F`,
up to a change that is not visible in the abelianized Weil group of `F_v`. -/
theorem exists_weilRestriction_eq_conj (i i' : PlaceEmbedding v) :
    ∃ u : WeilGroup k F, ∀ w : ClassFieldTheory.WeilGroup v.Completion, ∃ w' : ClassFieldTheory.WeilGroup v.Completion,
      (w' : TopologicalAbelianization (ClassFieldTheory.WeilGroup v.Completion)) = w ∧
        weilRestriction i' w = u⁻¹ * weilRestriction i w' * u := by
  obtain ⟨u, g, h⟩ := PlaceEmbedding.exists_eq_smul i i'
  refine ⟨u, fun w ↦ ?_⟩
  -- the element `w' = g⁻¹ * w * g`
  obtain ⟨w', hw', -⟩ := exists_weilToAbsolute_eq_conj g⁻¹ w
  refine ⟨w', ClassFieldTheory.injective_weilToAbsoluteAbelianization v.Completion ?_,
    isWeilRestriction_iff.1 fun x ↦ ?_⟩
  · rw [ClassFieldTheory.weilToAbsoluteAbelianization_mk, ClassFieldTheory.weilToAbsoluteAbelianization_mk, hw']
    exact mul_inv_cancel_comm ((g⁻¹ : Field.absoluteGaloisGroup v.Completion) :
      Field.absoluteGaloisGroupAbelianization v.Completion) (ClassFieldTheory.weilToAbsolute v.Completion w)
  · -- both sides are `w • g • i (u • x)`
    rw [h, h, ← mul_smul, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, mul_smul, toGalois_weilRestriction,
      apply_decompositionHom_smul, hw', inv_inv, mul_assoc, mul_smul, smul_inv_smul, mul_smul]

end Functoriality
