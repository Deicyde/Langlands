/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.ConstantCharacter
public import Functoriality.ClassField.CupClass
public import Functoriality.Weil.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import Functoriality.ClassField.ConstantSplitting
import Functoriality.Weil.LocalRestriction
import TauCeti.Algebra.AddCircle
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Artin reciprocity for global function fields

Let `F` be a global function field, `χ` a character of its absolute Galois group with values in `ℚ/ℤ` and an open
kernel, and `a ∈ Fˣ`. For every place `v` choose an embedding of the algebraic closure of `F` in the one of `F_v`, and
let `χ_v(a)` be the value of `χ` at the Artin symbol of `a` in `F_v`. Then `χ_v(a) = 0` for almost all `v`, and
`∑_v χ_v(a) = 0`. This is the reciprocity law of Artin.

* `IsConstantCharacter.apply_artinMap`: the value of the constant character of level `m` at the Artin symbol of
  `x ∈ F_vˣ` is `ord_v(x) * deg(v) / m`.
* `invMap_brBaseChange_cupClass`: the value `χ_v(a)` is the invariant of the Brauer class `a ∪ δχ` at `v`.
* `hasFiniteSupport_apply_artinMap`, `finsum_apply_artinMap_eq_zero`: the theorem.

*Proof.* The class `a ∪ δχ` is split by finitely many constants (`exists_finite_brBaseChange_cupClass_eq_zero`), by
Tsen's theorem. So it is equal to `b ∪ δψ` for the constant character `ψ` of some level `m` and an element `b ∈ Fˣ`
(`exists_isConstantCharacter_cupClass_eq`), and its invariant at `v` is `ord_v(b) * deg(v) / m`. The sum of these
invariants vanishes, because the divisor of `b` has degree zero.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory
open scoped PlaceCompletionExtension

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- On the separable closures, `decompositionHom i` is the restriction along the embedding that `i` induces. -/
private theorem absoluteGaloisGroupRestrictEquiv_decompositionHom {v : Place k F} (i : PlaceEmbedding v)
    (σ : Field.absoluteGaloisGroup v.Completion) :
    absoluteGaloisGroupRestrictEquiv F (decompositionHom i σ) =
      absoluteGaloisGroupMap i.restrictSeparableClosure (absoluteGaloisGroupRestrictEquiv v.Completion σ) :=
  ((absoluteGaloisGroupMap_restrictSeparableClosure_eq_iff i).2 fun x ↦ (apply_decompositionHom_smul i σ x).symm).symm

variable [IsGlobalFunctionField k F]

/-- **Local symbols of constant characters**: the value of the constant character of level `m` at the Artin symbol of
`x ∈ F_vˣ` is `ord_v(x) * deg(v) / m`. -/
theorem IsConstantCharacter.apply_artinMap {m : ℕ} {ψ : GaloisCharacter F} (hψ : IsConstantCharacter k m ψ)
    {v : Place k F} (i : PlaceEmbedding v) {x : v.Completionˣ} {σ : Field.absoluteGaloisGroup v.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization v.Completion) = artinMap v.Completion x) :
    ψ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom i σ))) =
      (((v.completionPlace.ord (x : v.Completion) * v.degree : ℤ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  -- the value is a local invariant, so it depends only on `x`
  have h {τ : Field.absoluteGaloisGroup v.Completion}
      (hτ : (τ : Field.absoluteGaloisGroupAbelianization v.Completion) = artinMap v.Completion x) :
      ψ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom i τ))) = invMap v.Completion
        (cupClass (ψ.restrict i.restrictSeparableClosure) (GaloisCharacter.isOpen_ker_restrict _ hψ.isOpen_ker) x) := by
    rw [invMap_cupClass _ _ _ hτ, GaloisCharacter.restrict_apply, absoluteGaloisGroupRestrictEquiv_decompositionHom]
  -- an element `w` of the Weil group of `F_v` that represents the Artin symbol of `x`
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  have hw' : (weilToAbsolute v.Completion w : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion x := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  rw [h hσ, ← h hw', ← toGalois_weilRestriction, hψ.apply_toGalois, degree_weilRestriction_of_mk_eq_weilArtinMap i hw,
    toAdd_ofAdd]

variable (χ : GaloisCharacter F) (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup F)))) (a : Fˣ)

/-- The invariant of `a ∪ δχ` at a place `v` is the value of `χ` at the Artin symbol of `a` in `F_v`. -/
theorem invMap_brBaseChange_cupClass {v : Place k F} (i : PlaceEmbedding v)
    {σ : Field.absoluteGaloisGroup v.Completion} (hσ : (σ : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion (Units.map (algebraMap F v.Completion) a)) :
    invMap v.Completion (brBaseChange F v.Completion (cupClass χ hχ a)) =
      χ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom i σ))) := by
  rw [brBaseChange_cupClass i.restrictSeparableClosure, invMap_cupClass _ _ _ hσ, GaloisCharacter.restrict_apply,
    absoluteGaloisGroupRestrictEquiv_decompositionHom]

include hχ in
/-- The values of a character at the Artin symbols of `a ∈ Fˣ` are the values `ord_v(b) * deg(v) / m`, for some `m` and
some `b ∈ Fˣ`. -/
private theorem exists_forall_apply_artinMap_eq :
    ∃ (m : ℕ) (b : Fˣ), ∀ (v : Place k F) (i : PlaceEmbedding v) (σ : Field.absoluteGaloisGroup v.Completion),
      (σ : Field.absoluteGaloisGroupAbelianization v.Completion) =
        artinMap v.Completion (Units.map (algebraMap F v.Completion) a) →
      χ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom i σ))) =
        (((v.ord (b : F) * v.degree : ℤ) / m : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨S, hS, hS', h⟩ := exists_finite_brBaseChange_cupClass_eq_zero (k := k) χ hχ a
  obtain ⟨m, ψ, hψ, b, -, hb⟩ := exists_isConstantCharacter_cupClass_eq hS hS' h
  refine ⟨m, b, fun v i σ hσ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap v.Completion (Units.map (algebraMap F v.Completion) b))
  rw [← invMap_brBaseChange_cupClass χ hχ a i hσ, ← hb, invMap_brBaseChange_cupClass ψ hψ.isOpen_ker b i hτ,
    hψ.apply_artinMap i hτ, Units.coe_map, MonoidHom.coe_ofClass, Place.algebraMap_completion,
    Place.ord_completionEmbedding]

variable (i : ∀ v : Place k F, PlaceEmbedding v) {σ : ∀ v : Place k F, Field.absoluteGaloisGroup v.Completion}
  (hσ : ∀ v, (σ v : Field.absoluteGaloisGroupAbelianization v.Completion) =
    artinMap v.Completion (Units.map (algebraMap F v.Completion) a))

include hχ hσ

/-- The value of a character at the Artin symbol of `a ∈ Fˣ` vanishes at almost all places. -/
theorem hasFiniteSupport_apply_artinMap :
    (fun v ↦ χ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom (i v) (σ v))))).HasFiniteSupport := by
  obtain ⟨m, b, h⟩ := exists_forall_apply_artinMap_eq (k := k) χ hχ a
  refine (Place.finite_setOf_ord_ne_zero (IsGlobalFunctionField.isFunctionField k F) (b : F)).subset fun v hv hb ↦ hv ?_
  exact (h v (i v) (σ v) (hσ v)).trans (by rw [hb, zero_mul, Int.cast_zero, zero_div, AddCircle.coe_zero])

/-- **Artin reciprocity** for a global function field `F`: the values of a character of the absolute Galois group at the
local Artin symbols of an element `a ∈ Fˣ` add up to zero. -/
theorem finsum_apply_artinMap_eq_zero :
    ∑ᶠ v, χ (.ofMul (absoluteGaloisGroupRestrictEquiv F (decompositionHom (i v) (σ v)))) = 0 := by
  obtain ⟨m, b, h⟩ := exists_forall_apply_artinMap_eq (k := k) χ hχ a
  have hF := IsGlobalFunctionField.isFunctionField k F
  have hfin : (fun v : Place k F ↦ v.ord (b : F) * (v.degree : ℤ)).HasFiniteSupport :=
    (Place.finite_setOf_ord_ne_zero hF (b : F)).subset fun v hv hb ↦ hv (by simp [hb])
  -- the homomorphism `n ↦ n / m`
  let f : ℤ →+ AddCircle (1 : ℚ) := (ZMod.toRatAddCircle m).comp (Int.castAddHom (ZMod m))
  rw [finsum_congr fun v ↦ (h v (i v) (σ v) (hσ v)).trans (ZMod.toRatAddCircle_intCast m _).symm]
  exact (f.map_finsum hfin).symm.trans (by rw [Divisor.finsum_ord_mul_degree hF, map_zero])

end Functoriality
