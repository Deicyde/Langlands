/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.IdeleCharacter
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import Functoriality.Ramification
import Functoriality.Weil.Topology
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Artin–Schreier characters of the Weil group

Let `F` be a global function field of characteristic `p`. To `a ∈ F` belongs the character `w ↦ w(α) - α` of the Weil
group, where `α ^ p - α = a`. Its values are elements of `ℤ/p`, which we embed in `ℂˣ` by `j ↦ exp(2πi j / p)`. In
contrast to the Kummer characters, no choice is involved.

* `artinSchreierGaloisHom K p`: the same characters for the absolute Galois group of any field `K` of characteristic
  `p`, with values in `ℤ/p`. We need them for the completions of `F` too.
* `artinSchreierCharacter k F p`: the homomorphism from `F` to the group of characters of the Weil group.
* `coe_artinSchreierCharacter_apply`, `artinSchreierCharacter_apply_eq_one_iff`: the values of these characters, and
  their kernels.
* `artinSchreierCharacter_pow`, `artinSchreierCharacter_eq_one_iff`: the `p`-th power of the character of `a` is
  trivial, and the character of `a` itself is trivial exactly if `a = b ^ p - b` for some `b ∈ F`.
* `ideleCharacterAt_artinSchreierCharacter_of_ord_nonneg`: the character of `a` is unramified at the places where `a` is
  integral.
* `ideleCharacterAt_artinSchreierCharacter_of_mem_unitFiltration`: the main theorem, a bound for the conductor. If `a`
  has a pole of the order `m` at `v`, then the component at `v` of the character of the ideles is trivial on the
  principal units of level `m + 1`.

The bound for the conductor is a statement about the completion `K` of `F` at `v`
(`artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap`). Its proof uses no ramification groups, but only that the
local symbol `[a, x)` is bilinear, that `a` is a norm of the extension of `K` that the roots of `X ^ p - X - a`
generate, and Hensel's lemma.
-/

@[expose] public section

open TauCeti ClassFieldTheory ValuativeRel Polynomial
open scoped PlaceCompletionExtension

namespace Functoriality

section Field

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The value at `σ` of the translation character of a root `α` is the element `j` of `ℤ/p` with `σ(α) = α + j`. -/
private theorem translationHom_apply_eq_iff {L : Type*} [Field L] [Algebra K L] {a : K} {α : L}
    (hα : α ^ p - α = algebraMap K L a) {σ : Gal(L/K)} {j : Multiplicative (ZMod p)} :
    ArtinSchreier.translationHom hα σ = j ↔ σ α = α + (ZMod.cast j.toAdd : L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [ArtinSchreier.aut_apply_eq_add_translationHom hα σ, add_right_inj]
  exact ((ZMod.castHom (m := p) dvd_rfl L).injective.comp Multiplicative.toAdd.injective).eq_iff.symm

/-- The translation characters are additive in the parameter `a`. -/
private theorem translationHom_add {L : Type*} [Field L] [Algebra K L] {a b : K} {α β γ : L}
    (hα : α ^ p - α = algebraMap K L a) (hβ : β ^ p - β = algebraMap K L b) (hγ : γ ^ p - γ = algebraMap K L (a + b))
    (σ : Gal(L/K)) : ArtinSchreier.translationHom hγ σ =
      ArtinSchreier.translationHom hα σ * ArtinSchreier.translationHom hβ σ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have h : (α + β) ^ p - (α + β) = algebraMap K L (a + b) := by
    rw [map_add, ← hα, ← hβ, add_pow_char]
    ring
  rw [ArtinSchreier.translationHom_eq_of_same_u hγ h, translationHom_apply_eq_iff, map_add,
    ArtinSchreier.aut_apply_eq_add_translationHom hα, ArtinSchreier.aut_apply_eq_add_translationHom hβ, toAdd_mul,
    ZMod.cast_add dvd_rfl]
  ring

/-- The translation character of a root `α` is continuous, because `σ(α)` determines its value at `σ`. -/
private theorem continuous_translationHom {L : Type*} [Field L] [Algebra K L] [Algebra.IsIntegral K L] {a : K} {α : L}
    (hα : α ^ p - α = algebraMap K L a) : Continuous (ArtinSchreier.translationHom hα) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have h : (fun j : Multiplicative (ZMod p) ↦ α + (ZMod.cast j.toAdd : L)) ∘ ArtinSchreier.translationHom hα =
      fun σ ↦ σ α := funext fun σ ↦ (ArtinSchreier.aut_apply_eq_add_translationHom hα σ).symm
  exact (IsLocallyConstant.desc _ _ (h ▸ (Algebra.IsIntegral.isIntegral α).isLocallyConstant_apply)
    ((add_right_injective _).comp
      ((ZMod.castHom (m := p) dvd_rfl L).injective.comp Multiplicative.toAdd.injective))).continuous

variable (K p) in
/-- **The Artin–Schreier characters** of the absolute Galois group of a field `K` of characteristic `p`: to `a ∈ K`
belongs the homomorphism `σ ↦ σ(α) - α` to `ℤ/p`, where `α ^ p - α = a`. It does not depend on the choice of `α`
(`artinSchreierGaloisHom_apply_eq_iff`). -/
noncomputable def artinSchreierGaloisHom :
    Multiplicative K →* (Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod p)) :=
  have h (a : K) : ∃ α : AlgebraicClosure K, α ^ p - α = algebraMap K _ a := by
    exact IsSepClosed.pow_sub_self_surjective p _ _
  .mk' (fun a ↦ ⟨ArtinSchreier.translationHom (h a.toAdd).choose_spec, by exact continuous_translationHom _⟩)
    fun a b ↦ ContinuousMonoidHom.ext <| by exact translationHom_add _ _ _

/-- The Artin–Schreier character of `a` has the value `j` at `σ` exactly if `σ(α) = α + j`, for every root `α` of
`X ^ p - X - a`. -/
theorem artinSchreierGaloisHom_apply_eq_iff {a : K} {α : AlgebraicClosure K} (hα : α ^ p - α = algebraMap K _ a)
    {σ : Field.absoluteGaloisGroup K} {j : ZMod p} :
    artinSchreierGaloisHom K p (.ofAdd a) σ = .ofAdd j ↔ σ • α = α + (ZMod.cast j : AlgebraicClosure K) := by
  refine Iff.trans ?_ (translationHom_apply_eq_iff hα)
  rw [← ArtinSchreier.translationHom_eq_of_same_u
    (IsSepClosed.pow_sub_self_surjective p (AlgebraicClosure K) _).choose_spec hα]
  rfl

/-- The Artin–Schreier character of `a` is trivial at `σ` exactly if `σ` fixes a root `α` of `X ^ p - X - a`. -/
theorem artinSchreierGaloisHom_apply_eq_one_iff {a : K} {α : AlgebraicClosure K} (hα : α ^ p - α = algebraMap K _ a)
    {σ : Field.absoluteGaloisGroup K} : artinSchreierGaloisHom K p (.ofAdd a) σ = 1 ↔ σ • α = α := by
  rw [← ofAdd_zero, artinSchreierGaloisHom_apply_eq_iff hα, ZMod.cast_zero, add_zero]

/-- The Artin–Schreier character of `d ^ p - d` is trivial. -/
theorem artinSchreierGaloisHom_pow_sub_self (d : K) : artinSchreierGaloisHom K p (.ofAdd (d ^ p - d)) = 1 :=
  ContinuousMonoidHom.ext fun σ ↦ (artinSchreierGaloisHom_apply_eq_one_iff (α := algebraMap K _ d) (by simp)).2
    (AlgEquiv.commutes (σ : Gal(AlgebraicClosure K/K)) d)

end Field

section Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ}
  [Fact p.Prime] [CharP K p]

/-- The elements of the maximal ideal of a local field have the form `d ^ p - d`, by Hensel's lemma. -/
private theorem exists_pow_sub_self_eq_of_valuation_lt_one {c : K} (hc : valuation K c < 1) :
    ∃ d : K, d ^ p - d = c := by
  let c' : 𝒪[K] := ⟨c, hc.le⟩
  have hc' : c' ∈ 𝓂[K] := ((valuation K).mem_maximalIdeal_iff (a := c')).2 hc
  have hp : (p : 𝒪[K]) = 0 := Subtype.ext (by simp)
  -- `0` is a simple root of `X ^ p - X - c` in the residue field
  obtain ⟨d, hd, -⟩ := HenselianLocalRing.is_henselian (X ^ p - X - C c' : 𝒪[K][X])
    (monic_X_pow_sub_X_sub_C _ (Fact.out : p.Prime).one_lt) 0 (by simpa [NeZero.ne p] using hc')
    (by simp [derivative_X_pow, hp])
  exact ⟨d, by simpa [sub_eq_zero, c'] using congrArg ((↑) : 𝒪[K] → K) hd⟩

/-- The Artin symbol of `a` acts trivially on the roots of `X ^ p - X - a`, because `a` is a norm of the extension that
these roots generate. -/
private theorem artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap_self {a : Kˣ} {σ : Field.absoluteGaloisGroup K}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K a) :
    artinSchreierGaloisHom K p (.ofAdd (a : K)) σ = 1 := by
  -- we may replace `a` by `-a`: the roots of `X ^ p - X + a` generate the same extension, and `a` is the norm of the
  -- negative of a root
  suffices h : artinSchreierGaloisHom K p (.ofAdd (-a : K)) σ = 1 by
    rw [ofAdd_neg, map_inv] at h
    exact inv_eq_one.1 h
  by_cases h : ∃ w : K, w ^ p - w = -a
  · obtain ⟨w, hw⟩ := h
    rw [← hw, artinSchreierGaloisHom_pow_sub_self]
    rfl
  push Not at h
  let g : K[X] := X ^ p - X - C (-a : K)
  have : Fact (Irreducible g) := ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p h⟩
  have hroot : AdjoinRoot.root g ^ p - AdjoinRoot.root g = algebraMap K (AdjoinRoot g) (-a) :=
    ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgen := IntermediateField.adjoin_root_eq_top g
  have : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis (Fact.out : Irreducible g).ne_zero).finite
  have : IsGalois K (AdjoinRoot g) := ArtinSchreier.isGalois hroot hgen
  have : IsCyclic Gal(AdjoinRoot g/K) := ArtinSchreier.isCyclic hroot hgen
  have hmem : a ∈ normGroup K (AdjoinRoot g) :=
    mem_normGroup_of_norm_eq (x := AdjoinRoot.of g 0 - AdjoinRoot.root g) (by
      rw [AdjoinRoot.norm_algebraMap_sub_root (monic_X_pow_sub_X_sub_C _ (Fact.out : p.Prime).one_lt)]
      simp [NeZero.ne p])
  let ι : AdjoinRoot g →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have h1 := (mem_normGroup_iff_restrictNormalHom_eq_one_of_mk_eq_artinMap K _ ι σ hσ).1 hmem
  have h2 := ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv K σ) (AdjoinRoot.root g)
  rw [h1] at h2
  have h3 := (coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι (AdjoinRoot.root g))).symm.trans
    (congrArg (algebraMap _ _) h2.symm)
  refine (artinSchreierGaloisHom_apply_eq_one_iff
    (α := algebraMap (SeparableClosure K) _ (ι (AdjoinRoot.root g))) ?_).2 h3
  rw [← map_pow, ← map_sub, ← map_pow, ← map_sub, hroot, ι.commutes]
  rfl

/-- **The conductor of a local Artin–Schreier character**: if `a * (x - 1)` lies in the maximal ideal, then the Artin
symbol of `x` acts trivially on the roots of `X ^ p - X - a`.

*Proof.* Let `[a, x)` be the value of the character of `a` at the Artin symbol of `x`. It is additive in `a` and in `x`.
We have `[a, a) = 0` and `[a * x, a * x) = 0`, because these elements are norms, and `[a * (x - 1), a * x) = 0`, because
`a * (x - 1)` has the form `d ^ p - d`. So `[a, x) = [a, a * x) = [a * x, a * x) - [a * (x - 1), a * x) = 0`. -/
theorem artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap {a : K} {x : Kˣ} (h : valuation K (a * (x - 1)) < 1)
    {σ : Field.absoluteGaloisGroup K} (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    artinSchreierGaloisHom K p (.ofAdd a) σ = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [ofAdd_zero, map_one]
    rfl
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K (Units.mk0 a ha))
  have hτσ : ((τ * σ : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (Units.mk0 a ha * x) := (congrArg₂ (· * ·) hτ hσ).trans (map_mul (artinMap K) _ _).symm
  have h₁ := artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap_self (p := p) hτ
  have h₂ := artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap_self (p := p) hτσ
  rw [Units.val_mk0] at h₁
  rw [Units.val_mul, Units.val_mk0] at h₂
  obtain ⟨d, hd⟩ := exists_pow_sub_self_eq_of_valuation_lt_one (p := p) h
  have h₃ : artinSchreierGaloisHom K p (.ofAdd (a * x)) = artinSchreierGaloisHom K p (.ofAdd a) := by
    rw [show a * x = a + a * (x - 1) by ring, ofAdd_add, map_mul, ← hd, artinSchreierGaloisHom_pow_sub_self, mul_one]
  rwa [h₃, map_mul, h₁, one_mul] at h₂

end Local

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- **The Artin–Schreier characters** of the Weil group: to `a ∈ F` belongs the character `w ↦ w(α) - α` with
`α ^ p - α = a`, composed with the embedding `j ↦ exp(2πi j / p)` of `ℤ/p` in `ℂˣ`. -/
noncomputable def artinSchreierCharacter (p : ℕ) [Fact p.Prime] [CharP F p] :
    Multiplicative F →* (WeilGroup k F →ₜ* ℂˣ) where
  toFun a := .comp ⟨(Circle.toUnits.compAddChar ZMod.toCircle).toMonoidHom, continuous_of_discreteTopology⟩
    ((artinSchreierGaloisHom F p a).comp ⟨WeilGroup.toGalois k F, WeilGroup.continuous_toGalois k F⟩)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [AddChar.map_add_eq_mul]

variable {k F} {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The Artin–Schreier characters of the Weil group are the restrictions of those of the Galois group. -/
theorem artinSchreierCharacter_apply (a : Multiplicative F) (w : WeilGroup k F) : artinSchreierCharacter k F p a w =
    Circle.toUnits (ZMod.toCircle (artinSchreierGaloisHom F p a (WeilGroup.toGalois k F w)).toAdd) := rfl

/-- **The values of the Artin–Schreier characters**: if `w(α) = α + j` for a root `α` of `X ^ p - X - a` and an integer
`j`, then the character of `a` has the value `exp(2πi j / p)` at `w`. -/
theorem coe_artinSchreierCharacter_apply {a : F} {α : AlgebraicClosure F} (hα : α ^ p - α = algebraMap F _ a)
    {w : WeilGroup k F} {j : ℤ} (hj : WeilGroup.toGalois k F w • α = α + j) :
    (artinSchreierCharacter k F p (.ofAdd a) w : ℂ) = Complex.exp (2 * Real.pi * Complex.I * j / p) := by
  have h : artinSchreierGaloisHom F p (.ofAdd a) (WeilGroup.toGalois k F w) = .ofAdd (j : ZMod p) :=
    (artinSchreierGaloisHom_apply_eq_iff hα).2 (by rw [hj, ZMod.cast_intCast dvd_rfl])
  rw [artinSchreierCharacter_apply, h, toAdd_ofAdd, Circle.toUnits_apply, Units.val_mk0, ZMod.toCircle_intCast]

/-- The Artin–Schreier character of `a` is trivial at `w` exactly if `w` fixes a root `α` of `X ^ p - X - a`. -/
theorem artinSchreierCharacter_apply_eq_one_iff {a : F} {α : AlgebraicClosure F} (hα : α ^ p - α = algebraMap F _ a)
    {w : WeilGroup k F} : artinSchreierCharacter k F p (.ofAdd a) w = 1 ↔ WeilGroup.toGalois k F w • α = α := by
  have h : Function.Injective Circle.toUnits := fun x y h ↦ Circle.ext (congrArg Units.val h)
  rw [← artinSchreierGaloisHom_apply_eq_one_iff hα, artinSchreierCharacter_apply, map_eq_one_iff _ h,
    ZMod.injective_toCircle.eq_iff' (AddChar.map_zero_eq_one _), toAdd_eq_zero]

/-- The `p`-th power of an Artin–Schreier character is trivial. -/
theorem artinSchreierCharacter_pow (a : Multiplicative F) : artinSchreierCharacter k F p a ^ p = 1 := by
  rw [← map_pow, show a ^ p = 1 from Multiplicative.toAdd.injective (by simp), map_one]

/-- The Artin–Schreier character of `a` is trivial exactly if `a = b ^ p - b` for some `b ∈ F`. -/
theorem artinSchreierCharacter_eq_one_iff {a : F} :
    artinSchreierCharacter k F p (.ofAdd a) = 1 ↔ ∃ b, b ^ p - b = a := by
  obtain ⟨α, hα⟩ := IsSepClosed.pow_sub_self_surjective p (AlgebraicClosure F) (algebraMap F _ a)
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- the Galois group fixes `α`, because the Weil group is dense
    obtain ⟨b, rfl⟩ := ArtinSchreier.mem_range_algebraMap_of_fixed hα <|
      WeilGroup.smul_eq_of_forall_toGalois_smul_eq fun w : WeilGroup k F ↦
        (artinSchreierCharacter_apply_eq_one_iff hα).1 (by rw [h]; rfl)
    exact ⟨b, (algebraMap F (AlgebraicClosure F)).injective (by simpa using hα)⟩
  · rintro ⟨b, rfl⟩
    ext w
    rw [artinSchreierCharacter_apply, artinSchreierGaloisHom_pow_sub_self]
    simp

omit [IsGlobalFunctionField k F] [Fact p.Prime] [CharP F p] in
/-- An embedding of algebraic closures maps the roots of `X ^ p - X - a` to roots of the same polynomial over the
completion. -/
private theorem pow_sub_self_placeEmbedding {v : Place k F} (i : PlaceEmbedding v) {a : F} {α : AlgebraicClosure F}
    (hα : α ^ p - α = algebraMap F _ a) :
    i α ^ p - i α = algebraMap v.Completion (AlgebraicClosure v.Completion) (algebraMap F v.Completion a) := by
  rw [← map_pow, ← map_sub, hα]
  exact i.commutes a

omit [IsGlobalFunctionField k F] in
/-- Along an embedding of algebraic closures, the Artin–Schreier character of `a ∈ F` restricts to the one of the image
of `a` in the completion. -/
theorem artinSchreierGaloisHom_decompositionHom {v : Place k F} [CharP v.Completion p] (i : PlaceEmbedding v) (a : F)
    (g : Field.absoluteGaloisGroup v.Completion) : artinSchreierGaloisHom F p (.ofAdd a) (decompositionHom i g) =
      artinSchreierGaloisHom v.Completion p (.ofAdd (algebraMap F v.Completion a)) g := by
  obtain ⟨α, hα⟩ := IsSepClosed.pow_sub_self_surjective p (AlgebraicClosure F) (algebraMap F _ a)
  have hiα := pow_sub_self_placeEmbedding i hα
  have hg := (artinSchreierGaloisHom_apply_eq_iff hiα (σ := g)).1 (ofAdd_toAdd _).symm
  refine (artinSchreierGaloisHom_apply_eq_iff hα (j := (artinSchreierGaloisHom v.Completion p _ g).toAdd)).2 <|
    i.injective <| (apply_decompositionHom_smul i g α).trans <| hg.trans ?_
  change _ = i (α + _)
  rw [map_add, ZMod.cast_eq_val, ZMod.cast_eq_val, map_natCast]

omit [IsGlobalFunctionField k F] in
/-- The elements of positive order are the nonzero elements of the maximal ideal of the completion. -/
private theorem valuation_completion_lt_one_iff {v : Place k F} {y : v.Completion} (hy : y ≠ 0) :
    valuation v.Completion y < 1 ↔ 0 < v.completionPlace.ord y := by
  rw [← v.completionPlace.valuation_lt_one_iff_ord_pos hy, v.completionPlace_valuation]
  exact (Valuation.vlt_one_iff (valuation v.Completion)).symm.trans
    (Valuation.vlt_one_iff (Valued.v : Valuation v.Completion (WithZero (Multiplicative ℤ))))

/-- The principal units `x ≠ 1` of level `i ≠ 0` satisfy `ord(x - 1) ≥ i`. -/
private theorem le_ord_sub_one_of_mem_unitFiltration {v : Place k F} {i : ℕ} (hi : i ≠ 0) {x : v.Completionˣ}
    (hx : x ≠ 1) (h : x ∈ unitFiltration v.Completion i) :
    (i : ℤ) ≤ v.completionPlace.ord ((x : v.Completion) - 1) := by
  have hx' : (x : v.Completion) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hx (Units.ext h)
  rwa [mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one hi hx,
    v.normalizedValuationWithZero_completion, ← v.completionPlace_valuation,
    v.completionPlace.valuation_eq_exp_neg_ord hx', ← WithZero.exp_neg, neg_neg, WithZero.log_exp] at h

/-- The Artin–Schreier character of `a` is unramified at the places where `a` is integral. -/
theorem ideleCharacterAt_artinSchreierCharacter_of_ord_nonneg {a : F} {v : Place k F} (ha : 0 ≤ v.ord a)
    {x : v.Completionˣ} (hx : v.completionPlace.ord (x : v.Completion) = 0) :
    ideleCharacterAt v (artinSchreierCharacter k F p (.ofAdd a)) x = 1 := by
  have : CharP (AlgebraicClosure v.Completion) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure v.Completion)).injective p
  obtain ⟨α, hα⟩ := IsSepClosed.pow_sub_self_surjective p (AlgebraicClosure F) (algebraMap F _ a)
  refine forall_ideleCharacterAt_eq_one_iff.2 (fun w ⟨i, w', hw', hi⟩ ↦ ?_) x hx
  have hσ : weilToAbsolute v.Completion w' ∈ inertiaSubgroup v.Completion := by
    simpa using (ker_weilDegree (K := v.Completion)).le (MonoidHom.mem_ker.2 hw')
  refine (artinSchreierCharacter_apply_eq_one_iff hα).2 (i.injective ((hi α).trans ?_))
  have hiα := pow_sub_self_placeEmbedding i hα
  -- the root `i α` is integral
  have ha' : algebraMap F v.Completion a ∈ 𝒪[v.Completion] := by
    rw [v.integer_completion_eq, v.algebraMap_completion]
    exact v.completionPlace.mem_integers_iff_ord_nonneg.2 (by rwa [v.ord_completionEmbedding])
  have hint : IsIntegral 𝒪[v.Completion] (i α) := by
    refine ⟨X ^ p - X - C ⟨_, ha'⟩, monic_X_pow_sub_X_sub_C _ (Fact.out : p.Prime).one_lt, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, hiα]
    exact sub_self _
  -- an element `j` of `ℤ/p` is the difference of `i α` and its conjugate, and the inverse of `j` is integral
  have : CharP v.Completion p := charP_of_injective_algebraMap (algebraMap F v.Completion).injective p
  obtain ⟨j, hj⟩ : ∃ j : ZMod p, weilToAbsolute v.Completion w' • i α - i α = ZMod.cast j :=
    ⟨_, sub_eq_iff_eq_add'.2 ((artinSchreierGaloisHom_apply_eq_iff hiα).1 (ofAdd_toAdd _).symm)⟩
  have hj' : (ZMod.cast j : AlgebraicClosure v.Completion)⁻¹ = algebraMap 𝒪[v.Completion] _ (j⁻¹).val := by
    rw [map_natCast, ← ZMod.cast_eq_val]
    exact (map_inv₀ (ZMod.castHom (m := p) dvd_rfl _) j).symm
  exact apply_eq_of_mem_inertiaSubgroup hσ hint (((congrArg _ hj).trans hj') ▸ isIntegral_algebraMap)

/-- **The conductor of an Artin–Schreier character**: if the order of the pole of `a` at `v` is at most `m`, then the
component at `v` is trivial on the principal units of level `m + 1`. -/
theorem ideleCharacterAt_artinSchreierCharacter_of_mem_unitFiltration {a : F} {v : Place k F} {m : ℕ}
    (ha : -(m : ℤ) ≤ v.ord a) {x : v.Completionˣ} (hx : x ∈ unitFiltration v.Completion (m + 1)) :
    ideleCharacterAt v (artinSchreierCharacter k F p (.ofAdd a)) x = 1 := by
  have : CharP v.Completion p := charP_of_injective_algebraMap (algebraMap F v.Completion).injective p
  rcases eq_or_ne x 1 with rfl | hx1
  · exact map_one _
  have h : valuation v.Completion (algebraMap F v.Completion a * (x - 1)) < 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have ha1 : algebraMap F v.Completion a ≠ 0 := (_root_.map_ne_zero _).2 ha0
    have hx2 : (x : v.Completion) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hx1 (Units.ext h)
    rw [valuation_completion_lt_one_iff (mul_ne_zero ha1 hx2), Place.ord_mul _ ha1 hx2, v.algebraMap_completion,
      v.ord_completionEmbedding]
    have := le_ord_sub_one_of_mem_unitFiltration m.succ_ne_zero hx1 hx
    push_cast at this
    omega
  let i : PlaceEmbedding v := IsAlgClosed.lift
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap v.Completion x)
  have hσ : (weilToAbsolute v.Completion w : Field.absoluteGaloisGroupAbelianization v.Completion) =
      artinMap v.Completion x := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  rw [ideleCharacterAt_apply _ i hw, inv_eq_one, artinSchreierCharacter_apply, toGalois_weilRestriction,
    artinSchreierGaloisHom_decompositionHom, artinSchreierGaloisHom_apply_eq_one_of_mk_eq_artinMap h hσ]
  simp

end Functoriality
