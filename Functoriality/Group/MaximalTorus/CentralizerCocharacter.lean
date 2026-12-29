/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.CocharacterLimit
import Functoriality.Group.MaximalTorus.Cocharacter
import Functoriality.Group.MaximalTorus.DominantLimit
import Functoriality.Group.RootSpaces.Borel
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Cocharacters of the centralizer of a regular cocharacter

Let `ψ` be a cocharacter of a connected reductive group over an algebraically closed field such that `P(ψ)` is a Borel
subgroup and `Z(ψ)` is a maximal torus. Let `T` be a split maximal torus with a choice of positive roots, which is given
by a regular cocharacter `ρ` of `T`.

`exists_forall_conjCocharacter_eq` identifies the cocharacters of the torus `Z(ψ)` with those of `T`: there is a point
`g₀` such that `y ↦ g₀ y g₀⁻¹` is a bijection from the cocharacters of `T` to those of `Z(ψ)`, and it carries a
cocharacter with the same positive roots as `ρ` to `ψ`. It also has the following uniqueness property. If a cocharacter
`l` of `Z(ψ)` with `P(ψ) ⊆ P(l)` is conjugate to a cocharacter `y` of `T` that is nonnegative on the positive roots,
then `l = g₀ y g₀⁻¹`.

## The proof

All Borel subgroups are conjugate, and so are the maximal tori of a Borel subgroup. This gives `g₀`. For the last
statement, `l` and `g₀ y g₀⁻¹` are both conjugate to `y`, so `exists_forall_limit_pointsHom_eq` says that their values
have the same limits along `ψ`. But every point of `Z(ψ)` is its own limit.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

variable {k : Type} [Field k] {H : FiniteTypeCommHopfAlgCat.{0, 0} k}

/-- A cocharacter over an infinite field with values in a closed subgroup kills the functions that vanish on this
subgroup. -/
theorem toIdeal_le_ker_of_forall_pointsHom_mem [Infinite kˣ] {l : H →ₐc[k] LaurentPolynomial k} {I : HopfIdeal k H.obj}
    (h : ∀ c : kˣ, Cocharacter.pointsHom k l c ∈
      CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := by
  intro x hx
  refine RingHom.mem_ker.mpr (RingHom.laurent_eval₂_family_injective (algebraMap k k) Function.injective_id
    (id : kˣ → kˣ) (by simpa using Set.infinite_univ) (funext fun c ↦ ?_))
  have := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp (h c) x (HopfIdeal.mem_toIdeal.mp hx)
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply] at this
  simpa [laurentEval_eq_eval₂] using this

variable [IsAlgClosed k] {r : ℕ} (T : SplitMaximalTorus k H.obj r)
  {ρ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ} {ψ : H →ₐc[k] LaurentPolynomial k}

/-- If `P(ψ)` is a Borel subgroup and `Z(ψ)` is a maximal torus, then some point conjugates a cocharacter `ψ'` of `T`
with the same positive roots as the regular cocharacter `ρ` to `ψ`, and `T` is the centralizer of `ψ'`. -/
private theorem exists_cocharacter_conjCocharacter_eq (hH : reductiveCommHopfAlgProperty k H)
    (hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ρ ≠ 0)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal ψ))
    (hT : HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal ψ)) :
    ∃ (g : WithConv (H →ₐ[k] k)) (ψ' : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (T.coordinateMap.hom.cocharacter ψ').conjCocharacter g = ψ ∧
        T.definingIdeal = Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ') ∧
        ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ' ≠ 0 ∧
          (0 ≤ DiagonalizableGroup.pairing α ψ' ↔ 0 < DiagonalizableGroup.pairing α ρ) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have hB₀ := isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH T hρ
  -- a point `g` that conjugates `P(ψ)` to `P(ρ)`, and a point `b` of `P(ρ)` that conjugates `g Z(ψ) g⁻¹` to `T`
  obtain ⟨g, hg⟩ := hB.exists_conjugate_eq hB₀
  obtain ⟨b, hb, hbT⟩ := (hT.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq
    T.isMaximalTorus_definingIdeal (hg ▸ HopfIdeal.conjugate_mono g
      (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal ψ))
    ((Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ρ))
  have hP : Cocharacter.parabolicDefiningHopfIdeal (ψ.conjCocharacter (b * g)) =
      Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ρ) := by
    rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_mul, hg]
    exact HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb
  have hL : T.definingIdeal = Cocharacter.leviDefiningHopfIdeal (ψ.conjCocharacter (b * g)) := by
    rw [BialgHom.leviDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_mul, hbT]
  obtain ⟨ψ', hψ', hψ₀⟩ := exists_cocharacter_eq_of_definingIdeal_eq hH T hL
  refine ⟨(b * g)⁻¹, ψ', ?_, hψ' ▸ hL, fun α hα ↦ ⟨hψ₀ α hα, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [hψ', BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one]
  · rw [← hψ'] at hP
    exact ((BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff _ ψ' ρ).mp hP.ge α hα h).lt_of_ne' (hρ α hα)
  · rw [← hψ'] at hP
    exact (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff _ ρ ψ').mp hP.le α hα h.le

/-- **The cocharacters of the centralizer of a regular cocharacter.** Let `G` be a connected reductive group over an
algebraically closed field, let `T` be a split maximal torus with the positive roots given by the regular cocharacter
`ρ`, and let `ψ` be a cocharacter of `G` such that `P(ψ)` is a Borel subgroup and `Z(ψ)` is a maximal torus. There are a
point `g₀` of `G` and a cocharacter `ψ'` of `T` with the following properties.

* The conjugate of `ψ'` by `g₀` is `ψ`. The cocharacter `ψ'` is regular and has the same positive roots as `ρ`.
* The cocharacters of `G` with values in `Z(ψ)` are the conjugates by `g₀` of the cocharacters of `T`.
* Let `l` be a cocharacter with values in `Z(ψ)` and `P(ψ) ⊆ P(l)`. If `l` is conjugate to a cocharacter `y` of `T` that
  is nonnegative on the positive roots, then `l` is the conjugate of `y` by `g₀`. -/
theorem exists_forall_conjCocharacter_eq (hH : reductiveCommHopfAlgProperty k H)
    (hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ρ ≠ 0)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal ψ))
    (hT : HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal ψ)) :
    ∃ (g₀ : WithConv (H →ₐ[k] k)) (ψ' : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (T.coordinateMap.hom.cocharacter ψ').conjCocharacter g₀ = ψ ∧
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ' ≠ 0 ∧
        (0 ≤ DiagonalizableGroup.pairing α ψ' ↔ 0 < DiagonalizableGroup.pairing α ρ)) ∧
      (∀ l : H →ₐc[k] LaurentPolynomial k, (∀ c : kˣ, Cocharacter.pointsHom k l c ∈ Cocharacter.levi k ψ) ↔
        ∃ y, (T.coordinateMap.hom.cocharacter y).conjCocharacter g₀ = l) ∧
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (y : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
        (g : WithConv (H →ₐ[k] k)), (∀ c : kˣ, Cocharacter.pointsHom k l c ∈ Cocharacter.levi k ψ) →
        Cocharacter.parabolicDefiningHopfIdeal l ≤ Cocharacter.parabolicDefiningHopfIdeal ψ →
        (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, 0 < DiagonalizableGroup.pairing α ρ →
          0 ≤ DiagonalizableGroup.pairing α y) →
        l.conjCocharacter g = T.coordinateMap.hom.cocharacter y →
          (T.coordinateMap.hom.cocharacter y).conjCocharacter g₀ = l := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨g₀, ψ', rfl, hL, hsign⟩ := exists_cocharacter_conjCocharacter_eq T hH hρ hB hT
  have hZ (y : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (c : kˣ) :
      Cocharacter.pointsHom k ((T.coordinateMap.hom.cocharacter y).conjCocharacter g₀) c ∈
        Cocharacter.levi k ((T.coordinateMap.hom.cocharacter ψ').conjCocharacter g₀) := by
    rw [BialgHom.pointsHom_conjCocharacter, BialgHom.conj_mem_levi_conjCocharacter_iff, BialgHom.pointsHom_cocharacter]
    exact BialgHom.mapDomain_mem_levi_cocharacter _ ψ' _
  refine ⟨g₀, ψ', rfl, hsign, fun l ↦ ⟨fun hl ↦ ?_, ?_⟩, fun l y g hl hle hy hg ↦ ?_⟩
  · -- the conjugate of `l` by `g₀⁻¹` has values in `T`
    obtain ⟨y, hy⟩ := exists_cocharacter_eq_of_ker_le T.surjective (l := l.conjCocharacter g₀⁻¹) fun x hx ↦ by
      refine toIdeal_le_ker_of_forall_pointsHom_mem (I := T.definingIdeal) (fun c ↦ ?_)
        (HopfIdeal.mem_toIdeal.mpr ((T.mem_definingIdeal x).mpr (BialgHom.mem_ker_toAlgHom_toRingHom.mp hx)))
      have := BialgHom.mem_levi_conjCocharacter_iff_inv_mul_mul_mem.mp (hl c)
      rwa [hL, Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal, BialgHom.pointsHom_self_conjCocharacter,
        inv_inv]
    exact ⟨y, by rw [hy, BialgHom.conjCocharacter_conjCocharacter, mul_inv_cancel, BialgHom.conjCocharacter_one]⟩
  · rintro ⟨y, rfl⟩
    exact hZ y
  · -- the values of both cocharacters have the same limits along `ψ`
    have hP : Cocharacter.parabolicDefiningHopfIdeal ((T.coordinateMap.hom.cocharacter y).conjCocharacter g₀) ≤
        Cocharacter.parabolicDefiningHopfIdeal ((T.coordinateMap.hom.cocharacter ψ').conjCocharacter g₀) := by
      rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter,
        HopfIdeal.conjugate_le_conjugate_iff, BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff]
      exact fun α hα h ↦ hy α hα ((hsign α hα).2.mp h)
    obtain ⟨g₁, hg₁⟩ := exists_forall_limit_pointsHom_eq T hH hρ hB hT
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := k) Function.injective_id
      (Set.infinite_univ.mono fun c _ ↦ ?_)
    have h₁ := hg₁ l y g hle hy hg c (Cocharacter.levi_le_parabolic (hl c))
    have h₂ := hg₁ _ y g₀⁻¹ hP hy (by
      rw [BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one]) c
        (Cocharacter.levi_le_parabolic (hZ y c))
    rw [Cocharacter.limit_of_mem_levi (hl c)] at h₁
    rw [Cocharacter.limit_of_mem_levi (hZ y c)] at h₂
    exact h₂.trans h₁.symm

end Functoriality
