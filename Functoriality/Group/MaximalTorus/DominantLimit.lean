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
import Functoriality.Group.DynamicWeights
import Functoriality.Group.MaximalTorus.Cocharacter
import Functoriality.Group.RootSpaces.Borel
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Limits of dominant cocharacters

Let `ψ` be a cocharacter of a connected reductive group over an algebraically closed field such that `P(ψ)` is a Borel
subgroup and `Z(ψ)` is a maximal torus. Let `T` be a split maximal torus with a choice of positive roots, which is given
by a regular cocharacter `ρ` of `T`.

Every point of `P(ψ)` has a limit along `ψ`, which is a point of `Z(ψ)`. This file determines the limits of the values
of a cocharacter `l` with `P(ψ) ⊆ P(l)`. If `l` is conjugate to a cocharacter `y` of `T` that is nonnegative on the
positive roots, then the limit of `l(c)` is `g₀⁻¹ y(c) g₀`, where the point `g₀` depends only on `ψ`, `T` and `ρ`
(`exists_forall_limit_pointsHom_eq`). In particular, the limit is a homomorphism in `y`, although the elements that
conjugate the cocharacters `l` to the cocharacters `y` are unrelated.

## The proof

All Borel subgroups are conjugate, and so are the maximal tori of a Borel subgroup. So there is a point `g₀` such that
`ψ' = g₀ ψ g₀⁻¹` is a cocharacter of `T` with the same positive roots as `ρ`. Let `y = g l g⁻¹`. The Borel subgroup
`P(ψ')` lies in `P(y)` and in the conjugate of `P(y)` by `p = g₀ g⁻¹`. This implies that `p` is a point of `P(y)`.
Therefore `g₀ l(c) g₀⁻¹ = p y(c) p⁻¹` is the product of an element of `U(y)` and of `y(c)`. The group `U(y)` is
contained in `U(ψ')`, so the limit of this product along `ψ'` is `y(c)`.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace Functoriality

variable {k : Type} [Field k] {H : FiniteTypeCommHopfAlgCat.{0, 0} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r) {ρ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  {ψ : H →ₐc[k] LaurentPolynomial k}

/-- If `P(ψ)` is a Borel subgroup and `Z(ψ)` is a maximal torus, then some conjugate of `ψ` is a cocharacter of `T` with
the same positive roots as the regular cocharacter `ρ` of `T`. -/
private theorem exists_conjCocharacter_eq_cocharacter_of_isMaximalTorus [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H)
    (hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ρ ≠ 0)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal ψ))
    (hT : HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal ψ)) :
    ∃ (g : WithConv (H →ₐ[k] k)) (ψ' : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      ψ.conjCocharacter g = T.coordinateMap.hom.cocharacter ψ' ∧
        HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal (ψ.conjCocharacter g)) ∧
        ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
          DiagonalizableGroup.pairing α ψ' ≠ 0 ∧
            (0 < DiagonalizableGroup.pairing α ψ' → 0 < DiagonalizableGroup.pairing α ρ) := by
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
  obtain ⟨ψ', hψ', hψ₀⟩ := exists_cocharacter_eq_of_definingIdeal_eq hH T (l := ψ.conjCocharacter (b * g)) (by
    rw [BialgHom.leviDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_mul, hbT])
  refine ⟨b * g, ψ', hψ'.symm, hP ▸ hB₀, fun α hα ↦ ⟨hψ₀ α hα, fun h ↦ ?_⟩⟩
  rw [← hψ'] at hP
  exact ((BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff _ ψ' ρ).mp hP.ge α hα h.le).lt_of_ne' (hρ α hα)

/-- A point `p` of `P(l)` commutes with the values of `l` up to elements of `U(l)`. -/
private theorem conj_pointsHom_mul_inv_mem_unipotent {l : H →ₐc[k] LaurentPolynomial k} {p : WithConv (H →ₐ[k] k)}
    (hp : p ∈ Cocharacter.parabolic k l) (c : kˣ) :
    p * Cocharacter.pointsHom k l c * p⁻¹ * (Cocharacter.pointsHom k l c)⁻¹ ∈ Cocharacter.unipotent k l := by
  have ht : Cocharacter.pointsHom k l c ∈ Cocharacter.levi k l := Cocharacter.pointsHom_mem_levi c
  have ht' := Cocharacter.levi_le_parabolic ht
  have h : p * Cocharacter.pointsHom k l c * p⁻¹ * (Cocharacter.pointsHom k l c)⁻¹ ∈ Cocharacter.parabolic k l :=
    mul_mem (mul_mem (mul_mem hp ht') (inv_mem hp)) (inv_mem ht')
  refine Cocharacter.mem_unipotent_iff.mpr ⟨h, ?_⟩
  have h' : (⟨_, h⟩ : Cocharacter.parabolic k l) = ⟨p, hp⟩ * ⟨_, ht'⟩ * ⟨p, hp⟩⁻¹ * ⟨_, ht'⟩⁻¹ := rfl
  rw [h', map_mul, map_mul, map_mul, map_inv, map_inv, Cocharacter.limit_of_mem_levi ht,
    (BialgHom.commute_pointsHom_of_mem_levi l (Cocharacter.limit_mem_levi _) c).eq, mul_inv_cancel_right,
    mul_inv_cancel]

/-- If a point `x` of `P(l)` differs from a point `t` of `Z(l)` by an element of `U(l)`, then its limit is `t`. -/
private theorem limit_eq_of_mul_inv_mem_unipotent {l : H →ₐc[k] LaurentPolynomial k} {x t : WithConv (H →ₐ[k] k)}
    (hx : x ∈ Cocharacter.parabolic k l) (ht : t ∈ Cocharacter.levi k l) (h : x * t⁻¹ ∈ Cocharacter.unipotent k l) :
    Cocharacter.limit k l ⟨x, hx⟩ = t := by
  obtain ⟨h₁, h₂⟩ := Cocharacter.mem_unipotent_iff.mp h
  have h₃ : (⟨x, hx⟩ : Cocharacter.parabolic k l) = ⟨x * t⁻¹, h₁⟩ * ⟨t, Cocharacter.levi_le_parabolic ht⟩ :=
    Subtype.ext (inv_mul_cancel_right x t).symm
  rw [h₃, map_mul, h₂, one_mul, Cocharacter.limit_of_mem_levi ht]

/-- The pairing of the inverse of a character with a cocharacter. -/
private theorem pairing_inv_left {X : Type*} [CommGroup X] (χ : X) (ψ : X →* Multiplicative ℤ) :
    DiagonalizableGroup.pairing χ⁻¹ ψ = -DiagonalizableGroup.pairing χ ψ := by
  rw [DiagonalizableGroup.pairing_def, map_inv, toAdd_inv, DiagonalizableGroup.pairing_def]

/-- For a cocharacter `y` of `T` that is nonnegative on the positive roots of a regular cocharacter `ψ'` of `T`, the
group `U(y)` is contained in `U(ψ')`. -/
private theorem unipotent_le_unipotent (hH : reductiveCommHopfAlgProperty k H)
    {ψ' y : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ' : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ' ≠ 0)
    (hy : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, 0 < DiagonalizableGroup.pairing α ψ' →
      0 ≤ DiagonalizableGroup.pairing α y) :
    Cocharacter.unipotent k (T.coordinateMap.hom.cocharacter y) ≤
      Cocharacter.unipotent k (T.coordinateMap.hom.cocharacter ψ') := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  refine unipotent_cocharacter_le_unipotent_cocharacter _ fun α hα h ↦ ?_
  -- otherwise the root `α⁻¹` is positive on `ψ'`, but negative on `y`
  by_contra hneg
  have h₁ := hy α⁻¹ (inv_mem_nontrivialAdjointWeights hH T hα) (by
    rw [pairing_inv_left]
    have := hψ' α hα
    lia)
  rw [pairing_inv_left] at h₁
  lia

/-- **The limit of a dominant cocharacter.** Let `P(ψ)` be a Borel subgroup of a connected reductive group such that
`Z(ψ)` is a maximal torus, and let `ρ` be a regular cocharacter of a split maximal torus `T`. There is a point `g₀` such
that the following holds for every cocharacter `l` of the group with `P(ψ) ⊆ P(l)`. If `l` is conjugate to a cocharacter
`y` of `T` that is nonnegative on the positive roots of `ρ`, then the limit along `ψ` of a value `l(c)` in `P(ψ)` is
`g₀⁻¹ y(c) g₀`. The point `g₀` depends neither on `l` nor on the element that conjugates `l` to `y`. -/
theorem exists_forall_limit_pointsHom_eq [IsAlgClosed k] (hH : reductiveCommHopfAlgProperty k H)
    (hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ρ ≠ 0)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal ψ))
    (hT : HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal ψ)) :
    ∃ g₀ : WithConv (H →ₐ[k] k), ∀ (l : H →ₐc[k] LaurentPolynomial k)
      (y : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (g : WithConv (H →ₐ[k] k)),
      Cocharacter.parabolicDefiningHopfIdeal l ≤ Cocharacter.parabolicDefiningHopfIdeal ψ →
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, 0 < DiagonalizableGroup.pairing α ρ →
        0 ≤ DiagonalizableGroup.pairing α y) →
      l.conjCocharacter g = T.coordinateMap.hom.cocharacter y →
      ∀ (c : kˣ) (hc : Cocharacter.pointsHom k l c ∈ Cocharacter.parabolic k ψ), Cocharacter.limit k ψ ⟨_, hc⟩ =
        g₀⁻¹ * Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y) c * g₀ := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨g₀, ψ', hψ', hB', hpos⟩ := exists_conjCocharacter_eq_cocharacter_of_isMaximalTorus T hH hρ hB hT
  refine ⟨g₀, fun l y g hl hy hg c hc ↦ ?_⟩
  have hy' (α) (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
      (h : 0 < DiagonalizableGroup.pairing α ψ') : 0 ≤ DiagonalizableGroup.pairing α y := hy α hα ((hpos α hα).2 h)
  -- the Borel subgroup `P(ψ')` lies in `P(y)` and in the conjugate of `P(y)` by `p = g₀ g⁻¹`, so `p` lies in `P(y)`
  have hle : Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter y) ≤
      Cocharacter.parabolicDefiningHopfIdeal (ψ.conjCocharacter g₀) := by
    rw [hψ', BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff]
    exact fun α hα h ↦ hy' α hα (h.lt_of_ne' (hpos α hα).1)
  have hp : g₀ * g⁻¹ ∈ Cocharacter.parabolic k (T.coordinateMap.hom.cocharacter y) := by
    rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    refine hB'.mem_quotientPointsSubgroup_of_conjugate_le
      (fun _ h ↦ mem_quotientPointsSubgroup_of_conjugate_eq_self hH hB' h) hle ?_
    rw [← BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, ← hg, BialgHom.conjCocharacter_conjCocharacter,
      inv_mul_cancel_right, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter,
      BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]
    exact HopfIdeal.conjugate_mono g₀ hl
  -- so `g₀ l(c) g₀⁻¹ = p y(c) p⁻¹` differs from `y(c)` by an element of `U(y)`, which is contained in `U(ψ')`
  have ht : g * Cocharacter.pointsHom k l c * g⁻¹ =
      Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y) c := by
    have h := BialgHom.pointsHom_conjCocharacter (A := k) l g c
    rw [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, hg] at h
    exact h.symm
  have hu := unipotent_le_unipotent T hH (fun α hα ↦ (hpos α hα).1) hy' (conj_pointsHom_mul_inv_mem_unipotent hp c)
  have hx : g₀ * Cocharacter.pointsHom k l c * g₀⁻¹ ∈ Cocharacter.parabolic k (ψ.conjCocharacter g₀) := by
    have h := (BialgHom.conj_mem_parabolic_conjCocharacter_iff ψ g₀ (Cocharacter.pointsHom k l c)).mpr hc
    rwa [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h
  have hlim := limit_eq_of_mul_inv_mem_unipotent hx
    (t := Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y) c) (by
      rw [hψ', BialgHom.pointsHom_cocharacter]
      exact BialgHom.mapDomain_mem_levi_cocharacter _ ψ' _) (by
      rw [hψ']
      refine (congrArg (· ∈ Cocharacter.unipotent k _) ?_).mp hu
      rw [← ht]
      group)
  have h := BialgHom.limit_conjCocharacter ψ g₀ hx
  simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h
  rw [hlim] at h
  rw [h]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end Functoriality
