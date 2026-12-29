/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.GeometricCocharacter
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.LinearAlgebra.RootSystem.Positive
import Functoriality.Group.CocharacterLimit
import Functoriality.Group.MaximalTorus.CentralizerCocharacter
import Functoriality.Group.MaximalTorus.Coordinates
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# The cocharacters of a maximal torus over the algebraic closure of a local field

Let `G` be a connected reductive group over a global field `F` with an absolute root datum `D`, let `v` be a place, and
let `ψ` be a cocharacter of `G` over `F_v` such that `P(ψ)` is a Borel subgroup and `Z(ψ)` is a maximal torus over the
algebraic closure. Some element `g₀` conjugates `Z(ψ)` and `P(ψ)` to the torus of `D` and the Borel subgroup of its
base. So the cocharacter lattice `Y` of `D` parametrizes the cocharacters of `Z(ψ)` over the algebraic closure: the
element `y` corresponds to `g₀⁻¹ y g₀`.

`IsCentralizerParametrization D i ψ j` lists the properties of this map `j` that we use, and
`exists_isCentralizerParametrization` constructs it. The most important one is the uniqueness
`IsCentralizerParametrization.eq_of_isConjugateTo`: if a cocharacter `l` of `Z(ψ)` with `P(ψ) ⊆ P(l)` is conjugate in
`G` to a dominant element `y` of `Y`, then `l = j y`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) (i : PlaceEmbedding v)

/-- The map `j` **parametrizes the cocharacters of the centralizer** `Z(ψ)` over the algebraic closure of `F_v` by the
cocharacter lattice `Y` of the absolute root datum `D`, for a cocharacter `ψ` over `F_v` such that `P(ψ)` is a Borel
subgroup and `Z(ψ)` is a maximal torus. -/
structure IsCentralizerParametrization (ψ : LocalCocharacter G v) (j : Y → GeometricCocharacter G v) : Prop where
  /-- The map is a homomorphism: the values of `j (y + y')` are the products of the values. -/
  eval_add : ∀ (y y' : Y) (c : (AlgebraicClosure v.Completion)ˣ), (j (y + y')).eval c = (j y).eval c * (j y').eval c
  /-- The map is injective. -/
  injective : Function.Injective j
  /-- One element of `G` conjugates `j y` to `y` for all `y`. -/
  exists_conj : ∃ g : Points G (AlgebraicClosure v.Completion), ∀ (y : Y) (c : (AlgebraicClosure v.Completion)ˣ),
    IsTorusCocharacterValue D i y c (g * (j y).eval c * g⁻¹)
  /-- The image consists of the cocharacters with values in `Z(ψ)`. -/
  forall_mem_levi_iff : ∀ l : GeometricCocharacter G v,
    (∀ c, Cocharacter.pointsHom (AlgebraicClosure v.Completion) l c ∈
      Cocharacter.levi (AlgebraicClosure v.Completion) ψ.geometric) ↔ ∃ y, j y = l
  /-- The subgroup `P(j y)` lies in `P(j y')` if and only if `y'` is nonnegative on all roots on which `y` is. -/
  parabolic_le_iff : ∀ y y' : Y,
    Cocharacter.parabolicDefiningHopfIdeal (j y') ≤ Cocharacter.parabolicDefiningHopfIdeal (j y) ↔
      ∀ a, 0 ≤ D.rootDatum.toLinearMap (D.rootDatum.root a) y → 0 ≤ D.rootDatum.toLinearMap (D.rootDatum.root a) y'
  /-- The cocharacter `ψ` corresponds to a regular element of `Y`, and its positive roots are those of `D`. -/
  exists_eq_geometric : ∃ y₀ : Y, j y₀ = ψ.geometric ∧ ∀ a, D.rootDatum.toLinearMap (D.rootDatum.root a) y₀ ≠ 0 ∧
    (0 ≤ D.rootDatum.toLinearMap (D.rootDatum.root a) y₀ ↔ a ∈ posRoots D.rootDatum D.base)
  /-- A cocharacter `l` of `Z(ψ)` with `P(ψ) ⊆ P(l)` is determined by the dominant element of `Y` in its conjugacy
  class. -/
  eq_of_isConjugateTo : ∀ (l : GeometricCocharacter G v) (y : Y),
    (∀ c, Cocharacter.pointsHom (AlgebraicClosure v.Completion) l c ∈
      Cocharacter.levi (AlgebraicClosure v.Completion) ψ.geometric) →
    Cocharacter.parabolicDefiningHopfIdeal l ≤ Cocharacter.parabolicDefiningHopfIdeal ψ.geometric →
    IsDominantCoweight D y → l.IsConjugateTo D i y → j y = l

variable {D i} in
/-- The subgroup `P(ψ)` lies in `P(j y)` if and only if `y` is dominant. -/
theorem IsCentralizerParametrization.parabolic_le_geometric_iff {ψ : LocalCocharacter G v}
    {j : Y → GeometricCocharacter G v} (hj : IsCentralizerParametrization D i ψ j) (y : Y) :
    Cocharacter.parabolicDefiningHopfIdeal (j y) ≤ Cocharacter.parabolicDefiningHopfIdeal ψ.geometric ↔
      IsDominantCoweight D y := by
  have := D.finite_index
  obtain ⟨y₀, hy₀, h₀⟩ := hj.exists_eq_geometric
  rw [← hy₀, hj.parabolic_le_iff]
  refine ⟨fun h a ha ↦ h a ((h₀ a).2.mpr (support_subset_posRoots _ _ ha)), fun h a ha ↦ ?_⟩
  exact RootPairing.map_nonneg_of_mem_posRootCone (D.rootDatum.toLinearMap.flip y).toAddMonoidHom h
    (root_mem_posRootCone_of_mem_posRoots _ _ ((h₀ a).2.mp ha))

/-- **The cocharacters of `Z(ψ)` over the algebraic closure.** Let `ψ` be a cocharacter of `G` over `F_v` such that
`P(ψ)` is a Borel subgroup and `Z(ψ)` is a maximal torus over the algebraic closure. Then the cocharacter lattice of the
absolute root datum parametrizes the cocharacters of `Z(ψ)`. -/
theorem exists_isCentralizerParametrization {ψ : LocalCocharacter G v}
    (hB : (Cocharacter.parabolicDefiningHopfIdeal ψ).IsBorelOver v.Completion (localGroup G v).obj)
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure v.Completion)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure v.Completion) (Cocharacter.leviDefiningHopfIdeal ψ))) :
    ∃ j, IsCentralizerParametrization D i ψ j := by
  have := D.finite_index
  obtain ⟨r, T, e, hroots, hpoints⟩ := exists_splitMaximalTorus_baseChange_baseChange D (K := v.Completion) i
  have he (x : Multiplicative X) (φ : Multiplicative X →* Multiplicative ℤ) :
      DiagonalizableGroup.pairing (e x) (φ.comp e.symm.toMonoidHom) = DiagonalizableGroup.pairing x φ := by
    simp [DiagonalizableGroup.pairing_def]
  -- the sum of the positive coroots is a regular cocharacter of the torus
  have hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α
      ((D.rootDatum.twoWeylCocharacter D.base).comp e.symm.toMonoidHom) ≠ 0 := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hroots α).mp hα
    rw [he]
    exact D.rootDatum.pairing_ofAdd_root_twoWeylCocharacter_ne_zero D.base a
  have hB' := hB.geometricFiber (AlgebraicClosure v.Completion)
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hB'
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at hT
  have hH := D.reductive.baseChange (K := v.Completion) |>.baseChange (K := AlgebraicClosure v.Completion)
  obtain ⟨g₀, ψ', hψ', hsign, hZ, huniq⟩ := exists_forall_conjCocharacter_eq T (ψ := ψ.geometric) hH hρ hB' hT
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  -- the cocharacter `q y` of `T` for an element `y` of `Y`
  let q : Y → (Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ) := fun y ↦
    (D.rootDatum.coweightCocharacter y).comp e.symm.toMonoidHom
  have hq : Function.Bijective q := by
    refine ⟨fun y y' h ↦ D.rootDatum.coweightCocharacter_bijective.1
      ((MonoidHom.cancel_right e.symm.surjective).mp h), fun z ↦ ?_⟩
    obtain ⟨y, hy⟩ := D.rootDatum.coweightCocharacter_bijective.2 (z.comp e.toMonoidHom)
    exact ⟨y, MonoidHom.ext fun χ ↦ by simp [q, hy]⟩
  have hpair (y : Y) (a : ι) : DiagonalizableGroup.pairing (e (Multiplicative.ofAdd (D.rootDatum.root a))) (q y) =
      D.rootDatum.toLinearMap (D.rootDatum.root a) y := by
    rw [he, RootPairing.pairing_ofAdd_coweightCocharacter]
  have hroot (a : ι) : e (Multiplicative.ofAdd (D.rootDatum.root a)) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := (hroots _).mpr ⟨a, rfl⟩
  have hpos (a : ι) : 0 < DiagonalizableGroup.pairing (e (Multiplicative.ofAdd (D.rootDatum.root a)))
      ((D.rootDatum.twoWeylCocharacter D.base).comp e.symm.toMonoidHom) ↔ a ∈ posRoots D.rootDatum D.base := by
    rw [he, RootPairing.pairing_ofAdd_root_twoWeylCocharacter_pos_iff]
  -- the map `j`
  let j : Y → GeometricCocharacter G v := fun y ↦ (T.coordinateMap.hom.cocharacter (q y)).conjCocharacter g₀
  have hj (y : Y) (c : (AlgebraicClosure v.Completion)ˣ) : geometricPointsEquiv G v ((j y).eval c) =
      g₀ * Cocharacter.pointsHom _ (T.coordinateMap.hom.cocharacter (q y)) c * g₀⁻¹ := by
    rw [GeometricCocharacter.geometricPointsEquiv_eval, BialgHom.pointsHom_self_conjCocharacter]
  refine ⟨j, ⟨fun y y' c ↦ ?_, fun y y' h ↦ ?_, ⟨((geometricPointsEquiv G v).symm g₀)⁻¹, fun y c ↦ ?_⟩, fun l ↦ ?_,
    fun y y' ↦ ?_, ?_, fun l y hl hle hy ⟨g, hg⟩ ↦ ?_⟩⟩
  · refine (geometricPointsEquiv G v).injective ?_
    have h : q (y + y') = q y * q y' := by
      simp only [q, RootPairing.coweightCocharacter_add, MonoidHom.mul_comp]
    rw [map_mul, hj, hj, hj, h, BialgHom.pointsHom_cocharacter_mul]
    group
  · have h' := congrArg (fun l ↦ BialgHom.conjCocharacter l g₀⁻¹) h
    simp only [j, BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel, BialgHom.conjCocharacter_one] at h'
    exact hq.1 (BialgHom.cocharacter_injective T.surjective h')
  · -- the point of the torus of `D` with the values `c ^ ⟨χ, y⟩`
    obtain ⟨t, ht⟩ := exists_forall_torusCharacterValue_eq D i
      ((zpowersHom (AlgebraicClosure v.Completion)ˣ c).comp (D.rootDatum.coweightCocharacter y))
    have ht' (χ : X) : torusCharacterValue D i χ t =
        ((c ^ D.rootDatum.toLinearMap χ y : (AlgebraicClosure v.Completion)ˣ) : AlgebraicClosure v.Completion) := by
      rw [ht, MonoidHom.comp_apply, RootPairing.coweightCocharacter_apply, zpowersHom_apply, toAdd_ofAdd, toAdd_ofAdd]
    refine ⟨t, (geometricPointsEquiv G v).injective ?_, ht'⟩
    refine (hpoints (D.rootDatum.coweightCocharacter y) c t fun χ ↦ ?_).trans ?_
    · rw [RootPairing.pairing_ofAdd_coweightCocharacter]
      exact ht' χ
    · rw [inv_inv, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hj]
      group
      rfl
  · refine (hZ l).trans ⟨?_, fun ⟨y, hy⟩ ↦ ⟨q y, hy⟩⟩
    rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hq.2 z
    exact ⟨y, rfl⟩
  · rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter,
      HopfIdeal.conjugate_le_conjugate_iff, BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff]
    refine ⟨fun h a ↦ ?_, fun h α hα ↦ ?_⟩
    · rw [← hpair, ← hpair]
      exact h _ (hroot a)
    · obtain ⟨a, rfl⟩ := (hroots α).mp hα
      rw [hpair, hpair]
      exact h a
  · obtain ⟨y₀, rfl⟩ := hq.2 ψ'
    refine ⟨y₀, hψ', fun a ↦ ?_⟩
    rw [← hpair, ← hpos]
    exact hsign _ (hroot a)
  · refine huniq l (q y) (geometricPointsEquiv G v g) hl hle (fun α hα h ↦ ?_) ?_
    · -- a dominant coweight has nonnegative pairings with the positive roots
      obtain ⟨a, rfl⟩ := (hroots α).mp hα
      rw [hpair]
      exact RootPairing.map_nonneg_of_mem_posRootCone (D.rootDatum.toLinearMap.flip y).toAddMonoidHom hy
        (root_mem_posRootCone_of_mem_posRoots _ _ ((hpos a).mp h))
    · -- the conjugate of `l` and the cocharacter `y` have the same values
      refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := AlgebraicClosure v.Completion)
        (FaithfulSMul.algebraMap_injective _ _) (Set.infinite_univ.mono fun c _ ↦ ?_)
      obtain ⟨t, ht, htχ⟩ := hg c
      have h := hpoints (D.rootDatum.coweightCocharacter y) c t fun χ ↦ by
        rw [RootPairing.pairing_ofAdd_coweightCocharacter]
        exact htχ χ
      rw [ht] at h
      rw [Set.mem_ofPred_eq, BialgHom.pointsHom_self_conjCocharacter,
        ← GeometricCocharacter.geometricPointsEquiv_eval, ← map_mul, ← map_inv, ← map_mul]
      exact h

end Functoriality
