/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.SphericalCharacter
public import Functoriality.Dual.Hom
public import Functoriality.GoodPlaces
public import Functoriality.Local.SatakeClass
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import Functoriality.Automorphic.LocalComponent
import Functoriality.Local.Hyperspecial

/-!
# Pullback of spherical Hecke algebras along an L-homomorphism (Theorem 3.1)

This file states Theorem 3.1 of Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv:2612.0205v1 (page 8), specialized to global function fields.

The theorem has three parts:

1. **Almost all places are good.** For an admissible L-homomorphism `r : ^LG → ^LH` and an
   automorphic representation `π` of `G(𝔸)`, the complement of `goodPlaces r π` is finite. This is
   already proved as `Functoriality.finite_compl_goodPlaces` in `Functoriality.GoodPlaces`.
2. **Action on Frobenius cosets.** An admissible L-homomorphism `r : ^LG → ^LH` maps each Frobenius
   coset `Ĝ(ℂ) ⋊ Φ` to `Ĥ(ℂ) ⋊ Φ` (`r.right_apply`), sends `Ĝ(ℂ)`-conjugate elements to
   `Ĥ(ℂ)`-conjugate elements (`LHom.exists_conj` in `Functoriality.Dual.Hom`), and preserves
   semisimple elements and semisimple parts (`LHom.isSemisimple_map`, `LHom.isSemisimplePart_map`).
3. **Pullback of spherical Hecke algebras with the twisted branching formula.** At a place `v` where
   `G`, `H`, and `r` are unramified, with hyperspecial subgroups `K_G ⊆ G(F_v)` and `K_H ⊆ H(F_v)`
   and a geometric Frobenius `Φ`, there is a unique unital `ℂ`-algebra homomorphism
   `φ : ℋ(H(F_v), K_H) →ₐ[ℂ] ℋ(G(F_v), K_G)` that:
   * matches Satake parameters with pulled-back spherical characters
     (`LHom.exists_heckePullback`, and globally `LHom.isSatakeParameterAt_map_iff_hasSphericalCharacterAt`);
   * is given on the Satake basis indexed by `Φ`-fixed dominant weights of `Ĥ` by an explicit finite
     sum of twisted traces on multiplicity spaces `Hom_{Ĝ}(V_λ, r^* W_μ)`.

## Design choices

* **Semisimple parts.** In `Gd.LGroup k = Ĝ(ℂ) ⋊ W_F`, a Jordan decomposition takes the form
  `x = s * inl u` with `s` semisimple (`Langlands.LGroup.IsSemisimple`), `u ∈ Ĝ(ℂ)` unipotent
  (`IsUnipotentPoint`), and `Commute s (inl u)`. This is `DualGroup.IsSemisimplePart`.
* **Highest-weight representations and canonical Frobenius intertwiners.** An irreducible algebraic
  representation of `Ĝ` of highest weight `λ ∈ Y` is modeled as a finite-dimensional simple
  `Gd.coord`-comodule `V` with a nonzero `T̂`-weight vector `v₀` of weight `λ` whose line is stable
  under the pinned Borel subgroup `B̂ = Gd.pinning.borel`. When `λ` is fixed by `Φ`, the canonical
  `Φ`-intertwiner is a linear automorphism `I : V ≃ₗ[ℂ] V` intertwining the `Ĝ(ℂ)`-action with its
  `Φ`-twist and fixing `v₀` (`DualGroup.HighestWeightRep`).
* **Multiplicity spaces and twisted traces.** Using `Comodule.basePointsRepresentation`, the
  multiplicity space of `V_λ` in the restriction of `W_μ` along `r` is the finite-dimensional space
  of `Ĝ(ℂ)`-intertwining maps `LHom.MultiplicitySpace r RG RH`. The twisted operator
  `ψ ↦ (a ∘ I_μ) ∘ ψ ∘ I_λ⁻¹` (where `r(1, Φ) = (a, Φ)`) is an endomorphism of this multiplicity
  space (`LHom.multiplicityTwistedOp`), and its trace is `LHom.multiplicityTwistedTrace`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv SemidirectProduct Representation TauCeti.HopfAlgebra
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {Gd : DualGroup D} {Hd : DualGroup D'}

/-! ### Part 2: Semisimple parts and Frobenius cosets -/

namespace DualGroup

/-- `s` is the **semisimple part** of `x` in the L-group `Ĝ(ℂ) ⋊ W_F`: `s` is semisimple, and
`x = s * inl u` for a unipotent point `u ∈ Ĝ(ℂ)` commuting with `s`. -/
def IsSemisimplePart (x s : Gd.LGroup k) : Prop :=
  Langlands.LGroup.IsSemisimple s ∧
    ∃ u : Gd.Points, IsUnipotentPoint u ∧ Commute s (inl u) ∧ x = s * inl u

/-- A semisimple element of the L-group is its own semisimple part. -/
theorem IsSemisimplePart.of_isSemisimple {x : Gd.LGroup k} (hx : Langlands.LGroup.IsSemisimple x) :
    IsSemisimplePart x x :=
  ⟨hx, 1, isUnipotentPoint_one, by simp, by simp⟩

/-- The semisimple part of `x` lies in the same `W_F`-coset as `x`. -/
theorem IsSemisimplePart.right_eq {x s : Gd.LGroup k} (h : IsSemisimplePart x s) :
    s.right = x.right := by
  obtain ⟨-, u, -, -, rfl⟩ := h
  simp

/-- Conjugation by `Ĝ(ℂ)` preserves semisimple parts. -/
theorem IsSemisimplePart.conj {x s : Gd.LGroup k} (h : IsSemisimplePart x s) (g : Gd.Points) :
    IsSemisimplePart (inl g * x * (inl g)⁻¹) (inl g * s * (inl g)⁻¹) := by
  obtain ⟨hs, u, hu, hcomm, rfl⟩ := h
  refine ⟨(Langlands.LGroup.isSemisimple_conj_iff s (inl g)).mpr hs, g * u * g⁻¹,
    (isUnipotentPoint_conj_iff u g).mpr hu, ?_, ?_⟩
  · have hgu : (inl (g * u * g⁻¹) : Gd.LGroup k) = inl g * inl u * (inl g)⁻¹ := by
      simp [map_mul, map_inv]
    rw [hgu]
    simp only [Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc s, hcomm.eq, mul_assoc]
  · simp [map_mul, map_inv, mul_assoc]

end DualGroup

namespace LHom

/-- The homomorphism `Ĝ(ℂ) → Ĥ(ℂ)` on complex points of the dual groups induced by an admissible
L-homomorphism `r : ^LG → ^LH`. -/
noncomputable def dualPointsHom (r : LHom k Gd Hd) : Gd.Points →* Hd.Points :=
  BialgHom.mapDomain r.exists_bialgHom.choose

/-- On `Ĝ(ℂ)`, `r` acts via `r.dualPointsHom`. -/
theorem toMonoidHom_inl (r : LHom k Gd Hd) (g : Gd.Points) :
    r.toMonoidHom (inl g) = inl (r.dualPointsHom g) :=
  r.exists_bialgHom.choose_spec g

/-- The cocycle identity for an L-homomorphism: `f(w • g) = a(w) · (w • f(g)) · a(w)⁻¹`, where
`f = r.dualPointsHom` and `a(w) = (r(1, w)).left`. -/
theorem dualPointsHom_pointsAction (r : LHom k Gd Hd) (w : WeilGroup k F) (g : Gd.Points) :
    r.dualPointsHom (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ w g) =
      (r.toMonoidHom (inr w)).left *
        CommHopfAlgCat.pointsAction (Hd.weilAction k) ℂ w (r.dualPointsHom g) *
        (r.toMonoidHom (inr w)).left⁻¹ := by
  apply SemidirectProduct.inl_injective (φ := CommHopfAlgCat.pointsAction (Hd.weilAction k) ℂ)
  set a : Hd.Points := (r.toMonoidHom (inr w)).left
  have hright : (r.toMonoidHom (inr w)).right = w := r.right_apply (inr w)
  have hrw : r.toMonoidHom (inr w) = inl a * inr w := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (r.toMonoidHom (inr w)), hright]
  rw [← r.toMonoidHom_inl, SemidirectProduct.inl_aut, map_mul, map_mul, map_inv,
    r.toMonoidHom_inl]
  simp only [hrw, map_mul, map_inv, SemidirectProduct.inl_aut]
  group

/-- **Theorem 3.1 (part 2a): Admissible L-homomorphisms preserve semisimple elements.** -/
theorem isSemisimple_map (r : LHom k Gd Hd) {x : Gd.LGroup k}
    (hx : Langlands.LGroup.IsSemisimple x) :
    Langlands.LGroup.IsSemisimple (r.toMonoidHom x) := by
  sorry

/-- **Theorem 3.1 (part 2b): Admissible L-homomorphisms respect semisimple parts.** Combined with
`r.right_apply` and `LHom.exists_conj`, this shows that `r` induces a well-defined map on
semisimple conjugacy classes in each Frobenius coset `Ĝ(ℂ) ⋊ Φ → Ĥ(ℂ) ⋊ Φ`. -/
theorem isSemisimplePart_map (r : LHom k Gd Hd) {x s : Gd.LGroup k}
    (h : DualGroup.IsSemisimplePart x s) :
    DualGroup.IsSemisimplePart (r.toMonoidHom x) (r.toMonoidHom s) := by
  obtain ⟨hs, u, hu, hcomm, rfl⟩ := h
  refine ⟨r.isSemisimple_map hs, r.dualPointsHom u, hu.mapDomain _, ?_, ?_⟩
  · rw [← r.toMonoidHom_inl]
    exact hcomm.map r.toMonoidHom
  · rw [map_mul, r.toMonoidHom_inl]

end LHom

/-! ### Highest-weight representations, canonical Frobenius intertwiners, and twisted traces -/

/-- A cocharacter `y ∈ Y` (equivalently, a character of the dual torus `T̂`) is **dominant and fixed
by `Φ`** if it is dominant for the base of `D` and fixed by the dual Galois action of `Φ`. -/
def IsFixedDominantCoweight (D : AbsoluteRootData G ι X Y) {v : Place k F}
    (Φ : GeometricFrobenius v) (y : Y) : Prop :=
  IsDominantCoweight D y ∧
    RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F Φ.element) • y = y

namespace DualGroup

/-- An **irreducible algebraic representation of `Ĝ` of `Φ`-fixed highest weight `lam`**, equipped
with its canonical pinned `Φ`-intertwiner `I : V ≃ₗ[ℂ] V` (acting as the identity on the
highest-weight line). -/
structure HighestWeightRep (Gd : DualGroup D) {v : Place k F} (Φ : GeometricFrobenius v)
    (lam : Y) where
  /-- The underlying complex vector space. -/
  V : Type
  /-- The additive commutative group structure on `V`. -/
  [addCommGroup : AddCommGroup V]
  /-- The `ℂ`-vector space structure on `V`. -/
  [module : Module ℂ V]
  /-- The right `Gd.coord`-comodule structure (algebraic action of `Ĝ`). -/
  [comodule : Comodule ℂ Gd.coord V]
  /-- The representation is finite-dimensional. -/
  [finiteDimensional : FiniteDimensional ℂ V]
  /-- The representation is irreducible as an algebraic representation of `Ĝ`. -/
  isSimple : IsSimpleOrder (Subcomodule ℂ Gd.coord V)
  /-- A nonzero highest-weight vector of weight `lam`. -/
  highestWeightVec : V
  /-- The highest-weight vector is nonzero. -/
  highestWeightVec_ne_zero : highestWeightVec ≠ 0
  /-- The dual torus `T̂` acts on `highestWeightVec` by the character `lam`. -/
  torus_apply (τ : Multiplicative Y →* ℂˣ) :
    Comodule.basePointsRepresentation (H := Gd.coord) V (Gd.torusPoint τ) highestWeightVec =
      (τ (Multiplicative.ofAdd lam) : ℂ) • highestWeightVec
  /-- The pinned Borel subgroup `B̂` stabilizes the line spanned by `highestWeightVec`. -/
  borel_stable (b : Gd.Points)
      (hb : b ∈ CommHopfAlgCat.quotientPointsSubgroup Gd.coord Gd.pinning.borel (.of ℂ ℂ)) :
      ∃ c : ℂ, Comodule.basePointsRepresentation (H := Gd.coord) V b highestWeightVec =
        c • highestWeightVec
  /-- The canonical `Φ`-intertwiner `I_λ : V ≃ₗ[ℂ] V`. -/
  frobIntertwiner : V ≃ₗ[ℂ] V
  /-- `I_λ` intertwines the action of `g ∈ Ĝ(ℂ)` with the action of `Φ • g`. -/
  frobIntertwiner_apply (g : Gd.Points) (x : V) :
    frobIntertwiner (Comodule.basePointsRepresentation (H := Gd.coord) V g x) =
      Comodule.basePointsRepresentation (H := Gd.coord) V
        (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ Φ.element g) (frobIntertwiner x)
  /-- `I_λ` acts as the identity on the highest-weight line. -/
  frobIntertwiner_highestWeightVec : frobIntertwiner highestWeightVec = highestWeightVec

attribute [instance] HighestWeightRep.addCommGroup HighestWeightRep.module
  HighestWeightRep.comodule HighestWeightRep.finiteDimensional

/-- The **twisted trace** `tr(g ∘ I_λ | V_λ)` of a point `g ∈ Ĝ(ℂ)` on a highest-weight
representation `R` with canonical `Φ`-intertwiner `I_λ`. -/
noncomputable def HighestWeightRep.twistedTrace {v : Place k F} {Φ : GeometricFrobenius v} {lam : Y}
    (R : HighestWeightRep Gd Φ lam) (g : Gd.Points) : ℂ :=
  LinearMap.trace ℂ R.V
    ((Comodule.basePointsRepresentation (H := Gd.coord) R.V g).comp R.frobIntertwiner.toLinearMap)

/-- The inverse of `I_λ` intertwines `Φ • g` with `g`. -/
theorem HighestWeightRep.frobIntertwiner_symm_apply {v : Place k F} {Φ : GeometricFrobenius v}
    {lam : Y} (R : HighestWeightRep Gd Φ lam) (g : Gd.Points) (x : R.V) :
    R.frobIntertwiner.symm
      (Comodule.basePointsRepresentation (H := Gd.coord) R.V
        (CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ Φ.element g) x) =
      Comodule.basePointsRepresentation (H := Gd.coord) R.V g (R.frobIntertwiner.symm x) := by
  apply R.frobIntertwiner.injective
  rw [R.frobIntertwiner.apply_symm_apply, R.frobIntertwiner_apply,
    R.frobIntertwiner.apply_symm_apply]

end DualGroup

/-! ### Multiplicity spaces and their twisted trace -/

namespace LHom

variable {v : Place k F} {Φ : GeometricFrobenius v} {lam : Y} {mu : Y'}

/-- The **multiplicity space** `Hom_{Ĝ}(V_λ, r^* W_μ)` of `RG` in the restriction of `RH` along
`r : ^LG → ^LH`. -/
abbrev MultiplicitySpace (r : LHom k Gd Hd) (RG : DualGroup.HighestWeightRep Gd Φ lam)
    (RH : DualGroup.HighestWeightRep Hd Φ mu) : Type :=
  Representation.IntertwiningMap
    (Comodule.basePointsRepresentation (R := ℂ) (H := Gd.coord) RG.V)
    ((Comodule.basePointsRepresentation (R := ℂ) (H := Hd.coord) RH.V).comp r.dualPointsHom)

/-- The multiplicity space `Hom_{Ĝ}(V_λ, r^* W_μ)` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_multiplicitySpace (r : LHom k Gd Hd)
    (RG : DualGroup.HighestWeightRep Gd Φ lam) (RH : DualGroup.HighestWeightRep Hd Φ mu) :
    FiniteDimensional ℂ (r.MultiplicitySpace RG RH) :=
  Module.Finite.of_injective
    ({ toFun := fun ψ ↦ ψ.toLinearMap
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : r.MultiplicitySpace RG RH →ₗ[ℂ] (RG.V →ₗ[ℂ] RH.V))
    (fun _ _ h ↦ IntertwiningMap.ext h)

/-- The **twisted Frobenius operator** `ψ ↦ (a ∘ I_μ) ∘ ψ ∘ I_λ⁻¹` on the multiplicity space
`Hom_{Ĝ}(V_λ, r^* W_μ)`, where `r(1, Φ) = (a, Φ)`. -/
noncomputable def multiplicityTwistedOp (r : LHom k Gd Hd)
    (RG : DualGroup.HighestWeightRep Gd Φ lam) (RH : DualGroup.HighestWeightRep Hd Φ mu) :
    r.MultiplicitySpace RG RH →ₗ[ℂ] r.MultiplicitySpace RG RH where
  toFun ψ :=
    { toLinearMap :=
        (Comodule.basePointsRepresentation (H := Hd.coord) RH.V
          (r.toMonoidHom (inr Φ.element)).left).comp
          (RH.frobIntertwiner.toLinearMap.comp
            (ψ.toLinearMap.comp RG.frobIntertwiner.symm.toLinearMap))
      isIntertwining' g := by
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply]
        set a := (r.toMonoidHom (inr Φ.element)).left
        set θG := CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ Φ.element
        set θH := CommHopfAlgCat.pointsAction (Hd.weilAction k) ℂ Φ.element
        have hg : g = θG (θG⁻¹ g) := by simp [θG]
        have hstep1 : RG.frobIntertwiner.symm
            (Comodule.basePointsRepresentation (H := Gd.coord) RG.V g x) =
              Comodule.basePointsRepresentation (H := Gd.coord) RG.V (θG⁻¹ g)
                (RG.frobIntertwiner.symm x) := by
          conv_lhs => rw [hg]
          exact RG.frobIntertwiner_symm_apply (θG⁻¹ g) x
        have hstep2 : ψ.toLinearMap (Comodule.basePointsRepresentation (H := Gd.coord) RG.V (θG⁻¹ g)
            (RG.frobIntertwiner.symm x)) =
              Comodule.basePointsRepresentation (H := Hd.coord) RH.V (r.dualPointsHom (θG⁻¹ g))
                (ψ.toLinearMap (RG.frobIntertwiner.symm x)) :=
          LinearMap.congr_fun (ψ.isIntertwining' (θG⁻¹ g)) (RG.frobIntertwiner.symm x)
        have hcoc : a * θH (r.dualPointsHom (θG⁻¹ g)) = r.dualPointsHom g * a := by
          have h := r.dualPointsHom_pointsAction Φ.element (θG⁻¹ g)
          change r.dualPointsHom (θG (θG⁻¹ g)) = a * θH (r.dualPointsHom (θG⁻¹ g)) * a⁻¹ at h
          rw [← hg] at h
          calc a * θH (r.dualPointsHom (θG⁻¹ g))
              = (a * θH (r.dualPointsHom (θG⁻¹ g)) * a⁻¹) * a := by group
            _ = r.dualPointsHom g * a := by rw [← h]
        rw [hstep1, hstep2, RH.frobIntertwiner_apply]
        change (Comodule.basePointsRepresentation (H := Hd.coord) RH.V a *
            Comodule.basePointsRepresentation (H := Hd.coord) RH.V (θH (r.dualPointsHom (θG⁻¹ g))))
            (RH.frobIntertwiner (ψ.toLinearMap (RG.frobIntertwiner.symm x))) =
          (Comodule.basePointsRepresentation (H := Hd.coord) RH.V (r.dualPointsHom g) *
            Comodule.basePointsRepresentation (H := Hd.coord) RH.V a)
            (RH.frobIntertwiner (ψ.toLinearMap (RG.frobIntertwiner.symm x)))
        rw [← map_mul, ← map_mul, hcoc] }
  map_add' ψ₁ ψ₂ := IntertwiningMap.ext (LinearMap.ext fun x ↦ by
    simp [LinearMap.comp_apply])
  map_smul' c ψ := IntertwiningMap.ext (LinearMap.ext fun x ↦ by
    simp [LinearMap.comp_apply, RingHom.id_apply])

/-- The **twisted trace on the multiplicity space** `tr(T_{μ, λ} | Hom_{Ĝ}(V_λ, r^* W_μ))`, which
is the coefficient of `e_λ^G` in the pullback of `e_μ^H` along `r`. -/
noncomputable def multiplicityTwistedTrace (r : LHom k Gd Hd)
    (RG : DualGroup.HighestWeightRep Gd Φ lam) (RH : DualGroup.HighestWeightRep Hd Φ mu) : ℂ :=
  LinearMap.trace ℂ (r.MultiplicitySpace RG RH) (r.multiplicityTwistedOp RG RH)

/-! ### Part 3: Pullback of spherical Hecke algebras and twisted branching formula -/

/-- **Theorem 3.1 (part 3): Pullback of spherical Hecke algebras with the twisted branching
formula.**

Let `r : ^LG → ^LH` be an admissible L-homomorphism over `W_F`, and let `v` be a place at which
`G`, `H`, and `r` are unramified. For hyperspecial subgroups `K_G ⊆ G(F_v)` and `K_H ⊆ H(F_v)` and
a geometric Frobenius `Φ` at `v`:

1. There exists a unique unital `ℂ`-algebra homomorphism
   `φ : ℋ(H(F_v), K_H) →ₐ[ℂ] ℋ(G(F_v), K_G)` such that, whenever `σ` is an irreducible smooth
   representation of `G(F_v)` with `K_G`-spherical character `χ` and Satake parameter `x`, an
   irreducible smooth representation `σ'` of `H(F_v)` with a nonzero `K_H`-fixed vector has Satake
   parameter `r(x)` if and only if its `K_H`-spherical character is `χ ∘ φ`.
2. There exist `ℂ`-bases `{eG λ}` of `ℋ(G(F_v), K_G)` and `{eH μ}` of `ℋ(H(F_v), K_H)`, indexed by
   the `Φ`-fixed dominant coweights of `G` and `H` and represented by the twisted traces of
   highest-weight representations `RG λ` and `RH μ`, such that for every `μ` only finitely many
   multiplicity spaces are nonzero and
   `φ (eH μ) = ∑ᶠ λ, r.multiplicityTwistedTrace (RG λ) (RH μ) • eG λ`.

*Reference.* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1,
Theorem 3.1 (page 8). -/
theorem exists_heckePullback (r : LHom k Gd Hd) {v : Place k F}
    (hG : IsUnramifiedAt D v) (hH : IsUnramifiedAt D' v)
    (hr : ∀ w, IsInertiaElement v w → r.toMonoidHom (inr w) = inr w)
    {KG : Subgroup (Points G v.Completion)} (hKG : IsHyperspecial G v KG)
    {KH : Subgroup (Points H v.Completion)} (hKH : IsHyperspecial H v KH)
    (Φ : GeometricFrobenius v) :
    ∃! φ : KH.HeckeFunctionAlgebra ℂ →ₐ[ℂ] KG.HeckeFunctionAlgebra ℂ,
      (∀ {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
        (σ : Representation ℂ (Points G v.Completion) W)
        (σ' : Representation ℂ (Points H v.Completion) W'),
        σ.IsIrreducible → σ.IsSmooth → σ'.IsIrreducible → σ'.IsSmooth →
        (∃ w' ≠ 0, ∀ h ∈ KH, σ' h w' = w') →
        ∀ (χ : KG.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) (x : Gd.LGroup k),
          σ.HasSphericalCharacter KG χ → IsSatakeParameter Gd Φ σ x →
          (IsSatakeParameter Hd Φ σ' (r.toMonoidHom x) ↔
            σ'.HasSphericalCharacter KH (χ.comp φ))) ∧
      ∃ (RG : ∀ lam : {y : Y // IsFixedDominantCoweight D Φ y},
          DualGroup.HighestWeightRep Gd Φ lam.1)
        (RH : ∀ mu : {y : Y' // IsFixedDominantCoweight D' Φ y},
          DualGroup.HighestWeightRep Hd Φ mu.1)
        (eG : Module.Basis {y : Y // IsFixedDominantCoweight D Φ y} ℂ
          (KG.HeckeFunctionAlgebra ℂ))
        (eH : Module.Basis {y : Y' // IsFixedDominantCoweight D' Φ y} ℂ
          (KH.HeckeFunctionAlgebra ℂ)),
        (∀ lam {W : Type} [AddCommGroup W] [Module ℂ W]
          (σ : Representation ℂ (Points G v.Completion) W)
          (χ : KG.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) (g : Gd.Points),
          σ.IsIrreducible → σ.IsSmooth → σ.HasSphericalCharacter KG χ →
          IsSatakeParameter Gd Φ σ (inl g * inr Φ.element) →
          χ (eG lam) = (RG lam).twistedTrace g) ∧
        (∀ mu {W' : Type} [AddCommGroup W'] [Module ℂ W']
          (σ' : Representation ℂ (Points H v.Completion) W')
          (χ' : KH.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) (h : Hd.Points),
          σ'.IsIrreducible → σ'.IsSmooth → σ'.HasSphericalCharacter KH χ' →
          IsSatakeParameter Hd Φ σ' (inl h * inr Φ.element) →
          χ' (eH mu) = (RH mu).twistedTrace h) ∧
        (∀ mu, {lam | Nontrivial (r.MultiplicitySpace (RG lam) (RH mu))}.Finite) ∧
        ∀ mu, φ (eH mu) =
          ∑ᶠ lam, r.multiplicityTwistedTrace (RG lam) (RH mu) • eG lam := by
  sorry

/-! ### Global compatibility and sanity checks -/

/-- **Global compatibility with spherical characters.** If `φ` satisfies the local Satake
compatibility of `LHom.exists_heckePullback` at `v`, then for irreducible admissible representations
`π` of `G(𝔸)` and `π'` of `H(𝔸)` (with `π'` having a nonzero `K_H`-fixed vector at `v`), `π'` has
the transferred Satake parameter `r(x)` at `v` if and only if its spherical character at `v` for
`K_H` is `χ ∘ φ`. -/
theorem isSatakeParameterAt_map_iff_hasSphericalCharacterAt (r : LHom k Gd Hd) {v : Place k F}
    {KG : Subgroup (Points G v.Completion)} {KH : Subgroup (Points H v.Completion)}
    (hKH : IsHyperspecial H v KH) {Φ : GeometricFrobenius v}
    {φ : KH.HeckeFunctionAlgebra ℂ →ₐ[ℂ] KG.HeckeFunctionAlgebra ℂ}
    (hφ : ∀ {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
      (σ : Representation ℂ (Points G v.Completion) W)
      (σ' : Representation ℂ (Points H v.Completion) W'),
      σ.IsIrreducible → σ.IsSmooth → σ'.IsIrreducible → σ'.IsSmooth →
      (∃ w' ≠ 0, ∀ h ∈ KH, σ' h w' = w') →
      ∀ (χ : KG.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) (x : Gd.LGroup k),
        σ.HasSphericalCharacter KG χ → IsSatakeParameter Gd Φ σ x →
        (IsSatakeParameter Hd Φ σ' (r.toMonoidHom x) ↔
          σ'.HasSphericalCharacter KH (χ.comp φ)))
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ (Points G (Adele k F)) V}
    {π' : Representation ℂ (Points H (Adele k F)) V'}
    (hπ : π.IsIrreducible) (ha : π.IsAdmissible)
    (hπ' : π'.IsIrreducible) (ha' : π'.IsAdmissible)
    (hfix' : ∃ w' ≠ 0, ∀ h ∈ KH, π' (Points.ofLocal H v h) w' = w')
    {χ : KG.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ} {x : Gd.LGroup k}
    (hχ : HasSphericalCharacterAt π v KG χ) (hx : IsSatakeParameterAt Gd π Φ x) :
    IsSatakeParameterAt Hd π' Φ (r.toMonoidHom x) ↔ HasSphericalCharacterAt π' v KH (χ.comp φ) := by
  obtain ⟨W, _, _, σ, hσ, hxσ⟩ := hx
  have hχσ : σ.HasSphericalCharacter KG χ := hχ.hasSphericalCharacter hπ ha hσ
  obtain ⟨W', _, _, σ', hσ'⟩ := exists_isLocalComponent hπ' ha' v
  have hfixσ' : ∃ w' ≠ 0, ∀ h ∈ KH, σ' h w' = w' :=
    hσ'.exists_ne_zero_forall_apply_eq hπ' ha'.toIsSmooth hKH.isCompact hfix'
  have hloc := hφ σ σ' hσ.irreducible hσ.smooth hσ'.irreducible hσ'.smooth hfixσ' χ x hχσ hxσ
  refine ⟨fun ⟨_, _, _, σ₁, hσ₁, hsat₁⟩ ↦ ?_, fun hχ' ↦ ?_⟩
  · obtain ⟨e⟩ := IsLocalComponent.nonempty_equiv hπ' ha' hσ₁ hσ'
    have hsat' : IsSatakeParameter Hd Φ σ' (r.toMonoidHom x) := by
      obtain ⟨hfix₁, B, χ₁, τ, hB, hχ₁, ⟨S, f, hf⟩, hconj, hdom⟩ := hsat₁
      refine ⟨⟨KH, hKH, hfixσ'⟩, B, χ₁, τ, hB, hχ₁,
        ⟨S, e.toIntertwiningMap.comp f, e.surjective.comp hf⟩, hconj, hdom⟩
    exact ⟨W', _, _, σ', hσ', hloc.mp hsat'⟩
  · exact ⟨W', _, _, σ', hσ', hloc.mpr (hχ'.hasSphericalCharacter hπ' ha' hσ')⟩

/-- Sanity check: for the identity L-homomorphism `LHom.id Gd` and any highest-weight representation
`R`, the twisted operator on `Hom_{Ĝ}(R, R)` fixes the identity endomorphism. -/
example {v : Place k F} {Φ : GeometricFrobenius v} {lam : Y}
    (R : DualGroup.HighestWeightRep Gd Φ lam) :
    let idHom : (LHom.id Gd).MultiplicitySpace R R :=
      { toLinearMap := LinearMap.id
        isIntertwining' g := by
          ext x
          have h : (LHom.id Gd).dualPointsHom g = g :=
            SemidirectProduct.inl_injective
              (φ := CommHopfAlgCat.pointsAction (Gd.weilAction k) ℂ)
              ((LHom.id Gd).toMonoidHom_inl g).symm
          simp [h] }
    (LHom.id Gd).multiplicityTwistedOp R R idHom = idHom := by
  intro idHom
  apply IntertwiningMap.ext
  ext x
  change Comodule.basePointsRepresentation (H := Gd.coord) R.V ((LHom.id Gd).toMonoidHom (inr Φ.element)).left
    (R.frobIntertwiner (R.frobIntertwiner.symm x)) = x
  simp [LHom.id]

end LHom

end Functoriality
