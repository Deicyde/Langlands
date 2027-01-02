/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import Functoriality.Dual.Parameter.Purity
public import Functoriality.Examples.GeneralLinearGlobal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
import Functoriality.Automorphic.SatakeParameter
import Functoriality.Examples.GeneralLinearHyperspecial
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.NumberTheory.WeilNumber.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# L. Lafforgue's global Langlands correspondence for `GL_r`

This file states L. Lafforgue's global Langlands correspondence for `GL_r` over a global function field
`F` with finite field of constants `k` (L. Lafforgue, *Chtoucas de Drinfeld et correspondance de
Langlands*, Invent. Math. 147 (2002), Theorems VI.9 and VI.10), together with the auxiliary
definitions needed to express it in the language of this repository.

## Main definitions

* `Functoriality.IsTempered`: a smooth complex representation `σ` of a topological group `G` is
  *tempered* if the centre of `G` acts through a unitary character and every smooth matrix
  coefficient `g ↦ l (σ g w)` (whose modulus descends to `G ⧸ Z(G)`) lies in `L^{2 + ε}(G ⧸ Z(G))`
  for every `ε > 0` with respect to every Haar measure on `G ⧸ Z(G)`. This is the standard
  definition of Harish-Chandra, Silberger, and Waldspurger; it applies uniformly to all local
  components `σ` of an automorphic representation of `GL_r(𝔸)`, at both unramified and ramified
  places, and reduces for commutative groups (such as `GL_1(F_v) = F_vˣ`) to smoothness with a
  unitary central character (`isTempered_of_commGroup`).
* `Functoriality.LafforgueMatches`: with respect to a fixed field isomorphism `ι : ℚ̄_ℓ ≃+* ℂ`, a
  representation `π` of `GL_r(𝔸)` and a continuous representation `σ : Gal(F̄/F) → GL_r(ℚ̄_ℓ)` match
  if they are unramified at the same places and, at every unramified place `v` and every geometric
  Frobenius `Φ` at `v`, the characteristic polynomial of `ι(σ(Φ))` agrees with a Satake parameter
  `diag(x₁, …, xᵣ) ⋊ Φ` of `π`.

## Main statements

* `Functoriality.lafforgue_automorphic_to_galois` and `Functoriality.lafforgue_galois_to_automorphic`:
  **Theorem VI.9(i)** of L. Lafforgue (2002), giving a bijection (up to isomorphism) between cuspidal
  automorphic representations of `GL_r(𝔸)` with central character of finite order and irreducible
  continuous `ℓ`-adic representations of `Gal(F̄/F)` of dimension `r`, unramified outside a finite
  set of places, with determinant of finite order, matching Satake parameters and Frobenius
  eigenvalues at every unramified place.
* `Functoriality.lafforgue_purity`: **Theorem VI.10(i)** (purity part), discharging the hypothesis
  `LafforguePurity k F ℓ` of `Functoriality.Dual.Parameter.Purity`.
* `Functoriality.lafforgue_isTempered_localComponent`: **Theorem VI.10(i)** (temperedness part at all
  places, including ramified places, as needed by Theorems 4.11, 5.6 and 7.1 of the paper).
* `Functoriality.lafforgue_satake_isPureUnit` and `Functoriality.lafforgue_satake_norm_eq_one`: the
  Ramanujan–Petersson bound at unramified places, proved from `lafforgue_automorphic_to_galois` and
  `lafforgue_purity`.

## Design notes

* Galois representations are taken on `Field.absoluteGaloisGroup F` with the condition of being
  unramified outside a finite set `S` of places (`∀ v ∉ S, ∀ w, IsInertiaElement v w → σ w = 1`).
  By `WeilGroup.ker_restrictOutside` and `isQuotientMap_galoisRestrictOutside`, these are precisely
  the representations that factor through `GaloisGroupOutside S` for some finite `S`, without
  counting the same representation multiple times as `S` varies.
* At unramified places, matching is stated via characteristic polynomials (`charpoly = ∏ i, (X - xᵢ)`)
  rather than requiring `σ(Φ)` to be diagonalizable, matching Lafforgue's formulation on eigenvalues
  with multiplicities.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  1–241, Theorems VI.9, VI.10, and VII.6.
* J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
  J. Inst. Math. Jussieu 2 (2003), 235–333, §III.2.
-/

@[expose] public section

open MeasureTheory Representation TauCeti
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Tempered representations -/

section Tempered

variable {G W W' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- A smooth complex representation `σ` of a topological group `G` is **tempered** if the centre of
`G` acts through a unitary character and every smooth matrix coefficient `g ↦ l (σ g w)` (whose
modulus descends to `G ⧸ Z(G)`) lies in `L^{2 + ε}(G ⧸ Z(G))` for every `ε > 0` with respect to
every Haar measure on `G ⧸ Z(G)`. -/
structure IsTempered (σ : Representation ℂ G W) : Prop where
  /-- A tempered representation is smooth. -/
  smooth : σ.IsSmooth
  /-- The centre acts through a unitary character. -/
  exists_unitary_centralCharacter :
    ∃ ω : Subgroup.center G →* ℂˣ, (∀ z, ‖(ω z : ℂ)‖ = 1) ∧
      ∀ (z : Subgroup.center G) (w : W), σ z w = (ω z : ℂ) • w
  /-- Every smooth matrix coefficient has modulus in `L^{2 + ε}(G ⧸ Z(G))` for all `ε > 0`. -/
  memLp_matrixCoefficient :
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel (G ⧸ Subgroup.center G)
    ∀ (μ : Measure (G ⧸ Subgroup.center G)), μ.IsHaarMeasure →
      ∀ l ∈ σ.dual.smoothVectors, ∀ w : W, ∀ ε : ℝ, 0 < ε →
        ∃ f : G ⧸ Subgroup.center G → ℝ,
          (∀ g : G, f (QuotientGroup.mk g) = ‖σ.matrixCoefficient l w g‖) ∧
          MemLp f (ENNReal.ofReal (2 + ε)) μ

/-- Temperedness is invariant under isomorphism of representations. -/
theorem IsTempered.of_equiv {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}
    (hσ : IsTempered σ) (e : σ.Equiv σ') : IsTempered σ' where
  smooth := by
    have := hσ.smooth
    have he (g : G) (v : W) : e (σ g v) = σ' g (e v) := e.toIntertwiningMap.isIntertwining _ _ g v
    refine ⟨fun w' ↦ ?_⟩
    have heq : σ'.stabilizer w' = σ.stabilizer (e.symm w') := by
      ext g
      change σ' g w' = w' ↔ σ g (e.symm w') = e.symm w'
      constructor <;> intro hg
      · apply e.injective
        change e (σ g (e.symm w')) = e (e.symm w')
        rw [he, e.apply_symm_apply]
        exact hg
      · rw [← e.apply_symm_apply w', ← he, hg]
    change IsOpen (σ'.stabilizer w' : Set G)
    rw [heq]
    exact Representation.mem_smoothVectors_iff.1 (IsSmooth.mem_smoothVectors (ρ := σ) (e.symm w'))
  exists_unitary_centralCharacter := by
    obtain ⟨ω, hω, hact⟩ := hσ.exists_unitary_centralCharacter
    have he (g : G) (v : W) : e (σ g v) = σ' g (e v) := e.toIntertwiningMap.isIntertwining _ _ g v
    refine ⟨ω, hω, fun z w' ↦ ?_⟩
    have h := congrArg e (hact z (e.symm w'))
    rw [he, map_smul, e.apply_symm_apply] at h
    exact h
  memLp_matrixCoefficient := by
    let _ : MeasurableSpace (G ⧸ Subgroup.center G) := borel (G ⧸ Subgroup.center G)
    have he (g : G) (v : W) : e (σ g v) = σ' g (e v) := e.toIntertwiningMap.isIntertwining _ _ g v
    intro μ hμ l' hl' w' ε hε
    let l : Module.Dual ℂ W := l'.comp e.toLinearEquiv.toLinearMap
    have hl : l ∈ σ.dual.smoothVectors := by
      have heq : σ.dual.stabilizer l = σ'.dual.stabilizer l' := by
        ext g
        change σ.dual g l = l ↔ σ'.dual g l' = l'
        simp only [LinearMap.ext_iff]
        constructor <;> intro hg
        · intro x
          have hx := hg (e.symm x)
          change l' (e (σ g⁻¹ (e.symm x))) = l' (e (e.symm x)) at hx
          rw [he, e.apply_symm_apply] at hx
          exact hx
        · intro x
          change l' (e (σ g⁻¹ x)) = l' (e x)
          rw [he]
          exact hg (e x)
      rw [Representation.mem_smoothVectors_iff, heq]
      exact Representation.mem_smoothVectors_iff.1 hl'
    obtain ⟨f, hf, hmem⟩ := hσ.memLp_matrixCoefficient μ hμ l hl (e.symm w') ε hε
    refine ⟨f, fun g ↦ (hf g).trans ?_, hmem⟩
    congr 1
    simp only [Representation.matrixCoefficient_apply, l, LinearMap.comp_apply]
    change l' (e (σ g (e.symm w'))) = l' (σ' g w')
    rw [he, e.apply_symm_apply]

/-- A smooth representation of a commutative topological group is tempered if and only if it acts
through a unitary character (in particular, for `GL_1(F_v) = F_vˣ`, a smooth character is tempered
exactly when it is unitary). -/
theorem isTempered_iff_of_commGroup {A W : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ A W) :
    IsTempered σ ↔
      σ.IsSmooth ∧ ∃ ω : Subgroup.center A →* ℂˣ, (∀ z, ‖(ω z : ℂ)‖ = 1) ∧
        ∀ (z : Subgroup.center A) (w : W), σ z w = (ω z : ℂ) • w := by
  refine ⟨fun h ↦ ⟨h.smooth, h.exists_unitary_centralCharacter⟩, fun ⟨hs, ω, hω, hact⟩ ↦
    ⟨hs, ⟨ω, hω, hact⟩, ?_⟩⟩
  let _ : MeasurableSpace (A ⧸ Subgroup.center A) := borel (A ⧸ Subgroup.center A)
  have _ : BorelSpace (A ⧸ Subgroup.center A) := ⟨rfl⟩
  have htop : Subgroup.center A = ⊤ := Subgroup.center_eq_top
  have _ : Subsingleton (A ⧸ Subgroup.center A) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.eq, htop]
    trivial
  intro μ hμ l _ w ε _
  refine ⟨fun _ ↦ ‖l w‖, fun g ↦ ?_, ?_⟩
  · have hg : g ∈ Subgroup.center A := htop ▸ trivial
    have hactg := hact ⟨g, hg⟩ w
    rw [Representation.matrixCoefficient_apply, hactg, map_smul, norm_smul, hω ⟨g, hg⟩, one_mul]
  · have _ : CompactSpace (A ⧸ Subgroup.center A) := Finite.compactSpace
    exact memLp_const ‖l w‖

end Tempered

/-! ### Matching of automorphic and `ℓ`-adic Galois representations -/

section Correspondence

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ}

/-- The automorphic representation `π` of `GL_r(𝔸)` and the continuous `ℓ`-adic Galois
representation `σ : Gal(F̄/F) → GL_r(ℚ̄_ℓ)` **match** (with respect to a fixed field isomorphism
`ι : ℚ̄_ℓ ≃+* ℂ`) if:
* they are unramified at the same places of `F`, and
* at every unramified place `v`, for every geometric Frobenius element `Φ` at `v`, the
  characteristic polynomial of `ι(σ(Φ))` equals `∏ i, (X - xᵢ)` for a Satake parameter
  `diag(x₁, …, xᵣ) ⋊ Φ` of `π`. -/
structure LafforgueMatches (ι : PadicAlgCl ℓ ≃+* ℂ)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V)
    (σ : Field.absoluteGaloisGroup F →ₜ* GL (Fin r) (PadicAlgCl ℓ)) : Prop where
  /-- `π` and `σ` are unramified at the same places. -/
  unramified_iff (v : Place k F) :
    (∃ x ≠ 0, ∀ g ∈ generalLinearIntegralPoints r v, π (Points.ofLocal _ v g) x = x) ↔
      ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1
  /-- At every unramified place, the characteristic polynomial of `ι(σ(Φ))` matches a Satake
  parameter of `π`. -/
  satake_charpoly (v : Place k F)
      (hv : ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1)
      (Φ : GeometricFrobenius v) :
    ∃ x : Fin r → ℂˣ,
      IsSatakeParameterAt (generalLinearDualGroup F r) π Φ (generalLinearParameter x Φ.element) ∧
      ((Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
        (σ (WeilGroup.toGalois k F Φ.element))).val).charpoly =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C (x i : ℂ))

/-- Matching is invariant under isomorphism of both the automorphic and the Galois
representations. -/
theorem LafforgueMatches.of_equiv {ι : PadicAlgCl ℓ ≃+* ℂ}
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V}
    {π' : Representation ℂ (Points (generalLinear F r) (Adele k F)) V'}
    {σ σ' : Field.absoluteGaloisGroup F →ₜ* GL (Fin r) (PadicAlgCl ℓ)}
    (h : LafforgueMatches ι π σ) (eπ : π.Equiv π')
    (eσ : (Representation.ofGL (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))).Equiv
      (Representation.ofGL (σ' : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)))) :
    LafforgueMatches ι π' σ' := by
  have hconj (γ : Field.absoluteGaloisGroup F) :
      eσ.toLinearEquiv.conj (Representation.ofGL
        (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)) γ) =
        Representation.ofGL
          (σ' : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)) γ :=
    eσ.conj_apply_self γ
  have heπ (g : Points (generalLinear F r) (Adele k F)) (v : V) : eπ (π g v) = π' g (eπ v) :=
    eπ.toIntertwiningMap.isIntertwining _ _ g v
  have heπ' (g : Points (generalLinear F r) (Adele k F)) (v : V') :
      eπ.symm (π' g v) = π g (eπ.symm v) :=
    eπ.symm.toIntertwiningMap.isIntertwining _ _ g v
  have hσ_eq_one (γ : Field.absoluteGaloisGroup F) : σ γ = 1 ↔ σ' γ = 1 := by
    constructor <;> intro hγ
    · have h1 : Representation.ofGL
          (σ' : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)) γ = 1 := by
        rw [← hconj γ, Representation.ofGL_apply]
        change eσ.toLinearEquiv.conj (σ γ).val.mulVecLin = 1
        rw [hγ, Units.val_one, Matrix.mulVecLin_one]
        refine LinearMap.ext fun v ↦ ?_
        simpa [LinearEquiv.conj_apply] using eσ.right_inv v
      ext i j
      have := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
      simpa [Representation.ofGL_apply, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply,
        eq_comm] using this
    · have h1 : Representation.ofGL
          (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)) γ = 1 := by
        apply eσ.toLinearEquiv.conj.injective
        rw [hconj γ, Representation.ofGL_apply]
        change (σ' γ).val.mulVecLin = eσ.toLinearEquiv.conj 1
        rw [hγ, Units.val_one, Matrix.mulVecLin_one]
        refine LinearMap.ext fun v ↦ ?_
        simpa [LinearEquiv.conj_apply] using (eσ.right_inv v).symm
      ext i j
      have := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
      simpa [Representation.ofGL_apply, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply,
        eq_comm] using this
  refine ⟨fun v ↦ ?_, fun v hv Φ ↦ ?_⟩
  · have hfix : (∃ x ≠ 0, ∀ g ∈ generalLinearIntegralPoints r v, π (Points.ofLocal _ v g) x = x) ↔
        ∃ x ≠ 0, ∀ g ∈ generalLinearIntegralPoints r v, π' (Points.ofLocal _ v g) x = x := by
      constructor
      · rintro ⟨x, hx, hgx⟩
        refine ⟨eπ x, fun h0 ↦ hx (eπ.injective (h0.trans (map_zero eπ).symm)), fun g hg ↦ ?_⟩
        rw [← heπ, hgx g hg]
      · rintro ⟨x, hx, hgx⟩
        refine ⟨eπ.symm x, fun h0 ↦ hx (eπ.symm.injective (h0.trans (map_zero eπ.symm).symm)),
          fun g hg ↦ ?_⟩
        rw [← heπ', hgx g hg]
    rw [← hfix, h.unramified_iff v]
    exact forall₂_congr fun w _ ↦ hσ_eq_one _
  · have hv' : ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1 :=
      fun w hw ↦ (hσ_eq_one _).2 (hv w hw)
    obtain ⟨x, hx, hcp⟩ := h.satake_charpoly v hv' Φ
    refine ⟨x, ?_, ?_⟩
    · obtain ⟨W, _, _, τ, hτ, hsat⟩ := hx
      refine ⟨W, _, _, τ, ⟨hτ.irreducible, hτ.smooth, ?_⟩, hsat⟩
      obtain ⟨f, hf⟩ := hτ.exists_ne_zero
      refine ⟨⟨eπ.toLinearEquiv.toLinearMap.comp f.toLinearMap, fun g ↦ ?_⟩, fun h0 ↦ hf ?_⟩
      · ext w
        change eπ (f (τ g w)) = π' (Points.ofLocal _ v g) (eπ (f w))
        rw [f.isIntertwining _ _ g w]
        exact heπ (Points.ofLocal _ v g) (f w)
      · ext w
        exact eπ.injective ((LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) w).trans
          (map_zero eπ).symm)
    · rw [← hcp]
      let P : GL (Fin r) (PadicAlgCl ℓ) :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (LinearMap.toMatrix' eσ.toLinearEquiv.toLinearMap)
          (by
            rw [← LinearMap.toMatrix_eq_toMatrix']
            exact (LinearEquiv.isUnit_det eσ.toLinearEquiv
              (Pi.basisFun (PadicAlgCl ℓ) (Fin r))
              (Pi.basisFun (PadicAlgCl ℓ) (Fin r))).ne_zero)
      have hP : P * σ (WeilGroup.toGalois k F Φ.element) * P⁻¹ =
          σ' (WeilGroup.toGalois k F Φ.element) := by
        ext i j
        have h1 : P.val * (σ (WeilGroup.toGalois k F Φ.element)).val =
            (σ' (WeilGroup.toGalois k F Φ.element)).val * P.val := by
          apply Matrix.mulVecLin_injective
          rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
          have hP' : P.val.mulVecLin = eσ.toLinearEquiv.toLinearMap :=
            LinearMap.mulVecLin_toMatrix' _
          rw [hP']
          refine LinearMap.ext fun w ↦ ?_
          have := LinearMap.congr_fun (hconj (WeilGroup.toGalois k F Φ.element)) (eσ w)
          simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
            Representation.ofGL_apply, Matrix.toLin'_apply'] at this
          have hsymm : eσ.toLinearEquiv.symm (eσ w) = w := eσ.toLinearEquiv.symm_apply_apply w
          rw [hsymm] at this
          simpa using this
        have h2 : P.val * (σ (WeilGroup.toGalois k F Φ.element)).val * P⁻¹.val =
            (σ' (WeilGroup.toGalois k F Φ.element)).val := by
          rw [h1, mul_assoc, show P.val * P⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel P),
            Matrix.mul_one]
        simpa using congrFun (congrFun h2 i) j
      have hPι : Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ) P *
          Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
            (σ (WeilGroup.toGalois k F Φ.element)) *
          (Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ) P)⁻¹ =
          Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
            (σ' (WeilGroup.toGalois k F Φ.element)) := by
        rw [← map_inv, ← map_mul, ← map_mul, hP]
      let Q := Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ) P
      let M := Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
        (σ (WeilGroup.toGalois k F Φ.element))
      rw [← hPι]
      change (Q.val * M.val * Q⁻¹.val).charpoly = M.val.charpoly
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        show Q⁻¹.val * Q.val = 1 from congrArg Units.val (inv_mul_cancel Q), Matrix.one_mul]

/-! ### Theorem VI.9: the global Langlands correspondence for `GL_r` -/

/-- **Standard result.** *L. Lafforgue's global Langlands correspondence for `GL_r`, automorphic to
Galois direction.*

Let `F` be a global function field with finite field of constants `k`, let `ℓ` be a prime invertible
in `k`, fix a field isomorphism `ι : ℚ̄_ℓ ≃+* ℂ`, and let `r ≥ 1`. For every cuspidal automorphic
representation `π` of `GL_r(𝔸)` whose central character has finite order, there exists a unique (up
to isomorphism) irreducible continuous representation `σ : Gal(F̄/F) → GL_r(ℚ̄_ℓ)` that is
unramified outside a finite set of places, has determinant of finite order, and matches `π` at every
unramified place (`LafforgueMatches ι π σ`).

*References.* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147
(2002), 1–241, Theorem VI.9(i) (and Chapter I(d) for the normalization and rank-one case).

*Search for existing Lean proofs.* Checked Mathlib, TauCeti, and `tamnd/langlands-lean`
(Apache-2.0): none of them contains a proof of L. Lafforgue's theorem. -/
theorem lafforgue_automorphic_to_galois (hℓ : (ℓ : k) ≠ 0) (ι : PadicAlgCl ℓ ≃+* ℂ) [NeZero r]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V}
    (hπ : IsCuspidal π)
    (hcc : ∃ m : ℕ, 0 < m ∧ ∀ z, hπ.isAutomorphic.centralCharacter z ^ m = 1) :
    ∃ σ : Field.absoluteGaloisGroup F →ₜ* GL (Fin r) (PadicAlgCl ℓ),
      (Representation.ofGL
        (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))).IsIrreducible ∧
      (∃ S : Set (Place k F), S.Finite ∧
        ∀ v ∉ S, ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ γ, (σ γ).det ^ m = 1) ∧
      LafforgueMatches ι π σ ∧
      ∀ σ' : Field.absoluteGaloisGroup F →ₜ* GL (Fin r) (PadicAlgCl ℓ),
        (Representation.ofGL
          (σ' : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))).IsIrreducible →
        (∃ S : Set (Place k F), S.Finite ∧
          ∀ v ∉ S, ∀ w : WeilGroup k F, IsInertiaElement v w → σ' (WeilGroup.toGalois k F w) = 1) →
        LafforgueMatches ι π σ' →
        Nonempty ((Representation.ofGL
            (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))).Equiv
          (Representation.ofGL
            (σ' : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)))) := by
  sorry

/-- **Standard result.** *L. Lafforgue's global Langlands correspondence for `GL_r`, Galois to
automorphic direction.*

Let `F` be a global function field with finite field of constants `k`, let `ℓ` be a prime invertible
in `k`, fix a field isomorphism `ι : ℚ̄_ℓ ≃+* ℂ`, and let `r ≥ 1`. For every irreducible continuous
representation `σ : Gal(F̄/F) → GL_r(ℚ̄_ℓ)` that is unramified outside a finite set of places and
has determinant of finite order, there exists a unique (up to isomorphism) cuspidal automorphic
representation `π` of `GL_r(𝔸)` whose central character has finite order and which matches `σ` at
every unramified place (`LafforgueMatches ι π σ`).

Together with `lafforgue_automorphic_to_galois`, this establishes the bijection of Theorem VI.9(i).

*References.* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147
(2002), 1–241, Theorem VI.9(i) (and Chapter I(d) for the normalization and rank-one case).

*Search for existing Lean proofs.* Checked Mathlib, TauCeti, and `tamnd/langlands-lean`
(Apache-2.0): none of them contains a proof of L. Lafforgue's theorem. -/
theorem lafforgue_galois_to_automorphic (hℓ : (ℓ : k) ≠ 0) (ι : PadicAlgCl ℓ ≃+* ℂ) [NeZero r]
    (σ : Field.absoluteGaloisGroup F →ₜ* GL (Fin r) (PadicAlgCl ℓ))
    (hσ : (Representation.ofGL
      (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))).IsIrreducible)
    (hS : ∃ S : Set (Place k F), S.Finite ∧
      ∀ v ∉ S, ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1)
    (hdet : ∃ m : ℕ, 0 < m ∧ ∀ γ, (σ γ).det ^ m = 1) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V)
      (hπ : IsCuspidal π),
      (∃ m : ℕ, 0 < m ∧ ∀ z, hπ.isAutomorphic.centralCharacter z ^ m = 1) ∧
      LafforgueMatches ι π σ ∧
      ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V']
        (π' : Representation ℂ (Points (generalLinear F r) (Adele k F)) V'),
        IsCuspidal π' → LafforgueMatches ι π' σ → Nonempty (π.Equiv π') := by
  sorry

/-! ### Theorem VI.10: purity and temperedness -/

variable (k F ℓ) in
/-- **Standard result.** *L. Lafforgue's purity theorem (Theorem VI.10(i) / Theorem VII.6(i)).*

Let `F` be a global function field with finite field of constants `k` of characteristic `p`, and let
`ℓ ≠ p` be prime. For every finite set `S` of places and every irreducible continuous representation
`r : Gal(F_S/F) → GL_n(ℚ̄_ℓ)` with determinant of finite order, the eigenvalues of geometric
Frobenius elements at all places outside `S` are algebraic numbers of absolute value `1` at all
complex places and units at all finite places not lying over `p` (`IsPureUnit (ringChar k)`).

This discharges the hypothesis `LafforguePurity k F ℓ` of `Functoriality.Dual.Parameter.Purity`.

*References.* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147
(2002), 1–241, Theorems VI.10(i) and VII.6(i).

*Search for existing Lean proofs.* Checked Mathlib, TauCeti, and `tamnd/langlands-lean`
(Apache-2.0): none of them contains a proof of L. Lafforgue's purity theorem. -/
theorem lafforgue_purity : LafforguePurity k F ℓ := by
  sorry

/-- **Standard result.** *Temperedness of local components of cuspidal representations of `GL_r`
(Theorem VI.10(i) and Ramanujan–Petersson at all places).*

Let `F` be a global function field with finite field of constants `k`, and let `π` be a cuspidal
automorphic representation of `GL_r(𝔸)` whose central character has finite order. Then at every
place `v` of `F`—both unramified and ramified—every local component `σ` of `π` at `v` is tempered
(`IsTempered σ`).

*References.* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147
(2002), 1–241, Theorem VI.10(i) and Appendix B (Theorem B.4).

*Search for existing Lean proofs.* Checked Mathlib, TauCeti, and `tamnd/langlands-lean`
(Apache-2.0): none of them contains a proof of this theorem. -/
theorem lafforgue_isTempered_localComponent
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V}
    (hπ : IsCuspidal π)
    (hcc : ∃ m : ℕ, 0 < m ∧ ∀ z, hπ.isAutomorphic.centralCharacter z ^ m = 1)
    (v : Place k F)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Points (generalLinear F r) v.Completion) W}
    (hσ : IsLocalComponent π v σ) :
    IsTempered σ := by
  sorry

/-! ### Consequences at unramified places -/

/-- **Purity of Satake parameters at unramified places.** Let `π` be a cuspidal automorphic
representation of `GL_r(𝔸)` (`r ≥ 1`) with central character of finite order. At every unramified
place `v`, every entry `xᵢ` of a Satake parameter `diag(x₁, …, xᵣ) ⋊ Φ` of `π` is a pure unit
outside the characteristic of `k`.

This is proved from `lafforgue_automorphic_to_galois` and `lafforgue_purity`, serving also as a
consistency check between Theorems VI.9 and VI.10. -/
theorem lafforgue_satake_isPureUnit (hℓ : (ℓ : k) ≠ 0) (ι : PadicAlgCl ℓ ≃+* ℂ) [NeZero r]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V}
    (hπ : IsCuspidal π)
    (hcc : ∃ m : ℕ, 0 < m ∧ ∀ z, hπ.isAutomorphic.centralCharacter z ^ m = 1)
    {v : Place k F} {Φ : GeometricFrobenius v} {x : Fin r → ℂˣ}
    (hx : IsSatakeParameterAt (generalLinearDualGroup F r) π Φ (generalLinearParameter x Φ.element)) :
    ∀ i : Fin r, IsPureUnit (ringChar k) (x i : ℂ) := by
  obtain ⟨σ, hσ_irred, ⟨S, hS, hS_unram⟩, hσ_det, hmatch, -⟩ :=
    lafforgue_automorphic_to_galois hℓ ι hπ hcc
  -- `v` is unramified for `π`, hence also for `σ`
  have hv_π : ∃ w ≠ 0, ∀ g ∈ generalLinearIntegralPoints r v, π (Points.ofLocal _ v g) w = w := by
    obtain ⟨W, _, _, τ, hτ, hsat⟩ := hx
    have := hτ.irreducible
    obtain ⟨K, hK, w, hw, hKw⟩ := hsat.exists_fixed
    obtain ⟨f, hf⟩ := hτ.exists_ne_zero
    have hf_inj : Function.Injective f :=
      (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
    have hπK : ∃ w ≠ 0, ∀ g ∈ K, π (Points.ofLocal _ v g) w = w :=
      ⟨f w, fun h0 ↦ hw (hf_inj (h0.trans (map_zero f).symm)),
        fun g hg ↦ (f.isIntertwining _ _ g w).symm.trans (congrArg f (hKw g hg))⟩
    exact exists_forall_mem_generalLinearIntegralPoints_apply_eq
      (σ := π.comp (Points.ofLocal _ v)) ⟨K, hK, hπK⟩
  have hv_σ : ∀ w : WeilGroup k F, IsInertiaElement v w → σ (WeilGroup.toGalois k F w) = 1 :=
    (hmatch.unramified_iff v).1 hv_π
  -- Let `S' = S \ {v}`; then `S'` is finite, `v ∉ S'`, and `σ` is unramified outside `S'`
  let S' : Set (Place k F) := S \ {v}
  have hS' : S'.Finite := hS.sdiff
  have hvS' : v ∉ S' := fun h ↦ h.2 rfl
  have hS'_unram : ∀ u ∉ S', ∀ w : WeilGroup k F, IsInertiaElement u w →
      σ (WeilGroup.toGalois k F w) = 1 := by
    intro u hu w hw
    by_cases huv : u = v
    · subst huv
      exact hv_σ w hw
    · exact hS_unram u (fun h ↦ hu ⟨h, huv⟩) w hw
  -- `σ` descends to a continuous representation `σ'` of `GaloisGroupOutside S'`
  have hker : (galoisRestrictOutside S' : Field.absoluteGaloisGroup F →* GaloisGroupOutside S').ker ≤
      (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)).ker := by
    intro γ hγ
    have hkerW : (WeilGroup.restrictOutside S').ker ≤
        (σ.toMonoidHom.comp (WeilGroup.toGalois k F)).ker := by
      rw [WeilGroup.ker_restrictOutside]
      refine Subgroup.topologicalClosure_minimal _
        (Subgroup.normalClosure_le_normal fun w ⟨u, hu, hwu⟩ ↦ hS'_unram u hu w hwu)
        (isClosed_singleton.preimage (σ.continuous_toFun.comp (WeilGroup.continuous_toGalois k F)))
    -- Every element of `ker (galoisRestrictOutside S')` fixes `F_{S'}`, hence fixes the constants,
    -- so it lies in `WeilGroup k F` with degree `0` and in `ker (WeilGroup.restrictOutside S')`.
    have hconst : constantAction k F γ = constantFrobenius k F ^ (0 : ℤ) := by
      rw [zpow_zero]
      ext x
      have hx : (x : AlgebraicClosure F) ∈ maximalUnramifiedOutside (AlgebraicClosure F) S' :=
        mem_maximalUnramifiedOutside_of_isAlgebraic S' (mem_algebraicClosure_iff.1 x.2)
      have := congrArg Subtype.val (DFunLike.congr_fun hγ ⟨x, hx⟩)
      exact (coe_constantAction γ x).trans ((coe_galoisRestrictOutside γ ⟨x, hx⟩).symm.trans this)
    let w : WeilGroup k F := ⟨(γ, .ofAdd 0), hconst⟩
    have hw : w ∈ (WeilGroup.restrictOutside S').ker :=
      WeilGroupOutside.ext hγ rfl
    exact hkerW hw
  let σ' : GaloisGroupOutside S' →ₜ* GL (Fin r) (PadicAlgCl ℓ) :=
    ContinuousMonoidHom.liftOfIsQuotientMap (galoisRestrictOutside S')
      isQuotientMap_galoisRestrictOutside σ hker
  have hσ'_comp (γ : Field.absoluteGaloisGroup F) : σ' (galoisRestrictOutside S' γ) = σ γ :=
    ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply _ _ _ _ γ
  have hσ'_irred : (Representation.ofGL
      (σ' : GaloisGroupOutside S' →* GL (Fin r) (PadicAlgCl ℓ))).IsIrreducible := by
    refine ⟨fun W ↦ ?_⟩
    let W₀ : Subrepresentation (Representation.ofGL
        (σ : Field.absoluteGaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ))) :=
      { toSubmodule := W.toSubmodule
        apply_mem_toSubmodule γ v hv := by
          have := W.apply_mem_toSubmodule (galoisRestrictOutside S' γ) hv
          simpa [Representation.ofGL_apply, hσ'_comp] using this }
    rcases hσ_irred.eq_bot_or_eq_top W₀ with hW | hW
    · exact .inl (Subrepresentation.toSubmodule_injective
        (show W.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule hW))
    · exact .inr (Subrepresentation.toSubmodule_injective
        (show W.toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule hW))
  have hσ'_det : ∃ m, 0 < m ∧ ∀ γ, (σ' γ).det ^ m = 1 := by
    obtain ⟨m, hm, hdet⟩ := hσ_det
    refine ⟨m, hm, fun γ ↦ ?_⟩
    obtain ⟨γ, rfl⟩ := galoisRestrictOutside_surjective γ
    rw [hσ'_comp]
    exact hdet γ
  -- Match the Satake parameter `x` with the characteristic polynomial of `ι (σ Φ)`
  obtain ⟨y, hy, hcp⟩ := hmatch.satake_charpoly v hv_σ Φ
  obtain ⟨s, hs⟩ := (hy.generalLinearParameter_iff hπ.irreducible hπ.isAdmissible).1 hx
  intro i
  -- `x i` is a root of the characteristic polynomial of `ι (σ Φ)`, so `ι.symm (x i)` is an
  -- eigenvalue of `σ' (Frob_v)`
  have hroot : Polynomial.IsRoot
      ((Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
        (σ (WeilGroup.toGalois k F Φ.element))).val).charpoly (x i : ℂ) := by
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (s i)) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hs, Function.comp_apply,
      sub_self]
  have hroot' : Polynomial.IsRoot (σ (WeilGroup.toGalois k F Φ.element)).val.charpoly
      (ι.symm (x i : ℂ)) := by
    have hmap : ((Matrix.GeneralLinearGroup.map (ι : PadicAlgCl ℓ →+* ℂ)
        (σ (WeilGroup.toGalois k F Φ.element))).val).charpoly =
        (σ (WeilGroup.toGalois k F Φ.element)).val.charpoly.map (ι : PadicAlgCl ℓ →+* ℂ) := by
      simpa using Matrix.charpoly_map (σ (WeilGroup.toGalois k F Φ.element)).val
        (ι : PadicAlgCl ℓ →+* ℂ)
    rw [hmap, Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
    rw [Polynomial.IsRoot.def]
    apply ι.injective
    have hev : ι (Polynomial.eval (ι.symm (x i : ℂ))
        (σ (WeilGroup.toGalois k F Φ.element)).val.charpoly) =
        Polynomial.eval₂ (ι : PadicAlgCl ℓ →+* ℂ) (x i : ℂ)
          (σ (WeilGroup.toGalois k F Φ.element)).val.charpoly := by
      change (ι : PadicAlgCl ℓ →+* ℂ) (Polynomial.eval _ _) = _
      rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂]
      simp
    rw [hev, map_zero]
    exact hroot
  have heig : Module.End.HasEigenvalue
      (Representation.ofGL (σ' : GaloisGroupOutside S' →* GL (Fin r) (PadicAlgCl ℓ))
        (WeilGroupOutside.toGalois S' (WeilGroup.restrictOutside S' Φ.element)))
      (ι.symm (x i : ℂ)) := by
    rw [WeilGroup.toGalois_restrictOutside, Representation.ofGL_apply]
    change Module.End.HasEigenvalue
      (Matrix.toLin' (σ' (galoisRestrictOutside S' (WeilGroup.toGalois k F Φ.element))).val) _
    rw [hσ'_comp, Matrix.toLin'_apply', Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Matrix.charpoly_mulVecLin]
    exact hroot'
  have hpure := lafforgue_purity k F ℓ hℓ S' hS' r σ' hσ'_irred hσ'_det v hvS'
    (WeilGroup.restrictOutside S' Φ.element)
    ((WeilGroupOutside.mem_carrier_frobeniusClass hvS').2 ⟨Φ, rfl⟩)
    (ι.symm (x i : ℂ)) heig
  -- Transport `IsPureUnit` along `ι : PadicAlgCl ℓ ≃+* ℂ`
  refine ⟨?_, ?_⟩
  · have hwn := (isWeilNumber_map_iff (ι : PadicAlgCl ℓ →+* ℂ)).2 hpure.1
    simpa using hwn
  · obtain ⟨j, hj₁, hj₂⟩ := hpure.2
    refine ⟨j, ?_, ?_⟩
    · simpa [map_mul, map_pow, map_natCast] using hj₁.map (RingHom.toIntAlgHom (ι : PadicAlgCl ℓ →+* ℂ))
    · simpa [map_mul, map_pow, map_natCast, map_inv₀] using
        hj₂.map (RingHom.toIntAlgHom (ι : PadicAlgCl ℓ →+* ℂ))

/-- **Ramanujan–Petersson bound at unramified places.** Every entry `xᵢ` of a Satake parameter of a
cuspidal automorphic representation of `GL_r(𝔸)` (`r ≥ 1`) with finite-order central character has
complex absolute value `1`. -/
theorem lafforgue_satake_norm_eq_one (hℓ : (ℓ : k) ≠ 0) (ι : PadicAlgCl ℓ ≃+* ℂ) [NeZero r]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points (generalLinear F r) (Adele k F)) V}
    (hπ : IsCuspidal π)
    (hcc : ∃ m : ℕ, 0 < m ∧ ∀ z, hπ.isAutomorphic.centralCharacter z ^ m = 1)
    {v : Place k F} {Φ : GeometricFrobenius v} {x : Fin r → ℂˣ}
    (hx : IsSatakeParameterAt (generalLinearDualGroup F r) π Φ (generalLinearParameter x Φ.element)) :
    ∀ i : Fin r, ‖(x i : ℂ)‖ = 1 := fun i ↦ by
  have hpure := lafforgue_satake_isPureUnit hℓ ι hπ hcc hx i
  have h := hpure.1.norm_apply_eq (RingHom.id ℂ)
  simpa using h

end Correspondence

end Functoriality
