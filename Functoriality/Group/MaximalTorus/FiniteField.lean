/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import Functoriality.Group.BorelAtPlaces.Descent
import Functoriality.Group.BorelAtPlaces.Scalars
import Functoriality.Group.RootSpaces.TorusPoints
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Grp

/-!
# A Borel subgroup and a maximal torus over a finite field

Let `G` be a connected affine algebraic group over a finite field `F`. It need not be reductive or smooth. We show that
`G` has a Borel subgroup `B` over `F` and a torus `T` in `B` over `F` that is a maximal torus of `G` over the algebraic
closure of `F` (`exists_isBorelOver_le_isMaximalTorus`).

## The proof

Let `K` be the algebraic closure of `F` and `φ` its Frobenius automorphism over `F`. Over `K` there are a Borel subgroup
`B` and a maximal torus `T` in it.

* The automorphism `φ` carries `(B, T)` to another pair of this kind, and there is a point `g` of `G` over `K` that
  conjugates `(B, T)` to this other pair (`exists_conjugate_eq_and_conjugate_eq`).
* By Lang's theorem there is a point `x` with `φ(x) g = x`. So `φ` fixes the conjugates of `B` and of `T` by `x`.
* A closed subgroup over `K` that `φ` fixes comes from a closed subgroup over `F`
  (`exists_baseChangeHopfIdeal_eq_of_mapBaseChangeHopfIdeal_eq`).

The same point `g` serves for `B` and for `T`. So Lang's theorem for `G` is enough, and we do not have to know which
points normalize both subgroups.

## Lang's theorem

The theorem `exists_inv_mul_frobeniusPoints_eq` is the public form of a private theorem of
`Functoriality.Group.BorelAtPlaces.Lang`. It and the lemma before it are adapted from the theorem
`mapMulEquiv_frobeniusPoints` (`TauCeti/AlgebraicGeometry/Frobenius/FieldPoints.lean`) and the private theorem
`exists_inv_mul_frobeniusPoints_eq_of_finiteType` (`TauCeti/AlgebraicGeometry/GroupScheme/Lang/Affine.lean`) of a newer
version of TauCeti (commit `1473730`, copyright 2026 The Tau Ceti contributors, Apache-2.0). After an update of TauCeti,
its theorem `TauCeti.FiniteField.exists_inv_mul_frobeniusPoints_eq` replaces both.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §16.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

/-! ### Lang's theorem -/

section Lang

open AlgebraicGeometry AlgebraicGeometry.Scheme WithConv
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] [Fintype k]

/-- On the points of the coordinate ring, the Frobenius is the composition with the Frobenius of `Spec K`. -/
private theorem mapMulEquiv_frobeniusPoints {p a : ℕ} [Fact p.Prime] [CharP k p] (ha : Nat.card k = p ^ a)
    {H : Type u} [CommRing H] [Bialgebra k H] {K : Type u} [Field K] [Algebra k K] (x : WithConv (H →ₐ[k] K)) :
    Spec.mapMulEquiv (FiniteField.frobeniusPoints k 1 x) = qPowerFrobeniusOver k a ha _ ≫ Spec.mapMulEquiv x := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  -- the scheme Frobenius of `Spec K` is `Spec.map` of the `q`-power map of `K`
  have hq : (FiniteField.frobeniusAlgHom k K ^ 1).toRingHom = iterateFrobenius K p a := by
    ext z
    simp [iterateFrobenius_def, ← ha]
  have hF : (Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k K ^ 1).toRingHom)).asOver (Spec (.of k)) =
      qPowerFrobeniusOver k a ha _ := by
    apply Over.OverMorphism.ext
    simp only [OverClass.asOverHom_left, hq, Spec_map_iterateFrobenius, qPowerFrobeniusOver_left,
      qPowerFrobenius_eq_iterated]
    -- the scheme underlying `(Spec K).asOver (Spec k)` is `Spec K`
    rfl
  rw [FiniteField.frobeniusPoints_eq_mapValue, ← CommHopfAlgCat.specMap_comp_mapMulEquiv, hF]

/-- **Lang's theorem.** Let `G = Spec H` be a connected group of finite type over a finite field `k`, and let `K` be a
separably closed field over `k`. Every point of `G` over `K` is of the form `x⁻¹ * φ x`, where `φ` is the Frobenius. -/
theorem exists_inv_mul_frobeniusPoints_eq (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (K : Type u) [Field K] [IsSepClosed K] [Algebra k K]
    (y : WithConv (H →ₐ[k] K)) : ∃ x : WithConv (H →ₐ[k] K), x⁻¹ * FiniteField.frobeniusPoints k 1 x = y := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨a, hprime, ha⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hprime⟩
  rw [← Nat.card_eq_fintype_card] at ha
  let G := (hopfSpec (CommRingCat.of k)).obj (Opposite.op H)
  have : GeometricallyConnected G.X.hom :=
    (geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k H).mp hH
  have : LocallyOfFinitePresentation G.X.hom :=
    (algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec k H).mp
      (Algebra.FinitePresentation.of_finiteType.mp ‹_›)
  obtain ⟨x, hx⟩ := GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq k a ha G (𝟙 G) K (Spec.mapMulEquiv y)
  rw [Grp.id_hom_hom, Category.comp_id] at hx
  obtain ⟨x, rfl⟩ := Spec.mapMulEquiv.surjective x
  refine ⟨x, Spec.mapMulEquiv.injective ?_⟩
  rw [map_mul, map_inv, mapMulEquiv_frobeniusPoints ha]
  -- by definition of `hopfSpec`, `G.X` is `(Spec H).asOver (Spec k)` with its group structure
  exact hx

end Lang

/-! ### Isomorphisms of algebraically closed fields -/

section Equiv

variable {F K L : Type u} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  {G : FiniteTypeCommHopfAlgCat.{u, u} F}

/-- Let `K` be algebraically closed. An isomorphism `σ : K ≃ L` over `F` carries a maximal torus of `G_K` to a maximal
torus of `G_L`. -/
theorem isMaximalTorus_mapBaseChangeHopfIdeal [IsAlgClosed K] (σ : K ≃ₐ[F] L)
    {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) G.obj)} (hI : I.IsMaximalTorus K _) :
    (CommHopfAlgCat.mapBaseChangeHopfIdeal σ I).IsMaximalTorus L _ := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso σ fun _ ↦ rfl]
  exact (HopfIdeal.IsMaximalTorus.baseChange hI L).comapOfIso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso F L G).symm

/-- Let `K` be algebraically closed. An isomorphism `σ : K ≃ L` over `F` carries a Borel subgroup of `G_K` to a Borel
subgroup of `G_L`. -/
theorem isBorelOverAlgClosed_mapBaseChangeHopfIdeal (σ : K ≃ₐ[F] L)
    {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) G.obj)}
    (hI : I.IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)) :
    (CommHopfAlgCat.mapBaseChangeHopfIdeal σ I).IsBorelOverAlgClosed L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) G) := by
  have : IsAlgClosed K := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hI).1
  have : IsAlgClosed L := .of_ringEquiv K L σ.toRingEquiv
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso σ fun _ ↦ rfl]
  exact (hI.baseChange (K := L)).comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso F L G).symm

end Equiv

/-! ### Borel subgroups and maximal tori over a finite field -/

/-- **A Borel subgroup and a maximal torus over a finite field.** A connected group `G` of finite type over a finite
field `F` has a Borel subgroup `B` over `F` and a torus `T` in `B` over `F` that is a maximal torus of `G` over the
algebraic closure. -/
theorem exists_isBorelOver_le_isMaximalTorus {F : Type u} [Field F] [Finite F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hG : geometricallyConnectedCommHopfAlgProperty F G.obj) :
    ∃ B T : HopfIdeal F G.obj, B ≤ T ∧ B.IsBorelOver F G.obj ∧ HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T) := by
  have := Fintype.ofFinite F
  let K := AlgebraicClosure F
  let φ : K ≃ₐ[F] K := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic F K
  -- the Frobenius `φ` carries a Borel subgroup `B` with a maximal torus `T` over `K` to such a pair
  obtain ⟨T, hT⟩ := HopfIdeal.exists_isMaximalTorus (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
  obtain ⟨B, hBT, hB⟩ := hT.exists_isBorelOverAlgClosed_le
  have hφT := isMaximalTorus_mapBaseChangeHopfIdeal φ hT
  have hφB := isBorelOverAlgClosed_mapBaseChangeHopfIdeal φ hB
  have hφBT := CommHopfAlgCat.mapBaseChangeHopfIdeal_mono φ hBT
  -- the two pairs are conjugate by a point `g`
  obtain ⟨g', hgB, hgT⟩ := exists_conjugate_eq_and_conjugate_eq hB hφB hT hφT hBT hφBT
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := F) (K := K) (A := G.obj) (R := K)).surjective g'
  -- by Lang's theorem there is a point `x` with `φ(x) * g = x`
  obtain ⟨x, hx⟩ := exists_inv_mul_frobeniusPoints_eq G.obj hG K g⁻¹
  have hx' : AlgHom.mapValue φ.toAlgHom x * g = x := by
    have h : AlgHom.mapValue φ.toAlgHom x = FiniteField.frobeniusPoints F 1 x := by
      ext a
      simp [φ]
    rw [h, (inv_mul_eq_iff_eq_mul (a := x)).mp hx, inv_mul_cancel_right]
  -- so the conjugates by `x` are fixed by the Frobenius, and hence defined over `F`
  have key {I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) G.obj)}
      (hI : I.conjugate (AlgHom.baseChangePointsMulEquiv g) = CommHopfAlgCat.mapBaseChangeHopfIdeal φ I) :
      ∃ J : HopfIdeal F G.obj, CommHopfAlgCat.baseChangeHopfIdeal (K := K) J =
        I.conjugate (AlgHom.baseChangePointsMulEquiv x) := by
    refine exists_baseChangeHopfIdeal_eq_of_mapBaseChangeHopfIdeal_eq φ (fun y hy ↦ ?_) ?_
    · rw [← FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap, Nat.card_eq_fintype_card]
      exact hy
    · rw [mapBaseChangeHopfIdeal_conjugate, ← hI, ← HopfIdeal.conjugate_mul, ← map_mul, hx']
  obtain ⟨B', hB'⟩ := key hgB
  obtain ⟨T', hT'⟩ := key hgT
  refine ⟨B', T', ?_, ?_, hT' ▸ hT.conjugate _⟩
  · rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K), hB', hT']
    exact HopfIdeal.conjugate_mono _ hBT
  · refine ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange F G.obj B').mpr ?_).isBorelOver
    exact hB' ▸ hB.conjugate _

end Functoriality
