/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import Functoriality.Local.ReductiveModel.MinorDeterminant
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Group.MaximalTorus.Cocharacter
import Functoriality.Group.RootSpaces.Borel
import Functoriality.Local.ReductiveModel.Regular
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The adjoint minor of a regular cocharacter is faithful

Let `G` be a connected reductive group over an algebraically closed field `k`, and let `l` be a cocharacter of `G` whose
centralizer `S = Z(l)` is a maximal torus. Then `P(l)` and `P(-l)` are Borel subgroups with the intersection `S`. Let
`f` be the minor of `l` in the adjoint representation (`Functoriality.adjointMinor`). This file proves that no element
of `U(-l)` other than `1` fixes `f` by right translation, and that no element of `U(l)` other than `1` fixes `f` by left
translation. The proof works in every characteristic. It has two steps.

* **The normalizer of the torus.** Let `w` be an element of the normalizer of `S` with `f w ≠ 0`. It permutes the roots.
  The block of `Ad w` on the sum of the root spaces that are positive on `l` is injective, so `w` maps every positive
  root to a positive root. So `w` normalizes `P(l)` and `P(-l)`, and as a Borel subgroup is its own normalizer, `w` lies
  in both groups.
* **The stabilizer.** Let `n` be an element of `U(-l)` that fixes `f`. The elements `q` with `f (x * q) = f x * f q` for
  all `x` form a closed subgroup `Q` that contains `P(l)` and `n`. Its identity component `D` contains `P(l)`, and it
  contains `n`, because `Q ∩ U(-l)` is contracted to the identity by `-l`, so it is connected. The subgroup `D ∩ P(-l)`
  is connected and solvable, so it lies in a Borel subgroup `q⁻¹ P(l) q` of `D` with `q ∈ D`. The Borel subgroups
  `q⁻¹ P(l) q` and `P(l)` of `G` both contain `S`, so `q⁻¹` lies in `w P(l)` for an element `w` of the normalizer of
  `S`. Then `w` lies in `Q`, so `f w ≠ 0`, and `w` lies in `P(l)` by the first step. So `q` lies in `P(l)`, and `n` lies
  in `P(l) ∩ U(-l) = 1`.

The second step holds for every function that is multiplicative for the translations by `P(l)` and that satisfies the
conclusion of the first step.

* `eq_one_of_mem_unipotent_of_apply_mul_eq`, `eq_one_of_mem_unipotent_of_mul_apply_eq`: the second step, for right and
  for left translations.
* `IsRegularCocharacter.mem_parabolic_of_conjugate_eq`: the first step, on the geometric fibres of a reductive model
  over the valuation ring of a local field.
* `IsRegularCocharacter.eq_one_of_apply_mul_adjointMinor_eq`,
  `IsRegularCocharacter.eq_one_of_mul_apply_adjointMinor_eq`: the adjoint minor of a regular cocharacter of a reductive
  model is faithful on every geometric fibre.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

universe u

/-! ### The points along which a function is multiplicative -/

section Multiplicative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {f : H} (hf : Coalgebra.counit (R := k) f = 1)

/-- The group of the points `g` with `f (x * g) = f x * f g` for all `x`, for a function `f` with `f 1 = 1`. -/
private def multiplicativePoints : Subgroup (WithConv (H →ₐ[k] k)) where
  carrier := {g | ∀ x : WithConv (H →ₐ[k] k), (x * g).ofConv f = x.ofConv f * g.ofConv f}
  one_mem' x := by rw [mul_one, AlgHom.convOne_apply, hf, map_one, mul_one]
  mul_mem' {g h} hg hh x := by rw [← mul_assoc, hh, hg, hh, mul_assoc]
  inv_mem' {g} hg x := by
    have h₁ := hg g⁻¹
    rw [inv_mul_cancel, AlgHom.convOne_apply, hf, map_one] at h₁
    have h₂ := hg (x * g⁻¹)
    rw [inv_mul_cancel_right] at h₂
    rw [h₂, mul_assoc, mul_comm (g.ofConv f), ← h₁, mul_one]

/-- Membership in the group of the points along which `f` is multiplicative. -/
private theorem mem_multiplicativePoints {g : WithConv (H →ₐ[k] k)} :
    g ∈ multiplicativePoints hf ↔ ∀ x : WithConv (H →ₐ[k] k), (x * g).ofConv f = x.ofConv f * g.ofConv f :=
  Iff.rfl

/-- The function `f` does not vanish at the points along which it is multiplicative. -/
private theorem ofConv_ne_zero_of_mem_multiplicativePoints {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ multiplicativePoints hf) : g.ofConv f ≠ 0 := by
  intro h
  have h₁ := (mem_multiplicativePoints hf).mp hg g⁻¹
  rw [inv_mul_cancel, AlgHom.convOne_apply, hf, map_one, h, mul_zero] at h₁
  exact one_ne_zero h₁

/-- The points along which `f` is multiplicative form a closed subgroup. -/
private theorem quotientPointsSubgroup_vanishingIdeal_multiplicativePoints_le :
    CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (multiplicativePoints hf)) (CommAlgCat.of k k) ≤ multiplicativePoints hf := by
  intro g hg x
  -- the function `y ↦ f (x * y) - f x * f y` is regular
  have hval (y : WithConv (H →ₐ[k] k)) :
      y.ofConv (HopfAlgebra.leftTranslationAlgEquiv x f) = (x * y).ofConv f := by
    have h := congrArg (fun z : WithConv (H →ₐ[k] k) ↦ z.ofConv f)
      (HopfAlgebra.toConv_comp_leftTranslationAlgEquiv x y)
    have hx : AlgHom.mapValue (Algebra.ofId k k) x = x := by
      ext a
      simp
    rw [hx] at h
    exact h
  have h₀ := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ g).mp hg
    (HopfAlgebra.leftTranslationAlgEquiv x f - x.ofConv f • f) ((HopfIdeal.mem_vanishingIdeal _ _).mpr fun y ↦ by
      rw [map_sub, map_smul, hval, (mem_multiplicativePoints hf).mp y.2, smul_eq_mul, sub_self])
  rw [map_sub, map_smul, hval, smul_eq_mul, sub_eq_zero] at h₀
  exact h₀

end Multiplicative

/-! ### The stabilizer of a function on a reductive group -/

section Stabilizer

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Let `D` be a smooth connected closed subgroup that contains the Borel subgroup `B` and the values of a cocharacter
`m`, and let `P(m)` be smooth, connected and solvable. Then a point `q` of `D` conjugates `D ∩ P(m)` into `B`. -/
private theorem exists_forall_conj_mem {D B : HopfIdeal k H}
    [Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H D)]
    (hD : geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H D).obj)
    (hB : HopfIdeal.IsBorelOverAlgClosed k H B) (hDB : D ≤ B) {m : H →ₐc[k] LaurentPolynomial k}
    (hDm : D.toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)
    (hm : HopfIdeal.IsBorelCandidate k H (Cocharacter.parabolicDefiningHopfIdeal m)) :
    ∃ q ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k),
      ∀ c ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k), c ∈ Cocharacter.parabolic k m →
        q * c * q⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k) := by
  -- the cocharacter `m` of the group `D`
  let E := FiniteTypeCommHopfAlgCat.quotient H D
  let p := Bialgebra.Quotient.mkBialgHom (R := k) D.toIdeal
  have hp : Function.Surjective p := Bialgebra.Quotient.mkBialgHom_surjective _
  let mE : E →ₐc[k] LaurentPolynomial k := Bialgebra.Quotient.liftBialgHom D.toIdeal m hDm
  have hmE : mE.comp p = m := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace hD
  have hC : Cocharacter.parabolicDefiningHopfIdeal mE = (Cocharacter.parabolicDefiningHopfIdeal m).map p := by
    rw [← hmE]
    exact BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective p hp mE
  -- the group `D ∩ P(m)` is smooth, connected and solvable
  have hsol : geometricallySolvablePointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient E (Cocharacter.parabolicDefiningHopfIdeal mE)).obj := by
    let C := (Cocharacter.parabolicDefiningHopfIdeal mE).comapOfSurjective p hp
    have hle : Cocharacter.parabolicDefiningHopfIdeal m ≤ C := fun x hx ↦
      HopfIdeal.mem_comapOfSurjective.mpr (hC ▸ HopfIdeal.mem_map_of_mem p hx)
    have hC' : geometricallySolvablePointsCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj C) :=
      geometricallySolvablePointsCommHopfAlgProperty_of_surjective k (CommHopfAlgCat.quotientMapOfLe H.obj hle)
        (CommHopfAlgCat.quotientMapOfLe_surjective H.obj hle) hm.geometricallySolvable
    exact (geometricallySolvablePointsCommHopfAlgProperty k).prop_of_iso
      ((CommHopfAlgCat.mkQuotient H.obj D).quotientIsoOfSurjective hp _) hC'
  have hcand : HopfIdeal.IsBorelCandidate k E (Cocharacter.parabolicDefiningHopfIdeal mE) :=
    .mk (BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal mE)
      mE.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal hsol
  -- so it is contained in a conjugate of the Borel subgroup `B` of `D`
  obtain ⟨q, hq⟩ := (hB.map_of_le hDB).exists_le_conjugate_of_isBorelCandidate hcand
  refine ⟨CommHopfAlgCat.quotientPointsHom H.obj D (CommAlgCat.of k k) q,
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ _, fun c hc hcm ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hc
  have hmem (J : HopfIdeal k H) (y : WithConv (E →ₐ[k] k)) :
      y ∈ CommHopfAlgCat.quotientPointsSubgroup E.obj (J.map p) (CommAlgCat.of k k) ↔
        CommHopfAlgCat.quotientPointsHom H.obj D (CommAlgCat.of k k) y ∈
          CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k) :=
    CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient (CommHopfAlgCat.mkQuotient H.obj D) rfl J
      (CommAlgCat.of k k) y
  have hcC : c ∈ CommHopfAlgCat.quotientPointsSubgroup E.obj (Cocharacter.parabolicDefiningHopfIdeal mE)
      (CommAlgCat.of k k) := by
    rw [hC, hmem]
    exact (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal m).ge hcm
  have h := CommHopfAlgCat.quotientPointsSubgroup_le_of_le E.obj hq _
    ((CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff _ q c).mpr hcC)
  rw [hmem, map_mul, map_mul, map_inv] at h
  exact h

variable [IsAlgClosed k] [Algebra.Smooth k H] {l : H →ₐc[k] LaurentPolynomial k}
  (hl : HopfIdeal.IsMaximalTorus k H.obj (Cocharacter.leviDefiningHopfIdeal l))
  (hB : HopfIdeal.IsBorelOverAlgClosed k H (Cocharacter.parabolicDefiningHopfIdeal l))
  (hB' : HopfIdeal.IsBorelCandidate k H (Cocharacter.parabolicDefiningHopfIdeal l.oppositeCocharacter))
  {f : H} (hf : Coalgebra.counit (R := k) f = 1)
  (hN : ∀ w : WithConv (H →ₐ[k] k), (Cocharacter.leviDefiningHopfIdeal l).conjugate w =
    Cocharacter.leviDefiningHopfIdeal l → w.ofConv f ≠ 0 → w ∈ Cocharacter.parabolic k l)

include hl hB hB' hf hN

/-- Let `l` be a cocharacter of a smooth group `G` over an algebraically closed field, such that `Z(l)` is a maximal
torus, `P(l)` is a Borel subgroup, and `P(-l)` is smooth, connected and solvable. Let `f` be a function on `G` with
`f 1 = 1` that is multiplicative for the right translations by `P(l)`, and that vanishes at the elements of the
normalizer of `Z(l)` outside `P(l)`. Then no element of `U(-l)` other than `1` fixes `f` by right translation. -/
theorem eq_one_of_mem_unipotent_of_apply_mul_eq
    (hfP : ∀ p ∈ Cocharacter.parabolic k l, ∀ g : WithConv (H →ₐ[k] k),
      (g * p).ofConv f = g.ofConv f * p.ofConv f)
    {n : WithConv (H →ₐ[k] k)} (hn : n ∈ Cocharacter.unipotent k l.oppositeCocharacter)
    (hnf : ∀ g : WithConv (H →ₐ[k] k), (g * n).ofConv f = g.ofConv f) : n = 1 := by
  -- the points along which `f` is multiplicative form a closed subgroup `Q` with the ideal `J`; it contains `P(l)`, `n`
  let Q := multiplicativePoints hf
  let J := HopfIdeal.vanishingIdeal Q
  have hJQ : CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k) ≤ Q :=
    quotientPointsSubgroup_vanishingIdeal_multiplicativePoints_le hf
  have hQJ : Q ≤ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k) :=
    HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Q
  have hPQ : Cocharacter.parabolic k l ≤ Q := fun p hp ↦ (mem_multiplicativePoints hf).mpr (hfP p hp)
  have hnQ : n ∈ Q := (mem_multiplicativePoints hf).mpr fun g ↦ by
    have h := hnf 1
    rw [one_mul, AlgHom.convOne_apply, hf, map_one] at h
    rw [hnf, h, mul_one]
  have hJB : J ≤ Cocharacter.parabolicDefiningHopfIdeal l := by
    have : IsReduced (CommHopfAlgCat.quotient H.obj (Cocharacter.parabolicDefiningHopfIdeal l)) :=
      isReduced_of_smooth k (H ⧸ (Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) ?_
    exact (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal l).le.trans (hPQ.trans hQJ)
  -- the identity component `D` of `Q` contains `P(l)`, and also `n`, because `Q ∩ U(-l)` is connected
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H J) := HopfIdeal.isReduced_quotient_vanishingIdeal Q
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H J) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  let D := J.identityComponent
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H D) := J.smooth_identityComponent
  have hDB : D ≤ Cocharacter.parabolicDefiningHopfIdeal l :=
    HopfIdeal.identityComponent_le_of_le hJB
      ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hB).2.prop.geometricallyConnected
  have hDl : D ≤ Cocharacter.leviDefiningHopfIdeal l :=
    hDB.trans (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)
  have hker {I : HopfIdeal k H} (hI : I ≤ Cocharacter.leviDefiningHopfIdeal l) :
      I.toIdeal ≤ RingHom.ker l.oppositeCocharacter.toAlgHom.toRingHom := by
    rw [← Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter] at hI
    exact (HopfIdeal.toIdeal_le_toIdeal.mpr hI).trans l.oppositeCocharacter.leviDefiningHopfIdeal_le_ker
  have hnD : n ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj D (CommAlgCat.of k k) := by
    have hJU : D ≤ J ⊔ l.oppositeCocharacter.unipotentDefiningHopfIdeal :=
      HopfIdeal.identityComponent_le_of_le le_sup_left
        (Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_of_isCocharacterStable le_sup_right
          ((HopfIdeal.isCocharacterStable_of_le_ker (hker
            (hJB.trans (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)))).sup
            HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal))
    refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hJU _ ?_
    rw [CommHopfAlgCat.quotientPointsSubgroup_sup]
    exact ⟨hQJ hnQ, (BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal _).ge hn⟩
  -- the group `D ∩ P(-l)` is contained in `q⁻¹ P(l) q` for some `q` in `D`
  obtain ⟨q, hq, hqc⟩ := exists_forall_conj_mem J.geometricallyConnected_identityComponent hB hDB (hker hDl) hB'
  have hqQ : q ∈ Q := hJQ (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj J.le_identityComponent _ hq)
  -- so the two Borel subgroups `P(l)` and `q⁻¹ P(l) q` contain the maximal torus `Z(l)`
  have hZ : (Cocharacter.parabolicDefiningHopfIdeal l).conjugate q⁻¹ ≤ Cocharacter.leviDefiningHopfIdeal l := by
    have : IsReduced (CommHopfAlgCat.quotient H.obj (Cocharacter.leviDefiningHopfIdeal l)) :=
      isReduced_of_smooth k (H ⧸ (Cocharacter.leviDefiningHopfIdeal l).toIdeal)
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) fun s hs ↦ ?_
    refine (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff _ q s).mp ?_
    rw [HopfIdeal.conjugate_conjugate_inv]
    refine hqc s (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hDl _ hs) (Cocharacter.levi_le_parabolic ?_)
    rw [Cocharacter.levi_oppositeCocharacter]
    exact (Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of k k)).le hs
  -- hence `q⁻¹` lies in `w P(l)` for some `w` in the normalizer of `Z(l)`, and `w` lies in `P(l)`
  obtain ⟨w, hw, hwq⟩ := hl.exists_mem_stabilizer_smul_mk_eq (g₁ := 1) (g₂ := q⁻¹)
    ((HopfIdeal.conjugate_one _).trans_le (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)) hZ
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at hwq
  replace hwq := (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal l).le hwq
  have hwQ : w ∈ Q := by
    have h : w = q⁻¹ * (w⁻¹ * q⁻¹)⁻¹ := by group
    rw [h]
    exact Q.mul_mem (Q.inv_mem hqQ) (Q.inv_mem (hPQ hwq))
  have hwP : w ∈ Cocharacter.parabolic k l :=
    hN w (HopfIdeal.smul_eq_conjugate w _ ▸ hw) (ofConv_ne_zero_of_mem_multiplicativePoints hf hwQ)
  have hqP : q ∈ Cocharacter.parabolic k l := by
    have h : q = (w * (w⁻¹ * q⁻¹))⁻¹ := by group
    rw [h]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hwP hwq)
  -- it follows that `n` lies in `P(l) ∩ U(-l)`, which is trivial
  have hnP : n ∈ Cocharacter.parabolic k l := by
    have h₁ := (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal l).le
      (hqc n hnD (Cocharacter.unipotent_le_parabolic hn))
    have h : n = q⁻¹ * (q * n * q⁻¹) * q := by group
    rw [h]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hqP) h₁) hqP
  have hdis := Cocharacter.disjoint_unipotent_parabolic_oppositeCocharacter (A := k) l.oppositeCocharacter
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hdis
  exact Subgroup.disjoint_def.mp hdis hn hnP

/-- The version of `eq_one_of_mem_unipotent_of_apply_mul_eq` for left translations: if `f` is multiplicative for the
left translations by `P(l)` and vanishes at the elements of the normalizer of `Z(l)` outside `P(l)`, then no element of
`U(-l)` other than `1` fixes `f` by left translation. -/
theorem eq_one_of_mem_unipotent_of_mul_apply_eq
    (hfP : ∀ p ∈ Cocharacter.parabolic k l, ∀ g : WithConv (H →ₐ[k] k),
      (p * g).ofConv f = p.ofConv f * g.ofConv f)
    {n : WithConv (H →ₐ[k] k)} (hn : n ∈ Cocharacter.unipotent k l.oppositeCocharacter)
    (hnf : ∀ g : WithConv (H →ₐ[k] k), (n * g).ofConv f = g.ofConv f) : n = 1 := by
  -- pass to the function `g ↦ f g⁻¹` and the element `n⁻¹`
  have hinv (g : WithConv (H →ₐ[k] k)) : g.ofConv (HopfAlgebra.antipode k f) = g⁻¹.ofConv f :=
    (WithConv.algHom_inv_apply g f).symm
  refine inv_eq_one.mp (eq_one_of_mem_unipotent_of_apply_mul_eq hl hB hB' (f := HopfAlgebra.antipode k f) ?_
    (fun w hw h ↦ ?_) (fun p hp g ↦ ?_) (inv_mem hn) fun g ↦ ?_)
  · rw [HopfAlgebra.counit_antipode, hf]
  · rw [hinv] at h
    refine inv_mem_iff.mp (hN w⁻¹ ?_ h)
    exact (congrArg (HopfIdeal.conjugate · w⁻¹) hw).symm.trans (HopfIdeal.conjugate_inv_conjugate _ w)
  · rw [hinv, hinv, hinv, mul_inv_rev, hfP _ (inv_mem hp), mul_comm]
  · rw [hinv, hinv, mul_inv_rev, inv_inv, hnf]

end Stabilizer

/-! ### The normalizer of the torus -/

section Weights

variable {R k H X V : Type*} [CommRing R] [Field k] [Algebra R k] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [AddCommGroup V] [Module R V] [Comodule R H V] {l : H →ₐc[R] LaurentPolynomial R}
  {π : k ⊗[R] H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}

/-- Let the cocharacter `l` be given over `k` by a cocharacter `ψ` of a diagonalizable group. The vectors in `k ⊗ V` of
a weight that is positive on `ψ` lie in the part `V⁺` of positive weight for `l`. -/
private theorem weightSpace_le_baseChange_weightFiltration (hψ : π.cocharacter ψ = l.baseChangeCocharacter k) {χ : X}
    (hχ : 0 < DiagonalizableGroup.pairing χ ψ) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) k
    DiagonalizableGroup.weightSpace (k ⊗[R] V) π.toCoalgHom χ ≤ (l.weightFiltration V 1).baseChange k := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) k
  refine (π.weightSpace_le_cocharacterWeightSpace_cocharacter (k ⊗[R] V) ψ χ).trans ?_
  rw [hψ, l.cocharacterWeightSpace_baseChange]
  exact Submodule.baseChange_mono _ (l.cocharacterWeightSpace_le_weightFiltration V (Int.add_one_le_of_lt hχ))

/-- The vectors in `k ⊗ V` of a weight that is not positive on `ψ` lie in the part `V⁻` for `l`. -/
private theorem weightSpace_le_baseChange_weightFiltration_opposite
    (hψ : π.cocharacter ψ = l.baseChangeCocharacter k) {χ : X} (hχ : DiagonalizableGroup.pairing χ ψ ≤ 0) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) k
    DiagonalizableGroup.weightSpace (k ⊗[R] V) π.toCoalgHom χ ≤
      (l.oppositeCocharacter.weightFiltration V 0).baseChange k := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) k
  refine (π.weightSpace_le_cocharacterWeightSpace_cocharacter (k ⊗[R] V) ψ χ).trans ?_
  rw [hψ, l.cocharacterWeightSpace_baseChange]
  have h := l.oppositeCocharacter.cocharacterWeightSpace_le_weightFiltration V (neg_nonneg.mpr hχ)
  rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter, neg_neg] at h
  exact Submodule.baseChange_mono _ h

variable [Module.Free R V] [Module.Finite R V]

/-- Let `w` be a point of the normalizer of the torus at which the minor of `l` in `V` does not vanish. Then `w` maps
the weights of `V` that are positive on `l` to weights that are positive on `l`. -/
private theorem pairing_pos_of_ofConv_ne_zero (hψ : π.cocharacter ψ = l.baseChangeCocharacter k)
    {w : WithConv (H →ₐ[R] k)} (hw : w.ofConv (positiveWeightMinor l V) ≠ 0) {σ : X ≃* X}
    (hσ : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom (AlgHom.baseChangePointsMulEquiv (K := k) w)⁻¹) =
      (MonoidAlgebra.domCongr k k σ).toAlgHom.comp π.toAlgHom) {χ : X}
    (hχ : letI := Comodule.baseChange (R := R) (H := H) (M := V) k
      DiagonalizableGroup.weightSpace (k ⊗[R] V) π.toCoalgHom χ ≠ ⊥) (h : 0 < DiagonalizableGroup.pairing χ ψ) :
    0 < DiagonalizableGroup.pairing (σ χ) ψ := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) k
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  by_contra! hneg
  -- otherwise `w` maps a weight vector `x` in `V⁺` to a weight vector in `V⁻`, so the block of `w` kills `x`
  have hy := DiagonalizableGroup.basePointsRepresentation_mem_weightSpace π _ σ hσ hx
  rw [Comodule.basePointsRepresentation_baseChangePointsMulEquiv] at hy
  have h₀ : positiveWeightBlock l V w x = 0 := by
    rw [positiveWeightBlock, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self,
      baseChange_positiveWeightProj_of_mem l (weightSpace_le_baseChange_weightFiltration hψ h hx),
      baseChange_positiveWeightProj_of_mem_opposite l
        (weightSpace_le_baseChange_weightFiltration_opposite hψ hneg hy), sub_self, add_zero]
  -- but the determinant of this block is not zero
  rw [ofConv_positiveWeightMinor, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det] at hw
  exact hx₀ (((Module.End.isUnit_iff _).mp hw).1 (h₀.trans (map_zero _).symm))

end Weights

section Weyl

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r) {ψ : SplitTorus.characterGroup (ULift.{u} (Fin r)) →* Multiplicative ℤ}
  (w : T.coordinateMap.hom.normalizerPoints T.surjective)

/-- If a point of the normalizer of a maximal torus maps the positive roots for `ψ` to positive roots, then it maps no
other root to a positive root, because there are finitely many roots. -/
private theorem pairing_pos_iff_of_forall
    (hw : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, 0 < DiagonalizableGroup.pairing α ψ →
      0 < DiagonalizableGroup.pairing (T.coordinateMap.hom.normalizerCharacterHom T.surjective w α) ψ)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    0 < DiagonalizableGroup.pairing (T.coordinateMap.hom.normalizerCharacterHom T.surjective w α) ψ ↔
      0 < DiagonalizableGroup.pairing α ψ := by
  let σ := T.coordinateMap.hom.normalizerCharacterHom T.surjective w
  let R := Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  have hR : σ '' R = R := Derivation.image_nontrivialAdjointWeights_normalizerCharacterHom _ T.surjective w
  let S := {α ∈ R | 0 < DiagonalizableGroup.pairing α ψ}
  have hS : S.Finite := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).subset (Set.sep_subset _ _)
  have hmap : Set.MapsTo σ S S := fun α hα ↦ ⟨hR ▸ Set.mem_image_of_mem σ hα.1, hw α hα.1 hα.2⟩
  have hbij := (hS.injOn_iff_bijOn_of_mapsTo hmap).mp σ.injective.injOn
  refine ⟨fun h ↦ ?_, hw α hα⟩
  obtain ⟨β, hβ, hβα⟩ := hbij.surjOn ⟨hR ▸ Set.mem_image_of_mem σ hα, h⟩
  exact σ.injective hβα ▸ hβ.2

/-- A point of the normalizer of a maximal torus that preserves the sets of the positive and of the negative roots for
`ψ` lies in the Borel subgroup `P(ψ)`. -/
private theorem mem_parabolic_of_forall_nonneg_iff [IsAlgClosed k] (hH : reductiveCommHopfAlgProperty k H)
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0)
    (hw : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      0 ≤ DiagonalizableGroup.pairing (T.coordinateMap.hom.normalizerCharacterHom T.surjective w α) ψ ↔
        0 ≤ DiagonalizableGroup.pairing α ψ) :
    (w : WithConv (H →ₐ[k] k)) ∈ Cocharacter.parabolic k (T.coordinateMap.hom.cocharacter ψ) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  -- `w⁻¹` normalizes `P(ψ)`
  replace hw (α) (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      0 ≤ DiagonalizableGroup.pairing α
        (ψ.comp (T.coordinateMap.hom.normalizerCharacterHom T.surjective w).toMonoidHom) ↔
          0 ≤ DiagonalizableGroup.pairing α ψ := by
    rw [← hw α hα, DiagonalizableGroup.pairing_def, DiagonalizableGroup.pairing_def]
    rfl
  have h : (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).conjugate
      ((w⁻¹ : T.coordinateMap.hom.normalizerPoints T.surjective) : WithConv (H →ₐ[k] k)) =
        Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
    rw [BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter, inv_inv]
    exact le_antisymm
      ((T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_iff _ _).mpr fun α hα ↦ (hw α hα).mpr)
      ((T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_iff _ _).mpr fun α hα ↦ (hw α hα).mp)
  -- a Borel subgroup is its own normalizer
  have h₁ := (Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal _).le
    (mem_quotientPointsSubgroup_of_conjugate_eq_self hH
      (isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH T hψ) h)
  rw [Subgroup.coe_inv] at h₁
  exact inv_mem_iff.mp h₁

end Weyl

/-! ### The geometric fibres of a reductive model -/

section Model

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}
  {l : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]} {k : Type} [Field k] [IsAlgClosed k] [Algebra 𝒪[F] k]

/-- Let `l` be a regular cocharacter of a reductive model, and let `w` be a point of a geometric fibre that normalizes
the maximal torus `Z(l)`. If the adjoint minor of `l` does not vanish at `w`, then `w` lies in `P(l)` and in `P(-l)`. -/
theorem IsRegularCocharacter.mem_parabolic_of_conjugate_eq (h𝒢 : 𝒢.IsReductive) (hl : IsRegularCocharacter 𝒢 l)
    {w : WithConv (𝒢.coord →ₐ[𝒪[F]] k)}
    (hw : (Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k)).conjugate
      (AlgHom.baseChangePointsMulEquiv (K := k) w) = Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k))
    (hf : w.ofConv (adjointMinor l) ≠ 0) :
    w ∈ Cocharacter.parabolic k l ∧ w ∈ Cocharacter.parabolic k l.oppositeCocharacter := by
  have hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord) :=
    ((reductiveCommHopfAlgPropertyOver_iff _ _).mp h𝒢.reductiveCommHopfAlgPropertyOver).2 k
  -- `l` is a cocharacter `ψ` of the maximal torus `T = Z(l)` that is nonzero on every root
  obtain ⟨T, hT⟩ := HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus (hl k)
  replace hT := hT.trans (Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal l)
  obtain ⟨ψ, hψ, hα⟩ := exists_cocharacter_eq_of_definingIdeal_eq hH T hT
  -- `w` acts on the characters of `T` by an automorphism that permutes the roots
  let g : T.coordinateMap.hom.normalizerPoints T.surjective :=
    ⟨AlgHom.baseChangePointsMulEquiv (K := k) w, (BialgHom.mem_normalizerPoints _ T.surjective _).mpr (by
      rw [← T.definingIdeal_eq_kerOfSurjective, hT]
      exact hw)⟩
  have hg := T.coordinateMap.hom.normalizerCharacterHom_comp T.surjective g
  have hgα {α} (h : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
    hα _ ((Derivation.mem_nontrivialAdjointWeights_apply_iff _ _ _ hg α).mpr h)
  -- as the minor does not vanish at `w`, a root is positive if and only if its image is positive
  have hpos {α} (h : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      0 < DiagonalizableGroup.pairing (T.coordinateMap.hom.normalizerCharacterHom T.surjective g α) ψ ↔
        0 < DiagonalizableGroup.pairing α ψ := by
    let _ := Derivation.adjointComodule (R := 𝒪[F]) (H := 𝒢.coord)
    refine pairing_pos_iff_of_forall T g (fun α h h₀ ↦ ?_) h
    refine pairing_pos_of_ofConv_ne_zero hψ hf hg (fun h₁ ↦ ?_) h₀
    refine ((Derivation.mem_nontrivialAdjointWeights ..).mp h).2 ?_
    rw [Derivation.adjointWeightSpace_eq_map_weightSpace, h₁, Submodule.map_bot]
  rw [← Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff (S := k) l,
    ← Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff (S := k) l.oppositeCocharacter,
    baseChangeCocharacter_oppositeCocharacter, ← hψ, ← BialgHom.cocharacter_inv]
  refine ⟨mem_parabolic_of_forall_nonneg_iff T g hH hα fun α h ↦ ?_,
    mem_parabolic_of_forall_nonneg_iff T g hH (fun α h ↦ ?_) fun α h ↦ ?_⟩
  · have h₁ := hα α h
    have h₂ := hgα h
    have h₃ := hpos h
    omega
  · simpa using hα α h
  · have h₁ := hα α h
    have h₂ := hgα h
    have h₃ := hpos h
    simp only [DiagonalizableGroup.pairing_inv_right]
    omega

/-- The value of `1 ⊗ a` at the base change of a point is the value of `a` at the point. -/
private theorem ofConv_baseChangePointsMulEquiv_one_tmul {R H k : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing k] [Algebra R k] (g : WithConv (H →ₐ[R] k)) (a : H) :
    (AlgHom.baseChangePointsMulEquiv (K := k) g).ofConv (1 ⊗ₜ[R] a) = g.ofConv a := by
  rw [AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul, one_smul]

/-- The base change to `k` of the adjoint minor has the value `1` at the identity. -/
private theorem counit_one_tmul_adjointMinor (l : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]) (k : Type) [Field k]
    [Algebra 𝒪[F] k] : Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[𝒪[F]] adjointMinor l) = 1 := by
  rw [TensorProduct.counit_tmul, counit_adjointMinor, one_smul, Bialgebra.counit_one]

/-- The hypotheses of `eq_one_of_mem_unipotent_of_apply_mul_eq` on the torus and on the two Borel subgroups, for the
base change to `k` of a regular cocharacter of a reductive model. -/
private theorem IsRegularCocharacter.isMaximalTorus_isBorelOverAlgClosed (h𝒢 : 𝒢.IsReductive)
    (hl : IsRegularCocharacter 𝒢 l) :
    HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord).obj
        (Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k)) ∧
      HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord)
        (Cocharacter.parabolicDefiningHopfIdeal (l.baseChangeCocharacter k)) ∧
      HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord)
        (Cocharacter.parabolicDefiningHopfIdeal (l.baseChangeCocharacter k).oppositeCocharacter) := by
  have h₀ := hl k
  have h₁ := hl.isBorelOverAlgClosed h𝒢 k
  have h₂ := hl.oppositeCocharacter.isBorelOverAlgClosed h𝒢 k
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at h₀
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at h₁ h₂
  rw [baseChangeCocharacter_oppositeCocharacter] at h₂
  exact ⟨h₀, h₁, h₂⟩

/-- **The adjoint minor of a regular cocharacter is faithful for right translations.** Let `l` be a regular cocharacter
of a reductive model over the valuation ring of a local field. On every geometric fibre, no point of `U(-l)` other than
`1` fixes the adjoint minor of `l` by right translation. -/
theorem IsRegularCocharacter.eq_one_of_apply_mul_adjointMinor_eq (h𝒢 : 𝒢.IsReductive) (hl : IsRegularCocharacter 𝒢 l)
    {n : WithConv (𝒢.coord →ₐ[𝒪[F]] k)} (hn : n ∈ Cocharacter.unipotent k l.oppositeCocharacter)
    (hnf : ∀ g : WithConv (𝒢.coord →ₐ[𝒪[F]] k), (g * n).ofConv (adjointMinor l) = g.ofConv (adjointMinor l)) :
    n = 1 := by
  have := 𝒢.smooth
  obtain ⟨hS, hB, hB'⟩ := hl.isMaximalTorus_isBorelOverAlgClosed (k := k) h𝒢
  refine (AlgHom.baseChangePointsMulEquiv (K := k)).injective (Eq.trans ?_ (map_one _).symm)
  refine eq_one_of_mem_unipotent_of_apply_mul_eq hS hB ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hB').2.prop
    (counit_one_tmul_adjointMinor l k) (fun w hw h ↦ ?_) (fun p hp g ↦ ?_) ?_ fun g ↦ ?_
  · obtain ⟨w, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective w
    rw [ofConv_baseChangePointsMulEquiv_one_tmul] at h
    exact (Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff (S := k) l _).mpr
      (hl.mem_parabolic_of_conjugate_eq h𝒢 hw h).1
  · obtain ⟨p, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective p
    obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective g
    rw [Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff] at hp
    simp only [← map_mul, ofConv_baseChangePointsMulEquiv_one_tmul]
    exact ofConv_mul_adjointMinor l hp g
  · rw [← baseChangeCocharacter_oppositeCocharacter]
    exact (Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff (S := k) _ _).mpr hn
  · obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective g
    rw [← map_mul, ofConv_baseChangePointsMulEquiv_one_tmul, ofConv_baseChangePointsMulEquiv_one_tmul, hnf]

/-- **The adjoint minor of a regular cocharacter is faithful for left translations.** Let `l` be a regular cocharacter
of a reductive model over the valuation ring of a local field. On every geometric fibre, no point of `U(l)` other than
`1` fixes the adjoint minor of `l` by left translation. -/
theorem IsRegularCocharacter.eq_one_of_mul_apply_adjointMinor_eq (h𝒢 : 𝒢.IsReductive) (hl : IsRegularCocharacter 𝒢 l)
    {u : WithConv (𝒢.coord →ₐ[𝒪[F]] k)} (hu : u ∈ Cocharacter.unipotent k l)
    (huf : ∀ g : WithConv (𝒢.coord →ₐ[𝒪[F]] k), (u * g).ofConv (adjointMinor l) = g.ofConv (adjointMinor l)) :
    u = 1 := by
  have := 𝒢.smooth
  obtain ⟨hS, hB, hB'⟩ := hl.isMaximalTorus_isBorelOverAlgClosed (k := k) h𝒢
  -- apply the theorem for left translations to the cocharacter `-l`
  rw [← Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter] at hS
  rw [← BialgHom.oppositeCocharacter_oppositeCocharacter (l.baseChangeCocharacter k)] at hB
  refine (AlgHom.baseChangePointsMulEquiv (K := k)).injective (Eq.trans ?_ (map_one _).symm)
  refine eq_one_of_mem_unipotent_of_mul_apply_eq hS hB' ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hB).2.prop
    (counit_one_tmul_adjointMinor l k) (fun w hw h ↦ ?_) (fun p hp g ↦ ?_) ?_ fun g ↦ ?_
  · obtain ⟨w, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective w
    rw [Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter] at hw
    rw [ofConv_baseChangePointsMulEquiv_one_tmul] at h
    rw [← baseChangeCocharacter_oppositeCocharacter]
    exact (Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff (S := k) l.oppositeCocharacter _).mpr
      (hl.mem_parabolic_of_conjugate_eq h𝒢 hw h).2
  · obtain ⟨p, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective p
    obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective g
    rw [← baseChangeCocharacter_oppositeCocharacter, Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff] at hp
    simp only [← map_mul, ofConv_baseChangePointsMulEquiv_one_tmul]
    exact ofConv_mul_adjointMinor_of_mem_opposite l hp g
  · rw [BialgHom.oppositeCocharacter_oppositeCocharacter]
    exact (Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff (S := k) _ _).mpr hu
  · obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := k)).surjective g
    rw [← map_mul, ofConv_baseChangePointsMulEquiv_one_tmul, ofConv_baseChangePointsMulEquiv_one_tmul, huf]

end Model

end Functoriality
