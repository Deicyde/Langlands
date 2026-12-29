/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicPoints
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Inclusions between parabolic subgroups

Let `Q ≤ P` be parabolic subgroups of an algebraic group `G` over a field `F`, given by cocharacters as in
`Functoriality.Group.Parabolic`, with the groups `N_Q` and `N_P`. For connected reductive `G` one has `N_P ≤ N_Q`: the
larger the parabolic subgroup, the smaller its unipotent radical. This file proves this inclusion for smooth `G` under
two hypotheses on `Q`, and it proves that maximal proper parabolic subgroups exist. The application is that cusp forms
have to be tested only on maximal parabolic subgroups; see `Functoriality.Automorphic.CuspForm`.

* `ParabolicSubgroup.unipotentIdeal_le_of_le`: if `Q ≤ P`, if `Q` contains a Borel subgroup of `G` over the algebraic
  closure of `F`, and if the unipotent radical of the Levi quotient of `Q` is trivial, then `N_P ≤ N_Q`. The first
  condition gives `N_P ≤ Q`, because a Borel subgroup of `P` contains every smooth connected normal unipotent subgroup
  of `P`. By the second condition `N_Q` is the unipotent radical of `Q`, and so it contains the smooth connected normal
  unipotent subgroup `N_P` of `Q`.
* `ParabolicSubgroup.exists_le_maximal`: if `G` is smooth and connected, then every proper parabolic subgroup is
  contained in a maximal one.

In terms of functions the inclusions are reversed: `N_P ≤ N_Q` says that the Hopf ideal of `N_Q` is contained in the
Hopf ideal of `N_P`.

For connected reductive `G` the two hypotheses on `Q` hold for every parabolic subgroup, but this is a theorem that is
not proved in general here or in TauCeti. For `GL_n` it is proved in `Functoriality.Group.ParabolicGL`
(`ParabolicSubgroup.isParabolicOver_ideal_generalLinear`, `ParabolicSubgroup.reductive_levi_generalLinear`).

For other groups neither of the hypotheses can be omitted. For example, let `G` be the semidirect product `𝔾ₐ ⋊ 𝔾ₘ` for
the action by scaling, and let `λ` be the cocharacter `t ↦ (0, t)`. Then `λ` gives `P = G` with `N = 𝔾ₐ`. The trivial
cocharacter gives `Q = G` with trivial `N`; here the unipotent radical of the Levi quotient `G` is not trivial. And
`λ⁻¹` gives `Q = 𝔾ₘ` with trivial `N`; this group does not contain a Borel subgroup of `G`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapters 13 and 17.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

namespace ParabolicSubgroup

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {P Q : ParabolicSubgroup G}

/-! ### The groups `N` and their points -/

/-- If the algebraic group `N_P` is contained in `N_Q`, then this holds for the points. -/
theorem unipotentPoints_le_unipotentPoints (h : Q.unipotentIdeal ≤ P.unipotentIdeal) (A : Type) [CommRing A]
    [Algebra F A] : P.unipotentPoints A ≤ Q.unipotentPoints A :=
  fun _ hx ↦ Q.mem_unipotentPoints_iff.2 fun a ha ↦ P.mem_unipotentPoints_iff.1 hx a (h ha)

/-- The algebraic group `N_P` is contained in `N_Q` exactly when this holds for the points in all `F`-algebras. -/
theorem unipotentIdeal_le_iff_unipotentPoints_le : Q.unipotentIdeal ≤ P.unipotentIdeal ↔
    ∀ (A : Type) [CommRing A] [Algebra F A], P.unipotentPoints A ≤ Q.unipotentPoints A := by
  refine ⟨fun h A _ _ ↦ unipotentPoints_le_unipotentPoints h A, fun h ↦ ?_⟩
  refine (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := G.obj) _ _).2 fun A ↦ ?_
  have := h A
  rwa [unipotentPoints, unipotentPoints, ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    ← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at this

/-! ### The groups `N` of two parabolic subgroups `Q ≤ P` -/

/-- Over an algebraically closed field, a Borel subgroup of `G` that is contained in `P` contains `N`. -/
private theorem le_unipotentIdeal_of_isBorelOverAlgClosed [Algebra.Smooth F G.obj] {B : HopfIdeal F G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed F G B) (h : P.ideal ≤ B) : B ≤ P.unipotentIdeal := by
  -- `B` is a Borel subgroup of `P`, and `N` is a smooth connected solvable normal subgroup of `P`
  have hN := (BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic
    (H := G) P.cocharacter).isSolvableRadicalCandidate.le_of_minimal_isBorelCandidate
      ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).1 (hB.map_of_le h)).2
  have := HopfIdeal.comapOfSurjective_mono _ (CommHopfAlgCat.mkQuotient_surjective G.obj P.ideal) hN
  exact (HopfIdeal.comapOfSurjective_map_mkBialgHom h).ge.trans
    (this.trans (HopfIdeal.comapOfSurjective_map_mkBialgHom P.ideal_le_unipotentIdeal).le)

/-- If `Q ≤ P`, then the group `N` of `P` is contained in `Q`, for smooth `G`, if `Q` contains a Borel subgroup over the
algebraic closure of `F`. -/
private theorem ideal_le_unipotentIdeal_of_le [Algebra.Smooth F G.obj] (hQ : HopfIdeal.IsParabolicOver F G.obj Q.ideal)
    (h : Q ≤ P) : Q.ideal ≤ P.unipotentIdeal := by
  let K := AlgebraicClosure F
  -- over `K` the group `Q` contains a Borel subgroup `B`, and `B` contains the group `N` of `P`
  obtain ⟨B, hB, hQB⟩ := (hQ.geometricFiber K).exists_le_isBorelOverAlgClosed
  let PK : ParabolicSubgroup (FiniteTypeCommHopfAlgCat.baseChange (K := K) G) :=
    ⟨P.cocharacter.baseChangeCocharacter K⟩
  have hPK : CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.ideal = PK.ideal :=
    Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal (S := K) (H := G.obj) P.cocharacter
  have : Algebra.Smooth K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj :=
    inferInstanceAs (Algebra.Smooth K (TensorProduct F K G.obj))
  have hN := PK.le_unipotentIdeal_of_isBorelOverAlgClosed hB
    (hPK.symm.trans_le ((CommHopfAlgCat.baseChangeHopfIdeal_mono (le_def.1 h)).trans hQB))
  -- the inclusion descends to `F`
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K) _ _).1 <| hQB.trans <| hN.trans_eq
    (Cocharacter.baseChangeHopfIdeal_unipotentDefiningHopfIdeal (S := K) (H := G.obj) P.cocharacter).symm

/-- **If `Q ≤ P`, then the group `N` of `P` is contained in the group `N` of `Q`**, for smooth `G`, if `Q` contains a
Borel subgroup over the algebraic closure of `F` and the unipotent radical of the Levi quotient of `Q` is trivial. -/
theorem unipotentIdeal_le_of_le [Algebra.Smooth F G.obj] (hQ : HopfIdeal.IsParabolicOver F G.obj Q.ideal)
    (hM : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q.levi = HopfIdeal.augmentation F Q.levi.obj)
    (h : Q ≤ P) : Q.unipotentIdeal ≤ P.unipotentIdeal := by
  have hle := ideal_le_unipotentIdeal_of_le hQ h
  -- `N_P` is normal in `Q`, because it is normal in `P`
  have hnormal : (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj Q.ideal).hom).IsNormal := by
    have hmap : (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom).map
        (CommHopfAlgCat.quotientMapOfLe G.obj (le_def.1 h)).hom =
          P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj Q.ideal).hom := by
      rw [HopfIdeal.map_map]
      congr 1
      exact congrArg CommHopfAlgCat.Hom.hom (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe G.obj (le_def.1 h))
    exact hmap ▸ P.isNormal_unipotentIdeal.map _
  -- so it is contained in the unipotent radical of `Q`, and this is `N_Q`
  let e := (CommHopfAlgCat.mkQuotient G.obj Q.ideal).quotientIsoQuotientQuotient rfl hle
  have hN : HopfIdeal.IsUnipotentRadicalCandidate Q.group
      (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj Q.ideal).hom) :=
    .mk hnormal ((geometricallyConnectedCommHopfAlgProperty F).prop_of_iso e P.geometricallyConnected_unipotent)
      ((smoothUnipotentCommHopfAlgProperty F).prop_of_iso (ObjectProperty.isoMk _ e) P.smoothUnipotent_unipotent)
  rw [← Q.unipotentRadical_ideal_eq_iff.2 hM, HopfIdeal.unipotentRadical_def]
  exact (HopfIdeal.comapOfSurjective_mono _ (CommHopfAlgCat.mkQuotient_surjective G.obj Q.ideal)
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le _ _ hN)).trans
      (HopfIdeal.comapOfSurjective_map_mkBialgHom hle).le

/-! ### Maximal parabolic subgroups -/

/-- For smooth connected `G` the Hopf ideal of a parabolic subgroup is a prime ideal. -/
private theorem isPrime_ideal [Algebra.Smooth F G.obj] [ConnectedSpace (PrimeSpectrum G.obj)]
    (P : ParabolicSubgroup G) : P.ideal.toIdeal.IsPrime := by
  have : Algebra.Smooth F P.group.obj := P.smooth_group
  have : IsReduced P.group.obj := isReduced_of_smooth F _
  have : ConnectedSpace (PrimeSpectrum P.group.obj) := P.geometricallyConnected_group.connectedSpace
  have : IsDomain P.group.obj := CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace F P.group.obj
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

/-- **Every proper parabolic subgroup is contained in a maximal one**, for smooth connected `G`. -/
theorem exists_le_maximal [Algebra.Smooth F G.obj] [ConnectedSpace (PrimeSpectrum G.obj)] (hQ : Q < ⊤) :
    ∃ P : ParabolicSubgroup G, Q ≤ P ∧ Maximal (· < ⊤) P := by
  have : IsNoetherianRing G.obj := Algebra.FiniteType.isNoetherianRing F G.obj
  -- take a subgroup for which the height of the prime ideal is minimal
  obtain ⟨P, ⟨hQP, hP⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun P : ParabolicSubgroup G ↦ Q ≤ P ∧ P < ⊤)
    (fun P ↦ P.ideal.toIdeal.height) ⟨Q, le_rfl, hQ⟩
  refine ⟨P, hQP, hP, fun P' hP' hle ↦ ?_⟩
  have := P'.isPrime_ideal
  by_contra h
  exact (hmin ⟨hQP.trans hle, hP'⟩ (Ideal.height_mono hle)).not_gt
    (Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge hle h))

end ParabolicSubgroup

end Functoriality
