/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ParabolicLevi
public import Functoriality.Group.ParabolicOrder
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Borel
import Functoriality.Group.RootSpaces.Levi
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Parabolic subgroups of a connected reductive group

Let `G` be a connected reductive group over a field `F` of arbitrary characteristic. In `Functoriality.Group.Parabolic`
a parabolic subgroup is given by a cocharacter `λ` of `G` over `F`: it is the group `P = P(λ)`, with the unipotent
subgroup `N` and the Levi quotient `M`. The definition makes sense for every algebraic group. This file proves that for
connected reductive `G` these groups have the properties that their names suggest:

* `ParabolicSubgroup.isParabolicOver_ideal`: `P` is parabolic in the sense of `TauCeti.HopfIdeal.IsParabolicOver`, that
  is, after base change to an algebraically closed field it contains a Borel subgroup.
* `ParabolicSubgroup.reductive_levi`: `M` is connected and reductive.
* `ParabolicSubgroup.unipotentRadical_ideal_of_reductive`: `N` is the unipotent radical of `P`.

So the hypotheses of some results for general `G` are satisfied:

* `ParabolicSubgroup.unipotentIdeal_le_of_le_of_reductive`: if `Q ≤ P`, then `N_P ≤ N_Q`. In particular `N` depends only
  on the subgroup `P`, and not on the cocharacter (`ParabolicSubgroup.unipotentIdeal_eq_of_ideal_eq_of_reductive`).
* `ParabolicSubgroup.isPreimage_restrictLevi_of_reductive`: if `Q ≤ P` and `M_Q` is contained in `M_P`, then `Q` is the
  preimage of a parabolic subgroup of `M_P`.

The criterion for cusp forms with maximal parabolic subgroups is in `Functoriality.Automorphic.CuspFormReductive`.

It is not proved here that every subgroup that is parabolic in the sense of TauCeti is of the form `P(λ)`.

## The proof

All three properties can be checked over an algebraically closed field `K`. There the image of `λ` is a torus, so it
lies in a maximal torus `T`, and `T` is split. So `λ` is a cocharacter of `T`
(`exists_splitMaximalTorus_cocharacter_eq`), and the structure theory for the cocharacters of `T` applies
(`Functoriality.Group.RootSpaces.Levi` and `Functoriality.Group.RootSpaces.Borel`).

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, Chapters 17 and 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998, §15.1.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

universe u

/-- Over an algebraically closed field, every cocharacter of an algebraic group is a cocharacter `ψ` of a split maximal
torus `T`. -/
theorem exists_splitMaximalTorus_cocharacter_eq {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (r : ℕ) (T : SplitMaximalTorus k H r) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      l = T.coordinateMap.hom.cocharacter ψ := by
  -- the image of `l` lies in a maximal torus
  obtain ⟨J, hJ, hJmax⟩ := HopfIdeal.exists_isMaximalTorus_le (FiniteTypeCommHopfAlgCat.of k H)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (H := FiniteTypeCommHopfAlgCat.of k H) (CommHopfAlgCat.ofHom l))
  obtain ⟨r, T, hT⟩ : ∃ (r : ℕ) (T : SplitMaximalTorus k H r), T.definingIdeal = J :=
    ⟨_, hJmax.exists_splitMaximalTorus⟩
  let π := T.coordinateMap.hom
  have hl : ∀ x ∈ (HopfIdeal.kerOfSurjective π T.surjective).toIdeal, l x = 0 := fun x hx ↦ by
    have h : x ∈ (HopfIdeal.ker l).toIdeal := hJ (hT ▸ T.definingIdeal_eq_kerOfSurjective ▸ hx)
    rwa [HopfIdeal.ker_toIdeal] at h
  -- so `l` factors through the coordinate ring of the torus
  let φ : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐc[k] LaurentPolynomial k :=
    (Bialgebra.Quotient.liftBialgHom _ l hl).comp (HopfIdeal.kerLiftBialgEquiv π T.surjective).symm.toBialgHom
  have hφ (x : H) : φ (π x) = l x := by
    change Bialgebra.Quotient.liftBialgHom _ l hl ((HopfIdeal.kerLiftBialgEquiv π T.surjective).symm (π x)) = l x
    rw [HopfIdeal.kerLiftBialgEquiv_symm_apply]
    exact Bialgebra.Quotient.liftBialgHom_mk ..
  -- and homomorphisms of group algebras come from homomorphisms of the characters
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let ψ := MonoidAlgebra.mapDomainBialgHomPreimage k (e.toBialgHom.comp φ)
  refine ⟨r, T, ψ, BialgHom.ext fun x ↦ e.injective ?_⟩
  have h := DFunLike.congr_fun (BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter π ψ) x
  rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage] at h
  exact (congrArg e (hφ x).symm).trans h.symm

namespace ParabolicSubgroup

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **The Levi quotient of a parabolic subgroup is reductive**, for a connected reductive group over any field. -/
theorem reductive_levi (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G) :
    reductiveCommHopfAlgProperty F P.levi := by
  let K := AlgebraicClosure F
  obtain ⟨r, T, ψ, h⟩ := exists_splitMaximalTorus_cocharacter_eq
    (H := (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj) (P.cocharacter.baseChangeCocharacter K)
  have h₁ := reductive_quotient_leviDefiningHopfIdeal_cocharacter (hG.baseChange (K := K)) T ψ
  have h₂ : CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.leviIdeal =
      Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) :=
    (Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal P.cocharacter).trans
      (congrArg Cocharacter.leviDefiningHopfIdeal h)
  rw [← h₂] at h₁
  exact .of_baseChange (K := K) ((reductiveCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso _)) h₁)

/-- **`P` is parabolic in the usual sense**, for a connected reductive group over any field: after base change to an
algebraically closed field it contains a Borel subgroup. -/
theorem isParabolicOver_ideal (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G) :
    HopfIdeal.IsParabolicOver F G.obj P.ideal := by
  have := hG.smooth
  refine (HopfIdeal.isParabolicOver_iff F G.obj P.ideal).2 ⟨P.smooth_group, fun K _ _ _ ↦ ?_⟩
  obtain ⟨r, T, ψ, h⟩ := exists_splitMaximalTorus_cocharacter_eq
    (H := (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj) (P.cocharacter.baseChangeCocharacter K)
  have h₁ := isParabolicOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter (hG.baseChange (K := K)) T ψ
  have h₂ : CommHopfAlgCat.baseChangeHopfIdeal (K := K) P.ideal =
      Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) :=
    (Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal P.cocharacter).trans
      (congrArg Cocharacter.parabolicDefiningHopfIdeal h)
  rwa [← h₂] at h₁

/-- **`N` is the unipotent radical of `P`**, for a connected reductive group over any field. -/
theorem unipotentRadical_ideal_of_reductive (hG : reductiveCommHopfAlgProperty F G) (P : ParabolicSubgroup G) :
    P.ideal.unipotentRadical = P.unipotentIdeal :=
  have := hG.smooth
  P.unipotentRadical_ideal (reductive_levi hG P)

variable {P Q : ParabolicSubgroup G}

/-- **If `Q ≤ P`, then `N_P ≤ N_Q`**, for a connected reductive group over any field. An inclusion of subgroups is the
reverse inclusion of their Hopf ideals. -/
theorem unipotentIdeal_le_of_le_of_reductive (hG : reductiveCommHopfAlgProperty F G) (h : Q ≤ P) :
    Q.unipotentIdeal ≤ P.unipotentIdeal :=
  have := hG.smooth
  unipotentIdeal_le_of_le (isParabolicOver_ideal hG Q)
    (reductive_levi hG Q).unipotentRadicalDefiningIdeal_eq_augmentation h

/-- The group `N` depends only on the subgroup `P` and not on the cocharacter, for a connected reductive group over any
field. -/
theorem unipotentIdeal_eq_of_ideal_eq_of_reductive (hG : reductiveCommHopfAlgProperty F G) (h : P.ideal = Q.ideal) :
    P.unipotentIdeal = Q.unipotentIdeal :=
  le_antisymm (unipotentIdeal_le_of_le_of_reductive hG h.ge) (unipotentIdeal_le_of_le_of_reductive hG h.le)

/-- **The parabolic subgroups of `G` in `P` and of the Levi quotient**, for a connected reductive group over any field. If
`Q ≤ P` and `M_Q` is contained in `M_P`, then `Q` is the preimage of the parabolic subgroup `Q ∩ M_P` of `M_P`. -/
theorem isPreimage_restrictLevi_of_reductive (hG : reductiveCommHopfAlgProperty F G)
    (hM : P.leviIdeal ≤ Q.leviIdeal) (hQ : Q ≤ P) : P.IsPreimage (P.restrictLevi Q hM) Q :=
  have := hG.smooth
  isPreimage_restrictLevi_of_isParabolicOver hM hQ (isParabolicOver_ideal hG Q)

end ParabolicSubgroup

end Functoriality
