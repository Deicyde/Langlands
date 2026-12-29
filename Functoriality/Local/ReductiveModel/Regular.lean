/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
import Functoriality.Group.MaximalTorus.Cocharacter
import Functoriality.Group.RootSpaces.Borel
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Borel subgroups from regular cocharacters

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field `F`, and let `ψ` be a regular cocharacter
of `𝒢`: its centralizer `Z(ψ)` is a maximal torus on every geometric fibre. Then no root pairs to zero with `ψ`, so
`P(ψ)` is a Borel subgroup on every geometric fibre. In particular `P(ψ)` is a Borel subgroup of the generic fibre over
`F`, and `Z(ψ)` is a torus over `F` that is a maximal torus over the algebraic closure.

* `IsRegularCocharacter.isBorelOverAlgClosed`: `P(ψ)` is a Borel subgroup on every geometric fibre.
* `IsRegularCocharacter.isBorelOver`: `P(ψ)` is a Borel subgroup of the generic fibre over `F`.
* `IsRegularCocharacter.isMaximalTorus_generic`: `Z(ψ)` is a maximal torus of the generic fibre over the algebraic
  closure of `F`.
* `IsRegularCocharacter.mul_comm_of_mem_levi`: the group `Z(ψ)(F)` is commutative.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

/-! ### Transport of tori to the generic fibre -/

/-- A maximal torus on a geometric fibre of a group is a maximal torus on the same fibre of a base change of it. -/
private theorem isMaximalTorus_baseChange_baseChange {R E k : Type} [CommRing R] [CommRing E] [Algebra R E] [Field k]
    [Algebra R k] [Algebra E k] [IsScalarTower R E k] (A : FiniteTypeCommHopfAlgCat.{0, 0} R) {I : HopfIdeal R A}
    (h : HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.baseChange (K := k) A).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I)) :
    HopfIdeal.IsMaximalTorus k
      (FiniteTypeCommHopfAlgCat.baseChange (K := k) (FiniteTypeCommHopfAlgCat.baseChange (K := E) A)).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (CommHopfAlgCat.baseChangeHopfIdeal (K := E) I)) := by
  rw [FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := E) R k A I]
  exact h.comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) R k A)

/-- An isomorphism of groups preserves maximal tori on the geometric fibres. -/
private theorem isMaximalTorus_baseChange_comapOfSurjective {K k : Type} [CommRing K] [Field k] [Algebra K k]
    {H L : FiniteTypeCommHopfAlgCat.{0, 0} K} (e : H ≅ L) {I : HopfIdeal K L}
    (h : HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.baseChange (K := k) L).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I))
    (he : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) :
    HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k)
        (I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) he)) := by
  have h₁ := h.comapOfIso ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := k)).mapIso e)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective (K := k) I e.hom.hom he]
  exact h₁

/-- If `Z(l)` is commutative over an extension field, that is, if its coordinate ring is cocommutative there, then the
group `Z(l)(F)` is commutative. -/
private theorem mul_comm_of_mem_levi_of_isCocomm {F k A : Type} [Field F] [Field k] [Algebra F k] [CommRing A]
    [HopfAlgebra F A] {l : A →ₐc[F] LaurentPolynomial F}
    (hc : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of k (k ⊗[F] A))
      (Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k)))) {s t : WithConv (A →ₐ[F] F)}
    (hs : s ∈ Cocharacter.levi F l) (ht : t ∈ Cocharacter.levi F l) : s * t = t * s := by
  have hmem {g : WithConv (A →ₐ[F] F)} (hg : g ∈ Cocharacter.levi F l) :
      AlgHom.baseChangePointsMulEquiv (K := k) (AlgHom.mapValue (Algebra.ofId F k) g) ∈
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k (k ⊗[F] A))
          (Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k)) (CommAlgCat.of k k) := by
    rw [Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
    exact (Cocharacter.baseChangePointsMulEquiv_mem_levi_iff l _).mpr
      (Subgroup.mem_comap.mp (Cocharacter.levi_le_comap (Algebra.ofId F k) hg))
  have : IsMulCommutative (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k (k ⊗[F] A))
      (Cocharacter.leviDefiningHopfIdeal (l.baseChangeCocharacter k)) (CommAlgCat.of k k)) :=
    CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup _ _ _
  have h := setLike_mul_comm (hmem hs) (hmem ht)
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  exact AlgHom.mapValue_injective (algebraMap F k).injective (MulEquiv.injective _ h)

/-! ### Regular cocharacters -/

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}

/-- For a regular cocharacter `ψ`, the centralizer `Z(ψ)` in the generic fibre is a maximal torus over the algebraic
closure of `F`. -/
theorem IsRegularCocharacter.isMaximalTorus_generic (hψ : IsRegularCocharacter 𝒢 ψ) :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F)
        (Cocharacter.leviDefiningHopfIdeal (genericCocharacter 𝒢 ψ))) := by
  rw [leviDefiningHopfIdeal_genericCocharacter]
  exact isMaximalTorus_baseChange_comapOfSurjective 𝒢.genericFiberIso.symm
    (isMaximalTorus_baseChange_baseChange 𝒢.coord (hψ (AlgebraicClosure F))) _

/-- For a regular cocharacter `ψ` the group `Z(ψ)(F)` is commutative. -/
theorem IsRegularCocharacter.mul_comm_of_mem_levi (hψ : IsRegularCocharacter 𝒢 ψ) {s t : WithConv (H →ₐ[F] F)}
    (hs : s ∈ Cocharacter.levi F (genericCocharacter 𝒢 ψ)) (ht : t ∈ Cocharacter.levi F (genericCocharacter 𝒢 ψ)) :
    s * t = t * s := by
  -- over the algebraic closure `Z(ψ)` is a torus
  have hc := hψ.isMaximalTorus_generic.torus.isCocomm
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at hc
  exact mul_comm_of_mem_levi_of_isCocomm hc hs ht

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **A regular cocharacter of a reductive model gives a Borel subgroup on every geometric fibre.** -/
theorem IsRegularCocharacter.isBorelOverAlgClosed (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) (k : Type)
    [Field k] [IsAlgClosed k] [Algebra 𝒪[F] k] :
    HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (Cocharacter.parabolicDefiningHopfIdeal ψ)) := by
  have hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord) :=
    ((reductiveCommHopfAlgPropertyOver_iff _ _).mp h𝒢.reductiveCommHopfAlgPropertyOver).2 k
  -- `ψ` is a cocharacter of the maximal torus `T = Z(ψ)` that is nonzero on every root
  obtain ⟨T, hT⟩ := HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus (hψ k)
  obtain ⟨ψ', hψ', hα⟩ := exists_cocharacter_eq_of_definingIdeal_eq hH T
    (hT.trans (Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal ψ))
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal, ← hψ']
  exact isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH T hα

/-- **A regular cocharacter of a reductive model gives a Borel subgroup of the generic fibre over `F`.** -/
theorem IsRegularCocharacter.isBorelOver (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) :
    (Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 ψ)).IsBorelOver F H.obj := by
  have := 𝒢.smooth
  -- `P(ψ)` is a Borel subgroup of the model over `𝒪[F]`
  have h : (Cocharacter.parabolicDefiningHopfIdeal ψ).IsBorelOver 𝒪[F] 𝒢.coord.obj :=
    .mk (inferInstanceAs (Algebra.Smooth 𝒪[F] (𝒢.coord ⧸ (Cocharacter.parabolicDefiningHopfIdeal ψ).toIdeal)))
      fun k _ _ _ ↦ hψ.isBorelOverAlgClosed h𝒢 k
  rw [parabolicDefiningHopfIdeal_genericCocharacter]
  let e : H.obj ≅ CommHopfAlgCat.baseChange (K := F) 𝒢.coord.obj :=
    (ObjectProperty.ι _).mapIso 𝒢.genericFiberIso.symm
  exact (h.baseChange F).comapOfIso e

end Functoriality
