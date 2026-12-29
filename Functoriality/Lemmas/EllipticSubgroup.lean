/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
public import TauCeti.GroupTheory.Subgroup.Elliptic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.EllipticSubgroup.Criterion
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2

/-!
# Subgroups that lie in no proper parabolic subgroup are elliptic

Let `J` be an affine group of finite type over an algebraically closed field `k` of characteristic zero, `N` a normal
closed subgroup, and `Γ` a subgroup of `J(k)`. A cocharacter `λ` of `N` defines the subgroup `P(λ)` of the points `g`
of `J` for which the limit of `λ(t) g λ(t)⁻¹` for `t → 0` exists. Let `J` and `N` be linearly reductive, and suppose
that `P(λ)` contains `Γ` only if `λ` is central in `J`. Then `Γ` is elliptic in `N(k)`: the centralizer of `Γ` in
`N(k)` is finite modulo the elements of `N(k)` that are central in `J(k)` (`isEllipticIn_of_le_parabolic`).

This is used for the image of an irreducible Langlands parameter, where `J` is the semidirect product of a reductive
group `N` with a finite group (`Functoriality.LParameter.IsIrreducible.isElliptic`). TauCeti proves the statement for
the subgroups `Γ` whose adjoint action on `Lie N` is semisimple
(`Subgroup.isEllipticIn_quotientPointsSubgroup_iff_forall_parabolic_eq_top`). Here this is not assumed.

## The proof

*First step.* Let `x` be a vector of `Lie N` that `Γ` fixes and for which `ad x` is nilpotent. Then `x` is central in
`Lie N` (`mem_center_of_isNilpotent_ad`). Otherwise the component `e` of `x` in the derived algebra is not zero, and
by the theorem of Jacobson and Morozov it belongs to an `sl₂` triple `(h, e, f)`. Such a triple has a cocharacter `λ`,
whose differential is `h`. On a faithful representation of `J` the filtration by the weights of `λ` is the monodromy
filtration of `e`. It depends on `e` only, so the points of `J` that fix `e` preserve it, and this means that they lie
in `P(λ)` (`mem_parabolic_cocharacter`). In particular `P(λ)` contains `Γ`. So `λ` is central in `J` and `[h, e] = 0`,
but `[h, e] = 2e`.

*Second step.* The centralizer `C` of `Γ` in `N` is linearly reductive
(`linearlyReductive_quotient_sup_pointCentralizer_of_le_parabolic`). Its Lie algebra consists of vectors that `Γ`
fixes, so by the first step the Lie algebra of the unipotent radical of `C` is central in `Lie N`. As `N` is linearly
reductive, the unipotent radical is trivial. This is TauCeti's argument for a semisimple action, with another first
step.

*Third step.* The centralizer `Z` of `C` in `J` is linearly reductive because `C` is. So `Z(k)` acts semisimply on
`Lie N`. It contains `Γ`, so that TauCeti's criterion applies to it and shows that it is elliptic. An element of
`N(k)` that centralizes `Γ` lies in `C(k)` and so centralizes `Z(k)`. Hence `Γ` is elliptic too.

## Main results

* `mem_parabolic_cocharacter`: the centralizer of the nilpositive element of an `sl₂` triple lies in the parabolic
  subgroup of the triple.
* `mem_center_of_isNilpotent_ad`, `linearlyReductive_quotient_sup_pointCentralizer_of_le_parabolic`,
  `isEllipticIn_of_le_parabolic`: the three steps.

## References

* D. H. Collingwood, W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Chapter 3, for the parabolic
  subgroup of a nilpotent element.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005).
* V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands elliptiques*, §1, arXiv:1811.07976.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom TauCeti.Cocharacter TauCeti.CommHopfAlgCat

namespace Functoriality

universe u

/-! ### The parabolic subgroup of a nilpotent element -/

section Sl2Triple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **The centralizer of a nilpotent element lies in a parabolic subgroup.** Let `(h, e, f)` be an `sl₂` triple in the
Lie algebra of an affine group of finite type over a field of characteristic zero, and let `λ` be its cocharacter. If
the adjoint action of the point `g` fixes `e`, then `g` lies in `P(λ)`.

*Proof.* On a faithful representation the filtration by the weights of `λ` is the monodromy filtration of `e`. So `g`
preserves it, and `P(λ)` is the stabilizer of this filtration. -/
theorem mem_parabolic_cocharacter (t : IsSl2Triple h e f) {g : WithConv (H →ₐ[k] k)}
    (hg : Derivation.adjointRepresentation k H k g e = e) : g ∈ parabolic k t.cocharacter := by
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let D := Comodule.differential (R := k) (H := H) (M := M)
  have hcomm : Comodule.basePointsRepresentation (H := H) M g ∘ₗ D e =
      D e ∘ₗ Comodule.basePointsRepresentation (H := H) M g := by
    have h₁ := Comodule.basePointsRepresentation_mul_differential (M := M) g e
    rw [Derivation.adjointRepresentation_apply, Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm] at hg
    rwa [hg] at h₁
  -- the weight spaces of `λ` are the eigenspaces of the neutral element of the triple `(-h, f, e)`
  have hW (n : ℤ) : t.cocharacter.cocharacterWeightSpace M n =
      (LieModule.toEnd k (Module.End k M) M (D (-h))).eigenspace ((-n : ℤ) : k) := by
    rw [LieModule.toEnd_module_end]
    refine Eq.trans ?_ (t.symm.cocharacterWeightSpace_cocharacter_eq_eigenspace M (-n))
    rw [t.cocharacter_symm, cocharacterWeightSpace_oppositeCocharacter, neg_neg]
  -- and `e` is its lowering element, so the filtration of `λ` is the monodromy filtration of `e`
  have hF (a : ℤ) : t.cocharacter.weightFiltration M a = (D e).monodromyFiltration (-a) := by
    have h₁ := congrFun ((t.symm.isSl2TripleOrZero.map D).monodromyFiltration_toEnd_f (K := k) (M := M)) (-a)
    rw [LieModule.toEnd_module_end] at h₁
    refine Eq.trans (le_antisymm ?_ (TauCeti.weightFiltration_le_iff.2 fun j hj ↦ ?_)) h₁.symm
    · rw [BialgHom.weightFiltration_def]
      exact iSup₂_le fun n hn ↦ (hW n).le.trans (TauCeti.eigenspace_le_weightFiltration (neg_le_neg hn))
    · have h₂ := hW (-j)
      rw [neg_neg] at h₂
      exact h₂.ge.trans (t.cocharacter.cocharacterWeightSpace_le_weightFiltration M (by omega))
  rw [hM.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration]
  intro a v hv
  rw [hF] at hv ⊢
  exact Module.End.map_monodromyFiltration_le_of_comp_eq hcomm _ (Submodule.mem_map_of_mem hv)

end Sl2Triple

/-! ### Nilpotent vectors that are fixed by the subgroup -/

section Lie

open LieAlgebra

/-- Let `x` be an `ad`-nilpotent element of a reductive Lie algebra that is not central. Then there is an `sl₂` triple
whose nilpositive element `y` is fixed by every automorphism that fixes `x`. Here `y` is the component of `x` in the
derived algebra. -/
private theorem exists_isSl2Triple_of_notMem_center {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasCentralRadical K L] {x : L} (hnil : IsNilpotent (ad K L x)) (hx : x ∉ center K L) :
    ∃ a y b : L, IsSl2Triple a y b ∧ ∀ σ : L ≃ₗ⁅K⁆ L, σ x = x → σ y = y := by
  obtain ⟨z, hz, y, hy, hynil, rfl⟩ := isNilpotent_ad_iff_exists_mem_center_add.1 hnil
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (by rwa [add_zero])
  -- the theorem of Jacobson and Morozov for the derived algebra, which has a nondegenerate Killing form
  let y' : derivedSeries K L 1 := ⟨y, hy⟩
  have hnil' : IsNilpotent (ad K (derivedSeries K L 1) y') :=
    LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (derivedSeries K L 1).toLieSubalgebra hynil
  obtain ⟨a, b, t⟩ := exists_isSl2Triple_of_isNilpotent_ad hnil' fun h ↦ hy0 (congrArg Subtype.val h)
  refine ⟨a, y, b, t.map (derivedSeries K L 1).incl fun h ↦ t.h_ne_zero (Subtype.ext h), fun σ hσ ↦ ?_⟩
  -- the difference `y - σ y = σ z - z` is central and lies in the derived algebra
  have h₁ : y - σ y = σ z - z := by
    rw [map_add] at hσ
    rw [sub_eq_sub_iff_add_eq_add, hσ, add_comm]
  have h₂ : y - σ y ∈ center K L ⊓ derivedSeries K L 1 :=
    ⟨h₁ ▸ sub_mem (σ.apply_mem_center_iff.2 hz) hz, sub_mem hy ((σ.apply_mem_derivedSeries_iff 1).2 hy)⟩
  rw [center_inf_derivedSeries_eq_bot, LieSubmodule.mem_bot] at h₂
  exact (sub_eq_zero.1 h₂).symm

end Lie

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The differential of a cocharacter that is central in the group is central in the Lie algebra. -/
private theorem lie_derivationComp_eq_zero {l : H →ₐc[k] LaurentPolynomial k} (hl : levi k l = ⊤)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ⁅derivationComp (B := k) l ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1), d⁆ = 0 := by
  have h₁ : leviDefiningHopfIdeal l = ⊥ := by
    have : IsReduced H := HopfAlgebra.isReduced_of_charZero k _
    exact HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top (H := .of k H) (K := k)
      ((quotientPointsSubgroup_leviDefiningHopfIdeal l _).trans hl)
  have h₂ := l.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace
  rw [h₁, HopfIdeal.lieSubalgebra_bot] at h₂
  simpa using h₂.le (Submodule.mem_top (x := d))

variable {I : HopfIdeal k H} (hI : I.IsNormal) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
  (hΓ : ∀ l : H →ₐc[k] LaurentPolynomial k, (pointsHom k l).range ≤ quotientPointsSubgroup H.obj I (.of k k) →
    Γ ≤ parabolic k l → levi k l = ⊤)

include hI hΓ

/-- **Fixed nilpotent vectors are central.** Let `J` be an affine group of finite type over an algebraically closed
field of characteristic zero, `N` a normal closed subgroup whose Lie algebra is reductive, and `Γ` a subgroup of `J(k)`
that lies in `P(λ)` only for the cocharacters `λ` of `N` that are central in `J`. If the adjoint action of `Γ` fixes
the `ad`-nilpotent vector `x` of `Lie N`, then `x` is central in `Lie N`. -/
theorem mem_center_of_isNilpotent_ad [LieAlgebra.HasCentralRadical k (I.lieSubalgebra (B := k))]
    {x : I.lieSubalgebra (B := k)} (hx : ∀ γ ∈ Γ, Derivation.adjointRepresentation k H k γ x = x)
    (hnil : IsNilpotent (LieAlgebra.ad k _ x)) : x ∈ LieAlgebra.center k (I.lieSubalgebra (B := k)) := by
  by_contra hne
  obtain ⟨a, y, b, t, ht⟩ := exists_isSl2Triple_of_notMem_center hnil hne
  -- the group `Γ` fixes the nilpositive element `y` of the triple
  have hy (γ) (hγ : γ ∈ Γ) : Derivation.adjointRepresentation k H k γ y = y := by
    let σ : I.lieSubalgebra (B := k) ≃ₗ⁅k⁆ I.lieSubalgebra (B := k) := LieEquiv.ofBijective
      { toLinearMap := hI.adjointRepresentation k γ
        map_lie' := fun {c d} ↦ Subtype.ext (by simp [Derivation.adDerivation_lie]) }
      ((hI.adjointRepresentation k).apply_bijective γ)
    have hσ (c) : (σ c : Derivation k H (Bialgebra.CounitAlgebra k H k)) =
        Derivation.adjointRepresentation k H k γ c := hI.coe_adjointRepresentation_apply γ c
    rw [← hσ, ht σ (Subtype.ext ((hσ x).trans (hx γ hγ)))]
  -- the triple comes from the Lie algebra of the affine group `N`, and its cocharacter from one of `N`
  let j := (I.quotientLieEquiv (B := k)).symm.toLieHom
  have t₁ := t.map j ((map_ne_zero_iff _ (I.quotientLieEquiv (B := k)).symm.injective).2 t.h_ne_zero)
  let p := _root_.CommHopfAlgCat.ofHom (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
  have hp (c) : derivationCompLieHom (B := k) p.hom (j c) = c :=
    (derivationCompLieHom_apply _ _).trans <| (HopfIdeal.quotientLieHom_apply I _).symm.trans <|
      HopfIdeal.quotientLieHom_quotientLieEquiv_symm I c
  have hpa : derivationCompLieHom (B := k) p.hom (j a) ≠ 0 := by
    rw [hp]
    exact fun h ↦ t.h_ne_zero (Subtype.ext h)
  have t₂ := t₁.map (derivationCompLieHom (B := k) p.hom) hpa
  have hN : (pointsHom k t₂.cocharacter).range ≤ quotientPointsSubgroup H.obj I (.of k k) :=
    (range_pointsHom_le_quotientPointsSubgroup_iff I _).2 fun c hc ↦ by
      rw [show t₂.cocharacter = t₁.cocharacter.comp p.hom from t₁.cocharacter_map p hpa, BialgHom.comp_apply,
        show p.hom c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
  -- so the cocharacter is central, and `0 = [a, y] = 2y`
  have h₁ := lie_derivationComp_eq_zero
    (hΓ _ hN fun γ hγ ↦ mem_parabolic_cocharacter t₂ (by rw [hp]; exact hy γ hγ))
    (derivationCompLieHom (B := k) p.hom (j y))
  rw [t₂.derivationComp_cocharacter_unit, t₂.lie_h_e_nsmul, hp, ← ofNat_smul_eq_nsmul k] at h₁
  exact t.e_ne_zero (Subtype.ext ((smul_eq_zero.1 h₁).resolve_left two_ne_zero))

/-! ### The centralizer of the subgroup -/

open HopfIdeal in
/-- Let `N` be a normal closed subgroup with reductive identity component, and let `U` be a unipotent subgroup of the
centralizer of `Γ` in `N`. Then the Lie algebras of `U` and of `N` commute. -/
private theorem lie_eq_zero_of_smoothUnipotent
    (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H I)))
    {U : HopfIdeal k H} (hCU : I ⊔ pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k))) ≤ U)
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hx : x ∈ U.lieSubalgebra (B := k))
    (hy : y ∈ I.lieSubalgebra (B := k)) : ⁅x, y⁆ = 0 := by
  obtain ⟨hxI, hxΓ⟩ := (mem_lieSubalgebra_sup_iff _ _ _).1 (lieSubalgebra_antitone (B := k) hCU hx)
  -- `Lie N` is the Lie algebra of the reductive group `N°`
  have : LieAlgebra.HasCentralRadical k (I.lieSubalgebra (B := k)) :=
    have := (reductive_quotient_identityComponent_iff.2 hred).hasCentralRadical_lieAlgebra
    LieAlgebra.hasCentralRadical_of_equiv ((I.identityComponent.quotientLieEquiv (B := k)).trans
      (LieEquiv.ofEq _ _ (congrArg _ I.lieSubalgebra_identityComponent)))
  -- the vectors of the Lie algebra of a unipotent subgroup are `ad`-nilpotent
  have hnil : IsNilpotent (LieAlgebra.ad k _ x) := by
    have h := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 hU).2
      |>.isNilpotent_ad_derivationComp (Bialgebra.Quotient.mkBialgHom (R := k) U.toIdeal)
        (U.quotientLieEquiv.symm ⟨x, hx⟩)
    rwa [← quotientLieHom_apply, quotientLieHom_quotientLieEquiv_symm] at h
  have hz := mem_center_of_isNilpotent_ad hI hΓ (x := ⟨x, hxI⟩) ((mem_lieSubalgebra_pointCentralizer_iff _ _).1 hxΓ)
    (LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ hnil)
  rw [← lie_skew, neg_eq_zero]
  exact congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule k _ _ _).1 hz ⟨y, hy⟩)

/-- **The centralizer is linearly reductive.** Let `J` be an affine group of finite type over an algebraically closed
field of characteristic zero, `N` a linearly reductive normal closed subgroup, and `Γ` a subgroup of `J(k)` that lies
in `P(λ)` only for the cocharacters `λ` of `N` that are central in `J`. Then the centralizer of `Γ` in `N` is linearly
reductive.

For a subgroup `Γ` whose adjoint action on `Lie N` is semisimple, the conclusion is TauCeti's theorem
`TauCeti.HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer`, without the hypothesis on `P(λ)`. -/
theorem linearlyReductive_quotient_sup_pointCentralizer_of_le_parabolic
    (hred : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (I ⊔ HopfIdeal.pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k))))).obj := by
  rw [linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed] at hred ⊢
  set C := I ⊔ HopfIdeal.pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k)))
  let Q := FiniteTypeCommHopfAlgCat.quotient H C
  have : IsReduced Q := HopfAlgebra.isReduced_of_charZero k _
  refine Q.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation ?_
  -- let `V` be the unipotent radical of the centralizer, and `U` its image in `J`
  set V := Q.unipotentRadicalDefiningIdeal
  let p := CommHopfAlgCat.mkQuotient H.obj C
  have hp : Function.Surjective p.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  let U : HopfIdeal k H := V.comapOfSurjective p.hom hp
  have hCU : C ≤ U := le_comapOfSurjective_mkQuotient V
  have hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U) :=
    (smoothUnipotentCommHopfAlgProperty k).prop_of_iso (InducedCategory.isoMk (p.quotientIsoOfSurjective hp V).symm)
      Q.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal.smoothUnipotent
  -- a unipotent subgroup of `N` whose Lie algebra commutes with `Lie N` is trivial
  have h : U = HopfIdeal.augmentation k H :=
    HopfIdeal.eq_augmentation_of_forall_lie_eq_zero hred (le_sup_left.trans hCU) hU
      fun x hx y hy ↦ lie_eq_zero_of_smoothUnipotent hI hΓ hred hCU hU hx hy
  exact (HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff p.hom hp).1
    (h.trans (HopfIdeal.comapOfSurjective_augmentation p.hom hp).symm)

/-- **Subgroups that lie in no proper parabolic subgroup are elliptic.** Let `J` be a linearly reductive group of finite
type over an algebraically closed field of characteristic zero, `N` a linearly reductive normal closed subgroup, and
`Γ` a subgroup of `J(k)` that lies in `P(λ)` only for the cocharacters `λ` of `N` that are central in `J`. Then `Γ` is
elliptic in `N(k)`: its centralizer in `N(k)` is finite modulo the elements of `N(k)` that are central in `J(k)`. -/
theorem isEllipticIn_of_le_parabolic (hJ : linearlyReductiveCommHopfAlgProperty k H.obj)
    (hred : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    Γ.IsEllipticIn (quotientPointsSubgroup H.obj I (.of k k)) := by
  -- the points `S` of the centralizer `C` of `Γ` in `N`
  let C := I ⊔ HopfIdeal.pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k)))
  let S := quotientPointsSubgroup H.obj C (.of k k)
  have hS : S = quotientPointsSubgroup H.obj I (.of k k) ⊓ Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k))) :=
    HopfIdeal.quotientPointsSubgroup_sup_pointCentralizer I _
  -- the points `T` of the centralizer `Z` of `C` in `J`
  let Z := ⊥ ⊔ HopfIdeal.pointCentralizer (S : Set (WithConv (H →ₐ[k] k)))
  let T := quotientPointsSubgroup H.obj Z (.of k k)
  have hT : T = Subgroup.centralizer (S : Set (WithConv (H →ₐ[k] k))) := by
    rw [show T = _ from HopfIdeal.quotientPointsSubgroup_sup_pointCentralizer ⊥ _, quotientPointsSubgroup_bot,
      top_inf_eq]
  have hΓT : Γ ≤ T := by
    rw [hT, Subgroup.le_centralizer_iff, hS]
    exact inf_le_right
  -- both centralizers are linearly reductive, so `T` acts semisimply on `Lie N` and is elliptic
  have hZ : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H Z).obj :=
    HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer_of_linearlyReductive HopfIdeal.isNormal_bot
      ((linearlyReductiveCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso H.obj).symm hJ)
      (linearlyReductive_quotient_sup_pointCentralizer_of_le_parabolic hI hΓ hred)
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H Z) := HopfAlgebra.isReduced_of_charZero k _
  have h := (Subgroup.isEllipticIn_quotientPointsSubgroup_iff_forall_levi_eq_top hI hred
    (hI.isSemisimpleRepresentation_adjointRepresentation_comp Z hZ)).2
      fun l hl hL ↦ hΓ l hl ((hΓT.trans hL).trans levi_le_parabolic)
  -- the elements of `N(k)` that centralize `Γ` centralize `T`
  have hle : Subgroup.centralizer (Γ : Set (WithConv (H →ₐ[k] k))) ⊓ quotientPointsSubgroup H.obj I (.of k k) ≤
      Subgroup.centralizer (T : Set (WithConv (H →ₐ[k] k))) ⊓ quotientPointsSubgroup H.obj I (.of k k) := by
    refine le_inf ?_ inf_le_right
    rw [inf_comm, ← hS, hT]
    exact Subgroup.le_centralizer_iff.1 le_rfl
  rw [Subgroup.isEllipticIn_def] at h ⊢
  exact Subgroup.isFiniteRelIndex_of_le_right _ hle

end Functoriality
