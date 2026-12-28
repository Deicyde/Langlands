/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.Reductive.Solvable
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# A split torus has only one hyperspecial subgroup

Let `O` be a discrete valuation ring with fraction field `K`, and let `T` be a split torus over `K`. A hyperspecial
subgroup of `T(K)` is the group of integral points of a smooth model of `T` over `O` with a reductive special fibre.
This file shows that it consists of the points at which all characters of `T` are integral
(`mem_integralPoints_iff_of_splitTorus`). So `T(K)` has at most one hyperspecial subgroup
(`IsHyperspecial.eq_of_splitTorus`).

## The proof

Let `A` be the coordinate ring of the model, a flat Hopf algebra over `O`, and let `ϖ` be a uniformizer. The characters
of `T` are the group-like elements of `K ⊗ A`.

* Every character `x` of `T` belongs to `A`. For let `a = ϖ ^ n • x` be in `A` with `n > 0`. Then
  `a ⊗ a = ϖ ^ n • Δ(a)`, so `a ^ 2` vanishes in the special fibre. This is reduced, so `a` is divisible by `ϖ`.
* The special fibre is commutative and reductive, so it is a torus. A torus has no nonzero homomorphism to the additive
  group: its coordinate ring has no nonzero primitive elements.
* A character that is trivial on the special fibre is trivial. For otherwise it is `1 + ϖ ^ n • p` with `n > 0` and `p`
  in `A` but not in `ϖ • A`, and then `p` becomes a nonzero primitive element in the special fibre.
* So different characters of `T` are linearly independent in the special fibre. Hence they span `A` over `O`.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct IsLocalRing Coalgebra
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

section TensorSquare

variable {O A : Type*} [CommRing O] [CommRing A] [HopfAlgebra O A] (S : Type*) [CommRing S] [Algebra O S]

/-- The canonical map from the tensor square of `A` to the tensor square of the scalar extension `S ⊗ A`. -/
private noncomputable def squareMap : A ⊗[O] A →ₗ[O] (S ⊗[O] A) ⊗[S] (S ⊗[O] A) :=
  (AlgebraTensorModule.distribBaseChange O S A A).toLinearMap.restrictScalars O ∘ₗ TensorProduct.mk O S (A ⊗[O] A) 1

/-- The canonical map on pure tensors. -/
private theorem squareMap_tmul (a b : A) :
    squareMap S (a ⊗ₜ[O] b) = ((1 : S) ⊗ₜ[O] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[O] b) :=
  AlgebraTensorModule.distribBaseChange_tmul ..

/-- The canonical map is compatible with the comultiplications. -/
private theorem squareMap_comul (a : A) :
    squareMap S (comul (R := O) a) = comul (R := S) ((1 : S) ⊗ₜ[O] a) :=
  (Coalgebra.baseChange_comul_tmul S 1 a).symm

/-- The canonical map is injective if `A` is flat and `O` is a subring of `S`. -/
private theorem squareMap_injective [Module.Flat O A] (h : Function.Injective (algebraMap O S)) :
    Function.Injective (squareMap (O := O) (A := A) S) :=
  (AlgebraTensorModule.distribBaseChange O S A A).injective.comp (Algebra.TensorProduct.includeRight_injective h)

end TensorSquare

section HopfAlgebra

variable {O K A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [CommRing A] {ϖ : O}

/-- An element that vanishes in the special fibre is divisible by a uniformizer. -/
private theorem exists_eq_smul_of_one_tmul_eq_zero [Algebra O A] (hϖ : Irreducible ϖ) {a : A}
    (ha : (1 : ResidueField O) ⊗ₜ[O] a = 0) : ∃ b, a = ϖ • b := by
  obtain ⟨b, rfl⟩ := Algebra.TensorProduct.dvd_of_one_tmul_eq_zero (r := ϖ) residue_surjective
    (ker_residue.trans hϖ.maximalIdeal_eq) ha
  exact ⟨b, (Algebra.smul_def _ _).symm⟩

/-- A uniformizer acts as zero on a vector space over the residue field. -/
private theorem uniformizer_smul_eq_zero (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module O M]
    [Module (ResidueField O) M] [IsScalarTower O (ResidueField O) M] (m : M) : ϖ • m = 0 := by
  rw [← algebraMap_smul (ResidueField O) ϖ m, ResidueField.algebraMap_eq,
    (residue_eq_zero_iff ϖ).mpr (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ), zero_smul]

variable [HopfAlgebra O A] [Module.Flat O A]

/-- The group-like elements of the generic fibre belong to the model, if the special fibre is reduced. -/
private theorem exists_isGroupLikeElem_one_tmul_eq [IsReduced (ResidueField O ⊗[O] A)] {x : K ⊗[O] A}
    (hx : IsGroupLikeElem K x) : ∃ a : A, IsGroupLikeElem O a ∧ (1 : K) ⊗ₜ[O] a = x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hK := IsFractionRing.injective O K
  -- a multiple of `x` belongs to `A`
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : A), (1 : K) ⊗ₜ[O] a = ϖ ^ n • x := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O K A 1) x
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero s) hϖ
    refine ⟨n, (↑u⁻¹ : O) • a, ?_⟩
    rw [tmul_smul, ← TensorProduct.mk_apply, ← hs, Submonoid.smul_def, hu, smul_smul, Units.inv_mul_cancel_left]
  -- it can be divided by the uniformizer until it is `x`
  obtain ⟨a, rfl⟩ : ∃ a : A, (1 : K) ⊗ₜ[O] a = x := by
    induction n generalizing a with
    | zero => exact ⟨a, by simpa using ha⟩
    | succ n ih =>
      have h : a ⊗ₜ[O] a = ϖ ^ (n + 1) • comul (R := O) a := squareMap_injective K hK (by
        rw [map_smul, squareMap_tmul, squareMap_comul, ha, LinearMap.map_smul_of_tower, hx.comul_eq_tmul_self,
          tmul_smul, ← smul_tmul'])
      obtain ⟨b, rfl⟩ := exists_eq_smul_of_one_tmul_eq_zero hϖ (a := a) (by
        have := congrArg (fun t ↦ (1 : ResidueField O) ⊗ₜ[O] LinearMap.mul' O A t) h
        simp only [LinearMap.mul'_apply, map_smul, pow_succ', mul_smul, tmul_smul, uniformizer_smul_eq_zero hϖ] at this
        refine IsReduced.eq_zero _ ⟨2, ?_⟩
        rw [Algebra.TensorProduct.tmul_pow, one_pow, pow_two, this])
      refine ih b (smul_right_injective _ hϖ.ne_zero ?_)
      simpa only [tmul_smul, pow_succ', mul_smul] using ha
  exact ⟨a, ⟨hK (by simpa [Algebra.smul_def] using hx.counit_eq_one), squareMap_injective K hK (by
    rw [squareMap_comul, squareMap_tmul, hx.comul_eq_tmul_self])⟩, rfl⟩

/-- A group-like element that is trivial in the special fibre is trivial, if the special fibre has no nonzero primitive
elements. -/
private theorem eq_one_of_one_tmul_eq_one [IsNoetherianRing A] [IsDomain A]
    (hprim : ∀ p : ResidueField O ⊗[O] A, comul (R := ResidueField O) p = p ⊗ₜ 1 + 1 ⊗ₜ p → p = 0)
    {a : A} (ha : IsGroupLikeElem O a) (h : (1 : ResidueField O) ⊗ₜ[O] a = 1) : a = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_contra ha₁
  -- divide `a - 1` by the uniformizer as often as possible
  have hunit : ¬ IsUnit (algebraMap O A ϖ) := fun h ↦
    hϖ.not_isUnit (by simpa using h.map (Bialgebra.counitAlgHom O A))
  obtain ⟨p, hp, hdvd⟩ :=
    (FiniteMultiplicity.of_not_isUnit hunit (sub_ne_zero.mpr ha₁)).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (algebraMap O A ϖ) (a - 1) = n at hp
  rw [← map_pow, ← Algebra.smul_def] at hp
  obtain rfl := sub_eq_iff_eq_add.mp hp
  refine hdvd ?_
  -- the quotient `p` becomes a primitive element in the special fibre
  have hp' : comul (R := O) p = p ⊗ₜ 1 + 1 ⊗ₜ p + ϖ ^ n • p ⊗ₜ p := by
    refine smul_right_injective (A ⊗[O] A) (pow_ne_zero n hϖ.ne_zero)
      (add_right_cancel (b := (1 : A) ⊗ₜ[O] (1 : A)) ?_)
    have := ha.comul_eq_tmul_self
    simp only [map_add, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, add_tmul, tmul_add,
      ← smul_tmul', tmul_smul] at this
    simp only [this, smul_add]
    abel
  obtain ⟨b, hb⟩ : ∃ b, p = ϖ • b := by
    refine exists_eq_smul_of_one_tmul_eq_zero hϖ ?_
    obtain rfl | hn := eq_or_ne n 0
    · simpa [tmul_add, Algebra.TensorProduct.one_def] using h
    · refine hprim _ ?_
      rw [← squareMap_comul, hp', map_add, map_add, map_smul, squareMap_tmul, squareMap_tmul, squareMap_tmul,
        ← Nat.succ_pred_eq_of_ne_zero hn, pow_succ', mul_smul, uniformizer_smul_eq_zero hϖ, add_zero]
      rfl
  exact ⟨b, hb.trans (Algebra.smul_def _ _)⟩

/-- The model is spanned by group-like elements, if the generic fibre is and if the special fibre is reduced and has no
nonzero primitive elements. -/
private theorem span_groupLike_eq_top [IsReduced (ResidueField O ⊗[O] A)] [IsNoetherianRing A] [IsDomain A]
    (hprim : ∀ p : ResidueField O ⊗[O] A, comul (R := ResidueField O) p = p ⊗ₜ 1 + 1 ⊗ₜ p → p = 0)
    (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[O] A))) = ⊤) :
    Submodule.span O (Set.range (GroupLike.val (R := O) (A := A))) = ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  set N := Submodule.span O (Set.range (GroupLike.val (R := O) (A := A)))
  -- different group-like elements are linearly independent in the special fibre
  have hlin : LinearIndependent (ResidueField O) (GroupLike.val ∘ groupLikeBaseChange (R := O) (A := A)) :=
    linearIndep_groupLikeVal.comp _ ((injective_iff_map_eq_one _).mpr
      fun g hg ↦ GroupLike.val_injective (eq_one_of_one_tmul_eq_one hprim g.isGroupLikeElem_val
        ((val_groupLikeBaseChange g).symm.trans (congrArg GroupLike.val hg))))
  -- so the span contains `b` if it contains `ϖ • b`
  have hsat (b : A) (hb : ϖ • b ∈ N) : b ∈ N := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
    have hc₀ (g) : residue O (c g) = 0 := by
      refine linearIndependent_iff''.mp hlin c.support (fun g ↦ residue O (c g)) (fun g hg ↦ ?_) ?_ g
      · rw [Finsupp.notMem_support_iff.mp hg, map_zero]
      · simp only [Function.comp_apply, val_groupLikeBaseChange, ← ResidueField.algebraMap_eq, algebraMap_smul,
          ← tmul_smul, ← tmul_sum]
        exact (congrArg _ hc).trans ((tmul_smul ..).trans (uniformizer_smul_eq_zero hϖ _))
    choose d hd using fun g ↦
      Ideal.mem_span_singleton'.mp (hϖ.maximalIdeal_eq ▸ (residue_eq_zero_iff _).mp (hc₀ g))
    have : b = ∑ g ∈ c.support, d g • g.val := smul_right_injective A hϖ.ne_zero (by
      simp only [← hc, Finsupp.sum, Finset.smul_sum, smul_smul, mul_comm ϖ, hd])
    exact this ▸ Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  -- and it contains a multiple of every element
  refine Submodule.eq_top_iff'.mpr fun a ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, ϖ ^ n • a ∈ N := by
    have ha : (1 : K) ⊗ₜ[O] a ∈ N.localized' K (nonZeroDivisors O) (TensorProduct.mk O K A 1) := by
      rw [Submodule.localized'_eq_span]
      refine Submodule.span_mono ?_ (hK ▸ Submodule.mem_top)
      rintro _ ⟨g, rfl⟩
      obtain ⟨g', hg', h⟩ := exists_isGroupLikeElem_one_tmul_eq g.isGroupLikeElem_val
      exact ⟨g', Submodule.subset_span ⟨⟨g', hg'⟩, rfl⟩, h⟩
    obtain ⟨m, hm, s, hs⟩ := (Submodule.mem_localized' ..).mp ha
    have hma : m = (s : O) • a := Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective O K)
      ((IsLocalizedModule.mk'_eq_iff.mp hs).trans (tmul_smul ..).symm)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.coe_ne_zero s) hϖ
    refine ⟨n, (Submodule.smul_mem_iff_of_isUnit N u.isUnit).mp ?_⟩
    rwa [smul_smul, ← hu, ← hma]
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (hsat _ (by rwa [smul_smul, ← pow_succ']))

end HopfAlgebra

section Model

universe u

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The coordinate ring of a commutative reductive group has no nonzero primitive elements, because the group is a
torus. -/
private theorem eq_zero_of_comul_eq_add {κ : Type u} [Field κ] {T : FiniteTypeCommHopfAlgCat.{u, u} κ}
    (hT : reductiveCommHopfAlgProperty κ T) [IsCocomm κ T] {p : T} (hp : comul (R := κ) p = p ⊗ₜ 1 + 1 ⊗ₜ p) :
    p = 0 := by
  have h := (hT.torus_of_geometricallySolvable
    (geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm κ T.obj)).multiplicativeType
  refine Algebra.TensorProduct.includeRight_injective (A := AlgebraicClosure κ) (algebraMap κ _).injective
    ((Subcoalgebra.eq_zero_of_groupLikeSetSpan_eq_top_of_comul_eq_tmul_add_tmul (g := 1)
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr h.span_groupLike_algebraicClosure_eq_top) ?_ ?_).trans
        (map_zero _).symm)
  · rw [Bialgebra.comul_one]
    rfl
  · exact (squareMap_comul _ p).symm.trans ((congrArg _ hp).trans (map_add _ _ _))

/-- A smooth Hopf algebra over `O` is spanned by group-like elements, if its generic fibre is a split torus and its
special fibre is reductive. -/
private theorem span_groupLike_eq_top_of_splitTorus {B : FiniteTypeCommHopfAlgCat.{u, u} O} [Algebra.Smooth O B]
    (hK : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) B))
    (hκ : reductiveCommHopfAlgProperty (ResidueField O) (FiniteTypeCommHopfAlgCat.baseChange (K := ResidueField O) B)) :
    Submodule.span O (Set.range (GroupLike.val (R := O) (A := B))) = ⊤ := by
  have hinj := IsFractionRing.injective O K
  -- the group over `O` is commutative
  have : IsCocomm K (K ⊗[O] B) := torusCommHopfAlgProperty.isCocomm K _ hK.torus
  have : IsCocomm O B := ⟨LinearMap.ext fun a ↦ squareMap_injective K hinj <|
    (AlgebraTensorModule.comm_distribBaseChange 1 _).symm.trans <| (congrArg _ (squareMap_comul K a)).trans <|
      (Coalgebra.comm_comul K _).trans (squareMap_comul K a).symm⟩
  -- the coordinate ring is a noetherian domain, because the group algebra of `ℤⁿ` is a domain
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff K _).mp hK
  have : IsDomain (K ⊗[O] B) :=
    (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i.symm)).toMulEquiv.isDomain
      (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
  have : IsDomain B := (Algebra.TensorProduct.includeRight_injective hinj).isDomain
    (Algebra.TensorProduct.includeRight : B →ₐ[O] K ⊗[O] B).toRingHom
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have : IsReduced (ResidueField O ⊗[O] B) := isReduced_of_smooth (ResidueField O) _
  exact span_groupLike_eq_top (K := K) (fun p hp ↦ eq_zero_of_comul_eq_add hκ hp)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp ((DiagonalizableGroup.groupLikeSpannedProperty_iff K _).mp
      ((DiagonalizableGroup.essImage_coordinateRingFunctor K).le _ ⟨_, ⟨i⟩⟩)))

/-- The **integral points of a reductive model of a split torus** over a discrete valuation ring are the points at which
all characters of the torus are integral. -/
theorem mem_integralPoints_iff_of_splitTorus {H : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hH : splitTorusCommHopfAlgProperty K H) {𝒢 : IntegralModel.SmoothModel O K H} (h𝒢 : 𝒢.IsReductive)
    {g : WithConv (H →ₐ[K] K)} :
    g ∈ 𝒢.integralPoints ↔ ∀ x : H, IsGroupLikeElem K x → g.ofConv x ∈ (algebraMap O K).range := by
  have : IsReduced (ResidueField O ⊗[O] 𝒢.coord) := isReduced_of_smooth (ResidueField O) _
  refine (𝒢.mem_integralPoints_iff g).trans ⟨fun h x hx ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨a, -, ha⟩ := exists_isGroupLikeElem_one_tmul_eq
      (hx.map (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv))
    have := h a
    rwa [ha, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply] at this
  · have ha : a ∈ Submodule.span O (Set.range (GroupLike.val (R := O) (A := 𝒢.coord))) :=
      span_groupLike_eq_top_of_splitTorus ((splitTorusCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso.symm hH)
        h𝒢.specialFiber ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨c, rfl⟩ := ha
      have hc := (groupLikeBaseChange (K := K) c).isGroupLikeElem_val
      rw [val_groupLikeBaseChange] at hc
      exact h _ (hc.map (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom))
    | zero => simp
    | add a b _ _ ha hb =>
      rw [tmul_add, map_add, map_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [tmul_smul, ← algebraMap_smul K, map_smul, map_smul]
      exact mul_mem ⟨r, rfl⟩ ha

end Model

/-- A group that is a split torus over `F_v` has **at most one hyperspecial subgroup**. -/
theorem IsHyperspecial.eq_of_splitTorus {k F : Type} [Field k] [Field F] [Algebra k F]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F} {K K' : Subgroup (Points G v.Completion)}
    (hG : splitTorusCommHopfAlgProperty v.Completion (localGroup G v)) (hK : IsHyperspecial G v K)
    (hK' : IsHyperspecial G v K') : K = K' := by
  obtain ⟨𝒢, h𝒢, h⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hK
  obtain ⟨𝒢', h𝒢', h'⟩ := (IntegralModel.isHyperspecialSubgroup_iff _ _).mp hK'
  refine Subgroup.map_injective (localPointsEquiv G v).injective (h.symm.trans (Eq.trans ?_ h'))
  ext g
  rw [mem_integralPoints_iff_of_splitTorus hG h𝒢, mem_integralPoints_iff_of_splitTorus hG h𝒢']

end Functoriality
