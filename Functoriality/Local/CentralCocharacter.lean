/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Character
public import Functoriality.Local.Satake
import Functoriality.Group.CocharacterPoints
import Functoriality.Local.ConjugateCocharacters
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

/-!
# Satake parameters and central cocharacters

Let `G` be a connected reductive group over a global function field `F` with dual group `Gd`, and let `σ` be a
representation of `G(F_v)` with a Satake parameter `x`. This file shows that the values of the central cocharacters of
`G` over `F_v` act on `σ` by scalars, and it computes these scalars from `x`.

* `IsSatakeParameter.exists_apply_eval_of_isCentralPoint`: the parameter `x` is conjugate to `t ⋊ Φ`, for a point `t`
  of the dual torus, such that `l(c)` acts by the scalar `y(t) ^ ord(c)` for all central cocharacters `l` over `F_v` and
  all `c ∈ F_vˣ`. Here `y ∈ Y` is the cocharacter that is conjugate to `l`; it is a character of the dual torus.
* `IsSatakeParameter.apply_centralCocharacter`: let `χ` be a character of `Ĝ` that is invariant under the Weil group.
  For the central cocharacter over `F` that belongs to `χ`, the scalar is `χ(x) ^ ord(c)`. So units act trivially, and a
  uniformizer acts by the value of `χ` at the Satake parameter.

The results hold for every Satake parameter of `σ`, and `σ` need not be irreducible. The definition of a Satake
parameter contains a vector that is fixed by a hyperspecial subgroup, so `G` is unramified at `v`, but the proofs do not
use this.

## Central cocharacters over `F_v`

A central cocharacter `l` over `F_v` has values in every Borel subgroup, because a central torus is contained in the
solvable radical (`HopfAlgebra.IsCentralPoint.apply_eq_zero_of_isBorelOver`). It is dominant for all of them, because
its parabolic subgroup is the whole group (`LocalCocharacter.isDominant_of_isCentralPoint`). It is conjugate to at most
one element `y ∈ Y` (`LocalCocharacter.IsConjugateTo.eq_of_isCentralPoint`), and `y` is orthogonal to all roots
(`LocalCocharacter.IsConjugateTo.toLinearMap_root_eq_zero`).

## The proof

A Satake parameter of `σ` comes with a Borel subgroup `B` over `F_v` and an unramified character `ψ` of `B(F_v)` such
that `σ` is a subquotient of the normalized induction of `ψ`.

* An element `b` of `B(F_v)` that is central in `G(F_v)` acts on `σ` by `ψ(b)`, because the modulus character is trivial
  at `b` (`principalSeries.apply_eq_smul_of_mem_center`). So `l(c)` acts by `ψ(l(c))`.
* The image of the units under `l` is compact, so `ψ` is trivial on it.
* The value of `ψ` at `l(ϖ)`, for a uniformizer `ϖ`, is given by the last condition of `IsSatakeParameter`, because `l`
  is dominant for `B` and `y` is dominant.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

section Borel

universe u

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {l : H.obj →ₐc[K] LaurentPolynomial K}

/-- **A central cocharacter has values in every Borel subgroup**: its image is a central torus, so it is contained in
the solvable radical. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.apply_eq_zero_of_isBorelOver
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) {B : HopfIdeal K H.obj} (hB : B.IsBorelOver K H.obj)
    {b : H.obj} (hb : b ∈ B) : l b = 0 := by
  let μ : H.obj ⟶ CommHopfAlgCat.of K (LaurentPolynomial K) := CommHopfAlgCat.ofHom l
  have hc : (HopfIdeal.ker μ.hom).IsCentral := by
    rw [← HopfIdeal.kerOfSurjective_mkBialgHom (HopfIdeal.ker μ.hom),
      ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral, BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
      ← HopfAlgebra.isCentralPoint_mapValue_iff (φ := (CommHopfAlgCat.imageι μ).hom.toAlgHom)
        (CommHopfAlgCat.imageι_injective μ)]
    refine Eq.mp (congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))) hl
    rw [AlgHom.mapValue_apply]
    exact (CommHopfAlgCat.imageι_mkImage_apply μ a).symm
  have hT := HopfIdeal.torusCommHopfAlgProperty_quotient_ker μ
  exact (HopfIdeal.mem_ker ..).mp (hB.isBorel.le_solvableRadicalDefiningIdeal.trans
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le H _
      (hc.isSolvableRadicalCandidate hT.geometricallyConnected ((smoothCommHopfAlgProperty_iff _).mp hT.smooth))) hb)

/-- The parabolic subgroup of a central cocharacter is the whole group. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.parabolicDefiningHopfIdeal_eq_bot
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) : Cocharacter.parabolicDefiningHopfIdeal l = ⊥ := by
  refine le_bot_iff.mp ((Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l).trans_eq ?_)
  let e := (AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom
  rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal, BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint]
  refine Eq.mp (congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))) (hl.mapValue e.toAlgHom)
  simp [AlgHom.mapValue_apply, e]

end Borel

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y}

section Cocharacters

variable (l : G.obj →ₐc[F] LaurentPolynomial F) (v : Place k F)

/-- The cocharacter over the completion `F_v` that is given by a cocharacter over `F`. -/
noncomputable def localCocharacter : LocalCocharacter G v :=
  l.baseChangeCocharacter v.Completion

/-- A cocharacter over `F` and its base change to `F_v` have the same values. -/
theorem localCocharacter_eval {Ω : Type} [CommRing Ω] [Algebra F Ω] [Algebra v.Completion Ω]
    [IsScalarTower F v.Completion Ω] (c : Ωˣ) : (localCocharacter l v).eval Ω c = Cocharacter.pointsHom Ω l c :=
  (MulEquiv.symm_apply_eq _).mpr (Cocharacter.baseChangePointsMulEquiv_pointsHom l c).symm

variable {l}

/-- The base change of a central cocharacter to `F_v` is central. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.localCocharacter
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) (v : Place k F) :
    HopfAlgebra.IsCentralPoint (toConv (Functoriality.localCocharacter l v).toAlgHom) := by
  refine (HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff _).mp (Eq.mp (congrArg _
    (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)))
      (hl.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId F v.Completion))))
  simp [AlgHom.mapValue_apply, Functoriality.localCocharacter]

/-- A cocharacter of the maximal torus over `F` that is `y ∈ Y` gives a cocharacter over `F_v` that is conjugate to
`y`. -/
theorem IsTorusCocharacter.isConjugateTo {y : Y} {z : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F}
    (hz : IsTorusCocharacter D y z) (i : PlaceEmbedding v) :
    (localCocharacter (z.comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom) v).IsConjugateTo D i y := by
  refine ⟨1, fun c ↦ ⟨Cocharacter.pointsHom _ z c, ?_, fun x ↦ hz.lift_pointsHom i c x⟩⟩
  rw [one_mul, inv_one, mul_one, localCocharacter_eval, mapDomain_pointsHom]

variable {v} {l : LocalCocharacter G v}

/-- The values of a central cocharacter over `F_v` are central. -/
theorem LocalCocharacter.eval_mem_center (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) {Ω : Type} [CommRing Ω]
    [Algebra F Ω] [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] (c : Ωˣ) :
    l.eval Ω c ∈ Subgroup.center (Points G Ω) :=
  MulEquivClass.apply_mem_center (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj)
    (R := Ω)).symm (hl.pointsHom_mem_center c)

/-- The value `l(c)` as a point of the base change of `G` to `F_v`. -/
private theorem localPointsEquiv_eval (l : LocalCocharacter G v) (c : v.Completionˣ) :
    localPointsEquiv G v (l.eval v.Completion c) = Cocharacter.pointsHom v.Completion l c :=
  (PointTopology.baseChangePointsContinuousMulEquiv_apply _).trans (MulEquiv.apply_symm_apply _ _)

/-- The values of a central cocharacter over `F_v` are points of every Borel subgroup. -/
theorem LocalCocharacter.eval_mem_closedSubgroupPoints_of_isCentralPoint
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) {B : HopfIdeal v.Completion (localGroup G v).obj}
    (hB : B.IsBorelOver v.Completion (localGroup G v).obj) (c : v.Completionˣ) :
    l.eval v.Completion c ∈ closedSubgroupPoints G v B := by
  refine Subgroup.mem_comap.mpr ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun b hb ↦ ?_)
  refine (DFunLike.congr_fun (congrArg WithConv.ofConv (localPointsEquiv_eval l c)) b).trans ?_
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, hl.apply_eq_zero_of_isBorelOver hB hb, map_zero]

/-- **A central cocharacter is dominant for every Borel subgroup.** -/
theorem LocalCocharacter.isDominant_of_isCentralPoint (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))
    {B : HopfIdeal v.Completion (localGroup G v).obj} (hB : B.IsBorelOver v.Completion (localGroup G v).obj) :
    l.IsDominant B where
  apply_eq_zero _ hb := hl.apply_eq_zero_of_isBorelOver hB hb
  parabolic_le := hl.parabolicDefiningHopfIdeal_eq_bot.trans_le bot_le

/-- **A central cocharacter is conjugate to at most one element of `Y`**, because conjugation does not change its
values. -/
theorem LocalCocharacter.IsConjugateTo.eq_of_isCentralPoint {i : PlaceEmbedding v} {y y' : Y}
    (h : l.IsConjugateTo D i y) (h' : l.IsConjugateTo D i y') (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) :
    y = y' := by
  have hval {y : Y} (h : l.IsConjugateTo D i y) (c) : IsTorusCocharacterValue D i y c (l.eval _ c) := by
    obtain ⟨g, hg⟩ := h
    have := hg c
    rwa [Subgroup.mem_center_iff.mp (LocalCocharacter.eval_mem_center hl c) g, mul_inv_cancel_right] at this
  -- compare the values at a uniformizer, which has infinite order
  obtain ⟨ϖ, hϖ, hord⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  let c : (AlgebraicClosure v.Completion)ˣ := Units.map (algebraMap v.Completion _).toMonoidHom (.mk0 ϖ hϖ)
  have hc : Function.Injective fun n : ℤ ↦ c ^ n := fun m n hmn ↦ by
    have hmn : ϖ ^ m = ϖ ^ n := (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
      (by simpa [c] using congrArg Units.val hmn)
    simpa [hord] using congrArg v.completionPlace.ord hmn
  obtain ⟨t, ht, hχ⟩ := hval h c
  obtain ⟨t', ht', hχ'⟩ := hval h' c
  obtain rfl : t = t' := BialgHom.mapDomain_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)
    (ht.trans ht'.symm)
  exact (LinearMap.IsPerfPair.bijective_right D.rootDatum.toLinearMap).injective
    (LinearMap.ext fun χ ↦ hc (Units.ext ((hχ χ).symm.trans (hχ' χ))))

/-- If a central cocharacter is conjugate to `y ∈ Y`, then `y` is orthogonal to all roots. -/
theorem LocalCocharacter.IsConjugateTo.toLinearMap_root_eq_zero {i : PlaceEmbedding v} {y : Y}
    (h : l.IsConjugateTo D i y) (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) (j : ι) :
    D.rootDatum.toLinearMap (D.rootDatum.root j) y = 0 := by
  -- the reflection in the root maps `y` to a conjugate of `l`, so it fixes `y`
  have hy := (h.weylGroup_smul (D.rootDatum.reflection_mem_weylGroup j)).eq_of_isCentralPoint h hl
  have h' := toLinearMap_smul_autFlip_smul D (RootPairing.Equiv.reflection D.rootDatum j) (D.rootDatum.root j) y
  rw [hy, RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply_self, map_neg, LinearMap.neg_apply] at h'
  omega

end Cocharacters

section Satake

variable [IsGlobalFunctionField k F] {v : Place k F} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (Points G v.Completion) V}

/-- **The action of the centre on the constituents of a principal series**: let `σ` be a quotient of a
subrepresentation of the normalized induction of a character `ψ` of `B(F_v)`. Then an element `b` of `B(F_v)` that is
central in `G(F_v)` acts on `σ` by the scalar `ψ(b)`. -/
theorem principalSeries.apply_eq_smul_of_mem_center {B : HopfIdeal v.Completion (localGroup G v).obj}
    {ψ : closedSubgroupPoints G v B →* ℂˣ} {S : Subrepresentation (principalSeries B ψ).toRepresentation}
    {f : S.toRepresentation.IntertwiningMap σ} (hf : Function.Surjective f) {b : closedSubgroupPoints G v B}
    (hb : (b : Points G v.Completion) ∈ Subgroup.center (Points G v.Completion)) (w : V) :
    σ b w = (ψ b : ℂ) • w := by
  obtain ⟨s, rfl⟩ := hf w
  have hbB : b ∈ Subgroup.center (closedSubgroupPoints G v B) :=
    Subgroup.mem_center_iff.mpr fun a ↦ Subtype.ext (Subgroup.mem_center_iff.mp hb a)
  -- the modulus character is trivial at `b`, and a translation by `b` on the right is one on the left
  have h : S.toRepresentation b s = (ψ b : ℂ) • s := by
    refine Subtype.ext (Subtype.ext (funext fun g ↦ (congrArg s.1.1 (Subgroup.mem_center_iff.mp hb g)).trans
      ((s.1.2.2 b g).trans ?_)))
    rw [modularCharacter_eq_one_of_mem_center hbB, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, one_mul]
    rfl
  rw [← Representation.IntertwiningMap.isIntertwining _ _ f b s, h, map_smul]

/-- The group of units of the ring of integers of `F_v` is compact. -/
private theorem isCompact_unitGroup (v : Place k F) :
    IsCompact (v.completionPlace.integers.unitGroup : Set v.Completionˣ) := by
  have h : (ValuativeRel.valuation v.Completion).valuationSubring = v.completionPlace.integers :=
    ValuationSubring.toSubring_injective v.integer_completion_eq
  rw [← h, ← unitFiltration_zero]
  exact isCompact_unitFiltration 0

variable {Gd : DualGroup D} {Φ : GeometricFrobenius v} {x : Gd.LGroup k}

/-- **Central cocharacters and the Satake parameter**: let `x` be a Satake parameter of the representation `σ` of
`G(F_v)`. Then `x` is conjugate to `t ⋊ Φ` for a point `t` of the dual torus, given by a homomorphism `τ : Y → ℂˣ`, such
that all central cocharacters `l : 𝔾ₘ → G` over `F_v` satisfy the following: if `l` is conjugate to `y ∈ Y`, then `l(c)`
acts on `σ` by the scalar `τ(y) ^ ord(c)`, for all `c ∈ F_vˣ`. -/
theorem IsSatakeParameter.exists_apply_eval_of_isCentralPoint (hx : IsSatakeParameter Gd Φ σ x) :
    ∃ (g : Gd.Points) (τ : Multiplicative Y →* ℂˣ), x = inl g * (inl (Gd.torusPoint τ) * inr Φ.element) * (inl g)⁻¹ ∧
      ∀ (l : LocalCocharacter G v) (y : Y), HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) →
        l.IsConjugateTo D Φ.embedding y → ∀ (c : v.Completionˣ) (w : V), σ (l.eval v.Completion c) w =
          ((τ (.ofAdd y) ^ v.completionPlace.ord (c : v.Completion) : ℂˣ) : ℂ) • w := by
  obtain ⟨-, B, ψ, τ, hB, hψ, ⟨S, f, hf⟩, ⟨g, rfl⟩, hτ⟩ := hx
  refine ⟨g, τ, rfl, fun l y hl hy c w ↦ ?_⟩
  -- the central cocharacter, as a homomorphism to `B(F_v)`
  let ζ : v.Completionˣ →* closedSubgroupPoints G v B := (l.eval v.Completion).codRestrict _
    (LocalCocharacter.eval_mem_closedSubgroupPoints_of_isCentralPoint hl hB)
  have hζ : Continuous ζ := .subtype_mk (((localPointsEquiv G v).symm.continuous.comp (continuous_pointsHom l)).congr
    fun c ↦ (localPointsEquiv G v).symm_apply_eq.mpr (localPointsEquiv_eval l c).symm) _
  -- the image of the units is compact, so the character `ψ` is trivial on it
  have hunit (u : v.Completionˣ) (hu : v.completionPlace.ord (u : v.Completion) = 0) : ψ (ζ u) = 1 :=
    hψ (v.completionPlace.integers.unitGroup.map ζ) ((isCompact_unitGroup v).image hζ) _
      ⟨u, (v.completionPlace.mem_unitGroup_iff_ord_eq_zero u).mpr hu, rfl⟩
  -- the value at a uniformizer is given by the Satake parameter
  obtain ⟨ϖ, hϖ, hord⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  have hval : ψ (ζ (.mk0 ϖ hϖ)) = τ (.ofAdd y) := hτ l y (LocalCocharacter.isDominant_of_isCentralPoint hl hB)
    (fun j _ ↦ (hy.toLinearMap_root_eq_zero hl j).ge) hy (.mk0 ϖ hϖ) _ hord rfl
  have hc : ψ (ζ c) = τ (.ofAdd y) ^ v.completionPlace.ord (c : v.Completion) := by
    have h := hunit (c / .mk0 ϖ hϖ ^ v.completionPlace.ord (c : v.Completion)) (by
      rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Place.ord_div_zpow _ c.ne_zero hϖ, hord,
        mul_one, sub_self])
    rwa [map_div, map_div, map_zpow, map_zpow, hval, div_eq_one] at h
  exact (principalSeries.apply_eq_smul_of_mem_center hf (b := ζ c) (LocalCocharacter.eval_mem_center hl c) w).trans
    (by rw [hc])

/-- **The value of the central character at a central cocharacter**: let `x` be a Satake parameter of the
representation `σ` of `G(F_v)`, and let `χ` be a character of the dual group that is invariant under the Weil group. It
belongs to a central cocharacter `z : 𝔾ₘ → G` over `F`, and `z(c)` acts on `σ` by the scalar `χ(x) ^ ord(c)`, for all
`c ∈ F_vˣ`. -/
theorem IsSatakeParameter.apply_centralCocharacter (hx : IsSatakeParameter Gd Φ σ x) (χ : Gd.invariantCharacters k)
    (c : v.Completionˣ) (w : V) :
    σ (Cocharacter.pointsHom v.Completion (centralCocharacter (Gd.centralCoweight χ)) c) w =
      ((Gd.extendCharacter χ x ^ v.completionPlace.ord (c : v.Completion) : ℂˣ) : ℂ) • w := by
  obtain ⟨g, τ, rfl, h⟩ := hx.exists_apply_eval_of_isCentralPoint
  rw [Gd.extendCharacter_conj_torusPoint, ← localCocharacter_eval _ v]
  exact h _ _ ((isCentralPoint_centralCocharacter _).localCocharacter v)
    ((isTorusCocharacter_centralTorusCocharacter _).isConjugateTo v _) c w

end Satake

end Functoriality
