/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
public import Functoriality.Local.ReductiveModel.LeadingTerm
import Functoriality.Group.ParabolicPoints
import Functoriality.Local.ReductiveModel.Iwasawa
import Functoriality.Local.ReductiveModel.MinorIntegral
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# The Cartan decomposition for a reductive model

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field, let `K = 𝒢(𝒪[F])`, let `Y` be the group
of the cocharacters of the split torus of some `T : MaximalSplitTorus 𝒢`, and let `ϖ` be a uniformizer.

* `MaximalSplitTorus.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints`: `G(F) = K · Y(ϖ) · K`.
* `MaximalSplitTorus.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints_of_mem_levi`: the decomposition for the
  centralizer `M = Z(λ)(F)` of any `λ ∈ Y`, in the form `M = (K ∩ M) · Y(ϖ) · (K ∩ M)`.
* `IsRegularCocharacter.exists_leadingTerm`: for a regular `ψ ∈ Y` there is a `LeadingTerm` for the subgroups `K ∩ M`,
  `Z(ψ)(F)` and `U(ψ)(F) ∩ M` of `M`, whose character is trivial on the values of the cocharacters that are central in
  `M`. This is the main step of the proof, and it is used again for the coinvariants of unipotent groups.

The element `y ∈ Y` with `g ∈ K y(ϖ) K` is not unique: for example, it can be conjugated by the elements of `K` that
normalize the split torus. That one can choose `y` dominant for a given Borel subgroup, and that this determines `y`, is
not proved here.

## The proof

Let `ψ' = λ ^ a * ψ` for a large `a`. It is regular, and the weights that are positive on `ψ'` are those that are
positive on `λ`, and those that are zero on `λ` and positive on `ψ`. Let `f` and `f₀` be the adjoint minors of `ψ'` and
`λ`. The function `f₀` is a character on `Z(λ)`, and `|f| / |f₀|` is the absolute value of the minor of the group `Z(λ)`
for `ψ`. This is the function `c` in `LeadingTerm.ofMinor`. The absolute value of `f` alone does not work, because it is
not trivial on the centre of `M`. The leading term and the Iwasawa decomposition `M = (K ∩ M) · Z(ψ)(F) · (U(ψ)(F) ∩ M)`
give `M = (K ∩ M) · Z(ψ)(F) · (K ∩ M)` by `LeadingTerm.exists_eq_mul_mul`, and `Z(ψ)(F) = Y(ϖ) · (Z(ψ)(F) ∩ K)`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv
open scoped TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢} {ψ : T.CocharacterGroup} {f : 𝒢.coord}

/-! ### The values of a minor at points over `F` -/

/-- The value at a point of `G` over `F` of a function on the model. -/
private noncomputable def value (f : 𝒢.coord) (g : WithConv (H →ₐ[F] F)) : F := (genericPointsEquiv 𝒢 F g).ofConv f

/-- The values at integral points are integral. -/
private theorem value_mem {k : WithConv (H →ₐ[F] F)} (hk : k ∈ 𝒢.integralPoints) (f : 𝒢.coord) : value f k ∈ 𝒪[F] :=
  genericPointsEquiv_apply_mem hk f

/-- The value of a minor at the identity is `1`. -/
private theorem value_one (hf : IsMinor 𝒢 (T.cocharacter ψ) f) : value f 1 = 1 := by
  rw [value, map_one, hf.apply_one]

/-- A minor for `ψ` is multiplicative for right translations by `P(ψ)`. -/
private theorem value_mul (hf : IsMinor 𝒢 (T.cocharacter ψ) f) {p : WithConv (H →ₐ[F] F)}
    (hp : p ∈ Cocharacter.parabolic F (T.generic ψ)) (g : WithConv (H →ₐ[F] F)) :
    value f (g * p) = value f g * value f p := by
  rw [value, map_mul]
  exact hf.apply_mul F _ _ ((genericPointsEquiv_mem_parabolic_iff _).mpr hp)

/-- A minor for `ψ` is multiplicative for left translations by `P(-ψ)`. -/
private theorem value_mul_of_mem_inv (hf : IsMinor 𝒢 (T.cocharacter ψ) f) {p : WithConv (H →ₐ[F] F)}
    (hp : p ∈ Cocharacter.parabolic F (T.generic ψ⁻¹)) (g : WithConv (H →ₐ[F] F)) :
    value f (p * g) = value f p * value f g := by
  have hp' := (genericPointsEquiv_mem_parabolic_iff _).mpr hp
  rw [MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv] at hp'
  rw [value, map_mul]
  exact hf.mul_apply F _ hp' _

/-- A minor for `ψ` does not vanish on `P(ψ)`. -/
private theorem value_ne_zero (hf : IsMinor 𝒢 (T.cocharacter ψ) f) {p : WithConv (H →ₐ[F] F)}
    (hp : p ∈ Cocharacter.parabolic F (T.generic ψ)) : value f p ≠ 0 := fun h ↦ by
  have h' := value_mul hf hp p⁻¹
  rw [inv_mul_cancel, value_one hf, h, mul_zero] at h'
  exact one_ne_zero h'

/-- A minor for `ψ` is `1` on `U(ψ)`. -/
private theorem value_eq_one (hf : IsMinor 𝒢 (T.cocharacter ψ) f) {u : WithConv (H →ₐ[F] F)}
    (hu : u ∈ Cocharacter.unipotent F (T.generic ψ)) : value f u = 1 :=
  hf.apply_eq_one_of_mem_unipotent ((genericPointsEquiv_mem_unipotent_iff _).mpr hu)

/-- A minor for `ψ` is `1` on the intersection of `Z(ψ)` with `U(ψ')`, for every cocharacter `ψ'` of the split torus. -/
private theorem value_eq_one_of_mem_levi (hf : IsMinor 𝒢 (T.cocharacter ψ) f) {ψ' : T.CocharacterGroup}
    {u : WithConv (H →ₐ[F] F)} (hu : u ∈ Cocharacter.unipotent F (T.generic ψ'))
    (hu' : u ∈ Cocharacter.levi F (T.generic ψ)) : value f u = 1 := by
  set x := genericPointsEquiv 𝒢 F u with hx
  have hxu : x ∈ Cocharacter.unipotent F (T.cocharacter ψ') := (genericPointsEquiv_mem_unipotent_iff _).mpr hu
  have hxl : x ∈ Cocharacter.levi F (T.cocharacter ψ) := (genericPointsEquiv_mem_levi_iff _).mpr hu'
  have h₁ : Cocharacter.genericPoint F (T.cocharacter ψ') ∈
      Cocharacter.parabolic (LaurentPolynomial F) (T.cocharacter ψ) := by
    rw [Cocharacter.genericPoint_eq_pointsHom]
    exact Cocharacter.levi_le_parabolic (MaximalSplitTorus.pointsHom_cocharacter_mem_levi _ _ _)
  have h₂ : Cocharacter.constPoint F x ∈ Cocharacter.parabolic (LaurentPolynomial F) (T.cocharacter ψ) :=
    Cocharacter.levi_le_parabolic (Cocharacter.constPoint_mem_levi hxl)
  have h₃ : (Cocharacter.conjugate F (T.cocharacter ψ') x).ofConv f = LaurentPolynomial.C (x.ofConv f) := by
    rw [Cocharacter.conjugate_apply]
    exact (hf.apply_mul_mul_inv h₁ h₂).trans (Cocharacter.constPoint_ofConv_apply F x f)
  exact (apply_eq_counit_of_mem_unipotent hxu h₃).trans
    ((congrArg (algebraMap 𝒪[F] F) hf.counit_eq_one).trans (map_one _))

/-- A faithful minor for `ψ` detects integral points of `U(ψ)`: if `p * u` is integral for a point `p` of `P(-ψ)` at
which the minor is a unit, then `u` is integral. -/
private theorem mem_integralPoints_of_mul_mem (hf : IsMinor 𝒢 (T.cocharacter ψ) f)
    (hf' : IsFaithfulMinor 𝒢 (T.cocharacter ψ) f) [ValuationRing 𝒪[F]] {p u : WithConv (H →ₐ[F] F)}
    (hp : p ∈ Cocharacter.parabolic F (T.generic ψ⁻¹)) (hu : u ∈ Cocharacter.unipotent F (T.generic ψ))
    (hpu : p * u ∈ 𝒢.integralPoints) {a : 𝒪[F]} (ha : a * value f p = 1) : u ∈ 𝒢.integralPoints := by
  obtain ⟨x, hx⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hpu
  have hp' := (genericPointsEquiv_mem_parabolic_iff _).mpr hp
  rw [MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv] at hp'
  have hu' := (genericPointsEquiv_mem_unipotent_iff _).mpr hu
  -- the left translate by `p * u` is integral, and it is a multiple of the left translate by `u`
  have h₁ : HopfAlgebra.leftTranslationAlgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := F) (genericPointsEquiv 𝒢 F (p * u))) (1 ⊗ₜ f) =
        (1 : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f := by
    have h₀ := DFunLike.congr_fun (AlgHom.pointsBaseChange_def (k := 𝒪[F]) (A := 𝒢.coord) F) x
    rw [← HopfAlgebra.leftTranslationAlgEquiv_pointsBaseChange_tmul, h₀, ← hx]
    rfl
  have h₂ : HopfAlgebra.leftTranslationAlgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := F) (genericPointsEquiv 𝒢 F (p * u))) (1 ⊗ₜ f) =
        value f p • HopfAlgebra.leftTranslationAlgEquiv
          (AlgHom.baseChangePointsMulEquiv (K := F) (genericPointsEquiv 𝒢 F u)) (1 ⊗ₜ f) := by
    rw [map_mul, map_mul, HopfAlgebra.leftTranslationAlgEquiv_mul, AlgEquiv.mul_apply,
      hf.leftTranslationAlgEquiv_eq_smul hp', map_smul]
    rfl
  obtain ⟨y, hy⟩ := hf'.exists_mapValue_eq_of_leftTranslation (A := 𝒪[F]) hf hu'
    (a := a ⊗ₜ HopfAlgebra.leftTranslationAlgEquiv x f) (by
      have h₃ : ((a : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f : F ⊗[𝒪[F]] 𝒢.coord) =
          (a : F) • ((1 : F) ⊗ₜ[𝒪[F]] HopfAlgebra.leftTranslationAlgEquiv x f) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [Algebra.TensorProduct.map_tmul]
      refine h₃.trans ?_
      rw [← h₁, h₂, smul_smul, ha, one_smul])
  exact (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨y, hy⟩

/-- Let the weights that are positive on `ψ'` be those that are positive on `λ`, and those that are zero on `λ` and
positive on `ψ`. Then the sum of the positive weights for `ψ'` and the sum of the positive weights for `λ` agree on
every cocharacter `z` that pairs to zero with all weights that pair to zero with `λ`. -/
private theorem weightSum_eq {lam ψ' z : T.CocharacterGroup}
    (h : ∀ χ ∈ T.weights, (0 < DiagonalizableGroup.pairing χ ψ' ↔ 0 < DiagonalizableGroup.pairing χ lam ∨
      DiagonalizableGroup.pairing χ lam = 0 ∧ 0 < DiagonalizableGroup.pairing χ ψ))
    (hz : ∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam = 0 → DiagonalizableGroup.pairing χ z = 0) :
    T.weightSum ψ' z = T.weightSum lam z := by
  refine finsum_mem_inter_support_eq' _ _ _ fun χ hχ ↦ ?_
  have hχ' : DiagonalizableGroup.pairing χ z ≠ 0 := fun h₀ ↦ hχ (by simp [h₀])
  refine and_congr_right fun hw ↦ (h χ hw).trans ⟨fun h' ↦ h'.elim id fun h'' ↦ absurd (hz χ hw h''.1) hχ', .inl⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- There is a multiplicative absolute value on `F` with the unit ball `𝒪[F]`. -/
private theorem exists_absoluteValue : ∃ v : F →*₀ NNReal, ∀ x, v x ≤ 1 ↔ x ∈ 𝒪[F] := by
  obtain ⟨⟨e, he⟩⟩ := IsRankLeOne.nonempty (R := F)
  refine ⟨e.comp (valuation F).toMonoidWithZeroHom, fun x ↦ ?_⟩
  rw [MonoidWithZeroHom.comp_apply, ← map_one e, he.le_iff_le]
  exact (Valuation.mem_integer_iff _ _).symm

/-! ### The leading term -/

/-- **The leading term for the centralizer of a cocharacter.** Let `ψ` be a regular cocharacter of the split torus of a
reductive model `𝒢`, let `λ` be any cocharacter of it, and let `M = Z(λ)(F)`. There is a leading term for the integral
points of `M`, the torus `Z(ψ)(F)` and the group `U(ψ)(F) ∩ M`. Its character does not change under multiplication with
the values of a cocharacter `z` that pairs to zero with all weights that pair to zero with `λ`. -/
theorem IsRegularCocharacter.exists_leadingTerm (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (lam : T.CocharacterGroup) :
    ∃ L : LeadingTerm (𝒢.integralPoints.subgroupOf (Cocharacter.levi F (T.generic lam)))
        ((Cocharacter.levi F (T.generic ψ)).subgroupOf (Cocharacter.levi F (T.generic lam)))
        ((Cocharacter.unipotent F (T.generic ψ)).subgroupOf (Cocharacter.levi F (T.generic lam))),
      ∀ z : T.CocharacterGroup,
        (∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ lam = 0 → DiagonalizableGroup.pairing χ z = 0) →
        ∀ (u : Fˣ) (s t : (Cocharacter.levi F (T.generic ψ)).subgroupOf (Cocharacter.levi F (T.generic lam))),
          ((t : Cocharacter.levi F (T.generic lam)) : WithConv (H →ₐ[F] F)) =
            Cocharacter.pointsHom F (T.generic z) u → L.χ (s * t) = L.χ s := by
  -- a regular cocharacter `ψ' = λ ^ a * ψ`, and the minors `f` for `ψ'` and `f₀` for `λ`
  obtain ⟨a₀, ha₀⟩ := exists_forall_pairing_pow_mul lam ψ
  replace ha₀ := ha₀ a₀ le_rfl
  obtain ⟨ψ', hψ'⟩ : ∃ ψ', ψ' = lam ^ a₀ * ψ := ⟨_, rfl⟩
  rw [← hψ'] at ha₀
  have hreg : IsRegularCocharacter 𝒢 (T.cocharacter ψ') := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦
    (isRegularCocharacter_iff h𝒢).mp hψ χ hχ ((ha₀ χ hχ).2.mp h).2
  let f := adjointMinor (T.cocharacter ψ')
  let f₀ := adjointMinor (T.cocharacter lam)
  have hf : IsMinor 𝒢 (T.cocharacter ψ') f := isMinor_adjointMinor _
  have hf₀ : IsMinor 𝒢 (T.cocharacter lam) f₀ := isMinor_adjointMinor _
  obtain ⟨v, hv⟩ := exists_absoluteValue (F := F)
  have hZ : Cocharacter.levi F (T.generic ψ) ≤ Cocharacter.levi F (T.generic ψ') :=
    levi_generic_le h𝒢 fun χ hχ h ↦ absurd h ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ)
  let M : Subgroup (WithConv (H →ₐ[F] F)) := Cocharacter.levi F (T.generic lam)
  have hM (m : M) : (m : WithConv (H →ₐ[F] F)) ∈ Cocharacter.parabolic F (T.generic lam) :=
    Cocharacter.levi_le_parabolic m.2
  have hU (u : M) (hu : (u : WithConv (H →ₐ[F] F)) ∈ Cocharacter.unipotent F (T.generic ψ)) :
      (u : WithConv (H →ₐ[F] F)) ∈ Cocharacter.unipotent F (T.generic ψ') :=
    hψ' ▸ (mem_unipotent_generic_pow_mul_iff a₀ u.2).mpr hu
  have hP (p : M) (hp : (p : WithConv (H →ₐ[F] F)) ∈ Cocharacter.parabolic F (T.generic ψ⁻¹)) :
      (p : WithConv (H →ₐ[F] F)) ∈ Cocharacter.parabolic F (T.generic ψ'⁻¹) := by
    rw [hψ', mul_inv, ← inv_pow]
    refine (mem_parabolic_generic_pow_mul_iff a₀ ?_).mpr hp
    rw [MaximalSplitTorus.generic_inv, Cocharacter.levi_oppositeCocharacter]
    exact p.2
  -- the function `|f| / |f₀|` on `M = Z(λ)(F)` is multiplicative for `P(ψ')` and `P(-ψ')`, and it is `1` on `U(ψ)`
  let c (m : M) : ℝ := v (value f m) / v (value f₀ m)
  have hmul (g p : M) (hp : (p : WithConv (H →ₐ[F] F)) ∈ Cocharacter.parabolic F (T.generic ψ')) :
      c (g * p) = c g * c p := by
    simp only [c, Subgroup.coe_mul, value_mul hf hp, value_mul hf₀ (hM p), map_mul, NNReal.coe_mul, mul_div_mul_comm]
  have hmul' (p g : M) (hp : (p : WithConv (H →ₐ[F] F)) ∈ Cocharacter.parabolic F (T.generic ψ'⁻¹)) :
      c (p * g) = c p * c g := by
    simp only [c, Subgroup.coe_mul, value_mul_of_mem_inv hf hp, value_mul hf₀ (hM g), map_mul, NNReal.coe_mul,
      mul_div_mul_comm]
  have hc (u : M) (hu : (u : WithConv (H →ₐ[F] F)) ∈ Cocharacter.unipotent F (T.generic ψ)) : c u = 1 := by
    simp [c, value_eq_one hf (hU u hu), value_eq_one_of_mem_levi hf₀ hu u.2]
  have hpos (t : M) (ht : (t : WithConv (H →ₐ[F] F)) ∈ Cocharacter.levi F (T.generic ψ)) : 0 < c t :=
    div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      ((map_ne_zero v).mpr (value_ne_zero hf (Cocharacter.levi_le_parabolic (hZ ht))))))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr (value_ne_zero hf₀ (hM t)))))
  -- the function `f₀` is a unit at the integral points of `M`
  have hK (k : M) (hk : (k : WithConv (H →ₐ[F] F)) ∈ 𝒢.integralPoints) : v (value f₀ k) = 1 := by
    have h₁ := value_mul hf₀ (Cocharacter.levi_le_parabolic (inv_mem k.2)) (k : WithConv (H →ₐ[F] F))
    rw [mul_inv_cancel, value_one hf₀] at h₁
    have h₂ := mul_le_mul_right ((hv _).mpr (value_mem (inv_mem hk) f₀)) (v (value f₀ k))
    rw [← map_mul, ← h₁, map_one, mul_one] at h₂
    exact le_antisymm ((hv _).mpr (value_mem hk f₀)) h₂
  refine ⟨LeadingTerm.ofMinor (P' := (Cocharacter.parabolic F (T.generic ψ⁻¹)).subgroupOf M) c (fun t ↦ c t)
    (fun p ↦ c p) (fun g ↦ by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · simp [c, value_one hf, value_one hf₀]
  · intro k hk
    simp only [c, hK k hk, NNReal.coe_one, div_one]
    exact NNReal.coe_le_one.mpr ((hv _).mpr (value_mem hk f))
  · exact fun t ↦ hpos _ t.2
  · intro g t u hu
    rw [hmul _ _ (Cocharacter.unipotent_le_parabolic (hU u hu)), hc u hu, mul_one,
      hmul _ _ (Cocharacter.levi_le_parabolic (hZ t.2))]
  · exact fun p g ↦ hmul' _ _ (hP _ p.2)
  · refine fun t ↦ ⟨⟨t, ?_⟩, rfl, rfl⟩
    refine Subgroup.mem_subgroupOf.mpr (Cocharacter.levi_le_parabolic ?_)
    rw [MaximalSplitTorus.generic_inv, Cocharacter.levi_oppositeCocharacter]
    exact t.2
  · exact hψ.exists_eq_mul_mul_subgroupOf h𝒢 lam
  · -- the Iwasawa decomposition of `M` for the opposite group
    intro m
    have hψ₂ : IsRegularCocharacter 𝒢 (T.cocharacter ψ⁻¹) := by
      rw [MaximalSplitTorus.cocharacter, BialgHom.cocharacter_inv]
      exact hψ.oppositeCocharacter
    obtain ⟨k, hk, t, u, hu, h⟩ := hψ₂.exists_eq_mul_mul_subgroupOf h𝒢 lam m⁻¹
    refine ⟨⟨(t * u : M)⁻¹, inv_mem (mul_mem (Cocharacter.levi_le_parabolic t.2)
      (Cocharacter.unipotent_le_parabolic hu))⟩, k⁻¹, inv_mem hk, ?_⟩
    rw [← mul_inv_rev, ← mul_assoc, ← h, inv_inv]
  · -- integral points in the big cell
    intro p u hu hpu h
    have h₁ : v (value f ((p : M) * u : M)) = 1 := by
      have h₂ : c ((p : M) * u) = v (value f ((p : M) * u : M)) := by
        simp only [c, hK _ (Subgroup.mem_subgroupOf.mp hpu), NNReal.coe_one, div_one]
      exact_mod_cast h₂.symm.trans h
    have h₂ : value f ((p : M) * u : M) = value f (p : M) := by
      rw [Subgroup.coe_mul, value_mul hf (Cocharacter.unipotent_le_parabolic (hU u hu)), value_eq_one hf (hU u hu),
        mul_one]
    rw [h₂] at h₁
    refine mem_integralPoints_of_mul_mem hf (hreg.isFaithfulMinor_adjointMinor h𝒢) (hP _ p.2) (hU u hu) hpu
      (a := ⟨(value f (p : M))⁻¹, (hv _).mp (by rw [map_inv₀, h₁, inv_one])⟩) (inv_mul_cancel₀ ?_)
    exact fun h₀ ↦ by simp [h₀] at h₁
  · -- the values of a central cocharacter
    intro z hz u s t ht
    change c (s * t : (Cocharacter.levi F (T.generic ψ)).subgroupOf M) = c s
    have h₁ (y : T.CocharacterGroup) :
        value (adjointMinor (T.cocharacter y)) (t : M) = ((u ^ T.weightSum y z : Fˣ) : F) := by
      rw [ht, value, genericPointsEquiv_pointsHom, T.ofConv_pointsHom_adjointMinor]
    have h₂ : c t = 1 := by
      simp only [c, f, f₀, h₁, weightSum_eq (fun χ hχ ↦ (ha₀ χ hχ).1) hz]
      exact div_self (by simp)
    exact (hmul _ _ (Cocharacter.levi_le_parabolic (hZ t.2))).trans (by rw [h₂, mul_one])

/-! ### The Cartan decomposition -/

/-- **Cartan decomposition for the centralizer of a cocharacter.** Let `λ` be a cocharacter of the split torus of a
reductive model `𝒢`, and let `ϖ` be a uniformizer. Every element of `Z(λ)(F)` is a product `k * y(ϖ) * k'` with integral
points `k` and `k'` of `Z(λ)` and a cocharacter `y` of the split torus. -/
theorem MaximalSplitTorus.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints_of_mem_levi
    (T : MaximalSplitTorus 𝒢) (h𝒢 : 𝒢.IsReductive) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ)
    {lam : T.CocharacterGroup} {m : WithConv (H →ₐ[F] F)} (hm : m ∈ Cocharacter.levi F (T.generic lam)) :
    ∃ k ∈ 𝒢.integralPoints ⊓ Cocharacter.levi F (T.generic lam), ∃ y : T.CocharacterGroup,
      ∃ k' ∈ 𝒢.integralPoints ⊓ Cocharacter.levi F (T.generic lam),
        m = k * Cocharacter.pointsHom F (T.generic y) u * k' := by
  obtain ⟨ψ, hψ⟩ := T.exists_isRegularCocharacter
  obtain ⟨L, -⟩ := hψ.exists_leadingTerm h𝒢 lam
  have hM : IsClosed (Cocharacter.levi F (T.generic lam) : Set (WithConv (H →ₐ[F] F))) :=
    ParabolicSubgroup.isClosed_leviPoints F (P := ⟨T.generic lam⟩)
  obtain ⟨k, hk, s, k', hk', h⟩ := L.exists_eq_mul_mul (hψ.exists_eq_mul_mul_subgroupOf h𝒢 lam)
    (hM.isClosedEmbedding_subtypeVal.isCompact_preimage 𝒢.isCompact_integralPoints)
    (𝒢.isOpen_integralPoints.preimage continuous_subtypeVal) ⟨m, hm⟩
  -- the middle factor is an element of `Z(ψ)(F) = Y(ϖ) · (Z(ψ)(F) ∩ 𝒢(𝒪[F]))`
  obtain ⟨y, t₀, ht₀, hs⟩ := hψ.exists_eq_pointsHom_mul_integralPoints h𝒢 hϖ hu s.2
  have ht₀' : t₀ ∈ Cocharacter.levi F (T.generic lam) := by
    rw [← inv_mul_eq_iff_eq_mul.mpr hs]
    exact mul_mem (inv_mem (pointsHom_generic_mem_levi y lam u)) s.1.2
  refine ⟨k, ⟨hk, k.2⟩, y, t₀ * k', mul_mem ⟨ht₀, ht₀'⟩ ⟨hk', k'.2⟩, ?_⟩
  rw [← mul_assoc, mul_assoc (k : WithConv (H →ₐ[F] F)), ← hs]
  exact congrArg Subtype.val h

/-- **Cartan decomposition.** Let `𝒢` be a reductive model with a split torus as in `MaximalSplitTorus`, and let `ϖ` be
a uniformizer. Every element of `G(F)` is a product `k * y(ϖ) * k'` with integral points `k` and `k'` and a cocharacter
`y` of the split torus. -/
theorem MaximalSplitTorus.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints (T : MaximalSplitTorus 𝒢)
    (h𝒢 : 𝒢.IsReductive) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ) (g : WithConv (H →ₐ[F] F)) :
    ∃ k ∈ 𝒢.integralPoints, ∃ y : T.CocharacterGroup, ∃ k' ∈ 𝒢.integralPoints,
      g = k * Cocharacter.pointsHom F (T.generic y) u * k' := by
  -- the case of the trivial cocharacter `λ`
  obtain ⟨k, hk, y, k', hk', h⟩ := T.exists_eq_integralPoints_mul_pointsHom_mul_integralPoints_of_mem_levi h𝒢 hϖ hu
    (lam := 1) (m := g) (by rw [levi_generic_one]; exact Subgroup.mem_top g)
  exact ⟨k, hk.1, y, k', hk'.1, h⟩

end Functoriality
