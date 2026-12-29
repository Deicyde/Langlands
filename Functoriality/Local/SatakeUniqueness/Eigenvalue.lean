/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ChangeOfBorel
public import Functoriality.Local.SatakeTransform
public import Functoriality.Local.SatakeUniqueness.Character
import Functoriality.Group.UnipotentCompact
import Functoriality.Hecke.Cyclic
import Functoriality.Local.ParabolicInduction
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.SatakeUniqueness.Modulus
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Eigenvalues of the Hecke operators on unramified principal series

Let `𝒢` be a reductive model of `G` over the ring of integers of `F_v`, let `K` be the group of integral points, let `T`
be a maximal split torus of `𝒢`, and let `ψ` be a regular cocharacter of `T`. Let `χ` be an unramified character of the
Borel subgroup `P(ψ)(F_v)`, and let `σ` be a constituent of the normalized principal series of `χ`.

The main result `MaximalSplitTorus.heckeOp_apply_eq_smul` says that a vector of `σ` that is fixed by `K` is an
eigenvector of all operators in the Hecke algebra of `K`, or zero. The eigenvalue of a function `f` is the value of `χ`
on the Satake transform of `f`. More precisely, it is the value of the homomorphism of algebras `ℂ[Y₀] → ℂ` that maps a
cocharacter `μ` of `T` to `χ (μ(ϖ))`, for a uniformizer `ϖ`.

## The proof

Let `φ` be a function in the principal series of `χ` that is fixed by `K`. Its value at `n μ(ϖ) k`, for `n ∈ U(ψ)(F_v)`
and `k ∈ K`, is `δ(μ(ϖ)) ^ (1/2) * χ (μ(ϖ)) * φ 1`, because `χ` and the modular character `δ` are trivial on
`U(ψ)(F_v)`. So the claim for `φ` is a case of the theorem `MaximalSplitTorus.heckeOp_rightRegular_eq_smul` on the
Satake transform.

The constituent `σ` is a quotient of a subrepresentation `S` of the principal series. The vector `w` is the image of a
vector of `S`, and the average of this vector over `K` is a function in `S` that is fixed by `K` and has the image `w`.
The Hecke operators commute with homomorphisms of representations.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality.MaximalSplitTorus

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v)} {T : MaximalSplitTorus 𝒢}

/-! ### Functions in the principal series -/

/-- Every element of `U(l)(F_v)` lies in a compact subgroup of `P(l)(F_v)`. -/
private theorem exists_isCompact_mem_of_mem_unipotent {l : LocalCocharacter G v}
    {b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal l)}
    (hb : localPointsEquiv G v b ∈ Cocharacter.unipotent v.Completion l) :
    ∃ C : Subgroup (closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal l)),
      IsCompact (C : Set (closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal l))) ∧ b ∈ C := by
  let Q : ParabolicSubgroup (localGroup G v) := ⟨l⟩
  let j : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal l) →*
      WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion) :=
    (localPointsEquiv G v).toMulEquiv.toMonoidHom.comp (Subgroup.subtype _)
  have hj : Topology.IsClosedEmbedding j := (localPointsEquiv G v).toHomeomorph.isClosedEmbedding.comp
    (isClosed_closedSubgroupPoints _).isClosedEmbedding_subtypeVal
  obtain ⟨C, hC, -, hbC⟩ := Q.exists_isCompact_isOpen_subgroup (Adele.frequently_isUnit_completion v)
    (isCompact_singleton (x := (⟨localPointsEquiv G v b, hb⟩ : Q.unipotentPoints v.Completion)))
  exact ⟨(C.map (Q.unipotentPoints v.Completion).subtype).comap j,
    hj.isCompact_preimage (hC.image continuous_subtypeVal), _, hbC rfl, rfl⟩

/-- The modular character of `P(ψ)(F_v)` at a point `μ(u)` of the split torus, for a regular cocharacter `ψ`. -/
private theorem modularCharacter_eval_generic {ψ : T.CocharacterGroup} (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (μ : T.CocharacterGroup) (u : v.Completionˣ) :
    (MeasureTheory.Measure.modularCharacter (⟨LocalCocharacter.eval (T.generic μ) v.Completion u,
      eval_generic_mem ψ μ u⟩ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ))) : ℝ) =
        T.modulus u ψ μ := by
  let Q : ParabolicSubgroup (localGroup G v) := ⟨T.generic ψ⟩
  -- the group `Z(ψ)(F_v)` is commutative, so the modular character is the modulus character
  have hQ (m m' : Points Q.levi v.Completion) : Commute m m' :=
    (Q.leviPointsMulEquiv v.Completion).injective <| Subtype.ext <| by
      rw [map_mul, map_mul]
      exact hψ.mul_comm_of_mem_levi (Subtype.prop _) (Subtype.prop _)
  let b : closedSubgroupPoints G v Q.ideal := ⟨_, eval_generic_mem ψ μ u⟩
  rw [← modulus_points_eq ψ μ u (p := closedSubgroupPointsEquiv Q b)
    ((coe_closedSubgroupPointsEquiv_apply Q b).trans (localPointsEquiv_eval _ _)),
    Q.modulus_eq_modularCharacter (Q.modularCharacter_levi_eq_one_of_commute hQ),
    ContinuousMulEquiv.modularCharacter_apply]

variable {ψ : T.CocharacterGroup} {ϖ : 𝒪[v.Completion]} {u : v.Completionˣ}
  {χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) →* ℂˣ}

/-- The values of a function `f` in the principal series of an unramified character `χ` that is invariant under right
translation with the integral points: at `n μ(u) k`, for `n ∈ U(ψ)(F_v)` and an integral point `k`, it is the product of
`f 1` with `χ (μ(u))` and with the square root of the modulus character at `μ(u)`. -/
private theorem apply_symm_mul_mul_eq (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hχ : IsUnramifiedCharacter χ)
    {f : Points G v.Completion → ℂ} (hf : f ∈ principalSeries _ χ)
    (hK : ∀ k ∈ 𝒢.integralPoints, ∀ x, f (x * (localPointsEquiv G v).symm k) = f x)
    {n k : WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion)}
    (hn : n ∈ Cocharacter.unipotent v.Completion (T.generic ψ)) (hk : k ∈ 𝒢.integralPoints) (μ : T.CocharacterGroup) :
    f ((localPointsEquiv G v).symm (n * Cocharacter.pointsHom v.Completion (T.generic μ) u * k)) =
      Real.sqrt (T.modulus u ψ μ) * T.satakeCharacter ψ χ u μ * f 1 := by
  let θ := localPointsEquiv G v
  let b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) :=
    ⟨θ.symm n, by
      rw [mem_closedSubgroupPoints_parabolicDefiningHopfIdeal_iff]
      exact (θ.apply_symm_apply n).symm ▸ Cocharacter.unipotent_le_parabolic hn⟩
  let t : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) := ⟨_, eval_generic_mem ψ μ u⟩
  have ht : θ.symm (Cocharacter.pointsHom v.Completion (T.generic μ) u) = t :=
    (ContinuousMulEquiv.symm_apply_eq θ).mpr (localPointsEquiv_eval _ _).symm
  -- the unramified character and the modular character are trivial on `U(ψ)(F_v)`
  obtain ⟨C, hC, hb⟩ := exists_isCompact_mem_of_mem_unipotent (b := b) ((θ.apply_symm_apply n).symm ▸ hn)
  have h₁ := hf.2 b (t * 1)
  rw [modularCharacter_eq_one_of_mem_of_isCompact hC hb, hχ C hC b hb] at h₁
  have h₂ := hf.2 t 1
  rw [modularCharacter_eval_generic hψ] at h₂
  rw [mul_one] at h₁ h₂
  rw [map_mul, hK k hk, map_mul, ht, satakeCharacter_apply, ← h₂]
  simpa using h₁

variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (Points G v.Completion) W}

/-- **The eigenvalues of the Hecke operators on a constituent of an unramified principal series.** Let `χ` be an
unramified character of `P(ψ)(F_v)`, and let `σ` be a constituent of its principal series. The operator of a function
`f` in the Hecke algebra of the integral points multiplies a vector `w` of `σ` that is fixed by the integral points by a
scalar. This scalar is the value of the homomorphism `μ ↦ χ (μ(u))` on the Satake transform of `f`. -/
theorem heckeOp_apply_eq_smul (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : v.Completion) = ϖ) (hχ : IsUnramifiedCharacter χ)
    (hσ : IsConstituentOfPrincipalSeries χ σ) {w : W}
    (hw : ∀ g, localPointsEquiv G v g ∈ 𝒢.integralPoints → σ g w = w) (f : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ) :
    Representation.heckeOp (σ.comp (localPointsEquiv G v).symm.toMulEquiv.toMonoidHom) 𝒢.integralPoints f w =
      MonoidAlgebra.lift ℂ ℂ _ ((Units.coeHom ℂ).comp (T.satakeCharacter ψ χ u)) (T.satakeTransform u ψ f) • w := by
  obtain ⟨S, φ, hφ⟩ := hσ
  let θ := localPointsEquiv G v
  let K : Subgroup (Points G v.Completion) := 𝒢.integralPoints.comap θ.toMulEquiv.toMonoidHom
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (θ.toHomeomorph.isCompact_preimage.mpr 𝒢.isCompact_integralPoints)
  -- the vector `w` is the image of a function `s` that is fixed by the integral points, by averaging
  have := isSmooth_principalSeries _ χ
  have hK : HasUnitProOrder ℂ K := hasUnitProOrder_of_algebra ℂ
  obtain ⟨⟨s, hs⟩, hsw⟩ := Representation.IntertwiningMap.invariantsMap_surjective (V := S.toSubmodule) hK
    (φ.res K.subtype) (by rwa [Representation.IntertwiningMap.coe_res]) ⟨w, fun k ↦ hw k k.2⟩
  replace hsw : φ s = w := by simpa using congrArg Subtype.val hsw
  -- the functions in `S` as functions on the points of the base change of `G`
  let L : Representation.IntertwiningMap (S.toRepresentation.comp θ.symm.toMulEquiv.toMonoidHom)
      (Representation.rightRegular ℂ _ ℂ) :=
    { toLinearMap := LinearMap.funLeft ℂ ℂ θ.symm ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
      isIntertwining' := fun g ↦ LinearMap.ext fun s ↦ funext fun x ↦ by
        rw [LinearMap.comp_apply (Representation.rightRegular ℂ _ ℂ g), Representation.rightRegular_apply]
        exact congrArg s.1.1 (map_mul θ.symm x g).symm }
  have hL : Function.Injective L := fun s s' h ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
    have h : s.1.1 (θ.symm (θ x)) = s'.1.1 (θ.symm (θ x)) := congrFun h (θ x)
    rwa [θ.symm_apply_apply] at h))
  have h := heckeOp_rightRegular_eq_smul h𝒢 hψ hϖ hu (φ := L s) (θ := (Units.coeHom ℂ).comp (T.satakeCharacter ψ χ u))
    (fun n hn μ k hk ↦ ?_) f
  · -- the maps `L` and `φ` commute with the Hecke operators
    have h₁ := hL ((map_heckeOp L f s).trans (h.trans (map_smul L _ s).symm))
    rw [← hsw, ← map_smul, ← h₁]
    simpa only [Representation.IntertwiningMap.coe_res] using
      (map_heckeOp (φ.res θ.symm.toMulEquiv.toMonoidHom) f s).symm
  · -- the values of `L s` at `n μ(u) k`
    rw [show L s 1 = s.1.1 1 from congrArg s.1.1 (map_one θ.symm), smul_eq_mul, ← mul_assoc]
    exact apply_symm_mul_mul_eq hψ hχ s.1.2 (fun k hk ↦ congrFun (congrArg (fun f : S.toSubmodule ↦ f.1.1)
      (hs ⟨θ.symm k, by simpa [K] using hk⟩))) hn hk μ

end Functoriality.MaximalSplitTorus
