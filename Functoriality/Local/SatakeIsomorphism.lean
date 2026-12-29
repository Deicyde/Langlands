/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import Functoriality.Local.SatakeTransform
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Subobjects
import Functoriality.Hecke.Factor
import Functoriality.Local.ReductiveModel.Torus
import Functoriality.Local.SatakeExistence.Main
import Functoriality.Local.SatakeUniqueness.Chamber
import Functoriality.Local.SatakeUniqueness.Dominant
import Functoriality.Local.SatakeUniqueness.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.LinearAlgebra.Basis.OfTriangular
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.RepresentationTheory.HeckeAlgebra.Level

/-!
# The Satake isomorphism

Let `𝒢` be a reductive model over the ring of integers `𝒪` of a nonarchimedean local field `F`, let `K = 𝒢(𝒪)`, and let
`T` be a maximal split torus of `𝒢` with the group `Y₀ = T.CocharacterGroup` of cocharacters and the relative Weyl group
`W₀ = T.weylGroup`. The Satake transform (`Functoriality.Local.SatakeTransform`) is a homomorphism from the Hecke
algebra of `K` with coefficients in `ℂ` to the group algebra `ℂ[Y₀]`. Its definition uses a regular cocharacter `ψ` of
`T`, which determines a Borel subgroup, and a uniformizer.

* `MaximalSplitTorus.satakeEquiv`: the **Satake isomorphism**. The transform is an isomorphism from the Hecke algebra of
  `K` onto the algebra `T.weylInvariants` of the invariants of `W₀` in `ℂ[Y₀]`.
* `MaximalSplitTorus.satakeTransform_eq`: the transform does not depend on `ψ`. It does not depend on the uniformizer
  either (`MaximalSplitTorus.satakeTransform_eq_of_irreducible`).
* `isMulCommutative_heckeFunctionAlgebra_integralPoints`: the Hecke algebra of `K` is commutative.
* `IsHyperspecial.isMulCommutative_heckeFunctionAlgebra`: the Hecke algebra of a hyperspecial subgroup of `G(F_v)` is
  commutative, for a group `G` over a global function field and a place `v`.

The group need not be split, and there is no condition on the characteristic or on the residue field.

## The proof

* The transforms of the indicator functions of double cosets are invariant under `W₀`
  (`Functoriality.Local.SatakeUniqueness.Chamber`), and these functions span the Hecke algebra. So the transform has
  values in the invariants.
* Every orbit of `W₀` contains an antidominant cocharacter (`Functoriality.Local.SatakeUniqueness.WeylGroup`). So an
  invariant is determined by its coefficients at antidominant cocharacters.
* By the Cartan decomposition the indicator functions of the double cosets of `lam(ϖ)`, for the antidominant `lam`, span
  the Hecke algebra. Their transforms are triangular: the coefficient at `lam` is not zero, and the coefficients at all
  other antidominant cocharacters are zero, except at finitely many that are smaller than `lam` in a suitable sense
  (`Functoriality.Local.SatakeUniqueness.Dominant`). So these transforms are a basis of the invariants, and the
  transform is bijective.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*, Publ. Math. IHÉS 18
  (1963).
* P. Cartier, *Representations of `p`-adic groups: a survey*, §4.
-/

@[expose] public section

open CategoryTheory Subgroup TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension Pointwise TauCeti.PointTopology

namespace Functoriality

namespace MaximalSplitTorus

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢} {ϖ : 𝒪[F]} {u : Fˣ} {ψ ψ' : T.CocharacterGroup}

variable (T) in
/-- The algebra of the **invariants of the relative Weyl group** in the group algebra of the group of cocharacters. -/
noncomputable def weylInvariants : Subalgebra ℂ (MonoidAlgebra ℂ T.CocharacterGroup) :=
  FixedPoints.subalgebra ℂ _ (T.weylGroup.map (MonoidAlgebra.domCongrAut (R := ℂ) (A := ℂ)))

/-- An element of the group algebra is invariant under the relative Weyl group if and only if its coefficients are
constant on the orbits. -/
theorem mem_weylInvariants_iff {p : MonoidAlgebra ℂ T.CocharacterGroup} :
    p ∈ T.weylInvariants ↔ ∀ w ∈ T.weylGroup, ∀ μ, p.coeff (w μ) = p.coeff μ := by
  refine ⟨fun h w hw μ ↦ ?_, ?_⟩
  · have h₁ : MonoidAlgebra.domCongr ℂ ℂ w p = p := h ⟨_, w, hw, rfl⟩
    conv_lhs => rw [← h₁, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply]
  · rintro h ⟨_, w, hw, rfl⟩
    ext μ
    refine (MonoidAlgebra.coeff_domCongr w p μ).trans ?_
    rw [← h w hw, MulEquiv.apply_symm_apply]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A subspace of the Hecke algebra that contains the indicator functions of all double cosets is the whole algebra. -/
private theorem eq_top_of_forall_mem {M : Type*} [Group M] {K : Subgroup M} [FiniteStabilizerOrbits M (M ⧸ K)]
    {N : Submodule ℂ (K.HeckeFunctionAlgebra ℂ)} (h : ∀ g, HeckeFunctionAlgebra.indicatorDoubleCoset K ℂ g ∈ N) :
    N = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ?_
  rw [f.eq_finsum_smul_indicatorDoubleCoset]
  exact finsum_induction (· ∈ N) N.zero_mem (fun _ _ ↦ N.add_mem) fun d ↦ N.smul_mem _ (h _)

/-- The Satake transform has values in the invariants of the relative Weyl group. -/
theorem satakeTransform_mem_weylInvariants (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (f : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ) :
    T.satakeTransform u ψ f ∈ T.weylInvariants := by
  have := IsHeckeTriple.top_of_isCompact_of_isOpen 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints
  have h := eq_top_of_forall_mem (N := T.weylInvariants.toSubmodule.comap (T.satakeTransform u ψ)) fun g ↦
    mem_weylInvariants_iff.mpr fun w hw μ ↦ by
      simp only [coeff_satakeTransform_indicatorDoubleCoset h𝒢 hψ hϖ hu,
        satakeCoefficient_weylGroup_apply h𝒢 hψ hϖ hu hw]
  exact h.ge Submodule.mem_top

/-- **The Satake transform does not depend on the Borel subgroup**: it is the same for two regular cocharacters. -/
theorem satakeTransform_eq (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hψ' : IsRegularCocharacter 𝒢 (T.cocharacter ψ')) (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) :
    T.satakeTransform u ψ = T.satakeTransform u ψ' := by
  have := IsHeckeTriple.top_of_isCompact_of_isOpen 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints
  have h := eq_top_of_forall_mem (N := LinearMap.eqLocus (T.satakeTransform u ψ) (T.satakeTransform u ψ')) fun g ↦ by
    rw [LinearMap.mem_eqLocus]
    ext μ
    rw [coeff_satakeTransform_indicatorDoubleCoset h𝒢 hψ hϖ hu,
      coeff_satakeTransform_indicatorDoubleCoset h𝒢 hψ' hϖ hu, satakeCoefficient_eq h𝒢 hψ hψ' hϖ hu]
  exact LinearMap.ext fun f ↦ h.ge Submodule.mem_top

/-- **A triangular linear map is bijective.** Let the vectors `b a`, for `a` in a set `D`, span the space `V`, and let
`S` be a linear map from `V` to the space of functions on `D` with finite support. If `S (b a)` is not zero at `a`, and
all other elements of its support are smaller than `a` with respect to a function `ht : D → ℕ`, then `S` is
bijective. -/
private theorem bijective_of_triangular {k D V : Type*} [Field k] [AddCommGroup V] [Module k V] {S : V →ₗ[k] D →₀ k}
    {b : D → V} (hb : Submodule.span k (Set.range b) = ⊤) (ht : D → ℕ) (h₁ : ∀ a, S (b a) a ≠ 0)
    (h₂ : ∀ a a', S (b a) a' ≠ 0 → a' = a ∨ ht a' < ht a) : Function.Bijective S := by
  let e : Module.Basis D k (D →₀ k) := Finsupp.basisSingleOne
  have h (a) : S (b a) - S (b a) a • e a ∈ Submodule.span k (e '' {a' | ht a' < ht a}) := by
    refine e.mem_span_image.mpr fun a' ha' ↦ ?_
    have hne : a' ≠ a := by
      rintro rfl
      simp [e] at ha'
    exact (h₂ a a' (by simpa [e, hne.symm] using ha')).resolve_left hne
  exact LinearMap.bijective_of_linearIndependent_of_span_eq_top hb
    (e.linearIndependent_of_sub_smul_mem_span_image_apply_lt ht (fun a ↦ (h₁ a).isUnit.isRegular.right) h)
    (e.span_range_eq_top_of_sub_smul_mem_span_image_apply_lt ht (fun a ↦ (h₁ a).isUnit) h)

/-- The Satake transform is a bijection from the Hecke algebra onto the invariants of the relative Weyl group. -/
theorem bijective_satakeTransform (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) :
    Function.Bijective ((T.satakeTransform u ψ).codRestrict (Subalgebra.toSubmodule T.weylInvariants)
      (satakeTransform_mem_weylInvariants h𝒢 hψ hϖ hu)) := by
  have := IsHeckeTriple.top_of_isCompact_of_isOpen 𝒢.isCompact_integralPoints 𝒢.isOpen_integralPoints
  let _ : AddCommGroup (𝒢.integralPoints.HeckeFunctionAlgebra ℂ) := Module.addCommMonoidToAddCommGroup ℂ
  let D := {lam // T.IsDominant ψ lam⁻¹}
  -- the map `ℓ` takes the coefficients at antidominant cocharacters, and it is injective on the invariants
  let ℓ : MonoidAlgebra ℂ T.CocharacterGroup →ₗ[ℂ] D →₀ ℂ :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hℓ (p p' : T.weylInvariants) (h : ℓ p = ℓ p') : p = p' := by
    ext μ
    obtain ⟨w, hw, hdom⟩ := exists_mem_weylGroup_isDominant h𝒢 hψ μ⁻¹
    rw [map_inv] at hdom
    rw [← mem_weylInvariants_iff.mp p.2 w hw, ← mem_weylInvariants_iff.mp p'.2 w hw]
    exact DFunLike.congr_fun h ⟨w μ, hdom⟩
  -- the transforms of the double cosets of `lam(ϖ)`, for antidominant `lam`, are triangular
  let b (lam : D) : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ :=
    .indicatorDoubleCoset _ ℂ (Cocharacter.pointsHom F (T.generic lam.1) u)
  have hS (lam μ) : (ℓ ∘ₗ T.satakeTransform u ψ) (b lam) μ =
      T.satakeCoefficient u ψ (Cocharacter.pointsHom F (T.generic lam.1) u) μ.1 :=
    coeff_satakeTransform_indicatorDoubleCoset h𝒢 hψ hϖ hu _ _
  have hbij : Function.Bijective (ℓ ∘ₗ T.satakeTransform u ψ) := by
    refine bijective_of_triangular (b := b) (eq_top_of_forall_mem fun g ↦ ?_)
      (fun lam ↦ (-T.weightSum ψ lam.1).toNat) (fun lam ↦ ?_) fun lam μ h ↦ ?_
    · -- every double coset contains `lam(ϖ)` for an antidominant `lam`
      obtain ⟨lam, ⟨hlam, h⟩, -⟩ := hψ.existsUnique_mem_doubleCoset h𝒢 hϖ hu g⁻¹
      obtain ⟨k, hk, k', hk', h⟩ := DoubleCoset.mem_doubleCoset.mp h
      have hg : g ∈ DoubleCoset.doubleCoset (Cocharacter.pointsHom F (T.generic lam⁻¹) u) (𝒢.integralPoints : Set _)
          𝒢.integralPoints :=
        DoubleCoset.mem_doubleCoset.mpr ⟨k'⁻¹, inv_mem hk', k⁻¹, inv_mem hk, by
          rw [← inv_inv g, h, pointsHom_generic_inv]
          group⟩
      refine Submodule.subset_span ⟨⟨lam⁻¹, by rwa [inv_inv]⟩, HeckeFunctionAlgebra.ext fun x ↦ ?_⟩
      simp only [b, HeckeFunctionAlgebra.coe_indicatorDoubleCoset, DoubleCoset.doubleCoset_eq_of_mem hg]
    · rw [hS]
      exact Complex.ofReal_ne_zero.mpr (satakeCoefficient_self_ne_zero ψ lam.1 u)
    · rw [hS] at h
      refine (eq_or_weightSum_lt_of_satakeCoefficient_ne_zero h𝒢 hψ hϖ hu lam.2 μ.2 (Complex.ofReal_ne_zero.mp h)).imp
        Subtype.ext fun h ↦ ?_
      have hlam := weightSum_nonpos lam.2
      have hμ := weightSum_nonpos μ.2
      lia
  exact ⟨fun f f' h ↦ hbij.1 (congrArg (ℓ ∘ Subtype.val) h), fun p ↦ (hbij.2 (ℓ p)).imp fun f hf ↦ hℓ _ _ hf⟩

/-- **The Satake isomorphism.** Let `𝒢` be a reductive model over `𝒪[F]` with the group `K` of integral points, and let
`T` be a maximal split torus of `𝒢`. For a regular cocharacter `ψ` of `T` and a uniformizer the Satake transform is an
isomorphism from the Hecke algebra of `K` onto the algebra of the invariants of the relative Weyl group in the group
algebra of the cocharacters of `T`. -/
noncomputable def satakeEquiv (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ ≃ₐ[ℂ] T.weylInvariants :=
  .ofBijective (.codRestrict (.ofLinearMap (T.satakeTransform u ψ) (satakeTransform_one h𝒢 hψ hϖ hu)
    (satakeTransform_mul h𝒢 hψ hϖ hu)) _ (satakeTransform_mem_weylInvariants h𝒢 hψ hϖ hu))
    (bijective_satakeTransform h𝒢 hψ hϖ hu)

/-- The values of the Satake isomorphism are the Satake transforms. -/
@[simp]
theorem coe_satakeEquiv_apply (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    (hϖ : Irreducible ϖ) (hu : (u : F) = ϖ) (f : 𝒢.integralPoints.HeckeFunctionAlgebra ℂ) :
    (satakeEquiv h𝒢 hψ hϖ hu f : MonoidAlgebra ℂ T.CocharacterGroup) = T.satakeTransform u ψ f := rfl

end MaximalSplitTorus

/-- **The Hecke algebra of the integral points is commutative**, for a reductive model over the ring of integers of a
nonarchimedean local field. -/
theorem isMulCommutative_heckeFunctionAlgebra_integralPoints {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}
    (h𝒢 : 𝒢.IsReductive) : IsMulCommutative (𝒢.integralPoints.HeckeFunctionAlgebra ℂ) := by
  obtain ⟨T⟩ := nonempty_maximalSplitTorus h𝒢
  obtain ⟨ψ, hψ⟩ := T.exists_isRegularCocharacter
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let e := MaximalSplitTorus.satakeEquiv h𝒢 hψ hϖ (u := Units.mk0 (ϖ : F) (by simpa using hϖ.ne_zero)) rfl
  exact ⟨⟨fun f f' ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- **The Hecke algebra of a hyperspecial subgroup of `G(F_v)` is commutative.** -/
theorem IsHyperspecial.isMulCommutative_heckeFunctionAlgebra {k F : Type} [Field k] [Field F] [Algebra k F]
    [IsGlobalFunctionField k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
    {K : Subgroup (Points G v.Completion)} (hK : IsHyperspecial G v K) :
    IsMulCommutative (K.HeckeFunctionAlgebra ℂ) := by
  obtain ⟨𝒢, h𝒢, hKG⟩ := hK.exists_smoothModel
  have := isMulCommutative_heckeFunctionAlgebra_integralPoints h𝒢
  let i := (localPointsEquiv G v).toMulEquiv
  obtain rfl : 𝒢.integralPoints.comap i.toMonoidHom = K := Subgroup.ext hKG
  -- the isomorphism `i` embeds the algebra into the Hecke algebra of the integral points
  have h : IsProductAlong i.toMonoidHom i.symm.toMonoidHom 𝒢.integralPoints :=
    ⟨i.symm_apply_apply, fun a b hb ↦ by simp_all, fun g hg ↦ by simpa using hg⟩
  exact ⟨⟨fun f f' ↦ h.heckeAlgHom_injective (R := ℂ) (by rw [map_mul, map_mul, mul_comm'])⟩⟩

end Functoriality
