/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.RootGroups
public import Functoriality.Group.RootGroups.Generation
public import Functoriality.Group.RootSpaces.Base
public import Functoriality.Group.RootSpaces.Centralizer
public import Functoriality.Group.RootSpaces.Levi
public import Functoriality.Group.RootSpaces.Levi.Restrict
public import Functoriality.Group.RootSpaces.PositiveRoots
public import Functoriality.Lemmas.TorusLieAlgebra
public import Functoriality.Lemmas.WeylGroupOrder
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Infinitesimal
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.DualNumber.Convolution
import TauCeti.Algebra.DualNumber.Map
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.IntegralValues

/-!
# Weight-space Lie bracket grading, invariant forms, and Weyl group order transfer on `Lie(G)`

Let `G = Spec H` be a connected reductive affine group over a field `k` of arbitrary characteristic, equipped with a
split maximal torus `T` of rank `r` and associated root datum `P = SplitMaximalTorus.rootDatum hH T`. In
`Functoriality.Lemmas.WeylGroupOrder`, the equivalence between non-divisibility of the Weyl group order by `char(k)`
and existence of a nondegenerate invariant symmetric bilinear form that remains nondegenerate on the centre of every
Levi subalgebra (Theorem 4.8, page 48) is proved for the abstract root datum `P` and its Chevalley Lie algebra.

This file builds the direct bridge from the actual Lie algebra `𝔤 = Module.Dual k (Bialgebra.CotangentSpace k H)` of
`G` and its scheme-theoretic subgroups to `WeylGroupOrder`:

1. **Infinitesimal adjoint invariance and weight-space Lie bracket grading (arbitrary characteristic).**
   * `adjointLieAut_dualNumberPoint_one_tmul` and `lieInvariant_of_forall_isOrthogonal_adjointLieAut`: a bilinear form
     on `Lie(G)` whose base changes are preserved by the group adjoint action `Derivation.adjointLieAut` on dual-number
     points is invariant for the Lie bracket in arbitrary characteristic.
   * `lie_mem_adjointWeightSpace_ofAdd`, `lie_mem_adjointWeightSpace_inv`, `lie_mem_adjointWeightSpace_neg`: the Lie
     bracket on `Lie(G)` respects the character grading `[𝔤_χ, 𝔤_ψ] ⊆ 𝔤_{χ * ψ}` (and additively
     `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α + β}`), sending opposite weight spaces into the trivial-weight space `𝔤_1`.
   * `mem_adjointWeightSpace_one_iff_exists_torusLie`, `lie_eq_zero_of_mem_adjointWeightSpace_one`, and
     `splitTorusLieEquiv`: in arbitrary characteristic, `𝔤_1` coincides with the image of `torusLie T`, is abelian, and
     is canonically isomorphic to `k ⊗[ℤ] X_*(T)` with `[h, x] = dχ(h) • x` (`splitTorusLieEquiv_lie`).

2. **Orthogonality and nondegeneracy decomposition of invariant symmetric forms on `Lie(G)`.**
   * Under Lie-bracket invariance, `Φ(𝔤_α, 𝔤_β) = 0` whenever `d(α + β) ≠ 0` on `Lie(T)`
     (`lieInvariant_eq_zero_of_characterDifferential_ne_zero`, `lieInvariant_eq_zero_of_dotPairing_baseChange_ne_zero`).
   * Under scheme-theoretic `T`-invariance (tested at the universal point of `T`), `Φ(𝔤_χ, 𝔤_ψ) = 0` whenever
     `χ * ψ ≠ 1` over any base ring or field, including `𝔽_2` (`torusUniversalInvariant_eq_zero_of_mul_ne_one`).
   * `nondegenerate_iff_restrict_one_and_rootSpaces`: for any symmetric form `Φ` on `Lie(G)` satisfying weight-space
     orthogonality, `Φ` is nondegenerate on `Lie(G)` if and only if its restriction to `𝔤_1 = Lie(T)` is nondegenerate
     and every pair of opposite root lines `𝔤_α`, `𝔤_{α⁻¹}` pairs nondegenerately.

3. **Cartan-coroot commutator formula, standard Levi centres, and `(2) ⇒ (1)` of Theorem 4.8 on `G`.**
   * `lie_derivationComp_of_hasOppositeRootRelation`, `lie_tangentVector_of_hasOppositeRootRelation`, and
     `lie_tangentVector_rootGroups`: differentiating the `SL₂` opposite-root relation in second-order dual numbers
     `k[ε][ε]` proves `⁅e_i, e_{-i}⁆ = splitTorusLieEquiv hH T (1 ⊗ₜ P.coroot i)` for any system of root groups
     `D : T.RootGroups P` in arbitrary characteristic, yielding `Φ(h, d(α_i^∨)(1)) = Φ(e_i, e_{-i}) · dα_i(h)`
     (`bilinForm_splitTorusLieEquiv_coroot`) and `invariantLieFormOfRootGroups`.
   * `standardLeviDefiningHopfIdeal`, `standardLeviLieSubalgebra`, `mem_center_standardLeviLieSubalgebra_iff`, and
     `standardLeviCenterEquiv`: for any base `b` of `P` and subset `J ⊆ b.support` of simple roots, an integral
     separating coweight (`exists_standardCoweight`) realizes the standard Levi subgroup of `G` as a connected
     reductive centralizer containing `T`, with Lie subalgebra `𝔤_1 ⊔ ⨆_{i ∈ leviRoots P b J} 𝔤_{α_i}` and centre
     canonically isomorphic to `leviCenter k P (Subtype.val '' J)` in every characteristic.
   * `not_dvd_card_rootDatum_weylGroup_of_lieInvariant`, `not_dvd_card_rootDatum_weylGroup_of_groupInvariant`, and
     `not_dvd_card_weylGroup_of_groupInvariant`: unconditional transfer of Theorem 4.8 `(2) ⇒ (1)` (page 48) directly
     onto `G` and its scheme-theoretic Weyl group `N_G(T)(k) / T(k)`.
-/

@[expose] public section

open CategoryTheory TensorProduct DualNumber TrivSqZeroExt TauCeti TauCeti.Bialgebra
  TauCeti.AdditiveGroup TauCeti.Cocharacter WithConv

universe u v w

namespace Functoriality

/-! ### Infinitesimal adjoint action and group-invariant bilinear forms -/

section Infinitesimal

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

/-- Over any commutative ring `R`, the dual-number point `1 + ε d` in `G(R[ε])` attached to a tangent vector `d` acts
on `1 ⊗ₜ x` in `R[ε] ⊗[R] Lie(G)` by `1 ⊗ₜ x + ε ⊗ₜ ⁅d, x⁆`. -/
theorem adjointLieAut_dualNumberPoint_one_tmul (d x : Module.Dual R (CotangentSpace R H)) :
    Derivation.adjointLieAut R H R[ε]
        (Derivation.cotangentLinearEquiv (B := R) d).dualNumberPoint
        (1 ⊗ₜ[R] x) =
      1 ⊗ₜ[R] x + (ε : R[ε]) ⊗ₜ[R] ⁅d, x⁆ := by
  let C := CounitAlgebra R H R
  let d' := Derivation.cotangentLinearEquiv (B := R) d
  let x' := Derivation.cotangentLinearEquiv (B := R) x
  let gC : WithConv (H →ₐ[R] DualNumber C) :=
    (derivationMulEquivTangentKer R H R (Multiplicative.ofAdd d')).val
  let φ : DualNumber C →ₐ[R] R[ε] := (CounitAlgebra.algEquivSelf R H R).toAlgHom.dualNumberMap
  have hcomm_alg (r : R) : CounitAlgebra.algEquivSelf R H R (algebraMap R C r) = r :=
    (CounitAlgebra.algEquivSelf R H R).commutes r
  have hg : AlgHom.mapValue φ gC = d'.dualNumberPoint := by
    refine ofConv_injective (AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_)
    · rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.dualNumberMap_fst,
        AlgEquiv.coe_toAlgHom, show gC = _ from rfl, TauCeti.derivationMulEquivTangentKer_apply_fst,
        CounitAlgebra.algebraMap_apply, Derivation.dualNumberPoint_apply, fst_add,
        fst_inl, fst_inr, add_zero]
      exact CounitAlgebra.algEquivSelf_apply R H R _
    · rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.dualNumberMap_snd,
        AlgEquiv.coe_toAlgHom, show gC = _ from rfl, TauCeti.derivationMulEquivTangentKer_apply_snd,
        toAdd_ofAdd, Derivation.dualNumberPoint_apply, snd_add, snd_inl, snd_inr, zero_add]
  have hC : Derivation.adjointLieAut R H (DualNumber C) gC (1 ⊗ₜ[R] x) =
      1 ⊗ₜ[R] x + (ε : DualNumber C) ⊗ₜ[R] ⁅d, x⁆ := by
    apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := DualNumber C)).injective
    rw [Derivation.tangentScalarExtensionEquiv_adjointLieAut]
    ext a
    apply (CounitAlgebra.algEquivSelf R H (DualNumber C)).injective
    have h1 : Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := DualNumber C)
        (1 ⊗ₜ[R] x) =
        Derivation.mapValue ((inlAlgHom R C C).comp
          (CounitAlgebra.algEquivSelf R H R).symm.toAlgHom) x' := by
      rw [Derivation.tangentScalarExtensionEquiv_tmul, one_smul]
      refine congrArg (fun f ↦ Derivation.mapValue f x') (AlgHom.ext fun r ↦ ?_)
      change inl (algebraMap R C r) = inl ((CounitAlgebra.algEquivSelf R H R).symm r)
      congr 1
      apply (CounitAlgebra.algEquivSelf R H R).injective
      rw [AlgEquiv.apply_symm_apply, hcomm_alg]
    rw [h1, Derivation.adDerivation_dualNumber_apply, map_add,
      Derivation.tangentScalarExtensionEquiv_tmul, Derivation.tangentScalarExtensionEquiv_tmul,
      one_smul, add_apply, map_add, algEquivSelf_derivation_smul_apply]
    congr 1
    · rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map]
      change inl (x' a) = inl (algebraMap R C (CounitAlgebra.algEquivSelf R H R (x' a)))
      congr 1
      apply (CounitAlgebra.algEquivSelf R H R).injective
      rw [hcomm_alg]
    · rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map,
        Derivation.cotangentLinearEquiv_bracket]
      change inr (⁅d', x'⁆ a) =
        (ε : DualNumber C) * inl (algebraMap R C (CounitAlgebra.algEquivSelf R H R (⁅d', x'⁆ a)))
      have heps (c : C) : (ε : DualNumber C) * inl c = inr c := by ext <;> simp
      rw [heps]
      congr 1
      apply (CounitAlgebra.algEquivSelf R H R).injective
      rw [hcomm_alg]
  have hnat := Derivation.rTensor_adjointLieAut (R := R) (H := H) φ gC (1 ⊗ₜ[R] x)
  rw [hg, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hnat
  rw [← hnat, hC, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]
  congr 2
  change φ ε = ε
  simp [φ]

/-- **Group-invariant bilinear forms on `Lie(G)` are Lie-bracket invariant** in arbitrary characteristic. Even
invariance under `R[ε]`-points of `G` suffices. -/
theorem lieInvariant_of_isOrthogonal_dualNumberPoints
    (Φ : LinearMap.BilinForm R (Module.Dual R (CotangentSpace R H)))
    (hΦ : ∀ g : WithConv (H →ₐ[R] R[ε]),
      (Φ.baseChange R[ε]).IsOrthogonal (Derivation.adjointLieAut R H R[ε] g).toLinearMap) :
    Φ.lieInvariant (Module.Dual R (CotangentSpace R H)) := by
  intro x y z
  have hg := hΦ (Derivation.cotangentLinearEquiv (B := R) x).dualNumberPoint
    (1 ⊗ₜ[R] y) (1 ⊗ₜ[R] z)
  change (Φ.baseChange R[ε])
      (Derivation.adjointLieAut R H R[ε] _ (1 ⊗ₜ[R] y))
      (Derivation.adjointLieAut R H R[ε] _ (1 ⊗ₜ[R] z)) =
    (Φ.baseChange R[ε]) (1 ⊗ₜ[R] y) (1 ⊗ₜ[R] z) at hg
  rw [adjointLieAut_dualNumberPoint_one_tmul, adjointLieAut_dualNumberPoint_one_tmul] at hg
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
    one_mul, mul_one, DualNumber.eps_mul_eps] at hg
  have hsnd := congrArg TrivSqZeroExt.snd hg
  simp only [snd_add, snd_smul, snd_one, snd_eps, smul_zero, smul_eq_mul,
    mul_one, add_zero] at hsnd
  linear_combination hsnd

/-- **Scheme-theoretic `G`-adjoint invariance implies Lie-bracket invariance** in arbitrary characteristic. -/
theorem lieInvariant_of_forall_isOrthogonal_adjointLieAut
    (Φ : LinearMap.BilinForm R (Module.Dual R (CotangentSpace R H)))
    (hΦ : ∀ (A : Type u) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)),
      (Φ.baseChange A).IsOrthogonal (Derivation.adjointLieAut R H A g).toLinearMap) :
    Φ.lieInvariant (Module.Dual R (CotangentSpace R H)) :=
  lieInvariant_of_isOrthogonal_dualNumberPoints Φ (hΦ R[ε])

end Infinitesimal

/-! ### Weight-space Lie bracket grading and the Lie algebra of a split maximal torus -/

section WeightGrading

section GeneralRing

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

/-- Additive-character form of the weight-space Lie bracket grading `[𝔤_α, 𝔤_β] ⊆ 𝔤_{α + β}`. -/
theorem lie_mem_adjointWeightSpace_ofAdd {M : Type*} [AddCommGroup M]
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)} {α β : M}
    {x y : Module.Dual R (CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd β)) :
    ⁅x, y⁆ ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (α + β)) := by
  rw [ofAdd_add]
  exact Derivation.lie_mem_adjointWeightSpace_mul hx hy

/-- Multiplicative opposite weight spaces bracket into the trivial-weight space: `[𝔤_χ, 𝔤_{χ⁻¹}] ⊆ 𝔤_1`. -/
theorem lie_mem_adjointWeightSpace_inv {M : Type*} [CommGroup M]
    {π : H →ₐc[R] MonoidAlgebra R M} {χ : M}
    {x y : Module.Dual R (CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace π χ)
    (hy : y ∈ Derivation.adjointWeightSpace π χ⁻¹) :
    ⁅x, y⁆ ∈ Derivation.adjointWeightSpace π 1 := by
  simpa only [mul_inv_cancel] using Derivation.lie_mem_adjointWeightSpace_mul hx hy

/-- Additive opposite weight spaces bracket into the trivial-weight space: `[𝔤_α, 𝔤_{-α}] ⊆ 𝔤_1`. -/
theorem lie_mem_adjointWeightSpace_neg {M : Type*} [AddCommGroup M]
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)} {α : M}
    {x y : Module.Dual R (CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-α))) :
    ⁅x, y⁆ ∈ Derivation.adjointWeightSpace π 1 := by
  rw [← ofAdd_zero, ← add_neg_cancel α]
  exact lie_mem_adjointWeightSpace_ofAdd hx hy

end GeneralRing

section SplitReductive

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- In arbitrary characteristic, the trivial-weight space `𝔤_1` of `Lie(G)` under a split maximal torus `T` of a
connected reductive group `G` is the image of `torusLie T`. -/
theorem mem_adjointWeightSpace_one_iff_exists_torusLie
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : 𝔤} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      ∃ d, torusLie T d = x := by
  refine (Functoriality.mem_adjointWeightSpace_one_iff hH T).trans ?_
  rw [T.definingIdeal_eq_kerOfSurjective, BialgHom.lieSubalgebra_kerOfSurjective, LieHom.mem_range]
  refine exists_congr fun d ↦ ?_
  rw [torusLie_eq, LieEquiv.symm_apply_eq, Derivation.cotangentDualLieEquiv_apply,
    derivationCompLieHom_apply]

/-- In arbitrary characteristic, the trivial-weight space `𝔤_1 = Lie(T)` of `Lie(G)` is abelian: `[𝔱, 𝔱] = 0`. -/
theorem lie_eq_zero_of_mem_adjointWeightSpace_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x y : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1)
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨d, rfl⟩ := (mem_adjointWeightSpace_one_iff_exists_torusLie hH T).mp hx
  exact (torusLie_lie T d (χ := 0) hy).trans (by rw [map_zero, zero_smul])

/-- In arbitrary characteristic, `torusLie T` is commutative on all tangent vectors of `T`. -/
theorem torusLie_lie_torusLie_of_reductive
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (d d') :
    ⁅torusLie T d, torusLie T d'⁆ = 0 :=
  lie_eq_zero_of_mem_adjointWeightSpace_one hH T
    ((mem_adjointWeightSpace_one_iff_exists_torusLie hH T).mpr ⟨d, rfl⟩)
    ((mem_adjointWeightSpace_one_iff_exists_torusLie hH T).mpr ⟨d', rfl⟩)

/-- Canonical `k`-linear coordinate equivalence `(k ⊗[ℤ] (I → ℤ)) ≃ₗ[k] (I → k)` for a finite index type `I`. -/
noncomputable def coweightBaseChangeEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    (k ⊗[ℤ] (I → ℤ)) ≃ₗ[k] (I → k) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i : I ↦ Module.Dual.baseChange k (LinearMap.proj i))
    (∑ i : I, (LinearMap.toSpanSingleton k (k ⊗[ℤ] (I → ℤ)) (1 ⊗ₜ[ℤ] Pi.single i (1 : ℤ))).comp
      (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp [LinearMap.pi_apply, map_sum, Module.Dual.baseChange_apply_tmul, Pi.single_apply])
    (LinearMap.ext fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, LinearMap.id_apply] at hu hv ⊢
        rw [hu, hv]
      | tmul a y =>
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
          LinearMap.pi_apply, Module.Dual.baseChange_apply_tmul, LinearMap.toSpanSingleton_apply,
          smul_tmul', LinearMap.id_apply]
        have hy : y = ∑ i : I, y i • Pi.single i (1 : ℤ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hy, tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tmul_smul, zsmul_eq_mul, smul_eq_mul]
        congr 1
        ring)

@[simp]
theorem coweightBaseChangeEquiv_tmul {I : Type*} [Fintype I] [DecidableEq I]
    (a : k) (y : I → ℤ) (i : I) :
    coweightBaseChangeEquiv (k := k) I (a ⊗ₜ[ℤ] y) i = a * (y i : k) := by
  simp [coweightBaseChangeEquiv, Module.Dual.baseChange_apply_tmul, mul_comm]

/-- **Canonical identification `k ⊗[ℤ] X_*(T) ≃ₗ[k] 𝔤_1` in arbitrary characteristic.** -/
noncomputable def splitTorusLieEquiv
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    (k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ)) ≃ₗ[k]
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 :=
  (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r))).trans <|
    (SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))).symm.trans <|
      LinearEquiv.ofBijective
        ((torusLie T).toLinearMap.codRestrict
          (Derivation.adjointWeightSpace T.coordinateMap.hom 1) fun d ↦
            (mem_adjointWeightSpace_one_iff_exists_torusLie hH T).mpr ⟨d, rfl⟩)
        ⟨fun _ _ h ↦ torusLie_injective T (congrArg Subtype.val h),
          fun ⟨_, hx⟩ ↦
            let ⟨d, hd⟩ := (mem_adjointWeightSpace_one_iff_exists_torusLie hH T).mp hx
            ⟨d, Subtype.ext hd⟩⟩

theorem coe_splitTorusLieEquiv_apply
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ)) :
    (splitTorusLieEquiv hH T h : 𝔤) =
      torusLie T ((SplitTorus.tangentLinearEquiv (R := k) (B := k)
        (I := ULift.{u} (Fin r))).symm
          (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r)) h)) :=
  rfl

theorem characterDifferential_tangentLinearEquiv_symm_coweightBaseChangeEquiv
    (h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ)) (χ : ULift.{u} (Fin r) →₀ ℤ) :
    characterDifferential
      ((SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))).symm
        (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r)) h)) χ =
      Module.Dual.baseChange k (SplitTorus.dotPairing χ) h := by
  induction h using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [map_add, map_add, map_add, add_apply, hu, hv, map_add]
  | tmul a y =>
    induction χ using Finsupp.induction_linear with
    | zero => simp
    | add χ₁ χ₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | single s n =>
      have hsingle : Finsupp.single s n = n • Finsupp.single s (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_zsmul, LinearMap.map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      have hd : characterDifferential
          ((SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))).symm
            (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r)) (a ⊗ₜ[ℤ] y)))
          (Finsupp.single s 1) =
          SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))
            ((SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))).symm
              (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r)) (a ⊗ₜ[ℤ] y))) s := by
        rw [SplitTorus.tangentLinearEquiv_apply, characterDifferential_apply]
      have hdot : SplitTorus.dotPairing (Finsupp.single s 1) y = y s := by simp
      rw [hd, LinearEquiv.apply_symm_apply, coweightBaseChangeEquiv_tmul,
        Module.Dual.baseChange_apply_tmul, hdot, Algebra.smul_def, eq_intCast, mul_comm]

/-- **Torus Lie action on weight spaces:** `[h, x] = dχ(h) • x` for `h ∈ k ⊗[ℤ] X_*(T)` and `x ∈ 𝔤_χ`. -/
theorem splitTorusLieEquiv_lie
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ))
    {χ : ULift.{u} (Fin r) →₀ ℤ} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
    ⁅(splitTorusLieEquiv hH T h : 𝔤), x⁆ =
      Module.Dual.baseChange k (SplitTorus.dotPairing χ) h • x := by
  rw [coe_splitTorusLieEquiv_apply, torusLie_lie T _ hx,
    characterDifferential_tangentLinearEquiv_symm_coweightBaseChangeEquiv]

/-- For the root datum `P = SplitMaximalTorus.rootDatum hH T`, `[h, e_i] = (P.root' i).baseChange k h • e_i`. -/
theorem splitTorusLieEquiv_lie_root
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ))
    (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd ((SplitMaximalTorus.rootDatum hH T).root i))) :
    ⁅(splitTorusLieEquiv hH T h : 𝔤), x⁆ =
      ((SplitMaximalTorus.rootDatum hH T).root' i).baseChange k h • x := by
  rw [splitTorusLieEquiv_lie hH T h hx]
  congr 1
  change Module.Dual.baseChange k (SplitTorus.dotPairing _) h =
    Module.Dual.baseChange k
      ((SplitMaximalTorus.rootDatum hH T).toLinearMap ((SplitMaximalTorus.rootDatum hH T).root i)) h
  rw [SplitMaximalTorus.rootDatum_toLinearMap]

/-- Under `cotangentLinearEquiv`, `splitTorusLieEquiv hH T (1 ⊗ₜ y)` is the differential of the cocharacter of `y`
evaluated at the unit tangent vector of `𝔾ₘ`. -/
theorem cotangentLinearEquiv_splitTorusLieEquiv_one_tmul
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (y : ULift.{u} (Fin r) → ℤ) :
    Derivation.cotangentLinearEquiv (B := k) (splitTorusLieEquiv hH T (1 ⊗ₜ[ℤ] y) : 𝔤) =
      derivationComp (B := k)
        (T.coordinateMap.hom.cocharacter (SplitTorus.dotPairing.coweightCocharacter y))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := by
  rw [coe_splitTorusLieEquiv_apply, torusLie_eq, Derivation.cotangentDualLieEquiv_symm_apply,
    LinearEquiv.apply_symm_apply, ← T.coordinateMap.hom.cocharacter_id_comp,
    derivationComp_comp, LinearMap.comp_apply]
  congr 1
  apply SplitTorus.derivation_ext
  intro s
  apply (CounitAlgebra.algEquivSelf k _ k).injective
  have hL : CounitAlgebra.algEquivSelf k _ k
      (((SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := ULift.{u} (Fin r))).symm
        (coweightBaseChangeEquiv (k := k) (ULift.{u} (Fin r)) (1 ⊗ₜ[ℤ] y)))
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single s 1)) 1)) =
      (y s : k) := by
    rw [← SplitTorus.tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply,
      coweightBaseChangeEquiv_tmul, one_mul]
  rw [hL, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgHom.cocharacter_id_single]
  have hpair := SplitTorus.dotPairing.pairing_coweightCocharacter
    (Multiplicative.ofAdd (Finsupp.single s 1)) y
  have hdot : SplitTorus.dotPairing (Finsupp.single s 1) y = y s := by simp
  rw [toAdd_ofAdd, hdot, DiagonalizableGroup.pairing_def] at hpair
  rw [hpair, ← LaurentPolynomial.T, MultiplicativeGroup.tangentLinearEquiv_symm_apply_T,
    zsmul_one]

end SplitReductive

end WeightGrading

/-! ### Orthogonality and nondegeneracy decomposition of invariant forms on `Lie(G)` -/

section FormOrthogonality

section UniversalTorusInvariance

variable {R : Type u} {H : Type v} {M : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup M] [Module.Finite R (CotangentSpace R H)] [Module.Projective R (CotangentSpace R H)]

/-- **Scheme-theoretic `T`-invariance implies weight-space orthogonality** over any commutative ring `R` (including
finite fields such as `𝔽_2`): if the base change of `Φ` to `R[M]` is preserved by the universal `T`-point
`toConv (π : H →ₐ[R] R[M])`, then `Φ x y = 0` whenever `χ * ψ ≠ 1`, `x ∈ 𝔤_χ`, and `y ∈ 𝔤_ψ`. -/
theorem torusUniversalInvariant_eq_zero_of_mul_ne_one
    (π : H →ₐc[R] MonoidAlgebra R M)
    (Φ : LinearMap.BilinForm R (Module.Dual R (CotangentSpace R H)))
    (hΦ : (Φ.baseChange (MonoidAlgebra R M)).IsOrthogonal
      (Derivation.adjointLieAut R H (MonoidAlgebra R M)
        (toConv (π : H →ₐ[R] MonoidAlgebra R M))).toLinearMap)
    {χ ψ : M} (hχψ : χ * ψ ≠ 1)
    {x y : Module.Dual R (CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace π χ)
    (hy : y ∈ Derivation.adjointWeightSpace π ψ) :
    Φ x y = 0 := by
  let _ := Derivation.adjointComodule (R := R) (H := H)
  let gT : WithConv (H →ₐ[R] MonoidAlgebra R M) := toConv (π : H →ₐ[R] MonoidAlgebra R M)
  have hact {α : M} {z : Module.Dual R (CotangentSpace R H)}
      (hz : z ∈ Derivation.adjointWeightSpace π α) :
      Derivation.adjointLieAut R H (MonoidAlgebra R M) gT (1 ⊗ₜ[R] z) =
        MonoidAlgebra.single α (1 : R) ⊗ₜ[R] z := by
    rw [Derivation.adjointLieAut_apply, Derivation.adjointLieEquiv_apply,
      ← Derivation.adjointComodule_endOfPoint_eq_adjointActionHom
        (CommAlgCat.of R (MonoidAlgebra R M)) gT]
    have hend := Derivation.endOfPoint_tmul_of_mem_adjointWeightSpace π
      (AlgHom.id R (MonoidAlgebra R M)) 1 hz
    simpa [gT] using hend
  have horth := hΦ (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)
  change (Φ.baseChange (MonoidAlgebra R M))
      (Derivation.adjointLieAut R H (MonoidAlgebra R M) gT (1 ⊗ₜ[R] x))
      (Derivation.adjointLieAut R H (MonoidAlgebra R M) gT (1 ⊗ₜ[R] y)) =
    (Φ.baseChange (MonoidAlgebra R M)) (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y) at horth
  rw [hact hx, hact hy, LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
    MonoidAlgebra.single_mul_single, one_mul, one_mul] at horth
  have hcoeff := congrArg (fun p : MonoidAlgebra R M ↦ p.coeff (1 : M)) horth
  classical
  simp only [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, hχψ.symm, ↓reduceIte] at hcoeff
  exact hcoeff.symm

end UniversalTorusInvariance

private theorem mem_adjointWeightSpace_of_eq {R H M : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup M] [Module.Finite R (CotangentSpace R H)]
    [Module.Projective R (CotangentSpace R H)]
    (π : H →ₐc[R] MonoidAlgebra R M) {χ₁ χ₂ : M} (h : χ₁ = χ₂)
    {v : Module.Dual R (CotangentSpace R H)} (hv : v ∈ Derivation.adjointWeightSpace π χ₁) :
    v ∈ Derivation.adjointWeightSpace π χ₂ :=
  h ▸ hv

private theorem iSupIndep_adjointWeightSpace {R H M : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup M] [Module.Finite R (CotangentSpace R H)]
    [Module.Projective R (CotangentSpace R H)] (π : H →ₐc[R] MonoidAlgebra R M) :
    iSupIndep (Derivation.adjointWeightSpace π) := by
  classical
  exact (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep

section SplitReductiveForms

private theorem exists_sum_of_mem_biSup_finset {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq ι] {S : Finset ι} {P : ι → Submodule R M} {z : M}
    (hz : z ∈ ⨆ i ∈ S, P i) :
    ∃ f : ι → M, (∀ i ∈ S, f i ∈ P i) ∧ ∑ i ∈ S, f i = z := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hz
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hz]⟩
  | @insert a S ha ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    obtain ⟨g, hg, rfl⟩ := ih hv
    refine ⟨fun i ↦ if i = a then u else g i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hiS
      · simpa using hu
      · have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
        simpa [hia] using hg i hiS
    · simp only [Finset.sum_insert ha, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hiS ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hiS)
      simp [hia]

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- **Lie-bracket invariance implies weight-space orthogonality whenever `d(α + β) ≠ 0` on `Lie(T)`.** -/
theorem lieInvariant_eq_zero_of_characterDifferential_ne_zero
    (T : SplitMaximalTorus k H r) {Φ : LinearMap.BilinForm k 𝔤} (hΦ : Φ.lieInvariant 𝔤)
    {α β : ULift.{u} (Fin r) →₀ ℤ}
    {d : Derivation k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
      (CounitAlgebra k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) k)}
    (hd : characterDifferential d (α + β) ≠ 0)
    {x y : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β)) :
    Φ x y = 0 := by
  have hinv := hΦ (torusLie T d) x y
  rw [torusLie_lie T d hx, torusLie_lie T d hy, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul] at hinv
  have hsum : characterDifferential d (α + β) * Φ x y = 0 := by
    rw [map_add]
    linear_combination hinv
  exact (mul_eq_zero.mp hsum).resolve_left hd

/-- Coordinate form of bracket-invariance weight orthogonality: if `α + β` does not vanish on `k ⊗[ℤ] X_*(T)`, then
`Φ(𝔤_α, 𝔤_β) = 0`. -/
theorem lieInvariant_eq_zero_of_dotPairing_baseChange_ne_zero
    (T : SplitMaximalTorus k H r) {Φ : LinearMap.BilinForm k 𝔤} (hΦ : Φ.lieInvariant 𝔤)
    {α β : ULift.{u} (Fin r) →₀ ℤ}
    (hne : Module.Dual.baseChange k (SplitTorus.dotPairing (α + β)) ≠ 0)
    {x y : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β)) :
    Φ x y = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hne
  rw [← characterDifferential_tangentLinearEquiv_symm_coweightBaseChangeEquiv h (α + β)] at hh
  exact lieInvariant_eq_zero_of_characterDifferential_ne_zero T hΦ hh hx hy

/-- **Nondegeneracy decomposition of weight-orthogonal symmetric forms on `Lie(G)`** in arbitrary characteristic: a
symmetric bilinear form `Φ` on `Lie(G)` with `Φ(𝔤_χ, 𝔤_ψ) = 0` whenever `χ * ψ ≠ 1` is nondegenerate on `Lie(G)` if and
only if its restriction to `𝔤_1 = Lie(T)` is nondegenerate and every pair of opposite root spaces `𝔤_α`, `𝔤_{α⁻¹}`
pairs nondegenerately. -/
theorem nondegenerate_iff_restrict_one_and_rootSpaces
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {Φ : LinearMap.BilinForm k 𝔤} (hSymm : Φ.IsSymm)
    (hOrth : ∀ (χ ψ : SplitTorus.characterGroup (ULift.{u} (Fin r))), χ * ψ ≠ 1 →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom χ,
      ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom ψ, Φ x y = 0) :
    Φ.Nondegenerate ↔
      (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate ∧
        ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
          ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α, x ≠ 0 →
          ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α⁻¹, y ≠ 0 → Φ x y ≠ 0 := by
  have hSymm1 : (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).IsSymm :=
    ⟨fun x y ↦ hSymm.eq x y⟩
  rw [LinearMap.BilinForm.Nondegenerate, LinearMap.BilinForm.Nondegenerate,
    hSymm.isRefl.nondegenerate_iff_separatingLeft,
    hSymm1.isRefl.nondegenerate_iff_separatingLeft]
  refine ⟨fun hN ↦ ⟨fun ⟨h, hh⟩ hh0 ↦ Subtype.ext ?_, fun α hα x hx hx0 y hy hy0 hxy ↦ hx0 ?_⟩,
    fun ⟨hT, hR⟩ z hz ↦ ?_⟩
  · refine hN h fun w ↦ ?_
    refine weightSpace_induction T (p := fun w ↦ Φ h w = 0) (fun ψ w hw ↦ ?_) (map_zero _)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) w
    by_cases hψ : ψ = 0
    · subst hψ
      exact hh0 ⟨w, hw⟩
    · have hne : (1 : SplitTorus.characterGroup (ULift.{u} (Fin r))) *
          Multiplicative.ofAdd ψ ≠ 1 := by
        rw [one_mul]
        exact fun h ↦ hψ (ofAdd_eq_one.mp h)
      exact hOrth 1 (Multiplicative.ofAdd ψ) hne h hh w hw
  · refine hN x fun w ↦ ?_
    refine weightSpace_induction T (p := fun w ↦ Φ x w = 0) (fun ψ w hw ↦ ?_) (map_zero _)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) w
    by_cases hψ : Multiplicative.ofAdd ψ = α⁻¹
    · have hw' : w ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α⁻¹ :=
        mem_adjointWeightSpace_of_eq T.coordinateMap.hom hψ hw
      have hαinv := inv_mem_nontrivialAdjointWeights hH T hα
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨y, hy⟩ (by simpa using hy0)).mp
        (finrank_adjointWeightSpace_eq_one hH T hαinv) ⟨w, hw'⟩
      have hcw : c • y = w := congrArg Subtype.val hc
      rw [← hcw, map_smul, hxy, smul_zero]
    · have hne : α * Multiplicative.ofAdd ψ ≠ 1 := by
        intro hm
        exact hψ (mul_eq_one_iff_eq_inv.mp (mul_comm α _ ▸ hm))
      exact hOrth α (Multiplicative.ofAdd ψ) hne x hx w hw
  · classical
    let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    let S := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).toFinset
    have htop : Derivation.adjointWeightSpace T.coordinateMap.hom 1 ⊔
        ⨆ α ∈ S, Derivation.adjointWeightSpace T.coordinateMap.hom α = ⊤ := by
      simpa [S] using Derivation.sup_iSup_adjointWeightSpace_eq_top T.coordinateMap.hom
    have hmem : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ⊔
        ⨆ α ∈ S, Derivation.adjointWeightSpace T.coordinateMap.hom α :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨f, hf, rfl⟩ := exists_sum_of_mem_biSup_finset hz₂
    have hz₁_zero : z₁ = 0 := by
      have hsub : (⟨z₁, hz₁⟩ : Derivation.adjointWeightSpace T.coordinateMap.hom 1) = 0 := by
        refine hT ⟨z₁, hz₁⟩ fun ⟨w, hw⟩ ↦ ?_
        have htot := hz w
        rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply] at htot
        have hsum0 : ∑ α ∈ S, Φ (f α) w = 0 := by
          refine Finset.sum_eq_zero fun α hαS ↦ ?_
          have hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
            (Set.Finite.mem_toFinset _).mp hαS
          exact hOrth α 1 (by rw [mul_one]; exact (Derivation.mem_nontrivialAdjointWeights.mp hα).1)
            (f α) (hf α hαS) w hw
        rw [hsum0, add_zero] at htot
        exact htot
      exact congrArg Subtype.val hsub
    have hf_zero : ∀ α ∈ S, f α = 0 := by
      intro α hαS
      by_contra hne0
      have hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
        (Set.Finite.mem_toFinset _).mp hαS
      have hαinv : α⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
        inv_mem_nontrivialAdjointWeights hH T hα
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (Derivation.mem_nontrivialAdjointWeights.mp hαinv).2
      have htot := hz y
      rw [hz₁_zero, zero_add, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single α] at htot
      · exact hR α hα (f α) (hf α hαS) hne0 y hy hy0 htot
      · intro β hβS hβα
        have hβne : β * α⁻¹ ≠ 1 := fun hm ↦ hβα (mul_inv_eq_one.mp hm)
        exact hOrth β α⁻¹ hβne (f β) (hf β hβS) y hy
      · intro hnot; exact absurd hαS hnot
    rw [hz₁_zero, zero_add, Finset.sum_eq_zero hf_zero]

end SplitReductiveForms

end FormOrthogonality

/-! ### Opposite-root commutator formula and `InvariantLieForm` from `Lie(G)` -/

section CartanCoroot

section OppositeRootBracket

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- **Infinitesimal `SL₂` commutator formula on derivations** over any commutative ring `R`: if `x, y : 𝔾ₐ → G` and a
cocharacter `l : 𝔾ₘ → G` satisfy the opposite-root relation with constant `c` over second-order dual numbers `R[ε][ε]`,
then the Lie bracket of the unit tangent vectors of `x` and `y` equals `c` times the unit tangent vector of `l`. -/
theorem lie_derivationComp_of_hasOppositeRootRelation
    {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R} {c : R}
    (h : BialgHom.HasOppositeRootRelation x y l (algebraMap R (R[ε][ε]) c)) :
    ⁅derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1),
      derivationComp (B := R) y ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)⁆ =
      c • derivationComp (B := R) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1) := by
  let A := R[ε][ε]
  let ε₁ : A := inl (ε : R[ε])
  let ε₂ : A := (ε : A)
  have hε₁_sq : ε₁ * ε₁ = 0 := by
    change inl (ε : R[ε]) * inl (ε : R[ε]) = 0
    rw [← inl_mul, eps_mul_eps, inl_zero]
  have hε₂_sq : ε₂ * ε₂ = 0 := eps_mul_eps
  have h12_sq : (algebraMap R A c * (ε₁ * ε₂)) * (algebraMap R A c * (ε₁ * ε₂)) = 0 := by
    calc (algebraMap R A c * (ε₁ * ε₂)) * (algebraMap R A c * (ε₁ * ε₂))
        = algebraMap R A c * algebraMap R A c * (ε₁ * ε₁) * (ε₂ * ε₂) := by ring
      _ = 0 := by rw [hε₁_sq, mul_zero, zero_mul]
  let p : Aˣ :=
    { val := 1 + algebraMap R A c * (ε₁ * ε₂)
      inv := 1 - algebraMap R A c * (ε₁ * ε₂)
      val_inv := by
        calc (1 + algebraMap R A c * (ε₁ * ε₂)) * (1 - algebraMap R A c * (ε₁ * ε₂))
            = 1 - (algebraMap R A c * (ε₁ * ε₂)) * (algebraMap R A c * (ε₁ * ε₂)) := by ring
          _ = 1 := by rw [h12_sq, sub_zero]
      inv_val := by
        calc (1 - algebraMap R A c * (ε₁ * ε₂)) * (1 + algebraMap R A c * (ε₁ * ε₂))
            = 1 - (algebraMap R A c * (ε₁ * ε₂)) * (algebraMap R A c * (ε₁ * ε₂)) := by ring
          _ = 1 := by rw [h12_sq, sub_zero] }
  have hp_inv_u : (↑p⁻¹ : A) * ε₁ = ε₁ := by
    change (1 - algebraMap R A c * (ε₁ * ε₂)) * ε₁ = ε₁
    calc (1 - algebraMap R A c * (ε₁ * ε₂)) * ε₁
        = ε₁ - algebraMap R A c * (ε₁ * ε₁) * ε₂ := by ring
      _ = ε₁ := by rw [hε₁_sq, mul_zero, zero_mul, sub_zero]
  have hp_inv_v : (↑p⁻¹ : A) * ε₂ = ε₂ := by
    change (1 - algebraMap R A c * (ε₁ * ε₂)) * ε₂ = ε₂
    calc (1 - algebraMap R A c * (ε₁ * ε₂)) * ε₂
        = ε₂ - algebraMap R A c * ε₁ * (ε₂ * ε₂) := by ring
      _ = ε₂ := by rw [hε₂_sq, mul_zero, sub_zero]
  have hrel := (BialgHom.hasOppositeRootRelation_iff.mp h) ε₁ ε₂ p rfl
  rw [hp_inv_u, hp_inv_v] at hrel
  let dx := derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)
  let dy := derivationComp (B := R) y ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)
  let dl := derivationComp (B := R) l
    ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)
  let χ₁ : R[ε] →ₐ[R] A := inlAlgHom R R[ε] R[ε]
  let ψ₂ : R[ε] →ₐ[R] A := (inlAlgHom R R R).dualNumberMap
  have hψ₂_eps : ψ₂ ε = ε₂ := AlgHom.dualNumberMap_eps _
  have hχ₁_eps : χ₁ ε = ε₁ := rfl
  let ω : R[ε] →ₐ[R] A :=
    DualNumber.lift ⟨(Algebra.ofId R A, algebraMap R A c * (ε₁ * ε₂)), h12_sq,
      fun _ ↦ mul_comm _ _⟩
  have hga (z : H →ₐc[R] SymmetricAlgebra R R) (φ : R[ε] →ₐ[R] A) :
      z.mapDomain (gaPointsMulEquiv.symm (.ofAdd (φ ε))) =
        AlgHom.mapValue φ
          (derivationComp (B := R) z
            ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)).dualNumberPoint := by
    rw [← Derivation.mapDomain_dualNumberPoint, ← BialgHom.mapDomain_mapValue_apply]
    congr 1
    apply gaPointsMulEquiv.injective
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    have hpt : ((gaTangentLinearEquiv (R := R) (B := R)).symm 1).dualNumberPoint =
        gaPointsMulEquiv.symm (.ofAdd (ε : R[ε])) := by
      apply ofConv_injective
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext_ring
      change (((gaTangentLinearEquiv (R := R) (B := R)).symm 1).dualNumberPoint).ofConv
          (SymmetricAlgebra.ι R R 1) =
        (gaPointsMulEquiv.symm (.ofAdd (ε : R[ε]))).ofConv (SymmetricAlgebra.ι R R 1)
      rw [Derivation.dualNumberPoint_apply, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd,
        SymmetricAlgebra.counit_ι, map_zero, inl_zero, zero_add]
      have hval : CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) R
          (((gaTangentLinearEquiv (R := R) (B := R)).symm 1) (SymmetricAlgebra.ι R R 1)) = 1 := by
        rw [← gaTangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]
      rw [hval]
      ext <;> simp
    rw [hpt, mapValue_gaPointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd,
      toAdd_ofAdd]
  have hx_pt : x.mapDomain (gaPointsMulEquiv.symm (.ofAdd ε₁)) =
      AlgHom.mapValue χ₁ dx.dualNumberPoint := hga x χ₁
  have hy_pt : y.mapDomain (gaPointsMulEquiv.symm (.ofAdd ε₂)) =
      AlgHom.mapValue ψ₂ dy.dualNumberPoint := by
    rw [← hψ₂_eps]
    exact hga y ψ₂
  have hl_pt : pointsHom A l p = AlgHom.mapValue ω dl.dualNumberPoint := by
    rw [pointsHom_apply, ← Derivation.mapDomain_dualNumberPoint,
      ← BialgHom.mapDomain_mapValue_apply]
    congr 1
    apply ofConv_injective
    rw [ofConv_toConv]
    symm
    apply laurentEval_unique p
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      Derivation.dualNumberPoint_apply, LaurentPolynomial.counit_T, map_one,
      MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, one_zsmul, map_add]
    change ω (1 : R[ε]) + ω (ε : R[ε]) = 1 + algebraMap R A c * (ε₁ * ε₂)
    rw [map_one]
    simp [ω]
  rw [hx_pt, hy_pt, hl_pt] at hrel
  have hlin := congrArg (fun g : WithConv (H →ₐ[R] A) ↦ toConv g.ofConv.toLinearMap) hrel
  simp only [AlgHom.toLinearMap_convMul, Derivation.toConv_toLinearMap_mapValue_dualNumberPoint] at hlin
  have hcomp₁ : (χ₁.comp (inlAlgHom R R R)).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom =
      (Algebra.ofId R A).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom := by ext
  have hcomp₂ : (ψ₂.comp (inlAlgHom R R R)).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom =
      (Algebra.ofId R A).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom := by ext
  have hcompω : (ω.comp (inlAlgHom R R R)).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom =
      (Algebra.ofId R A).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom := by ext
  have hω_eps : ω ε = algebraMap R A c * (ε₁ * ε₂) := DualNumber.lift_apply_eps _
  rw [hcomp₁, hcomp₂, hcompω, hχ₁_eps, hψ₂_eps, hω_eps] at hlin
  let Ψ := AlgHom.convPostcomp (C := H) ((Algebra.ofId R A).comp (CounitAlgebra.algEquivSelf R H R).toAlgHom)
  let X := Ψ (toConv (dx : H →ₗ[R] CounitAlgebra R H R))
  let Y := Ψ (toConv (dy : H →ₗ[R] CounitAlgebra R H R))
  let L := Ψ (toConv (dl : H →ₗ[R] CounitAlgebra R H R))
  change (1 + ε₁ • X) * (1 + ε₂ • Y) =
    (1 + ε₂ • Y) * (1 + (algebraMap R A c * (ε₁ * ε₂)) • L) * (1 + ε₁ • X) at hlin
  have hLHS : (1 + ε₁ • X) * (1 + ε₂ • Y) = 1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (X * Y) := by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, add_assoc]
  have hRHS : (1 + ε₂ • Y) * (1 + (algebraMap R A c * (ε₁ * ε₂)) • L) * (1 + ε₁ • X) =
      1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (Y * X) + (algebraMap R A c * (ε₁ * ε₂)) • L := by
    have hε₂_12 : ε₂ * (algebraMap R A c * (ε₁ * ε₂)) = 0 := by
      calc ε₂ * (algebraMap R A c * (ε₁ * ε₂)) = algebraMap R A c * ε₁ * (ε₂ * ε₂) := by ring
        _ = 0 := by rw [hε₂_sq, mul_zero]
    have h12_ε₁ : (algebraMap R A c * (ε₁ * ε₂)) * ε₁ = 0 := by
      calc (algebraMap R A c * (ε₁ * ε₂)) * ε₁ = algebraMap R A c * (ε₁ * ε₁) * ε₂ := by ring
        _ = 0 := by rw [hε₁_sq, mul_zero, zero_mul]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hε₂_12, h12_ε₁, zero_smul,
      add_zero, mul_comm ε₂ ε₁]
    abel
  rw [hLHS, hRHS] at hlin
  have hsub : (ε₁ * ε₂) • (X * Y - Y * X) = (algebraMap R A c * (ε₁ * ε₂)) • L := by
    have h' := congrArg (fun z ↦ z - (1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (Y * X))) hlin
    have hl : 1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (X * Y) -
        (1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (Y * X)) = (ε₁ * ε₂) • (X * Y - Y * X) := by
      rw [smul_sub]; abel
    have hr : 1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (Y * X) + (algebraMap R A c * (ε₁ * ε₂)) • L -
        (1 + ε₁ • X + ε₂ • Y + (ε₁ * ε₂) • (Y * X)) = (algebraMap R A c * (ε₁ * ε₂)) • L := by
      abel
    rwa [hl, hr] at h'
  have hbra : X * Y - Y * X = Ψ (toConv ((⁅dx, dy⁆ : Derivation R H _) : H →ₗ[R] _)) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    rfl
  rw [hbra] at hsub
  ext a
  apply (CounitAlgebra.algEquivSelf R H R).injective
  have ha := LinearMap.congr_fun (congrArg WithConv.ofConv hsub) a
  have hΨ (f : H →ₗ[R] CounitAlgebra R H R) :
      (Ψ (toConv f)).ofConv a = algebraMap R R[ε][ε] (CounitAlgebra.algEquivSelf R H R (f a)) := rfl
  simp only [ofConv_smul, LinearMap.smul_apply, L, hΨ] at ha
  have h1 (r : R) : snd (snd ((ε₁ * ε₂) • algebraMap R R[ε][ε] r)) = r := by
    change snd (snd ((inl (ε : R[ε]) * (ε : R[ε][ε])) * algebraMap R R[ε][ε] r)) = r
    rw [mul_comm, ← Algebra.smul_def]
    simp
  have h2 (r : R) : snd (snd ((algebraMap R A c * (ε₁ * ε₂)) • algebraMap R R[ε][ε] r)) = c * r := by
    change snd (snd ((algebraMap R R[ε][ε] c * (inl (ε : R[ε]) * (ε : R[ε][ε]))) *
      algebraMap R R[ε][ε] r)) = c * r
    rw [mul_right_comm, ← map_mul, ← Algebra.smul_def]
    simp
  have hval := congrArg (fun z : R[ε][ε] ↦ snd (snd z)) ha
  rw [h1, h2] at hval
  exact hval.trans (by rw [← smul_eq_mul, ← map_smul]; rfl)

/-- Cotangent-dual Lie algebra form of `lie_derivationComp_of_hasOppositeRootRelation`. -/
theorem lie_tangentVector_of_hasOppositeRootRelation
    {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R} {c : R}
    (h : BialgHom.HasOppositeRootRelation x y l (algebraMap R (R[ε][ε]) c)) :
    ⁅tangentVector x, tangentVector y⁆ =
      c • (Derivation.cotangentLinearEquiv (B := R)).symm
        (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)) := by
  apply (Derivation.cotangentLinearEquiv (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_bracket, cotangentLinearEquiv_tangentVector,
    cotangentLinearEquiv_tangentVector, map_smul, LinearEquiv.apply_symm_apply]
  exact lie_derivationComp_of_hasOppositeRootRelation h

end OppositeRootBracket

section GroupCorootFormula

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- **Cartan-coroot commutator formula on `Lie(G)`** in arbitrary characteristic: for any system of root groups
`D : T.RootGroups (SplitMaximalTorus.rootDatum hH T)` and any root `i`, the bracket of the tangent vectors of the `i`-th
and opposite root groups equals `splitTorusLieEquiv hH T (1 ⊗ₜ P.coroot i)`. -/
theorem lie_tangentVector_rootGroups
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (D : T.RootGroups (SplitMaximalTorus.rootDatum hH T))
    (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ⁅tangentVector (D.rootHom i).hom,
      tangentVector (D.rootHom ((SplitMaximalTorus.rootDatum hH T).reflectionPerm i i)).hom⁆ =
      (splitTorusLieEquiv hH T (1 ⊗ₜ[ℤ] (SplitMaximalTorus.rootDatum hH T).coroot i) : 𝔤) := by
  let P := SplitMaximalTorus.rootDatum hH T
  have hrel : BialgHom.HasOppositeRootRelation (D.rootHom i).hom
      (D.rootHom (P.reflectionPerm i i)).hom (T.cocharacter P (P.coroot i))
      (algebraMap k (k[ε][ε]) 1) := by
    rw [map_one]
    refine BialgHom.hasOppositeRootRelation_one_iff.mpr fun u v p hp ↦ ?_
    simpa only [T.corootPoints_def] using D.mapDomain_mul_opposite i (k[ε][ε]) u v p hp
  rw [lie_tangentVector_of_hasOppositeRootRelation hrel, one_smul]
  apply (Derivation.cotangentLinearEquiv (B := k)).injective
  rw [LinearEquiv.apply_symm_apply, cotangentLinearEquiv_splitTorusLieEquiv_one_tmul]
  congr 2
  rw [T.cocharacter_def, SplitMaximalTorus.rootDatum_toLinearMap]

/-- **Coroot pairing identity for bracket-invariant forms on `Lie(G)`** in arbitrary characteristic:
`Φ(h, d(α_i^∨)(1)) = Φ(e_i, e_{-i}) · dα_i(h)`. -/
theorem bilinForm_splitTorusLieEquiv_coroot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (D : T.RootGroups (SplitMaximalTorus.rootDatum hH T))
    {Φ : LinearMap.BilinForm k 𝔤} (hΦ : Φ.lieInvariant 𝔤)
    (h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ))
    (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Φ (splitTorusLieEquiv hH T h)
        (splitTorusLieEquiv hH T (1 ⊗ₜ[ℤ] (SplitMaximalTorus.rootDatum hH T).coroot i)) =
      Φ (tangentVector (D.rootHom i).hom)
        (tangentVector (D.rootHom ((SplitMaximalTorus.rootDatum hH T).reflectionPerm i i)).hom) *
        ((SplitMaximalTorus.rootDatum hH T).root' i).baseChange k h := by
  let P := SplitMaximalTorus.rootDatum hH T
  let ei := tangentVector (D.rootHom i).hom
  let emi := tangentVector (D.rootHom (P.reflectionPerm i i)).hom
  have hei : ei ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (P.root i)) :=
    (D.hasConjugationWeight i).tangentVector_mem_adjointWeightSpace
  have hinv := hΦ ei (splitTorusLieEquiv hH T h : 𝔤) emi
  have hbra : ⁅ei, (splitTorusLieEquiv hH T h : 𝔤)⁆ = -((P.root' i).baseChange k h • ei) := by
    rw [← lie_skew, splitTorusLieEquiv_lie_root hH T h i hei]
  rw [hbra, lie_tangentVector_rootGroups hH T D i, map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply, neg_inj, smul_eq_mul, mul_comm] at hinv
  exact hinv.symm

/-- The restriction of a bilinear form `Φ` on `Lie(G)` to `k ⊗[ℤ] X_*(T)` via `splitTorusLieEquiv`. -/
noncomputable def restrictSplitTorusLie
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (Φ : LinearMap.BilinForm k 𝔤) :
    LinearMap.BilinForm k (k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ)) :=
  (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).congr
    (splitTorusLieEquiv hH T).symm

@[simp]
theorem restrictSplitTorusLie_apply
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (Φ : LinearMap.BilinForm k 𝔤)
    (h₁ h₂ : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ)) :
    restrictSplitTorusLie hH T Φ h₁ h₂ =
      Φ (splitTorusLieEquiv hH T h₁) (splitTorusLieEquiv hH T h₂) := by
  simp [restrictSplitTorusLie]

theorem restrictSplitTorusLie_nondegenerate_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (Φ : LinearMap.BilinForm k 𝔤) :
    (restrictSplitTorusLie hH T Φ).Nondegenerate ↔
      (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_congr_iff (splitTorusLieEquiv hH T).symm

/-- **Pure bracket invariance + nondegeneracy on `Lie(T)` implies full weight-space orthogonality on `Lie(G)`** in
arbitrary characteristic (even characteristic `2`): no root vanishes on `Lie(T)`, `Φ(𝔤_1, 𝔤_α) = 0` for all roots `α`,
and `Φ(𝔤_α, 𝔤_β) = 0` for all `α * β ≠ 1`. -/
theorem lieInvariant_weight_orthogonal_of_nondegenerate_restrict_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {Φ : LinearMap.BilinForm k 𝔤}
    (hΦ : Φ.lieInvariant 𝔤)
    (hT : (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate)
    {χ ψ : SplitTorus.characterGroup (ULift.{u} (Fin r))} (hχψ : χ * ψ ≠ 1)
    {x y : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom χ)
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom ψ) :
    Φ x y = 0 := by
  obtain ⟨D⟩ := SplitMaximalTorus.nonempty_rootGroups hH T
  let P := SplitMaximalTorus.rootDatum hH T
  have hT' : (restrictSplitTorusLie hH T Φ).Nondegenerate :=
    (restrictSplitTorusLie_nondegenerate_iff hH T Φ).mpr hT
  have hroot_ne (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      (P.root' i).baseChange k ≠ 0 :=
    baseChange_root'_ne_zero hT' (fun h j ↦ bilinForm_splitTorusLieEquiv_coroot hH T D hΦ h j) i
  have hofAdd_root (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      Multiplicative.ofAdd (P.root α) = α.val := by
    change Multiplicative.ofAdd ((SplitMaximalTorus.rootDatum hH T).root α) = α.val
    rw [SplitMaximalTorus.rootDatum_root]
    exact ofAdd_toAdd α.val
  have h1_orth (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
      {u v : 𝔤} (hu : u ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1)
      (hv : v ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α.val) :
      Φ u v = 0 := by
    have hv' : v ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (P.root α)) :=
      mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root α).symm hv
    have hu' : u ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (0 : ULift.{u} (Fin r) →₀ ℤ)) := hu
    have hne : Module.Dual.baseChange k (SplitTorus.dotPairing (0 + P.root α)) ≠ 0 := by
      rw [zero_add, ← SplitMaximalTorus.rootDatum_toLinearMap hH T]
      exact hroot_ne α
    exact lieInvariant_eq_zero_of_dotPairing_baseChange_ne_zero T hΦ hne hu' hv'
  by_cases hχ1 : χ = 1
  · subst hχ1
    rw [one_mul] at hχψ
    by_cases hψw : ψ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
    · exact h1_orth ⟨ψ, hψw⟩ hx hy
    · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχψ hψw,
        Submodule.mem_bot] at hy
      rw [hy, map_zero]
  by_cases hχw : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
  · obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp (hroot_ne ⟨χ, hχw⟩)
    have hx' : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (P.root ⟨χ, hχw⟩)) :=
      mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root ⟨χ, hχw⟩).symm hx
    have hinv := hΦ x (splitTorusLieEquiv hH T h : 𝔤) y
    have hbra : ⁅x, (splitTorusLieEquiv hH T h : 𝔤)⁆ = -((P.root' ⟨χ, hχw⟩).baseChange k h • x) := by
      rw [← lie_skew, splitTorusLieEquiv_lie_root hH T h ⟨χ, hχw⟩ hx']
    rw [hbra, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, neg_inj,
      smul_eq_mul] at hinv
    have hxy_orth : Φ (splitTorusLieEquiv hH T h : 𝔤) ⁅x, y⁆ = 0 := by
      have hxy_mem := Derivation.lie_mem_adjointWeightSpace_mul hx hy
      by_cases hprod : χ * ψ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
      · exact h1_orth ⟨χ * ψ, hprod⟩ (splitTorusLieEquiv hH T h).property hxy_mem
      · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχψ hprod,
          Submodule.mem_bot] at hxy_mem
        rw [hxy_mem, map_zero]
    rw [hxy_orth] at hinv
    exact (mul_eq_zero.mp hinv).resolve_left hh
  · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχ1 hχw,
      Submodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.zero_apply]

/-- **Constructing an `InvariantLieForm` on the root datum directly from a symmetric bracket-invariant form on
`Lie(G)`** whose restriction to `𝔤_1 = Lie(T)` is nondegenerate, given a system of root groups `D`. -/
noncomputable def invariantLieFormOfRootGroups
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (D : T.RootGroups (SplitMaximalTorus.rootDatum hH T))
    (Φ : LinearMap.BilinForm k 𝔤) (hSymm : Φ.IsSymm) (hInv : Φ.lieInvariant 𝔤)
    (hT : (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate) :
    InvariantLieForm k (SplitMaximalTorus.rootDatum hH T) :=
  InvariantLieForm.ofNondegenerate
    (restrictSplitTorusLie hH T Φ)
    ⟨fun _ _ ↦ by
      simp only [restrictSplitTorusLie_apply]
      exact hSymm.eq _ _⟩
    ((restrictSplitTorusLie_nondegenerate_iff hH T Φ).mpr hT)
    (fun i ↦ Φ (tangentVector (D.rootHom i).hom)
      (tangentVector (D.rootHom ((SplitMaximalTorus.rootDatum hH T).reflectionPerm i i)).hom))
    (fun h i ↦ bilinForm_splitTorusLieEquiv_coroot hH T D hInv h i)

/-- If `Φ` is also nondegenerate on the whole `Lie(G)`, then the extracted `InvariantLieForm` is nondegenerate on all
roots and on `Lie(T)`. -/
theorem invariantLieFormOfRootGroups_nondegenerate
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (D : T.RootGroups (SplitMaximalTorus.rootDatum hH T))
    {Φ : LinearMap.BilinForm k 𝔤} (hSymm : Φ.IsSymm) (hInv : Φ.lieInvariant 𝔤)
    (hT : (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate)
    (hN : Φ.Nondegenerate) :
    (invariantLieFormOfRootGroups hH T D Φ hSymm hInv hT).Nondegenerate := by
  have hOrth : ∀ (χ ψ : SplitTorus.characterGroup (ULift.{u} (Fin r))), χ * ψ ≠ 1 →
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom χ,
      ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom ψ, Φ x y = 0 :=
    fun _ _ hχψ _ hx _ hy ↦ lieInvariant_weight_orthogonal_of_nondegenerate_restrict_one hH T hInv hT hχψ hx hy
  have hDecomp := (nondegenerate_iff_restrict_one_and_rootSpaces hH T hSymm hOrth).mp hN
  refine ⟨(restrictSplitTorusLie_nondegenerate_iff hH T Φ).mpr hT, fun i ↦ ?_⟩
  let P := SplitMaximalTorus.rootDatum hH T
  have hei : tangentVector (D.rootHom i).hom ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom i.val :=
    mem_adjointWeightSpace_of_eq T.coordinateMap.hom (SplitMaximalTorus.ofAdd_rootDatum_root hH T i)
      (D.hasConjugationWeight i).tangentVector_mem_adjointWeightSpace
  have hemi : tangentVector (D.rootHom (P.reflectionPerm i i)).hom ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom i.val⁻¹ := by
    have h1 := (D.hasConjugationWeight (P.reflectionPerm i i)).tangentVector_mem_adjointWeightSpace
    have hneg : (Multiplicative.ofAdd ((SplitMaximalTorus.rootDatum hH T).root (P.reflectionPerm i i)) :
        SplitTorus.characterGroup (ULift.{u} (Fin r))) = i.val⁻¹ := by
      change Multiplicative.ofAdd (P.root (P.reflectionPerm i i)) = i.val⁻¹
      rw [P.root_reflectionPerm, P.reflection_apply_self, ofAdd_neg,
        SplitMaximalTorus.ofAdd_rootDatum_root hH T i]
    exact mem_adjointWeightSpace_of_eq T.coordinateMap.hom hneg h1
  exact hDecomp.2 i.val i.property
    (tangentVector (D.rootHom i).hom) hei (tangentVector_ne_zero (D.rootHom_surjective i))
    (tangentVector (D.rootHom (P.reflectionPerm i i)).hom) hemi
    (tangentVector_ne_zero (D.rootHom_surjective (P.reflectionPerm i i)))

end GroupCorootFormula

end CartanCoroot

/-! ### Standard Levi subgroups of `G`, their centres, and Theorem 4.8 `(2) ⇒ (1)` on `G` -/

section StandardLeviAndTransfer

private theorem exists_forall_apply_eq_ite_domain {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Finite ι] [DecidableEq ι]
    {f : ι → Module.Dual R M} (hf : LinearIndependent R f) :
    ∃ a : R, a ≠ 0 ∧ ∃ x : ι → M, ∀ i j, f j (x i) = if i = j then a else 0 := by
  cases nonempty_fintype ι
  let ρ : M →ₗ[R] ι → R := LinearMap.pi f
  let e : ι → ι → R := fun i j ↦ if i = j then 1 else 0
  have htors : Module.IsTorsion R ((ι → R) ⧸ LinearMap.range ρ) :=
    Submodule.isTorsion_quotient_of_forall_dual_eq_zero fun φ hφ ↦ by
      have h0 : ∑ j, φ (e j) • f j = 0 := by
        ext x
        have := hφ (ρ x) (LinearMap.mem_range_self ρ x)
        rw [LinearMap.pi_apply_eq_sum_univ] at this
        simpa [ρ, mul_comm] using this
      have hc := Fintype.linearIndependent_iff.1 hf _ h0
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [e, hc]
  obtain ⟨a, ha, hta⟩ := Module.IsTorsion'.exists_isTorsionBy_of_finite htors
  choose x hx using fun i ↦ (Module.isTorsionBy_quotient_iff _ a).1 hta (e i)
  refine ⟨a, nonZeroDivisors.ne_zero ha, x, fun i j ↦ ?_⟩
  simpa [ρ, e] using congr_fun (hx i) j

/-- Every base `b` of a root datum `P` and subset `J ⊆ b.support` of simple roots admits an integral coweight `y` whose
vanishing locus among the roots of `P` is `TauCeti.leviRoots P b J`. -/
theorem exists_standardCoweight {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base) (J : Set b.support) :
    ∃ y : Y, ∀ i : ι, P.root' i y = 0 ↔ i ∈ TauCeti.leviRoots P b J := by
  classical
  have hf : LinearIndependent ℤ fun i : b.support ↦ P.root' i :=
    b.linearIndepOn_root.linearIndependent.map' P.toLinearMap
      (LinearMap.ker_eq_bot.mpr (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective)
  obtain ⟨a, ha, x, hx⟩ := exists_forall_apply_eq_ite_domain hf
  let y : Y := -a • ∑ j with j ∉ J, x j
  have hyJ (i : b.support) (hi : i ∈ J) : P.root' i y = 0 := by simp [y, hx, hi]
  have hyNotJ (i : b.support) (hi : i ∉ J) : P.root' i y < 0 := by
    have hval : P.root' i y = -(a * a) := by simp [y, hx, hi]
    rw [hval, neg_lt_zero]
    exact mul_self_pos.mpr ha
  have hnonpos {v : X} (hv : v ∈ posRootCone P b) : P.toLinearMap v y ≤ 0 := by
    rw [posRootCone_def] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨i, hi, rfl⟩
      by_cases hJ : (⟨i, hi⟩ : b.support) ∈ J
      · exact (hyJ ⟨i, hi⟩ hJ).le
      · exact (hyNotJ ⟨i, hi⟩ hJ).le
    | zero => simp
    | add u w _ _ hu hw =>
      rw [map_add, LinearMap.add_apply]
      exact add_nonpos hu hw
  have hneg {v : X} (hv : v ∈ posRootCone P b)
      (hJ : v ∉ Submodule.span ℤ (P.root '' (Subtype.val '' J))) : P.toLinearMap v y < 0 := by
    rw [posRootCone_def] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem _ h =>
      rcases h with ⟨i, hi, rfl⟩
      exact hyNotJ ⟨i, hi⟩ fun h' ↦ hJ (Submodule.subset_span ⟨i, ⟨_, h', rfl⟩, rfl⟩)
    | zero => exact absurd (zero_mem _) hJ
    | add u w hu hw ihu ihw =>
      rw [← posRootCone_def] at hu hw
      rw [map_add, LinearMap.add_apply]
      by_cases h : u ∈ Submodule.span ℤ (P.root '' (Subtype.val '' J))
      · exact (add_le_of_nonpos_left (hnonpos hu)).trans_lt (ihw fun h' ↦ hJ (add_mem h h'))
      · exact (add_le_of_nonpos_right (hnonpos hw)).trans_lt (ihu h)
  refine ⟨y, fun i ↦ ?_⟩
  rw [mem_leviRoots]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hJ
    have hmem := b.root_mem_or_neg_mem i
    rw [← posRootCone_def] at hmem
    rcases hmem with hi | hi
    · exact (hneg hi hJ).ne h
    · have hlt := hneg hi (neg_mem_iff.not.mpr hJ)
      rw [map_neg, LinearMap.neg_apply] at hlt
      exact hlt.ne (neg_eq_zero.mpr h)
  · have hzero : Set.EqOn (P.toLinearMap.flip y) (0 : X →ₗ[ℤ] ℤ)
        (P.root '' (Subtype.val '' J)) := by
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [LinearMap.flip_apply, LinearMap.zero_apply]
      exact hyJ j hj
    have h0 := LinearMap.eqOn_span hzero h
    rwa [LinearMap.flip_apply, LinearMap.zero_apply] at h0

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

local notation "𝔤" => Module.Dual k (CotangentSpace k H)

/-- Chosen integral coweight of `T` cutting out the standard Levi root subsystem attached to `J ⊆ b.support`. -/
noncomputable def standardLeviCoweight
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    ULift.{u} (Fin r) → ℤ :=
  (exists_standardCoweight b J).choose

theorem root'_standardLeviCoweight_eq_zero_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support)
    (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (SplitMaximalTorus.rootDatum hH T).root' i (standardLeviCoweight hH T b J) = 0 ↔
      i ∈ TauCeti.leviRoots (SplitMaximalTorus.rootDatum hH T) b J :=
  (exists_standardCoweight b J).choose_spec i

/-- Cocharacter of `T` defining the standard Levi subgroup of `(G, T)` attached to `J ⊆ b.support`. -/
noncomputable def standardLeviCocharacter
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ :=
  SplitTorus.dotPairing.coweightCocharacter (standardLeviCoweight hH T b J)

/-- Defining Hopf ideal of the standard Levi subgroup `M_J = Z_G(λ_J)` of `G` in `H`, in arbitrary characteristic. -/
noncomputable def standardLeviDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    HopfIdeal k H :=
  Cocharacter.leviDefiningHopfIdeal
    (T.coordinateMap.hom.cocharacter (standardLeviCocharacter hH T b J))

/-- Every standard Levi subgroup `M_J` of `G` is connected and reductive, in arbitrary characteristic. -/
theorem reductive_quotient_standardLeviDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
        (standardLeviDefiningHopfIdeal hH T b J)) :=
  reductive_quotient_leviDefiningHopfIdeal_cocharacter hH T (standardLeviCocharacter hH T b J)

/-- Every standard Levi subgroup `M_J` contains the split maximal torus `T`. -/
theorem standardLeviDefiningHopfIdeal_le_definingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    standardLeviDefiningHopfIdeal hH T b J ≤ T.definingIdeal :=
  T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal (standardLeviCocharacter hH T b J)

/-- The Lie subalgebra `Lie(M_J) ⊆ Lie(G)` of the standard Levi subgroup `M_J`, transported to the cotangent-dual model
`𝔤 = Module.Dual k (CotangentSpace k H)`. -/
noncomputable def standardLeviLieSubalgebra
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    LieSubalgebra k 𝔤 :=
  ((standardLeviDefiningHopfIdeal hH T b J).lieSubalgebra (B := k)).comap
    (Derivation.cotangentDualLieEquiv (R := k) (H := H)).toLieHom

/-- Explicit weight-space decomposition of `Lie(M_J)` inside `Lie(G)`: it is the sum of `𝔤_1 = Lie(T)` and the root
lines `𝔤_{α_i}` for `i ∈ TauCeti.leviRoots P b J`. -/
theorem standardLeviLieSubalgebra_toSubmodule
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    (standardLeviLieSubalgebra hH T b J).toSubmodule =
      Derivation.adjointWeightSpace T.coordinateMap.hom 1 ⊔
        ⨆ i ∈ TauCeti.leviRoots (SplitMaximalTorus.rootDatum hH T) b J,
          Derivation.adjointWeightSpace T.coordinateMap.hom i.val := by
  have hcomap : (standardLeviLieSubalgebra hH T b J).toSubmodule =
      ((standardLeviDefiningHopfIdeal hH T b J).lieSubalgebra (B := k)).toSubmodule.comap
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap := by
    ext x
    change Derivation.cotangentDualLieEquiv x ∈
        (standardLeviDefiningHopfIdeal hH T b J).lieSubalgebra (B := k) ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈
        (standardLeviDefiningHopfIdeal hH T b J).lieSubalgebra (B := k)
    rw [Derivation.cotangentDualLieEquiv_apply]
  rw [hcomap, standardLeviDefiningHopfIdeal,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    Submodule.comap_map_eq_of_injective (Derivation.cotangentLinearEquiv (B := k)).injective]
  have hsub : Derivation.nontrivialAdjointWeights T.coordinateMap.hom ⊆
      Set.range (Subtype.val : Derivation.nontrivialAdjointWeights T.coordinateMap.hom → _) := by
    rw [Subtype.range_coe]
  rw [Derivation.iSup_adjointWeightSpace_eq_sup_iSup T.coordinateMap.hom hsub]
  have hp1 : DiagonalizableGroup.pairing (1 : SplitTorus.characterGroup (ULift.{u} (Fin r)))
      (standardLeviCocharacter hH T b J) = 0 := by
    rw [DiagonalizableGroup.pairing_def]
    simp
  congr 1
  · exact iSup_pos hp1
  · refine iSup_congr fun i ↦ ?_
    have hpi : DiagonalizableGroup.pairing i.val (standardLeviCocharacter hH T b J) = 0 ↔
        i ∈ TauCeti.leviRoots (SplitMaximalTorus.rootDatum hH T) b J := by
      rw [← root'_standardLeviCoweight_eq_zero_iff hH T b J i]
      have hp := SplitTorus.dotPairing.pairing_coweightCocharacter i.val
        (standardLeviCoweight hH T b J)
      change DiagonalizableGroup.pairing i.val
          (SplitTorus.dotPairing.coweightCocharacter (standardLeviCoweight hH T b J)) = 0 ↔
        (SplitMaximalTorus.rootDatum hH T).toLinearMap ((SplitMaximalTorus.rootDatum hH T).root i)
          (standardLeviCoweight hH T b J) = 0
      rw [SplitMaximalTorus.rootDatum_toLinearMap, SplitMaximalTorus.rootDatum_root]
      exact iff_of_eq (congrArg (· = 0) hp)
    by_cases hi : i ∈ TauCeti.leviRoots (SplitMaximalTorus.rootDatum hH T) b J
    · rw [iSup_pos (hpi.mpr hi), iSup_pos hi]
    · rw [iSup_neg (mt hpi.mp hi), iSup_neg hi]

/-- **Centre of a standard Levi Lie subalgebra of `G` in arbitrary characteristic.** Even in characteristic `2` (where
either a root or its coroot may vanish mod `2`, though never both), the centre of `standardLeviLieSubalgebra hH T b J`
is the image under `splitTorusLieEquiv hH T` of `leviCenter k P (Subtype.val '' J)`. -/
theorem mem_center_standardLeviLieSubalgebra_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support)
    {x : standardLeviLieSubalgebra hH T b J} :
    x ∈ LieAlgebra.center k (standardLeviLieSubalgebra hH T b J) ↔
      ∃ h ∈ leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J),
        (splitTorusLieEquiv hH T h : 𝔤) = (x : 𝔤) := by
  have hIndep := iSupIndep_adjointWeightSpace T.coordinateMap.hom
  classical
  let P := SplitMaximalTorus.rootDatum hH T
  obtain ⟨D⟩ := SplitMaximalTorus.nonempty_rootGroups hH T
  have hofAdd_root (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      Multiplicative.ofAdd (P.root α) = α.val := by
    change Multiplicative.ofAdd ((SplitMaximalTorus.rootDatum hH T).root α) = α.val
    rw [SplitMaximalTorus.rootDatum_root]
    exact ofAdd_toAdd α.val
  have hmem_sub {z : 𝔤} :
      z ∈ standardLeviLieSubalgebra hH T b J ↔
        z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ⊔
          ⨆ i ∈ TauCeti.leviRoots P b J,
            Derivation.adjointWeightSpace T.coordinateMap.hom i.val := by
    rw [← LieSubalgebra.mem_toSubmodule, standardLeviLieSubalgebra_toSubmodule]
  have h1_le : Derivation.adjointWeightSpace T.coordinateMap.hom 1 ≤
      (standardLeviLieSubalgebra hH T b J).toSubmodule := by
    rw [standardLeviLieSubalgebra_toSubmodule]; exact le_sup_left
  have hroot_le {i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom}
      (hi : i ∈ TauCeti.leviRoots P b J) :
      Derivation.adjointWeightSpace T.coordinateMap.hom i.val ≤
        (standardLeviLieSubalgebra hH T b J).toSubmodule := by
    rw [standardLeviLieSubalgebra_toSubmodule]
    exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
  constructor
  · intro hx
    have hlie (y : 𝔤) (hy : y ∈ standardLeviLieSubalgebra hH T b J) : ⁅y, (x : 𝔤)⁆ = 0 :=
      congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp hx ⟨y, hy⟩)
    let _ := Fintype.ofFinite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    let S : Finset (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
      Finset.univ.filter (· ∈ TauCeti.leviRoots P b J)
    have hx_decomp : (x : 𝔤) ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ⊔
        ⨆ i ∈ S, Derivation.adjointWeightSpace T.coordinateMap.hom i.val := by
      have hx' := hmem_sub.mp x.property
      have hiSup_eq : (⨆ i ∈ S, Derivation.adjointWeightSpace T.coordinateMap.hom i.val) =
          ⨆ i ∈ TauCeti.leviRoots P b J,
            Derivation.adjointWeightSpace T.coordinateMap.hom i.val := by
        refine iSup_congr fun i ↦ ?_
        by_cases hi : i ∈ TauCeti.leviRoots P b J
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [iSup_pos hiS, iSup_pos hi]
        · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_filter.mp h).2
          rw [iSup_neg hiS, iSup_neg hi]
      rwa [hiSup_eq]
    obtain ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩ := Submodule.mem_sup.mp hx_decomp
    obtain ⟨f, hf, rfl⟩ := exists_sum_of_mem_biSup_finset hx₂
    let e (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : 𝔤 :=
      tangentVector (D.rootHom i).hom
    have he_mem (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
        e i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom i.val :=
      mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root i)
        (D.hasConjugationWeight i).tangentVector_mem_adjointWeightSpace
    have he_ne (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : e i ≠ 0 :=
      tangentVector_ne_zero (D.rootHom_surjective i)
    have hex_coeff (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
        (hi : i ∈ S) : ∃ a : k, a • e i = f i := by
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨e i, he_mem i⟩
        (by simpa using he_ne i)).mp (finrank_adjointWeightSpace_eq_one hH T i.property)
        ⟨f i, hf i hi⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    choose a ha using fun i : S ↦ hex_coeff i.val i.property
    have ha_zero (i : S) : a i = 0 := by
      have hi_levi : i.val ∈ TauCeti.leviRoots P b J := (Finset.mem_filter.mp i.property).2
      refine P.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero i.val
        (fun y ↦ ?_) (fun z ↦ ?_)
      · let hy_vec : 𝔤 := splitTorusLieEquiv hH T (1 ⊗ₜ[ℤ] y)
        have hy_mem : hy_vec ∈ standardLeviLieSubalgebra hH T b J :=
          h1_le (splitTorusLieEquiv hH T (1 ⊗ₜ[ℤ] y)).property
        have h0 := hlie hy_vec hy_mem
        rw [← hx_eq, lie_add,
          lie_eq_zero_of_mem_adjointWeightSpace_one hH T (splitTorusLieEquiv hH T _).property hx₁,
          zero_add, ← Finset.sum_attach S f, lie_sum] at h0
        have hterm (j : S) : ⁅hy_vec, f j.val⁆ = (P.root' j.val y : k) • f j.val := by
          have hfj : f j.val ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
              (Multiplicative.ofAdd (P.root j.val)) :=
            mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root j.val).symm
              (hf j.val j.property)
          rw [splitTorusLieEquiv_lie_root hH T (1 ⊗ₜ[ℤ] y) j.val hfj,
            Module.Dual.baseChange_apply_tmul, zsmul_one]
        have hsum0 : ∑ j : S, (P.root' j.val y : k) • f j.val = 0 := by
          rw [← h0]
          exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
        have hi_disj := hIndep.disjoint_biSup
          (show i.val.val ∉ {χ | χ ≠ i.val.val} from fun h ↦ h rfl)
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : S ↦ (P.root' j.val y : k) • f j.val) (Finset.mem_univ i)
        rw [hsum0] at hsplit
        have herase_mem : ∑ j ∈ Finset.univ.erase i, (P.root' j.val y : k) • f j.val ∈
            ⨆ χ ∈ ({χ | χ ≠ i.val.val} : Set _),
              Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
          refine Submodule.sum_mem _ fun j hj ↦ ?_
          have hji : j.val.val ≠ i.val.val := fun h ↦
            (Finset.ne_of_mem_erase hj) (Subtype.ext (Subtype.ext h))
          exact Submodule.mem_iSup_of_mem j.val.val
            (Submodule.mem_iSup_of_mem hji (Submodule.smul_mem _ _ (hf j.val j.property)))
        have hi_term0 : (P.root' i.val y : k) • f i.val = 0 := by
          have hneg_eq : (P.root' i.val y : k) • f i.val =
              -(∑ j ∈ Finset.univ.erase i, (P.root' j.val y : k) • f j.val) :=
            eq_neg_of_add_eq_zero_left hsplit
          refine Submodule.disjoint_def.mp hi_disj _
            (Submodule.smul_mem _ _ (hf i.val i.property)) ?_
          rw [hneg_eq]
          exact Submodule.neg_mem _ herase_mem
        rw [← ha i, smul_smul, smul_eq_zero] at hi_term0
        have hcast0 : (P.root' i.val y : k) * a i = 0 := hi_term0.resolve_right (he_ne i.val)
        rwa [zsmul_eq_mul]
      · let mi := P.reflectionPerm i.val i.val
        have hmi_levi : mi ∈ TauCeti.leviRoots P b J := by
          rw [TauCeti.mem_leviRoots] at hi_levi ⊢
          rw [P.root_reflectionPerm, P.reflection_apply_self]
          exact Submodule.neg_mem _ hi_levi
        have hemi_mem : e mi ∈ standardLeviLieSubalgebra hH T b J := hroot_le hmi_levi (he_mem mi)
        have h0 : ⁅(x : 𝔤), e mi⁆ = 0 := by
          rw [← lie_skew, hlie (e mi) hemi_mem, neg_zero]
        rw [← hx_eq, add_lie, ← Finset.sum_attach S f, sum_lie] at h0
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : S ↦ ⁅f j.val, e mi⁆)
          (Finset.mem_univ i)
        have htotal : ⁅f i.val, e mi⁆ +
            (⁅x₁, e mi⁆ + ∑ j ∈ Finset.univ.erase i, ⁅f j.val, e mi⁆) = 0 := by
          calc ⁅f i.val, e mi⁆ + (⁅x₁, e mi⁆ + ∑ j ∈ Finset.univ.erase i, ⁅f j.val, e mi⁆)
              = ⁅x₁, e mi⁆ + (⁅f i.val, e mi⁆ + ∑ j ∈ Finset.univ.erase i, ⁅f j.val, e mi⁆) := by abel
            _ = ⁅x₁, e mi⁆ + ∑ j : S, ⁅f j.val, e mi⁆ := by rw [hsplit]
            _ = 0 := h0
        have hfi_bra : ⁅f i.val, e mi⁆ =
            (splitTorusLieEquiv hH T (a i ⊗ₜ[ℤ] P.coroot i.val) : 𝔤) := by
          have ha_tmul : a i ⊗ₜ[ℤ] P.coroot i.val = a i • (1 ⊗ₜ[ℤ] P.coroot i.val) := by
            rw [smul_tmul', smul_eq_mul, mul_one]
          rw [← ha i, smul_lie, lie_tangentVector_rootGroups hH T D i.val, ha_tmul, map_smul,
            SetLike.val_smul]
        have h1_disj := hIndep.disjoint_biSup
          (show (1 : SplitTorus.characterGroup (ULift.{u} (Fin r))) ∉ {χ | χ ≠ 1}
            from fun h ↦ h rfl)
        have hrest_mem : ⁅x₁, e mi⁆ + ∑ j ∈ Finset.univ.erase i, ⁅f j.val, e mi⁆ ∈
            ⨆ χ ∈ ({χ | χ ≠ 1} : Set _),
              Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
          refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj ↦ ?_)
          · have h1mi : ⁅x₁, e mi⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (1 * mi.val) :=
              Derivation.lie_mem_adjointWeightSpace_mul hx₁ (he_mem mi)
            rw [one_mul] at h1mi
            exact Submodule.mem_iSup_of_mem mi.val
              (Submodule.mem_iSup_of_mem (Derivation.mem_nontrivialAdjointWeights.mp mi.property).1 h1mi)
          · have hjmi : ⁅f j.val, e mi⁆ ∈
                Derivation.adjointWeightSpace T.coordinateMap.hom (j.val.val * mi.val) :=
              Derivation.lie_mem_adjointWeightSpace_mul (hf j.val j.property) (he_mem mi)
            have hne1 : j.val.val * mi.val ≠ 1 := by
              intro hm
              have hmi_inv : mi.val = i.val.val⁻¹ := by
                rw [← hofAdd_root mi, P.root_reflectionPerm, P.reflection_apply_self, ofAdd_neg,
                  hofAdd_root i.val]
              rw [hmi_inv, mul_inv_eq_one] at hm
              exact (Finset.ne_of_mem_erase hj) (Subtype.ext (Subtype.ext hm))
            exact Submodule.mem_iSup_of_mem (j.val.val * mi.val)
              (Submodule.mem_iSup_of_mem hne1 hjmi)
        have hfi_zero : ⁅f i.val, e mi⁆ = 0 := by
          refine Submodule.disjoint_def.mp h1_disj _
            (hfi_bra ▸ (splitTorusLieEquiv hH T _).property) ?_
          rw [eq_neg_of_add_eq_zero_left htotal]
          exact Submodule.neg_mem _ hrest_mem
        rw [hfi_bra] at hfi_zero
        have htmul0 : a i ⊗ₜ[ℤ] P.coroot i.val = 0 :=
          (splitTorusLieEquiv hH T).map_eq_zero_iff.mp (Subtype.ext hfi_zero)
        have hz := congrArg (Module.Dual.baseChange k (P.toLinearMap z)) htmul0
        simpa [RootPairing.coroot', Module.Dual.baseChange_apply_tmul, smul_eq_mul, mul_comm] using hz
    have hsum_f0 : ∑ i ∈ S, f i = 0 := by
      rw [← Finset.sum_attach S f]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← ha i, ha_zero i, zero_smul]
    rw [hsum_f0, add_zero] at hx_eq
    let h : k ⊗[ℤ] (ULift.{u} (Fin r) → ℤ) := (splitTorusLieEquiv hH T).symm ⟨x₁, hx₁⟩
    have hh_eq : (splitTorusLieEquiv hH T h : 𝔤) = (x : 𝔤) := by
      rw [LinearEquiv.apply_symm_apply, ← hx_eq]
    refine ⟨h, mem_leviCenter.mpr ?_, hh_eq⟩
    rintro _ ⟨j, hj, rfl⟩
    have hj_levi : (j : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) ∈
        TauCeti.leviRoots P b J := TauCeti.coe_mem_leviRoots hj
    have hej_sub : e j.val ∈ standardLeviLieSubalgebra hH T b J :=
      hroot_le hj_levi (he_mem j.val)
    have h0 : ⁅(splitTorusLieEquiv hH T h : 𝔤), e j.val⁆ = 0 := by
      rw [hh_eq, ← lie_skew, hlie (e j.val) hej_sub, neg_zero]
    have hej_root : e j.val ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (P.root j.val)) :=
      mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root j.val).symm (he_mem j.val)
    rw [splitTorusLieEquiv_lie_root hH T h j.val hej_root, smul_eq_zero] at h0
    exact h0.resolve_right (he_ne j.val)
  · rintro ⟨h, hh, hh_eq⟩
    refine (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun y ↦ Subtype.ext ?_
    change ⁅(y : 𝔤), (x : 𝔤)⁆ = 0
    rw [← hh_eq, ← lie_skew, neg_eq_zero]
    have hy_mem := hmem_sub.mp y.property
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.mp hy_mem
    rw [← hy_eq, lie_add,
      lie_eq_zero_of_mem_adjointWeightSpace_one hH T (splitTorusLieEquiv hH T h).property hy₁,
      zero_add]
    clear hy_eq
    have hspan_zero {w : ULift.{u} (Fin r) →₀ ℤ}
        (hw : w ∈ Submodule.span ℤ (P.root '' (Subtype.val '' J))) :
        Module.Dual.baseChange k (P.toLinearMap w) h = 0 := by
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨i, hi, rfl⟩
        exact mem_leviCenter.mp hh i hi
      | zero => simp
      | add u v _ _ hu hv =>
        rw [map_add, map_add, LinearMap.add_apply, hu, hv, add_zero]
      | smul n u _ hu =>
        rw [map_smul, map_smul, LinearMap.smul_apply, hu, smul_zero]
    induction hy₂ using Submodule.iSup_induction' with
    | mem i z hz =>
      induction hz using Submodule.iSup_induction' with
      | mem hi z hz =>
        have hz' : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
            (Multiplicative.ofAdd (P.root i)) :=
          mem_adjointWeightSpace_of_eq T.coordinateMap.hom (hofAdd_root i).symm hz
        rw [splitTorusLieEquiv_lie_root hH T h i hz']
        have h0 : (P.root' i).baseChange k h = 0 := hspan_zero (TauCeti.mem_leviRoots.mp hi)
        rw [h0, zero_smul]
      | zero => exact lie_zero _
      | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | zero => exact lie_zero _
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]

/-- **Canonical `k`-linear equivalence between `leviCenter k P (Subtype.val '' J)` and the centre of
`standardLeviLieSubalgebra hH T b J`**, in arbitrary characteristic. -/
noncomputable def standardLeviCenterEquiv
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support) :
    leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J) ≃ₗ[k]
      LieAlgebra.center k (standardLeviLieSubalgebra hH T b J) :=
  let h1_le : Derivation.adjointWeightSpace T.coordinateMap.hom 1 ≤
      (standardLeviLieSubalgebra hH T b J).toSubmodule := by
    rw [standardLeviLieSubalgebra_toSubmodule]; exact le_sup_left
  let incl : leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J) →ₗ[k]
      (LieAlgebra.center k (standardLeviLieSubalgebra hH T b J)).toSubmodule :=
    ((((Derivation.adjointWeightSpace T.coordinateMap.hom 1).subtype.comp
      (splitTorusLieEquiv hH T).toLinearMap).codRestrict
        (standardLeviLieSubalgebra hH T b J).toSubmodule
        fun h ↦ h1_le (splitTorusLieEquiv hH T h).property).domRestrict
          (leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J))).codRestrict _
      fun h ↦ (mem_center_standardLeviLieSubalgebra_iff hH T b J).mpr ⟨h.val, h.property, rfl⟩
  LinearEquiv.ofBijective incl
    ⟨fun h₁ h₂ hh ↦ Subtype.ext <| (splitTorusLieEquiv hH T).injective <| Subtype.ext <|
        congrArg (fun u ↦ (u.val.val : 𝔤)) hh,
      fun z ↦
        let ⟨h, hh, h_eq⟩ := (mem_center_standardLeviLieSubalgebra_iff hH T b J).mp z.property
        ⟨⟨h, hh⟩, Subtype.ext (Subtype.ext h_eq)⟩⟩

/-- Nondegeneracy of a bilinear form `Φ` on the centre of `standardLeviLieSubalgebra hH T b J` is equivalent to
nondegeneracy of `restrictSplitTorusLie hH T Φ` on `leviCenter k P (Subtype.val '' J)`. -/
theorem nondegenerate_restrict_center_standardLeviLieSubalgebra_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base) (J : Set b.support)
    (Φ : LinearMap.BilinForm k 𝔤) :
    ((Φ.restrict (standardLeviLieSubalgebra hH T b J).toSubmodule).restrict
        (LieAlgebra.center k (standardLeviLieSubalgebra hH T b J)).toSubmodule).Nondegenerate ↔
      ((restrictSplitTorusLie hH T Φ).restrict
        (leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J))).Nondegenerate := by
  rw [← LinearMap.BilinForm.nondegenerate_congr_iff (standardLeviCenterEquiv hH T b J).symm]
  have hcoe (z : leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J)) :
      ((standardLeviCenterEquiv hH T b J z : standardLeviLieSubalgebra hH T b J) : 𝔤) =
        (splitTorusLieEquiv hH T z.val : 𝔤) := rfl
  refine iff_of_eq (congrArg _ (LinearMap.ext₂ fun x y ↦ ?_))
  change Φ ((standardLeviCenterEquiv hH T b J x : standardLeviLieSubalgebra hH T b J) : 𝔤)
      ((standardLeviCenterEquiv hH T b J y : standardLeviLieSubalgebra hH T b J) : 𝔤) =
    restrictSplitTorusLie hH T Φ x.val y.val
  rw [hcoe x, hcoe y, restrictSplitTorusLie_apply]

/-- **Theorem 4.8 (page 48), implication `(2) ⇒ (1)` for Lie-bracket-invariant forms on `Lie(G)`.** Over any field `k`
of characteristic `p` (`p = 0` or `p` prime), if `Lie(G)` admits a nondegenerate symmetric bracket-invariant bilinear
form whose restriction to the centre of every standard Levi Lie subalgebra is nondegenerate, then `p` does not divide
the order of the Weyl group of `(G, T)`. -/
theorem not_dvd_card_rootDatum_weylGroup_of_lieInvariant
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base)
    (p : ℕ) [CharP k p]
    {Φ : LinearMap.BilinForm k 𝔤}
    (hSymm : Φ.IsSymm) (hInv : Φ.lieInvariant 𝔤) (hN : Φ.Nondegenerate)
    (hLevi : ∀ J : Set b.support,
      ((Φ.restrict (standardLeviLieSubalgebra hH T b J).toSubmodule).restrict
        (LieAlgebra.center k (standardLeviLieSubalgebra hH T b J)).toSubmodule).Nondegenerate) :
    ¬ p ∣ Nat.card (SplitMaximalTorus.rootDatum hH T).weylGroup := by
  have := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype
  obtain ⟨D⟩ := SplitMaximalTorus.nonempty_rootGroups hH T
  have hJ (J : Set b.support) :
      ((restrictSplitTorusLie hH T Φ).restrict
        (leviCenter k (SplitMaximalTorus.rootDatum hH T) (Subtype.val '' J))).Nondegenerate :=
    (nondegenerate_restrict_center_standardLeviLieSubalgebra_iff hH T b J Φ).mp (hLevi J)
  have hT : (Φ.restrict (Derivation.adjointWeightSpace T.coordinateMap.hom 1)).Nondegenerate := by
    have h0 := hJ ∅
    rw [Set.image_empty, nondegenerate_restrict_leviCenter_empty_iff,
      restrictSplitTorusLie_nondegenerate_iff] at h0
    exact h0
  let B := invariantLieFormOfRootGroups hH T D Φ hSymm hInv hT
  have hBN := invariantLieFormOfRootGroups_nondegenerate hH T D hSymm hInv hT hN
  exact B.not_dvd_card_weylGroup b p hBN.2 hJ

/-- **Theorem 4.8 (page 48), implication `(2) ⇒ (1)` for `G`-adjoint-invariant forms on `Lie(G)`** over an arbitrary
field `k` of characteristic `p`. -/
theorem not_dvd_card_rootDatum_weylGroup_of_groupInvariant
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base)
    (p : ℕ) [CharP k p]
    {Φ : LinearMap.BilinForm k 𝔤}
    (hSymm : Φ.IsSymm)
    (hGroupInv : ∀ (A : Type u) [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)),
      (Φ.baseChange A).IsOrthogonal (Derivation.adjointLieAut k H A g).toLinearMap)
    (hN : Φ.Nondegenerate)
    (hLevi : ∀ J : Set b.support,
      ((Φ.restrict (standardLeviLieSubalgebra hH T b J).toSubmodule).restrict
        (LieAlgebra.center k (standardLeviLieSubalgebra hH T b J)).toSubmodule).Nondegenerate) :
    ¬ p ∣ Nat.card (SplitMaximalTorus.rootDatum hH T).weylGroup :=
  not_dvd_card_rootDatum_weylGroup_of_lieInvariant hH T b p hSymm
    (lieInvariant_of_forall_isOrthogonal_adjointLieAut Φ hGroupInv) hN hLevi

/-- Over any field `k`, the geometric Weyl group `N_G(T)(k̄) / T(k̄)` has the same cardinality as the Weyl group of the
root datum `SplitMaximalTorus.rootDatum hH T`. -/
theorem card_geometric_weylGroup_eq_card_rootDatum_weylGroup
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    Nat.card (BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (T.baseChange (AlgebraicClosure k)).surjective) =
      Nat.card (SplitMaximalTorus.rootDatum hH T).weylGroup := by
  let P := SplitMaximalTorus.rootDatum hH T
  let φ := MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ hg
    apply RootPairing.Equiv.weightHom_injective P
    refine LinearEquiv.ext fun χ ↦ ?_
    have hχ := DFunLike.congr_fun hg (Multiplicative.ofAdd χ)
    have h1 := RootPairing.Equiv.weightHom_apply_eq_smul P g₁ χ
    have h2 := RootPairing.Equiv.weightHom_apply_eq_smul P g₂ χ
    apply Multiplicative.ofAdd.injective
    exact (congrArg Multiplicative.ofAdd h1).trans (hχ.trans (congrArg Multiplicative.ofAdd h2).symm)
  rw [SplitMaximalTorus.weylGroup_baseChange_eq_map_weylGroup_rootDatum hH T]
  exact (Nat.card_congr (P.weylGroup.equivMapOfInjective φ hφ_inj).toEquiv).symm

/-- Over an algebraically closed field `k`, the scheme-normalizer Weyl group `N_G(T)(k) / T(k)` has the same cardinality
as the Weyl group of `SplitMaximalTorus.rootDatum hH T`. -/
theorem card_weylGroup_eq_card_rootDatum_weylGroup [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) =
      Nat.card (SplitMaximalTorus.rootDatum hH T).weylGroup := by
  let P := SplitMaximalTorus.rootDatum hH T
  let φ := MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ hg
    apply RootPairing.Equiv.weightHom_injective P
    refine LinearEquiv.ext fun χ ↦ ?_
    have hχ := DFunLike.congr_fun hg (Multiplicative.ofAdd χ)
    have h1 := RootPairing.Equiv.weightHom_apply_eq_smul P g₁ χ
    have h2 := RootPairing.Equiv.weightHom_apply_eq_smul P g₂ χ
    apply Multiplicative.ofAdd.injective
    exact (congrArg Multiplicative.ofAdd h1).trans (hχ.trans (congrArg Multiplicative.ofAdd h2).symm)
  rw [SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum hH T]
  exact (Nat.card_congr (P.weylGroup.equivMapOfInjective φ hφ_inj).toEquiv).symm

/-- **Theorem 4.8 (page 48), implication `(2) ⇒ (1)` for `N_G(T)(k) / T(k)` over an algebraically closed field `k` of
characteristic `p`.** -/
theorem not_dvd_card_weylGroup_of_groupInvariant [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (b : (SplitMaximalTorus.rootDatum hH T).Base)
    (p : ℕ) [CharP k p]
    {Φ : LinearMap.BilinForm k 𝔤}
    (hSymm : Φ.IsSymm)
    (hGroupInv : ∀ (A : Type u) [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)),
      (Φ.baseChange A).IsOrthogonal (Derivation.adjointLieAut k H A g).toLinearMap)
    (hN : Φ.Nondegenerate)
    (hLevi : ∀ J : Set b.support,
      ((Φ.restrict (standardLeviLieSubalgebra hH T b J).toSubmodule).restrict
        (LieAlgebra.center k (standardLeviLieSubalgebra hH T b J)).toSubmodule).Nondegenerate) :
    ¬ p ∣ Nat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) := by
  rw [card_weylGroup_eq_card_rootDatum_weylGroup hH T]
  exact not_dvd_card_rootDatum_weylGroup_of_groupInvariant hH T b p hSymm hGroupInv hN hLevi

end StandardLeviAndTransfer

end Functoriality
