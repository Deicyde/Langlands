/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.ProP
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Properties
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP
import TauCeti.Algebra.AlgebraicGroup.Smooth.Etale
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.StrictHenselization.Noetherian
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# A reductive model over a discrete valuation ring cannot be enlarged

Let `O` be a discrete valuation ring with fraction field `K`. A smooth model of an affine group `G` over `K` is a smooth
affine group over `O` with the generic fibre `G`, and it is reductive if its special fibre is a connected reductive
group too. The hyperspecial subgroups of `G(K)` are the groups of integral points of the reductive models.

Let `𝒢 → 𝒢'` be a homomorphism of smooth models of `G` that is the identity on `G`. If `𝒢` is reductive and the fibres
of `𝒢'` are connected, then it is an isomorphism. The residue field is assumed to be perfect and to have a positive
characteristic `p`.

* `smoothModelHom_surjective_of_isReductive`: the homomorphism `O[𝒢'] → O[𝒢]` of the coordinate algebras is surjective.
  It is always injective.
* `smoothModelHom_integralPoints_eq_of_isReductive`: the two models have the same integral points.

The models of `GL_n` are treated with this result in `Functoriality.Examples.GeneralLinearModels`.

## The proof

Consider a point of `𝒢` over the algebraic closure of the residue field that goes to the identity of `𝒢'`. It lifts to a
point `x` of `𝒢` over the strict henselization `S` of `O`. The image of `x` in `𝒢'` is congruent to `1`, so the powers
`x ^ p ^ m` converge to `1` in `𝒢'(S)`. The two groups have the same generic fibre, so the powers converge to `1` in
`𝒢(S)` as well. Hence the points of the kernel of the special fibres have orders that are powers of `p`. The identity
component of the reduced kernel is then a normal unipotent subgroup of a reductive group, that is, trivial. So the
kernel is finite, the image has the dimension of `𝒢`, which is the dimension of `𝒢'`, and the homomorphism of the
special fibres is dominant. A homomorphism between flat algebras over `O` that is injective on the special fibres and
bijective on the generic fibres is bijective.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984).
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 29–69.
-/

@[expose] public section

open TauCeti CategoryTheory IntegralModel IsLocalRing TensorProduct WithConv

namespace Functoriality

universe u

/-! ### Homomorphisms with a small kernel -/

section Fiber

/-- A normal subgroup `N` of a reduced affine group `G` over an algebraically closed field of characteristic `p` has the
dimension `0` if all its points have an order that is a power of `p` and `G` has no nontrivial connected normal smooth
unipotent subgroup. -/
private theorem ringKrullDim_quotient_eq_zero {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] (hG : ∀ I : HopfIdeal k G, I.IsNormal →
      geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj →
      smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I) → I = HopfIdeal.augmentation k G)
    (N : HopfIdeal k G) [(CommHopfAlgCat.quotientPointsSubgroup G.obj N (CommAlgCat.of k k)).Normal]
    (h : ∀ x ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj N (CommAlgCat.of k k), ∃ m, x ^ p ^ m = 1) :
    ringKrullDim (G ⧸ N.toIdeal) = 0 := by
  -- the reduced subgroup `J` with the same points is normal and smooth
  let S := CommHopfAlgCat.quotientPointsSubgroup G.obj N (CommAlgCat.of k k)
  let J : HopfIdeal k G := HopfIdeal.vanishingIdeal S
  have hJN : N ≤ J := (HopfIdeal.le_vanishingIdeal_iff S N).mpr le_rfl
  have : IsReduced (G ⧸ J.toIdeal) := HopfIdeal.isReduced_quotient_vanishingIdeal S
  have hJ : J.IsNormal := by
    refine HopfIdeal.isNormal_of_forall_le_conjugate J fun g ↦ ?_
    rw [HopfIdeal.conjugate_vanishingIdeal_eq_self_of_mem_normalizer]
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top g
  have : Algebra.Smooth k (G ⧸ J.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k (CommHopfAlgCat.quotient G.obj J))
  -- its identity component is connected, normal, smooth and unipotent, so it is trivial
  have := J.smooth_identityComponent
  have : IsReduced (G ⧸ J.identityComponent.toIdeal) := isReduced_of_smooth k _
  have hJ₀ : J.identityComponent = HopfIdeal.augmentation k G := by
    refine hG _ hJ.identityComponent J.geometricallyConnected_identityComponent
      ((smoothUnipotentCommHopfAlgProperty_iff _ _).mpr ⟨‹_›,
        (geometricallyUnipotentPointsCommHopfAlgProperty_iff _ _).mp
          (unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint fun g ↦ ?_).geometricallyUnipotentPoints⟩)
    refine (HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective
      (CommHopfAlgCat.mkQuotient G.obj J.identityComponent).hom (CommHopfAlgCat.mkQuotient_surjective _ _) g).mp ?_
    obtain ⟨m, hm⟩ := h _ (CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj (hJN.trans J.le_identityComponent) _
      (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup G.obj J.identityComponent (CommAlgCat.of k k) g))
    rw [CommHopfAlgCat.quotientPointsHom_apply] at hm
    exact HopfAlgebra.isUnipotentPoint_of_pow_char_pow_eq_one p hm
  -- the dimension of `N` is the dimension of the identity component of `J`
  have h₁ : N.toIdeal.radical = J.toIdeal.radical := le_antisymm (Ideal.radical_mono hJN)
    (Ideal.radical_le_radical_iff.mpr (HopfIdeal.toIdeal_le_radical_of_quotientPointsSubgroup_le (K := k)
      (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal S)))
  rw [ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical, h₁, PrimeSpectrum.zeroLocus_radical,
    ← ringKrullDim_quotient, ← J.ringKrullDim_quotient_identityComponent_of_smooth, hJ₀]
  refine ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp ?_)
  rw [HopfIdeal.augmentation_toIdeal]
  exact RingHom.ker_isMaximal_of_surjective _ (Bialgebra.counit_surjective (R := k) (A := G))

/-- Let `f` be a homomorphism of affine groups over `R`. A point of the kernel of the base change of `f` to `S`,
regarded as a point over `R`, belongs to the kernel of `f`. -/
private theorem mapDomain_symm_eq_one {R S B : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] {P A : FiniteTypeCommHopfAlgCat.{u, u} R} (f : P ⟶ A)
    (x : WithConv (S ⊗[R] A →ₐ[S] B)) (hx : BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.baseChangeMap (K := S) f)) x = 1) :
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom f)
      ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := A) (R := B)).symm x) = 1 := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  have h := congrArg (fun y ↦ y.ofConv ((1 : S) ⊗ₜ[R] a)) hx
  rw [BialgHom.mapDomain_apply_apply, FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul, AlgHom.convOne_apply,
    TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one,
    ← IsScalarTower.algebraMap_apply] at h
  rw [BialgHom.mapDomain_apply_apply, AlgHom.convOne_apply]
  exact (AlgHom.baseChangePointsMulEquiv_symm_apply _ _).trans h

/-- Let `f : G → G'` be a homomorphism of affine groups over a field of characteristic `p`, where `G` is reductive. If
the order of every point of the kernel is a power of `p`, then the kernel has the dimension `0`. -/
private theorem ringKrullDim_quotient_kernel_eq_zero {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    {P A : FiniteTypeCommHopfAlgCat.{u, u} κ} (f : P ⟶ A) (hA : reductiveCommHopfAlgProperty κ A)
    (h : ∀ x : WithConv (A →ₐ[κ] AlgebraicClosure κ),
      BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom f) x = 1 → ∃ m, x ^ p ^ m = 1) :
    ringKrullDim (A ⧸ (CommHopfAlgCat.kernelHopfIdeal f.hom).toIdeal) = 0 := by
  let Ω := AlgebraicClosure κ
  let f' := FiniteTypeCommHopfAlgCat.baseChangeMap (K := Ω) f
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
  have : Algebra.Smooth κ A := hA.smooth
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := Ω) A) :=
    have : Algebra.Smooth Ω (Ω ⊗[κ] A) := inferInstance
    isReduced_of_smooth Ω _
  have h₀ : ringKrullDim ((FiniteTypeCommHopfAlgCat.baseChange (K := Ω) A) ⧸
      (CommHopfAlgCat.kernelHopfIdeal f'.hom).toIdeal) = 0 := by
    have : (CommHopfAlgCat.quotientPointsSubgroup (FiniteTypeCommHopfAlgCat.baseChange (K := Ω) A).obj
        (CommHopfAlgCat.kernelHopfIdeal f'.hom) (CommAlgCat.of Ω Ω)).Normal := by
      rw [CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor]
      exact MonoidHom.normal_ker _
    refine ringKrullDim_quotient_eq_zero p (fun I hI hc hu ↦ hA.eq_augmentation I hI hc hu) _ fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := h _ (mapDomain_symm_eq_one f x ((BialgHom.mapDomain_apply _ _).trans
      ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff f'.hom (CommAlgCat.of Ω Ω) x).mpr hx)))
    exact ⟨m, (AlgHom.baseChangePointsMulEquiv (k := κ) (K := Ω) (A := A) (R := Ω)).symm.injective
      (by rw [map_pow, hm, map_one])⟩
  -- the dimension does not change with the field
  rw [show CommHopfAlgCat.kernelHopfIdeal f'.hom = CommHopfAlgCat.baseChangeHopfIdeal (K := Ω)
    (CommHopfAlgCat.kernelHopfIdeal f.hom) from (CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal f.hom).symm] at h₀
  exact (ringKrullDim_tensorProduct_field_of_finiteType Ω _).symm.trans
    ((ringKrullDim_eq_of_ringEquiv (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso (K := Ω)
      (CommHopfAlgCat.kernelHopfIdeal f.hom))).toAlgEquiv.toRingEquiv).symm.trans h₀)

/-- Let `f : G → G'` be a homomorphism of smooth affine groups of the same dimension over a field of characteristic `p`,
where `G` is reductive and `G'` is connected. If the order of every point of the kernel is a power of `p`, then `f` is
dominant. -/
private theorem injective_of_forall_pow_eq_one {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    {P A : FiniteTypeCommHopfAlgCat.{u, u} κ} (f : P ⟶ A) (hA : reductiveCommHopfAlgProperty κ A)
    [Algebra.Smooth κ P] (hP : geometricallyConnectedCommHopfAlgProperty κ P.obj)
    (hdim : ringKrullDim P = ringKrullDim A) (h : ∀ x : WithConv (A →ₐ[κ] AlgebraicClosure κ),
      BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom f) x = 1 → ∃ m, x ^ p ^ m = 1) :
    Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f) := by
  have : IsReduced P := isReduced_of_smooth κ P
  have : Algebra.Smooth κ A := hA.smooth
  -- the image has the dimension of `G`, because the kernel is finite
  have : Algebra.IsGeometricallyReduced κ (CommHopfAlgCat.image f.hom) :=
    (geometricallyReducedCommHopfAlgProperty.image f.hom
      (geometricallyReducedCommHopfAlgProperty.of_isGeometricallyReduced A.obj)).isGeometricallyReduced
  have h₁ := CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_injective (CommHopfAlgCat.imageι f.hom)
    (CommHopfAlgCat.imageι_injective _)
  rw [CommHopfAlgCat.kernelHopfIdeal_imageι, ringKrullDim_quotient_kernel_eq_zero p f hA h, zero_add, ← hdim,
    ← HopfAlgebra.finrank_kaehlerDifferential_eq_ringKrullDim κ P] at h₁
  -- a proper closed subgroup of `G'` has a smaller dimension
  have h₂ : HopfIdeal.ker f.hom.hom = ⊥ := by
    by_contra h₂
    have h₃ := HopfIdeal.ringKrullDim_quotient_add_one_le _ hP h₂
    rw [← HopfAlgebra.finrank_kaehlerDifferential_eq_ringKrullDim κ P] at h₃
    refine absurd ((congrArg (· + 1) h₁).symm.trans_le h₃) ?_
    norm_cast
    omega
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  have h₃ : a ∈ (HopfIdeal.ker f.hom.hom).toIdeal := by
    rw [HopfIdeal.ker_toIdeal]
    exact ha
  simpa [h₂] using h₃

end Fiber

/-! ### The dimension of the fibres -/

section Dimension

/-- The dimension of a smooth affine group over a field is the dimension of its cotangent space at the identity. -/
private theorem ringKrullDim_eq_finrank_cotangentSpace {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] : ringKrullDim H = (Module.finrank k (Bialgebra.CotangentSpace k H) : WithBot ℕ∞) := by
  rw [← Derivation.finrank_eq_finrank_cotangentSpace]
  exact (HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹_›).symm

/-- For a smooth affine group over a local ring `O`, the dimension of its base change to a field is the rank of the
cotangent module at the identity section, so it does not depend on the field. -/
private theorem ringKrullDim_baseChange {O : Type u} [CommRing O] [IsLocalRing O]
    (A : FiniteTypeCommHopfAlgCat.{u, u} O) [Algebra.Smooth O A] {k : Type u} [Field k] [Algebra O k] :
    ringKrullDim (FiniteTypeCommHopfAlgCat.baseChange (K := k) A) =
      (Module.finrank O (Bialgebra.CotangentSpace O A) : WithBot ℕ∞) := by
  have : Module.Free O (Bialgebra.CotangentSpace O A) := Module.free_of_flat_of_isLocalRing
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.baseChange (K := k) A) :=
    inferInstanceAs (Algebra.Smooth k (k ⊗[O] A))
  have h : Module.finrank k (Bialgebra.CotangentSpace k (k ⊗[O] A)) =
      Module.finrank O (Bialgebra.CotangentSpace O A) := by
    rw [← (Bialgebra.cotangentSpaceBaseChangeEquiv O k A).finrank_eq, Module.finrank_baseChange]
  rw [ringKrullDim_eq_finrank_cotangentSpace (k := k)]
  exact congrArg (fun m : ℕ ↦ (m : WithBot ℕ∞)) h

/-- The special fibre of a smooth model has the dimension of the generic fibre. -/
private theorem ringKrullDim_specialFiber {O K : Type u} [CommRing O] [Field K] [Algebra O K] [IsLocalRing O]
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H) :
    ringKrullDim 𝒢.specialFiber = ringKrullDim H := by
  rw [ringKrullDim_baseChange 𝒢.coord, ← ringKrullDim_baseChange 𝒢.coord (k := K)]
  exact ringKrullDim_eq_of_ringEquiv (_root_.CommHopfAlgCat.ofIso
    ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)).toAlgEquiv.toRingEquiv

end Dimension

/-! ### Points of the kernel on the special fibre -/

section Lift

/-- Let `f : 𝒢 → 𝒢'` be a homomorphism of affine groups over a discrete valuation ring `O`, where `𝒢` is smooth, and
suppose that every function on `𝒢` has a nonzero multiple that comes from `𝒢'`. If a point of the special fibre of `𝒢`
over a separable extension `Ω` of the residue field belongs to the kernel of `f`, then its order is a power of the
residue characteristic `p`. -/
private theorem exists_pow_eq_one_of_mapDomain_eq_one {O Ω : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {p : ℕ} (hp : (p : O) ∈ maximalIdeal O) [Field Ω] [Algebra O Ω]
    [Algebra (ResidueField O) Ω] [IsScalarTower O (ResidueField O) Ω] [Algebra.IsSeparable (ResidueField O) Ω]
    {P A : Type u} [CommRing P] [HopfAlgebra O P] [CommRing A] [HopfAlgebra O A] [Algebra.Smooth O A]
    (f : P →ₐc[O] A) (hf : ∀ a : A, ∃ r : O, r ≠ 0 ∧ r • a ∈ Set.range f)
    (x : WithConv (A →ₐ[O] Ω)) (hx : BialgHom.mapDomain f x = 1) : ∃ m : ℕ, x ^ p ^ m = 1 := by
  classical
  have : IsLocalHom (algebraMap O Ω) := IsScalarTower.algebraMap_eq O (ResidueField O) Ω ▸ inferInstance
  let S := StrictHenselization.algebra O Ω
  let q : S →ₐ[O] Ω := StrictHenselization.toTarget O Ω
  have hq (z : S) : q z = 0 ↔ z ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, ← StrictHenselization.residueFieldEquiv_residue, EmbeddingLike.map_eq_zero_iff]
  -- the point is trivial if it is the reduction of a point over `S` that is congruent to the identity
  have hq' {B : Type u} [CommRing B] [HopfAlgebra O B] (y : WithConv (B →ₐ[O] S)) :
      y ∈ HopfAlgebra.congruenceSubgroup O B (maximalIdeal S) ↔ AlgHom.mapValue q y = 1 := by
    rw [HopfAlgebra.mem_congruenceSubgroup_iff, AlgHom.mapValue_apply, WithConv.ext_iff, ofConv_toConv, AlgHom.ext_iff]
    refine forall_congr' fun a ↦ ?_
    rw [← hq, map_sub, AlgHom.commutes, sub_eq_zero, AlgHom.convOne_apply, AlgHom.comp_apply]
  -- a lift of the point to the strict henselization
  obtain ⟨s, rfl⟩ : ∃ s : WithConv (A →ₐ[O] S), AlgHom.mapValue q s = x := by
    obtain ⟨s, hs⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := S)
      ((StrictHenselization.residueFieldEquiv O Ω).symm.toAlgHom.comp x.ofConv)
    refine ⟨toConv s, (AlgHom.mapValue_apply _ _).trans (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))⟩
    have h := congrArg (StrictHenselization.residueFieldEquiv O Ω) (AlgHom.congr_fun hs a)
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq,
      StrictHenselization.residueFieldEquiv_residue] at h
    simpa using h
  -- finitely many functions generate the algebra, so they have a common denominator `r`
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType O A)
  obtain ⟨r, hr, hrt⟩ : ∃ r : O, r ≠ 0 ∧ ∀ a ∈ t, r • a ∈ Set.range f := by
    choose r hr hrf using hf
    refine ⟨∏ a ∈ t, r a, Finset.prod_ne_zero_iff.mpr fun a _ ↦ hr a, fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := hrf a
    exact ⟨(∏ c ∈ t.erase a, r c) • b, by rw [map_smul, hb, smul_smul, Finset.prod_erase_mul _ _ ha]⟩
  -- a power of the maximal ideal of `S` does not contain `r`
  have : Module.FaithfullyFlat O S := .of_flat_of_isLocalHom
  obtain ⟨m, hm⟩ : ∃ m : ℕ, algebraMap O S r ∉ maximalIdeal S ^ (m + 1) := by
    by_contra! h
    refine hr (FaithfulSMul.algebraMap_injective O S ?_)
    rw [map_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S) (Ideal.IsPrime.ne_top'),
      Ideal.mem_iInf]
    exact fun m ↦ Ideal.pow_le_pow_right m.le_succ (h m)
  -- the image of the power `s ^ p ^ m` is congruent to `1` modulo this power of the maximal ideal
  have hs : BialgHom.mapDomain f s ∈ HopfAlgebra.congruenceSubgroup O P (maximalIdeal S) := by
    rw [hq', ← hx]
    exact (DFunLike.congr_fun (BialgHom.mapValue_mapDomain f q) s).symm
  have h₁ := HopfAlgebra.pow_pow_mem_congruenceSubgroup_pow_succ (p := p) (by
    rw [← map_natCast (algebraMap O S), ← hq, AlgHom.commutes, IsScalarTower.algebraMap_apply O (ResidueField O) Ω,
      ResidueField.algebraMap_eq, (residue_eq_zero_iff _).mpr hp, map_zero]) hs m
  rw [← map_pow, HopfAlgebra.mem_congruenceSubgroup_iff] at h₁
  -- after a division by `r` it follows that `s ^ p ^ m` itself is congruent to `1`
  refine ⟨m, ?_⟩
  rw [← map_pow, ← hq', HopfAlgebra.mem_congruenceSubgroup_iff_of_adjoin_eq_top ht]
  intro a ha
  obtain ⟨b, hb⟩ := hrt a ha
  by_contra h
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  refine hm ((Ideal.mul_unit_mem_iff_mem _ h).mp ?_)
  have h₂ := h₁ b
  rwa [BialgHom.mapDomain_apply_apply, hb, ← CoalgHomClass.counit_comp_apply f, hb, map_smul, map_smul, smul_eq_mul,
    map_mul, Algebra.smul_def, ← mul_sub] at h₂

end Lift

/-! ### Homomorphisms of models -/

section Models

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {𝒢 𝒢' : SmoothModel O K H}

/-- Let `𝒢 → 𝒢'` be a homomorphism of models. Every function on `𝒢` has a nonzero multiple that comes from `𝒢'`, because
the generic fibres agree. -/
private theorem exists_smul_mem_range (f : SmoothModel.Hom 𝒢' 𝒢) (a : 𝒢.coord) :
    ∃ r : O, r ≠ 0 ∧ r • a ∈ Set.range (FiniteTypeCommHopfAlgCat.toBialgHom f.left) := by
  -- the function on the generic fibre that corresponds to `a`, and its denominator
  let z : K ⊗[O] 𝒢'.coord := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.inv
    (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a))
  obtain ⟨⟨b, r⟩, hb⟩ := IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O K 𝒢'.coord 1) z
  have hb' : algebraMap O K r • z = (1 : K) ⊗ₜ[O] b := by
    rw [algebraMap_smul]
    simpa only [Submonoid.smul_def, TensorProduct.mk_apply] using hb
  refine ⟨r, nonZeroDivisors.coe_ne_zero r, b, Module.Flat.tensorProduct_mk_injective O 𝒢.coord K ?_⟩
  have h := f.genericFiberIso_hom_one_tmul b
  rw [← hb', map_smul, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply, ← map_smul, algebraMap_smul,
    ← TensorProduct.tmul_smul] at h
  exact (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)).injective h

/-- Let `φ : P → A` be a homomorphism of algebras over a discrete valuation ring, where `A` is torsion-free. If `φ` is
injective modulo the maximal ideal and every element of `A` has a nonzero multiple in the image, then `φ` is
surjective. -/
private theorem surjective_of_injective_residue {P A : Type u} [CommRing P] [Algebra O P] [CommRing A] [Algebra O A]
    [Module.IsTorsionFree O A] (φ : P →ₐ[O] A)
    (hκ : ∀ b, (1 : ResidueField O) ⊗ₜ[O] φ b = 0 → (1 : ResidueField O) ⊗ₜ[O] b = 0)
    (hφ : ∀ a : A, ∃ r : O, r ≠ 0 ∧ r • a ∈ Set.range φ) : Function.Surjective φ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  -- a multiple by a power of a uniformizer can be divided by the uniformizer
  have key (N : ℕ) : ∀ a : A, π ^ N • a ∈ Set.range φ → a ∈ Set.range φ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rintro a ⟨b, hb⟩
      have h : b ∈ (maximalIdeal O).map (algebraMap O P) := by
        rw [← ker_residue, ← ResidueField.algebraMap_eq,
          ← Algebra.TensorProduct.ker_includeRight_of_surjective residue_surjective]
        refine hκ b ?_
        rw [hb, pow_succ', mul_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff π).mpr hπ.not_isUnit, zero_mul, TensorProduct.zero_tmul]
      rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h
      obtain ⟨c, rfl⟩ := h
      refine ih a ⟨c, smul_right_injective _ hπ.ne_zero ?_⟩
      beta_reduce
      rw [← map_smul, Algebra.smul_def, mul_comm, hb, smul_smul, pow_succ']
  intro a
  obtain ⟨r, hr, b, hb⟩ := hφ a
  obtain ⟨N, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  exact key N a ⟨(↑u⁻¹ : O) • b, by rw [map_smul, hb, smul_smul, Units.inv_mul_cancel_left]⟩

variable [PerfectField (ResidueField O)] (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]

include p

/-- **A reductive model cannot be enlarged.** Let `𝒢 → 𝒢'` be a homomorphism of smooth models of an affine group over a
discrete valuation ring with a perfect residue field of positive characteristic. If `𝒢` is reductive and `𝒢'` has
connected fibres, then the homomorphism of the coordinate algebras is surjective. (It is always injective, so the two
models are isomorphic.) -/
theorem smoothModelHom_surjective_of_isReductive (f : SmoothModel.Hom 𝒢' 𝒢) (h : 𝒢.IsReductive)
    (h' : 𝒢'.HasConnectedFibers) : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f.left) := by
  let κ := ResidueField O
  let φ : 𝒢'.coord →ₐc[O] 𝒢.coord := FiniteTypeCommHopfAlgCat.toBialgHom f.left
  let fκ : 𝒢'.specialFiber ⟶ 𝒢.specialFiber := FiniteTypeCommHopfAlgCat.baseChangeMap (K := κ) f.left
  have : Algebra.Smooth κ 𝒢'.specialFiber := inferInstanceAs (Algebra.Smooth κ (κ ⊗[O] 𝒢'.coord))
  have hκ : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom fκ) := by
    refine injective_of_forall_pow_eq_one p fκ h.specialFiber h'.specialFiber
      ((ringKrullDim_specialFiber 𝒢').trans (ringKrullDim_specialFiber 𝒢).symm) fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := exists_pow_eq_one_of_mapDomain_eq_one (p := p)
      (by rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]) φ (exists_smul_mem_range f) _
      (mapDomain_symm_eq_one f.left x hx)
    exact ⟨m, (AlgHom.baseChangePointsMulEquiv (k := O) (K := κ) (A := 𝒢.coord)
      (R := AlgebraicClosure κ)).symm.injective (by rw [map_pow, hm, map_one])⟩
  refine surjective_of_injective_residue (φ : 𝒢'.coord →ₐ[O] 𝒢.coord) (fun b hb ↦ hκ ?_) (exists_smul_mem_range f)
  rw [map_zero]
  exact (FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul f.left 1 b).trans hb

/-- Let `𝒢 → 𝒢'` be a homomorphism of smooth models of an affine group over a discrete valuation ring with a perfect
residue field of positive characteristic. If `𝒢` is reductive and `𝒢'` has connected fibres, then the two models have
the same integral points. -/
theorem smoothModelHom_integralPoints_eq_of_isReductive (f : SmoothModel.Hom 𝒢' 𝒢) (h : 𝒢.IsReductive)
    (h' : 𝒢'.HasConnectedFibers) : 𝒢.integralPoints = 𝒢'.integralPoints := by
  refine le_antisymm f.integralPoints_le fun g hg ↦ ?_
  rw [SmoothModel.mem_integralPoints_iff] at hg ⊢
  intro a
  obtain ⟨b, rfl⟩ := smoothModelHom_surjective_of_isReductive p f h h' a
  rw [f.genericFiberIso_hom_one_tmul]
  exact hg b

end Models

end Functoriality
