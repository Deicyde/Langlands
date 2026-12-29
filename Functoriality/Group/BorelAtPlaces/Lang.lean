/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Points
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Grp
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints

/-!
# Lang's theorem for the integral points over the completed maximal unramified extension

Let `𝒢` be a smooth affine group over the integers of a local field `K`, with geometrically connected special fibre.
Every point of `𝒢` over the integers of `Breve K`, the completed maximal unramified extension of `K`, is of the form
`x⁻¹ * φ x` with the arithmetic Frobenius `φ` (`exists_inv_mul_mapValue_integerFrobenius_eq`).

We prove this for every complete local ring `R` with separably closed residue field and finitely generated maximal
ideal, and every endomorphism `φ` of `R` that lifts the `q`-power map, where `𝒢` is defined over a local ring whose
residue field has `q` elements (`exists_inv_mul_mapValue_eq_of_residue_eq_pow`).

## The proof

Let `Γ n` be the kernel of the reduction `𝒢(R) → 𝒢(R / 𝔪 ^ n)`. We move a given point `g` of `Γ n` into `Γ (n + 1)` by
a twisted conjugation `g ↦ x * g * (φ x)⁻¹` with a point `x` of `Γ n`. Since `R` is complete, the products of the first
`n` corrections `x` have a limit `z`. It moves `g` into all `Γ n`, so `z * g * (φ z)⁻¹ = 1`.

* For `n = 0`, Lang's theorem over the finite residue field gives `x` modulo `𝔪`. This point lifts to `R`, because `𝒢`
  is smooth.
* For `n > 0`, the quotient `Γ n / Γ (n + 1)` is the group of linear maps from the cotangent space of `𝒢` at the
  identity to `𝔪 ^ n / 𝔪 ^ (n + 1)`. The map `φ - 1` is surjective on `𝔪 ^ n`, because `a ^ q - a = c` has a solution
  in the residue field for every `c`. So it is surjective on these linear maps too, because the cotangent space is
  projective.

The two lemmas on Lang's theorem over a finite field are adapted from the theorem `mapMulEquiv_frobeniusPoints`
(`TauCeti/AlgebraicGeometry/Frobenius/FieldPoints.lean`) and the private theorem
`exists_inv_mul_frobeniusPoints_eq_of_finiteType` (`TauCeti/AlgebraicGeometry/GroupScheme/Lang/Affine.lean`) of a newer
version of TauCeti (commit `1473730`, copyright 2026 The Tau Ceti contributors, Apache-2.0). After an update of TauCeti,
its theorem `TauCeti.FiniteField.exists_inv_mul_frobeniusPoints_eq` replaces both.
-/

@[expose] public section

open TauCeti CategoryTheory ValuativeRel MaxUnramifiedCompletion
open scoped TensorProduct

namespace Functoriality

/-! ### Successive approximation -/

/-- **Successive approximation** for the equation `x⁻¹ * σ x = g` in a group that is complete for subgroups `F n`. -/
private theorem exists_inv_mul_map_eq_of_forall_step {Γ : Type*} [Group Γ] {F : ℕ → Subgroup Γ} (hF₀ : F 0 = ⊤)
    (hF : ⨅ n, F n = ⊥) (hlim : ∀ y : ℕ → Γ, (∀ n, y (n + 1) * (y n)⁻¹ ∈ F n) → ∃ z, ∀ n, z * (y n)⁻¹ ∈ F n)
    {σ : Γ →* Γ} (hσ : ∀ n, F n ≤ (F n).comap σ)
    (h : ∀ n, ∀ g ∈ F n, ∃ x ∈ F n, x * g * (σ x)⁻¹ ∈ F (n + 1)) (g : Γ) : ∃ x, x⁻¹ * σ x = g := by
  choose! x hx hxg using h
  -- the product `y n` of the first `n` corrections moves `g` into `F n`
  let y (n : ℕ) : Γ := n.rec 1 fun n y ↦ x n (y * g * (σ y)⁻¹) * y
  have hy (n : ℕ) : y n * g * (σ (y n))⁻¹ ∈ F n := by
    induction n with
    | zero => simp [hF₀]
    | succ n ih => simpa [y, mul_assoc] using hxg n _ ih
  -- so the limit `z` of these products moves `g` into the intersection of the `F n`
  obtain ⟨z, hz⟩ := hlim y fun n ↦ by simpa [y] using hx n _ (hy n)
  have hzg : z * g * (σ z)⁻¹ ∈ ⨅ n, F n := Subgroup.mem_iInf.2 fun n ↦ by
    simpa [mul_assoc] using mul_mem (mul_mem (hz n) (hy n)) (inv_mem (hσ n (hz n)))
  rw [hF, Subgroup.mem_bot, mul_inv_eq_one] at hzg
  exact ⟨z, by rw [← hzg, inv_mul_cancel_left]⟩

section Points

open HopfAlgebra WithConv

variable {O R A : Type*} [CommRing O] [CommRing R] [Algebra O R] [CommRing A] [HopfAlgebra O A]

/-- If `R` is complete for `I`, then the points over `R` are complete for the congruence subgroups of level `I ^ n`. -/
private theorem exists_forall_mul_inv_mem_congruenceSubgroup (I : Ideal R) [IsAdicComplete I R]
    (y : ℕ → WithConv (A →ₐ[O] R)) (hy : ∀ n, y (n + 1) * (y n)⁻¹ ∈ congruenceSubgroup O A (I ^ n)) :
    ∃ z : WithConv (A →ₐ[O] R), ∀ n, z * (y n)⁻¹ ∈ congruenceSubgroup O A (I ^ n) := by
  -- the reductions of the `y n` are compatible, so they are the reductions of one point
  have hy' {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.mkₐ O (I ^ m)).comp (y n).ofConv = (Ideal.Quotient.mkₐ O (I ^ m)).comp (y m).ofConv := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      have := congruenceSubgroup_mono O A R (Ideal.pow_le_pow_right h) (hy n)
      rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, mul_inv_eq_one] at this
      exact (toConv_injective (by simpa using this)).trans ih
  have hf {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right h)).comp
      ((Ideal.Quotient.mkₐ O (I ^ n)).comp (y n).ofConv) = (Ideal.Quotient.mkₐ O (I ^ m)).comp (y m).ofConv := by
    rw [← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp_mk, hy' h]
  refine ⟨toConv (IsAdicComplete.liftAlgHom I _ hf), fun n ↦ ?_⟩
  rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, mul_inv_eq_one]
  simp [IsAdicComplete.mkₐ_comp_liftAlgHom I _ hf]

/-- If `R` is complete for `I`, then the congruence subgroups of level `I ^ n` have trivial intersection. -/
private theorem iInf_congruenceSubgroup_pow (I : Ideal R) [IsAdicComplete I R] :
    ⨅ n : ℕ, congruenceSubgroup O A (I ^ n) = ⊥ := by
  have h : ⨅ n : ℕ, I ^ n = ⊥ := by simpa using IsHausdorff.iInf_pow_smul (I := I) (M := R) inferInstance
  rw [← congruenceSubgroup_iInf, h, congruenceSubgroup_bot]

/-- **A step of the approximation.** If `φ - 1` is surjective on `I`, points of level `I` can be moved to level `J`. -/
private theorem exists_mul_mul_inv_mem_congruenceSubgroup [Algebra.FormallySmooth O A] {I J : Ideal R}
    [IsAdicComplete J R] (hIJ : I * I ≤ J) (hJI : J ≤ I) {φ : R →ₐ[O] R} (hφI : I ≤ I.comap φ) (hφJ : J ≤ J.comap φ)
    (hφ : Set.SurjOn (fun b ↦ φ b - b) I I) {g : WithConv (A →ₐ[O] R)} (hg : g ∈ congruenceSubgroup O A I) :
    ∃ x ∈ congruenceSubgroup O A I, x * g * (AlgHom.mapValue φ x)⁻¹ ∈ congruenceSubgroup O A J := by
  -- the points of level `I` modulo those of level `J` are the linear maps from the cotangent space to `I / J`
  let c := congruenceCotangentHom O A hIJ
  let π : I.restrictScalars O →ₗ[O] I.map (Ideal.Quotient.mk J) :=
    (Ideal.Quotient.mkₐ O J).toLinearMap.restrict (q := (I.map (Ideal.Quotient.mk J)).restrictScalars O)
      fun _ ↦ Ideal.mem_map_of_mem _
  let δ : I.restrictScalars O →ₗ[O] I.restrictScalars O := φ.toLinearMap.restrict hφI - LinearMap.id
  have hδ : Function.Surjective (π ∘ₗ δ) := by
    rintro ⟨_, ha⟩
    obtain ⟨a, ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
    obtain ⟨b, hb, rfl⟩ := hφ ha'
    exact ⟨⟨b, hb⟩, rfl⟩
  -- the cotangent space is projective, so the map of `g` is `(φ - 1) ∘ D` for some `D`, which is the map of a point `x`
  obtain ⟨D, hD⟩ := Module.projective_lifting_property (π ∘ₗ δ) (c ⟨g, hg⟩).toAdd hδ
  obtain ⟨x, hx⟩ := congruenceCotangentHom_surjective_of_formallySmooth (k := O) (H := A) hIJ hJI
    (Multiplicative.ofAdd (π ∘ₗ D))
  have hφx : AlgHom.mapValue φ x.1 ∈ congruenceSubgroup O A I := congruenceSubgroup_le_comap_mapValue φ hφI x.2
  -- the map of `φ x` is `φ ∘ D`, which is the sum of the maps of `x` and `g`
  have hc : c x * c ⟨g, hg⟩ = c ⟨_, hφx⟩ := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun a ↦ Subtype.ext ?_)
    obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective O A a
    let d : R := D (Bialgebra.cotangentMap O A a)
    have hd : x.1.ofConv a - algebraMap O R (Coalgebra.counit a) - d ∈ J := by
      rw [← Ideal.Quotient.eq, ← coe_congruenceCotangentHom_apply_cotangentMap hIJ, hx]
      rfl
    have hφd : (AlgHom.mapValue φ x.1).ofConv a - algebraMap O R (Coalgebra.counit a) - φ d ∈ J := by
      simpa using hφJ hd
    rw [coe_congruenceCotangentHom_apply_cotangentMap, toAdd_mul, ← hD, hx, LinearMap.add_apply, Submodule.coe_add]
    change Ideal.Quotient.mk J d + Ideal.Quotient.mk J (φ d - d) = _
    rw [← map_add, add_sub_cancel]
    exact (Ideal.Quotient.eq.2 hφd).symm
  have hker : x * ⟨g, hg⟩ * ⟨_, hφx⟩⁻¹ ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hc, mul_inv_cancel]
  rw [ker_congruenceCotangentHom, Subgroup.mem_subgroupOf] at hker
  exact ⟨x, x.2, hker⟩

end Points

/-! ### Lang's theorem over a finite field -/

section FiniteField

open AlgebraicGeometry AlgebraicGeometry.Scheme WithConv
open scoped CategoryTheory.MonObj

universe u

variable {k : Type u} [Field k] [Fintype k]

-- The two lemmas of this section are adapted from a newer version of TauCeti, see the module docstring.

/-- On the points of the coordinate ring, the Frobenius is the composition with the Frobenius of `Spec K`. -/
private theorem mapMulEquiv_frobeniusPoints {p a : ℕ} [Fact p.Prime] [CharP k p] (ha : Nat.card k = p ^ a)
    {H : Type u} [CommRing H] [Bialgebra k H] {K : Type u} [Field K] [Algebra k K] (x : WithConv (H →ₐ[k] K)) :
    Spec.mapMulEquiv (FiniteField.frobeniusPoints k 1 x) = qPowerFrobeniusOver k a ha _ ≫ Spec.mapMulEquiv x := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  -- the scheme Frobenius of `Spec K` is `Spec.map` of the `q`-power map of `K`
  have hq : (FiniteField.frobeniusAlgHom k K ^ 1).toRingHom = iterateFrobenius K p a := by
    ext z
    simp [iterateFrobenius_def, ← ha]
  have hF : (Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k K ^ 1).toRingHom)).asOver (Spec (.of k)) =
      qPowerFrobeniusOver k a ha _ := by
    apply Over.OverMorphism.ext
    simp only [OverClass.asOverHom_left, hq, Spec_map_iterateFrobenius, qPowerFrobeniusOver_left,
      qPowerFrobenius_eq_iterated]
    -- the scheme underlying `(Spec K).asOver (Spec k)` is `Spec K`
    rfl
  rw [FiniteField.frobeniusPoints_eq_mapValue, ← CommHopfAlgCat.specMap_comp_mapMulEquiv, hF]

/-- **Lang's theorem** for a group of finite type over a finite field, in terms of the coordinate ring. -/
private theorem exists_inv_mul_frobeniusPoints_eq (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) (K : Type u) [Field K] [IsSepClosed K] [Algebra k K]
    (y : WithConv (H →ₐ[k] K)) : ∃ x : WithConv (H →ₐ[k] K), x⁻¹ * FiniteField.frobeniusPoints k 1 x = y := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨a, hprime, ha⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hprime⟩
  rw [← Nat.card_eq_fintype_card] at ha
  let G := (hopfSpec (CommRingCat.of k)).obj (Opposite.op H)
  have : GeometricallyConnected G.X.hom :=
    (geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k H).mp hH
  have : LocallyOfFinitePresentation G.X.hom :=
    (algebraFinitePresentation_iff_locallyOfFinitePresentation_hopfSpec k H).mp
      (Algebra.FinitePresentation.of_finiteType.mp ‹_›)
  obtain ⟨x, hx⟩ := GroupScheme.exists_inv_mul_qPowerFrobeniusOver_comp_eq k a ha G (𝟙 G) K (Spec.mapMulEquiv y)
  rw [Grp.id_hom_hom, Category.comp_id] at hx
  obtain ⟨x, rfl⟩ := Spec.mapMulEquiv.surjective x
  refine ⟨x, Spec.mapMulEquiv.injective ?_⟩
  rw [map_mul, map_inv, mapMulEquiv_frobeniusPoints ha]
  -- by definition of `hopfSpec`, `G.X` is `(Spec H).asOver (Spec k)` with its group structure
  exact hx

end FiniteField

/-! ### Lang's theorem over a complete local ring -/

section LocalRing

open HopfAlgebra IsLocalRing WithConv

universe u

variable {O R : Type u} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [CommRing R] [IsLocalRing R]
  [IsSepClosed (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] [Algebra O R] [IsLocalHom (algebraMap O R)]
  {φ : R →ₐ[O] R} {A : Type u} [CommRing A] [HopfAlgebra O A] [Algebra.Smooth O A]

/-- **The first step of the approximation.** Each point can be moved into the kernel of the reduction modulo `𝔪`. -/
private theorem exists_mul_mul_inv_mem_congruenceSubgroup_maximalIdeal
    (hφ : ∀ x, residue R (φ x) = residue R x ^ Nat.card (ResidueField O))
    (hA : geometricallyConnectedCommHopfAlgProperty (ResidueField O)
      (CommHopfAlgCat.baseChange (K := ResidueField O) (_root_.CommHopfAlgCat.of O A))) (g : WithConv (A →ₐ[O] R)) :
    ∃ x : WithConv (A →ₐ[O] R), x * g * (AlgHom.mapValue φ x)⁻¹ ∈ congruenceSubgroup O A (maximalIdeal R) := by
  have := Fintype.ofFinite (ResidueField O)
  let ρ : R →ₐ[O] ResidueField R := IsScalarTower.toAlgHom O R (ResidueField R)
  let e := AlgHom.baseChangePointsMulEquiv (k := O) (K := ResidueField O) (A := A) (R := ResidueField R)
  -- Lang's theorem over the residue field gives `x`, and we lift `x` to a point `y` over `R`
  obtain ⟨x, hx⟩ := exists_inv_mul_frobeniusPoints_eq _ hA (ResidueField R) (e (AlgHom.mapValue ρ g))
  obtain ⟨y, hy⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := maximalIdeal R) (e.symm x).ofConv
  have hy₁ : AlgHom.mapValue ρ (toConv y) = e.symm x := by
    rw [AlgHom.mapValue_apply]
    exact congrArg toConv hy
  have hy₂ : AlgHom.mapValue ρ (AlgHom.mapValue φ (toConv y)) = e.symm (FiniteField.frobeniusPoints _ 1 x) := by
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    have ha : residue R (y a) = x.ofConv (1 ⊗ₜ a) := by
      rw [← AlgHom.baseChangePointsMulEquiv_symm_apply, ← hy]
      rfl
    rw [AlgHom.baseChangePointsMulEquiv_symm_apply, FiniteField.frobeniusPoints_apply_apply, pow_one, ← ha, ← hφ]
    simp [ρ]
  have hg : AlgHom.mapValue ρ g = (e.symm x)⁻¹ * e.symm (FiniteField.frobeniusPoints _ 1 x) := by
    rw [← map_inv, ← map_mul, hx, e.symm_apply_apply]
  refine ⟨toConv y, mem_congruenceSubgroup_iff_mapValue_eq_one.2 ?_⟩
  change AlgHom.mapValue ρ _ = 1
  rw [map_mul, map_mul, map_inv, hy₁, hy₂, hg, mul_inv_cancel_left, mul_inv_cancel]

/-- **Lang's theorem over a complete local ring.** Let `O` be a local ring whose residue field has `q` elements, and
`𝒢 = Spec A` a smooth affine group over `O` with geometrically connected special fibre. Let `O → R` be a local
homomorphism to a complete local ring with separably closed residue field and finitely generated maximal ideal, and `φ`
an endomorphism of `R` over `O` that induces the `q`-power map on the residue field. Then every point of `𝒢` over `R` is
of the form `x⁻¹ * φ x`. -/
theorem exists_inv_mul_mapValue_eq_of_residue_eq_pow (hR : (maximalIdeal R).FG)
    (hφ : ∀ x, residue R (φ x) = residue R x ^ Nat.card (ResidueField O))
    (hA : geometricallyConnectedCommHopfAlgProperty (ResidueField O)
      (CommHopfAlgCat.baseChange (K := ResidueField O) (_root_.CommHopfAlgCat.of O A))) (g : WithConv (A →ₐ[O] R)) :
    ∃ x : WithConv (A →ₐ[O] R), x⁻¹ * AlgHom.mapValue φ x = g := by
  have hm : maximalIdeal R ≤ (maximalIdeal R).comap φ := fun x hx ↦ by
    rw [← residue_eq_zero_iff] at hx
    exact (residue_eq_zero_iff _).1 ((hφ x).trans (by rw [hx, zero_pow Nat.card_pos.ne']))
  have hmn (n : ℕ) : maximalIdeal R ^ n ≤ (maximalIdeal R ^ n).comap φ :=
    (Ideal.pow_right_mono hm n).trans (Ideal.le_comap_pow _ n)
  refine exists_inv_mul_map_eq_of_forall_step (F := fun n ↦ congruenceSubgroup O A (maximalIdeal R ^ n)) (by simp)
    (iInf_congruenceSubgroup_pow _) (exists_forall_mul_inv_mem_congruenceSubgroup _)
    (fun n ↦ congruenceSubgroup_le_comap_mapValue φ (hmn n)) (fun n g hg ↦ ?_) g
  obtain rfl | hn := eq_or_ne n 0
  · simpa using exists_mul_mul_inv_mem_congruenceSubgroup_maximalIdeal hφ hA g
  · -- `φ - 1` is surjective on `𝔪 ^ n`, because `a ^ q - a = c` has a solution in the residue field for every `c`
    have hsurj : Set.SurjOn (fun b ↦ φ b - b) (maximalIdeal R ^ n : Ideal R) (maximalIdeal R ^ n : Ideal R) := by
      obtain ⟨p, _⟩ := CharP.exists (ResidueField O)
      have := Fintype.ofFinite (ResidueField O)
      obtain ⟨f, hp, hf⟩ := FiniteField.card (ResidueField O) p
      have : Fact p.Prime := ⟨hp⟩
      have : CharP (ResidueField R) p := charP_of_injective_algebraMap (algebraMap (ResidueField O) _).injective p
      rw [← Nat.card_eq_fintype_card] at hf
      simpa using LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow (φ := (φ : R →+* R)) hR f.ne_zero
        (fun x ↦ (hφ x).trans (by rw [hf])) (φ : R →+* R).toSemilinearMap n
    have : IsAdicComplete (maximalIdeal R ^ (n + 1)) R := .pow n.succ_ne_zero
    have hn' : maximalIdeal R ^ n * maximalIdeal R ^ n ≤ maximalIdeal R ^ (n + 1) := by
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
    exact exists_mul_mul_inv_mem_congruenceSubgroup hn' (Ideal.pow_le_pow_right n.le_succ) (hmn n) (hmn _) hsurj hg

end LocalRing

/-- **Lang's theorem over the integers of `Breve K`.** Let `𝒢 = Spec A` be a smooth affine group over the integers of a
nonarchimedean local field `K`, with geometrically connected special fibre. Then every point of `𝒢` over the integers of
`Breve K` is of the form `x⁻¹ * φ x`, where `φ` is the arithmetic Frobenius. -/
theorem exists_inv_mul_mapValue_integerFrobenius_eq (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (A : Type) [CommRing A] [HopfAlgebra 𝒪[K] A] [Algebra.Smooth 𝒪[K] A]
    (hA : geometricallyConnectedCommHopfAlgProperty 𝓀[K]
      (CommHopfAlgCat.baseChange (K := 𝓀[K]) (_root_.CommHopfAlgCat.of 𝒪[K] A)))
    (g : WithConv (A →ₐ[𝒪[K]] 𝒪[Breve K])) :
    ∃ x : WithConv (A →ₐ[𝒪[K]] 𝒪[Breve K]), x⁻¹ * AlgHom.mapValue (integerFrobenius K).toAlgHom x = g :=
  exists_inv_mul_mapValue_eq_of_residue_eq_pow (φ := (integerFrobenius K).toAlgHom) (IsNoetherian.noetherian _)
    residue_integerFrobenius hA g

end Functoriality
