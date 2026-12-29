/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.StandardLevi
public import Functoriality.Dual.Parameter.Twist
import Functoriality.Dual.Parameter.FixedCenter
import Functoriality.Lemmas.DominantCocharacters
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Connected.Characteristic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Points
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Semisimple parameters are irreducible in a standard Levi subgroup

Let `D` be a connected reductive group over an algebraically closed field `K` of characteristic zero, with a maximal
torus `T` and a Borel subgroup `B ⊇ T`, and let `Δ` be a finite group that acts on `D` and maps `T` and `B` to
themselves. Let `φ` be a semisimple parameter of `Γ` with values in `D ⋊ Δ`, and suppose that `Γ → Δ` is surjective.
This file proves (`LParameter.exists_isStandardLevi`): some conjugate `g • φ` with `g ∈ D(K)` has values in `L ⋊ Δ` for
a standard Levi subgroup `L` of `D` that `Δ` maps to itself, and it is irreducible in `L ⋊ Δ`. Moreover, if `C` is a
torus in `D` that centralizes the image of `φ`, then `L` can be chosen such that `g C g⁻¹` lies in `(Z(L)^Δ)°`.

*Proof.* Let `A` be a maximal one among the tori in `D` that contain `C` and centralize the image of `φ`. By
`Functoriality.Lemmas.DominantCocharacters` there is a cocharacter `μ` of `A` with `Z_D(μ) = Z_D(A)`, and after
conjugation `μ` is a cocharacter of `T` with `B ⊆ P_μ`, so `L = Z_D(μ)` is a standard Levi subgroup. Let `(d, q)` be a
point in the image of `φ`. It centralizes `μ`, so `d` conjugates the cocharacter `q(μ)` to `μ`. The parabolic subgroups
of `μ` and `q(μ)` both contain `B`, because `q` maps `B` to itself. Conjugate parabolic subgroups that contain `B` are
equal, and they are their own normalizers, so `d` lies in `P_μ`. Moreover, `q(μ)` is a cocharacter of `T`, because `q`
maps `T` to itself, so `d⁻¹` conjugates `μ` to a cocharacter of `Z_D(μ)`. The only elements of `P_μ` with this property
are those of `Z_D(μ) = L`, so `d` lies in `L`, and `q(μ) = μ`. Since `Γ → Δ` is surjective, `Δ` fixes `μ`, so it maps
`L` to itself, and `φ` has values in `L ⋊ Δ`.

The parameter is irreducible in `L ⋊ Δ`: let `ν` be a cocharacter of `L` whose parabolic subgroup of `L ⋊ Δ` contains
the image. Because `φ` is semisimple, a conjugate `ν'` of `ν` by a point of `L` centralizes the image. Since `A` is
central in `L`, there is a maximal torus of `L` that contains `A` and the image of `ν'`. The identity component of the
centralizer of `φ` in this torus is a torus that also contains both, so it is `A`, because `A` is maximal. So `ν'` is a
cocharacter of `A`, and it is central in `L`. Hence `ν = ν'`, and the parabolic subgroup of `ν` is everything.

Finally, a torus in `L` that centralizes a parameter which is irreducible in `L ⋊ Δ` lies in `(Z(L)^Δ)°`
(`LParameter.IsIrreducibleIn.connectedFixedCenter_le`). This applies to the conjugate of `C`, because `C ⊆ A ⊆ Z_D(A)`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* A. Borel, *Automorphic L-functions*, Proc. Symp. Pure Math. 33.2 (1979), §3.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### Points and tori in closed subgroups -/

section ClosedSubgroups

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- The points of the image of a cocharacter `μ` are its values. -/
private theorem mem_subgroupPoints_ker_iff [IsAlgClosed K] {μ : H →ₐc[K] LaurentPolynomial K}
    {x : WithConv (H →ₐ[K] K)} :
    x ∈ subgroupPoints (HopfIdeal.ker μ) ↔ ∃ t, pointsHom K μ t = x := by
  refine (SetLike.ext_iff.1 ((CommHopfAlgCat.ofHom μ).quotientPointsSubgroup_ker_eq_range K) x).trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨MultiplicativeGroup.pointsMulEquiv y, by simp [pointsHom_apply]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (pointsHom_apply μ t).symm⟩

/-- The points of a conjugate `g I g⁻¹` of a closed subgroup are the conjugates of the points of `I`. -/
private theorem exists_mem_subgroupPoints_of_conjugate {I : HopfIdeal K H} {g x : WithConv (H →ₐ[K] K)}
    (hx : x ∈ subgroupPoints (I.conjugate g)) : ∃ y ∈ subgroupPoints I, g * y * g⁻¹ = x := by
  have h : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  exact ⟨_, (mul_mul_inv_mem_conjugate_iff I g _).1 (h.symm ▸ hx), h⟩

/-- Let `A` be a torus in a closed subgroup `L` of `D` that is maximal among the tori in `D` with points in `S`. Then it
is maximal among the tori in `L` with points in `S`. -/
private theorem isMaximalTorusIn_map_mkQuotient {S : Set (WithConv (H →ₐ[K] K))} {I A : HopfIdeal K H}
    (hA : HopfIdeal.IsMaximalTorusIn H S A) (hIA : I ≤ A) :
    HopfIdeal.IsMaximalTorusIn (FiniteTypeCommHopfAlgCat.quotient H I)
      (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom ⁻¹' S)
      (A.map (CommHopfAlgCat.mkQuotient H.obj I).hom) := by
  let p := CommHopfAlgCat.mkQuotient H.obj I
  have hp : Function.Surjective p.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  have hAp : (A.map p.hom).comapOfSurjective p.hom hp = A := HopfIdeal.comapOfSurjective_map_mkBialgHom hIA
  -- a closed subgroup of `L` is a torus if and only if it is a torus as a closed subgroup of `D`
  have h₁ (J : HopfIdeal K (FiniteTypeCommHopfAlgCat.quotient H I)) :=
    prop_quotient_comapOfSurjective_iff (L := .quotient H I) p hp (torusCommHopfAlgProperty K) J
  have hI (J : HopfIdeal K (H.obj.quotient I)) : I ≤ J.comapOfSurjective p.hom hp := fun a ha ↦ by
    have h : p.hom a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    exact HopfIdeal.mem_comapOfSurjective.2 (h ▸ zero_mem J)
  have h₂ (J : HopfIdeal K (H.obj.quotient I)) :
      (quotientPointsSubgroup (H.obj.quotient I) J (.of K K) : Set _) ⊆ BialgHom.mapDomain p.hom ⁻¹' S ↔
        (quotientPointsSubgroup H.obj (J.comapOfSurjective p.hom hp) (.of K K) : Set _) ⊆ S := by
    have h (x : WithConv (H.obj.quotient I →ₐ[K] K)) :=
      BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff p.hom hp J (.of K K) x
    refine ⟨fun hS x hx ↦ ?_, fun hS x hx ↦ hS ((h x).2 hx)⟩
    obtain ⟨y, rfl⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff I (g := x)).2 fun a ha ↦
      (mem_quotientPointsSubgroup_iff _ _ _ _).1 hx a (hI J ha)
    exact hS ((h y).1 hx)
  rw [HopfIdeal.isMaximalTorusIn_iff] at hA ⊢
  refine ⟨(h₁ _).1 (hAp.symm ▸ hA.1), (h₂ _).2 (hAp.symm ▸ hA.2.1), fun J hJ hJS hJA ↦ ?_⟩
  have h := hA.2.2 _ ((h₁ J).2 hJ) ((h₂ J).1 hJS) (hAp ▸ HopfIdeal.comapOfSurjective_mono p.hom hp hJA)
  exact (HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff p.hom hp).1 (hAp.trans h)

end ClosedSubgroups

namespace LParameter

variable {K : Type u} [Field K] [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}

variable [IsTopologicalRing K] [DiscreteTopology Q]

/-! ### A criterion for irreducibility -/

section Centralizer

variable {φ : LParameter ρ η K}

/-- The points of `D` that centralize the image of a parameter are the points of a closed subgroup. -/
private theorem exists_mem_subgroupPoints_iff_smul_eq (φ : LParameter ρ η K) :
    ∃ Z : HopfIdeal K H, ∀ s, s ∈ subgroupPoints Z ↔ s • φ = φ := by
  let S : Set (WithConv ((action ρ).coordinateHopfAlgebra →ₐ[K] K)) := semidirectPoint ρ K '' image φ
  refine ⟨inlPreimage (HopfIdeal.pointCentralizer S), fun s ↦ ?_⟩
  rw [mem_subgroupPoints_inlPreimage_iff, ← inl_mem_centralizer_image_iff, Subgroup.mem_centralizer_iff]
  refine (SetLike.ext_iff.1 (HopfIdeal.quotientPointsSubgroup_pointCentralizer S) _).trans ?_
  rw [Subgroup.mem_centralizer_iff, Set.forall_mem_image]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← map_mul, ← map_mul, (ConstantGroup.semidirectPoint_injective ρ).eq_iff]

/-- If the image of a semisimple parameter lies in `P_ν`, then it centralizes a conjugate of `ν`. -/
private theorem exists_conjCocharacter_smul_eq (hφ : IsSemisimple φ) {ν : H →ₐc[K] LaurentPolynomial K}
    (h : image φ ≤ dynamicParabolic ρ ν) :
    ∃ u : WithConv (H →ₐ[K] K), ∀ t, pointsHom K (ν.conjCocharacter u) t • φ = φ := by
  obtain ⟨d, hd⟩ := image_le_dynamicParabolic_iff.1 h
  obtain ⟨u, hu, hud⟩ := CrossedCocycle.isSemisimple_iff_exists_smul_eq.1 hφ ν d hd
  refine ⟨u⁻¹, fun t ↦ ?_⟩
  -- the limit `u • φ` of `φ` along `ν` is centralized by `ν`
  have h₁ : pointsHom K ν t • u • φ = u • φ := by
    refine inl_mem_centralizer_image_iff.1 (Subgroup.mem_centralizer_iff.2 ?_)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨hγ, hlim⟩ := CrossedCocycle.isCocharacterLimit_iff_limit_eq.1 hd γ
    have h₂ := commute_pointsHom_of_mem_levi _ (limit_mem_levi ⟨_, hγ⟩) t
    have h₃ : pointsHom K (ν.comp (action ρ).coordinateInl.hom) t = semidirectPoint ρ K (inl (pointsHom K ν t)) := by
      rw [pointsHom_apply, pointsHom_apply, mapDomain_comp]
      exact (ConstantGroup.semidirectPoint_inl ρ _).symm
    apply ConstantGroup.semidirectPoint_injective ρ
    rw [hlim, h₃] at h₂
    rw [LParameter.toCrossedCocycle_smul, hud, map_mul, map_mul]
    exact h₂
  have h₂ : pointsHom K (ν.conjCocharacter u⁻¹) t = u⁻¹ * pointsHom K ν t * u := by
    rw [pointsHom_conjCocharacter, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, inv_inv]
  rw [h₂, mul_smul, mul_smul, h₁, inv_smul_smul]

/-- A semisimple parameter is irreducible if a maximal torus of its centralizer is central in `D`. -/
private theorem isIrreducible_of_isMaximalTorusIn [IsAlgClosed K] [CharZero K] (hη : Function.Surjective η)
    (hφ : IsSemisimple φ) {A : HopfIdeal K H}
    (hA : HopfIdeal.IsMaximalTorusIn H (MulAction.stabilizer (WithConv (H →ₐ[K] K)) φ) A)
    (hA' : ∀ a ∈ subgroupPoints A, ∀ x, Commute a x) : IsIrreducible φ := by
  intro ν hν
  -- a conjugate `ν'` of `ν` centralizes `φ`
  obtain ⟨u, hu⟩ := exists_conjCocharacter_smul_eq hφ hν
  set ν' := ν.conjCocharacter u with hν'
  have hν'S : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.ker ν')) :=
    HopfIdeal.torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom ν')
  -- a maximal torus `T₁` that contains the image of `ν'` contains `A` too, because `A` is central
  obtain ⟨T₁, hT₁ν, hT₁⟩ := HopfIdeal.exists_isMaximalTorus_le H hν'S
  have hT₁A : T₁ ≤ A := by
    obtain ⟨T₂, hT₂A, hT₂⟩ := HopfIdeal.exists_isMaximalTorus_le H hA.torus
    obtain ⟨g, rfl⟩ := hT₂.exists_conjugate_eq hT₁
    refine (HopfIdeal.conjugate_mono g hT₂A).trans (subgroupPoints_le_iff.1 fun a ha ↦ ?_)
    have h := (mul_mul_inv_mem_conjugate_iff A g a).2 ha
    rwa [← (hA' a ha g).eq, mul_inv_cancel_right] at h
  -- the identity component `J` of the centralizer of `φ` in `T₁` is a torus that contains `A` and the image of `ν'`
  obtain ⟨Z, hZ⟩ := exists_mem_subgroupPoints_iff_smul_eq φ
  have hJ : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (Z ⊔ T₁).identityComponent) :=
    torusCommHopfAlgProperty_quotient_identityComponent (.of_surjective K _ _
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe H le_sup_right)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective H le_sup_right)
      (hT₁.torus.split K _).groupLikeSpanned)
  have hJA : (Z ⊔ T₁).identityComponent ≤ A :=
    HopfIdeal.identityComponent_le_of_le
      (sup_le (subgroupPoints_le_iff.1 fun s hs ↦ (hZ s).2 (hA.points_subset hs)) hT₁A)
      (hA.torus.geometricallyConnected K _)
  have hJν : (Z ⊔ T₁).identityComponent ≤ HopfIdeal.ker ν' := by
    refine HopfIdeal.identityComponent_le_of_le (sup_le (subgroupPoints_le_iff.1 fun s hs ↦ (hZ s).2 ?_) hT₁ν)
      (hν'S.geometricallyConnected K _)
    obtain ⟨t, rfl⟩ := mem_subgroupPoints_ker_iff.1 hs
    exact hu t
  -- because `A` is maximal, it contains the image of `ν'`, so `ν'` is central in `D`
  have hAν : A ≤ HopfIdeal.ker ν' := by
    refine ((HopfIdeal.isMaximalTorusIn_iff.1 hA).2.2 _ hJ (fun s hs ↦ (hZ s).1 ?_) hJA).trans_le hJν
    exact subgroupPoints_antitone (le_sup_left.trans (HopfIdeal.le_identityComponent _)) hs
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  have hlevi : levi K ν' = ⊤ := eq_top_iff.2 fun x _ ↦ by
    refine ν'.mem_levi_of_infinite_commute_pointsHom (Set.infinite_univ.mono fun t _ ↦ ?_)
    exact (hA' _ (subgroupPoints_antitone hAν (mem_subgroupPoints_ker_iff.2 ⟨t, rfl⟩)) x).symm
  -- hence `ν = ν'`, and the parabolic subgroup of `ν` is everything
  have hνν' : ν = ν' := by
    rw [← (conjCocharacter_eq_self_iff ν' u⁻¹).2 (hlevi ▸ Subgroup.mem_top _), hν', conjCocharacter_conjCocharacter,
      inv_mul_cancel, conjCocharacter_one]
  exact dynamicParabolic_eq_top_of_image_le hη hν (eq_top_iff.2 (hνν' ▸ hlevi.ge.trans levi_le_parabolic))

/-! ### Parameters that centralize a cocharacter -/

omit [Finite Q] in
/-- Let `B` be a Borel subgroup and `M` a closed subgroup of `D` that `Δ` maps to themselves. Let `μ` be a cocharacter
of `M` that centralizes a parameter `φ`, with `B ⊆ P_μ` and `M ⊆ Z_D(μ)`. Then the elements `η γ` fix `μ`, and `φ` has
values in `Z_D(μ)`. -/
private theorem comp_eq_self_and_mem_levi [CharZero K] (hD : reductiveCommHopfAlgProperty K H)
    {B M : HopfIdeal K H} (hB : HopfIdeal.IsBorelOverAlgClosed K H B) (hBs : B.IsStable ρ) (hMs : M.IsStable ρ)
    {μ : H →ₐc[K] LaurentPolynomial K} (hμB : parabolicDefiningHopfIdeal μ ≤ B) (hμM : M ≤ HopfIdeal.ker μ)
    (hMμ : leviDefiningHopfIdeal μ ≤ M) (hμφ : ∀ t, pointsHom K μ t • φ = φ) (γ : Γ) :
    μ.comp ((ρ (η γ))⁻¹).asIso.hom.hom = μ ∧ φ γ ∈ levi K μ := by
  set μ' := μ.comp ((ρ (η γ))⁻¹).asIso.hom.hom with hμ'
  have hρ : ((ρ (η γ))⁻¹) = ρ (η γ)⁻¹ := (map_inv ρ _).symm
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  -- `φ γ` conjugates the image `μ'` of `μ` under `η γ` to `μ`
  have h₁ : μ'.conjCocharacter (φ γ) = μ := by
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := K) (algebraMap K K).injective
      (Set.infinite_univ.mono fun t _ ↦ ?_)
    have h : pointsHom K μ' t = pointsAction ρ K (η γ) (pointsHom K μ t) := by
      rw [pointsHom_apply, pointsHom_apply, pointsAction_apply, hμ', mapDomain_comp, MonoidHom.comp_apply]
    rw [Set.mem_ofPred_eq, pointsHom_conjCocharacter, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, h,
      mul_inv_eq_iff_eq_mul]
    exact (smul_eq_self_iff.1 (hμφ t) γ).symm
  -- the parabolic subgroups of `μ` and `μ'` contain `B` and are conjugate, so they are equal, and `φ γ` lies in them
  have h₂ : parabolicDefiningHopfIdeal μ' ≤ B := fun x hx ↦ by
    have hs := (ConcreteCategory.bijective_of_isIso ((ρ (η γ))⁻¹).asIso.hom).2
    have h : ((ρ (η γ))⁻¹).asIso.hom.hom x ∈ parabolicDefiningHopfIdeal μ := by
      rw [parabolicDefiningHopfIdeal_eq_map_of_surjective _ hs]
      exact HopfIdeal.mem_map_of_mem _ hx
    exact (hBs.apply_mem_iff (η γ)⁻¹ x).1 (hρ ▸ hμB h)
  obtain ⟨hP, hd⟩ := (hD.conjugate_eq_iff_of_le hB h₂ hμB (g := φ γ)).1
    (by rw [← parabolicDefiningHopfIdeal_conjCocharacter, h₁])
  have hd' : φ γ ∈ parabolic K μ := (quotientPointsSubgroup_parabolicDefiningHopfIdeal μ).le (hP ▸ hd)
  -- `φ γ⁻¹` conjugates `μ` to the cocharacter `μ'` of `M ⊆ Z_D(μ)`, and it lies in `P_μ`, so it lies in `Z_D(μ)`
  have h₃ : μ' = μ.conjCocharacter (φ γ)⁻¹ := by
    rw [← congrArg (conjCocharacter · (φ γ)⁻¹) h₁, conjCocharacter_conjCocharacter, inv_mul_cancel, conjCocharacter_one]
  have h₄ : genericPoint K μ' ∈ levi (LaurentPolynomial K) μ := by
    refine (quotientPointsSubgroup_leviDefiningHopfIdeal μ (.of K (LaurentPolynomial K))).le
      ((mem_quotientPointsSubgroup_iff _ _ _ _).2 fun x hx ↦ ?_)
    rw [genericPoint_self]
    exact (HopfIdeal.mem_ker μ).1 (hμM (hρ ▸ (hMs.apply_mem_iff (η γ)⁻¹ x).2 (hMμ hx)))
  have h₅ : (φ γ)⁻¹ ∈ levi K μ := by
    rw [← conj_genericPoint_mem_levi_iff μ (inv_mem hd'), ← genericPoint_self_conjCocharacter, ← h₃]
    exact h₄
  exact ⟨h₃.trans ((conjCocharacter_eq_self_iff μ _).2 h₅), inv_mem_iff.1 h₅⟩

end Centralizer

/-! ### The Levi subgroup of a semisimple parameter -/

/-- **Every semisimple parameter is irreducible in a standard Levi subgroup.** Let `D` be connected and reductive, with
a maximal torus `T` and a Borel subgroup `B ⊇ T` that `Δ` maps to themselves, and let `η : Γ → Δ` be surjective. Let `φ`
be a semisimple parameter, and let `C` be a torus in `D` whose points centralize the image of `φ`. Then there are a
point `g` of `D` and a standard Levi subgroup `L` of `D` that `Δ` maps to itself, such that the conjugate `g • φ` has
values in `L`, it is irreducible in `L ⋊ Δ`, and `g C g⁻¹` is contained in `(Z(L)^Δ)°`. -/
theorem exists_isStandardLevi [IsAlgClosed K] [CharZero K] (hD : reductiveCommHopfAlgProperty K H)
    (hη : Function.Surjective η) {r : ℕ} (T : SplitMaximalTorus K H.obj r) {B : HopfIdeal K H}
    (hB : HopfIdeal.IsBorelOverAlgClosed K H B) (hBT : B ≤ T.definingIdeal)
    (hTs : HopfIdeal.IsStable (T.definingIdeal : HopfIdeal K H) ρ) (hBs : B.IsStable ρ) {φ : LParameter ρ η K}
    (hφ : IsSemisimple φ) {C : HopfIdeal K H}
    (hC : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H C))
    (hCφ : ∀ t ∈ subgroupPoints C, t • φ = φ) :
    ∃ g L, IsStandardLevi T B L ∧ IsIrreducibleIn (g • φ) L ∧ connectedFixedCenter ρ L ≤ C.conjugate g := by
  -- a maximal torus `A ⊇ C` in the centralizer of `φ`, and a cocharacter `μ₀` of `A` with `Z_D(μ₀) = Z_D(A)`
  obtain ⟨A, hAC, hA⟩ := HopfIdeal.exists_isMaximalTorusIn_le H
    (S := MulAction.stabilizer (WithConv (H →ₐ[K] K)) φ) hC hCφ
  have := hD.smooth
  have := hD.geometricallyConnected.connectedSpace
  obtain ⟨μ₀, hAμ₀, hμ₀A, hμ₀⟩ := exists_cocharacter_forall_commute hA.torus
  -- a conjugate `μ` of `μ₀` is a cocharacter of `T` with `B ⊆ P_μ`, and it centralizes the conjugate `g • φ`
  obtain ⟨g, ψ, hψ, hψB⟩ := exists_conjCocharacter_eq_cocharacter hD T hB hBT μ₀
  set μ := T.coordinateMap.hom.cocharacter ψ
  have hgφ {s : WithConv (H →ₐ[K] K)} (hs : s • φ = φ) : (g * s * g⁻¹) • g • φ = g • φ := by
    rw [mul_smul, mul_smul, inv_smul_smul, hs]
  have hμφ (t : Kˣ) : pointsHom K μ t • g • φ = g • φ := by
    rw [← hψ, pointsHom_conjCocharacter, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]
    exact hgφ (hA.points_subset (subgroupPoints_antitone hAμ₀ (mem_subgroupPoints_ker_iff.2 ⟨t, rfl⟩)))
  have hTμ : T.definingIdeal ≤ HopfIdeal.ker μ := fun x hx ↦
    (HopfIdeal.mem_ker _).2 (T.coordinateMap.hom.ker_le_ker_cocharacter ψ ((T.mem_definingIdeal x).1 hx))
  have hL := comp_eq_self_and_mem_levi hD hB hBs hTs hψB hTμ
    (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ) hμφ
  -- so `g • φ` has values in the standard Levi subgroup `L = Z_D(μ)`, which is stable
  have hI : (leviDefiningHopfIdeal μ).IsStable ρ := HopfIdeal.isStable_iff.2 fun q x hx ↦ by
    obtain ⟨γ, hγ⟩ := hη q⁻¹
    have h := (hL γ).1
    rw [hγ, map_inv, inv_inv] at h
    rw [leviDefiningHopfIdeal_eq_map_of_surjective _ (ConcreteCategory.bijective_of_isIso (ρ q).asIso.hom).2, h]
    exact HopfIdeal.mem_map_of_mem _ hx
  have hφI (γ : Γ) : (g • φ) γ ∈ subgroupPoints (leviDefiningHopfIdeal μ) :=
    (quotientPointsSubgroup_leviDefiningHopfIdeal μ (.of K K)).ge (hL γ).2
  have hIA : leviDefiningHopfIdeal μ ≤ A.conjugate g := by
    rw [← hψ, leviDefiningHopfIdeal_conjCocharacter]
    exact HopfIdeal.conjugate_mono g hμ₀A
  have hA' : HopfIdeal.IsMaximalTorusIn H (MulAction.stabilizer (WithConv (H →ₐ[K] K)) (g • φ)) (A.conjugate g) :=
    hA.conjugate g fun s ↦ ⟨fun hs ↦ by
      rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
        smul_left_cancel_iff] at hs, hgφ⟩
  -- the torus `g A g⁻¹` is central in `L` and a maximal torus of the centralizer, so `g • φ` is irreducible in `L ⋊ Δ`
  have hcomm : ∀ a ∈ subgroupPoints (A.conjugate g), ∀ x ∈ subgroupPoints (leviDefiningHopfIdeal μ), Commute a x := by
    rw [← hψ, leviDefiningHopfIdeal_conjCocharacter]
    intro a ha x hx
    obtain ⟨a, ha', rfl⟩ := exists_mem_subgroupPoints_of_conjugate ha
    obtain ⟨x, hx', rfl⟩ := exists_mem_subgroupPoints_of_conjugate hx
    exact (hμ₀ a ha' x ((quotientPointsSubgroup_leviDefiningHopfIdeal μ₀ (.of K K)).le hx')).map (MulAut.conj g)
  have h := comap_stabilizer_mapDomain (asIso_hom_comp_mkQuotient hI) (mapDomain_mkQuotient_injective _)
    (codRestrict (g • φ) _ hI hφI)
  have hA'' := isMaximalTorusIn_map_mkQuotient hA' hIA
  rw [mapDomain_codRestrict] at h
  rw [← Subgroup.coe_comap, h] at hA''
  have hirr : IsIrreducibleIn (g • φ) (leviDefiningHopfIdeal μ) := ⟨hI, hφI, by
    refine isIrreducible_of_isMaximalTorusIn hη
      ((isSemisimple_codRestrict_iff hD (reductive_quotient_leviDefiningHopfIdeal hD μ) hI hφI).2
        ((isSemisimple_smul_iff g).2 hφ)) hA'' fun a ha x ↦ mapDomain_mkQuotient_injective _ ?_
    rw [map_mul, map_mul]
    exact hcomm _ ((mem_quotientPointsSubgroup_map_iff _ _ _ _).1 ha) _ ((range_mapDomain_mkQuotient _).le ⟨x, rfl⟩)⟩
  -- a torus that centralizes a parameter which is irreducible in `L ⋊ Δ` lies in `(Z(L)^Δ)°`
  refine ⟨g, _, ⟨ψ, hψB, rfl⟩, hirr,
    hirr.connectedFixedCenter_le ?_ (hIA.trans (HopfIdeal.conjugate_mono g hAC)) fun t ht ↦ ?_⟩
  · exact (torusCommHopfAlgProperty K).prop_of_iso (C.quotientConjugationIso (C.conjugate g) g rfl).symm hC
  · obtain ⟨t, ht', rfl⟩ := exists_mem_subgroupPoints_of_conjugate ht
    exact hgφ (hCφ t ht')

end LParameter

end Functoriality
