/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter

/-!
# Conjugation on a split torus and its cocharacters

Let `X` be a free abelian group of finite rank, and let `D(X)` be the split torus with the group of characters `X`.

* `exists_pairing_apply_eq`: every automorphism of the group of cocharacters of `D(X)` is dual to an automorphism of
  `X`.
* `conjugatesBy_of_forall_pointsHom`: let `π` define a homomorphism from `D(X)` to an affine group `G` over a ring `R`,
  and let `n` be a point of `G` over a field `K` that has a unit of infinite order. If the conjugation by `n` carries
  every cocharacter `ψ` of `D(X)` to `ψ ∘ σ`, for an endomorphism `σ` of `X`, then it acts on `D(X)` by `σ`, in the
  sense of `BialgHom.ConjugatesBy` of TauCeti. This is a relation between functions on the torus, and not only between
  its points over `K`.

*Proof of the second statement.* The values of the cocharacters generate the group of points of the torus over `K`.
Hence the relation holds for all points of the torus over `K`. Every function on the torus over `K` that is zero at all
these points is zero, by the linear independence of characters. Therefore the relation holds for functions.
-/

@[expose] public section

open TauCeti WithConv

namespace Functoriality

section SplitTorus

variable {ι : Type*}

/-- Let `K` be a field with a unit `v` of infinite order. An element of the group algebra `K[X]` of a free abelian group
`X` is zero if it vanishes at all homomorphisms `t : X → Kˣ`. -/
private theorem eq_zero_of_forall_point_eq_zero {K : Type*} [Field K] {v : Kˣ} (hv : ¬IsOfFinOrder v)
    {f : MonoidAlgebra K (Multiplicative (ι →₀ ℤ))}
    (hf : ∀ t : Multiplicative (ι →₀ ℤ) →* Kˣ, DiagonalizableGroup.point (R := K) t f = 0) : f = 0 := by
  -- the evaluations at two different elements of `X` are different
  let ev : Multiplicative (ι →₀ ℤ) → ((Multiplicative (ι →₀ ℤ) →* Kˣ) →* K) := fun χ ↦
    (Units.coeHom K).comp (MonoidHom.eval χ)
  have hev : Function.Injective ev := fun χ χ' h ↦ by
    refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ injective_zpow_iff_not_isOfFinOrder.mpr hv ?_)
    exact Units.ext (DFunLike.congr_fun h
      ((zpowersHom Kˣ v).comp (FunLike.evalAddMonoidHom (ι →₀ ℤ) i).toMultiplicative))
  -- so they are linearly independent
  have h := linearIndependent_iff.mp ((linearIndependent_monoidHom (Multiplicative (ι →₀ ℤ) →* Kˣ) K).comp ev hev)
    f.coeff ?_
  · exact MonoidAlgebra.coeff_injective h
  · ext t
    rw [Pi.zero_apply, ← hf t, Finsupp.linearCombination_apply, Finsupp.sum_apply', DiagonalizableGroup.point_apply]
    simp [ev]

/-- Every automorphism `w` of the group of cocharacters of a split torus of finite rank is dual to an automorphism `σ`
of the group of characters. -/
theorem exists_pairing_apply_eq [Finite ι] (w : MulAut (Multiplicative (ι →₀ ℤ) →* Multiplicative ℤ)) :
    ∃ σ : MulAut (Multiplicative (ι →₀ ℤ)), ∀ χ μ,
      DiagonalizableGroup.pairing (σ χ) μ = DiagonalizableGroup.pairing χ (w μ) := by
  let p := (SplitTorus.latticePairing (σ := ι)).toPerfPair
  let e := p ≪≫ₗ (MulEquiv.toAdditive w).toIntLinearEquiv.dualMap ≪≫ₗ p.symm
  refine ⟨AddEquiv.toMultiplicative e.toAddEquiv, fun χ μ ↦ ?_⟩
  have h : p (e χ.toAdd) (Additive.ofMul μ) = p χ.toAdd (Additive.ofMul (w μ)) := by
    simp [e]
  rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, SplitTorus.latticePairing_ofMul,
    SplitTorus.latticePairing_ofMul] at h
  exact h

end SplitTorus

section ConjugatesBy

variable {R K H ι : Type*} [CommRing R] [Field K] [Algebra R K] [CommRing H] [HopfAlgebra R H] [Finite ι]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative (ι →₀ ℤ))}

/-- A group of points of a split torus of finite rank that contains the values of all cocharacters contains all
points. -/
private theorem eq_top_of_forall_cocharPoints_mem
    {S : Subgroup (WithConv (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) →ₐ[R] K))}
    (h : ∀ ψ (u : Kˣ), DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Kˣ u)) ∈ S) : S = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let e := SplitTorus.pointsMulEquiv (R := R) (A := K) (σ := ι)
  refine Subgroup.eq_top_iff' S |>.mpr fun x ↦ ?_
  obtain ⟨c, rfl⟩ := e.symm.surjective x
  -- the point with the coordinates `c` is the product of the values at `c i` of the coordinate cocharacters
  suffices h' : c ∈ S.comap e.symm.toMonoidHom from h'
  rw [← Finset.univ_prod_mulSingle c]
  refine Subgroup.prod_mem _ fun i _ ↦ ?_
  let ψ : Multiplicative (ι →₀ ℤ) →* Multiplicative ℤ := (FunLike.evalAddMonoidHom (ι →₀ ℤ) i).toMultiplicative
  have h₁ : e.symm (Pi.mulSingle i (c i)) = DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := R)).symm (zpowersHom Kˣ (c i))) := by
    refine e.symm_apply_eq.2 (funext fun j ↦ ?_)
    rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
      DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom, DiagonalizableGroup.pairing_def]
    simp [ψ, Pi.mulSingle_apply, Finsupp.single_apply, eq_comm (a := i) (b := j)]
  change e.symm (Pi.mulSingle i (c i)) ∈ S
  exact h₁ ▸ h ψ (c i)

/-- **Conjugation on a split torus is determined by its effect on the cocharacters.** Let `π` define a homomorphism from
a split torus `D(X)` to a group `G`, let `σ` be an endomorphism of `X`, and let `n` be a point of `G` over a field with
a unit of infinite order. If `n` conjugates the values of every cocharacter `ψ` of the torus to the values of `ψ ∘ σ`,
then conjugation by `n` is the endomorphism of the torus given by `σ`. -/
theorem conjugatesBy_of_forall_pointsHom {v : Kˣ} (hv : ¬IsOfFinOrder v) {n : WithConv (H →ₐ[R] K)}
    {σ : Multiplicative (ι →₀ ℤ) →* Multiplicative (ι →₀ ℤ)}
    (h : ∀ (ψ : Multiplicative (ι →₀ ℤ) →* Multiplicative ℤ) (u : Kˣ),
      n * Cocharacter.pointsHom K (π.cocharacter ψ) u * n⁻¹ = Cocharacter.pointsHom K (π.cocharacter (ψ.comp σ)) u) :
    π.ConjugatesBy n σ := by
  -- the relation `n t n⁻¹ = σ(t)` holds for all points `t` of the torus over `K`
  have h₁ (t : WithConv (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)) →ₐ[R] K)) :
      n * π.mapDomain t = π.mapDomain (DiagonalizableGroup.pointsMap σ t) * n := by
    have h' := eq_top_of_forall_cocharPoints_mem (R := R) (K := K) (ι := ι)
      (S := MonoidHom.eqLocus ((MulAut.conj n).toMonoidHom.comp π.mapDomain)
        (π.mapDomain.comp (DiagonalizableGroup.pointsMap σ))) fun ψ u ↦ by
      have h₁ := h ψ u
      rw [BialgHom.pointsHom_cocharacter, BialgHom.pointsHom_cocharacter] at h₁
      change n * π.mapDomain _ * n⁻¹ = π.mapDomain _
      rw [h₁, DiagonalizableGroup.pointsMap_cocharPoints]
    exact mul_inv_eq_iff_eq_mul.mp (Subgroup.eq_top_iff' _ |>.mp h' t)
  -- so it holds for the universal point, because the points over `K` separate the functions on the torus over `K`
  refine BialgHom.conjugatesBy_iff_groupLikePoint.mpr (WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_))
  refine sub_eq_zero.mp (eq_zero_of_forall_point_eq_zero hv fun t ↦ ?_)
  let φ : MonoidAlgebra K (Multiplicative (ι →₀ ℤ)) →ₐ[R] K :=
    (DiagonalizableGroup.point (R := K) t).restrictScalars R
  have hφ (f : Multiplicative (ι →₀ ℤ) →* Multiplicative (ι →₀ ℤ)) :
      AlgHom.mapValue φ (π.mapDomain (DiagonalizableGroup.groupLikePoint R K f)) =
        π.mapDomain (DiagonalizableGroup.pointsMap f (toConv (DiagonalizableGroup.point t))) := by
    have h₂ := DiagonalizableGroup.mapValue_groupLikePoint (R := R) (B := K) f
      (toConv (DiagonalizableGroup.point (R := R) t))
    rw [ofConv_toConv, DiagonalizableGroup.charOfPoint_point] at h₂
    rw [← h₂, BialgHom.mapDomain_mapValue_apply]
  have hn : AlgHom.mapValue φ (AlgHom.mapValue (IsScalarTower.toAlgHom R K _) n) = n := by
    ext a
    simp [φ, AlgHom.mapValue_apply]
  have h₂ : AlgHom.mapValue φ (AlgHom.mapValue (IsScalarTower.toAlgHom R K _) n *
        π.mapDomain (DiagonalizableGroup.groupLikePoint R K (.id _))) =
      AlgHom.mapValue φ (π.mapDomain (DiagonalizableGroup.groupLikePoint R K σ) *
        AlgHom.mapValue (IsScalarTower.toAlgHom R K _) n) := by
    rw [map_mul, map_mul, hn, hφ, hφ, DiagonalizableGroup.pointsMap_id, MonoidHom.id_apply, h₁]
  rw [AlgHom.mapValue_apply φ, AlgHom.mapValue_apply φ] at h₂
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (WithConv.toConv_injective h₂) a

end ConjugatesBy

end Functoriality
