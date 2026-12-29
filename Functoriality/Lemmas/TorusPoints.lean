/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.SubgroupPoints
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# The points of a torus are products of values of cocharacters

Let `D` be an affine group of finite type over an algebraically closed field `K`, and let `C` be a torus in `D`, that
is, a closed subgroup that is a torus. A group of points of `D` that contains the values of all cocharacters of `C`
contains all points of `C` (`subgroupPoints_le_of_forall_pointsHom_mem`). This reduces statements on tori in `D` to
statements on cocharacters of `D`.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom TauCeti.Cocharacter TauCeti.CommHopfAlgCat

namespace Functoriality

universe u

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- Let `π` define a homomorphism from a split torus to `D`. If a group of points of `D` contains the values of `π ∘ λ`
for all cocharacters `λ` of the torus, then it contains the image of all points of the torus. -/
private theorem mapDomain_mem_of_forall_pointsHom_mem {σ : Type*} [Finite σ]
    (π : H →ₐc[K] MonoidAlgebra K (Multiplicative (σ →₀ ℤ))) {S : Subgroup (WithConv (H →ₐ[K] K))}
    (h : ∀ ψ u, pointsHom K (π.cocharacter ψ) u ∈ S)
    (x : WithConv (MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) →ₐ[K] K)) : BialgHom.mapDomain π x ∈ S := by
  classical
  have := Fintype.ofFinite σ
  let e := SplitTorus.pointsMulEquiv (R := K) (A := K) (σ := σ)
  obtain ⟨c, rfl⟩ := e.symm.surjective x
  -- the point with the coordinates `c` is the product of the values at `c i` of the coordinate cocharacters
  suffices h' : c ∈ S.comap ((BialgHom.mapDomain π).comp e.symm.toMonoidHom) from h'
  rw [← Finset.univ_prod_mulSingle c]
  refine Subgroup.prod_mem _ fun i _ ↦ ?_
  let ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ := (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative
  have h₁ : e.symm (Pi.mulSingle i (c i)) = DiagonalizableGroup.cocharPoints ψ
      ((DiagonalizableGroup.pointsMulEquiv (R := K)).symm (zpowersHom Kˣ (c i))) := by
    refine e.symm_apply_eq.2 (funext fun j ↦ ?_)
    rw [SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
      DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom, DiagonalizableGroup.pairing_def]
    simp [ψ, Pi.mulSingle_apply, Finsupp.single_apply, eq_comm (a := i) (b := j)]
  have h₂ := h ψ (c i)
  rw [pointsHom_cocharacter, ← h₁] at h₂
  exact h₂

/-- **The points of a torus are products of values of cocharacters.** Let `C` be a torus in `D`. If a group `S` of
points of `D` contains the values of all cocharacters of `D` that have values in `C`, then it contains all points of
`C`. -/
theorem subgroupPoints_le_of_forall_pointsHom_mem [IsAlgClosed K] {C : HopfIdeal K H}
    (hC : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H C)) {S : Subgroup (WithConv (H →ₐ[K] K))}
    (h : ∀ l : H →ₐc[K] LaurentPolynomial K, (∀ u, pointsHom K l u ∈ subgroupPoints C) → ∀ u, pointsHom K l u ∈ S) :
    subgroupPoints C ≤ S := by
  -- the torus `C` is split, because `K` is algebraically closed
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff K _).1 (torusCommHopfAlgProperty.split K _ hC)
  let i' := (forget₂ (FiniteTypeCommHopfAlgCat K) (_root_.CommHopfAlgCat K)).mapIso i
  let π : H →ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :=
    i'.inv.hom.comp (CommHopfAlgCat.mkQuotient H.obj C).hom
  have hπ (x) : BialgHom.mapDomain (A := K) π x =
      BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj C).hom (BialgHom.mapDomain i'.inv.hom x) := by
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  intro g hg
  obtain ⟨x, rfl⟩ := (range_mapDomain_mkQuotient C).ge hg
  have hx : BialgHom.mapDomain i'.inv.hom (BialgHom.mapDomain i'.hom.hom x) = x := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, i'.inv_hom_id,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]
  rw [← hx, ← hπ]
  refine mapDomain_mem_of_forall_pointsHom_mem π (fun ψ u ↦ h _ (fun u ↦ ?_) u) _
  rw [pointsHom_cocharacter, hπ]
  exact (range_mapDomain_mkQuotient C).le ⟨_, rfl⟩

end Functoriality
