/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Group.DynamicWeights
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-!
# The dynamic subgroups of the cocharacters of a split torus, compared through weights

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field, let `T : MaximalSplitTorus 𝒢`, and let `Y`
be the group `T.CocharacterGroup`, written multiplicatively. The groups `P(ψ)(F)`, `U(ψ)(F)` and `Z(ψ)(F)` for `ψ ∈ Y`
depend only on the signs of the pairings of `ψ` with the weights of the split torus on the Lie algebra. This file
proves the inclusions and the decompositions that the Iwasawa decomposition and the choice of a regular cocharacter use.

* `MaximalSplitTorus.fiberMap`, `MaximalSplitTorus.genericMap`: the split torus in the fibres of the model and in the
  group over `F`. Its nontrivial weights on the Lie algebras of all fibres are the same, namely `T.weights`.
* `isRegularCocharacter_iff`: `ψ` is regular if and only if no weight pairs to zero with `ψ`.
* `IsRegularCocharacter.exists_eq_pointsHom_mul_integralPoints`: `Z(ψ)(F) = Y(ϖ) · (Z(ψ)(F) ∩ 𝒢(𝒪[F]))` for every
  regular `ψ`.
* `levi_generic_le`, `parabolic_generic_le`, `unipotent_generic_le`, `unipotent_generic_le_parabolic_generic`: the
  inclusions between the subgroups of two cocharacters.
* `exists_forall_pairing_pow_mul`: for large `a` the signs of the pairings with `λ ^ a * ψ` are those of `λ`, and those
  of `ψ` for the weights that pair to zero with `λ`.
* `mem_parabolic_generic_pow_mul_iff`, `mem_unipotent_generic_pow_mul_iff`: inside `Z(λ)(F)` the cocharacters
  `λ ^ a * ψ` and `ψ` have the same dynamic subgroups.
* `limit_mem_parabolic_generic`, `limit_mem_unipotent_generic`: the limit homomorphism `P(λ)(F) → Z(λ)(F)` preserves
  the dynamic subgroups of all cocharacters of the split torus.
* `exists_forall_unipotent_generic_pow_mul`: `U(λ ^ a * ψ)(F) ⊆ (U(ψ)(F) ∩ Z(λ)(F)) · U(λ)(F)` for large `a`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H} {T : MaximalSplitTorus 𝒢}

/-! ### The split torus in the fibres -/

namespace MaximalSplitTorus

variable (T)

/-- The restriction of functions from the fibre of the model over an algebra `k` over `𝒪[F]` to the split torus. -/
noncomputable def fiberMap (k : Type) [CommRing k] [Algebra 𝒪[F] k] :
    k ⊗[𝒪[F]] 𝒢.coord →ₐc[k] MonoidAlgebra k T.CharacterGroup :=
  T.coordinateMap.monoidAlgebraBaseChange k

/-- The cocharacter of the fibre given by a cocharacter `ψ` of the split torus is the base change of the cocharacter of
the model given by `ψ`. -/
theorem cocharacter_fiberMap (k : Type) [CommRing k] [Algebra 𝒪[F] k] (ψ : T.CocharacterGroup) :
    (T.fiberMap k).cocharacter ψ = (T.cocharacter ψ).baseChangeCocharacter k :=
  cocharacter_monoidAlgebraBaseChange _ _ _

/-- The restriction of functions from the group over `F` to the split torus. -/
noncomputable def genericMap : H →ₐc[F] MonoidAlgebra F T.CharacterGroup :=
  (T.fiberMap F).comp (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)

/-- The cocharacters of the split torus as a subgroup of the group over `F`. -/
theorem cocharacter_genericMap (ψ : T.CocharacterGroup) : T.genericMap.cocharacter ψ = T.generic ψ := by
  rw [genericMap, ← BialgHom.cocharacter_comp, cocharacter_fiberMap, generic, genericCocharacter]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The split torus has the same nontrivial weights on the Lie algebra of every fibre, since its weight spaces on the
Lie algebra of the model are free over `𝒪[F]`. -/
theorem nontrivialAdjointWeights_fiberMap (k : Type) [Field k] [Algebra 𝒪[F] k] :
    Derivation.nontrivialAdjointWeights (T.fiberMap k) = T.weights := by
  have hπ (h : 𝒢.coord) : T.fiberMap k (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom T.CharacterGroup (Algebra.ofId 𝒪[F] k) (T.coordinateMap h) := by
    rw [fiberMap, BialgHom.monoidAlgebraBaseChange_tmul, one_smul]
  ext χ
  have h := Derivation.finrank_adjointWeightSpace_baseChange T.coordinateMap (T.fiberMap k) hπ χ
  rw [Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights, ne_eq, ne_eq, ne_eq,
    ← Submodule.finrank_eq_zero (R := k), h, Submodule.finrank_eq_zero]

/-- The nontrivial weights of the split torus on the Lie algebra of the group over `F`. -/
theorem nontrivialAdjointWeights_genericMap : Derivation.nontrivialAdjointWeights T.genericMap = T.weights := by
  have h := FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso 𝒢.genericFiberIso.symm
  rw [Iso.symm_hom] at h
  rw [← T.nontrivialAdjointWeights_fiberMap F, genericMap, ← h]
  exact Derivation.nontrivialAdjointWeights_comp_bialgEquiv _ _

end MaximalSplitTorus

/-! ### The pairings with the weights -/

/-- For large `a` the pairing of a weight with `λ ^ a * ψ` has the sign of its pairing with `λ`, or, if this is zero, of
its pairing with `ψ`. -/
theorem exists_forall_pairing_pow_mul (lam ψ : T.CocharacterGroup) : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ χ ∈ T.weights,
    (0 < DiagonalizableGroup.pairing χ (lam ^ a * ψ) ↔ 0 < DiagonalizableGroup.pairing χ lam ∨
      DiagonalizableGroup.pairing χ lam = 0 ∧ 0 < DiagonalizableGroup.pairing χ ψ) ∧
    (DiagonalizableGroup.pairing χ (lam ^ a * ψ) = 0 ↔
      DiagonalizableGroup.pairing χ lam = 0 ∧ DiagonalizableGroup.pairing χ ψ = 0) :=
  exists_forall_pairing_pow_mul_iff (Derivation.finite_nontrivialAdjointWeights T.coordinateMap) lam ψ

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- No weight pairs to zero with a regular cocharacter `ψ`, because the centralizer `Z(ψ)` is commutative on the
geometric fibres. -/
private theorem pairing_ne_zero_of_isRegularCocharacter {ψ : T.CocharacterGroup}
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {χ : T.CharacterGroup} (hχ : χ ∈ T.weights) :
    DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  let k := AlgebraicClosure F
  have hc := (hψ k).torus.isCocomm
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal, ← T.cocharacter_fiberMap] at hc
  exact pairing_ne_zero_of_isCocomm_quotient_leviDefiningHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord) (T.fiberMap k)
    ((T.nontrivialAdjointWeights_fiberMap k).symm ▸ hχ)

/-- **A cocharacter of the split torus is regular if and only if it pairs to zero with no weight.** -/
theorem isRegularCocharacter_iff (h𝒢 : 𝒢.IsReductive) {ψ : T.CocharacterGroup} :
    IsRegularCocharacter 𝒢 (T.cocharacter ψ) ↔ ∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ ψ ≠ 0 := by
  refine ⟨fun hψ χ ↦ pairing_ne_zero_of_isRegularCocharacter hψ, fun h k _ _ _ ↦ ?_⟩
  -- on every geometric fibre `ψ` has the same centralizer as some regular cocharacter
  obtain ⟨ψ₁, hψ₁⟩ := T.exists_isRegularCocharacter
  have hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord) :=
    ((reductiveCommHopfAlgPropertyOver_iff _ _).mp h𝒢.reductiveCommHopfAlgPropertyOver).2 k
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  have hle {ψ ψ' : T.CocharacterGroup} (h : ∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ ψ ≠ 0) :=
    (leviDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord)
      (T.fiberMap k) (ψ := ψ) (ψ' := ψ')).mpr fun χ hχ h₀ ↦
        absurd h₀ (h χ (T.nontrivialAdjointWeights_fiberMap k ▸ hχ))
  have h₁ := hψ₁ k
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal, ← T.cocharacter_fiberMap] at h₁ ⊢
  rwa [le_antisymm (hle fun χ ↦ pairing_ne_zero_of_isRegularCocharacter hψ₁) (hle h)]

/-! ### Inclusions between the subgroups of two cocharacters -/

variable {ψ ψ' : T.CocharacterGroup}

/-- `Z(ψ)(F) ⊆ Z(ψ')(F)` if every weight that pairs to zero with `ψ` pairs to zero with `ψ'`. -/
theorem levi_generic_le (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, DiagonalizableGroup.pairing χ ψ = 0 → DiagonalizableGroup.pairing χ ψ' = 0) :
    Cocharacter.levi F (T.generic ψ) ≤ Cocharacter.levi F (T.generic ψ') := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap]
  have h₁ := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
    ((leviDefiningHopfIdeal_cocharacter_le_iff T.genericMap).mpr (T.nontrivialAdjointWeights_genericMap ▸ h))
    (CommAlgCat.of F F)
  rwa [Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal,
    Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal] at h₁

/-- `P(ψ)(F) ⊆ P(ψ')(F)` if every weight with a nonnegative pairing with `ψ` has a nonnegative pairing with `ψ'`. -/
theorem parabolic_generic_le (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, 0 ≤ DiagonalizableGroup.pairing χ ψ → 0 ≤ DiagonalizableGroup.pairing χ ψ') :
    Cocharacter.parabolic F (T.generic ψ) ≤ Cocharacter.parabolic F (T.generic ψ') := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
    ((T.genericMap.parabolicDefiningHopfIdeal_cocharacter_le_iff _ _).mpr
      (T.nontrivialAdjointWeights_genericMap ▸ h)) _

/-- `U(ψ)(F) ⊆ P(ψ')(F)` if every weight with a positive pairing with `ψ` has a nonnegative pairing with `ψ'`. -/
theorem unipotent_generic_le_parabolic_generic (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, 0 < DiagonalizableGroup.pairing χ ψ → 0 ≤ DiagonalizableGroup.pairing χ ψ') :
    Cocharacter.unipotent F (T.generic ψ) ≤ Cocharacter.parabolic F (T.generic ψ') := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap]
  exact unipotent_cocharacter_le_parabolic_cocharacter T.genericMap (T.nontrivialAdjointWeights_genericMap ▸ h)

/-- `U(ψ)(F) ⊆ U(ψ')(F)` if every weight with a positive pairing with `ψ` has a positive pairing with `ψ'`. -/
theorem unipotent_generic_le (h𝒢 : 𝒢.IsReductive)
    (h : ∀ χ ∈ T.weights, 0 < DiagonalizableGroup.pairing χ ψ → 0 < DiagonalizableGroup.pairing χ ψ') :
    Cocharacter.unipotent F (T.generic ψ) ≤ Cocharacter.unipotent F (T.generic ψ') := by
  have := h𝒢.genericFiber.smooth
  have := h𝒢.genericFiber.geometricallyConnected.connectedSpace
  rw [← T.cocharacter_genericMap, ← T.cocharacter_genericMap]
  exact unipotent_cocharacter_le_unipotent_cocharacter T.genericMap (T.nontrivialAdjointWeights_genericMap ▸ h)

/-- For a regular cocharacter `ψ` of the split torus, every point of `Z(ψ)` over `F` is the product of the value of a
cocharacter of the split torus at a given uniformizer and of an integral point. -/
theorem IsRegularCocharacter.exists_eq_pointsHom_mul_integralPoints (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ)
    {t : WithConv (H →ₐ[F] F)} (ht : t ∈ Cocharacter.levi F (T.generic ψ)) :
    ∃ y : T.CocharacterGroup, ∃ t₀ ∈ 𝒢.integralPoints, t = Cocharacter.pointsHom F (T.generic y) u * t₀ := by
  obtain ⟨ψ₁, hψ₁, h⟩ := T.exists_regular
  refine h ϖ hϖ u hu t (levi_generic_le h𝒢 (fun χ hχ h₀ ↦ ?_) ht)
  exact absurd h₀ ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-! ### The centralizer of a cocharacter -/

/-- For a point of `Z(λ)(F)` conjugation with the values of `λ ^ a * ψ` is conjugation with the values of `ψ`. -/
private theorem conjugate_generic_pow_mul {lam : T.CocharacterGroup} (a : ℕ) {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.levi F (T.generic lam)) :
    Cocharacter.conjugate F (T.generic (lam ^ a * ψ)) g = Cocharacter.conjugate F (T.generic ψ) g := by
  have h : Commute (Cocharacter.genericPoint F (T.generic lam)) (Cocharacter.constPoint F g) := by
    have h' := Cocharacter.mem_levi_iff.mp hg
    rw [Cocharacter.conjugate_apply] at h'
    exact mul_inv_eq_iff_eq_mul.mp h'
  have h' := (h.pow_left a).eq
  rw [Cocharacter.genericPoint_eq_pointsHom] at h'
  rw [mul_comm, Cocharacter.conjugate_apply, Cocharacter.conjugate_apply, Cocharacter.genericPoint_eq_pointsHom,
    Cocharacter.genericPoint_eq_pointsHom, MaximalSplitTorus.pointsHom_generic_mul,
    MaximalSplitTorus.pointsHom_generic_pow, mul_assoc (Cocharacter.pointsHom _ (T.generic ψ) _), h']
  group

/-- For a point of `Z(λ)(F)` it is the same to lie in `P(λ ^ a * ψ)` and to lie in `P(ψ)`. -/
theorem mem_parabolic_generic_pow_mul_iff {lam : T.CocharacterGroup} (a : ℕ) {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.levi F (T.generic lam)) :
    g ∈ Cocharacter.parabolic F (T.generic (lam ^ a * ψ)) ↔ g ∈ Cocharacter.parabolic F (T.generic ψ) := by
  rw [Cocharacter.mem_parabolic_iff, Cocharacter.mem_parabolic_iff, conjugate_generic_pow_mul a hg]

/-- For a point of `Z(λ)(F)` it is the same to lie in `U(λ ^ a * ψ)` and to lie in `U(ψ)`. -/
theorem mem_unipotent_generic_pow_mul_iff {lam : T.CocharacterGroup} (a : ℕ) {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.levi F (T.generic lam)) :
    g ∈ Cocharacter.unipotent F (T.generic (lam ^ a * ψ)) ↔ g ∈ Cocharacter.unipotent F (T.generic ψ) := by
  simp only [Cocharacter.mem_unipotent_iff, Cocharacter.limit_eq_one_iff_coeff_conjugate, exists_prop,
    mem_parabolic_generic_pow_mul_iff a hg, conjugate_generic_pow_mul a hg]

/-- The limit homomorphism `P(λ)(F) → Z(λ)(F)` maps `P(λ)(F) ∩ P(ψ)(F)` to `P(ψ)(F)`. -/
theorem limit_mem_parabolic_generic {lam : T.CocharacterGroup} {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.parabolic F (T.generic lam)) (hg' : g ∈ Cocharacter.parabolic F (T.generic ψ)) :
    Cocharacter.limit F (T.generic lam) ⟨g, hg⟩ ∈ Cocharacter.parabolic F (T.generic ψ) := by
  have h₁ := T.cocharacter_genericMap lam
  have h₂ := T.cocharacter_genericMap ψ
  generalize T.generic lam = l₁ at h₁ hg ⊢
  generalize T.generic ψ = l₂ at h₂ hg' ⊢
  subst h₁ h₂
  exact limit_mem_parabolic_cocharacter T.genericMap hg hg'

/-- The limit homomorphism `P(λ)(F) → Z(λ)(F)` maps `P(λ)(F) ∩ U(ψ)(F)` to `U(ψ)(F)`. -/
theorem limit_mem_unipotent_generic {lam : T.CocharacterGroup} {g : WithConv (H →ₐ[F] F)}
    (hg : g ∈ Cocharacter.parabolic F (T.generic lam)) (hg' : g ∈ Cocharacter.unipotent F (T.generic ψ)) :
    Cocharacter.limit F (T.generic lam) ⟨g, hg⟩ ∈ Cocharacter.unipotent F (T.generic ψ) := by
  have h₁ := T.cocharacter_genericMap lam
  have h₂ := T.cocharacter_genericMap ψ
  generalize T.generic lam = l₁ at h₁ hg ⊢
  generalize T.generic ψ = l₂ at h₂ hg' ⊢
  subst h₁ h₂
  exact limit_mem_unipotent_cocharacter T.genericMap hg hg'

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- For large `a` every point of `U(λ ^ a * ψ)` over `F` is the product of a point of `U(ψ)` that commutes with `λ`, and
of a point of `U(λ)`. -/
theorem exists_forall_unipotent_generic_pow_mul (h𝒢 : 𝒢.IsReductive) (lam ψ : T.CocharacterGroup) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ u ∈ Cocharacter.unipotent F (T.generic (lam ^ a * ψ)),
      ∃ m ∈ Cocharacter.unipotent F (T.generic ψ) ⊓ Cocharacter.levi F (T.generic lam),
        ∃ u' ∈ Cocharacter.unipotent F (T.generic lam), u = m * u' := by
  obtain ⟨a₀, ha₀⟩ := exists_forall_pairing_pow_mul lam ψ
  refine ⟨a₀, fun a ha u hu ↦ ?_⟩
  have hP : u ∈ Cocharacter.parabolic F (T.generic lam) :=
    unipotent_generic_le_parabolic_generic h𝒢 (fun χ hχ h ↦ ((ha₀ a ha χ hχ).1.mp h).elim le_of_lt fun h ↦ h.1.ge) hu
  refine ⟨Cocharacter.limit F (T.generic lam) ⟨u, hP⟩, ⟨?_, ?_⟩, _, ?_, (mul_inv_cancel_left _ u).symm⟩
  · exact (mem_unipotent_generic_pow_mul_iff a (Cocharacter.limit_mem_levi _)).mp (limit_mem_unipotent_generic hP hu)
  · exact Cocharacter.limit_mem_levi _
  · have h := Cocharacter.conj_mem_unipotent
      (Cocharacter.levi_le_parabolic (inv_mem (Cocharacter.limit_mem_levi (A := F) ⟨u, hP⟩)))
      (Cocharacter.mul_limit_inv_mem_unipotent hP)
    rwa [inv_inv, ← mul_assoc, inv_mul_cancel_right] at h

end Functoriality
