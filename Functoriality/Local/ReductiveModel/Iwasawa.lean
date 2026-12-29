/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ReductiveModel.Basic
import Functoriality.Group.BorelAtPlaces.Lang
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Local.ReductiveModel.IwasawaUnramified
import Functoriality.Local.ReductiveModel.Weights
import Mathlib.Tactic.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth

/-!
# The Iwasawa decomposition for a reductive model

Let `𝒢` be a reductive model over the valuation ring `𝒪[F]` of a local field, let `K = 𝒢(𝒪[F])`, and let `ψ` be a
regular cocharacter of `𝒢`. Then `P(ψ)` is a Borel subgroup over `F`, the product of the torus `Z(ψ)` and of `U(ψ)`.

* `IsRegularCocharacter.exists_eq_integralPoints_mul_parabolic`: `G(F) = K · P(ψ)(F)`.

Let moreover `ψ` be a cocharacter of the split torus of some `T : MaximalSplitTorus 𝒢`, let `Y` be the group of the
cocharacters of this torus, and let `ϖ` be a uniformizer. Every regular cocharacter is of this form by
`IsRegularCocharacter.exists_maximalSplitTorus`.

* `IsRegularCocharacter.exists_eq_unipotent_mul_pointsHom_mul_integralPoints`: `G(F) = U(ψ)(F) · Y(ϖ) · K`.
* `IsRegularCocharacter.exists_eq_integralPoints_mul_levi_mul_unipotent`: the decomposition for the centralizer
  `M = Z(λ)(F)` of any `λ ∈ Y`, in the form `M = (K ∩ M) · Z(ψ)(F) · (U(ψ)(F) ∩ M)`. The theorem
  `IsRegularCocharacter.exists_eq_mul_mul_subgroupOf` states the same for subgroups of the group `M`.

## The proof

Let `Breve F` be the completion of the maximal unramified extension of `F`, let `R = 𝒪[Breve F]` be its valuation
ring and `φ` its Frobenius automorphism. The file `Functoriality.Local.ReductiveModel.IwasawaUnramified` proves that
`𝒢(Breve F) = 𝒢(R) · P(ψ)(Breve F)`, with the help of a faithful minor for `ψ`. Let `g = k * p` be this decomposition
for an element `g ∈ G(F)`. Then `k⁻¹ * φ k = p * (φ p)⁻¹` lies in `P(ψ)(R)`. The group `P(ψ)` over `𝒪[F]` is smooth and
has a connected special fibre, so by Lang's theorem this element is `q⁻¹ * φ q` with `q ∈ P(ψ)(R)`. Hence `φ` fixes
`k * q⁻¹`, which is therefore an element of `𝒢(𝒪[F])`, and `g` is the product of `k * q⁻¹` and of `q * p`.

For a cocharacter `λ` one applies the first statement to `λ ^ a * ψ` for a large `a`, and takes the limits along `λ`.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv

namespace Functoriality

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} {𝒢 : IntegralModel.SmoothModel 𝒪[F] F H}

/-- A homomorphism of groups is compatible with the map `q ↦ q⁻¹ * σ q`, for an endomorphism `σ` of the value ring. -/
private theorem inv_mapDomain_mul_mapValue {O C A R : Type} [CommRing O] [CommRing C] [HopfAlgebra O C] [CommRing A]
    [HopfAlgebra O A] [CommRing R] [Algebra O R] (π : C →ₐc[O] A) (σ : R →ₐ[O] R) (q : WithConv (A →ₐ[O] R)) :
    (BialgHom.mapDomain π q)⁻¹ * AlgHom.mapValue σ (BialgHom.mapDomain π q) =
      BialgHom.mapDomain π (q⁻¹ * AlgHom.mapValue σ q) := by
  rw [map_mul, map_inv, BialgHom.mapDomain_mapValue_apply]

open MaxUnramifiedCompletion in
/-- **Lang's theorem for `P(l)`.** For a cocharacter `l` of a reductive model, every point of `P(l)` over the integers
of the completed maximal unramified extension is of the form `q⁻¹ * φ q`, with a point `q` of `P(l)` and the Frobenius
`φ`. -/
private theorem exists_mem_parabolic_inv_mul_mapValue_integerFrobenius_eq (h𝒢 : 𝒢.IsReductive)
    {l : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]} {c : WithConv (𝒢.coord →ₐ[𝒪[F]] 𝒪[Breve F])}
    (hc : c ∈ Cocharacter.parabolic 𝒪[Breve F] l) :
    ∃ q ∈ Cocharacter.parabolic 𝒪[Breve F] l, q⁻¹ * AlgHom.mapValue (integerFrobenius F).toAlgHom q = c := by
  have := 𝒢.smooth
  let I := Cocharacter.parabolicDefiningHopfIdeal l
  -- the points of `P(l)` are the points of its coordinate ring
  have hP (x : WithConv (𝒢.coord →ₐ[𝒪[F]] 𝒪[Breve F])) : x ∈ Cocharacter.parabolic 𝒪[Breve F] l ↔
      x ∈ Set.range (BialgHom.mapDomain (A := 𝒪[Breve F]) (Bialgebra.Quotient.mkBialgHom (R := 𝒪[F]) I.toIdeal)) := by
    rw [TauCeti.HopfIdeal.mem_range_mapDomain_mkBialgHom_iff,
      ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := 𝒪[Breve F]) l]
    exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _
  -- the special fibre of `P(l)` is connected
  have hA : geometricallyConnectedCommHopfAlgProperty 𝓀[F] (CommHopfAlgCat.baseChange (K := 𝓀[F])
      (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of 𝒪[F] 𝒢.coord) I)) := by
    have := h𝒢.isDomain_tensorProduct_coord 𝓀[F]
    refine (geometricallyConnectedCommHopfAlgProperty 𝓀[F]).prop_of_iso (CommHopfAlgCat.quotientBaseChangeIso I) ?_
    rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
    exact (l.baseChangeCocharacter 𝓀[F])
      |>.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  obtain ⟨c, rfl⟩ := (hP c).mp hc
  obtain ⟨q, rfl⟩ := exists_inv_mul_mapValue_integerFrobenius_eq F (𝒢.coord ⧸ I.toIdeal) hA c
  exact ⟨_, (hP _).mpr ⟨q, rfl⟩, inv_mapDomain_mul_mapValue _ _ q⟩

/-- **Descent of the decomposition.** Let `σ` be an endomorphism of `R` over `O` and `τ` one of `L` over `K` such that
the points over `R` fixed by `σ` come from points over `O`, and such that every point `c` of `P(l)` over `R` is of the
form `q⁻¹ * σ q` with a point `q` of `P(l)`. If a point over `K` is over `L` a product of a point over `R` and of a
point of `P(l)`, then it is a product of a point over `O` and of a point of `P(l)` over `K`. -/
private theorem exists_eq_mapValue_mul_of_forall_exists {O C K R L : Type} [CommRing O] [CommRing C] [HopfAlgebra O C]
    [CommRing K] [Algebra O K] [CommRing R] [Algebra O R] [CommRing L] [Algebra O L] {l : C →ₐc[O] LaurentPolynomial O}
    {i : K →ₐ[O] L} {j : R →ₐ[O] L} (hi : Function.Injective i) (hj : Function.Injective j) {σ : R →ₐ[O] R}
    {τ : L →ₐ[O] L} (hτi : τ.comp i = i) (hτj : τ.comp j = j.comp σ)
    (hσ : ∀ k : WithConv (C →ₐ[O] R), AlgHom.mapValue σ k = k → ∃ x, AlgHom.mapValue (Algebra.ofId O R) x = k)
    (hP : ∀ c ∈ Cocharacter.parabolic R l, ∃ q ∈ Cocharacter.parabolic R l, q⁻¹ * AlgHom.mapValue σ q = c)
    {g : WithConv (C →ₐ[O] K)} {k : WithConv (C →ₐ[O] R)} {p : WithConv (C →ₐ[O] L)}
    (hp : p ∈ Cocharacter.parabolic L l) (hg : AlgHom.mapValue i g = AlgHom.mapValue j k * p) :
    ∃ x : WithConv (C →ₐ[O] O), ∃ y ∈ Cocharacter.parabolic K l, g = AlgHom.mapValue (Algebra.ofId O K) x * y := by
  have hi' (x : WithConv (C →ₐ[O] K)) : AlgHom.mapValue τ (AlgHom.mapValue i x) = AlgHom.mapValue i x := by
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hτi]
  have hj' (x : WithConv (C →ₐ[O] R)) :
      AlgHom.mapValue τ (AlgHom.mapValue j x) = AlgHom.mapValue j (AlgHom.mapValue σ x) := by
    rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, hτj, AlgHom.mapValue_comp, MonoidHom.comp_apply]
  have hτp : AlgHom.mapValue τ p ∈ Cocharacter.parabolic L l := Cocharacter.parabolic_le_comap τ hp
  -- `k⁻¹ * σ k = p * (τ p)⁻¹` lies in `P(l)`, so it is `q⁻¹ * σ q`
  have hk : k⁻¹ * AlgHom.mapValue σ k ∈ Cocharacter.parabolic R l := by
    refine (mapValue_mem_parabolic_iff hj).mp ?_
    have h₁ : AlgHom.mapValue j (k⁻¹ * AlgHom.mapValue σ k) = p * (AlgHom.mapValue τ p)⁻¹ := by
      have h₂ := hi' g
      rw [hg, map_mul, hj'] at h₂
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₂, mul_inv_cancel_right]
    rw [h₁]
    exact mul_mem hp ((Cocharacter.parabolic L l).inv_mem hτp)
  obtain ⟨q, hq, hqk⟩ := hP _ hk
  -- so `k * q⁻¹` is fixed by `σ`
  obtain ⟨x, hx⟩ := hσ (k * q⁻¹) (by
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, hqk, mul_inv_cancel_left])
  refine ⟨x, (AlgHom.mapValue (Algebra.ofId O K) x)⁻¹ * g, (mapValue_mem_parabolic_iff hi).mp ?_,
    (mul_inv_cancel_left _ _).symm⟩
  have h₃ : AlgHom.mapValue i (AlgHom.mapValue (Algebra.ofId O K) x) = AlgHom.mapValue j (k * q⁻¹) := by
    rw [← hx, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, ← AlgHom.mapValue_comp]
    exact congrArg (fun r ↦ AlgHom.mapValue r x) (Subsingleton.elim _ _)
  rw [map_mul, map_inv, h₃, hg, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (Cocharacter.parabolic_le_comap j hq) hp

open MaxUnramifiedCompletion in
/-- **Iwasawa decomposition.** For a regular cocharacter `ψ` of a reductive model `𝒢`, every element of `G(F)` is a
product of an element of `𝒢(𝒪[F])` and of an element of the Borel subgroup `P(ψ)`. -/
theorem IsRegularCocharacter.exists_eq_integralPoints_mul_parabolic {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}
    (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 ψ) (g : WithConv (H →ₐ[F] F)) :
    ∃ k ∈ 𝒢.integralPoints, ∃ p ∈ Cocharacter.parabolic F (genericCocharacter 𝒢 ψ), g = k * p := by
  -- the decomposition over the completed maximal unramified extension
  obtain ⟨k, p, hp, hkp⟩ := hψ.exists_eq_mapValue_mul h𝒢
    (AlgHom.mapValue (IsScalarTower.toAlgHom 𝒪[F] F (Breve F)) (genericPointsEquiv 𝒢 F g))
  -- its descent to `F`
  let τ := (MaxUnramifiedCompletion.frobenius F : Breve F →ₐ[F] Breve F).restrictScalars 𝒪[F]
  have hτi : τ.comp (IsScalarTower.toAlgHom 𝒪[F] F (Breve F)) = IsScalarTower.toAlgHom 𝒪[F] F (Breve F) :=
    AlgHom.ext fun x ↦ (MaxUnramifiedCompletion.frobenius F).commutes x
  have hτj : τ.comp (IsScalarTower.toAlgHom 𝒪[F] 𝒪[Breve F] (Breve F)) =
      (IsScalarTower.toAlgHom 𝒪[F] 𝒪[Breve F] (Breve F)).comp (integerFrobenius F).toAlgHom :=
    AlgHom.ext fun x ↦ (coe_integerFrobenius_apply x).symm
  have hσ (k : WithConv (𝒢.coord →ₐ[𝒪[F]] 𝒪[Breve F]))
      (hk : AlgHom.mapValue (integerFrobenius F).toAlgHom k = k) :
      ∃ x, AlgHom.mapValue (Algebra.ofId 𝒪[F] 𝒪[Breve F]) x = k := by
    have h : k ∈ (AlgHom.mapValue (H := 𝒢.coord) (Algebra.ofId 𝒪[F] 𝒪[Breve F])).range := by
      rw [range_mapValue_ofId_integer]
      exact hk
    exact h
  obtain ⟨x, y, hy, hxy⟩ := exists_eq_mapValue_mul_of_forall_exists (algebraMap F (Breve F)).injective
    (IsFractionRing.injective 𝒪[Breve F] (Breve F)) hτi hτj hσ
    (fun c hc ↦ exists_mem_parabolic_inv_mul_mapValue_integerFrobenius_eq h𝒢 hc) hp hkp
  refine ⟨(genericPointsEquiv 𝒢 F).symm (AlgHom.mapValue (Algebra.ofId 𝒪[F] F) x), ?_,
    (genericPointsEquiv 𝒢 F).symm y, ?_, ?_⟩
  · exact (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨x, (MulEquiv.apply_symm_apply _ _).symm⟩
  · refine (genericPointsEquiv_mem_parabolic_iff _).mp ?_
    rwa [MulEquiv.apply_symm_apply]
  · rw [← map_mul, ← hxy, MulEquiv.symm_apply_apply]

variable {T : MaximalSplitTorus 𝒢} {ψ : T.CocharacterGroup}

/-- **Iwasawa decomposition** in the form `G(F) = U(ψ)(F) · Y(ϖ) · 𝒢(𝒪[F])`, for a regular cocharacter `ψ` of the split
torus of a reductive model `𝒢`, the group `Y` of all cocharacters of this torus and a uniformizer `ϖ`. -/
theorem IsRegularCocharacter.exists_eq_unipotent_mul_pointsHom_mul_integralPoints (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {u : Fˣ} (hu : (u : F) = ϖ)
    (g : WithConv (H →ₐ[F] F)) :
    ∃ n ∈ Cocharacter.unipotent F (T.generic ψ), ∃ y : T.CocharacterGroup, ∃ k ∈ 𝒢.integralPoints,
      g = n * Cocharacter.pointsHom F (T.generic y) u * k := by
  obtain ⟨k, hk, p, hp, h⟩ := hψ.exists_eq_integralPoints_mul_parabolic h𝒢 g⁻¹
  have hp' := (Cocharacter.parabolic F (T.generic ψ)).inv_mem hp
  obtain ⟨y, t₀, ht₀, hy⟩ := hψ.exists_eq_pointsHom_mul_integralPoints h𝒢 hϖ hu
    (Cocharacter.limit_mem_levi (A := F) ⟨p⁻¹, hp'⟩)
  refine ⟨_, Cocharacter.mul_limit_inv_mem_unipotent hp', y, t₀ * k⁻¹, mul_mem ht₀ (inv_mem hk), ?_⟩
  rw [mul_assoc, ← mul_assoc _ t₀, ← hy, ← mul_assoc, inv_mul_cancel_right, ← mul_inv_rev, ← h, inv_inv]

/-- **Iwasawa decomposition for the centralizer of a cocharacter.** Let `ψ` be a regular cocharacter of the split torus
of a reductive model `𝒢`, and `λ` any cocharacter of it. Every element of `Z(λ)(F)` is a product `k * t * u` with an
integral point `k` of `Z(λ)`, an element `t` of the torus `Z(ψ)(F)` and an element `u` of `U(ψ)(F)` in `Z(λ)(F)`. -/
theorem IsRegularCocharacter.exists_eq_integralPoints_mul_levi_mul_unipotent (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) {lam : T.CocharacterGroup} {m : WithConv (H →ₐ[F] F)}
    (hm : m ∈ Cocharacter.levi F (T.generic lam)) :
    ∃ k ∈ 𝒢.integralPoints ⊓ Cocharacter.levi F (T.generic lam), ∃ t ∈ Cocharacter.levi F (T.generic ψ),
      ∃ u ∈ Cocharacter.unipotent F (T.generic ψ) ⊓ Cocharacter.levi F (T.generic lam), m = k * t * u := by
  -- a regular cocharacter `λ ^ a * ψ` such that `P(λ ^ a * ψ) ⊆ P(λ)`
  obtain ⟨a₀, ha₀⟩ := exists_forall_pairing_pow_mul lam ψ
  have hreg : IsRegularCocharacter 𝒢 (T.cocharacter (lam ^ a₀ * ψ)) := (isRegularCocharacter_iff h𝒢).mpr fun χ hχ h ↦
    (isRegularCocharacter_iff h𝒢).mp hψ χ hχ ((ha₀ a₀ le_rfl χ hχ).2.mp h).2
  have hle : Cocharacter.parabolic F (T.generic (lam ^ a₀ * ψ)) ≤ Cocharacter.parabolic F (T.generic lam) :=
    parabolic_generic_le h𝒢 fun χ hχ h ↦ by
      have := ha₀ a₀ le_rfl χ hχ
      rcases h.lt_or_eq with h | h
      · exact (this.1.mp h).elim le_of_lt fun h ↦ h.1.ge
      · exact (this.2.mp h.symm).1.ge
  have hZ : Cocharacter.levi F (T.generic ψ) ≤ Cocharacter.levi F (T.generic lam) :=
    levi_generic_le h𝒢 fun χ hχ h ↦ absurd h ((isRegularCocharacter_iff h𝒢).mp hψ χ hχ)
  obtain ⟨k, hk, p, hp, rfl⟩ := hreg.exists_eq_integralPoints_mul_parabolic h𝒢 m
  have hkP : k ∈ Cocharacter.parabolic F (T.generic lam) :=
    (Subgroup.mul_mem_cancel_right _ (hle hp)).mp (Cocharacter.levi_le_parabolic hm)
  -- the limits of both factors along `λ`
  have hlim : k * p =
      Cocharacter.limit F (T.generic lam) ⟨k, hkP⟩ * Cocharacter.limit F (T.generic lam) ⟨p, hle hp⟩ := by
    rw [← map_mul]
    exact (Cocharacter.limit_of_mem_levi hm).symm
  set q := Cocharacter.limit F (T.generic lam) ⟨p, hle hp⟩ with hq
  have hqM : q ∈ Cocharacter.levi F (T.generic lam) := Cocharacter.limit_mem_levi _
  have hqP : q ∈ Cocharacter.parabolic F (T.generic ψ) :=
    (mem_parabolic_generic_pow_mul_iff a₀ hqM).mp (limit_mem_parabolic_generic (hle hp) hp)
  have ht := Cocharacter.limit_mem_levi (A := F) ⟨q, hqP⟩
  refine ⟨_, ⟨limit_mem_integralPoints hk hkP, Cocharacter.limit_mem_levi _⟩,
    Cocharacter.limit F (T.generic ψ) ⟨q, hqP⟩, ht, (Cocharacter.limit F (T.generic ψ) ⟨q, hqP⟩)⁻¹ * q, ⟨?_, ?_⟩, ?_⟩
  · have h := Cocharacter.conj_mem_unipotent
      (Cocharacter.levi_le_parabolic ((Cocharacter.levi F (T.generic ψ)).inv_mem ht))
      (Cocharacter.mul_limit_inv_mem_unipotent hqP)
    rwa [inv_inv, ← mul_assoc, inv_mul_cancel_right] at h
  · exact mul_mem ((Cocharacter.levi F (T.generic lam)).inv_mem (hZ ht)) hqM
  · rw [hlim, mul_assoc, mul_inv_cancel_left]

/-- The Iwasawa decomposition of `M = Z(λ)(F)` as a statement about subgroups of the group `M`. -/
theorem IsRegularCocharacter.exists_eq_mul_mul_subgroupOf (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (lam : T.CocharacterGroup)
    (m : Cocharacter.levi F (T.generic lam)) :
    ∃ k ∈ 𝒢.integralPoints.subgroupOf (Cocharacter.levi F (T.generic lam)),
      ∃ t : (Cocharacter.levi F (T.generic ψ)).subgroupOf (Cocharacter.levi F (T.generic lam)),
        ∃ u ∈ (Cocharacter.unipotent F (T.generic ψ)).subgroupOf (Cocharacter.levi F (T.generic lam)),
          m = k * t * u := by
  obtain ⟨k, ⟨hk, hkM⟩, t, ht, u, ⟨hu, huM⟩, h⟩ := hψ.exists_eq_integralPoints_mul_levi_mul_unipotent h𝒢 m.2
  have htM : t ∈ Cocharacter.levi F (T.generic lam) := by
    rw [show t = k⁻¹ * m * u⁻¹ by rw [h]; group]
    exact mul_mem (mul_mem (inv_mem hkM) m.2) (inv_mem huM)
  exact ⟨⟨k, hkM⟩, hk, ⟨⟨t, htM⟩, ht⟩, ⟨u, huM⟩, hu, Subtype.ext h⟩

end Functoriality
