/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.SemidirectGroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Stable

/-!
# Parameters with values in a closed subgroup

Let `D` be an affine group of finite type over a field `K`, with an action `ρ` of a finite group `Δ`. As in
`Functoriality.Lemmas.SubgroupPoints`, a closed subgroup of `D` is given by its Hopf ideal `I`. This file is about the
closed subgroups that `Δ` maps to themselves (`I.IsStable ρ`), for example the Levi subgroups of `D` that occur in the
decomposition of parameters (Theorem 3.4 of the paper), and about the parameters with values in them.

* `stableAction hI`: the action of `Δ` on such a closed subgroup `I`.
* `fixedCenterPoints ρ I`: the group of the points of the centre of `I` that `Δ` fixes.
* `connectedFixedCenter ρ I`: the identity component of the Zariski closure of this group. For a Levi subgroup `L` of
  `D` this is the torus `(Z(L)^Δ)°`.
* `LParameter.codRestrict`: a parameter for `D` with values in `I(K)`, regarded as a parameter for the group `I` with
  the action `stableAction hI`. So all notions for parameters apply to it, for example irreducibility.
* `LParameter.IsIrreducibleIn φ I`: the group `Δ` maps `I` to itself, the parameter `φ` for `D` has values in `I(K)`,
  and it is irreducible as a parameter for the group `I`. In short, `φ` is irreducible in `I ⋊ Δ`. For `I = ⊥`, the
  whole group `D`, this is the irreducibility of `φ` (`LParameter.isIrreducibleIn_bot_iff`). If `φ` comes from a
  parameter `ψ` for the group `I`, then it is the irreducibility of `ψ` (`LParameter.isIrreducibleIn_mapDomain_iff`).

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### Closed subgroups that `Δ` maps to themselves -/

section Stable

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] {ρ : Q →* Aut H.obj}
  {I : HopfIdeal K H}

/-- The **action of `Δ` on a stable closed subgroup** `I` of `D`, as an action on its coordinate ring. -/
noncomputable def stableAction (hI : I.IsStable ρ) : Q →* Aut (FiniteTypeCommHopfAlgCat.quotient H I).obj where
  toFun q := .of (quotientIsoOfComapEq (ρ q).asIso I (HopfIdeal.isStable_iff_comapOfSurjective_eq.1 hI q))
  map_one' := Aut.ext <| Iso.ext <| CommHopfAlgCat.mkQuotient_hom_ext <| by
    rw [mkQuotient_comp_quotientIsoOfComapEq_hom]
    simp
  map_mul' q q' := Aut.ext <| Iso.ext <| CommHopfAlgCat.mkQuotient_hom_ext <| by
    rw [mkQuotient_comp_quotientIsoOfComapEq_hom]
    simp

/-- The inclusion of a stable closed subgroup commutes with the actions of `Δ`. -/
theorem asIso_hom_comp_mkQuotient (hI : I.IsStable ρ) (q : Q) :
    (ρ q).asIso.hom ≫ CommHopfAlgCat.mkQuotient H.obj I =
      CommHopfAlgCat.mkQuotient H.obj I ≫ (stableAction hI q).asIso.hom :=
  (mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _).symm

variable (ρ) in
/-- The elements of the centre of the group `I(K)` that `Δ` fixes. -/
def fixedCenterPoints (I : HopfIdeal K H) : Subgroup (WithConv (H →ₐ[K] K)) where
  carrier := {g | g ∈ subgroupPoints I ∧ (∀ x ∈ subgroupPoints I, x * g = g * x) ∧ ∀ q, pointsAction ρ K q g = g}
  one_mem' := ⟨one_mem _, fun x _ ↦ by simp, fun q ↦ map_one _⟩
  mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, fun x hx ↦ by
    rw [← mul_assoc, ha.2.1 x hx, mul_assoc, hb.2.1 x hx, mul_assoc], fun q ↦ by rw [map_mul, ha.2.2, hb.2.2]⟩
  inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, fun x hx ↦ ((show Commute x a from ha.2.1 x hx).inv_right).eq, fun q ↦ by
    rw [map_inv, ha.2.2]⟩

/-- An element of `D(K)` is a point of the centre of `I` that `Δ` fixes. -/
theorem mem_fixedCenterPoints_iff {g : WithConv (H →ₐ[K] K)} : g ∈ fixedCenterPoints ρ I ↔
    g ∈ subgroupPoints I ∧ (∀ x ∈ subgroupPoints I, x * g = g * x) ∧ ∀ q, pointsAction ρ K q g = g :=
  .rfl

variable (ρ) in
/-- The **connected fixed centre** of a closed subgroup `I` of `D`: the identity component of the Zariski closure of the
group of the points of the centre of `I` that `Δ` fixes. For a Levi subgroup `L` of `D` this is the torus `(Z(L)^Δ)°`,
and for `I = ⊥` it is `(Z(D)^Δ)°`. -/
noncomputable def connectedFixedCenter (I : HopfIdeal K H) : HopfIdeal K H :=
  (HopfIdeal.vanishingIdeal (fixedCenterPoints ρ I)).identityComponent

end Stable

/-! ### Parameters with values in a closed subgroup -/

namespace LParameter

section CodRestrict

variable {K : Type u} [Field K] [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}
  {I : HopfIdeal K H}

/-- A **parameter with values in a closed subgroup**: let `I` be a closed subgroup of `D` that `Δ` maps to itself, and
let `φ` be a parameter for `D` with values in `I(K)`. This is `φ`, regarded as a parameter for the group `I`. -/
noncomputable def codRestrict (φ : LParameter ρ η K) (I : HopfIdeal K H) (hI : I.IsStable ρ)
    (hφ : ∀ γ, φ γ ∈ subgroupPoints I) : LParameter (stableAction hI) η K where
  toCrossedCocycle :=
    ⟨fun γ ↦ liftQuotientPoint H.obj I (.of K K) (φ γ) (mem_subgroupPoints_iff.1 (hφ γ)), fun γ δ ↦ by
      apply quotientPointsHom_injective H.obj I (.of K K)
      have h (δ : Γ) := quotientPointsHom_liftQuotientPoint H.obj I (.of K K) (φ δ) (mem_subgroupPoints_iff.1 (hφ δ))
      refine (h _).trans ((φ.apply_mul γ δ).trans ?_)
      rw [map_mul, h, coe_quotientPointsHom]
      refine congrArg _ (.trans ?_ (mapDomain_pointsAction (CommHopfAlgCat.mkQuotient H.obj I)
        (asIso_hom_comp_mkQuotient hI (η γ)) _).symm)
      rw [← coe_quotientPointsHom H.obj I (.of K K), h]⟩
  isCondensedFamily' := isCondensedFamily_iff.2 fun h ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
    exact (funext fun γ ↦ liftQuotientPoint_mk H.obj I (.of K K) (φ γ) (mem_subgroupPoints_iff.1 (hφ γ)) a) ▸
      isCondensedFamily_iff.1 φ.isCondensedFamily a

omit [Finite Q] in
/-- The parameter `codRestrict φ I hI hφ` for `I` has the values of `φ`. -/
theorem mapDomain_codRestrict_apply (φ : LParameter ρ η K) (I : HopfIdeal K H) (hI : I.IsStable ρ)
    (hφ : ∀ γ, φ γ ∈ subgroupPoints I) (γ : Γ) :
    BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom (codRestrict φ I hI hφ γ) = φ γ := by
  rw [← coe_quotientPointsHom H.obj I (.of K K), codRestrict, LParameter.mk_apply]
  exact quotientPointsHom_liftQuotientPoint H.obj I (.of K K) (φ γ) (mem_subgroupPoints_iff.1 (hφ γ))

omit [Finite Q] in
/-- The composition of `codRestrict φ I hI hφ` with the inclusion of `I` in `D` is `φ`. -/
theorem mapDomain_codRestrict (φ : LParameter ρ η K) (I : HopfIdeal K H) (hI : I.IsStable ρ)
    (hφ : ∀ γ, φ γ ∈ subgroupPoints I) :
    mapDomain (CommHopfAlgCat.mkQuotient H.obj I) (asIso_hom_comp_mkQuotient hI) (codRestrict φ I hI hφ) = φ :=
  LParameter.ext fun γ ↦ by rw [mapDomain_apply, mapDomain_codRestrict_apply]

omit [Finite Q] in
/-- Parameters for the closed subgroup `I` are equal if they have the same values in `D(K)`. -/
theorem ext_mapDomain_mkQuotient {hI : I.IsStable ρ} {φ φ' : LParameter (stableAction hI) η K}
    (h : ∀ γ, BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom (φ γ) =
      BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H.obj I).hom (φ' γ)) : φ = φ' :=
  LParameter.ext fun γ ↦ quotientPointsHom_injective H.obj I (.of K K) <| by
    rw [coe_quotientPointsHom]
    exact h γ

omit [Finite Q] in
/-- The restriction of `codRestrict φ I hI hφ` along a homomorphism `f : Γ' → Γ`. -/
theorem codRestrict_comap {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ'] (f : Γ' →ₜ* Γ) (φ : LParameter ρ η K)
    (hI : I.IsStable ρ) (hφ : ∀ γ, φ γ ∈ subgroupPoints I) (hφ' : ∀ γ, φ.comap f γ ∈ subgroupPoints I) :
    codRestrict (φ.comap f) I hI hφ' = (codRestrict φ I hI hφ).comap f :=
  ext_mapDomain_mkQuotient fun γ ↦ by
    rw [mapDomain_codRestrict_apply, LParameter.comap_apply, LParameter.comap_apply, mapDomain_codRestrict_apply]

/-- If a parameter `φ` has values in `I(K)`, then the intersection of the Zariski closure of its image with `D` is
contained in `I`. -/
theorem le_inlPreimage_zariskiClosure {φ : LParameter ρ η K} (hφ : ∀ γ, φ γ ∈ subgroupPoints I) :
    I ≤ inlPreimage (zariskiClosure φ) := fun c hc ↦ by
  -- the function `(d, q) ↦ c(d)` on `D ⋊ Δ` vanishes on the image of `φ`, and its restriction to `D` is `c`
  let c' := (ConstantGroup.semidirectProductAlgEquiv ρ).symm fun _ ↦ c
  have h (q : Q) : ConstantGroup.semidirectProductAlgEquiv ρ c' q = c :=
    congrFun (AlgEquiv.apply_symm_apply _ _) q
  have h₁ : c' ∈ zariskiClosure φ := mem_zariskiClosure_iff.2 fun γ ↦ by
    rw [ConstantGroup.ofConv_semidirectPoint_apply, h]
    exact mem_subgroupPoints_iff.1 (hφ γ) c hc
  have h₂ := HopfIdeal.mem_map_of_mem (action ρ).coordinateInl.hom h₁
  rwa [ConstantGroup.coordinateInl_apply, h] at h₂

omit [Finite Q] in
/-- Let `f : Γ' → Γ` have a dense image. If the restriction of a parameter `φ` of `Γ` along `f` has values in `I(K)`,
then so does `φ`. -/
theorem mem_subgroupPoints_of_denseRange [IsTopologicalRing K] [T1Space K] [WeaklyLocallyCompactSpace Γ] {Γ' : Type*}
    [Group Γ'] [TopologicalSpace Γ'] {f : Γ' →ₜ* Γ} (hf : DenseRange f) {φ : LParameter ρ η K}
    (h : ∀ γ, φ.comap f γ ∈ subgroupPoints I) (γ : Γ) : φ γ ∈ subgroupPoints I :=
  mem_subgroupPoints_iff.2 fun c hc ↦ isClosed_property hf
    (isClosed_singleton.preimage ((PointTopology.continuous_eval_ofConv c).comp (continuous φ)))
    (fun γ ↦ by simpa using mem_subgroupPoints_iff.1 (h γ) c hc) γ

omit [Finite Q] in
/-- Let `D' → D` be a homomorphism that commutes with `Δ` and is injective on points, for example the inclusion of a
stable closed subgroup. The points of `D'` that centralize the image of a parameter `ψ` for `D'` are those whose images
in `D` centralize the image of `ψ` in `D`. -/
theorem comap_stabilizer_mapDomain [IsTopologicalRing K] [DiscreteTopology Q] {H' : _root_.CommHopfAlgCat.{u} K}
    {ρ' : Q →* Aut H'} {f : H.obj ⟶ H'} (hf : ∀ q, (ρ q).asIso.hom ≫ f = f ≫ (ρ' q).asIso.hom)
    (hf' : Function.Injective (BialgHom.mapDomain (A := K) f.hom)) (ψ : LParameter ρ' η K) :
    (MulAction.stabilizer (WithConv (H →ₐ[K] K)) (mapDomain f hf ψ)).comap (BialgHom.mapDomain f.hom) =
      MulAction.stabilizer (WithConv (H' →ₐ[K] K)) ψ := by
  ext t
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← mapDomain_smul]
  refine ⟨fun h ↦ LParameter.ext fun γ ↦ hf' ?_, fun h ↦ by rw [h]⟩
  rw [← mapDomain_apply f hf, h, mapDomain_apply]

/-- A parameter `φ` for `D` is **irreducible in `I ⋊ Δ`**, for a closed subgroup `I` of `D`, if `Δ` maps `I` to itself,
`φ` has values in `I(K)`, and `φ` is irreducible as a parameter for the group `I`: no proper subgroup `P_λ` of
`I(K) ⋊ Δ` contains the image, for the cocharacters `λ` of `I`. -/
structure IsIrreducibleIn (φ : LParameter ρ η K) (I : HopfIdeal K H) : Prop where
  /-- The group `Δ` maps `I` to itself. -/
  isStable : I.IsStable ρ
  /-- The parameter has values in `I(K)`. -/
  apply_mem (γ : Γ) : φ γ ∈ subgroupPoints I
  /-- The parameter is irreducible as a parameter for the group `I`. -/
  isIrreducible : IsIrreducible (codRestrict φ I isStable apply_mem)

/-- A parameter is irreducible in `D ⋊ Δ`, in the sense of `IsIrreducibleIn`, if and only if it is irreducible. -/
theorem isIrreducibleIn_bot_iff {φ : LParameter ρ η K} : IsIrreducibleIn φ ⊥ ↔ IsIrreducible φ := by
  have hI : (⊥ : HopfIdeal K H).IsStable ρ := HopfIdeal.isStable_iff.2 fun q x hx ↦ by
    rw [HopfIdeal.mem_bot] at hx ⊢
    rw [hx, map_zero]
  have hφ (γ : Γ) : φ γ ∈ subgroupPoints (⊥ : HopfIdeal K H) := by simp
  -- the inclusion of the closed subgroup `D` in `D` is an isomorphism
  have h := isIrreducible_mapDomain_iff (φ := codRestrict φ ⊥ hI hφ) (CommHopfAlgCat.quotientBotIso H.obj).symm
    (by simpa using asIso_hom_comp_mkQuotient hI)
  have h' : IsIrreducible (codRestrict φ ⊥ hI hφ) ↔ IsIrreducible φ := by
    rw [← h]
    simp only [Iso.symm_hom, CommHopfAlgCat.quotientBotIso_inv, mapDomain_codRestrict]
  exact ⟨fun h ↦ h'.1 h.isIrreducible, fun h ↦ ⟨hI, hφ, h'.2 h⟩⟩

/-- A parameter `ψ` for the closed subgroup `I` is irreducible if and only if its composition with the inclusion of `I`
in `D`, a parameter for `D`, is irreducible in `I ⋊ Δ`. -/
theorem isIrreducibleIn_mapDomain_iff {hI : I.IsStable ρ} {ψ : LParameter (stableAction hI) η K} :
    IsIrreducibleIn (mapDomain (CommHopfAlgCat.mkQuotient H.obj I) (asIso_hom_comp_mkQuotient hI) ψ) I ↔
      IsIrreducible ψ := by
  have h₁ (γ : Γ) :
      mapDomain (CommHopfAlgCat.mkQuotient H.obj I) (asIso_hom_comp_mkQuotient hI) ψ γ ∈ subgroupPoints I := by
    rw [mapDomain_apply]
    exact ⟨ψ γ, rfl⟩
  have h₂ : codRestrict _ I hI h₁ = ψ := ext_mapDomain_mkQuotient fun γ ↦ by
    rw [mapDomain_codRestrict_apply, mapDomain_apply]
  exact ⟨fun h ↦ h₂ ▸ h.isIrreducible, fun h ↦ ⟨hI, h₁, h₂.symm ▸ h⟩⟩

end CodRestrict

end LParameter

end Functoriality
