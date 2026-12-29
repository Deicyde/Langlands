/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure

/-!
# The monodromy groups of a parameter

Let `φ` be a parameter of a topological group `Γ` with values in `D ⋊ Δ`. Its monodromy group is the Zariski closure `J`
of its image (`LParameter.zariskiClosure φ`), a closed subgroup of the affine group `D ⋊ Δ`. This file defines the
other groups that belong to `φ`, and it proves how they change if `φ` is replaced by a conjugate, or if `D` is replaced
by a closed subgroup that contains the values of `φ`.

* `LParameter.semidirectPointHom φ`: the homomorphism `γ ↦ (φ γ, η γ)` from `Γ` to the group of the points of `D ⋊ Δ`.
* `LParameter.zariskiClosureOn φ P`: the Zariski closure of the image of a subgroup `P` of `Γ`. If `Γ` is the Weil group
  of an open curve, then this is the geometric monodromy group for the subgroup `P` of the elements of degree zero. The
  identity component does not change if `P` is replaced by a subgroup of finite index
  (`LParameter.identityComponent_zariskiClosureOn_eq`).
* `LParameter.connectedMonodromyGroup φ`: the identity component `J°` of `J`, as an affine group.
* `LParameter.connectedCenter φ`: the connected centre `A_φ = Z(J°)°`, as a closed subgroup of `D`. It is the largest
  smooth connected closed subgroup of the centre of `J°` (TauCeti's `HopfIdeal.reducedConnectedCenter`), and for
  reductive `J°` it is the radical of `J°`, a torus. It is defined with the centre of `J°`, not of `J`. That it
  centralizes all of `J` is a theorem for semisimple parameters of Weil groups
  (`LParameter.commute_of_mem_connectedCenter`), and it is false for general `Γ`.
* `LParameter.zariskiClosureOn_smul`, `LParameter.connectedCenter_smul`: for a conjugate `g • φ` these closed subgroups
  are the conjugates by `g`.
* `LParameter.nonempty_connectedMonodromyGroup_smul_iso`, `LParameter.nonempty_connectedMonodromyGroup_codRestrict_iso`:
  the affine group `J°` is the same, up to isomorphism, for the conjugates of `φ` and for `φ` as a parameter for a
  closed subgroup of `D`. So `φ` is semisimple as a parameter for a connected reductive subgroup of `D` if and only if
  it is semisimple as a parameter for `D` (`LParameter.isSemisimple_codRestrict_iff`).

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality.LParameter

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q]
  [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q}

/-! ### The homomorphism to the points of `D ⋊ Δ` -/

/-- The homomorphism `γ ↦ (φ γ, η γ)` from `Γ` to the group of the points of the affine group `D ⋊ Δ` that belongs to a
parameter `φ`. -/
noncomputable def semidirectPointHom (φ : LParameter ρ η K) :
    Γ →* WithConv ((action ρ).coordinateHopfAlgebra →ₐ[K] K) :=
  (semidirectPoint ρ K).comp φ.toCrossedCocycle.toSemidirectHom

/-- The value of `semidirectPointHom φ` at `γ` is the point `(φ γ, η γ)`. -/
theorem semidirectPointHom_apply (φ : LParameter ρ η K) (γ : Γ) :
    semidirectPointHom φ γ = semidirectPoint ρ K ⟨φ γ, η γ⟩ :=
  congrArg (semidirectPoint ρ K)
    (SemidirectProduct.ext (φ.toCrossedCocycle.left_toSemidirectHom γ) (φ.toCrossedCocycle.right_toSemidirectHom γ))

/-- The homomorphism `γ ↦ (φ γ, η γ)` is continuous. -/
theorem continuous_semidirectPointHom [IsTopologicalRing K] [DiscreteTopology Q] [WeaklyLocallyCompactSpace Γ]
    (φ : LParameter ρ η K) : Continuous (semidirectPointHom φ) := by
  refine PointTopology.continuous_withConv_iff.2 fun c ↦ ?_
  have h : Continuous fun p : WithConv (H →ₐ[K] K) × Q ↦
      p.1.ofConv (ConstantGroup.semidirectProductAlgEquiv ρ c p.2) :=
    continuous_prod_of_discrete_right.2 fun q ↦
      PointTopology.continuous_eval_ofConv (ConstantGroup.semidirectProductAlgEquiv ρ c q)
  simp only [semidirectPointHom_apply, ConstantGroup.ofConv_semidirectPoint_apply]
  exact h.comp ((continuous φ).prodMk η.continuous)

/-! ### The Zariski closure of the image of a subgroup -/

/-- The **Zariski closure of the image of a subgroup** `P` of `Γ` under a parameter `φ` of `Γ`, a closed subgroup of
`D ⋊ Δ`. -/
noncomputable def zariskiClosureOn (φ : LParameter ρ η K) (P : Subgroup Γ) : HopfIdeal K (semidirectGroup ρ) :=
  HopfIdeal.vanishingIdeal (P.map (semidirectPointHom φ))

/-- The ideal of `zariskiClosureOn φ P` consists of the functions on `D ⋊ Δ` that vanish at the points `(φ γ, η γ)` for
`γ ∈ P`. -/
theorem mem_zariskiClosureOn_iff {φ : LParameter ρ η K} {P : Subgroup Γ} {c : (action ρ).coordinateHopfAlgebra} :
    c ∈ zariskiClosureOn φ P ↔ ∀ γ ∈ P, (semidirectPointHom φ γ).ofConv c = 0 := by
  rw [zariskiClosureOn, HopfIdeal.mem_vanishingIdeal]
  exact ⟨fun h γ hγ ↦ h ⟨_, γ, hγ, rfl⟩, by rintro h ⟨_, γ, hγ, rfl⟩; exact h γ hγ⟩

/-- The Zariski closure of the image of all of `Γ`. -/
@[simp]
theorem zariskiClosureOn_top (φ : LParameter ρ η K) : zariskiClosureOn φ ⊤ = zariskiClosure φ := by
  ext c
  rw [mem_zariskiClosureOn_iff, mem_zariskiClosure_iff]
  exact forall_congr' fun γ ↦ by rw [forall_prop_of_true (Subgroup.mem_top γ), semidirectPointHom_apply]

/-- The Zariski closure of the image of `φ`, in terms of the homomorphism `γ ↦ (φ γ, η γ)`. -/
theorem zariskiClosure_eq_vanishingIdeal (φ : LParameter ρ η K) :
    zariskiClosure φ = (HopfIdeal.vanishingIdeal (semidirectPointHom φ).range : HopfIdeal K (semidirectGroup ρ)) := by
  rw [← zariskiClosureOn_top, zariskiClosureOn, MonoidHom.range_eq_map]

/-- The Zariski closure of the image of `P` is the Zariski closure of the image of the restriction of `φ` to `P`. -/
theorem zariskiClosure_comap_subtype (φ : LParameter ρ η K) (P : Subgroup Γ) :
    zariskiClosure (φ.comap ⟨P.subtype, continuous_subtypeVal⟩) = zariskiClosureOn φ P := by
  ext c
  rw [mem_zariskiClosureOn_iff, mem_zariskiClosure_iff, Subtype.forall]
  exact forall₂_congr fun γ _ ↦ by rw [semidirectPointHom_apply, LParameter.comap_apply]; rfl

/-- The points `(φ γ, η γ)` with `γ ∈ P` lie in the Zariski closure of the image of `P`. -/
theorem semidirectPointHom_mem_subgroupPoints_zariskiClosureOn (φ : LParameter ρ η K) {P : Subgroup Γ} {γ : Γ}
    (hγ : γ ∈ P) : semidirectPointHom φ γ ∈ subgroupPoints (zariskiClosureOn φ P) :=
  mem_subgroupPoints_iff.2 fun _ hc ↦ mem_zariskiClosureOn_iff.1 hc γ hγ

/-- The points `(φ γ, η γ)` lie in the Zariski closure of the image of `φ`. -/
theorem semidirectPointHom_mem_subgroupPoints_zariskiClosure (φ : LParameter ρ η K) (γ : Γ) :
    semidirectPointHom φ γ ∈ subgroupPoints (zariskiClosure φ) :=
  zariskiClosureOn_top φ ▸ semidirectPointHom_mem_subgroupPoints_zariskiClosureOn φ (Subgroup.mem_top γ)

/-- The Zariski closure of the image of a subgroup is contained in the Zariski closure of the whole image. -/
theorem zariskiClosure_le_zariskiClosureOn (φ : LParameter ρ η K) (P : Subgroup Γ) :
    zariskiClosure φ ≤ zariskiClosureOn φ P := by
  rw [← zariskiClosureOn_top]
  exact HopfIdeal.vanishingIdeal_antitone (Subgroup.map_mono le_top)

/-- Parameters that agree on `P` have the same Zariski closure of the image of `P`. -/
theorem zariskiClosureOn_congr {φ φ' : LParameter ρ η K} {P : Subgroup Γ} (h : ∀ γ ∈ P, φ γ = φ' γ) :
    zariskiClosureOn φ P = zariskiClosureOn φ' P := by
  ext c
  rw [mem_zariskiClosureOn_iff, mem_zariskiClosureOn_iff]
  exact forall₂_congr fun γ hγ ↦ by rw [semidirectPointHom_apply, h γ hγ, semidirectPointHom_apply]

/-- The Zariski closures of the images of `P` and of a subgroup of finite index in `P` have the same identity
component. -/
theorem identityComponent_zariskiClosureOn_eq (φ : LParameter ρ η K) {P P' : Subgroup Γ} (h : P' ≤ P)
    [hP : P'.IsFiniteRelIndex P] :
    (zariskiClosureOn φ P').identityComponent = (zariskiClosureOn φ P).identityComponent :=
  have := hP.map (semidirectPointHom φ)
  HopfIdeal.identityComponent_vanishingIdeal_eq_of_isFiniteRelIndex (Subgroup.map_mono h)

/-- The image of a subgroup of finite index has a Zariski closure with the same identity component. -/
theorem identityComponent_zariskiClosureOn_eq_of_finiteIndex (φ : LParameter ρ η K) (P : Subgroup Γ) [P.FiniteIndex] :
    (zariskiClosureOn φ P).identityComponent = (zariskiClosure φ).identityComponent := by
  have : P.IsFiniteRelIndex ⊤ := Subgroup.isFiniteRelIndex_top_iff.2 ‹_›
  rw [identityComponent_zariskiClosureOn_eq φ (le_top (a := P)), zariskiClosureOn_top]

/-! ### The connected monodromy group and its connected centre -/

/-- The **connected monodromy group** of a parameter `φ`: the identity component `J°` of the Zariski closure `J` of its
image. -/
noncomputable abbrev connectedMonodromyGroup (φ : LParameter ρ η K) : FiniteTypeCommHopfAlgCat.{u, u} K :=
  .quotient (semidirectGroup ρ) (zariskiClosure φ).identityComponent

section ConnectedCenter

variable [PerfectField K]

/-- The **connected centre** `A_φ` of the Zariski closure of the image of a parameter `φ`, as a closed subgroup of `D`:
the identity component of the centre of the identity component `J°` of the Zariski closure `J`. It lies in `D`, because
`J°` does. -/
noncomputable def connectedCenter (φ : LParameter ρ η K) : HopfIdeal K H :=
  inlPreimage (zariskiClosure φ).identityComponent.reducedConnectedCenter

/-- The connected centre `Z(J°)°` lies in `D`. -/
theorem normalFactorIdeal_le_reducedConnectedCenter (φ : LParameter ρ η K) :
    normalFactorIdeal ρ ≤ (zariskiClosure φ).identityComponent.reducedConnectedCenter :=
  (normalFactorIdeal_le_identityComponent _).trans (HopfIdeal.le_reducedConnectedCenter _)

/-- The points of `connectedCenter φ`, a closed subgroup of `D`, are the points of the connected centre `Z(J°)°`, a
closed subgroup of `D ⋊ Δ`. -/
theorem mem_subgroupPoints_connectedCenter_iff {φ : LParameter ρ η K} {s : WithConv (H →ₐ[K] K)} :
    s ∈ subgroupPoints (connectedCenter φ) ↔
      semidirectPoint ρ K (inl s) ∈ subgroupPoints (zariskiClosure φ).identityComponent.reducedConnectedCenter :=
  mem_subgroupPoints_inlPreimage_iff

/-- The points of the connected centre commute with each other. -/
theorem commute_of_mem_subgroupPoints_connectedCenter {φ : LParameter ρ η K} {s t : WithConv (H →ₐ[K] K)}
    (hs : s ∈ subgroupPoints (connectedCenter φ)) (ht : t ∈ subgroupPoints (connectedCenter φ)) : Commute s t := by
  have h := commute_of_mem_subgroupPoints_reducedConnectedCenter (mem_subgroupPoints_connectedCenter_iff.1 hs)
    (mem_subgroupPoints_connectedCenter_iff.1 ht)
  rw [commute_iff_eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  exact SemidirectProduct.inl_injective (ConstantGroup.semidirectPoint_injective ρ h)

end ConnectedCenter

/-! ### Closed subgroups of `D` -/

/-- Regarding a parameter with values in a closed subgroup `I` of `D` as a parameter for `I` does not change its
connected monodromy group, up to isomorphism. -/
theorem nonempty_connectedMonodromyGroup_codRestrict_iso (φ : LParameter ρ η K) (I : HopfIdeal K H)
    (hI : I.IsStable ρ) (hφI : ∀ γ, φ γ ∈ subgroupPoints I) :
    Nonempty (connectedMonodromyGroup (codRestrict φ I hI hφI) ≅ connectedMonodromyGroup φ) := by
  let s : (semidirectGroup ρ).obj ⟶ (semidirectGroup (stableAction hI)).obj :=
    semidirectMap (CommHopfAlgCat.mkQuotient H.obj I) (asIso_hom_comp_mkQuotient hI)
  have hs : Function.Surjective s.hom := semidirectMap_surjective _ _ (CommHopfAlgCat.mkQuotient_surjective _ _)
  -- the Zariski closure for `φ` is the image of the one for `I` under the closed immersion `I ⋊ Δ → D ⋊ Δ`
  have h : semidirectPointHom φ = (BialgHom.mapDomain s.hom).comp (semidirectPointHom (codRestrict φ I hI hφI)) :=
    MonoidHom.ext fun γ ↦ by
      rw [MonoidHom.comp_apply, semidirectPointHom_apply, semidirectPointHom_apply, mapDomain_semidirectMap,
        mapDomain_codRestrict_apply]
  have h₁ : zariskiClosure φ = (zariskiClosure (codRestrict φ I hI hφI)).comapOfSurjective s.hom hs := by
    rw [zariskiClosure_eq_vanishingIdeal, zariskiClosure_eq_vanishingIdeal, h, MonoidHom.range_comp]
    exact (comapOfSurjective_vanishingIdeal s hs _).symm
  have h₂ := (congrArg HopfIdeal.identityComponent h₁).trans (identityComponent_comapOfSurjective s hs _)
  exact ⟨(eqToIso (congrArg (FiniteTypeCommHopfAlgCat.quotient _) h₂) ≪≫
    ObjectProperty.isoMk _ (s.quotientIsoOfSurjective hs _)).symm⟩

/-- Let `D` and its closed subgroup `I` be connected and reductive. A parameter with values in `I` is semisimple as a
parameter for `I` if and only if it is semisimple as a parameter for `D`. -/
theorem isSemisimple_codRestrict_iff [IsAlgClosed K] [CharZero K] (hD : reductiveCommHopfAlgProperty K H)
    {I : HopfIdeal K H} (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I))
    {φ : LParameter ρ η K} (hIs : I.IsStable ρ) (hφI : ∀ γ, φ γ ∈ subgroupPoints I) :
    IsSemisimple (codRestrict φ I hIs hφI) ↔ IsSemisimple φ := by
  obtain ⟨e⟩ := nonempty_connectedMonodromyGroup_codRestrict_iso φ I hIs hφI
  rw [isSemisimple_iff_reductive_zariskiClosure hI, isSemisimple_iff_reductive_zariskiClosure hD]
  exact ⟨(reductiveCommHopfAlgProperty K).prop_of_iso e, (reductiveCommHopfAlgProperty K).prop_of_iso e.symm⟩

/-- A parameter that is irreducible in `I ⋊ Δ`, for a connected reductive closed subgroup `I` of the connected reductive
group `D`, is semisimple. -/
theorem IsIrreducibleIn.isSemisimple [IsAlgClosed K] [CharZero K] {φ : LParameter ρ η K} {I : HopfIdeal K H}
    (hφ : IsIrreducibleIn φ I) (hD : reductiveCommHopfAlgProperty K H)
    (hI : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) : IsSemisimple φ :=
  (isSemisimple_codRestrict_iff hD hI hφ.isStable hφ.apply_mem).1 (hφ.isIrreducible.isSemisimple hI)

/-! ### Conjugation -/

variable [IsTopologicalRing K] [DiscreteTopology Q]

/-- The Zariski closure of the image of `P` under `g • φ` is the conjugate of the one under `φ`. -/
theorem zariskiClosureOn_smul (g : WithConv (H →ₐ[K] K)) (φ : LParameter ρ η K) (P : Subgroup Γ) :
    zariskiClosureOn (g • φ) P = (zariskiClosureOn φ P).conjugate (semidirectPoint ρ K (inl g)) := by
  rw [zariskiClosureOn, zariskiClosureOn, HopfIdeal.conjugate_vanishingIdeal, Subgroup.map_map]
  refine congrArg (fun f ↦ HopfIdeal.vanishingIdeal (P.map f)) (MonoidHom.ext fun γ ↦ ?_)
  simp only [semidirectPointHom, MonoidHom.comp_apply, LParameter.toCrossedCocycle_smul,
    CrossedCocycle.toSemidirectHom_smul, map_mul, map_inv, MonoidHom.coe_ofClass, MulAut.conj_apply]

/-- The Zariski closure of the image of `g • φ` is the conjugate of the one of `φ`. -/
theorem zariskiClosure_smul (g : WithConv (H →ₐ[K] K)) (φ : LParameter ρ η K) :
    zariskiClosure (g • φ) = (zariskiClosure φ).conjugate (semidirectPoint ρ K (inl g)) := by
  rw [← zariskiClosureOn_top, ← zariskiClosureOn_top, zariskiClosureOn_smul]

/-- Conjugation of a parameter does not change its connected monodromy group, up to isomorphism. -/
theorem nonempty_connectedMonodromyGroup_smul_iso (g : WithConv (H →ₐ[K] K)) (φ : LParameter ρ η K) :
    Nonempty (connectedMonodromyGroup (g • φ) ≅ connectedMonodromyGroup φ) :=
  ⟨HopfIdeal.quotientConjugationIso _ _ _
    ((congrArg _ (zariskiClosure_smul g φ)).trans (HopfIdeal.identityComponent_conjugate _ _))⟩

/-- The connected centre for a conjugate of a parameter is the conjugate of the connected centre. -/
theorem connectedCenter_smul [PerfectField K] (g : WithConv (H →ₐ[K] K)) (φ : LParameter ρ η K) :
    connectedCenter (g • φ) = (connectedCenter φ).conjugate g := by
  rw [connectedCenter, zariskiClosure_smul, HopfIdeal.identityComponent_conjugate, reducedConnectedCenter_conjugate,
    inlPreimage_conjugate (normalFactorIdeal_le_reducedConnectedCenter φ), ← connectedCenter]

end Functoriality.LParameter
