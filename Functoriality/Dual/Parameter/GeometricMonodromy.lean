/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.MonodromyGroup
public import Functoriality.Weil.FiniteCharacter
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Functoriality.Dual.Parameter.Twist
import Functoriality.Lemmas.ReductivePoints
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Derived.PointClosure
import TauCeti.Topology.Algebra.PointTopology.Basic

/-!
# The geometric monodromy group of a parameter

Let `φ` be a parameter of a topological group `Γ` with values in `D ⋊ Δ`, over an algebraically closed topological field
`K` of characteristic zero. Let `J` be the Zariski closure of its image (`zariskiClosure φ`), and let `P` be a subgroup
of `Γ` that contains all commutators. In the main example `Γ` is the Weil group of an open curve over a finite field,
and `P` consists of the elements of degree zero, the geometric part. The Zariski closure `N` of the image of `P`
(`zariskiClosureOn φ P`) is then the geometric monodromy group.

Suppose that the identity component `J°` is reductive, and that characters are finite on `P` in the sense of
`FiniteGeometricCharacters K P`. This file proves:

* `identityComponent_zariskiClosureOn`, `semisimple_quotient_identityComponent_zariskiClosureOn`: the identity component
  `N°` is the derived group of `J°`, and it is semisimple.
* `commute_of_mem_connectedCenter`: the connected centre `A_φ = Z(J°)°` centralizes the whole group `J`, not only `J°`.
  So conjugation by the points of `A_φ` fixes `φ` (`smul_eq_self_of_mem_connectedCenter`).
* `torus_quotient_connectedCenter`: the group `A_φ` is a torus.

For a lisse sheaf on a curve the first statement is due to Grothendieck and Deligne. There the input is that a character
of the Weil group is finite on the geometric part, by class field theory; here this is the hypothesis
`FiniteGeometricCharacters`.

*Proof of the first statement.* The group `N` contains the derived group of `J`, because `P` contains the commutators of
`Γ`. So `N°` contains the derived group of `J°`, which is connected. Conversely, let `Γ'` be the preimage of `J°(K)` in
`Γ`, an open subgroup of finite index. The characters of `J°` form a finitely generated group, and each of them gives a
continuous character of `Γ'`, which has finitely many values on `P ∩ Γ'`. So a subgroup of finite index in `P` is mapped
to points at which all characters of `J°` are trivial, and these points lie in the derived group
(`mem_subgroupPoints_derivedIdeal`).

*Proof of the second statement.* A point `x` of `J` normalizes `J°`, so it normalizes `A_φ`. The map `s ↦ x s x⁻¹ s⁻¹`
is a homomorphism from `A_φ(K)` to `A_φ(K) ∩ N(K)`. The first group is divisible and the second one is finite, so the
map is trivial. The hypothesis on characters is needed: the orthogonal group `O_2` has the connected centre `SO_2` of
its identity component, and this is not central in `O_2`.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)

namespace Functoriality

universe u

/-! ### Closed subgroups of an affine group -/

/-- Let `x` normalize a commutative divisible subgroup `S` of a group, and let the commutators of `x` with the elements
of `S` lie in a finite subgroup `T`. Then `x` centralizes `S`. -/
private theorem commute_of_divisible_of_finite {G : Type*} [Group G] {S T : Subgroup G} [Finite T]
    (hc : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) (hd : ∀ m ≠ 0, ∀ s ∈ S, ∃ t ∈ S, t ^ m = s) {x : G}
    (hx : ∀ s ∈ S, x * s * x⁻¹ ∈ S) (hT : ∀ s ∈ S, x * s * x⁻¹ * s⁻¹ ∈ T) {s : G} (hs : s ∈ S) : Commute s x := by
  -- write `s = t ^ m` for the order `m` of `T`; then the commutator of `x` and `s` is the `m`-th power of the
  -- commutator of `x` and `t`
  obtain ⟨t, ht, rfl⟩ := hd (Nat.card T) Nat.card_pos.ne' s hs
  have h₁ : Commute (x * t * x⁻¹) t⁻¹ := hc _ (hx t ht) _ (inv_mem ht)
  have h₂ : (x * t * x⁻¹ * t⁻¹) ^ Nat.card T = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hT t ht⟩ : T)))
  rw [h₁.mul_pow, conj_pow, inv_pow, mul_inv_eq_one] at h₂
  exact (mul_inv_eq_iff_eq_mul.1 h₂).symm

section ClosedSubgroup

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- Let `J` and `N` be closed subgroups of an affine group such that `J°` is reductive, `N°` is the derived group of
`J°`, and `N` contains the commutators of the points of `J`. Then the connected centre of `J°` centralizes `J`. -/
private theorem commute_of_mem_reducedConnectedCenter [IsAlgClosed K] {J N : HopfIdeal K H}
    (hJ : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H J.identityComponent))
    (hN : N.identityComponent = derivedIdeal J.identityComponent)
    (h : ⁅subgroupPoints J, subgroupPoints J⁆ ≤ subgroupPoints N) {s x : WithConv (H →ₐ[K] K)}
    (hs : s ∈ subgroupPoints J.identityComponent.reducedConnectedCenter) (hx : x ∈ subgroupPoints J) : Commute s x := by
  set S := subgroupPoints J.identityComponent.reducedConnectedCenter
  have h₁ : S ≤ subgroupPoints J :=
    subgroupPoints_antitone ((HopfIdeal.le_identityComponent J).trans (HopfIdeal.le_reducedConnectedCenter _))
  -- the points of `N` in the connected centre form a finite group, because `N°(K)` has a finite index in `N(K)`
  have h₂ : Finite ↥(subgroupPoints N ⊓ S) := by
    have h₃ := Subgroup.relIndex_inter_ne_zero (Subgroup.relIndex_ne_zero (H := subgroupPoints N.identityComponent)
      (K := subgroupPoints N)) S
    rw [hN, inf_comm] at h₃
    have := finite_subgroupPoints_inf hJ
    exact (Subgroup.finite_iff_finite_and_finiteIndex _).2
      ⟨((Set.toFinite _).preimage Subtype.val_injective.injOn).to_subtype, ⟨h₃⟩⟩
  -- the point `x` normalizes `J°`, and so it normalizes the connected centre
  have h₃ (t) (ht : t ∈ S) : x * t * x⁻¹ ∈ S := by
    have h₄ := (mul_mul_inv_mem_conjugate_iff J.identityComponent.reducedConnectedCenter x t).2 ht
    rwa [← reducedConnectedCenter_conjugate, ← HopfIdeal.identityComponent_conjugate,
      J.conjugate_eq_self_of_mem_quotientPointsSubgroup hx] at h₄
  exact commute_of_divisible_of_finite (T := subgroupPoints N ⊓ S)
    (fun t ht t' ht' ↦ commute_of_mem_subgroupPoints_reducedConnectedCenter ht ht')
    (fun m hm t ht ↦ exists_pow_eq_of_mem_reducedConnectedCenter hJ hm ht) h₃
    (fun t ht ↦ ⟨h (Subgroup.commutator_mem_commutator hx (h₁ ht)), S.mul_mem (h₃ t ht) (S.inv_mem ht)⟩) hs

variable {Γ : Type*} [Group Γ]

/-- The Zariski closure of the image of a subgroup `P` that contains all commutators contains the derived group of the
Zariski closure `J` of the whole image, and so it contains the derived group of `J°`. -/
private theorem vanishingIdeal_map_le_derivedIdeal (f : Γ →* WithConv (H →ₐ[K] K)) {P : Subgroup Γ}
    (hP : commutator Γ ≤ P) :
    HopfIdeal.vanishingIdeal (P.map f) ≤ derivedIdeal (HopfIdeal.vanishingIdeal f.range).identityComponent := by
  refine .trans ?_ (derivedIdeal_mono (HopfIdeal.le_identityComponent _))
  refine .trans ?_ (comapOfSurjective_derivedDefiningIdeal_eq_vanishingIdeal_commutator (H := H.obj) _).ge
  exact HopfIdeal.vanishingIdeal_antitone (map_commutator_eq f ▸ Subgroup.map_mono hP)

/-- If a subgroup `P` contains all commutators, then the Zariski closure of its image contains the commutators of the
points of the Zariski closure of the whole image. -/
private theorem commutator_subgroupPoints_le (f : Γ →* WithConv (H →ₐ[K] K)) {P : Subgroup Γ} (hP : commutator Γ ≤ P) :
    ⁅subgroupPoints (HopfIdeal.vanishingIdeal f.range), subgroupPoints (HopfIdeal.vanishingIdeal f.range)⁆ ≤
      subgroupPoints (HopfIdeal.vanishingIdeal (P.map f)) :=
  (HopfIdeal.commutator_quotientPointsSubgroup_vanishingIdeal_le _ _).trans <| subgroupPoints_antitone <|
    HopfIdeal.vanishingIdeal_antitone (map_commutator_eq f ▸ Subgroup.map_mono hP)

variable [TopologicalSpace K] [TopologicalSpace Γ]

/-- A continuous homomorphism `f : Γ → H(K)` restricts to a continuous homomorphism from the preimage of `I(K)` to the
group of the points of the closed subgroup `I`. -/
private theorem exists_comap_subgroupPoints_hom {f : Γ →* WithConv (H →ₐ[K] K)} (hf : Continuous f)
    (I : HopfIdeal K H) :
    ∃ g : (subgroupPoints I).comap f →* WithConv (CommHopfAlgCat.quotient H.obj I →ₐ[K] K), Continuous g ∧
      ∀ γ c, (g γ).ofConv ((CommHopfAlgCat.mkQuotient H.obj I).hom c) = (f γ).ofConv c := by
  let e := MonoidHom.ofInjective (quotientPointsHom_injective H.obj I (.of K K))
  have h (γ : (subgroupPoints I).comap f) (c : H) :
      (e.symm (f.subgroupComap (subgroupPoints I) γ)).ofConv ((CommHopfAlgCat.mkQuotient H.obj I).hom c) =
        (f γ).ofConv c := by
    rw [CommHopfAlgCat.mkQuotient_apply, ← quotientPointsHom_apply_apply]
    exact congr(($(e.apply_symm_apply (f.subgroupComap (subgroupPoints I) γ)) : WithConv (H →ₐ[K] K)).ofConv c)
  refine ⟨e.symm.toMonoidHom.comp (f.subgroupComap (subgroupPoints I)),
    PointTopology.continuous_withConv_iff.2 fun d ↦ ?_, h⟩
  obtain ⟨c, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective H.obj I d
  exact (((PointTopology.continuous_eval_ofConv c).comp hf).comp continuous_subtypeVal).congr fun γ ↦ (h γ c).symm

/-- Let `J` be the Zariski closure of the image of `f : Γ → H(K)`, and let `J°` be reductive. If characters are finite
on `P`, then a subgroup of finite index in `P` has its image in the derived group of `J°`: the characters of `J°` form a
finitely generated group, so finitely many of them decide whether a point of `J°` lies in the derived group. -/
private theorem exists_isFiniteRelIndex_derivedIdeal_le [IsAlgClosed K] [CharZero K] [T1Space K] [IsTopologicalGroup Γ]
    {f : Γ →* WithConv (H →ₐ[K] K)} (hf : Continuous f) {P : Subgroup Γ} (hfin : FiniteGeometricCharacters K P)
    (hJ : reductiveCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal f.range).identityComponent)) :
    ∃ P' ≤ P, P'.IsFiniteRelIndex P ∧
      derivedIdeal (HopfIdeal.vanishingIdeal f.range).identityComponent ≤ HopfIdeal.vanishingIdeal (P'.map f) := by
  set J : HopfIdeal K H := HopfIdeal.vanishingIdeal f.range
  -- the preimage `Γ'` of `J°(K)` is an open subgroup of finite index
  let Γ' := (subgroupPoints J.identityComponent).comap f
  have h₁ : Γ'.FiniteIndex := by
    have h : f.range ≤ subgroupPoints J := HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal _
    have := Subgroup.isFiniteRelIndex_of_le_right (H := subgroupPoints J.identityComponent) h
    rwa [← Subgroup.isFiniteRelIndex_top_iff, Subgroup.isFiniteRelIndex_comap_iff, ← MonoidHom.range_eq_map]
  have h₂ : IsOpen (Γ' : Set Γ) := Γ'.isOpen_of_isClosed_of_finiteIndex <| by
    have h : (Γ' : Set Γ) = ⋂ c ∈ J.identityComponent, {γ | (f γ).ofConv c = 0} := by
      ext γ
      simp [Γ', mem_subgroupPoints_iff]
    rw [h]
    exact isClosed_biInter fun c _ ↦ isClosed_singleton.preimage ((PointTopology.continuous_eval_ofConv c).comp hf)
  obtain ⟨g, hg, hgf⟩ := exists_comap_subgroupPoints_hom hf J.identityComponent
  -- the kernel of a character of `J°` on `P ∩ Γ'` has a finite index
  have h₃ (χ : GroupLike K (CommHopfAlgCat.quotient H.obj J.identityComponent)) :
      (((χ.characterValue K).comp g).ker.map Γ'.subtype).relIndex P ≠ 0 := by
    have := hfin Γ' h₂ h₁ ⟨(χ.characterValue K).comp g, χ.continuous_characterValue.comp hg⟩
    refine Subgroup.relIndex_ne_zero_trans (K := P ⊓ Γ') ?_ ?_
    · rw [← Subgroup.subgroupOf_map_subtype, Subgroup.relIndex_map_map_of_injective _ _ Γ'.subtype_injective,
        Subgroup.relIndex_ker]
      exact Nat.card_pos.ne'
    · rw [Subgroup.inf_relIndex_left]
      exact Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 (GroupLike.instFGOfFiniteType (k := K)
    (CommHopfAlgCat.quotient H.obj J.identityComponent))
  have := hTf.to_subtype
  refine ⟨P ⊓ (Γ' ⊓ ⨅ χ : T, ((χ.1.characterValue K).comp g).ker.map Γ'.subtype), inf_le_left, ⟨?_⟩,
    (HopfIdeal.le_vanishingIdeal_iff _ _).2 ?_⟩
  · rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_inf_ne_zero Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero
      (Subgroup.relIndex_iInf_ne_zero fun χ ↦ h₃ χ)
  · rintro _ ⟨γ, ⟨-, hγ, hγT⟩, rfl⟩
    -- a character of `J°` with the value `1` at the point `f γ` for the generators has this value for all characters
    have h₄ : MonoidHom.mk' (GroupLike.characterValue K · (g ⟨γ, hγ⟩)) (GroupLike.characterValue_mul · · _) = 1 :=
      MonoidHom.eq_of_eqOn_dense hT fun χ hχ ↦ by
        obtain ⟨γ', h, rfl⟩ := Subgroup.mem_iInf.1 hγT ⟨χ, hχ⟩
        exact h
    refine mem_subgroupPoints_derivedIdeal hJ hγ fun c hc ↦ ?_
    rw [← hgf ⟨γ, hγ⟩ c]
    simpa using congrArg Units.val (DFunLike.congr_fun h₄ ⟨_, hc⟩)

end ClosedSubgroup

namespace LParameter

variable {K : Type u} [Field K] [TopologicalSpace K] [IsAlgClosed K] [CharZero K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] {ρ : Q →* Aut H.obj}
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {η : Γ →ₜ* Q} {φ : LParameter ρ η K}

/-! ### The connected centre -/

omit [IsAlgClosed K] [CharZero K] in
/-- If the identity component `J°` of the Zariski closure of the image of `φ` is reductive, then its connected centre is
a torus. -/
theorem torus_quotient_connectedCenter [PerfectField K]
    (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ)) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H (connectedCenter φ)) :=
  (prop_quotient_inlPreimage_iff _ (normalFactorIdeal_le_reducedConnectedCenter φ)).2
    (torus_quotient_reducedConnectedCenter hφ)

/-! ### The geometric monodromy group -/

variable [IsTopologicalRing K] [T1Space K] [DiscreteTopology Q] [IsTopologicalGroup Γ] [WeaklyLocallyCompactSpace Γ]
  {P : Subgroup Γ}

/-- **The geometric monodromy group is, up to finite index, the derived group of the monodromy group.** Let the identity
component `J°` of the Zariski closure of the image of `φ` be reductive. Let `P` be a subgroup of `Γ` that contains all
commutators and on which characters are finite. Then the Zariski closure of the image of `P` has the identity component
`(J°)_der`. -/
theorem identityComponent_zariskiClosureOn (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hP : commutator Γ ≤ P) (hfin : FiniteGeometricCharacters K P) :
    (zariskiClosureOn φ P).identityComponent = derivedIdeal (zariskiClosure φ).identityComponent := by
  have hJ := semisimple_quotient_derivedIdeal hφ
  rw [connectedMonodromyGroup, zariskiClosure_eq_vanishingIdeal] at hφ
  obtain ⟨P', hP', h, h'⟩ := exists_isFiniteRelIndex_derivedIdeal_le (continuous_semidirectPointHom φ) hfin hφ
  rw [← zariskiClosure_eq_vanishingIdeal] at h'
  refine le_antisymm (HopfIdeal.identityComponent_le_of_le ?_ hJ.geometricallyConnected) ?_
  · rw [zariskiClosure_eq_vanishingIdeal]
    exact vanishingIdeal_map_le_derivedIdeal _ hP
  · rw [← identityComponent_zariskiClosureOn_eq φ hP']
    exact h'.trans (HopfIdeal.le_identityComponent _)

/-- **The geometric monodromy group has a semisimple identity component**, under the hypotheses of
`identityComponent_zariskiClosureOn`. -/
theorem semisimple_quotient_identityComponent_zariskiClosureOn
    (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ)) (hP : commutator Γ ≤ P)
    (hfin : FiniteGeometricCharacters K P) :
    semisimpleCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (semidirectGroup ρ) (zariskiClosureOn φ P).identityComponent) := by
  rw [identityComponent_zariskiClosureOn hφ hP hfin]
  exact semisimple_quotient_derivedIdeal hφ

/-! ### The connected centre centralizes the whole monodromy group -/

/-- **The connected centre centralizes the whole monodromy group.** Under the hypotheses of
`identityComponent_zariskiClosureOn`, the points of the connected centre of `J°` commute with all points of `J`. -/
theorem commute_of_mem_connectedCenter (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hP : commutator Γ ≤ P) (hfin : FiniteGeometricCharacters K P) {s : WithConv (H →ₐ[K] K)}
    (hs : s ∈ subgroupPoints (connectedCenter φ)) {x : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[K] K)}
    (hx : x ∈ subgroupPoints (zariskiClosure φ)) : Commute (semidirectPoint ρ K (inl s)) x := by
  refine commute_of_mem_reducedConnectedCenter hφ (identityComponent_zariskiClosureOn hφ hP hfin) ?_
    (mem_subgroupPoints_connectedCenter_iff.1 hs) hx
  rw [zariskiClosure_eq_vanishingIdeal]
  exact commutator_subgroupPoints_le _ hP

/-- Under the hypotheses of `identityComponent_zariskiClosureOn`, conjugation by a point of the connected centre of `J°`
fixes the parameter. -/
theorem smul_eq_self_of_mem_connectedCenter (hφ : reductiveCommHopfAlgProperty K (connectedMonodromyGroup φ))
    (hP : commutator Γ ≤ P) (hfin : FiniteGeometricCharacters K P) {s : WithConv (H →ₐ[K] K)}
    (hs : s ∈ subgroupPoints (connectedCenter φ)) : s • φ = φ :=
  smul_eq_self_iff_commute.2 fun γ ↦ commute_of_mem_connectedCenter hφ hP hfin hs <|
    semidirectPointHom_mem_subgroupPoints_zariskiClosure φ γ

end LParameter

end Functoriality
