/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Connected
public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Derived.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Closed subgroups of an affine group and their points

Let `G` be an affine group of finite type over a field `K`. As in TauCeti, `G` is given by its coordinate ring `H`, a
commutative Hopf algebra, and a closed subgroup of `G` is given by its Hopf ideal `I`, the functions that vanish on it.
So a larger ideal belongs to a smaller subgroup, and `I ≤ J` says that the subgroup of `I` contains the one of `J`. This
file has general lemmas on closed subgroups, for the work with the Zariski closure of the image of a homomorphism
`Γ → G(K)`.

* `subgroupPoints I`: the group of the `K`-points of the closed subgroup, a subgroup of `G(K)`. If `K` is algebraically
  closed and of characteristic zero, then the points determine the closed subgroup (`subgroupPoints_le_iff`). (For a
  group over a function field and a closed subgroup over a completion of this field there is `closedSubgroupPoints` in
  `Functoriality/Local/PrincipalSeries.lean`.)
* `exists_pow_mem_subgroupPoints_identityComponent`: for some `m ≥ 1`, the `m`-th powers of the points of a closed
  subgroup lie in its identity component.
* `derivedIdeal I`: the derived group of a closed subgroup, again as a closed subgroup of `G`.
* `reducedConnectedCenter_conjugate`, `commute_of_mem_subgroupPoints_reducedConnectedCenter`: the connected centre of a
  closed subgroup is compatible with conjugation, and its points commute.
* `prop_quotient_comapOfSurjective_iff`, `identityComponent_comapOfSurjective`, `comapOfSurjective_vanishingIdeal`: a
  closed immersion `L → G` is given by a surjective homomorphism `f` of the coordinate rings, and it maps the closed
  subgroup of `L` with the ideal `J` to the closed subgroup of `G` with the ideal `J.comapOfSurjective f`. These are the
  same affine groups, with the same identity component, and Zariski closures in `L` are Zariski closures in `G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 1, 5 and 6.
-/

@[expose] public section

open TauCeti CategoryTheory TauCeti.CommHopfAlgCat

namespace Functoriality

universe u

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {I J : HopfIdeal K H}

/-! ### The points of a closed subgroup -/

/-- The group of the `K`-points of the closed subgroup with the Hopf ideal `I`, as a subgroup of all `K`-points. -/
noncomputable abbrev subgroupPoints (I : HopfIdeal K H) : Subgroup (WithConv (H →ₐ[K] K)) :=
  quotientPointsSubgroup H.obj I (.of K K)

/-- A `K`-point lies in the closed subgroup of `I` if and only if all functions of `I` vanish at it. -/
theorem mem_subgroupPoints_iff {g : WithConv (H →ₐ[K] K)} : g ∈ subgroupPoints I ↔ ∀ h ∈ I, g.ofConv h = 0 :=
  mem_quotientPointsSubgroup_iff _ _ _ _

/-- A larger ideal has fewer points. -/
theorem subgroupPoints_antitone (h : I ≤ J) : subgroupPoints J ≤ subgroupPoints I :=
  quotientPointsSubgroup_le_of_le H.obj h (.of K K)

/-- The inclusion of a closed subgroup is injective on points. -/
theorem mapDomain_mkQuotient_injective (I : HopfIdeal K H) :
    Function.Injective (BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H.obj I).hom) :=
  BialgHom.mapDomain_injective_of_surjective _ (CommHopfAlgCat.mkQuotient_surjective H.obj I)

/-- The points of a closed subgroup are the image of its inclusion on points. This is
`CommHopfAlgCat.range_mapDomain_mkQuotient` of TauCeti, for subgroups instead of sets. -/
theorem range_mapDomain_mkQuotient (I : HopfIdeal K H) :
    (BialgHom.mapDomain (A := K) (CommHopfAlgCat.mkQuotient H.obj I).hom).range = subgroupPoints I :=
  congrArg MonoidHom.range (quotientPointsHom_hom I (.of K K)).symm

/-- **Closed subgroups are determined by their points**, over an algebraically closed field of characteristic zero: a
closed subgroup is contained in another one if its points are. -/
theorem subgroupPoints_le_iff [IsAlgClosed K] [CharZero K] : subgroupPoints J ≤ subgroupPoints I ↔ I ≤ J :=
  have : IsReduced (CommHopfAlgCat.quotient H.obj J) := HopfAlgebra.isReduced_of_charZero K _
  ⟨fun h ↦ HopfIdeal.le_of_quotientPointsSubgroup_le (K := K) h, subgroupPoints_antitone⟩

/-! ### The identity component -/

/-- The identity component is monotone. -/
theorem identityComponent_mono (h : I ≤ J) : I.identityComponent ≤ J.identityComponent :=
  HopfIdeal.identityComponent_le_of_le (h.trans J.le_identityComponent) J.geometricallyConnected_identityComponent

/-- For every closed subgroup `I` there is a number `m ≥ 1` such that the `m`-th powers of all points of `I` lie in the
identity component of `I`. -/
theorem exists_pow_mem_subgroupPoints_identityComponent (I : HopfIdeal K H) :
    ∃ m, 0 < m ∧ ∀ g ∈ subgroupPoints I, g ^ m ∈ subgroupPoints I.identityComponent :=
  ⟨((subgroupPoints I.identityComponent).relIndex (subgroupPoints I)).factorial, Nat.factorial_pos _, fun _ hg ↦
    (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd Subgroup.relIndex_ne_zero hg fun _ ↦ Nat.dvd_factorial).1⟩

/-! ### The derived group -/

/-- The **derived group** of the closed subgroup with the Hopf ideal `I`, as a closed subgroup of the whole group. -/
noncomputable def derivedIdeal (I : HopfIdeal K H) : HopfIdeal K H :=
  (derivedDefiningIdeal (CommHopfAlgCat.quotient H.obj I)).comapOfSurjective (CommHopfAlgCat.mkQuotient H.obj I).hom
    (CommHopfAlgCat.mkQuotient_surjective H.obj I)

/-- The derived group of a closed subgroup is contained in this subgroup. -/
theorem le_derivedIdeal (I : HopfIdeal K H) : I ≤ derivedIdeal I :=
  le_comapOfSurjective_mkQuotient _

/-- The derived group is monotone. -/
theorem derivedIdeal_mono (h : I ≤ J) : derivedIdeal I ≤ derivedIdeal J := fun x hx ↦ by
  rw [derivedIdeal, HopfIdeal.mem_comapOfSurjective] at hx ⊢
  rw [← CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe H.obj h]
  exact derivedDefiningIdeal_map_le (CommHopfAlgCat.quotientMapOfLe H.obj h).hom (HopfIdeal.mem_map_of_mem _ hx)

/-- A semisimple closed subgroup is its own derived group. -/
theorem derivedIdeal_eq_self [CharZero K]
    (hI : semisimpleCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient H I)) : derivedIdeal I = I := by
  have h : derivedDefiningIdeal (R := K) (CommHopfAlgCat.quotient H.obj I) = ⊥ := hI.derivedDefiningIdeal_eq_bot
  refine le_antisymm (fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I x).1 ?_) (le_derivedIdeal I)
  rwa [derivedIdeal, HopfIdeal.mem_comapOfSurjective, h, HopfIdeal.mem_bot] at hx

/-! ### The connected centre -/

section Center

variable [PerfectField K]

/-- The connected centre of a conjugate closed subgroup is the conjugate of the connected centre. -/
theorem reducedConnectedCenter_conjugate (I : HopfIdeal K H) (g : WithConv (H →ₐ[K] K)) :
    (I.conjugate g).reducedConnectedCenter = I.reducedConnectedCenter.conjugate g := by
  let e : (FiniteTypeCommHopfAlgCat.quotient H (I.conjugate g)).obj ≅ (FiniteTypeCommHopfAlgCat.quotient H I).obj :=
    _root_.CommHopfAlgCat.isoMk (I.quotientConjugationEquiv (I.conjugate g) g rfl)
  ext x
  rw [HopfIdeal.mem_reducedConnectedCenter, HopfIdeal.mem_conjugate, HopfIdeal.mem_reducedConnectedCenter,
    ← FiniteTypeCommHopfAlgCat.comapOfSurjective_reducedConnectedCenterDefiningIdeal _ e,
    HopfIdeal.mem_comapOfSurjective]
  exact iff_of_eq (congrArg (· ∈ _) (I.quotientConjugationEquiv_mk _ g rfl x))

/-- The points of the connected centre of a closed subgroup commute with each other. -/
theorem commute_of_mem_subgroupPoints_reducedConnectedCenter {x y : WithConv (H →ₐ[K] K)}
    (hx : x ∈ subgroupPoints I.reducedConnectedCenter) (hy : y ∈ subgroupPoints I.reducedConnectedCenter) :
    Commute x y :=
  have : Coalgebra.IsCocomm K (CommHopfAlgCat.quotient H.obj I.reducedConnectedCenter) :=
    HopfIdeal.isCocomm_reducedConnectedCenter I
  have := instIsMulCommutativeQuotientPointsSubgroup H.obj I.reducedConnectedCenter (.of K K)
  setLike_mul_comm hx hy

end Center

/-! ### Closed immersions -/

section ClosedImmersion

variable {L : FiniteTypeCommHopfAlgCat.{u, u} K} (f : H.obj ⟶ L.obj) (hf : Function.Surjective f.hom)

/-- A property of affine groups that is invariant under isomorphisms holds for a closed subgroup of `L` if and only if
it holds for the image of this closed subgroup under a closed immersion `L → G`. -/
theorem prop_quotient_comapOfSurjective_iff (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} K))
    [P.IsClosedUnderIsomorphisms] (J : HopfIdeal K L) :
    P (FiniteTypeCommHopfAlgCat.quotient H (J.comapOfSurjective f.hom hf)) ↔
      P (FiniteTypeCommHopfAlgCat.quotient L J) :=
  P.prop_iff_of_iso (ObjectProperty.isoMk _ (f.quotientIsoOfSurjective hf J))

/-- A closed immersion `L → G` maps the identity component of a closed subgroup of `L` to the identity component of the
image. -/
theorem identityComponent_comapOfSurjective (J : HopfIdeal K L) :
    (J.comapOfSurjective f.hom hf : HopfIdeal K H).identityComponent =
      J.identityComponent.comapOfSurjective f.hom hf := by
  ext x
  rw [HopfIdeal.mem_identityComponent, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_identityComponent,
    ← HopfAlgebra.apply_mem_identityComponentHopfIdeal_iff
      (_root_.CommHopfAlgCat.ofIso (f.quotientIsoOfSurjective hf J))]
  exact iff_of_eq (congrArg (· ∈ _) (CommHopfAlgCat.Hom.quotientIsoOfSurjective_hom_mk f hf J x))

/-- A closed immersion `L → G` maps the Zariski closure of a group of points of `L` to the Zariski closure of the image
of this group. -/
theorem comapOfSurjective_vanishingIdeal (T : Subgroup (WithConv (L →ₐ[K] K))) :
    (HopfIdeal.vanishingIdeal T).comapOfSurjective f.hom hf =
      HopfIdeal.vanishingIdeal (T.map (BialgHom.mapDomain f.hom : _ →* WithConv (H →ₐ[K] K))) := by
  ext x
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_vanishingIdeal, HopfIdeal.mem_vanishingIdeal]
  refine ⟨?_, fun h t ↦ ?_⟩
  · rintro h ⟨_, t, ht, rfl⟩
    exact (BialgHom.mapDomain_apply_apply _ _ _).trans (h ⟨t, ht⟩)
  · exact (BialgHom.mapDomain_apply_apply _ _ _).symm.trans (h ⟨_, t, t.2, rfl⟩)

end ClosedImmersion

end Functoriality
