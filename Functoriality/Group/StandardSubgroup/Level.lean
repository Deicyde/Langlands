/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.RepresentationTheory.Smooth.Basic
import Functoriality.Group.Density
import Functoriality.Group.Level
import Functoriality.Group.StandardSubgroup.Bounded
import Functoriality.Group.StandardSubgroup.Compact
import Functoriality.Group.StandardSubgroup.Points
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# The level subgroup is the full product of the standard subgroups

Let `P` be a pinned form of a group `H` over a global function field `F`. It gives a standard subgroup of `H(F_v)` at
every place `v`. For a set `S` of places the level subgroup `P.level S` consists of the adelic points whose components
at the places in `S` belong to the standard subgroups and whose other components are trivial. A functorial lift has a
nonzero vector that is fixed by `P.level S` for the set `S` of good places.

An adelic point is more than a family of local points: every regular function on `H` has to be integral at almost all
places. This file proves that the points of the standard subgroups satisfy this condition by themselves. So `P.level S`
is the product of the standard subgroups over all places in `S`, also if `S` is infinite, and it is not smaller than its
definition suggests.

## Main results

* `PinnedForm.eventually_forall_mem_integers`: every regular function on `H` is integral on the standard subgroups at
  all but finitely many places.
* `PinnedForm.exists_mem_level_forall_toLocal_eq`: every family of elements of the standard subgroups at the places in
  `S` comes from an element of `P.level S`.
* `PinnedForm.levelEquiv`: the group `P.level S` is the product of the standard subgroups at the places in `S`, also as
  a topological group.
* `PinnedForm.ofLocal_mem_level_iff`: an element of `H(F_v)` with `v ∈ S` belongs to `P.level S` exactly if it belongs
  to the standard subgroup.
* `PinnedForm.level_le_iff`: a closed subgroup of `H(𝔸)` contains `P.level S` exactly if it contains the standard
  subgroups at the places in `S`.
* `PinnedForm.forall_mem_level_apply_eq_iff`: so a vector in a smooth representation of `H(𝔸)` is fixed by `P.level S`
  exactly if it is fixed by each of the standard subgroups at the places in `S`.
* `PinnedForm.isCompact_level` and `PinnedForm.isOpen_level_univ`: the group `P.level S` is compact, and for the set of
  all places it is also open.
* `PinnedForm.eventually_standardSubgroup_eq`: two pinned forms of `H` have the same standard subgroups at all but
  finitely many places.

*Proof.* The functions on `H` and the functions on the split group of `P` generate the same algebra over the algebraic
closure of `F`. So each function of one kind is a linear combination of functions of the other kind, with finitely many
coefficients in the algebraic closure of `F`. These coefficients are integral at almost all places.
-/

@[expose] public section

open TauCeti Filter Topology
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality.PinnedForm

variable {k F : Type} [Field k] [Field F] [Algebra k F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H)
  {v : Place k F}

/-! ### Integral values at almost all places -/

/-- The value at a point `h` of `H(F_v)` of a function on `H` with coefficients in the algebraic closure of `F`, for an
embedding `i` of the algebraic closures. -/
private noncomputable def value (i : PlaceEmbedding v) (h : Points H v.Completion) :
    AlgebraicClosure F ⊗[F] H.obj →ₐ[F] AlgebraicClosure v.Completion :=
  Algebra.TensorProduct.productMap i
    (((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F).comp h.ofConv)

/-- The value of a function on `H` with a coefficient. -/
private theorem value_tmul (i : PlaceEmbedding v) (h : Points H v.Completion) (c : AlgebraicClosure F) (b : H.obj) :
    value i h (c ⊗ₜ b) = i c * algebraMap v.Completion (AlgebraicClosure v.Completion) (h.ofConv b) := by
  simp [value]

/-- The value of a function on the split group with a coefficient. -/
private theorem value_equiv_tmul (i : PlaceEmbedding v) (h : Points H v.Completion) (c : AlgebraicClosure F)
    (a : P.split) : value i h (P.equiv (c ⊗ₜ a)) = i c * (P.splitPoint i h).ofConv a := by
  have hc : P.equiv (c ⊗ₜ 1) = c ⊗ₜ 1 := AlgHomClass.commutes P.equiv c
  have h₁ : c ⊗ₜ[k] a = (c ⊗ₜ[k] (1 : P.split)) * ((1 : AlgebraicClosure F) ⊗ₜ[k] a) := by simp
  rw [h₁, map_mul, hc, map_mul, P.splitPoint_apply, value_tmul]
  simp [value]

variable [IsGlobalFunctionField k F] {S : Set (Place k F)}

variable (k) in
/-- An element of the algebraic closure of `F` is integral at all but finitely many places, for every embedding in the
algebraic closure of the completion. -/
private theorem eventually_forall_apply_mem_closureIntegers (c : AlgebraicClosure F) :
    ∀ᶠ v : Place k F in cofinite, ∀ i : PlaceEmbedding v, i c ∈ closureIntegers v := by
  -- the coefficients of the minimal polynomial of `c` over `F` are integral at almost all places
  have h : ∀ᶠ v : Place k F in cofinite, ∀ n ∈ (minpoly F c).support,
      algebraMap F v.Completion ((minpoly F c).coeff n) ∈ v.completionPlace.integers :=
    (eventually_all_finset _).2 fun n _ ↦ by
      simpa only [Place.algebraMap_completion] using Adele.eventually_mem_integers k F _
  filter_upwards [h] with v hv i
  let p := (minpoly F c).map (algebraMap F v.Completion)
  have hp : (p.coeffs : Set v.Completion) ⊆ v.completionPlace.integers.toSubring := fun x hx ↦ by
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    rw [Polynomial.coeff_map]
    exact hv n (Polynomial.support_map_subset _ _ hn)
  refine ⟨p.toSubring _ hp, (Polynomial.monic_toSubring _ _ _).2
    ((minpoly.monic (Algebra.IsIntegral.isIntegral c)).map _), ?_⟩
  have h₁ : Polynomial.aeval (i c) p = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [← Polynomial.map_toSubring p _ hp, Polynomial.aeval_def, Polynomial.eval₂_map] at h₁
  exact h₁

/-- **Every regular function on `H` is integral on the standard subgroups** at all but finitely many places. -/
theorem eventually_forall_mem_integers (b : H.obj) : ∀ᶠ v : Place k F in cofinite,
    ∀ h ∈ P.standardSubgroup v, h.ofConv b ∈ v.completionPlace.integers := by
  -- the function is a linear combination of functions on the split group, whose values are integral
  have key (z : AlgebraicClosure F ⊗[k] P.split) : ∀ᶠ v : Place k F in cofinite, ∀ i : PlaceEmbedding v,
      ∀ h ∈ P.standardSubgroup v, value i h (P.equiv z) ∈ closureIntegers v := by
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      filter_upwards [eventually_forall_apply_mem_closureIntegers k c] with v hv i h hh
      rw [P.value_equiv_tmul]
      exact mul_mem (hv i) ((P.mem_standardSubgroup_iff i).1 hh a)
    | add x y hx hy =>
      filter_upwards [hx, hy] with v hx hy i h hh
      rw [map_add, map_add]
      exact add_mem (hx i h hh) (hy i h hh)
  filter_upwards [key (P.equiv.symm (1 ⊗ₜ b))] with v hv h hh
  have h₁ := hv IsAlgClosed.lift h hh
  rw [BialgEquiv.apply_symm_apply, value_tmul, map_one, one_mul] at h₁
  exact algebraMap_mem_closureIntegers_iff.1 h₁

/-- **The standard subgroups are given by finitely many functions**: there is a finite set of regular functions on `H`
such that at all but finitely many places the standard subgroup consists of the points where these functions are
integral. -/
theorem exists_finset_eventually_mem_standardSubgroup_iff : ∃ T : Finset H.obj, ∀ᶠ v : Place k F in cofinite,
    ∀ h : Points H v.Completion, h ∈ P.standardSubgroup v ↔ ∀ b ∈ T, h.ofConv b ∈ v.completionPlace.integers := by
  classical
  have key (z : AlgebraicClosure F ⊗[F] H.obj) : ∃ T : Finset H.obj, ∀ᶠ v : Place k F in cofinite,
      ∀ (i : PlaceEmbedding v) (h : Points H v.Completion), (∀ b ∈ T, h.ofConv b ∈ v.completionPlace.integers) →
        value i h z ∈ closureIntegers v := by
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      refine ⟨{b}, (eventually_forall_apply_mem_closureIntegers k c).mono fun v hv i h hh ↦ ?_⟩
      rw [value_tmul]
      exact mul_mem (hv i) (algebraMap_mem_closureIntegers_iff.2 (hh b (Finset.mem_singleton_self b)))
    | add x y hx hy =>
      obtain ⟨T, hT⟩ := hx
      obtain ⟨T', hT'⟩ := hy
      refine ⟨T ∪ T', ?_⟩
      filter_upwards [hT, hT'] with v hv hv' i h hh
      rw [map_add]
      exact add_mem (hv i h fun b hb ↦ hh b (Finset.mem_union_left _ hb))
        (hv' i h fun b hb ↦ hh b (Finset.mem_union_right _ hb))
  -- it is enough to know the values at generators of the algebra of functions on the split group
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := P.split)
  choose T hT using fun a ↦ key (P.equiv (1 ⊗ₜ a))
  refine ⟨s.biUnion T, ?_⟩
  filter_upwards [(eventually_all_finset s).2 fun a _ ↦ hT a,
    (eventually_all_finset (s.biUnion T)).2 fun b _ ↦ P.eventually_forall_mem_integers b] with v hv hv' h
  refine ⟨fun hh b hb ↦ hv' b hb h hh, fun hh ↦ (P.mem_standardSubgroup_iff IsAlgClosed.lift).2 fun a ↦ ?_⟩
  have hle : Algebra.adjoin k (s : Set P.split) ≤ (closureIntegers v).comap (P.splitPoint IsAlgClosed.lift h).ofConv :=
    Algebra.adjoin_le fun a ha ↦ (congrArg (· ∈ closureIntegers v) (P.splitPoint_apply _ h a)).mpr
      (hv a ha _ h fun b hb ↦ hh b (Finset.mem_biUnion.2 ⟨a, ha, hb⟩))
  exact hle (hs ▸ Algebra.mem_top)

/-- **Two pinned forms of `H` have the same standard subgroups** at all but finitely many places. -/
theorem eventually_standardSubgroup_eq (P₁ P₂ : PinnedForm k H) :
    ∀ᶠ v : Place k F in cofinite, P₁.standardSubgroup v = P₂.standardSubgroup v := by
  have h (P₁ P₂ : PinnedForm k H) :
      ∀ᶠ v : Place k F in cofinite, P₁.standardSubgroup v ≤ P₂.standardSubgroup v := by
    obtain ⟨T, hT⟩ := P₂.exists_finset_eventually_mem_standardSubgroup_iff
    filter_upwards [hT, (eventually_all_finset T).2 fun b _ ↦ P₁.eventually_forall_mem_integers b] with v hv hv' h hh
    exact (hv h).2 fun b hb ↦ hv' b hb h hh
  filter_upwards [h P₁ P₂, h P₂ P₁] with v h₁ h₂
  exact le_antisymm h₁ h₂

/-! ### The level subgroup as a product -/

open Classical in
/-- The adelic point with given components in the standard subgroups at the places in `S` and with trivial components at
the other places. -/
noncomputable def ofComponents (S : Set (Place k F)) (x : ∀ v : S, P.standardSubgroup (v : Place k F)) :
    Points H (Adele k F) :=
  Points.ofFamily (fun v ↦ if hv : v ∈ S then x ⟨v, hv⟩ else 1) fun a ↦ by
    filter_upwards [P.eventually_forall_mem_integers a] with v hv
    split_ifs with h
    · exact hv _ (x ⟨v, h⟩).2
    · exact hv _ (one_mem _)

/-- The components of the point `ofComponents` at the places in `S`. -/
theorem toLocal_ofComponents_of_mem (x : ∀ v : S, P.standardSubgroup (v : Place k F)) (hv : v ∈ S) :
    Points.toLocal H v (P.ofComponents S x) = x ⟨v, hv⟩ :=
  (Points.toLocal_ofFamily ..).trans (dite_eq_left hv)

/-- The components of the point `ofComponents` at the places outside `S`. -/
theorem toLocal_ofComponents_of_notMem (x : ∀ v : S, P.standardSubgroup (v : Place k F)) (hv : v ∉ S) :
    Points.toLocal H v (P.ofComponents S x) = 1 :=
  (Points.toLocal_ofFamily ..).trans (dite_eq_right hv)

/-- The point `ofComponents` belongs to the level subgroup. -/
theorem ofComponents_mem_level (x : ∀ v : S, P.standardSubgroup (v : Place k F)) : P.ofComponents S x ∈ P.level S :=
  ⟨fun _ hv ↦ P.toLocal_ofComponents_of_mem x hv ▸ (x ⟨_, hv⟩).2, fun _ hv ↦ P.toLocal_ofComponents_of_notMem x hv⟩

/-- The point `ofComponents` depends continuously on its components. -/
theorem continuous_ofComponents (S : Set (Place k F)) : Continuous (P.ofComponents S) := by
  refine PointTopology.continuous_withConv_iff.2 fun a ↦ ?_
  -- the function `a` is integral on the standard subgroups outside of a finite set of places
  refine (continuous_restrictedProduct_iff_of_forall_mem (le_principal_iff.2 (P.eventually_forall_mem_integers a))
    fun x v hv ↦ ?_).2 (continuous_pi fun v ↦ ?_)
  · rw [← Points.toLocal_ofConv_apply]
    by_cases h : v ∈ S
    · exact hv _ (P.toLocal_ofComponents_of_mem x h ▸ (x ⟨v, h⟩).2)
    · exact hv _ (P.toLocal_ofComponents_of_notMem x h ▸ one_mem _)
  · simp_rw [← Points.toLocal_ofConv_apply]
    by_cases h : v ∈ S
    · simp_rw [P.toLocal_ofComponents_of_mem _ h]
      exact (PointTopology.continuous_eval_ofConv a).comp (continuous_subtypeVal.comp (continuous_apply _))
    · simp_rw [P.toLocal_ofComponents_of_notMem _ h]
      exact continuous_const

/-- **The level subgroup is the full product of the standard subgroups** at the places in `S`, as a topological group.
The isomorphism maps an adelic point to its components. -/
noncomputable def levelEquiv (S : Set (Place k F)) :
    P.level S ≃ₜ* ∀ v : S, P.standardSubgroup (v : Place k F) where
  toFun h v := ⟨Points.toLocal H (v : Place k F) (h : Points H (Adele k F)), h.2.1 v v.2⟩
  invFun x := ⟨P.ofComponents S x, P.ofComponents_mem_level x⟩
  left_inv h := Subtype.ext <| Points.ext_toLocal fun v ↦ by
    dsimp only
    by_cases hv : v ∈ S
    · rw [P.toLocal_ofComponents_of_mem _ hv]
    · rw [P.toLocal_ofComponents_of_notMem _ hv, h.2.2 v hv]
  right_inv x := funext fun v ↦ Subtype.ext (P.toLocal_ofComponents_of_mem x v.2)
  map_mul' h h' := funext fun v ↦ Subtype.ext (map_mul (Points.toLocal H v) (h : Points H (Adele k F)) h')
  continuous_toFun := continuous_pi fun v ↦
    ((Points.continuous_toLocal H (v : Place k F)).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (P.continuous_ofComponents S).subtype_mk _

/-- The components of an element of the level subgroup. -/
@[simp]
theorem coe_levelEquiv_apply (h : P.level S) (v : S) :
    (P.levelEquiv S h v : Points H (v : Place k F).Completion) = Points.toLocal H (v : Place k F) h :=
  rfl

/-- **Every family of elements of the standard subgroups comes from the level subgroup**: for elements `x v` of the
standard subgroups at the places `v ∈ S` there is an element of `P.level S` with these components. There is no further
condition, also if `S` is infinite. -/
theorem exists_mem_level_forall_toLocal_eq {x : ∀ v : Place k F, Points H v.Completion}
    (hx : ∀ v ∈ S, x v ∈ P.standardSubgroup v) : ∃ h ∈ P.level S, ∀ v ∈ S, Points.toLocal H v h = x v :=
  ⟨P.ofComponents S fun v ↦ ⟨x v, hx v v.2⟩, P.ofComponents_mem_level _, fun _ hv ↦
    P.toLocal_ofComponents_of_mem _ hv⟩

/-- Let `v ∈ S`. An element of `H(F_v)` belongs to the level subgroup, as an adelic point that is trivial at the other
places, **exactly if it belongs to the standard subgroup**. -/
theorem ofLocal_mem_level_iff (hv : v ∈ S) {g : Points H v.Completion} :
    Points.ofLocal H v g ∈ P.level S ↔ g ∈ P.standardSubgroup v :=
  ⟨fun h ↦ Points.toLocal_ofLocal_same H v g ▸ h.1 v hv, fun hg ↦ P.ofLocal_mem_level hv hg⟩

/-- **The level subgroup is generated by the standard subgroups**, as a closed subgroup: a closed subgroup `N` of `H(𝔸)`
contains `P.level S` exactly if it contains the standard subgroups at all places in `S`. -/
theorem level_le_iff {N : Subgroup (Points H (Adele k F))} (hN : IsClosed (N : Set (Points H (Adele k F)))) :
    P.level S ≤ N ↔ ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, Points.ofLocal H v g ∈ N := by
  refine ⟨fun h v hv g hg ↦ h (P.ofLocal_mem_level hv hg), fun h g hg ↦ Points.mem_of_forall_ofLocal_toLocal_mem hN
    fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · exact h v hv _ (hg.1 v hv)
  · rw [hg.2 v hv, map_one]
    exact one_mem N

/-- **Vectors fixed by the level subgroup.** Let `π` be a smooth representation of `H(𝔸)`. A vector is fixed by
`P.level S` exactly if it is fixed by the standard subgroups at all places in `S`. -/
theorem forall_mem_level_apply_eq_iff {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
    (π : Representation A (Points H (Adele k F)) V) [π.IsSmooth] (x : V) : (∀ g ∈ P.level S, π g x = x) ↔
      ∀ v ∈ S, ∀ g ∈ P.standardSubgroup v, π (Points.ofLocal H v g) x = x :=
  P.level_le_iff (Subgroup.isClosed_of_isOpen _ (Representation.IsSmooth.isOpen_stabilizer (ρ := π) x))

/-- **The level subgroup is compact.** -/
theorem isCompact_level (S : Set (Place k F)) : IsCompact (P.level S : Set (Points H (Adele k F))) := by
  have (v : S) : CompactSpace (P.standardSubgroup (v : Place k F)) :=
    isCompact_iff_compactSpace.1 (P.isCompact_standardSubgroup v)
  exact isCompact_iff_compactSpace.2 (P.levelEquiv S).toHomeomorph.symm.compactSpace

/-- **The level subgroup for all places is open.** So it is a compact open subgroup of `H(𝔸)`. For other sets `S` the
level subgroup is trivial at the places outside `S`, and in general it is not open. -/
theorem isOpen_level_univ : IsOpen (P.level Set.univ : Set (Points H (Adele k F))) := by
  obtain ⟨T, hT⟩ := P.exists_finset_eventually_mem_standardSubgroup_iff
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  -- at almost all places it is enough that the functions in `T` are integral, and this is an open condition
  have h₁ : ∀ᶠ h in 𝓝 (1 : Points H (Adele k F)), ∀ b ∈ T, ∀ v : Place k F,
      algebraMap F v.Completion (Coalgebra.counit (R := F) b) ∈ v.completionPlace.integers →
        h.ofConv b v ∈ v.completionPlace.integers := by
    refine (eventually_all_finset T).2 fun b _ ↦ ((RestrictedProduct.isOpen_forall_imp_mem
      (fun v ↦ v.isOpen_completionPlace_integers) (p := fun v : Place k F ↦
        algebraMap F v.Completion (Coalgebra.counit (R := F) b) ∈ v.completionPlace.integers)).preimage
          (PointTopology.continuous_eval_ofConv b)).mem_nhds fun v hv ↦ ?_
    change (1 : Points H (Adele k F)).ofConv b v ∈ v.completionPlace.integers
    rwa [← Points.toLocal_ofConv_apply, map_one, AlgHom.convOne_apply]
  -- at each of the other places the standard subgroup is open
  have hT' : ∀ᶠ v : Place k F in cofinite, ∀ b ∈ T,
      algebraMap F v.Completion (Coalgebra.counit (R := F) b) ∈ v.completionPlace.integers :=
    (eventually_all_finset T).2 fun b _ ↦ by
      simpa only [Place.algebraMap_completion] using Adele.eventually_mem_integers k F _
  have h₂ := (eventually_all_finite (hT.and hT')).2 fun v _ ↦ ((P.isOpen_standardSubgroup v).preimage
    (Points.continuous_toLocal H v)).mem_nhds (x := 1) (by simp)
  filter_upwards [h₁, h₂] with h h₁ h₂
  refine ⟨fun v _ ↦ ?_, fun v hv ↦ absurd (Set.mem_univ v) hv⟩
  by_cases hv : v ∈ {v | (∀ h : Points H v.Completion, h ∈ P.standardSubgroup v ↔
      ∀ b ∈ T, h.ofConv b ∈ v.completionPlace.integers) ∧
        ∀ b ∈ T, algebraMap F v.Completion (Coalgebra.counit (R := F) b) ∈ v.completionPlace.integers}
  · exact (hv.1 _).2 fun b hb ↦ by simpa using h₁ b hb v (hv.2 b hb)
  · exact h₂ v hv

end Functoriality.PinnedForm
