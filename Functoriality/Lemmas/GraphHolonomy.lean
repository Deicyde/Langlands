/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Rank
public import TauCeti.Combinatorics.Graph.Serre.OfEnds
public import TauCeti.Combinatorics.Graph.Serre.Path.Group
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.GroupTheory.GraphOfGroups.Rank
import TauCeti.GroupTheory.Rank

/-!
# The holonomy of a labelled graph

Let `Λ` be a directed multigraph with vertices `V`, edges `R` and ends `src tgt : R → V`; loops and parallel edges are
allowed. Labels `d : R → G` in a group `G` describe a local system on `Λ` with a frame at every vertex: the transport
along an edge `e` is the left multiplication by `d e`, from the fibre at `src e` to the fibre at `tgt e`. The transports
along the closed paths at a vertex `v` form a subgroup of `G`, the range of the holonomy homomorphism `graphHolonomy`
on the fundamental group `TauCeti.SerreGraph.PathGroup` of the graph. The main results for connected graphs are

* `range_graphHolonomy_frame`: a change of frames `c : V → G` replaces the labels by `c (tgt e) * d e * (c (src e))⁻¹`
  and conjugates the holonomy group at `v` by `c v`;
* `exists_frame_eq_one`: for a spanning tree `T` there is a change of frames that makes the labels trivial on `T`;
* `range_graphHolonomy_eq_closure`: if the labels are trivial on `T`, then they generate the holonomy group;
* `exists_range_graphHolonomy_eq`: if `D` is a subgroup of `G` with minimal number of generators `r(D)` and
  `r(D) + |V| ≤ |R| + 1`, then `D` is the holonomy group of labels that are trivial on `T` and have exactly `r(D)`
  nontrivial values;
* `exists_range_graphHolonomy_eq_map_conj_iff`: labels whose holonomy group is conjugate to `D` exist if and only if
  `r(D) + |V| ≤ |R| + 1`, that is, `r(D)` is at most the first Betti number `|R| - |V| + 1` of the graph.

These are used for Theorem 14.1. There `Λ` is the dual graph of a nodal curve, whose edges are the nodes, `G` is a
subgroup of `S₃`, and the labels glue trivial torsors on the components of the normalization. For subgroups of `S₃` the
numbers `r(D)` are computed in `rank_of_injective_perm`, and `exists_range_graphHolonomy_eq_top_of_card_eq_three` gives
the group `S₃` with two nontrivial labels, a transposition and a three-cycle.

*Proof.* The transports along the paths of `T` from a base vertex are the change of frames that trivializes the labels
on `T`. If the labels are trivial on `T`, then the label of an edge is the transport along the loop through this edge
and `T`. The fundamental group is free of rank `|R| - |V| + 1`, the number of the edges outside `T`; this is a theorem
of TauCeti. So the holonomy group has at most as many generators, and arbitrary labels outside `T` are possible.
-/

@[expose] public section

open TauCeti TauCeti.SerreGraph

namespace Functoriality

/-! ### Labelled Serre graphs -/

section SerreGraph

variable {G : Type*} [Group G] {Γ : SerreGraph} {wt : Γ.E → G} (hwt : ∀ e, wt (Γ.rev e) = (wt e)⁻¹)

/-- A change of frames `c` conjugates the holonomy of a closed path at `v` by `c v`. -/
private theorem lift_frame {wt' : Γ.E → G} (hwt' : ∀ e, wt' (Γ.rev e) = (wt' e)⁻¹) {c : Γ.V → G}
    (hc : ∀ e, wt' e = c (Γ.src e) * wt e * (c (Γ.tgt e))⁻¹) {v : Γ.V} (x : PathGroup Γ v) :
    PathGroup.lift wt' hwt' x = c v * PathGroup.lift wt hwt x * (c v)⁻¹ := by
  induction x using PathGroup.induction_on with
  | h p =>
    have key := Quiver.Path.weight_inv_mul_mul (fun a ↦ (c a)⁻¹) (fun {a b : Γ.V} (e : a ⟶ b) ↦ wt e.val) p
    simp only [inv_inv] at key
    rw [PathGroup.lift_ofPath, PathGroup.lift_ofPath, ← key]
    refine Quiver.Path.weight_congr ?_ p
    rintro a b ⟨e, rfl, rfl⟩
    simp [hc]

/-- For a spanning tree `T` and a vertex `v` there is a change of frames that replaces the label of every dart by the
holonomy of the loop at `v` through this dart and the tree. -/
private theorem exists_frame (T : Γ.SpanningTree) (v : Γ.V) :
    ∃ c : Γ.V → G, c v = 1 ∧
      ∀ e, c (Γ.src e) * wt e * (c (Γ.tgt e))⁻¹ = PathGroup.lift wt hwt (T.loop v e) := by
  -- The frame at a vertex is transported from `v` along the tree.
  refine ⟨fun a ↦ (T.path v a).weight (fun {a b : Γ.V} (e : a ⟶ b) ↦ wt e.val), by simp, fun e ↦ ?_⟩
  have h := T.weight_path_mul_weight_path (wt := wt) (fun e _ ↦ hwt e) v (Γ.tgt e) v
  rw [T.path_self, Quiver.Path.weight_nil] at h
  rw [T.loop_def, PathGroup.lift_ofPath, Quiver.Path.weight_comp, Quiver.Path.weight_cons, Γ.dart_val,
    eq_inv_of_mul_eq_one_right h]

/-- If the labels are trivial on a spanning tree, then the holonomy of the loop through a dart and the tree is the label
of the dart. -/
private theorem lift_loop (T : Γ.SpanningTree) (hT : ∀ e ∈ T.darts, wt e = 1) (v : Γ.V) (e : Γ.E) :
    PathGroup.lift wt hwt (T.loop v e) = wt e := by
  rw [T.loop_def, PathGroup.lift_ofPath, Quiver.Path.weight_comp, Quiver.Path.weight_cons, Γ.dart_val,
    T.weight_path_eq_one hT, T.weight_path_eq_one hT, one_mul, mul_one]

end SerreGraph

/-! ### The holonomy homomorphism -/

variable {V R G : Type*} [Group G]

/-- The transport along a dart of a directed multigraph with labels `d` of the edges: the label `d e` for the dart
`(e, true)`, which runs along the edge `e`, and its inverse for the dart `(e, false)`, which runs backwards. -/
def dartLabel (d : R → G) (x : R × Bool) : G := bif x.2 then d x.1 else (d x.1)⁻¹

/-- The transport along the dart that runs along the edge `e` is the label of `e`. -/
@[simp] theorem dartLabel_true (d : R → G) (e : R) : dartLabel d (e, true) = d e := rfl

/-- The transport along the dart that runs backwards along the edge `e` is the inverse of the label of `e`. -/
@[simp] theorem dartLabel_false (d : R → G) (e : R) : dartLabel d (e, false) = (d e)⁻¹ := rfl

/-- **The holonomy homomorphism** at the vertex `v` of a directed multigraph with ends `src tgt : R → V` and labels
`d : R → G` of the edges. The transport along a path is the product of the labels `dartLabel d` of its darts from right
to left. The holonomy of a closed path at `v` is the inverse of the transport along this path, so that it is a
homomorphism on the fundamental group, where paths are composed from left to right (`graphHolonomy_ofPath`). -/
noncomputable def graphHolonomy (src tgt : R → V) (d : R → G) (v : V) : PathGroup (ofEnds src tgt) v →* G :=
  PathGroup.lift (Γ := ofEnds src tgt) (fun x ↦ (dartLabel d x)⁻¹) (by rintro ⟨e, _ | _⟩ <;> simp)

variable {src tgt : R → V} {d : R → G} {v : V}

/-- The holonomy of a closed path is the inverse of the transport along this path, the product of the labels of its
darts from right to left. -/
theorem graphHolonomy_ofPath (p : (ofEnds src tgt).Path v v) :
    graphHolonomy src tgt d v (PathGroup.ofPath p) =
      (((Path.darts (ofEnds src tgt) p).reverse.map (dartLabel d)).prod)⁻¹ := by
  rw [graphHolonomy, PathGroup.lift_ofPath,
    Path.weight_eq_prod_map_darts (ofEnds src tgt) (fun x ↦ (dartLabel d x)⁻¹), List.prod_inv_reverse]
  simp [Function.comp_def]

/-- The holonomy group at `v`, the range of the holonomy homomorphism, consists of the transports along the closed paths
at `v`. -/
theorem mem_range_graphHolonomy_iff {g : G} :
    g ∈ (graphHolonomy src tgt d v).range ↔
      ∃ p : (ofEnds src tgt).Path v v, ((Path.darts (ofEnds src tgt) p).reverse.map (dartLabel d)).prod = g := by
  rw [← inv_mem_iff]
  constructor
  · rintro ⟨x, hx⟩
    induction x using PathGroup.induction_on with
    | h p => exact ⟨p, by rwa [graphHolonomy_ofPath, inv_inj] at hx⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, graphHolonomy_ofPath p⟩

/-! ### Changes of frames -/

/-- A change of frames `c` replaces the label `d e` by `c (tgt e) * d e * (c (src e))⁻¹` and conjugates the holonomy
homomorphism at the vertex `v` by `c v`. -/
theorem graphHolonomy_frame (c : V → G) :
    graphHolonomy src tgt (fun e ↦ c (tgt e) * d e * (c (src e))⁻¹) v =
      (MulAut.conj (c v)).toMonoidHom.comp (graphHolonomy src tgt d v) := by
  ext x
  refine lift_frame (Γ := ofEnds src tgt) _ _ (c := c) ?_ x
  rintro ⟨e, _ | _⟩ <;> simp [mul_assoc]

/-- A change of frames `c` replaces the label `d e` by `c (tgt e) * d e * (c (src e))⁻¹` and conjugates the holonomy
group at the vertex `v` by `c v`. -/
theorem range_graphHolonomy_frame (c : V → G) :
    (graphHolonomy src tgt (fun e ↦ c (tgt e) * d e * (c (src e))⁻¹) v).range =
      (graphHolonomy src tgt d v).range.map (MulAut.conj (c v)).toMonoidHom := by
  rw [graphHolonomy_frame, MonoidHom.range_comp]

/-- **Trivialization along a spanning tree.** For a spanning tree `T` and a vertex `v` there is a change of frames that
does not change the frame at `v`, such that the new labels are trivial on `T` and all of them lie in the holonomy group
at `v`. -/
theorem exists_frame_eq_one (T : (ofEnds src tgt).SpanningTree) (d : R → G) (v : V) :
    ∃ c : V → G, c v = 1 ∧ (∀ e, (e, true) ∈ T.darts → c (tgt e) * d e * (c (src e))⁻¹ = 1) ∧
      ∀ e, c (tgt e) * d e * (c (src e))⁻¹ ∈ (graphHolonomy src tgt d v).range := by
  obtain ⟨c, hcv, hc⟩ := exists_frame (Γ := ofEnds src tgt) (wt := fun x ↦ (dartLabel d x)⁻¹)
    (by rintro ⟨e, _ | _⟩ <;> simp) T v
  have key (e : R) : c (tgt e) * d e * (c (src e))⁻¹ = (graphHolonomy src tgt d v (T.loop v (e, true)))⁻¹ := by
    rw [graphHolonomy, ← hc]
    simp [mul_assoc]
  refine ⟨c, hcv, fun e he ↦ ?_, fun e ↦ ?_⟩
  · rw [key, T.loop_eq_one v he, map_one, inv_one]
  · rw [key]
    exact inv_mem ⟨_, rfl⟩

/-- If the labels are trivial on a spanning tree, then the holonomy group at every vertex is the group generated by the
labels. -/
theorem range_graphHolonomy_eq_closure (T : (ofEnds src tgt).SpanningTree) (hd : ∀ e, (e, true) ∈ T.darts → d e = 1)
    (v : V) : (graphHolonomy src tgt d v).range = Subgroup.closure (Set.range d) := by
  refine le_antisymm (fun g hg ↦ ?_) ((Subgroup.closure_le _).2 ?_)
  · -- The transport along a closed path is a product of labels and of their inverses.
    obtain ⟨p, rfl⟩ := mem_range_graphHolonomy_iff.1 hg
    refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
    obtain ⟨⟨e, _ | _⟩, -, rfl⟩ := List.mem_map.1 hy
    · exact inv_mem (Subgroup.subset_closure ⟨e, rfl⟩)
    · exact Subgroup.subset_closure ⟨e, rfl⟩
  · -- The label of an edge is the transport along the loop through this edge and the tree.
    rintro _ ⟨e, rfl⟩
    refine inv_mem_iff.1 ⟨T.loop v (e, true), lift_loop (Γ := ofEnds src tgt) _ T ?_ v (e, true)⟩
    rintro ⟨e, _ | _⟩ he
    · simp [hd e (T.rev_mem _ he)]
    · simp [hd e he]

/-- The holonomy groups at two vertices of a connected graph are conjugate. -/
theorem exists_range_graphHolonomy_eq_map_conj (h : (ofEnds src tgt).Connected) (d : R → G) (v w : V) :
    ∃ g : G, (graphHolonomy src tgt d w).range =
      (graphHolonomy src tgt d v).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨T⟩ := (ofEnds src tgt).exists_spanningTree h
  obtain ⟨c, hcw, hc, -⟩ := exists_frame_eq_one T d w
  have hw := range_graphHolonomy_frame (src := src) (tgt := tgt) (d := d) (v := w) c
  rw [range_graphHolonomy_eq_closure T hc, ← range_graphHolonomy_eq_closure T hc v, range_graphHolonomy_frame, hcw,
    map_one] at hw
  exact ⟨c v, by rw [hw]; exact (Subgroup.map_id _).symm⟩

/-! ### Labels with a given holonomy group -/

section Finite

variable [Finite R]

/-- The holonomy group of a connected graph with vertices `V` and finitely many edges `R` is generated by
`|R| - |V| + 1` elements. -/
theorem rank_range_graphHolonomy_add_card_le (h : (ofEnds src tgt).Connected) (d : R → G) (v : V)
    [Group.FG (graphHolonomy src tgt d v).range] :
    Group.rank (graphHolonomy src tgt d v).range + Nat.card V ≤ Nat.card R + 1 := by
  obtain ⟨T⟩ := (ofEnds src tgt).exists_spanningTree h
  have hO := isOrientation_ofEndsPositive src tgt
  have := h.fg_pathGroup v
  have : Finite (ofEndsPositive (E := R)) := .of_equiv R ofEndsPositiveEquiv
  rw [Nat.card_congr (ofEndsPositiveEquiv (E := R)), ← T.card_diff_add_card hO, ← T.rank_pathGroup v hO]
  gcongr
  exact Group.rank_range_le

/-- **Labels with prescribed nontrivial values.** Let `T` be a spanning tree of a graph with vertices `V` and finitely
many edges `R`, and let `S` be a finite set of nontrivial elements of a group with `|S| ≤ |R| - |V| + 1`. Then there are
labels that are trivial on `T`, take every value in `S` exactly once and have no other nontrivial values. Their
holonomy group at every vertex is the group generated by `S`. -/
theorem exists_range_graphHolonomy_eq_closure (T : (ofEnds src tgt).SpanningTree) {S : Set G} (hS : S.Finite)
    (h1 : 1 ∉ S) (h : S.ncard + Nat.card V ≤ Nat.card R + 1) :
    ∃ d : R → G, (∀ e, (e, true) ∈ T.darts → d e = 1) ∧ Set.BijOn d {e | d e ≠ 1} S ∧
      ∀ v, (graphHolonomy src tgt d v).range = Subgroup.closure S := by
  classical
  -- There are at least as many edges outside the tree as elements of `S`.
  have hcard : S.ncard ≤ {e : R | (e, true) ∉ T.darts}.ncard := by
    have : Finite (ofEndsPositive (E := R)) := .of_equiv R ofEndsPositiveEquiv
    have key := T.card_diff_add_card (isOrientation_ofEndsPositive src tgt)
    have himage : (fun e : R ↦ (e, true)) '' {e | (e, true) ∉ T.darts} = ofEndsPositive \ T.darts := by
      ext ⟨e, b⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_sdiff, mem_ofEndsPositive_iff]
      grind
    rw [← Set.ncard_image_of_injective {e : R | (e, true) ∉ T.darts} (Prod.mk_left_injective true), himage]
    rw [Nat.card_congr (ofEndsPositiveEquiv (E := R)), ← key] at h
    exact Nat.le_of_add_le_add_right h
  -- Choose some of these edges and a bijection from them to `S`.
  obtain ⟨N, hN, hNS⟩ := Set.exists_subset_card_eq hcard
  obtain ⟨f, hf⟩ := (Set.toFinite N).exists_bijOn_of_encard_eq (t := S)
    (by rw [← (Set.toFinite N).cast_ncard_eq, ← hS.cast_ncard_eq, hNS])
  have hd : {e | N.mulIndicator f e ≠ 1} = N := by
    ext e
    by_cases he : e ∈ N
    · simpa [he] using fun h : f e = 1 ↦ h1 (h ▸ hf.mapsTo he)
    · simp [he]
  have hT (e : R) (he : (e, true) ∈ T.darts) : N.mulIndicator f e = 1 :=
    Set.mulIndicator_of_notMem (fun h ↦ hN h he) _
  have hbij : Set.BijOn (N.mulIndicator f) N S := hf.congr fun e he ↦ (Set.mulIndicator_of_mem he f).symm
  refine ⟨N.mulIndicator f, hT, by rwa [hd], fun v ↦ ?_⟩
  rw [range_graphHolonomy_eq_closure T hT]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
  · rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ N
    · exact Subgroup.subset_closure (hbij.mapsTo he)
    · rw [Set.mulIndicator_of_notMem he]
      exact one_mem _
  · rw [← hbij.image_eq]
    exact Set.image_subset_range _ _

/-- **Labels with a given holonomy group.** Let `T` be a spanning tree of a graph with vertices `V` and finitely many
edges `R`, and let `D` be a subgroup of a group with minimal number of generators `r(D) ≤ |R| - |V| + 1`. Then there are
labels that are trivial on `T` and have exactly `r(D)` nontrivial values, such that the holonomy group at every vertex
is `D`. -/
theorem exists_range_graphHolonomy_eq (T : (ofEnds src tgt).SpanningTree) (D : Subgroup G) [Group.FG D]
    (h : Group.rank D + Nat.card V ≤ Nat.card R + 1) :
    ∃ d : R → G, (∀ e, (e, true) ∈ T.darts → d e = 1) ∧ {e | d e ≠ 1}.ncard = Group.rank D ∧
      ∀ v, (graphHolonomy src tgt d v).range = D := by
  classical
  -- A generating set of minimal cardinality does not contain the identity.
  obtain ⟨S, hSc, hS⟩ := Group.rank_spec D
  have h1 : 1 ∉ S := fun h1 ↦ by
    have := Group.rank_le (S := S.erase 1) (by rw [Finset.coe_erase, Subgroup.closure_sdiff_one, hS])
    have := Finset.card_erase_lt_of_mem h1
    omega
  have hSD : Subgroup.closure (Subtype.val '' (S : Set D)) = D := by
    rw [← D.coe_subtype, ← MonoidHom.map_closure, hS, ← MonoidHom.range_eq_map, D.range_subtype]
  have hcard : (Subtype.val '' (S : Set D)).ncard = Group.rank D := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hSc]
  obtain ⟨d, hdT, hd, hdr⟩ := exists_range_graphHolonomy_eq_closure T (S.finite_toSet.image Subtype.val)
    (by simpa using h1) (hcard ▸ h)
  exact ⟨d, hdT, by rw [← hcard, ← hd.image_eq, hd.injOn.ncard_image], fun v ↦ (hdr v).trans hSD⟩

/-- **The holonomy groups of a graph.** Let `D` be a finitely generated subgroup of a group `G`. A connected graph with
vertices `V` and finitely many edges `R` has labels in `G` whose holonomy group at the vertex `v` is conjugate to `D` if
and only if the minimal number of generators of `D` is at most the first Betti number `|R| - |V| + 1` of the graph. -/
theorem exists_range_graphHolonomy_eq_map_conj_iff (h : (ofEnds src tgt).Connected) (v : V) (D : Subgroup G)
    [Group.FG D] :
    (∃ (d : R → G) (g : G), (graphHolonomy src tgt d v).range = D.map (MulAut.conj g).toMonoidHom) ↔
      Group.rank D + Nat.card V ≤ Nat.card R + 1 := by
  constructor
  · rintro ⟨d, g, hd⟩
    have e : D ≃* (graphHolonomy src tgt d v).range :=
      (D.equivMapOfInjective _ (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hd.symm)
    have : Group.FG (graphHolonomy src tgt d v).range := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    rw [Group.rank_congr e]
    exact rank_range_graphHolonomy_add_card_le h d v
  · intro hD
    obtain ⟨T⟩ := (ofEnds src tgt).exists_spanningTree h
    obtain ⟨d, -, -, hd⟩ := exists_range_graphHolonomy_eq T D hD
    exact ⟨d, 1, by rw [hd, map_one]; exact D.map_id.symm⟩

end Finite

/-! ### Subgroups of the symmetric group on three letters -/

/-- A finitely generated group is cyclic if and only if its minimal number of generators is at most one. -/
theorem rank_le_one_iff_isCyclic [Group.FG G] : Group.rank G ≤ 1 ↔ IsCyclic G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Group.rank_le_one_of_isCyclic G⟩
  obtain ⟨S, hS, hS'⟩ := Group.rank_spec G
  obtain ⟨g, hg⟩ := (Finset.card_le_one_iff_subset_singleton (s := S)).1 (hS.trans_le h)
  refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, top_unique ?_⟩
  rw [Subgroup.zpowers_eq_closure, ← hS']
  exact Subgroup.closure_mono (by exact_mod_cast hg)

section Perm

variable {α : Type*}

/-- A three-cycle and a transposition generate the group of permutations of three letters. -/
private theorem closure_pair_eq_top [Fintype α] [DecidableEq α] (hα : Fintype.card α = 3) {σ τ : Equiv.Perm α}
    (hσ : σ.IsThreeCycle) (hτ : τ.IsSwap) : Subgroup.closure {σ, τ} = ⊤ :=
  Equiv.Perm.closure_prime_cycle_swap (hα ▸ Nat.prime_three) hσ.isCycle
    (Finset.eq_univ_of_card _ (by rw [hσ.card_supportFinset, hα])) hτ

/-- **Labels with holonomy group `S₃`.** Let `T` be a spanning tree of a graph with vertices `V` and finitely many edges
`R`, whose first Betti number `|R| - |V| + 1` is at least two, and let `σ` be a three-cycle and `τ` a transposition of
three letters. Then there are labels in the group of permutations of the three letters with exactly two nontrivial
values, `σ` and `τ`, which are trivial on `T` and whose holonomy group at every vertex is the whole group. -/
theorem exists_range_graphHolonomy_eq_top_of_card_eq_three [Finite R] (T : (ofEnds src tgt).SpanningTree) [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 3) {σ τ : Equiv.Perm α} (hσ : σ.IsThreeCycle) (hτ : τ.IsSwap)
    (h : 2 + Nat.card V ≤ Nat.card R + 1) :
    ∃ d : R → Equiv.Perm α, (∀ e, (e, true) ∈ T.darts → d e = 1) ∧ Set.BijOn d {e | d e ≠ 1} {σ, τ} ∧
      ∀ v, (graphHolonomy src tgt d v).range = ⊤ := by
  have h1 : (1 : Equiv.Perm α) ∉ ({σ, τ} : Set (Equiv.Perm α)) := by
    rintro (h | h)
    · exact hσ.ne_one h.symm
    · obtain ⟨a, b, hab, rfl⟩ := hτ
      exact hab (Equiv.swap_eq_one_iff.1 h.symm)
  rw [← closure_pair_eq_top hα hσ hτ]
  exact exists_range_graphHolonomy_eq_closure T (Set.toFinite _) h1
    ((Nat.add_le_add_right (Set.ncard_insert_le _ _ |>.trans (by simp)) _).trans h)

/-- The minimal number of generators of the group of permutations of three letters is two. -/
private theorem rank_perm_of_card_eq_three [Finite α] (hα : Nat.card α = 3) : Group.rank (Equiv.Perm α) = 2 := by
  classical
  have := Fintype.ofFinite α
  have hα' : Fintype.card α = 3 := by rw [← hα, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := Finset.card_eq_three.1 (Finset.card_univ.trans hα')
    refine (Group.rank_le (S := {Equiv.swap a b * Equiv.swap a c, Equiv.swap a b}) ?_).trans Finset.card_le_two
    rw [Finset.coe_pair]
    exact closure_pair_eq_top hα' (Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc) ⟨a, b, hab, rfl⟩
  · by_contra! h
    have := Equiv.Perm.isCyclic_iff_card_le_two.1 (rank_le_one_iff_isCyclic.1 (Nat.le_of_lt_succ h))
    omega

/-- **The number of generators of a subgroup of `S₃`.** Let `D` be a group with an injective homomorphism to the group
of permutations of three letters. Then `D` has order one, two, three or six, and its minimal number of generators is
zero, one, one or two, respectively. -/
theorem rank_of_injective_perm [Finite α] (hα : Nat.card α = 3) {D : Type*} [Group D] [Group.FG D]
    {f : D →* Equiv.Perm α} (hf : Function.Injective f) :
    Nat.card D = 1 ∧ Group.rank D = 0 ∨ Nat.card D = 2 ∧ Group.rank D = 1 ∨ Nat.card D = 3 ∧ Group.rank D = 1 ∨
      Nat.card D = 6 ∧ Group.rank D = 2 := by
  have : Finite D := .of_injective f hf
  have h6 : Nat.card (Equiv.Perm α) = 6 := by rw [Nat.card_perm, hα]; rfl
  have h0 : Group.rank D = 0 ↔ Nat.card D = 1 := by
    have := Nat.card_pos (α := D)
    rw [Group.rank_eq_zero_iff, ← Finite.card_le_one_iff_subsingleton]
    omega
  -- The groups of order two and three are cyclic.
  have h1 (h : Nat.card D = 2 ∨ Nat.card D = 3) : Group.rank D ≤ 1 := by
    refine rank_le_one_iff_isCyclic.2 ?_
    rcases h with h | h
    · exact isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) h
    · exact isCyclic_of_prime_card (hp := ⟨Nat.prime_three⟩) h
  -- A subgroup of order six is everything.
  have h2 (h : Nat.card D = 6) : Group.rank D = 2 := by
    rw [← rank_perm_of_card_eq_three hα]
    exact Group.rank_congr (.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, h.trans h6.symm⟩))
  have hD : Nat.card D ∈ Nat.divisors 6 :=
    Nat.mem_divisors.2 ⟨h6 ▸ Subgroup.card_dvd_of_injective f hf, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at hD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  omega

end Perm

end Functoriality
