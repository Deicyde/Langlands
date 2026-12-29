/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient

/-!
# Character lattices of groups with enlarged centre

Let `G` be a simply connected group with weight lattice `P` and root lattice `Q ⊆ P`, and let `Z` be a torus with
character lattice `N`. The centre `Z(G)` has character group `P / Q`, so a homomorphism `Z(G) → Z` is given by a
homomorphism `N → P / Q`; choose a lift `f : N → P`. Embed `Z(G)` antidiagonally into `G × Z`. The maximal torus of the
quotient `(G × Z) / Z(G)` has the character lattice `{(w, m) ∈ P × N | w - f m ∈ Q}`.

The first part studies this lattice for arbitrary modules (`Functoriality.enlargedLattice`): it is the direct sum of
`Q × 0` and of the graph of `f`, its quotient by `Q × 0` is `N`, its quotient by the graph of `f` is `Q`, and it
maps onto `P` if `Q` and `f N` generate `P`. In terms of `J = (G × Z) / Z(G)`: the centre of `J` is a torus with
character lattice `N`; the characters `(f m, m)` cut out a subtorus on which the simple roots are a basis of the
characters; and the derived group of `J` is simply connected if `Q` and `f N` generate `P`.

The second part takes for `P` and `Q` the lattices of a Cartan matrix and for `f` a family of fundamental weights
(`Functoriality.nodeLattice`). It gives a basis, the simple coroots in the dual basis, and the action of the
diagram symmetries, which permute the basis.

The file `Functoriality.Lemmas.CharacterLattices` applies this to the two groups that occur in the paper. The results
are used for Theorems 12.6, 17.1 and 26.6.

A weight is given by its pairings with the simple coroots, so `P` is `B → ℤ` for the set `B` of nodes, the
fundamental weights are the unit vectors, and the simple root `α_i` is the row `i` of the Cartan matrix `A`, with
`A i j = ⟨α_i, α_j^∨⟩`.
-/

@[expose] public section

namespace Functoriality

open Matrix Module

/-! ### The lattice for arbitrary modules -/

section EnlargedLattice

variable {R P N ι κ : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
  (Q : Submodule R P) (f : N →ₗ[R] P)

/-- The module of all pairs `(w, m)` in `P × N` such that `w - f m` lies in `Q`, for a submodule `Q` of `P` and a
linear map `f : N → P`. If `P` and `Q` are the weight lattice and the root lattice of a simply connected group `G`
and `N` is the character lattice of a torus `Z`, this is the character lattice of the maximal torus of
`(G × Z) / Z(G)`, where `Z(G)` is embedded antidiagonally by the homomorphism `Z(G) → Z` that `f` induces. -/
def enlargedLattice : Submodule R (P × N) :=
  Q.comap (LinearMap.fst R P N - f ∘ₗ LinearMap.snd R P N)

variable {Q f} in
/-- The defining condition of the enlarged lattice. -/
@[simp]
theorem mem_enlargedLattice {x : P × N} : x ∈ enlargedLattice Q f ↔ x.1 - f x.2 ∈ Q :=
  Iff.rfl

/-- The enlarged lattice is the direct sum of `Q` and `N`: the map `(q, m) ↦ (q + f m, m)` is an isomorphism. -/
def enlargedLatticeEquiv : (Q × N) ≃ₗ[R] enlargedLattice Q f where
  toFun x := ⟨(x.1 + f x.2, x.2), by simp⟩
  map_add' x y := by ext <;> simp [add_add_add_comm]
  map_smul' r x := by ext <;> simp
  invFun y := (⟨y.1.1 - f y.1.2, y.2⟩, y.1.2)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp

/-- The formula for the isomorphism of `Q × N` with the enlarged lattice. -/
@[simp]
theorem coe_enlargedLatticeEquiv (x : Q × N) :
    (enlargedLatticeEquiv Q f x : P × N) = (x.1 + f x.2, x.2) :=
  rfl

/-- The basis of the enlarged lattice that consists of the pairs `(b i, 0)` for a basis `b` of `Q` and of the pairs
`(f (c k), c k)` for a basis `c` of `N`. -/
noncomputable def enlargedLatticeBasis (b : Basis ι R Q) (c : Basis κ R N) :
    Basis (ι ⊕ κ) R (enlargedLattice Q f) :=
  (b.prod c).map (enlargedLatticeEquiv Q f)

/-- The elements of the first kind in the basis of the enlarged lattice are the pairs `(b i, 0)`. -/
@[simp]
theorem coe_enlargedLatticeBasis_inl (b : Basis ι R Q) (c : Basis κ R N) (i : ι) :
    (enlargedLatticeBasis Q f b c (.inl i) : P × N) = ((b i : P), 0) := by
  simp [enlargedLatticeBasis]

/-- The elements of the second kind in the basis of the enlarged lattice are the pairs `(f (c k), c k)`. -/
@[simp]
theorem coe_enlargedLatticeBasis_inr (b : Basis ι R Q) (c : Basis κ R N) (k : κ) :
    (enlargedLatticeBasis Q f b c (.inr k) : P × N) = (f (c k), c k) := by
  simp [enlargedLatticeBasis]

/-- The enlarged lattice is the sum of `Q × 0` and of the module of all pairs `(f m, m)`. The sum is direct by
`Functoriality.disjoint_prod_bot_range`. -/
theorem enlargedLattice_eq_sup : enlargedLattice Q f = Q.prod ⊥ ⊔ LinearMap.range (f.prod .id) := by
  ext x
  refine ⟨fun hx ↦ Submodule.mem_sup.2 ⟨(x.1 - f x.2, 0), ⟨hx, rfl⟩, _, ⟨x.2, rfl⟩, by simp⟩, fun hx ↦ ?_⟩
  obtain ⟨y, ⟨hy, hy₂⟩, _, ⟨m, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  obtain hy₂ : y.2 = 0 := hy₂
  simpa [hy₂] using hy

/-- The submodules `Q × 0` and `{(f m, m)}` of `P × N` have intersection zero. -/
theorem disjoint_prod_bot_range : Disjoint (Q.prod (⊥ : Submodule R N)) (LinearMap.range (f.prod .id)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨-, h⟩ ⟨m, rfl⟩
  obtain rfl : m = 0 := h
  simp

variable {Q f} in
/-- The enlarged lattice depends only on `f` modulo `Q`. -/
theorem enlargedLattice_congr {g : N →ₗ[R] P} (h : ∀ m, f m - g m ∈ Q) :
    enlargedLattice Q f = enlargedLattice Q g := by
  ext x
  rw [mem_enlargedLattice, mem_enlargedLattice, ← Q.add_mem_iff_left (h x.2)]
  abel_nf

/-- The image of the enlarged lattice in `P` is generated by `Q` and the image of `f`. -/
theorem map_fst_enlargedLattice :
    (enlargedLattice Q f).map (LinearMap.fst R P N) = Q ⊔ LinearMap.range f := by
  ext w
  simp only [Submodule.mem_map, mem_enlargedLattice, LinearMap.fst_apply, Prod.exists, exists_and_right,
    exists_eq_right, Submodule.mem_sup, LinearMap.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨_, hm, m, sub_add_cancel _ _⟩, fun ⟨q, hq, m, h⟩ ↦ ⟨m, by simpa [← h]⟩⟩

/-- The quotient of the enlarged lattice by `Q × 0` is isomorphic to `N`, by the second projection. -/
noncomputable def enlargedLatticeQuotientEquiv :
    (enlargedLattice Q f ⧸ (Q.prod ⊥).submoduleOf (enlargedLattice Q f)) ≃ₗ[R] N :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker (LinearMap.snd R P N ∘ₗ (enlargedLattice Q f).subtype)) <| by
      ext ⟨⟨w, m⟩, h⟩
      suffices m = 0 → w ∈ Q by simpa [Submodule.submoduleOf]
      rintro rfl
      simpa using h) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ fun m ↦ ⟨enlargedLatticeEquiv Q f (0, m), rfl⟩

/-- The isomorphism of the quotient by `Q × 0` with `N` maps the class of `(w, m)` to `m`. -/
@[simp]
theorem enlargedLatticeQuotientEquiv_mk (x : enlargedLattice Q f) :
    enlargedLatticeQuotientEquiv Q f (Submodule.Quotient.mk x) = (x : P × N).2 :=
  rfl

/-- The quotient of the enlarged lattice by its submodule of all pairs `(f m, m)` is isomorphic to `Q`, by the map
`(w, m) ↦ w - f m`. -/
noncomputable def enlargedLatticeQuotientGraphEquiv :
    (enlargedLattice Q f ⧸ (LinearMap.range (f.prod .id)).submoduleOf (enlargedLattice Q f)) ≃ₗ[R] Q :=
  (Submodule.quotEquivOfEq _
      (LinearMap.ker (LinearMap.fst R Q N ∘ₗ (enlargedLatticeEquiv Q f).symm.toLinearMap)) <| by
      ext x
      rw [LinearMap.mem_ker, ← Subtype.coe_inj]
      change (x : P × N) ∈ LinearMap.range (f.prod .id) ↔ (x : P × N).1 - f (x : P × N).2 = 0
      rw [sub_eq_zero]
      exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ rfl, fun h ↦ ⟨(x : P × N).2, Prod.ext h.symm rfl⟩⟩) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ fun q ↦ ⟨enlargedLatticeEquiv Q f (q, 0), by simp⟩

/-- The isomorphism of the quotient by the graph of `f` with `Q` maps the class of `(w, m)` to `w - f m`. -/
@[simp]
theorem coe_enlargedLatticeQuotientGraphEquiv_mk (x : enlargedLattice Q f) :
    (enlargedLatticeQuotientGraphEquiv Q f (Submodule.Quotient.mk x) : P) =
      (x : P × N).1 - f (x : P × N).2 :=
  rfl

variable {Q f} in
/-- Automorphisms `φ` of `P` and `ψ` of `N` preserve the enlarged lattice if `φ` preserves `Q` and `f` is
equivariant modulo `Q`. -/
theorem map_prodCongr_enlargedLattice (φ : P ≃ₗ[R] P) (ψ : N ≃ₗ[R] N) (hφ : Q.map φ.toLinearMap = Q)
    (h : ∀ m, φ (f m) - f (ψ m) ∈ Q) :
    (enlargedLattice Q f).map (φ.prodCongr ψ).toLinearMap = enlargedLattice Q f := by
  ext x
  obtain ⟨y, rfl⟩ := (φ.prodCongr ψ).surjective x
  have hy : φ y.1 - f (ψ y.2) = φ (y.1 - f y.2) + (φ (f y.2) - f (ψ y.2)) := by
    rw [map_sub]
    abel
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_enlargedLattice, mem_enlargedLattice,
    LinearEquiv.prodCongr_apply, hy, Q.add_mem_iff_left (h y.2)]
  conv_rhs => rw [← hφ]
  simp

end EnlargedLattice

/-! ### Root lattice, weight lattice and families of fundamental weights -/

section CartanMatrix

variable {B κ : Type*}

/-- The root lattice of a Cartan matrix `A`, as a subgroup of the weight lattice `B → ℤ` in the coordinates of the
fundamental weights: it is generated by the rows `A i = (⟨α_i, α_j^∨⟩)_j`, which are the simple roots. -/
def rootLattice (A : Matrix B B ℤ) : Submodule ℤ (B → ℤ) :=
  Submodule.span ℤ (Set.range A.row)

/-- For a Dynkin type this is the lattice generated by the roots of the simply connected root datum. -/
theorem rootLattice_cartanMatrix (t : TauCeti.DynkinType) (ht : t.Valid) :
    rootLattice t.cartanMatrix = (t.simplyConnectedRootDatum ht).rootSpan ℤ := by
  rw [rootLattice, RootPairing.rootSpan, ← (t.simplyConnectedBase ht).span_int_root_support, Set.image_eq_range,
    ← (t.simpleSupportEquivSimplyConnectedBase ht).surjective.range_comp]
  simp [Function.comp_def, Matrix.row_def]

/-- The elements of the root lattice are the integral combinations of the simple roots. -/
theorem mem_rootLattice_iff_exists_vecMul [Fintype B] {A : Matrix B B ℤ} {w : B → ℤ} :
    w ∈ rootLattice A ↔ ∃ c : B → ℤ, c ᵥ* A = w := by
  simp_rw [vecMul_eq_sum]
  exact Submodule.mem_span_range_iff_exists_fun ℤ

/-- A symmetry of the Cartan matrix preserves the root lattice. -/
theorem map_funCongrLeft_rootLattice {A : Matrix B B ℤ} {σ : Equiv.Perm B} (hσ : A.submatrix σ σ = A) :
    (rootLattice A).map (LinearEquiv.funCongrLeft ℤ ℤ σ.symm).toLinearMap = rootLattice A := by
  have h (i : B) : LinearEquiv.funCongrLeft ℤ ℤ σ.symm (A.row i) = A.row (σ i) := by
    ext j
    simpa using (congrFun₂ hσ i (σ.symm j)).symm
  rw [rootLattice, Submodule.map_span, ← Set.range_comp]
  conv_rhs => rw [← σ.surjective.range_comp]
  exact congrArg _ (congrArg _ (funext h))

/-- The automorphism of `ℤ^B × ℤ^κ` that permutes the coordinates by `σ` and `τ`: it maps the unit vectors `e_i` and
`e_k` to `e_{σ i}` and `e_{τ k}`. -/
def permCoordinates (σ : Equiv.Perm B) (τ : Equiv.Perm κ) :
    ((B → ℤ) × (κ → ℤ)) ≃ₗ[ℤ] ((B → ℤ) × (κ → ℤ)) :=
  (LinearEquiv.funCongrLeft ℤ ℤ σ.symm).prodCongr (LinearEquiv.funCongrLeft ℤ ℤ τ.symm)

/-- The coordinate `σ i` of the first component of the image is the coordinate `i` of `x.1`, and likewise for `τ`. -/
@[simp]
theorem permCoordinates_apply (σ : Equiv.Perm B) (τ : Equiv.Perm κ) (x : (B → ℤ) × (κ → ℤ)) :
    permCoordinates σ τ x = (x.1 ∘ σ.symm, x.2 ∘ τ.symm) :=
  rfl

variable [DecidableEq B] [Fintype κ] {A : Matrix B B ℤ} {ν : κ → B}

/-- Let `A` be a Cartan matrix with weight lattice `P = ℤ^B` and root lattice `Q`, and let `ν` be a finite family of
nodes. This is the lattice of all pairs `(w, m)` in `P × ℤ^κ` such that `w - ∑ m_k ϖ_{ν k}` lies in `Q`. It is the
character lattice of the maximal torus of `(G × 𝔾ₘ^κ) / Z(G)`, for the simply connected group `G` of type `A`, with
the centre `Z(G)` embedded antidiagonally by the characters `ϖ_{ν k}`. -/
abbrev nodeLattice (A : Matrix B B ℤ) (ν : κ → B) : Submodule ℤ ((B → ℤ) × (κ → ℤ)) :=
  enlargedLattice (rootLattice A) (Fintype.linearCombination ℤ fun k ↦ Pi.single (ν k) 1)

/-- The defining condition of the lattice `nodeLattice A ν`. -/
theorem mem_nodeLattice {x : (B → ℤ) × (κ → ℤ)} :
    x ∈ nodeLattice A ν ↔ x.1 - ∑ k, x.2 k • Pi.single (ν k) 1 ∈ rootLattice A := by
  rw [nodeLattice, mem_enlargedLattice, Fintype.linearCombination_apply]

/-- A symmetry `σ` of the Cartan matrix that permutes the family `ν` by `τ` preserves the lattice. -/
theorem map_permCoordinates_nodeLattice {σ : Equiv.Perm B} {τ : Equiv.Perm κ} (hσ : A.submatrix σ σ = A)
    (hτ : ∀ k, ν (τ k) = σ (ν k)) :
    (nodeLattice A ν).map (permCoordinates σ τ).toLinearMap = nodeLattice A ν := by
  refine map_prodCongr_enlargedLattice _ _ (map_funCongrLeft_rootLattice hσ) fun m ↦ ?_
  convert (rootLattice A).zero_mem
  rw [sub_eq_zero, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
    ← Equiv.sum_comp τ fun k ↦ LinearEquiv.funCongrLeft ℤ ℤ τ.symm m k • (Pi.single (ν k) 1 : B → ℤ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hτ, show LinearEquiv.funCongrLeft ℤ ℤ τ.symm m (τ k) = m k from congrArg m (τ.symm_apply_apply k)]
  exact congrArg _ (Pi.single_comp_equiv σ.symm (ν k) 1)

variable [Fintype B]

/-- The simple roots are a basis of the root lattice if the determinant of the Cartan matrix is not zero. -/
noncomputable def rootLatticeBasis (hA : A.det ≠ 0) : Basis B ℤ (rootLattice A) :=
  Basis.span (linearIndependent_rows_of_det_ne_zero hA)

/-- The basis of the root lattice consists of the rows of the Cartan matrix. -/
@[simp]
theorem coe_rootLatticeBasis (hA : A.det ≠ 0) (i : B) : (rootLatticeBasis hA i : B → ℤ) = A i :=
  congrArg Subtype.val (Basis.span_apply _ i)

/-- The basis of the lattice `nodeLattice A ν` that consists of the simple roots `(α_i, 0)` and of the characters
`(ϖ_{ν k}, e_k)`. -/
noncomputable def nodeLatticeBasis (hA : A.det ≠ 0) (ν : κ → B) : Basis (B ⊕ κ) ℤ (nodeLattice A ν) :=
  enlargedLatticeBasis _ _ (rootLatticeBasis hA) (Pi.basisFun ℤ κ)

/-- The elements of the first kind in the basis of `nodeLattice A ν` are the simple roots `(α_i, 0)`. -/
@[simp]
theorem coe_nodeLatticeBasis_inl (hA : A.det ≠ 0) (i : B) :
    (nodeLatticeBasis hA ν (.inl i) : (B → ℤ) × (κ → ℤ)) = (A i, 0) :=
  (coe_enlargedLatticeBasis_inl _ _ _ _ i).trans (by rw [coe_rootLatticeBasis])

/-- The elements of the second kind in the basis of `nodeLattice A ν` are the characters `(ϖ_{ν k}, e_k)`. -/
@[simp]
theorem coe_nodeLatticeBasis_inr [DecidableEq κ] (hA : A.det ≠ 0) (k : κ) :
    (nodeLatticeBasis hA ν (.inr k) : (B → ℤ) × (κ → ℤ)) = (Pi.single (ν k) 1, Pi.single k 1) :=
  (coe_enlargedLatticeBasis_inr _ _ _ _ k).trans (by simp)

/-- **The simple coroots in the dual basis.** Let `η_i` and `ζ_k` be the basis of the cocharacters that is dual to
the basis `(α_i, 0)`, `(ϖ_{ν k}, e_k)`. The simple coroot `h_j`, which maps `(w, m)` to the coordinate `w j`, is
the sum of `∑ i, ⟨α_i, α_j^∨⟩ η_i` and of all `ζ_k` with `ν k = j`. -/
theorem fst_apply_eq_sum_repr (hA : A.det ≠ 0) (x : nodeLattice A ν) (j : B) :
    (x : (B → ℤ) × (κ → ℤ)).1 j =
      ∑ i, A i j * (nodeLatticeBasis hA ν).repr x (.inl i) +
        ∑ k with ν k = j, (nodeLatticeBasis hA ν).repr x (.inr k) := by
  classical
  conv_lhs => rw [← (nodeLatticeBasis hA ν).sum_repr x]
  simp only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul,
    coe_nodeLatticeBasis_inl, coe_nodeLatticeBasis_inr, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_filter]
  simp [mul_comm, eq_comm]

/-- A symmetry `σ` of the Cartan matrix maps the basis element `(α_i, 0)` to `(α_{σ i}, 0)`. -/
theorem permCoordinates_nodeLatticeBasis_inl (hA : A.det ≠ 0) {σ : Equiv.Perm B} (τ : Equiv.Perm κ)
    (hσ : A.submatrix σ σ = A) (i : B) :
    permCoordinates σ τ (nodeLatticeBasis hA ν (.inl i)) = nodeLatticeBasis hA ν (.inl (σ i)) := by
  rw [coe_nodeLatticeBasis_inl, coe_nodeLatticeBasis_inl]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simpa using (congrFun₂ hσ i (σ.symm j)).symm

/-- A permutation `σ` of the nodes that permutes the family `ν` by `τ` maps the basis element `(ϖ_{ν k}, e_k)` to
the basis element with index `τ k`. -/
theorem permCoordinates_nodeLatticeBasis_inr (hA : A.det ≠ 0) {σ : Equiv.Perm B} {τ : Equiv.Perm κ}
    (hτ : ∀ k, ν (τ k) = σ (ν k)) (k : κ) :
    permCoordinates σ τ (nodeLatticeBasis hA ν (.inr k)) = nodeLatticeBasis hA ν (.inr (τ k)) := by
  classical
  rw [coe_nodeLatticeBasis_inr, coe_nodeLatticeBasis_inr, hτ]
  exact Prod.ext (Pi.single_comp_equiv σ.symm (ν k) 1) (Pi.single_comp_equiv τ.symm k 1)

end CartanMatrix

end Functoriality
