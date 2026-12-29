/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalCoordinates
public import Functoriality.Lemmas.RootLattices
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced

/-!
# The character lattices of `(Spin₈ × 𝔾ₘ³) / Z(Spin₈)` and `(E₆ × 𝔾ₘ) / Z(E₆)`

The proof replaces some simply connected groups `G` by groups `J = (G × Z) / Z(G)`, where `Z` is a torus that contains
the centre of `G`. This file describes the characters of the maximal torus of `J` in the two cases that occur, with the
general results of `Functoriality.Lemmas.RootLattices`.

* **Type D₄ with `Z = 𝔾ₘ³`.** The centre of `Spin₈` is embedded by the three outer fundamental weights `ϖ_k`. The four
  simple roots `(α_i, 0)` and the three characters `(ϖ_k, e_k)` are a basis of the character lattice
  (`Functoriality.D4.characterBasis`). The symmetric group of the three outer nodes acts on the diagram and on `𝔾ₘ³`;
  it preserves the lattice and permutes this basis (`Functoriality.D4.symmetry_characterBasis`), so the twisted forms
  of the maximal torus are induced tori. The derived group of `J` is simply connected and its centre is a torus. This
  is used for Theorems 12.6 and 17.1.
* **Type E₆ with `Z = 𝔾ₘ`.** The centre is embedded by the fundamental weight `ϖ₃`, in the numbering of
  `Functoriality.Lemmas.ExceptionalRoots`. The character lattice is the direct sum of the root lattice and of the
  multiples of the character `u = (ϖ₅ - ϖ₃, 1)` (`Functoriality.E6.characterLattice_eq_sup`), so the kernel of `u` in
  the maximal torus of `J` has the root lattice as character lattice, which means that it maps isomorphically to the
  maximal torus of the adjoint group. The diagram involution, combined with the inversion of `𝔾ₘ`, preserves the
  lattice and maps `u` to `-u`. This is used for Theorem 26.6.

As in `Functoriality.Lemmas.RootLattices` a weight is given by its pairings with the simple coroots, so the fundamental
weights are the unit vectors.
-/

@[expose] public section

namespace Functoriality

open Matrix Module

/-! ### Type `D₄` with the three outer nodes -/

namespace D4

/-- The three outer nodes of the diagram of type `D₄`, in the numbering of `CartanMatrix.D 4`. The middle node is
`2`. -/
def outer : Fin 3 → Fin 4 := ![0, 1, 3]

/-- The Cartan matrix of type `D₄`, written out. -/
private theorem cartanMatrix_eq :
    CartanMatrix.D 4 = !![2, 0, -1, 0; 0, 2, -1, 0; -1, -1, 2, -1; 0, 0, -1, 2] := by
  decide

/-- The Cartan matrix of type `D₄` is nondegenerate. -/
theorem det_cartanMatrix_ne_zero : (CartanMatrix.D 4).det ≠ 0 := by decide

/-- A weight of type `D₄` lies in the root lattice if and only if its coordinates at the three outer nodes have the
same parity. -/
theorem mem_rootLattice {w : Fin 4 → ℤ} :
    w ∈ rootLattice (CartanMatrix.D 4) ↔ Even (w 0 + w 1) ∧ Even (w 0 + w 3) := by
  rw [mem_rootLattice_iff_exists_vecMul, cartanMatrix_eq]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c 0 + c 1 - c 2, by simp [vecMul, dotProduct, Fin.sum_univ_four]; ring⟩,
      ⟨c 0 + c 3 - c 2, by simp [vecMul, dotProduct, Fin.sum_univ_four]; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a + b + w 2, w 1 + b + w 2, w 0 + w 1 + w 3 + 2 * w 2, w 3 + a + w 2], ?_⟩
    ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four] <;> omega

/-- **The classes of the fundamental weights of type `D₄` modulo the root lattice.** The class of the middle weight is
zero; the classes of the three outer weights are not zero, distinct, and have sum zero; and every weight is congruent
to zero or to one of the outer weights. -/
theorem fundamentalWeight_classes :
    Pi.single 2 1 ∈ rootLattice (CartanMatrix.D 4) ∧
      (∀ k, Pi.single (outer k) 1 ∉ rootLattice (CartanMatrix.D 4)) ∧
      (∀ k l, k ≠ l → Pi.single (outer k) 1 - Pi.single (outer l) 1 ∉ rootLattice (CartanMatrix.D 4)) ∧
      ∑ k, Pi.single (outer k) 1 ∈ rootLattice (CartanMatrix.D 4) ∧
      ∀ w, w ∈ rootLattice (CartanMatrix.D 4) ∨
        ∃ k, w - Pi.single (outer k) 1 ∈ rootLattice (CartanMatrix.D 4) := by
  simp only [mem_rootLattice]
  refine ⟨by decide, by decide, by decide, by decide, fun w ↦ ?_⟩
  simp only [Fin.exists_fin_succ, outer, Int.even_iff]
  simp
  omega

/-- The character lattice of the maximal torus of `J = (Spin₈ × 𝔾ₘ³) / Z(Spin₈)`, where the centre of `Spin₈` is
embedded antidiagonally by the three outer fundamental weights `ϖ_k`: the lattice of all pairs `(w, m)` of a weight
`w` of type `D₄` and of `m` in `ℤ³` such that `w - ∑ m_k ϖ_k` lies in the root lattice. -/
abbrev characterLattice : Submodule ℤ ((Fin 4 → ℤ) × (Fin 3 → ℤ)) :=
  nodeLattice (CartanMatrix.D 4) outer

/-- **A basis of the character lattice of `J`.** It consists of the four simple roots `(α_i, 0)` and of the three
characters `(ϖ_k, e_k)` for the outer nodes, see `Functoriality.coe_nodeLatticeBasis_inl` and
`Functoriality.coe_nodeLatticeBasis_inr`. -/
noncomputable abbrev characterBasis : Basis (Fin 4 ⊕ Fin 3) ℤ characterLattice :=
  nodeLatticeBasis det_cartanMatrix_ne_zero outer

/-- The action of the permutations of the three outer nodes on the diagram of type `D₄`; the middle node is fixed. -/
noncomputable def nodePerm : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 4) :=
  Equiv.Perm.viaEmbeddingHom ⟨outer, by decide⟩

/-- The permutation `nodePerm τ` maps the outer node with the number `k` to the one with the number `τ k`. -/
@[simp]
theorem nodePerm_outer (τ : Equiv.Perm (Fin 3)) (k : Fin 3) : nodePerm τ (outer k) = outer (τ k) :=
  Equiv.Perm.viaEmbedding_apply τ ⟨outer, _⟩ k

/-- The permutation `nodePerm τ` fixes the middle node. -/
@[simp]
theorem nodePerm_two (τ : Equiv.Perm (Fin 3)) : nodePerm τ 2 = 2 :=
  Equiv.Perm.viaEmbedding_apply_of_notMem τ ⟨outer, _⟩ 2 (by simp [outer])

/-- The symmetries of the diagram of type `D₄` are the permutations of the three outer nodes. -/
theorem range_nodePerm : nodePerm.range = TauCeti.matrixSymmetryGroup (CartanMatrix.D 4) := by
  have h₁ : ∀ σ : Equiv.Perm (Fin 4), (CartanMatrix.D 4).submatrix σ σ = CartanMatrix.D 4 ↔ σ 2 = 2 := by decide
  have h₂ : ∀ σ : Equiv.Perm (Fin 4), σ 2 = 2 → ∃ τ : Equiv.Perm (Fin 3), ∀ k, outer (τ k) = σ (outer k) := by decide
  have h₃ : ∀ i, i = 2 ∨ ∃ k, outer k = i := by decide
  ext σ
  rw [TauCeti.mem_matrixSymmetryGroup_iff, h₁, MonoidHom.mem_range]
  refine ⟨?_, fun h ↦ (h₂ σ h).imp fun τ hτ ↦ Equiv.ext fun i ↦ ?_⟩
  · rintro ⟨τ, rfl⟩
    exact nodePerm_two τ
  · obtain rfl | ⟨k, rfl⟩ := h₃ i
    · rw [nodePerm_two, h]
    · rw [nodePerm_outer, hτ]

/-- The permutations `nodePerm τ` are symmetries of the Cartan matrix. -/
private theorem submatrix_nodePerm (τ : Equiv.Perm (Fin 3)) :
    (CartanMatrix.D 4).submatrix (nodePerm τ) (nodePerm τ) = CartanMatrix.D 4 :=
  TauCeti.mem_matrixSymmetryGroup_iff.1 (range_nodePerm ▸ ⟨τ, rfl⟩)

/-- The action of the permutations of the three outer nodes on the pairs `(w, m)` of a weight of type `D₄` and an
element of `ℤ³`: a permutation acts on the weights as a symmetry of the diagram and at the same time on the
coordinates of `m`. This is the action on the characters of the maximal torus of `Spin₈ × 𝔾ₘ³`. -/
noncomputable def symmetry :
    Equiv.Perm (Fin 3) →* (((Fin 4 → ℤ) × (Fin 3 → ℤ)) ≃ₗ[ℤ] ((Fin 4 → ℤ) × (Fin 3 → ℤ))) where
  toFun τ := permCoordinates (nodePerm τ) τ
  map_one' := by rw [map_one]; rfl
  map_mul' τ τ' := by rw [map_mul]; rfl

/-- The symmetries preserve the character lattice of `J`. -/
theorem map_symmetry_characterLattice (τ : Equiv.Perm (Fin 3)) :
    characterLattice.map (symmetry τ).toLinearMap = characterLattice :=
  map_permCoordinates_nodeLattice (submatrix_nodePerm τ) fun k ↦ (nodePerm_outer τ k).symm

/-- **The symmetries of the diagram permute the basis of the character lattice of `J`**: they permute the four simple
roots as they permute the four nodes, and they permute the three characters `(ϖ_k, e_k)` as they permute the outer
nodes. -/
theorem symmetry_characterBasis (τ : Equiv.Perm (Fin 3)) (x : Fin 4 ⊕ Fin 3) :
    symmetry τ (characterBasis x) = characterBasis (x.map (nodePerm τ) τ) := by
  rcases x with i | k
  · exact permCoordinates_nodeLatticeBasis_inl _ τ (submatrix_nodePerm τ) i
  · exact permCoordinates_nodeLatticeBasis_inr _ (fun k ↦ (nodePerm_outer τ k).symm) k

/-- **The derived group of `J` is simply connected**: every weight of type `D₄` is the restriction of a character of
the maximal torus of `J`. -/
theorem map_fst_characterLattice : characterLattice.map (LinearMap.fst ℤ (Fin 4 → ℤ) (Fin 3 → ℤ)) = ⊤ := by
  rw [map_fst_enlargedLattice, eq_top_iff]
  rintro w -
  obtain h | ⟨k, hk⟩ := fundamentalWeight_classes.2.2.2.2 w
  · exact Submodule.mem_sup_left h
  · refine Submodule.mem_sup.mpr ⟨_, hk, _, ⟨Pi.single k 1, rfl⟩, ?_⟩
    simp

/-- **The centre of `J` is a torus**: its character group, the quotient of the character lattice of `J` by the root
lattice, is `ℤ³`, by the second projection. -/
noncomputable def quotientRootLatticeEquiv :
    (characterLattice ⧸ ((rootLattice (CartanMatrix.D 4)).prod ⊥).submoduleOf characterLattice) ≃ₗ[ℤ]
      (Fin 3 → ℤ) :=
  enlargedLatticeQuotientEquiv _ _

/-- The isomorphism of the character group of the centre of `J` with `ℤ³` maps the class of `(w, m)` to `m`. -/
@[simp]
theorem quotientRootLatticeEquiv_mk (x : characterLattice) :
    quotientRootLatticeEquiv (Submodule.Quotient.mk x) = (x : (Fin 4 → ℤ) × (Fin 3 → ℤ)).2 :=
  rfl

end D4

/-! ### Type `E₆` with one minuscule weight -/

namespace E6

/-- The Cartan matrix of type `E₆` is nondegenerate. -/
theorem det_cartan_ne_zero : cartan.det ≠ 0 := by
  rw [det_cartan]
  decide

/-- A weight `w` of type `E₆` lies in the root lattice if and only if `w₂ - w₃ - w₄ + w₅` is divisible by three. So
modulo the root lattice `ϖ₀` and `ϖ₁` are zero, `ϖ₂` is congruent to `ϖ₅`, and `ϖ₃` and `ϖ₄` are congruent to `-ϖ₅`. -/
theorem mem_rootLattice {w : Fin 6 → ℤ} : w ∈ rootLattice cartan ↔ (3 : ℤ) ∣ w 2 - w 3 - w 4 + w 5 := by
  have h (c : Fin 6 → ℤ) : c ᵥ* cartan = cartan *ᵥ c := by
    rw [← mulVec_transpose, show cartanᵀ = cartan by decide]
  simp only [mem_rootLattice_iff_exists_vecMul, h, cartan_mulVec]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 2 - c 3 - c 4 + c 5, ?_⟩
    simp
    ring
  · rintro ⟨k, hk⟩
    -- the coefficients come from the inverse of the Cartan matrix
    refine ⟨![6 * w 0 + 3 * w 1 + 12 * k + 6 * w 3 + 8 * w 4 - 2 * w 5,
      3 * w 0 + 2 * w 1 + 6 * k + 3 * w 3 + 4 * w 4 - w 5, 4 * w 0 + 2 * w 1 + 10 * k + 5 * w 3 + 6 * w 4 - 2 * w 5,
      2 * w 0 + w 1 + 5 * k + 3 * w 3 + 3 * w 4 - w 5, 4 * w 0 + 2 * w 1 + 8 * k + 4 * w 3 + 6 * w 4 - w 5,
      2 * w 0 + w 1 + 4 * k + 2 * w 3 + 3 * w 4], ?_⟩
    ext j
    fin_cases j <;> simp <;> omega

/-- The character lattice of the maximal torus of `J = (E₆ × 𝔾ₘ) / Z(E₆)`, where the centre of the simply connected
group of type `E₆` is embedded antidiagonally by the fundamental weight `ϖ₃`: the lattice of all pairs `(w, n)` of a
weight `w` and an integer `n` such that `w - n ϖ₃` lies in the root lattice. -/
abbrev characterLattice : Submodule ℤ ((Fin 6 → ℤ) × ℤ) :=
  enlargedLattice (rootLattice cartan) (LinearMap.toSpanSingleton ℤ (Fin 6 → ℤ) (Pi.single 3 1))

/-- The condition for the character lattice of `J` as a congruence. -/
theorem mem_characterLattice {x : (Fin 6 → ℤ) × ℤ} :
    x ∈ characterLattice ↔ (3 : ℤ) ∣ x.1 2 - x.1 3 - x.1 4 + x.1 5 + x.2 := by
  rw [mem_enlargedLattice, mem_rootLattice]
  simp
  omega

/-- The character `u = (ϖ₅ - ϖ₃, 1)` of the maximal torus of `J = (E₆ × 𝔾ₘ) / Z(E₆)`. -/
def splittingCharacter : (Fin 6 → ℤ) × ℤ := (Pi.single 5 1 - Pi.single 3 1, 1)

/-- In the definition of the character lattice of `J` one can replace `ϖ₃` by `ϖ₅ - ϖ₃`, because `ϖ₅ - 2 ϖ₃` lies in the
root lattice. -/
theorem characterLattice_eq : characterLattice =
    enlargedLattice (rootLattice cartan)
      (LinearMap.toSpanSingleton ℤ (Fin 6 → ℤ) (Pi.single 5 1 - Pi.single 3 1)) := by
  refine enlargedLattice_congr fun n ↦ ?_
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, ← smul_sub]
  exact Submodule.smul_mem _ _ (mem_rootLattice.2 (by decide))

/-- The pairs `(n (ϖ₅ - ϖ₃), n)` are the multiples of `u`. -/
private theorem range_eq_span :
    LinearMap.range ((LinearMap.toSpanSingleton ℤ (Fin 6 → ℤ) (Pi.single 5 1 - Pi.single 3 1)).prod .id) =
      ℤ ∙ splittingCharacter := by
  ext x
  simp [Submodule.mem_span_singleton, splittingCharacter]

/-- The character `u` lies in the character lattice of `J`. -/
theorem splittingCharacter_mem : splittingCharacter ∈ characterLattice := by
  rw [mem_characterLattice]
  decide

/-- **The character lattice of `J` is the sum of the root lattice and of the multiples of `u`.** The sum is direct by
`Functoriality.E6.disjoint_rootLattice_span`. -/
theorem characterLattice_eq_sup :
    characterLattice = (rootLattice cartan).prod ⊥ ⊔ ℤ ∙ splittingCharacter := by
  rw [characterLattice_eq, enlargedLattice_eq_sup, range_eq_span]

/-- The root lattice and the multiples of `u` have intersection zero. -/
theorem disjoint_rootLattice_span :
    Disjoint ((rootLattice cartan).prod ⊥) (ℤ ∙ splittingCharacter) := by
  rw [← range_eq_span]
  exact disjoint_prod_bot_range _ _

/-- **A basis of the character lattice of `J`.** It consists of the six simple roots `(α_i, 0)` and of `u`. -/
noncomputable def characterBasis : Basis (Fin 6 ⊕ Unit) ℤ characterLattice :=
  (enlargedLatticeBasis (rootLattice cartan) _ (rootLatticeBasis det_cartan_ne_zero) (Basis.singleton Unit ℤ)).map
    (LinearEquiv.ofEq _ _ characterLattice_eq.symm)

/-- The first six elements of the basis are the simple roots `(α_i, 0)`. -/
@[simp]
theorem coe_characterBasis_inl (i : Fin 6) : (characterBasis (.inl i) : (Fin 6 → ℤ) × ℤ) = (cartan i, 0) := by
  simp [characterBasis]

/-- The last element of the basis is `u`. -/
@[simp]
theorem coe_characterBasis_inr (k : Unit) : (characterBasis (.inr k) : (Fin 6 → ℤ) × ℤ) = splittingCharacter := by
  simp [characterBasis, splittingCharacter]

/-- **The derived group of `J` is simply connected**: every weight of type `E₆` is the restriction of a character of the
maximal torus of `J`. -/
theorem map_fst_characterLattice : characterLattice.map (LinearMap.fst ℤ (Fin 6 → ℤ) ℤ) = ⊤ :=
  eq_top_iff.2 fun w _ ↦ ⟨(w, -(w 2 - w 3 - w 4 + w 5)), mem_characterLattice.2 (by simp), rfl⟩

/-- **The centre of `J` is a torus**: its character group, the quotient of the character lattice of `J` by the root
lattice, is `ℤ`, by the second projection. -/
noncomputable def quotientRootLatticeEquiv :
    (characterLattice ⧸ ((rootLattice cartan).prod ⊥).submoduleOf characterLattice) ≃ₗ[ℤ] ℤ :=
  enlargedLatticeQuotientEquiv _ _

/-- The isomorphism of the character group of the centre of `J` with `ℤ` maps the class of `(w, n)` to `n`. In
particular it maps the class of `u` to `1`. -/
@[simp]
theorem quotientRootLatticeEquiv_mk (x : characterLattice) :
    quotientRootLatticeEquiv (Submodule.Quotient.mk x) = (x : (Fin 6 → ℤ) × ℤ).2 :=
  rfl

/-- **The kernel of `u` in the maximal torus of `J` is the maximal torus of the adjoint group**: its character group,
the quotient of the character lattice of `J` by the multiples of `u`, is the root lattice. -/
noncomputable def quotientSplittingCharacterEquiv :
    (characterLattice ⧸ (ℤ ∙ splittingCharacter).submoduleOf characterLattice) ≃ₗ[ℤ] rootLattice cartan :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ characterLattice_eq) (by
      rw [← range_eq_span]
      ext x
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, characterLattice_eq.symm ▸ x.2⟩, hx, rfl⟩⟩) ≪≫ₗ
    enlargedLatticeQuotientGraphEquiv _ _

/-- The isomorphism of the character group of the kernel of `u` with the root lattice maps the class of `(w, n)` to
`w - n (ϖ₅ - ϖ₃)`. In particular it maps the class of `(α, 0)` to `α` for every element `α` of the root lattice. -/
@[simp]
theorem coe_quotientSplittingCharacterEquiv_mk (x : characterLattice) :
    (quotientSplittingCharacterEquiv (Submodule.Quotient.mk x) : Fin 6 → ℤ) =
      (x : (Fin 6 → ℤ) × ℤ).1 - (x : (Fin 6 → ℤ) × ℤ).2 • (Pi.single 5 1 - Pi.single 3 1) :=
  rfl

/-- The action of the diagram involution on the pairs `(w, n)` of a weight of type `E₆` and an integer: it acts on the
weights as a symmetry of the diagram and maps `n` to `-n`. This is the action on the characters of the maximal torus of
`E₆ × 𝔾ₘ` if the involution acts on the second factor by inversion. -/
def involution : ((Fin 6 → ℤ) × ℤ) ≃ₗ[ℤ] ((Fin 6 → ℤ) × ℤ) :=
  (LinearEquiv.funCongrLeft ℤ ℤ opposition.symm).prodCongr (LinearEquiv.neg ℤ)

/-- The involution preserves the character lattice of `J`. -/
theorem map_involution_characterLattice : characterLattice.map involution.toLinearMap = characterLattice := by
  ext x
  obtain ⟨x, rfl⟩ := involution.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_characterLattice, mem_characterLattice]
  simp [involution, opposition]
  omega

/-- The involution inverts the character `u`. -/
theorem involution_splittingCharacter : involution splittingCharacter = -splittingCharacter := by
  decide

end E6

end Functoriality
