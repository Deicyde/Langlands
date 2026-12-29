/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Examples.GeneralLinear
public import Functoriality.Local.PrincipalSeries
import Functoriality.Group.UnipotentCompact
import Functoriality.Local.Parabolic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# The Borel subgroup of `GL_n` over a completion and its unramified characters

Let `F_v` be the completion of a global function field `F` at a place `v`. This file describes the subgroup `B` of upper
triangular matrices of `GL_n` over `F_v`, the group `B(F_v)` and its unramified characters.

* `generalLinearBorel n v` is the subgroup `B`, given by its ideal in the coordinate ring of `GL_n` over `F_v`. It is a
  Borel subgroup (`isBorelOver_generalLinearBorel`). The group `B(F_v)` is the topological group of upper triangular
  invertible matrices (`generalLinearBorelPoints`).
* `generalLinearBorelDiagonal n v` maps an element of `B(F_v)` to its diagonal in `(F_vˣ)ⁿ`, and
  `generalLinearBorelTorus n v` maps an element of `(F_vˣ)ⁿ` to the diagonal matrix. Both are continuous homomorphisms.
* `generalLinearBorelCharacter χ` is the character `(χ₁, …, χₙ)` of `B(F_v)`, which maps `b` to `∏ i, χᵢ(bᵢᵢ)`. It is
  unramified exactly if all the `χᵢ` are (`isUnramifiedCharacter_generalLinearBorelCharacter_iff`).
* `IsUnramifiedCharacter.exists_eq_generalLinearBorelCharacter`: every unramified character of `B(F_v)` is of this form.

The unramified characters of `F_vˣ` are described in `Functoriality.Local.UnramifiedCharacter`: they are the characters
`x ↦ a ^ ord(x)`.

In the project a character is unramified if it is trivial on every compact subgroup (`IsUnramifiedCharacter`). An upper
triangular matrix with diagonal entries `1` lies in a compact subgroup of `B(F_v)`, because the group of these matrices
is a union of compact subgroups (`exists_isCompact_subgroup_of_generalLinearBorelDiagonal_eq_one`). So an unramified
character of `B(F_v)` depends only on the diagonal, which gives the last statement.
-/

@[expose] public section

open TauCeti CategoryTheory TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {v : Place k F}

section BorelSubgroup

/-- The subgroup of upper triangular matrices of `GL_n` over the completion `F_v`: the base change of the subgroup of
upper triangular matrices over `F`. -/
noncomputable def generalLinearBorel (n : ℕ) (v : Place k F) :
    HopfIdeal v.Completion (localGroup (generalLinear F n) v).obj :=
  CommHopfAlgCat.baseChangeHopfIdeal (K := v.Completion) (GeneralLinear.UpperTriangular.definingHopfIdeal F n)

/-- The upper triangular matrices are a Borel subgroup of `GL_n` over `F_v`. -/
theorem isBorelOver_generalLinearBorel :
    (generalLinearBorel n v).IsBorelOver v.Completion (localGroup (generalLinear F n) v).obj :=
  HopfIdeal.IsBorelOver.baseChange (S := v.Completion) (GeneralLinear.UpperTriangular.isBorelOver_definingHopfIdeal F n)

/-- The group `B(F_v)` consists of the points whose matrix is upper triangular. -/
theorem mem_closedSubgroupPoints_generalLinearBorel_iff {x : Points (generalLinear F n) v.Completion} :
    x ∈ closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) ↔
      generalLinearPoints F n v.Completion x ∈ upperTriangularGroup (Fin n) v.Completion := by
  refine (mem_closedSubgroupPoints_baseChangeHopfIdeal_iff _).trans ?_
  rw [generalLinearPoints_apply, ← GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]

/-- The isomorphism of `B(F_v)` with the group of upper triangular matrices over `F_v`. -/
noncomputable def generalLinearBorelPoints (n : ℕ) (v : Place k F) :
    closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) ≃ₜ*
      upperTriangularGroup (Fin n) v.Completion where
  toFun b := ⟨generalLinearPoints F n v.Completion b.1, mem_closedSubgroupPoints_generalLinearBorel_iff.mp b.2⟩
  invFun g := ⟨(generalLinearPoints F n v.Completion).symm g.1, by
    exact mem_closedSubgroupPoints_generalLinearBorel_iff.mpr (by simp)⟩
  left_inv b := Subtype.ext ((generalLinearPoints F n v.Completion).symm_apply_apply b.1)
  right_inv g := Subtype.ext ((generalLinearPoints F n v.Completion).apply_symm_apply g.1)
  map_mul' b c := Subtype.ext (map_mul (generalLinearPoints F n v.Completion) b.1 c.1)
  continuous_toFun := by
    exact ((generalLinearPoints F n v.Completion).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    exact ((generalLinearPoints F n v.Completion).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The matrix of an element of `B(F_v)` is its matrix as a point of `GL_n(F_v)`. -/
@[simp]
theorem coe_generalLinearBorelPoints (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    (generalLinearBorelPoints n v b : GL (Fin n) v.Completion) = generalLinearPoints F n v.Completion b.1 :=
  rfl

/-- The element of `B(F_v)` with a given upper triangular matrix is the point of `GL_n(F_v)` with this matrix. -/
@[simp]
theorem coe_generalLinearBorelPoints_symm (g : upperTriangularGroup (Fin n) v.Completion) :
    ((generalLinearBorelPoints n v).symm g : Points (generalLinear F n) v.Completion) =
      (generalLinearPoints F n v.Completion).symm g.1 :=
  rfl

/-- The homomorphism from `B(F_v)` to `(F_vˣ)ⁿ` that maps an upper triangular matrix to its diagonal. -/
noncomputable def generalLinearBorelDiagonal (n : ℕ) (v : Place k F) :
    closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) →* (Fin n → v.Completionˣ) :=
  UpperTriangularGroup.diag.comp (generalLinearBorelPoints n v).toMulEquiv.toMonoidHom

/-- The values of `generalLinearBorelDiagonal` are the diagonal entries of the matrix. -/
@[simp]
theorem generalLinearBorelDiagonal_apply_val (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v))
    (i : Fin n) : (generalLinearBorelDiagonal n v b i : v.Completion) =
      (generalLinearPoints F n v.Completion b.1).val i i :=
  UpperTriangularGroup.diag_apply_val _ i

/-- The diagonal of an element of `B(F_v)` depends continuously on the element. -/
theorem continuous_generalLinearBorelDiagonal : Continuous (generalLinearBorelDiagonal n v) := by
  -- the diagonal entries of the matrix and of its inverse are continuous
  have h (i : Fin n) : Continuous fun b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) ↦
      (generalLinearBorelDiagonal n v b i : v.Completion) := by
    simp only [generalLinearBorelDiagonal_apply_val]
    exact (Units.continuous_val.comp ((generalLinearPoints F n v.Completion).continuous.comp
      continuous_subtypeVal)).matrix_elem i i
  refine continuous_pi fun i ↦ Units.continuous_iff.mpr ⟨h i, ((h i).comp continuous_inv).congr fun b ↦ ?_⟩
  simp only [Function.comp_apply, map_inv, Pi.inv_apply]

/-- The diagonal matrices in `B(F_v)`. -/
noncomputable def generalLinearBorelTorus (n : ℕ) (v : Place k F) : (Fin n → v.Completionˣ) →*
    closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) :=
  (generalLinearBorelPoints n v).symm.toMulEquiv.toMonoidHom.comp UpperTriangularGroup.diagonalHom

/-- The element `generalLinearBorelTorus n v t` of `B(F_v)` has the matrix `diag(t₁, …, tₙ)`. -/
theorem coe_generalLinearBorelTorus (t : Fin n → v.Completionˣ) :
    (generalLinearBorelTorus n v t : Points (generalLinear F n) v.Completion) =
      (generalLinearPoints F n v.Completion).symm (Matrix.GeneralLinearGroup.diagonal t) :=
  congrArg (generalLinearPoints F n v.Completion).symm (UpperTriangularGroup.coe_diagonalHom t)

/-- The diagonal of the matrix `diag(t₁, …, tₙ)` is `t`. -/
@[simp]
theorem generalLinearBorelDiagonal_torus (t : Fin n → v.Completionˣ) :
    generalLinearBorelDiagonal n v (generalLinearBorelTorus n v t) = t :=
  (congrArg UpperTriangularGroup.diag ((generalLinearBorelPoints n v).apply_symm_apply _)).trans
    (UpperTriangularGroup.diag_diagonalHom t)

/-- The matrix `diag(t₁, …, tₙ)` in `B(F_v)` depends continuously on `t`. -/
theorem continuous_generalLinearBorelTorus : Continuous (generalLinearBorelTorus n v) :=
  continuous_induced_rng.mpr (((generalLinearPoints F n v.Completion).symm.continuous.comp
    continuous_diagGL).congr fun t ↦ (coe_generalLinearBorelTorus t).symm)

/-- The group `B(F_v)` is locally compact. This is a case of `locallyCompactSpace_closedSubgroupPoints` that Lean does
not find by itself. -/
instance locallyCompactSpace_generalLinearBorel [IsGlobalFunctionField k F] :
    LocallyCompactSpace (closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :=
  locallyCompactSpace_closedSubgroupPoints _

end BorelSubgroup

section BorelCharacters

/-- The character `(χ₁, …, χₙ)` of `B(F_v)`: it maps an upper triangular matrix `b` to the product of the values of the
characters `χᵢ` of `F_vˣ` at the diagonal entries `bᵢᵢ`. -/
noncomputable def generalLinearBorelCharacter (χ : Fin n → v.Completionˣ →* ℂˣ) :
    closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) →* ℂˣ where
  toFun b := ∏ i, χ i (generalLinearBorelDiagonal n v b i)
  map_one' := by simp
  map_mul' b c := by simp [Finset.prod_mul_distrib]

/-- The character `(χ₁, …, χₙ)` maps `b` to `∏ i, χᵢ(bᵢᵢ)`. -/
theorem generalLinearBorelCharacter_apply (χ : Fin n → v.Completionˣ →* ℂˣ)
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    generalLinearBorelCharacter χ b = ∏ i, χ i (generalLinearBorelDiagonal n v b i) :=
  rfl

/-- The character `χᵢ` is the restriction of `(χ₁, …, χₙ)` to the diagonal matrices with entries `1` outside of the
place `i`. -/
theorem generalLinearBorelCharacter_torus_mulSingle (χ : Fin n → v.Completionˣ →* ℂˣ) (i : Fin n)
    (u : v.Completionˣ) :
    generalLinearBorelCharacter χ (generalLinearBorelTorus n v (Pi.mulSingle i u)) = χ i u := by
  rw [generalLinearBorelCharacter_apply, generalLinearBorelDiagonal_torus, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- The characters `χᵢ` are determined by the character `(χ₁, …, χₙ)` of `B(F_v)`. -/
theorem generalLinearBorelCharacter_injective : Function.Injective
    (generalLinearBorelCharacter : (Fin n → v.Completionˣ →* ℂˣ) → _) := fun χ χ' h ↦ by
  funext i
  ext u : 1
  rw [← generalLinearBorelCharacter_torus_mulSingle χ, h, generalLinearBorelCharacter_torus_mulSingle]

/-- The character `(χ₁, …, χₙ)` of `B(F_v)` is unramified exactly if all the characters `χᵢ` are. -/
theorem isUnramifiedCharacter_generalLinearBorelCharacter_iff {χ : Fin n → v.Completionˣ →* ℂˣ} :
    IsUnramifiedCharacter (generalLinearBorelCharacter χ) ↔ ∀ i, IsUnramifiedCharacter (χ i) := by
  constructor
  · intro h i K hK u hu
    rw [← generalLinearBorelCharacter_torus_mulSingle χ i u]
    refine h (K.map ((generalLinearBorelTorus n v).comp (MonoidHom.mulSingle _ i))) (hK.image ?_) _ ⟨u, hu, rfl⟩
    exact continuous_generalLinearBorelTorus.comp (continuous_mulSingle (A := fun _ : Fin n ↦ v.Completionˣ) i)
  · intro h K hK b hb
    refine (generalLinearBorelCharacter_apply χ b).trans (Finset.prod_eq_one fun i _ ↦ ?_)
    refine h i (K.map ((Pi.evalMonoidHom _ i).comp (generalLinearBorelDiagonal n v))) (hK.image ?_) _ ⟨b, hb, rfl⟩
    exact (continuous_apply i).comp continuous_generalLinearBorelDiagonal

variable [IsGlobalFunctionField k F]

/-- An upper triangular matrix over `F_v` with diagonal entries `1` lies in a compact subgroup of `B(F_v)`. -/
theorem exists_isCompact_subgroup_of_generalLinearBorelDiagonal_eq_one
    {b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)}
    (hb : generalLinearBorelDiagonal n v b = 1) :
    ∃ K : Subgroup (closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)),
      IsCompact (K : Set (closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v))) ∧ b ∈ K := by
  -- the unipotent upper triangular matrices are the group `N` of a parabolic subgroup
  let P := ParabolicSubgroup.ofWeight F (GeneralLinear.UpperTriangular.weights n)
  have hbP : (b : Points (generalLinear F n) v.Completion) ∈ P.unipotentPoints v.Completion := by
    refine ParabolicSubgroup.mem_unipotentPoints_ofWeight_iff.mpr fun i j hij ↦ ?_
    rw [← generalLinearPoints_apply]
    obtain rfl | hji := (not_lt.mp ((GeneralLinear.UpperTriangular.weights_lt_weights_iff n j i).not.mp
      hij.not_gt)).eq_or_lt
    · rw [Matrix.one_apply_eq]
      exact (generalLinearBorelDiagonal_apply_val b j).symm.trans (congrArg Units.val (congrFun hb j))
    · rw [Matrix.one_apply_ne hji.ne']
      exact UpperTriangularGroup.isUpperTriangular (generalLinearBorelPoints n v b) hji
  obtain ⟨C, hC, -, hbC⟩ := P.exists_isCompact_isOpen_subgroup_completion v (isCompact_singleton (x := ⟨_, hbP⟩))
  refine ⟨(C.map (P.unipotentPoints v.Completion).subtype).subgroupOf _,
    (isClosed_closedSubgroupPoints _).isClosedEmbedding_subtypeVal.isCompact_preimage
      (hC.image continuous_subtypeVal), ⟨_, hbC rfl, rfl⟩⟩

/-- An unramified character of `B(F_v)` depends only on the diagonal of the matrix. -/
private theorem IsUnramifiedCharacter.apply_eq_apply_generalLinearBorelTorus
    {χ : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) →* ℂˣ} (hχ : IsUnramifiedCharacter χ)
    (b : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v)) :
    χ b = χ (generalLinearBorelTorus n v (generalLinearBorelDiagonal n v b)) := by
  obtain ⟨K, hK, hb⟩ := exists_isCompact_subgroup_of_generalLinearBorelDiagonal_eq_one
    (b := b / generalLinearBorelTorus n v (generalLinearBorelDiagonal n v b)) (by
      rw [map_div, generalLinearBorelDiagonal_torus, div_self'])
  exact div_eq_one.mp ((map_div χ _ _).symm.trans (hχ K hK _ hb))

/-- **The unramified characters of `B(F_v)`**: every one is of the form `(χ₁, …, χₙ)` for unramified characters `χᵢ` of
`F_vˣ`. -/
theorem IsUnramifiedCharacter.exists_eq_generalLinearBorelCharacter
    {χ : closedSubgroupPoints (generalLinear F n) v (generalLinearBorel n v) →* ℂˣ} (hχ : IsUnramifiedCharacter χ) :
    ∃ χ' : Fin n → v.Completionˣ →* ℂˣ, (∀ i, IsUnramifiedCharacter (χ' i)) ∧ generalLinearBorelCharacter χ' = χ := by
  have h : generalLinearBorelCharacter
      (fun i ↦ (χ.comp (generalLinearBorelTorus n v)).comp (MonoidHom.mulSingle (fun _ ↦ v.Completionˣ) i)) = χ := by
    ext b : 1
    refine Eq.trans ?_ (hχ.apply_eq_apply_generalLinearBorelTorus b).symm
    exact (map_prod (χ.comp (generalLinearBorelTorus n v))
      (fun i ↦ Pi.mulSingle i (generalLinearBorelDiagonal n v b i)) Finset.univ).symm.trans
        (congrArg (χ.comp (generalLinearBorelTorus n v)) (Finset.univ_prod_mulSingle _))
  exact ⟨_, isUnramifiedCharacter_generalLinearBorelCharacter_iff.mp (h.symm ▸ hχ), h⟩

end BorelCharacters

end Functoriality
