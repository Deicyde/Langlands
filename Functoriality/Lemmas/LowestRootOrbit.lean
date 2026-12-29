/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalCoordinates
public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.NormTwoShell.Basic
import Functoriality.Lemmas.SimplyLacedRoots
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The orbit of the lowest root line under an abelian unipotent radical

Let `B` be a positive definite integral matrix with even diagonal, for example a Cartan matrix of type A, D or E.
TauCeti constructs a Lie algebra over `ℤ` with a root vector for every vector of norm two, see `Matrix.ShellLieAlgebra`.
This file works with the Lie algebra that it gives over a field `K` of any characteristic, and writes `e_β` for the root
vector of a root `β`.

* If no root has a coefficient larger than one at the node `a`, then the vectors `e_β` for the roots `β` with
  coefficient one at `a` span an abelian subalgebra `V` (`lie_eq_zero_of_apply_le_one`). This is the Lie algebra of the
  unipotent radical of a maximal parabolic subgroup.
* An element of `V` maps the line of a root vector `e_α` to itself exactly if it is a combination of the `e_β` with
  `⟨β, α⟩ ≥ 0` (`lie_shellRootVector_mem_span_iff`). So the tangent space of the orbit of this line has as its dimension
  the number of the other `β` (`finrank_map_mkQ_map_ad`).

Now let `a` be the end of a long arm in type E₆ or the end of the longest arm in type E₇, and let `θ` be the highest
root. For `α = -θ` the roots `β` that count are those with `⟨β, θ⟩ > 0`, or equivalently such that `β = θ` or `β - θ` is
a root. The theorems `E6.ncard_roots_node3_highestRoot`, `E6.ncard_roots_node5_highestRoot` and
`E7.ncard_roots_node6_highestRoot` count them: these are `11` of `16` and `17` of `27`. So these are the dimensions of
the orbits of the line of `e_{-θ}` (`E6.finrank_orbit_lowestRoot`, `E7.finrank_orbit_lowestRoot`).

This is used for Theorem 21.13, in characteristic two for type E₆ and in characteristic three for type E₇.
-/

@[expose] public section

open Finset Matrix Module TauCeti TensorProduct

namespace Functoriality

/-! ### Root vectors over a field -/

section General

variable {I : Type*} [Fintype I] {B : Matrix I I ℤ} (K : Type*) [Field K]

/-- The root vector `e_β` of a root `β` in the Lie algebra over `K`. -/
noncomputable def shellRootVector (β : B.normTwoShell) : K ⊗[ℤ] ShellLieAlgebra B := 1 ⊗ₜ ShellLieAlgebra.root B β

/-- The span of the root vectors `e_β` for the roots `β` in the set `S`. -/
noncomputable def shellRootSpan (S : Set B.normTwoShell) : Submodule K (K ⊗[ℤ] ShellLieAlgebra B) :=
  Submodule.span K (shellRootVector K '' S)

variable (B) in
/-- The basis of the Lie algebra over `K` that comes from the integral basis. -/
private noncomputable def fieldBasis : Basis (I ⊕ B.normTwoShell) K (K ⊗[ℤ] ShellLieAlgebra B) :=
  (ShellLieAlgebra.basis B).baseChange K

/-- The root vectors belong to this basis. -/
private theorem fieldBasis_inr (β : B.normTwoShell) : fieldBasis B K (.inr β) = shellRootVector K β := by
  simp [fieldBasis, shellRootVector, Basis.baseChange_apply]

/-- The root vectors are linearly independent. -/
private theorem linearIndependent_shellRootVector : LinearIndependent K (shellRootVector (B := B) K) := by
  have h := (fieldBasis B K).linearIndependent.comp _ Sum.inr_injective
  rwa [show fieldBasis B K ∘ Sum.inr = shellRootVector K from funext (fieldBasis_inr K)] at h

/-- The dimension of the span of root vectors is the number of the roots. -/
theorem finrank_shellRootSpan (S : Set B.normTwoShell) : finrank K (shellRootSpan K S) = S.ncard := by
  have h := linearIndependent_shellRootVector (B := B) K
  rw [shellRootSpan, finrank_span_set_eq_ncard (h.linearIndepOn S).id_image, Set.ncard_image_of_injective _ h.injective]

/-- A vector of norm two has a coordinate that is not zero in the field `K`. -/
private theorem exists_intCast_ne_zero (β : B.normTwoShell) : ∃ i, (β.1 i : K) ≠ 0 := by
  by_contra! h
  -- otherwise the vector is divisible by the characteristic, and its norm by the square of the characteristic
  simp only [CharP.intCast_eq_zero_iff K (ringChar K)] at h
  choose w hw using h
  have h2 := mem_normTwoShell.1 β.2
  rw [show β.1 = (ringChar K : ℤ) • w from funext hw, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at h2
  have h3 := Int.le_of_dvd two_pos (Dvd.intro _ h2)
  have h4 : ringChar K ≠ 1 := CharP.ringChar_ne_one
  have h5 : ringChar K ≠ 0 := fun h ↦ by simp [h] at h2
  have h6 : 2 ≤ (ringChar K : ℤ) := by omega
  nlinarith

variable [LinearOrder I] [Fact B.PosDef] [Fact (∀ i, Even (B i i))]

/-- The bracket of two root vectors comes from the integral Lie algebra. -/
private theorem lie_shellRootVector (β α : B.normTwoShell) :
    ⁅shellRootVector K β, shellRootVector K α⁆ = (1 : K) ⊗ₜ[ℤ] ShellLieAlgebra.rootBracket B β α := by
  simp [shellRootVector]

/-- If the roots in `S` have nonnegative inner products with the roots in `T`, then the spans of their root vectors
commute. -/
theorem lie_eq_zero_of_mem_shellRootSpan {S T : Set B.normTwoShell}
    (h : ∀ β ∈ S, ∀ γ ∈ T, 0 ≤ (β : I → ℤ) ⬝ᵥ B *ᵥ γ) {x y : K ⊗[ℤ] ShellLieAlgebra B} (hx : x ∈ shellRootSpan K S)
    (hy : y ∈ shellRootSpan K T) : ⁅x, y⁆ = 0 := by
  have hB : B.IsSymm := (Fact.out : B.PosDef).isHermitian.isSymm
  -- first let `y` be a root vector, then `x` is arbitrary
  have h1 (γ) (hγ : γ ∈ T) : shellRootSpan K S ≤ LinearMap.ker (LieAlgebra.ad K _ (shellRootVector K γ)) := by
    rw [shellRootSpan, Submodule.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply, lie_shellRootVector,
      ShellLieAlgebra.rootBracket_eq_zero_of_nonneg hB (hB.dotProduct_mulVec_comm ▸ h β hβ γ hγ), tmul_zero]
  have h2 : shellRootSpan K T ≤ LinearMap.ker (LieAlgebra.ad K _ x) := by
    rw [shellRootSpan, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply, ← lie_skew, ← LieAlgebra.ad_apply K,
      LinearMap.mem_ker.1 (h1 γ hγ hx), neg_zero]
  exact LinearMap.mem_ker.1 (h2 hy)

/-- For a root `β` with `⟨β, α⟩ < 0` there is a linear form that is `1` on `⁅e_β, e_α⁆` and zero on `e_α` and on
`⁅e_γ, e_α⁆` for all other roots `γ`. -/
private theorem exists_linearForm {β α : B.normTwoShell} (h : (β : I → ℤ) ⬝ᵥ B *ᵥ α < 0) :
    ∃ f : Dual K (K ⊗[ℤ] ShellLieAlgebra B), f (shellRootVector K α) = 0 ∧
      ∀ γ, f ⁅shellRootVector K γ, shellRootVector K α⁆ = if γ = β then 1 else 0 := by
  classical
  have hB : B.PosDef := Fact.out
  have hu (u : ℤˣ) : ((u : ℤ) : K) * ((u : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  by_cases hβ : (β : I → ℤ) + α = 0
  · -- the bracket is a multiple of the Cartan vector of `β`
    obtain ⟨i, hi⟩ := exists_intCast_ne_zero K β
    refine ⟨(((B.orderedSignForm β α).negOnePow : ℤ) * (β.1 i : K)⁻¹) • (fieldBasis B K).coord (.inl i), ?_, ?_⟩
    · simp [fieldBasis, shellRootVector, Basis.baseChange_repr_tmul]
    · intro γ
      have hγ : (γ : I → ℤ) + α = 0 ↔ γ = β := by rw [← hβ, add_left_inj, Subtype.coe_inj]
      rw [lie_shellRootVector, LinearMap.smul_apply, Basis.coord_apply, fieldBasis, Basis.baseChange_repr_tmul,
        ShellLieAlgebra.basis_repr_rootBracket_inl]
      simp only [hγ]
      split_ifs with hγ'
      · subst hγ'
        generalize (B.orderedSignForm γ.1 α.1).negOnePow = u
        simp
        field_simp
        linear_combination hu u
      · simp
  · -- the bracket is a multiple of the root vector of `β + α`
    have hm : (β : I → ℤ) + α ∈ B.normTwoShell := by
      rw [hB.isHermitian.isSymm.add_mem_normTwoShell_iff β.2 α.2]
      have := hB.neg_one_le_dotProduct_mulVec β.2 α.2 (fun h ↦ hβ (by rw [h, neg_add_cancel]))
      omega
    refine ⟨((B.orderedSignForm β α).negOnePow : ℤ) • (fieldBasis B K).coord (.inr ⟨_, hm⟩), ?_, ?_⟩
    · have : α ≠ ⟨_, hm⟩ := fun h ↦ ne_zero_of_mem_normTwoShell β.2 (by simpa using congrArg Subtype.val h)
      simp [fieldBasis, shellRootVector, Basis.baseChange_repr_tmul, this]
    · intro γ
      have hγ : (γ : I → ℤ) + α = β + α ↔ γ = β := by rw [add_left_inj, Subtype.coe_inj]
      rw [lie_shellRootVector, LinearMap.smul_apply, Basis.coord_apply, fieldBasis, Basis.baseChange_repr_tmul,
        ShellLieAlgebra.basis_repr_rootBracket_inr]
      simp only [hγ]
      split_ifs with hγ'
      · subst hγ'
        simpa using hu (B.orderedSignForm γ.1 α.1).negOnePow
      · simp

/-- Let `x` be a combination of the root vectors of the roots in `S`, and let `α` be a root. Then `x` maps the line of
`e_α` to itself exactly if only root vectors `e_β` with `⟨β, α⟩ ≥ 0` occur in `x`. -/
theorem lie_shellRootVector_mem_span_iff {S : Set B.normTwoShell} (α : B.normTwoShell) {x : K ⊗[ℤ] ShellLieAlgebra B}
    (hx : x ∈ shellRootSpan K S) :
    ⁅x, shellRootVector K α⁆ ∈ Submodule.span K {shellRootVector K α} ↔
      x ∈ shellRootSpan K {β ∈ S | 0 ≤ (β : I → ℤ) ⬝ᵥ B *ᵥ α} := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    -- write `x` as a combination of root vectors
    rw [shellRootSpan, Finsupp.mem_span_image_iff_linearCombination] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [shellRootSpan, Finsupp.mem_span_image_iff_linearCombination]
    refine ⟨l, fun β hβ ↦ ⟨hl hβ, ?_⟩, rfl⟩
    -- the linear form of the preceding lemma shows that the coefficient of `e_β` vanishes if `⟨β, α⟩ < 0`
    by_contra! hneg
    obtain ⟨f, hf, hf'⟩ := exists_linearForm K hneg
    refine Finsupp.mem_support_iff.1 hβ ?_
    have := congrArg f hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_lie] at this
    simpa [hf, hf'] using this.symm
  · -- the root vectors with `0 ≤ ⟨β, α⟩` commute with `e_α`
    intro h
    have h0 : ⁅x, shellRootVector K α⁆ = 0 := by
      refine lie_eq_zero_of_mem_shellRootSpan K (T := {α}) ?_ h (Submodule.subset_span ⟨α, rfl, rfl⟩)
      rintro β hβ _ rfl
      exact hβ.2
    exact h0 ▸ Submodule.zero_mem _

/-- Let `V` be the span of the root vectors of the roots in `S`, and let `α` be a root. The image of `[V, e_α]` modulo
the line of `e_α` has as its dimension the number of roots `β` in `S` with `⟨β, α⟩ < 0`.

If `V` is an abelian subalgebra as in `lie_eq_zero_of_apply_le_one`, then this is the dimension of the orbit of the line
of `e_α` under the vector group `V`: it is the rank of the differential at zero of the orbit map, and the root subgroups
of the other roots `β` in `S` fix `e_α`. -/
theorem finrank_map_mkQ_map_ad (S : Set B.normTwoShell) (α : B.normTwoShell) :
    finrank K (((shellRootSpan K S).map (LieAlgebra.ad K _ (shellRootVector K α))).map
      (Submodule.span K {shellRootVector K α}).mkQ) = {β ∈ S | (β : I → ℤ) ⬝ᵥ B *ᵥ α < 0}.ncard := by
  have := (Fact.out : B.PosDef).finite_normTwoShell.to_subtype
  rw [← Submodule.map_comp]
  -- the kernel is the stabilizer from the preceding theorem
  have hker : shellRootSpan K S ⊓ LinearMap.ker ((Submodule.span K {shellRootVector K α}).mkQ ∘ₗ
      LieAlgebra.ad K _ (shellRootVector K α)) = shellRootSpan K {β ∈ S | 0 ≤ (β : I → ℤ) ⬝ᵥ B *ᵥ α} := by
    ext x
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LieAlgebra.ad_apply, ← lie_skew, neg_mem_iff]
    refine ⟨fun h ↦ (lie_shellRootVector_mem_span_iff K α h.1).1 h.2, fun h ↦ ?_⟩
    have hx := Submodule.span_mono (Set.image_mono (Set.sep_subset ..)) h
    exact ⟨hx, (lie_shellRootVector_mem_span_iff K α hx).2 h⟩
  have h := ((Submodule.span K {shellRootVector K α}).mkQ ∘ₗ
    LieAlgebra.ad K _ (shellRootVector K α)).finrank_map_add_finrank_inf_ker (shellRootSpan K S)
  have hS : S \ {β ∈ S | (β : I → ℤ) ⬝ᵥ B *ᵥ α < 0} = {β ∈ S | 0 ≤ (β : I → ℤ) ⬝ᵥ B *ᵥ α} := by
    ext β
    simp +contextual
  rw [hker, finrank_shellRootSpan, finrank_shellRootSpan, ← hS,
    ← Set.ncard_sdiff_add_ncard_of_subset (Set.sep_subset S fun β ↦ (β : I → ℤ) ⬝ᵥ B *ᵥ α < 0)] at h
  omega

/-- If no root has a coefficient larger than one at the node `i`, then the root vectors of the roots with coefficient
one at `i` span an abelian subalgebra. -/
theorem lie_eq_zero_of_apply_le_one {i : I} (hi : ∀ β : B.normTwoShell, β.1 i ≤ 1) {x y : K ⊗[ℤ] ShellLieAlgebra B}
    (hx : x ∈ shellRootSpan K {β | β.1 i = 1}) (hy : y ∈ shellRootSpan K {β | β.1 i = 1}) : ⁅x, y⁆ = 0 := by
  have hB : B.PosDef := Fact.out
  refine lie_eq_zero_of_mem_shellRootSpan K (fun β hβ γ hγ ↦ ?_) hx hy
  have hβ : β.1 i = 1 := hβ
  have hγ : γ.1 i = 1 := hγ
  by_contra! hneg
  have h : β.1 ≠ -γ.1 := fun h ↦ by simp [h, hγ] at hβ
  -- otherwise the sum of the two roots is a root with coefficient two
  have h1 := hB.neg_one_le_dotProduct_mulVec β.2 γ.2 h
  have h2 : β.1 i + γ.1 i ≤ 1 := hi ⟨_, (hB.isHermitian.isSymm.add_mem_normTwoShell_iff β.2 γ.2).2 (by omega)⟩
  omega

end General

/-! ### Roots at the end of a long arm and the highest root -/

/-- A vector pairs with the highest root of E₆ to its coefficient at node `1`. -/
theorem E6.form_highestRoot (v : Fin 6 → ℤ) : E6.form v E6.highestRoot = v 1 := by
  rw [E6.form, show E6.cartan *ᵥ E6.highestRoot = Pi.single 1 1 by decide, dotProduct_single_one]

/-- A vector pairs with the highest root of E₇ to its coefficient at node `3`. -/
theorem E7.form_highestRoot (v : Fin 7 → ℤ) : E7.form v E7.highestRoot = v 3 := by
  rw [E7.form, show E7.cartan *ᵥ E7.highestRoot = Pi.single 3 1 by decide, dotProduct_single_one]

/-- The ends `3` and `5` of the long arms of E₆ are minuscule nodes: the coefficients of a root at these nodes are `-1`,
`0` or `1`. -/
theorem E6.IsRoot.abs_le_one {v : Fin 6 → ℤ} (hv : E6.IsRoot v) : |v 3| ≤ 1 ∧ |v 5| ≤ 1 := by
  have h : ∀ v ∈ E6.positiveRoots, |v 3| ≤ 1 ∧ |v 5| ≤ 1 := by decide
  exact (E6.isRoot_iff.1 hv).elim (h v) fun hv ↦ by simpa using h _ hv

/-- The end `6` of the longest arm of E₇ is a minuscule node: the coefficient of a root at this node is `-1`, `0` or
`1`. -/
theorem E7.IsRoot.abs_le_one {v : Fin 7 → ℤ} (hv : E7.IsRoot v) : |v 6| ≤ 1 := by
  have h : ∀ v ∈ E7.positiveRoots, |v 6| ≤ 1 := by decide
  exact (E7.isRoot_iff.1 hv).elim (h v) fun hv ↦ by simpa using h _ hv

/-- A root `v` of type E₆ pairs positively with the highest root `θ` exactly when `v = θ` or `v - θ` is a root. -/
theorem E6.form_highestRoot_pos_iff {v : Fin 6 → ℤ} (hv : E6.IsRoot v) :
    0 < E6.form v E6.highestRoot ↔ v = E6.highestRoot ∨ E6.IsRoot (v - E6.highestRoot) := by
  have h : ∀ v ∈ E6.positiveRoots, (0 < E6.form v E6.highestRoot ↔ v = E6.highestRoot ∨
      E6.IsRoot (v - E6.highestRoot)) ∧ ¬ 0 < E6.form (-v) E6.highestRoot ∧ -v ≠ E6.highestRoot ∧
      ¬ E6.IsRoot (-v - E6.highestRoot) := by decide
  rcases E6.isRoot_iff.1 hv with hv | hv
  · exact (h v hv).1
  · have := (h _ hv).2
    simp_all

/-- A root `v` of type E₇ pairs positively with the highest root `θ` exactly when `v = θ` or `v - θ` is a root. -/
theorem E7.form_highestRoot_pos_iff {v : Fin 7 → ℤ} (hv : E7.IsRoot v) :
    0 < E7.form v E7.highestRoot ↔ v = E7.highestRoot ∨ E7.IsRoot (v - E7.highestRoot) := by
  have h : ∀ v ∈ E7.positiveRoots, (0 < E7.form v E7.highestRoot ↔ v = E7.highestRoot ∨
      E7.IsRoot (v - E7.highestRoot)) ∧ ¬ 0 < E7.form (-v) E7.highestRoot ∧ -v ≠ E7.highestRoot ∧
      ¬ E7.IsRoot (-v - E7.highestRoot) := by decide
  rcases E7.isRoot_iff.1 hv with hv | hv
  · exact (h v hv).1
  · have := (h _ hv).2
    simp_all

/-- In type E₆ let `θ` be the highest root. Exactly `16` roots have coefficient one at the end `3` of a long arm, and
`11` of them pair positively with `θ`. Used for Theorem 21.13. -/
theorem E6.ncard_roots_node3_highestRoot :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1}.ncard = 16 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 3 = 1 ∧ 0 < E6.form v E6.highestRoot}.ncard = 11 := by
  rw [E6.ncard_isRoot_and, E6.ncard_isRoot_and]
  decide

/-- The analogue of `E6.ncard_roots_node3_highestRoot` for the end `5` of the other long arm. Used for
Theorem 21.13. -/
theorem E6.ncard_roots_node5_highestRoot :
    {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 5 = 1}.ncard = 16 ∧
      {v : Fin 6 → ℤ | E6.IsRoot v ∧ v 5 = 1 ∧ 0 < E6.form v E6.highestRoot}.ncard = 11 := by
  rw [E6.ncard_isRoot_and, E6.ncard_isRoot_and]
  decide

/-- In type E₇ let `θ` be the highest root. Exactly `27` roots have coefficient one at the end `6` of the longest arm,
and `17` of them pair positively with `θ`. Used for Theorem 21.13. -/
theorem E7.ncard_roots_node6_highestRoot :
    {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1}.ncard = 27 ∧
      {v : Fin 7 → ℤ | E7.IsRoot v ∧ v 6 = 1 ∧ 0 < E7.form v E7.highestRoot}.ncard = 17 := by
  rw [E7.ncard_isRoot_and, E7.ncard_isRoot_and]
  decide

/-! ### The orbit of the lowest root line -/

/-- The root `-θ` of type E₆, where `θ` is the highest root. -/
def E6.lowestRoot : E6.cartan.normTwoShell := ⟨-E6.highestRoot, E6.mem_normTwoShell_cartan.2 (by decide)⟩

/-- The root `-θ` of type E₇, where `θ` is the highest root. -/
def E7.lowestRoot : E7.cartan.normTwoShell := ⟨-E7.highestRoot, E7.mem_normTwoShell_cartan.2 (by decide)⟩

/-- To count elements of the set of roots of type E₆ means to count vectors. -/
private theorem E6.ncard_setOf_val (p : (Fin 6 → ℤ) → Prop) :
    {β : E6.cartan.normTwoShell | p β.1}.ncard = {v | E6.IsRoot v ∧ p v}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp [E6.mem_normTwoShell_cartan, and_comm]

/-- To count elements of the set of roots of type E₇ means to count vectors. -/
private theorem E7.ncard_setOf_val (p : (Fin 7 → ℤ) → Prop) :
    {β : E7.cartan.normTwoShell | p β.1}.ncard = {v | E7.IsRoot v ∧ p v}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp [E7.mem_normTwoShell_cartan, and_comm]

/-- Let `K` be a field and let `a` be the end `3` or `5` of a long arm in type E₆. The root vectors of the roots with
coefficient one at `a` span an abelian subalgebra. -/
theorem E6.lie_eq_zero_of_mem_shellRootSpan (K : Type*) [Field K] {a : Fin 6} (ha : a = 3 ∨ a = 5)
    {x y : K ⊗[ℤ] ShellLieAlgebra E6.cartan} (hx : x ∈ shellRootSpan K {β : E6.cartan.normTwoShell | β.1 a = 1})
    (hy : y ∈ shellRootSpan K {β : E6.cartan.normTwoShell | β.1 a = 1}) : ⁅x, y⁆ = 0 := by
  refine lie_eq_zero_of_apply_le_one K (fun β ↦ ?_) hx hy
  have h := (E6.mem_normTwoShell_cartan.1 β.2).abs_le_one
  obtain rfl | rfl := ha
  · exact (abs_le.1 h.1).2
  · exact (abs_le.1 h.2).2

/-- Let `K` be a field. The root vectors of the roots of type E₇ with coefficient one at the end `6` of the longest arm
span an abelian subalgebra. -/
theorem E7.lie_eq_zero_of_mem_shellRootSpan (K : Type*) [Field K] {x y : K ⊗[ℤ] ShellLieAlgebra E7.cartan}
    (hx : x ∈ shellRootSpan K {β : E7.cartan.normTwoShell | β.1 6 = 1})
    (hy : y ∈ shellRootSpan K {β : E7.cartan.normTwoShell | β.1 6 = 1}) : ⁅x, y⁆ = 0 :=
  lie_eq_zero_of_apply_le_one K (fun β ↦ (abs_le.1 (E7.mem_normTwoShell_cartan.1 β.2).abs_le_one).2) hx hy

/-- Let `K` be a field, let `a` be the end `3` or `5` of a long arm in type E₆, and let `V` be the span of the root
vectors of the roots with coefficient one at `a`. Then `V` has dimension `16`, and the orbit of the line of `e_{-θ}`
under `V` has dimension `11`, computed as in `finrank_map_mkQ_map_ad` from the image of `[V, e_{-θ}]` modulo this line.
Used for Theorem 21.13. -/
theorem E6.finrank_orbit_lowestRoot (K : Type*) [Field K] {a : Fin 6} (ha : a = 3 ∨ a = 5) :
    finrank K (shellRootSpan K {β : E6.cartan.normTwoShell | β.1 a = 1}) = 16 ∧
      finrank K (((shellRootSpan K {β : E6.cartan.normTwoShell | β.1 a = 1}).map
        (LieAlgebra.ad K _ (shellRootVector K E6.lowestRoot))).map
          (Submodule.span K {shellRootVector K E6.lowestRoot}).mkQ) = 11 := by
  rw [finrank_shellRootSpan, finrank_map_mkQ_map_ad]
  have h (β : E6.cartan.normTwoShell) :
      (β : Fin 6 → ℤ) ⬝ᵥ E6.cartan *ᵥ E6.lowestRoot < 0 ↔ 0 < E6.form β E6.highestRoot := by
    rw [E6.lowestRoot, mulVec_neg, dotProduct_neg, neg_lt_zero, E6.form]
  simp only [h, Set.mem_ofPred_eq]
  rw [E6.ncard_setOf_val (· a = 1), E6.ncard_setOf_val fun v ↦ v a = 1 ∧ 0 < E6.form v E6.highestRoot]
  obtain rfl | rfl := ha
  · exact E6.ncard_roots_node3_highestRoot
  · exact E6.ncard_roots_node5_highestRoot

/-- Let `K` be a field and let `V` be the span of the root vectors of the roots of type E₇ with coefficient one at the
end `6` of the longest arm. Then `V` has dimension `27`, and the orbit of the line of `e_{-θ}` under `V` has dimension
`17`, computed as in `finrank_map_mkQ_map_ad` from the image of `[V, e_{-θ}]` modulo this line. Used for
Theorem 21.13. -/
theorem E7.finrank_orbit_lowestRoot (K : Type*) [Field K] :
    finrank K (shellRootSpan K {β : E7.cartan.normTwoShell | β.1 6 = 1}) = 27 ∧
      finrank K (((shellRootSpan K {β : E7.cartan.normTwoShell | β.1 6 = 1}).map
        (LieAlgebra.ad K _ (shellRootVector K E7.lowestRoot))).map
          (Submodule.span K {shellRootVector K E7.lowestRoot}).mkQ) = 17 := by
  rw [finrank_shellRootSpan, finrank_map_mkQ_map_ad]
  have h (β : E7.cartan.normTwoShell) :
      (β : Fin 7 → ℤ) ⬝ᵥ E7.cartan *ᵥ E7.lowestRoot < 0 ↔ 0 < E7.form β E7.highestRoot := by
    rw [E7.lowestRoot, mulVec_neg, dotProduct_neg, neg_lt_zero, E7.form]
  simp only [h, Set.mem_ofPred_eq]
  rw [E7.ncard_setOf_val (· 6 = 1), E7.ncard_setOf_val fun v ↦ v 6 = 1 ∧ 0 < E7.form v E7.highestRoot]
  exact E7.ncard_roots_node6_highestRoot

end Functoriality
