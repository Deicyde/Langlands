/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic
import Functoriality.Lemmas.ExceptionalCoordinates
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Lattice

/-!
# Roots of simply laced type as vectors of norm two

In a root system of type A, D or E a root is an integral combination `v` of the simple roots with `v ⬝ C v = 2`, where
`C` is the Cartan matrix. The first theorem says this for the roots of an arbitrary root pairing with a base of such a
type. So a count of vectors, as in `Functoriality.Lemmas.ExceptionalRoots`, is a count of roots.

For the types E₇ and E₆ the file then lists the positive roots in the numbering of the paper (`E7.positiveRoots` and
`E6.positiveRoots`, from the table of TauCeti) and reduces counts of roots to finite checks in these lists
(`E7.ncard_isRoot_and` and `E6.ncard_isRoot_and`).

The lists are used for Theorems 15.3, 19.7, 21.7, 21.12 and 21.13.
-/

@[expose] public section

open Finset Matrix TauCeti

namespace Functoriality

/-! ### Roots and vectors of norm two -/

section RootPairing

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- The coordinate vectors of the roots of the standard root datum of a simply laced type are the vectors of norm
two. -/
private theorem range_simpleRootCoefficients {t : DynkinType} (ht : t.IsSimplyLaced) (hv : t.Valid) :
    Set.range (t.simpleRootCoefficients hv) = t.cartanMatrix.normTwoShell := by
  ext v
  have h := t.norm_rootLattice_eq_two_iff ht hv
    ⟨fun j ↦ (v j : ℚ), (t.mem_rootLattice_carrier_iff ht _).2 fun j ↦ ⟨v j, rfl⟩⟩
  rw [t.norm_rootLattice_intCast ht v, ← dotProduct_mulVec] at h
  rw [mem_normTwoShell, ← Int.cast_inj (α := ℚ), Int.cast_ofNat, h]
  simp only [Set.mem_range, t.simpleRootCoefficients_eq_coroot hv ht, Subtype.ext_iff, funext_iff,
    DynkinType.coe_rootLatticeRoot_apply, Int.cast_inj]

/-- Let `b` be a base of simply laced type of a finite reduced crystallographic root pairing, and number the simple
roots in some way, with the matrix `A` as Cartan matrix. Then the integral vectors `v` with `v ⬝ A v = 2` are exactly
the coordinate vectors of the roots in terms of the simple roots. -/
theorem range_rootCoefficients_comp_eq_normTwoShell [Finite ι] [P.IsCrystallographic] [P.IsReduced] {b : P.Base}
    {t : DynkinType} (h : HasCartanType P b t) (ht : t.IsSimplyLaced) (hv : t.Valid) {κ : Type*} [Fintype κ]
    (e : κ ≃ b.support) {A : Matrix κ κ ℤ} (hA : ∀ i j, A i j = b.cartanMatrix (e i) (e j)) :
    Set.range (fun i ↦ b.rootCoefficients i ∘ e) = A.normTwoShell := by
  -- compare the roots with those of the standard root datum of the same type
  obtain ⟨f, hf⟩ := (hasCartanType_iff b t).1 h
  have := t.isReduced_simplyConnectedRootDatum hv
  let s := t.simpleSupportEquivSimplyConnectedBase hv
  let g := b.indexEquivOfCartanMatrixEq (t.simplyConnectedBase hv) (f.trans s) fun i j ↦ by
    simp [s, hf, t.cartanMatrix_simplyConnectedBase_apply hv]
  have hg (i : ι) : t.simpleRootCoefficients hv (g i) = (b.rootCoefficients i ∘ e) ∘ (e.trans f).symm := by
    ext k
    simp [t.simpleRootCoefficients_apply, g, s]
  have hA' : A.reindex (e.trans f) (e.trans f) = t.cartanMatrix := by
    ext i j
    simp [hA, hf]
  ext v
  rw [← comp_equiv_symm_mem_normTwoShell_reindex_iff (e.trans f), hA', ← range_simpleRootCoefficients ht hv,
    Set.mem_range, Set.mem_range, ← g.exists_congr_right]
  simp only [hg, (e.trans f).symm.surjective.injective_comp_right.eq_iff]

end RootPairing

/-! ### Lists of roots -/

/-- Let a property `q` of integral vectors hold for the vectors in the finite set `T` and their negatives and for no
others, and let `T` contain no vector together with its negative. Then the vectors with the property `q` and another
property `p` can be counted in `T`. -/
private theorem ncard_setOf_and {κ : Type*} [Fintype κ] {q : (κ → ℤ) → Prop} {T : Finset (κ → ℤ)}
    (h : ∀ v, q v ↔ v ∈ T ∨ -v ∈ T) (hT : ∀ v ∈ T, -v ∉ T) (p : (κ → ℤ) → Prop) [DecidablePred p] :
    {v | q v ∧ p v}.ncard = #{v ∈ T | p v} + #{v ∈ T | p (-v)} := by
  have hset : {v | q v ∧ p v} = ↑({v ∈ T | p v} ∪ {v ∈ T | p (-v)}.map (Equiv.neg _).toEmbedding) := by
    ext v
    simp [h, or_and_right]
  rw [hset, Set.ncard_coe_finset, card_union_of_disjoint, card_map]
  rw [Finset.disjoint_left]
  simp only [mem_filter, mem_map, not_exists, not_and, Equiv.coe_toEmbedding, Equiv.neg_apply]
  rintro _ ⟨hv, -⟩ w ⟨hw, -⟩ rfl
  exact hT w hw hv

namespace E7

/-- The positive roots of type E₇ in simple root coordinates. The list comes from TauCeti. -/
def positiveRoots : Finset (Fin 7 → ℤ) :=
  univ.map ⟨fun i ↦ DynkinType.e7PositiveCoroot i ∘ toBourbaki, by decide⟩

/-- The roots of type E₇ are the vectors in the list `positiveRoots` and their negatives. -/
theorem isRoot_iff {v : Fin 7 → ℤ} : IsRoot v ↔ v ∈ positiveRoots ∨ -v ∈ positiveRoots := by
  have hpos : ∀ v ∈ positiveRoots, IsRoot v := by decide
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- in the numbering of Bourbaki this is the list of TauCeti
    let τ : Equiv.Perm (Fin 7) := toBourbaki_involutive.toPerm
    have h' : v ∘ τ ∈ (CartanMatrix.E 7).normTwoShell := by
      rw [show CartanMatrix.E 7 = cartan.reindex τ τ by decide, show v ∘ τ = v ∘ τ.symm from rfl,
        comp_equiv_symm_mem_normTwoShell_reindex_iff]
      exact mem_normTwoShell_cartan.2 h
    rw [mem_normTwoShell, dotProduct_mulVec] at h'
    obtain ⟨k, hk⟩ := DynkinType.exists_e7Coroot_eq h'
    have hv : v = DynkinType.e7Coroot k ∘ toBourbaki := by
      rw [hk]
      ext i
      exact congrArg v (τ.left_inv i).symm
    rw [DynkinType.e7Coroot_apply] at hv
    simp only [positiveRoots, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    split_ifs at hv with hk'
    · exact .inl ⟨_, hv.symm⟩
    · exact .inr ⟨⟨k - 63, by omega⟩, by rw [hv]; ext i; simp⟩
  · rintro (h | h)
    · exact hpos v h
    · simpa [IsRoot, form, mulVec_neg] using hpos _ h

/-- The list `positiveRoots` consists of the roots of type E₇ with nonnegative coefficients. -/
theorem mem_positiveRoots {v : Fin 7 → ℤ} : v ∈ positiveRoots ↔ IsRoot v ∧ 0 ≤ v := by
  have h : ∀ v ∈ positiveRoots, 0 ≤ v ∧ ¬ 0 ≤ -v := by decide
  refine ⟨fun hv ↦ ⟨isRoot_iff.2 (.inl hv), (h v hv).1⟩, fun ⟨hv, hv₀⟩ ↦ (isRoot_iff.1 hv).resolve_right fun hv' ↦ ?_⟩
  exact (h _ hv').2 (by simpa using hv₀)

/-- To count the roots of type E₇ with a property `p`, count the vectors `v` in the list of positive roots that
satisfy `p`, and those for which `-v` satisfies `p`. -/
theorem ncard_isRoot_and (p : (Fin 7 → ℤ) → Prop) [DecidablePred p] :
    {v | IsRoot v ∧ p v}.ncard = #{v ∈ positiveRoots | p v} + #{v ∈ positiveRoots | p (-v)} :=
  ncard_setOf_and (fun _ ↦ isRoot_iff) (by decide) p

end E7

namespace E6

/-- The positive roots of type E₆ in simple root coordinates: the positive roots of type E₇ without the simple root at
the end of the longest arm. -/
def positiveRoots : Finset (Fin 6 → ℤ) := {v ∈ E7.positiveRoots | v 6 = 0}.image (· ∘ Fin.castSucc)

/-- The roots of type E₆ are the vectors in the list `positiveRoots` and their negatives. -/
theorem isRoot_iff {v : Fin 6 → ℤ} : IsRoot v ↔ v ∈ positiveRoots ∨ -v ∈ positiveRoots := by
  -- extend the vectors by zero to roots of type E₇
  have h6 (v : Fin 6 → ℤ) : (Fin.snoc v 0 : Fin 7 → ℤ) 6 = 0 := Fin.snoc_last ..
  have key (v : Fin 6 → ℤ) : v ∈ positiveRoots ↔ Fin.snoc v 0 ∈ E7.positiveRoots := by
    simp only [positiveRoots, mem_image, mem_filter]
    refine ⟨?_, fun h ↦ ⟨_, ⟨h, h6 v⟩, by ext; simp⟩⟩
    rintro ⟨w, ⟨hw, h0⟩, rfl⟩
    rwa [← h0, show Fin.snoc (w ∘ Fin.castSucc) (w 6) = w from Fin.snoc_init_self w]
  have hform : IsRoot v ↔ E7.IsRoot (Fin.snoc v 0) := by
    simp [IsRoot, E7.IsRoot, form, E7.form, cartan, dotProduct, mulVec, Fin.sum_univ_castSucc (n := 6), h6]
  have hneg : (Fin.snoc (-v) 0 : Fin 7 → ℤ) = -Fin.snoc v 0 := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [h6]
  rw [hform, E7.isRoot_iff, key, key, hneg]

/-- The list `positiveRoots` consists of the roots of type E₆ with nonnegative coefficients. -/
theorem mem_positiveRoots {v : Fin 6 → ℤ} : v ∈ positiveRoots ↔ IsRoot v ∧ 0 ≤ v := by
  have h : ∀ v ∈ positiveRoots, 0 ≤ v ∧ ¬ 0 ≤ -v := by decide
  refine ⟨fun hv ↦ ⟨isRoot_iff.2 (.inl hv), (h v hv).1⟩, fun ⟨hv, hv₀⟩ ↦ (isRoot_iff.1 hv).resolve_right fun hv' ↦ ?_⟩
  exact (h _ hv').2 (by simpa using hv₀)

/-- To count the roots of type E₆ with a property `p`, count the vectors `v` in the list of positive roots that
satisfy `p`, and those for which `-v` satisfies `p`. -/
theorem ncard_isRoot_and (p : (Fin 6 → ℤ) → Prop) [DecidablePred p] :
    {v | IsRoot v ∧ p v}.ncard = #{v ∈ positiveRoots | p v} + #{v ∈ positiveRoots | p (-v)} :=
  ncard_setOf_and (fun _ ↦ isRoot_iff) (by decide) p

end E6

end Functoriality
