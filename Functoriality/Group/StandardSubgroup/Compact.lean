/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.PinnedForm
import Functoriality.Group.StandardSubgroup.Bounded
import Functoriality.Group.StandardSubgroup.Points

/-!
# The standard subgroup of a pinned form is compact and open

Let `P` be a pinned form of `H`, with the split group `H₀`, and let `v` be a place. The standard subgroup of `H(F_v)`
consists of the elements whose image in `H₀` has values that are integral over the ring of integers of `F_v`. This file
proves that it is compact and open, at every place. There is no condition on the ramification.

* `PinnedForm.isOpen_standardSubgroup`: the standard subgroup is open.
* `PinnedForm.isCompact_standardSubgroup`: the standard subgroup is compact.

*Proof.* The functions on `H₀` and the functions on `H` generate the same algebra over the algebraic closure of `F`. So
the value of a function on `H₀` at `h ∈ H(F_v)` is a linear combination of values of functions on `H`, with coefficients
that do not depend on `h` and have a common denominator in the ring of integers of `F_v`. So the integrality of a value
on `H₀` is an open condition on `h`, and for finitely many generators this gives an open subgroup. In the other
direction, a function on `H` is bounded on the standard subgroup (`PinnedForm.exists_forall_mul_mem_integers`), and the
ring of integers of `F_v` is compact.
-/

@[expose] public section

open TauCeti Topology
open scoped PlaceCompletionExtension TauCeti.PointTopology TensorProduct

namespace Functoriality.PinnedForm

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : PinnedForm k H) {v : Place k F}

/-- The integral elements of the algebraic closure of `F_v` are a module over the ring of integers of `F_v`. -/
private theorem algebraMap_mul_mem_closureIntegers {x : v.Completion} (hx : x ∈ v.completionPlace.integers)
    {y : AlgebraicClosure v.Completion} (hy : y ∈ closureIntegers v) :
    algebraMap v.Completion (AlgebraicClosure v.Completion) x * y ∈ closureIntegers v :=
  mul_mem (isIntegral_algebraMap (R := v.completionPlace.integers) (x := ⟨x, hx⟩)) hy

/-- An element of the algebraic closure of `F_v` has a denominator in the ring of integers of `F_v`. -/
private theorem exists_mul_mem_closureIntegers (y : AlgebraicClosure v.Completion) :
    ∃ d ∈ v.completionPlace.integers, d ≠ 0 ∧
      algebraMap v.Completion (AlgebraicClosure v.Completion) d * y ∈ closureIntegers v := by
  have := Algebra.IsAlgebraic.trans v.completionPlace.integers v.Completion (AlgebraicClosure v.Completion)
  obtain ⟨d, hd, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := v.completionPlace.integers) y).exists_integral_multiple
  exact ⟨d, d.2, by simpa using hd, by rwa [Algebra.smul_def] at h⟩

/-- The value at a point `h` of `H(F_v)` of a function on `H` with coefficients in the algebraic closure of `F`, for an
embedding `i` of the algebraic closures. -/
private noncomputable def value (i : PlaceEmbedding v) (h : Points H v.Completion) :
    AlgebraicClosure F ⊗[F] H.obj →ₐ[F] AlgebraicClosure v.Completion :=
  Algebra.TensorProduct.productMap i
    (((Algebra.ofId v.Completion (AlgebraicClosure v.Completion)).restrictScalars F).comp h.ofConv)

/-- The value of a function on `H` with coefficients depends continuously on the point: the difference of two values is
integral if the points are close to each other. -/
private theorem eventually_sub_mem (i : PlaceEmbedding v) (z : AlgebraicClosure F ⊗[F] H.obj)
    (h₀ : Points H v.Completion) : ∀ᶠ h in 𝓝 h₀, value i h z - value i h₀ z ∈ closureIntegers v := by
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    -- let `d` be a denominator of the coefficient; the value of `b` changes by an element of `d 𝒪_v`
    obtain ⟨d, -, hd₀, hd⟩ := exists_mul_mem_closureIntegers (i c)
    have hO : ∀ᶠ x in 𝓝 (h₀.ofConv b), d⁻¹ * (x - h₀.ofConv b) ∈ v.completionPlace.integers :=
      (v.isOpen_completionPlace_integers.preimage (by fun_prop : Continuous fun x ↦ d⁻¹ * (x - h₀.ofConv b))).mem_nhds
        (by simp)
    filter_upwards [(PointTopology.continuous_eval_ofConv b).continuousAt.eventually hO] with h hh
    have := algebraMap_mul_mem_closureIntegers hh hd
    have hd' : algebraMap v.Completion (AlgebraicClosure v.Completion) d ≠ 0 := by simpa using hd₀
    convert this using 1
    simp [value]
    field_simp
  | add x y hx hy =>
    filter_upwards [hx, hy] with h h₁ h₂
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem h₁ h₂

/-- The integrality of the value of a function on `H` with coefficients is an open condition on the point. -/
private theorem isOpen_setOf_value_mem (i : PlaceEmbedding v) (z : AlgebraicClosure F ⊗[F] H.obj) :
    IsOpen {h : Points H v.Completion | value i h z ∈ closureIntegers v} := by
  refine isOpen_iff_mem_nhds.2 fun h₀ hh₀ ↦ ?_
  filter_upwards [eventually_sub_mem i z h₀] with h hh
  simpa using add_mem hh hh₀

/-- The value of a function on the split group with a coefficient. -/
private theorem value_equiv_tmul (i : PlaceEmbedding v) (h : Points H v.Completion)
    (c : AlgebraicClosure F) (a : P.split) :
    value i h (P.equiv (c ⊗ₜ a)) = i c * (P.splitPoint i h).ofConv a := by
  have hc : P.equiv (c ⊗ₜ 1) = c ⊗ₜ 1 := AlgHomClass.commutes P.equiv c
  have h₁ : c ⊗ₜ[k] a = (c ⊗ₜ[k] (1 : P.split)) * ((1 : AlgebraicClosure F) ⊗ₜ[k] a) := by simp
  rw [h₁, map_mul, hc, map_mul, P.splitPoint_apply]
  simp [value]

variable [IsGlobalFunctionField k F]

/-- **The standard subgroup is open.** -/
theorem isOpen_standardSubgroup (v : Place k F) :
    IsOpen (P.standardSubgroup v : Set (Points H v.Completion)) := by
  let i : PlaceEmbedding v := IsAlgClosed.lift
  -- it is enough to know that the values at finitely many generators of the algebra of functions on `H₀` are integral
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := P.split)
  have h : (P.standardSubgroup v : Set (Points H v.Completion)) =
      ⋂ a ∈ s, {h | value i h (P.equiv (1 ⊗ₜ a)) ∈ closureIntegers v} := by
    ext h
    simp only [SetLike.mem_coe, P.mem_standardSubgroup_iff i, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hh a _ ↦ P.splitPoint_apply i h a ▸ hh a, fun hh a ↦ ?_⟩
    have hle : Algebra.adjoin k (s : Set P.split) ≤ (closureIntegers v).comap (P.splitPoint i h).ofConv :=
      Algebra.adjoin_le fun a ha ↦ (congrArg (· ∈ closureIntegers v) (P.splitPoint_apply i h a)).mpr (hh a ha)
    exact hle (hs ▸ Algebra.mem_top)
  rw [h]
  exact isOpen_biInter_finset fun a _ ↦ isOpen_setOf_value_mem i _

/-- **The standard subgroup is compact.** -/
theorem isCompact_standardSubgroup (v : Place k F) :
    IsCompact (P.standardSubgroup v : Set (Points H v.Completion)) := by
  -- the values of every function `b` on `H` have a common denominator `d b`
  have h (b : H.obj) : ∃ d ≠ 0, ∀ h ∈ P.standardSubgroup v, d * h.ofConv b ∈ v.completionPlace.integers := by
    obtain ⟨d, hd₀, hd⟩ := P.exists_forall_mul_mem_integers v b
    exact ⟨d, by simpa using hd₀, hd⟩
  choose d hd₀ hd using h
  -- so the standard subgroup is a closed subset of a compact set
  have hK (b : H.obj) : IsCompact {x : v.Completion | d b * x ∈ v.completionPlace.integers} :=
    (Homeomorph.mulLeft₀ (d b) (hd₀ b)).isClosedEmbedding.isCompact_preimage
      (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace v.completionPlace.integers)))
  have he : IsClosedEmbedding fun (h : Points H v.Completion) (b : H.obj) ↦ h.ofConv b :=
    (PointTopology.isClosedEmbedding_eval_generators (a := id) (by simp)).comp
      PointTopology.isHomeomorph_ofConv.isClosedEmbedding
  exact (he.isCompact_preimage (isCompact_univ_pi hK)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (P.isOpen_standardSubgroup v)) fun h hh b _ ↦ hd b h hh

end Functoriality.PinnedForm
