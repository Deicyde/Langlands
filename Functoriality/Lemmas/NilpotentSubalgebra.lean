/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.PID
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Engel
import TauCeti.Algebra.Lie.Killing.EndSubalgebra
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.NilpotentExtension
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.LinearAlgebra.End.Adjoin

/-!
# Subalgebras of nilpotent elements in a reductive Lie algebra

Let `L` be a Lie algebra over an algebraically closed field of characteristic zero whose radical is its center, `S` a
set of automorphisms of `L`, and `U₀` a subalgebra that is stable under `S` and whose elements are nilpotent, which
means here that `ad x` is nilpotent. Let `ρ` be a faithful representation of `L`. This file constructs an element `x`
of `L` that attracts `U₀` and that `S` almost fixes (`exists_basis_apply_eq_intCast_smul_of_stable`). It comes with a
subspace `U` of `L`, and they have the following properties:

* The endomorphism `ρ x` is diagonal in some basis, with integral eigenvalues.
* The elements of `U` raise the eigenvalues of `ρ x`.
* The space `U` contains `σ x - x` for each `σ` in `S`, and it contains each element of `U₀` up to a central element.

If `L` is the Lie algebra of an algebraic group and `S` consists of the adjoint actions of points of the group, then
`x` is the differential of a cocharacter, and these points lie in its parabolic subgroup. So the construction replaces
the theorem of Borel and Tits that a unipotent subgroup lies in the unipotent radical of a parabolic subgroup which
contains its normalizer. The file `Functoriality.Lemmas.CompletelyReducible` uses it in this way. For Lie algebras,
that theorem is in Bourbaki, Chapter VIII, §10.

## The proof

The Lie algebra `L` is the direct sum of its center and of its derived algebra, which is semisimple. So let `L` be
semisimple. The proof constructs a semisimple element `s` with rational eigenvalues in `ρ`
(`exists_isSemisimple_ad_forall_sub_mem`), and `x` is a multiple of `s`.

Let `κ` be the Killing form, and let `U` be a maximal subalgebra among those that are stable under `S`, consist of
nilpotent elements and contain `U₀`. Let `N` be its normalizer.

*First step.* The orthogonal complement of `N` is `U`, so that the complement of `U` is `N`. By the theorem of Engel
`U` is orthogonal to `N`. Conversely let `x` in `N` be orthogonal to `N`, and let `x'` be its semisimple part. For a
`ℚ`-linear map `f : K → ℚ` there is an element `y` of `L`, a *replica* of `x'`, that acts as multiplication by `f a`
on the eigenvectors of `x'` for the eigenvalue `a` (`exists_replica`). It lies in `N`, and `0 = κ(x, y) = κ(x', y)`.
The value of `f` at this number is the sum of the squares of the `f a`, so that all `f a` vanish. Hence `x' = 0`, and
`x` is nilpotent. The elements of `N` that are orthogonal to `N` so form a stable subalgebra of nilpotent elements,
and this is `U` because `U` is maximal. By Engel's theorem again, all elements that are orthogonal to `N` lie in `N`.

*Second step.* There is a semisimple `s` in `N` such that `κ(s, q)` is the trace of `ad q` on `U` for all `q` in `N`.
There is such an element of `L` because `κ` is nondegenerate. It lies in `N` by the first step, its nilpotent part
lies in `U`, and an automorphism in `S` changes it by an element that is orthogonal to `N`.

*Third step.* The eigenvalues of `s` are rational: a replica `y` for a map `f` with `f 1 = 0` satisfies
`f (κ(s, y)) = 0` because `κ(s, y)` is a trace and so rational. As before, this implies `y = 0`.

*Fourth step.* Let `a` be an eigenvalue of `ad s` on `U`. By Engel's theorem there is an eigenvector `e` in `U` that
commutes with the elements of `U` of eigenvalue `0`. It belongs to an `sl₂` triple `(h, e, f)` with `[s, h] = 0`, by
the theorem of Jacobson and Morozov. Then `h` is orthogonal to `U` and so lies in `N`. We get
`(a / 2) κ(h, h) = a κ(e, f) = κ(s, h)`, and this is the trace of `ad h` on `U`. The Killing form of the integral
element `h` is positive. The trace is positive too, by the theory of `sl₂`: a power of `ad e` maps the vectors of
weight `-m` injectively to the vectors of weight `m` and preserves `U`, and `f` does not lie in `U`
(`exists_trace_restrict_eq_intCast`). So `a` is positive.

## References

* A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs I*, Invent. Math. 12
  (1971).
* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VIII, §10.
-/

@[expose] public section

open LieAlgebra Module LinearMap

namespace Functoriality

/-! ### Semisimple endomorphisms -/

section LinearAlgebra

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {T Y : End K V}

/-- **Induction on eigenvectors.** Let `P` be a subspace that is stable under the semisimple endomorphism `T`. A
property of vectors that is additive holds on `P` if it holds for the eigenvectors of `T` in `P`. -/
private theorem induction_eigenvector (hT : T.IsSemisimple) {P : Submodule K V} (hP : ∀ v ∈ P, T v ∈ P)
    {p : V → Prop} (h : ∀ a : K, ∀ v ∈ P, T v = a • v → p v) (h0 : p 0) (hadd : ∀ v w, p v → p w → p (v + w))
    {v : V} (hv : v ∈ P) : p v := by
  have h1 := P.eq_iSup_inf_genEigenspace (f := T) 1 hP hT.iSup_eigenspace_eq_top
  rw [h1] at hv
  induction hv using Submodule.iSup_induction' with
  | mem a v hv => exact h a v hv.1 (End.mem_eigenspace_iff.1 hv.2)
  | zero => exact h0
  | add v w _ _ hv hw => exact hadd v w hv hw

/-- The functional calculus of a semisimple endomorphism `T`: for each function `g` there is an endomorphism that acts
as multiplication by `g a` on the eigenvectors of `T` for the eigenvalue `a`. -/
private theorem exists_forall_apply_eq_smul (hT : T.IsSemisimple) (g : K → K) :
    ∃ Y : End K V, ∀ a v, T v = a • v → Y v = g a • v := by
  obtain ⟨b, d, hb⟩ := End.exists_basis_apply_eq_smul hT.iSup_eigenspace_eq_top
  refine ⟨b.constr K fun i ↦ g (d i) • b i, fun a v hv ↦ ?_⟩
  have h1 (i) : b.repr v i * d i = b.repr v i * a := by
    have h2 : T v = ∑ i, (b.repr v i * d i) • b i := by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hb, smul_smul]
    have h3 := congrArg (fun w ↦ b.repr w i) (h2.symm.trans hv)
    simpa only [b.repr_sum_self, map_smul, smul_apply, smul_eq_mul, mul_comm a] using h3
  conv_rhs => rw [← b.sum_repr v]
  rw [Basis.constr_apply_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Basis.equivFun_apply, smul_smul, smul_smul]
  rcases eq_or_ne (b.repr v i) 0 with h | h
  · simp [h]
  · rw [mul_left_cancel₀ h (h1 i), mul_comm]

/-- A subspace that is stable under the semisimple endomorphism `T` is stable under each endomorphism which acts on the
eigenvectors of `T` by scalars. -/
private theorem apply_mem_of_forall_apply_eq_smul (hT : T.IsSemisimple) {g : K → K}
    (hY : ∀ a v, T v = a • v → Y v = g a • v) {P : Submodule K V} (hP : ∀ v ∈ P, T v ∈ P) {v : V}
    (hv : v ∈ P) : Y v ∈ P :=
  induction_eigenvector hT hP (p := fun v ↦ Y v ∈ P) (fun a v hv h ↦ by rw [hY a v h]; exact P.smul_mem _ hv)
    (by rw [map_zero]; exact P.zero_mem) (fun v w hv hw ↦ by rw [map_add]; exact P.add_mem hv hw) hv

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- The trace of an endomorphism that is diagonal in a basis. -/
private theorem trace_eq_sum_of_basis {ι : Type*} [Fintype ι] (b : Basis ι K V) {d : ι → K}
    (hb : ∀ i, Y (b i) = d i • b i) :
    trace K V Y = ∑ i, d i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag, LinearMap.toMatrix_apply, hb]

variable [CharZero K] {f : K →ₗ[ℚ] ℚ}

/-- The trace of `f T` is `f` of the trace of `T`. -/
private theorem trace_eq_apply_trace (hT : T.IsSemisimple) (hY : ∀ a v, T v = a • v → Y v = (f a : K) • v) :
    trace K V Y = (f (trace K V T) : K) := by
  obtain ⟨b, d, hb⟩ := End.exists_basis_apply_eq_smul hT.iSup_eigenspace_eq_top
  rw [trace_eq_sum_of_basis b fun i ↦ hY _ _ (hb i), trace_eq_sum_of_basis b hb, map_sum, Rat.cast_sum]

/-- The trace of `f T` on a stable subspace is `f` of the trace of `T`. -/
private theorem trace_restrict_eq_apply_trace (hT : T.IsSemisimple) (hY : ∀ a v, T v = a • v → Y v = (f a : K) • v)
    {P : Submodule K V} (hP : ∀ v ∈ P, T v ∈ P) (hP' : ∀ v ∈ P, Y v ∈ P) :
    trace K P (Y.restrict hP') = (f (trace K P (T.restrict hP)) : K) :=
  trace_eq_apply_trace (End.IsSemisimple.restrict hP hT) fun a v hv ↦ Subtype.ext <|
    hY a v (by simpa using congrArg Subtype.val hv)

/-- If `f` vanishes at the trace of `T * f T`, then `f T = 0`: this value of `f` is a sum of squares. -/
private theorem eq_zero_of_apply_trace_mul_eq_zero (hT : T.IsSemisimple) (hY : ∀ a v, T v = a • v → Y v = (f a : K) • v)
    (h : f (trace K V (T * Y)) = 0) : Y = 0 := by
  obtain ⟨b, d, hb⟩ := End.exists_basis_apply_eq_smul hT.iSup_eigenspace_eq_top
  have hTY (i) : (T * Y) (b i) = ((f (d i) : ℚ) • d i) • b i := by
    rw [mul_apply_eq_comp, hY _ _ (hb i), map_smul, hb, smul_smul, Rat.smul_def]
  rw [trace_eq_sum_of_basis b hTY, map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at h
  exact b.ext fun i ↦ by rw [hY _ _ (hb i), mul_self_eq_zero.1 (h i (Finset.mem_univ i))]; simp

/-- **The trace of the neutral element on a subspace that is stable under the raising operator.** Let `H`, `E`, `F`
satisfy the relations of `sl₂`, and let `U` be stable under `H` and `E`. For `m ≥ 0` the power `E ^ m` embeds the part
of `U` of weight `-m` into the part of weight `m`, so the trace of `H` on `U` is not negative. It is positive if the
embedding is not surjective for `m = 2`. -/
private theorem exists_trace_restrict_eq_intCast {H E F : End K V} (hhe : H * E - E * H = 2 • E)
    (hhf : H * F - F * H = -(2 • F)) (hef : E * F - F * E = H) (hss : H.IsSemisimple)
    (hint : ∀ μ, H.HasEigenvalue μ → ∃ m : ℤ, μ = m) {U : Submodule K V} (hHU : ∀ v ∈ U, H v ∈ U)
    (hEU : ∀ v ∈ U, E v ∈ U) {w : V} (hw : H w = (-2 : K) • w) (hwU : w ∉ U) (hEw : (E ^ 2) w ∈ U) :
    ∃ n : ℤ, 0 < n ∧ trace K U (H.restrict hHU) = n := by
  classical
  set T : End K U := H.restrict hHU
  have hT : T.IsSemisimple := End.IsSemisimple.restrict hHU hss
  let D (m : ℤ) : ℕ := finrank K (T.eigenspace (m : K))
  have hEUm (m : ℕ) : ∀ v ∈ U, (E ^ m) v ∈ U := by
    induction m with
    | zero => exact fun v hv ↦ hv
    | succ m ih => exact fun v hv ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hEU _ (ih v hv)
  -- the embedding of the part of weight `-m` into the part of weight `m`
  have hmem {μ : K} {v : U} : v ∈ T.eigenspace μ ↔ H v = μ • (v : V) := by
    rw [End.mem_eigenspace_iff, Subtype.ext_iff]; rfl
  have hJ (m : ℕ) (v) (hv : v ∈ T.eigenspace ((-m : ℤ) : K)) :
      (E ^ m).restrict (hEUm m) v ∈ T.eigenspace ((m : ℤ) : K) := by
    rw [hmem] at hv ⊢
    have h := TauCeti.Sl2.e_pow_apply_mem_eigenspace hhe (End.mem_eigenspace_iff.2 hv) m
    rw [End.mem_eigenspace_iff] at h
    refine h.trans (congrArg (· • _) ?_)
    push_cast
    ring
  have hJinj (m : ℕ) : Function.Injective (((E ^ m).restrict (hEUm m)).restrict (hJ m)) := by
    intro x y hxy
    have h := TauCeti.Sl2.injOn_e_pow_eigenspace_neg hhe hhf hef (le_refl m)
    refine Subtype.ext (Subtype.ext (h ?_ ?_ (congrArg Subtype.val (congrArg Subtype.val hxy))))
    · have := hmem.1 x.2
      exact End.mem_eigenspace_iff.2 (this.trans (by push_cast; rfl))
    · have := hmem.1 y.2
      exact End.mem_eigenspace_iff.2 (this.trans (by push_cast; rfl))
  have hle (m : ℕ) : D (-m) ≤ D m := LinearMap.finrank_le_finrank_of_injective (hJinj m)
  have hlt : D (-2) < D 2 := by
    refine lt_of_le_of_ne (hle 2) fun h ↦ hwU ?_
    obtain ⟨⟨⟨x, hxU⟩, hx⟩, hxw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 (hJinj 2)
      ⟨⟨_, hEw⟩, hmem.2 (by
        have h := TauCeti.Sl2.e_pow_apply_mem_eigenspace hhe (End.mem_eigenspace_iff.2 hw) 2
        rw [End.mem_eigenspace_iff] at h
        refine h.trans (congrArg (· • _) ?_)
        push_cast
        ring)⟩
    have h1 : (E ^ 2) x = (E ^ 2) w := congrArg Subtype.val (congrArg Subtype.val hxw)
    have h2 := TauCeti.Sl2.injOn_e_pow_eigenspace_neg hhe hhf hef (le_refl 2)
      (End.mem_eigenspace_iff.2 ((hmem.1 hx).trans (by push_cast; rfl)))
      (End.mem_eigenspace_iff.2 (hw.trans (by push_cast; rfl))) h1
    exact h2 ▸ hxU
  -- a finite set of integers that is stable under the sign and contains the weights
  have hfin : {m : ℤ | T.HasEigenvalue (m : K)}.Finite :=
    T.finite_hasEigenvalue.preimage (Int.cast_injective.injOn)
  let Z₀ : Finset ℤ := insert 2 hfin.toFinset
  let Z : Finset ℤ := Z₀ ∪ Z₀.image Neg.neg
  have hmemZ (m : ℤ) : m ∈ Z ↔ m ∈ Z₀ ∨ -m ∈ Z₀ := by
    simp only [Z, Finset.mem_union, Finset.mem_image, neg_eq_iff_eq_neg, exists_eq_right]
  have hZ (m : ℤ) : -m ∈ Z ↔ m ∈ Z := by rw [hmemZ, hmemZ, neg_neg, or_comm]
  have hZT (μ : K) (hμ : T.HasEigenvalue μ) : μ ∈ Z.image ((↑) : ℤ → K) := by
    obtain ⟨m, rfl⟩ := hint μ (by
      obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
      exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hmem.1 hv), fun h ↦ hv0 (Subtype.ext h)⟩)
    exact Finset.mem_image_of_mem _ ((hmemZ m).2 (.inl (by simp [Z₀, hμ])))
  have htr : trace K U T = ((∑ m ∈ Z, m * D m : ℤ) : K) := by
    have h := T.trace_pow_eq_sum_finrank _ hZT 1
    rw [pow_one, Finset.sum_image Int.cast_injective.injOn] at h
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_one, hT.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  refine ⟨_, ?_, htr⟩
  have h1 : ∑ m ∈ Z, m * (D m : ℤ) = ∑ m ∈ Z, -m * (D (-m) : ℤ) :=
    Finset.sum_equiv (Equiv.neg ℤ) (fun m ↦ (hZ m).symm) (fun m _ ↦ by simp)
  have h2 : 0 < ∑ m ∈ Z, m * ((D m : ℤ) - D (-m)) := by
    refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨2, (hmemZ 2).2 (.inl (by simp [Z₀])), ?_⟩
    · obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
      · exact mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast hle n))
      · exact mul_nonneg_of_nonpos_of_nonpos (by simp) (sub_nonpos.2 (by rw [neg_neg]; exact_mod_cast hle n))
    · exact mul_pos two_pos (sub_pos.2 (by exact_mod_cast hlt))
  have h3 : ∑ m ∈ Z, m * ((D m : ℤ) - D (-m)) = 2 * ∑ m ∈ Z, m * (D m : ℤ) := by
    rw [two_mul]
    nth_rw 2 [h1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

omit [CharZero K] in
/-- The trace of the square of a semisimple endomorphism with integral eigenvalues is a positive integer. -/
private theorem exists_trace_mul_self_eq_intCast {H : End K V} (hss : H.IsSemisimple)
    (hint : ∀ μ, H.HasEigenvalue μ → ∃ m : ℤ, μ = m) (h0 : H ≠ 0) : ∃ n : ℤ, 0 < n ∧ trace K V (H * H) = n := by
  obtain ⟨b, d, hb⟩ := End.exists_basis_apply_eq_smul hss.iSup_eigenspace_eq_top
  choose m hm using fun i ↦
    hint (d i) (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩)
  have h1 : trace K V (H * H) = ((∑ i, m i * m i : ℤ) : K) := by
    rw [trace_eq_sum_of_basis b (d := fun i ↦ d i * d i) fun i ↦ by
      rw [mul_apply_eq_comp, hb, map_smul, hb, smul_smul]]
    push_cast
    simp [hm]
  refine ⟨_, (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).lt_of_ne' fun h ↦ h0 (b.ext fun i ↦ ?_), h1⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _] at h
  rw [hb, hm, mul_self_eq_zero.1 (h i (Finset.mem_univ i))]
  simp

end LinearAlgebra

/-! ### Replicas -/

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L]

/-- **Replicas.** Let `ρ` be a faithful representation and `s` a semisimple element. For each `ℚ`-linear map
`f : K → ℚ` there is an element of `L` that acts as multiplication by `f a` on the eigenvectors of `s` for the
eigenvalue `a`, in `ρ` and in the adjoint representation. -/
private theorem exists_replica {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ρ : L →ₗ⁅K⁆ End K V}
    (hρ : Function.Injective ρ) {s : L} (hs : (ad K L s).IsSemisimple) (f : K →ₗ[ℚ] ℚ) :
    ∃ y : L, (∀ a v, ρ s v = a • v → ρ y v = (f a : K) • v) ∧
      ∀ a z, ad K L s z = a • z → ad K L y z = (f a : K) • z := by
  have hs' : (ρ s).IsSemisimple := (ρ.isSemisimple_apply_iff_isSemisimple_ad hρ s).2 hs
  obtain ⟨Y, hY⟩ := exists_forall_apply_eq_smul hs' fun a ↦ (f a : K)
  have hYz (a z) (h : ad K L s z = a • z) : ⁅Y, ρ z⁆ = (f a : K) • ρ z := by
    rw [ad_apply] at h
    refine LinearMap.ext fun v ↦ induction_eigenvector hs' (P := ⊤) (fun _ _ ↦ trivial)
      (p := fun v ↦ ⁅Y, ρ z⁆ v = ((f a : K) • ρ z) v) (fun c v _ hv ↦ ?_) (by simp)
      (fun v w hv hw ↦ by rw [map_add, map_add, hv, hw]) (v := v) trivial
    have h2 : ρ s (ρ z v) = (a + c) • ρ z v := by
      have h3 := congr($(ρ.map_lie s z) v)
      rw [h, map_smul, LieRing.of_associative_ring_bracket] at h3
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv, map_smul] at h3
      rw [add_smul, h3, sub_add_cancel]
    rw [LieRing.of_associative_ring_bracket]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply]
    rw [hY _ _ h2, hY _ _ hv, map_smul, ← sub_smul, map_add]
    push_cast
    rw [add_sub_cancel_right]
  let e := LieEquiv.ofInjective ρ hρ
  have : IsKilling K ρ.range := e.isKilling
  have hstab (W : LieSubmodule K ρ.range V) (w) (hw : w ∈ W) : ρ s w ∈ W :=
    W.lie_mem (x := ⟨ρ s, s, rfl⟩) hw
  have hinv (W : LieSubmodule K ρ.range V) (w) (hw : w ∈ W) : Y w ∈ W :=
    apply_mem_of_forall_apply_eq_smul hs' hY (P := W.toSubmodule) (hstab W) hw
  suffices hmem : Y ∈ ρ.range by
    obtain ⟨y, rfl⟩ := hmem
    exact ⟨y, hY, fun a z h ↦ hρ (by rw [ad_apply, map_smul, ← hYz a z h]; exact ρ.map_lie y z)⟩
  refine ρ.range.mem_of_forall_lie_mem Y (fun z hz ↦ ?_) hinv fun W ↦ ?_
  · obtain ⟨z, rfl⟩ := hz
    refine induction_eigenvector hs (P := ⊤) (fun _ _ ↦ trivial) (p := fun z ↦ ⁅Y, ρ z⁆ ∈ ρ.range)
      (fun a z _ h ↦ ⟨(f a : K) • z, (map_smul ρ _ _).trans (hYz a z h).symm⟩) (by simp)
      (fun v w hv hw ↦ by rw [map_add, lie_add]; exact add_mem hv hw) (v := z) trivial
  · refine (trace_restrict_eq_apply_trace hs' hY (P := W.toSubmodule) (hstab W) (hinv W)).trans ?_
    rw [show trace K W.toSubmodule ((ρ s).restrict (hstab W)) = 0 from ρ.range.trace_restrict_eq_zero_of_mem
      (TauCeti.derivedSeries_one_eq_top_of_isKilling K _) ⟨s, rfl⟩ W, map_zero, Rat.cast_zero]

/-! ### Maximal stable subalgebras of nilpotent elements -/

omit [IsAlgClosed K] [CharZero K] [IsKilling K L] in
/-- **Engel's filtration** of `L` for a subalgebra of nilpotent elements. -/
private theorem exists_filtration_ad {U : LieSubalgebra K L} (hU : ∀ x ∈ U, IsNilpotent (ad K L x)) :
    ∃ F : ℕ → Submodule K L, F 0 = ⊥ ∧ (∀ {k v}, v ∈ F (k + 1) ↔ ∀ x ∈ U, ⁅x, v⁆ ∈ F k) ∧ ∃ m, F m = ⊤ := by
  obtain ⟨F, hF0, hFs, -, hF⟩ := (U.map (ad K L)).exists_filtration_of_forall_isNilpotent (by
    rintro _ ⟨x, hx, rfl⟩
    exact hU x hx)
  refine ⟨F, hF0, fun {k v} ↦ hFs.trans ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, ?_⟩, hF⟩
  rintro h _ ⟨x, hx, rfl⟩
  exact h x hx

omit [IsAlgClosed K] [CharZero K] [IsKilling K L] in
/-- A subalgebra of nilpotent elements is orthogonal to its normalizer. -/
private theorem killingForm_eq_zero_of_mem_normalizer {U : LieSubalgebra K L} (hU : ∀ x ∈ U, IsNilpotent (ad K L x))
    {u q : L} (hu : u ∈ U) (hq : q ∈ U.normalizer) : killingForm K L u q = 0 := by
  obtain ⟨F, hF0, hFs, m, hFm⟩ := exists_filtration_ad hU
  have hqF (k) : ∀ v ∈ F k, ⁅q, v⁆ ∈ F k := by
    induction k with
    | zero =>
      rw [hF0]
      intro v hv
      rw [(Submodule.mem_bot K).1 hv, lie_zero]
      exact zero_mem _
    | succ k ih =>
      refine fun v hv ↦ hFs.2 fun x hx ↦ ?_
      rw [leibniz_lie x q v]
      exact add_mem (hFs.1 hv _ ((U.mem_normalizer_iff' q).1 hq x hx)) (ih _ (hFs.1 hv x hx))
  have h (k) : ∀ v ∈ F k, ((ad K L u * ad K L q) ^ k) v = 0 := by
    induction k with
    | zero => rw [hF0]; exact fun v hv ↦ (Submodule.mem_bot K).1 hv
    | succ k ih =>
      intro v hv
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (hFs.1 (hqF _ v hv) u hu)
  rw [killingForm_apply_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent
    ⟨m, LinearMap.ext fun v ↦ h m v (hFm ▸ Submodule.mem_top)⟩).eq_zero

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
/-- An element whose adjoint endomorphism is a polynomial in the one of an element of the normalizer lies in the
normalizer. -/
private theorem mem_normalizer_of_mem_adjoin {U : LieSubalgebra K L} {x y : L} (hx : x ∈ U.normalizer)
    (h : ad K L y ∈ Algebra.adjoin K {ad K L x}) : y ∈ U.normalizer := by
  refine (U.mem_normalizer_iff y).2 fun u hu ↦ (End.mem_invtSubmodule_iff_forall_mem_of_mem _).1
    (TauCeti.mem_invtSubmodule_of_mem_adjoin (p := U.toSubmodule) ?_ h) u hu
  rintro _ rfl
  exact (End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun u hu ↦ (U.mem_normalizer_iff x).1 hx u hu

/-- An element of the normalizer of `U` that is orthogonal to this normalizer is nilpotent. -/
private theorem isNilpotent_ad_of_forall_killingForm_eq_zero {U : LieSubalgebra K L} {x : L} (hx : x ∈ U.normalizer)
    (h : ∀ q ∈ U.normalizer, killingForm K L x q = 0) : IsNilpotent (ad K L x) := by
  obtain ⟨n, s, -, hsx, hn, hs, hns, rfl⟩ := TauCeti.exists_isNilpotent_ad_isSemisimple_ad (K := K) x
  have hinj : Function.Injective (ad K L) := (ad K L).ker_eq_bot.1 (ad_ker_eq_bot_of_hasTrivialRadical K L)
  have hsU := (U.mem_normalizer_iff s).1 (mem_normalizer_of_mem_adjoin hx hsx)
  suffices hs0 : ad K L s = 0 by rwa [map_add, hs0, add_zero]
  refine LinearMap.ext fun v ↦ induction_eigenvector hs (P := ⊤) (fun _ _ ↦ trivial)
    (p := fun v ↦ ad K L s v = 0) (fun a v _ hv ↦ ?_) (map_zero _)
    (fun v w hv hw ↦ by rw [map_add, hv, hw, add_zero]) (v := v) trivial
  rcases eq_or_ne v 0 with rfl | hv0
  · exact map_zero _
  suffices ha : a = 0 by rw [hv, ha, zero_smul]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ a).1 fun f ↦ ?_
  obtain ⟨y, hy, -⟩ := exists_replica hinj hs f
  have hyU : y ∈ U.normalizer := (U.mem_normalizer_iff y).2 fun u hu ↦
    apply_mem_of_forall_apply_eq_smul hs hy (P := U.toSubmodule) hsU hu
  have hyn : ⁅n, y⁆ = 0 := by
    rw [← lie_skew, neg_eq_zero]
    exact (hy 0 n (by rw [ad_apply, ← lie_skew, hns, neg_zero, zero_smul])).trans (by simp)
  have h1 : killingForm K L s y = 0 := by
    have h1 := h y hyU
    rwa [map_add, LinearMap.add_apply, killingForm, TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero hn hyn,
      zero_add] at h1
  have h2 := eq_zero_of_apply_trace_mul_eq_zero hs hy
    ((congrArg f ((killingForm_apply_apply K L s y).symm.trans h1)).trans (map_zero f))
  have h3 := hy a v hv
  rw [h2, LinearMap.zero_apply] at h3
  exact_mod_cast (smul_eq_zero.1 h3.symm).resolve_right hv0

/-- The subalgebra `U` consists of nilpotent elements and is stable under the automorphisms in `S`. -/
private def IsNilStable (S : Set (L ≃ₗ⁅K⁆ L)) (U : LieSubalgebra K L) : Prop :=
  (∀ x ∈ U, IsNilpotent (ad K L x)) ∧ ∀ σ ∈ S, ∀ x ∈ U, σ x ∈ U

variable {S : Set (L ≃ₗ⁅K⁆ L)} {U : LieSubalgebra K L}

omit [IsAlgClosed K] [CharZero K] [IsKilling K L] in
/-- The automorphisms in `S` preserve `U`. -/
private theorem IsNilStable.apply_mem_iff (hU : IsNilStable S U) {σ : L ≃ₗ⁅K⁆ L} (hσ : σ ∈ S) {x : L} :
    σ x ∈ U ↔ x ∈ U := by
  refine ⟨fun h ↦ ?_, hU.2 σ hσ x⟩
  have h1 : U.toSubmodule.map (σ.toLinearEquiv : L →ₗ[K] L) = U.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (hU.2 σ hσ))
      (LinearEquiv.finrank_map_eq σ.toLinearEquiv _)
  obtain ⟨y, hy, hyx⟩ := (h1.symm ▸ h : σ x ∈ U.toSubmodule.map (σ.toLinearEquiv : L →ₗ[K] L))
  rwa [← σ.injective hyx]

omit [IsAlgClosed K] [CharZero K] [IsKilling K L] in
/-- The automorphisms in `S` preserve the normalizer of `U`. -/
private theorem IsNilStable.apply_mem_normalizer_iff (hU : IsNilStable S U) {σ : L ≃ₗ⁅K⁆ L} (hσ : σ ∈ S) {x : L} :
    σ x ∈ U.normalizer ↔ x ∈ U.normalizer := by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [← hU.apply_mem_iff hσ, LieEquiv.map_lie]
    exact h _ (hU.2 σ hσ u hu)
  · obtain ⟨v, rfl⟩ : ∃ v, σ v = u := σ.surjective u
    rw [← LieEquiv.map_lie, hU.apply_mem_iff hσ]
    exact h v ((hU.apply_mem_iff hσ).1 hu)

/-- A maximal stable subalgebra of nilpotent elements contains the orthogonal complement of its normalizer. -/
private theorem mem_of_forall_killingForm_eq_zero (hU : Maximal (IsNilStable S) U) {x : L}
    (h : ∀ q ∈ U.normalizer, killingForm K L x q = 0) : x ∈ U := by
  -- the part of the complement in the normalizer is a stable subalgebra of nilpotent elements
  let V : LieSubalgebra K L :=
    { carrier := {x | x ∈ U.normalizer ∧ ∀ q ∈ U.normalizer, killingForm K L x q = 0}
      zero_mem' := ⟨zero_mem _, fun q _ ↦ by simp⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, fun q hq ↦ by simp [hx.2 q hq, hy.2 q hq]⟩
      smul_mem' := fun c x hx ↦ ⟨U.normalizer.smul_mem c hx.1, fun q hq ↦ by simp [hx.2 q hq]⟩
      lie_mem' := fun {x y} hx hy ↦ ⟨U.normalizer.lie_mem hx.1 hy.1, fun q hq ↦
        (LieModule.traceForm_apply_lie_apply K L L x y q).trans (hx.2 _ (U.normalizer.lie_mem hy.1 hq))⟩ }
  have hVU : V ≤ U := hU.2 ⟨fun x hx ↦ isNilpotent_ad_of_forall_killingForm_eq_zero hx.1 hx.2, fun σ hσ x hx ↦
    ⟨(hU.prop.apply_mem_normalizer_iff hσ).2 hx.1, fun q hq ↦ by
      obtain ⟨q, rfl⟩ : ∃ v, σ v = q := σ.surjective q
      rw [killingForm_of_equiv_apply]
      exact hx.2 q ((hU.prop.apply_mem_normalizer_iff hσ).1 hq)⟩⟩
    fun u hu ↦ ⟨U.le_normalizer hu, fun q hq ↦ killingForm_eq_zero_of_mem_normalizer hU.prop.1 hu hq⟩
  obtain ⟨F, hF0, hFs, m, hFm⟩ := exists_filtration_ad hU.prop.1
  have key (k) : ∀ x ∈ F k, (∀ q ∈ U.normalizer, killingForm K L x q = 0) → x ∈ U := by
    induction k with
    | zero =>
      intro x hx _
      rw [hF0] at hx
      exact (Submodule.mem_bot K).1 hx ▸ zero_mem _
    | succ k ih =>
      refine fun x hx h ↦ hVU ⟨(U.mem_normalizer_iff' x).2 fun u hu ↦ ih _ (hFs.1 hx u hu) fun q hq ↦ ?_, h⟩
      exact (LieModule.traceForm_apply_lie_apply' K L L u x q).trans
        (neg_eq_zero.2 (h _ (U.normalizer.lie_mem (U.le_normalizer hu) hq)))
  exact key m x (hFm ▸ Submodule.mem_top) h

/-- The normalizer of a maximal stable subalgebra of nilpotent elements contains its orthogonal complement. -/
private theorem mem_normalizer_of_forall_killingForm_eq_zero (hU : Maximal (IsNilStable S) U) {x : L}
    (h : ∀ u ∈ U, killingForm K L u x = 0) : x ∈ U.normalizer := by
  have h1 := LinearMap.BilinForm.orthogonal_orthogonal (IsKilling.killingForm_nondegenerate K L)
    (LieModule.traceForm_isSymm K L L).isRefl U.normalizer.toSubmodule
  have h2 : x ∈ (killingForm K L).orthogonal ((killingForm K L).orthogonal U.normalizer.toSubmodule) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine fun n hn ↦ h n (mem_of_forall_killingForm_eq_zero hU fun q hq ↦ ?_)
    rw [killingForm, LieModule.traceForm_comm]
    exact hn q hq
  rw [h1] at h2
  exact h2

/-! ### The element that represents the trace -/

/-- **The element that represents the trace.** Let `U` be a maximal stable subalgebra of nilpotent elements. There is a
semisimple element `s` of its normalizer whose value `κ(s, q)` of the Killing form is the trace of `ad q` on `U`, for
all `q` in the normalizer. The automorphisms in `S` change it by elements of `U`. -/
private theorem exists_isSemisimple_ad (hU : Maximal (IsNilStable S) U) :
    ∃ s ∈ U.normalizer, (ad K L s).IsSemisimple ∧ (∀ σ ∈ S, σ s - s ∈ U) ∧
      ∀ q, ∀ hq : ∀ u ∈ U.toSubmodule, ad K L q u ∈ U.toSubmodule,
        killingForm K L s q = trace K U.toSubmodule ((ad K L q).restrict hq) := by
  -- the trace on `U` with the help of a projection
  have htr (π : End K L) (hπ : ∀ x, π x ∈ U.toSubmodule) (hπ' : ∀ u ∈ U.toSubmodule, π u = u) (q : L)
      (hq : ∀ u ∈ U.toSubmodule, ad K L q u ∈ U.toSubmodule) :
      trace K L (ad K L q * π) = trace K U.toSubmodule ((ad K L q).restrict hq) := by
    rw [← LinearMap.trace_restrict_eq_of_forall_mem U.toSubmodule (ad K L q * π) fun x ↦ hq _ (hπ x)]
    exact congrArg _ (LinearMap.ext fun u ↦ Subtype.ext (congrArg (ad K L q) (hπ' u u.2)))
  have hN {q : L} (hq : q ∈ U.normalizer) : ∀ u ∈ U.toSubmodule, ad K L q u ∈ U.toSubmodule :=
    (U.mem_normalizer_iff q).1 hq
  obtain ⟨p, hp⟩ := U.toSubmodule.subtype.exists_leftInverse_of_injective U.toSubmodule.ker_subtype
  let π : End K L := U.toSubmodule.subtype ∘ₗ p
  have hπ (x) : π x ∈ U.toSubmodule := (p x).2
  have hπ' (u) (hu : u ∈ U.toSubmodule) : π u = u := congrArg Subtype.val (congr($hp ⟨u, hu⟩))
  let φ : Module.Dual K L := trace K L ∘ₗ LinearMap.mulRight K π ∘ₗ (ad K L : L →ₗ[K] End K L)
  have hnd := IsKilling.killingForm_nondegenerate K L
  set h₀ : L := (LinearMap.BilinForm.toDual (killingForm K L) hnd).symm φ
  have hh₀ {q : L} (hq : q ∈ U.normalizer) :
      killingForm K L h₀ q = trace K U.toSubmodule ((ad K L q).restrict (hN hq)) :=
    (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) φ q).trans (htr π hπ hπ' q (hN hq))
  have hh₀N : h₀ ∈ U.normalizer := mem_normalizer_of_forall_killingForm_eq_zero hU fun u hu ↦ by
    rw [killingForm, LieModule.traceForm_comm]
    refine (hh₀ (U.le_normalizer hu)).trans (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
    exact End.isNilpotent.restrict _ (hU.prop.1 u hu)
  -- `h₀` is central modulo `U`
  have hh₀U {q : L} (hq : q ∈ U.normalizer) : ⁅h₀, q⁆ ∈ U := mem_of_forall_killingForm_eq_zero hU fun q' hq' ↦ by
    have h1 : killingForm K L ⁅h₀, q⁆ q' = killingForm K L h₀ ⁅q, q'⁆ :=
      LieModule.traceForm_apply_lie_apply K L L h₀ q q'
    have h2 : (ad K L ⁅q, q'⁆).restrict (hN (U.normalizer.lie_mem hq hq')) =
        (ad K L q).restrict (hN hq) * (ad K L q').restrict (hN hq') -
          (ad K L q').restrict (hN hq') * (ad K L q).restrict (hN hq) :=
      LinearMap.ext fun u ↦ Subtype.ext (by
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, Submodule.coe_sub, LinearMap.restrict_apply]
        exact lie_lie q q' _)
    rw [h1, hh₀ (U.normalizer.lie_mem hq hq'), h2, map_sub, LinearMap.trace_mul_comm, sub_self]
  -- the nilpotent part of `h₀` lies in `U`
  obtain ⟨n, s, hnx, hsx, hn, hs, hns, hx⟩ := TauCeti.exists_isNilpotent_ad_isSemisimple_ad (K := K) h₀
  have hnN := mem_normalizer_of_mem_adjoin hh₀N hnx
  have hsN := mem_normalizer_of_mem_adjoin hh₀N hsx
  have hnU : n ∈ U := by
    refine mem_of_forall_killingForm_eq_zero hU fun q hq ↦ ?_
    refine induction_eigenvector hs (P := U.normalizer.toSubmodule) (fun q hq ↦ U.normalizer.lie_mem hsN hq)
      (p := fun q ↦ killingForm K L n q = 0) (fun b q hq hb ↦ ?_) (map_zero _)
      (fun v w hv hw ↦ by rw [map_add, hv, hw, add_zero]) hq
    rcases eq_or_ne b 0 with rfl | hb0
    · have hq0 : ⁅n, q⁆ ∈ U := by
        have h := hh₀U hq
        rwa [hx, add_lie, show ⁅s, q⁆ = 0 from hb.trans (zero_smul _ _), add_zero] at h
      refine killingForm_eq_zero_of_mem_normalizer (U := LieSubalgebra.lieSpan K L (insert n (U : Set L)))
        (fun z hz ↦ U.isNilpotent_toEnd_of_mem_lieSpan_insert_of_forall hnN hU.prop.1 hn hz)
        (LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)) ?_
      refine (LieSubalgebra.mem_normalizer_iff' _ q).2 fun z hz ↦ ?_
      obtain ⟨t, u, hu, rfl⟩ := (U.mem_lieSpan_insert_iff hnN).1 hz
      rw [add_lie, smul_lie]
      exact LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _
        (add_mem (U.smul_mem t hq0) ((U.mem_normalizer_iff' q).1 hq u hu)))
    · have h1 : b • killingForm K L n q = 0 := by
        rw [← map_smul, ← hb, ad_apply]
        exact (LieModule.traceForm_apply_lie_apply K L L n s q).symm.trans (by rw [hns]; simp)
      exact (smul_eq_zero.1 h1).resolve_left hb0
  -- the automorphisms move `h₀` by elements of `U`
  have hσh {σ : L ≃ₗ⁅K⁆ L} (hσ : σ ∈ S) : σ h₀ - h₀ ∈ U := mem_of_forall_killingForm_eq_zero hU fun q hq ↦ by
    obtain ⟨q, rfl⟩ : ∃ v, σ v = q := σ.surjective q
    have hq' := (hU.prop.apply_mem_normalizer_iff hσ).1 hq
    have hσU (u : L) : σ.toLinearEquiv u ∈ U.toSubmodule ↔ u ∈ U.toSubmodule := hU.prop.apply_mem_iff hσ
    rw [map_sub, LinearMap.sub_apply, killingForm_of_equiv_apply, hh₀ hq', hh₀ hq, ← htr π hπ hπ' (σ q), sub_eq_zero,
      ← htr (σ.toLinearEquiv.symm.conj π) (fun x ↦ (hσU _).1 (by simpa [LinearEquiv.conj_apply] using hπ _))
        (fun u hu ↦ σ.toLinearEquiv.injective (by
          simpa [LinearEquiv.conj_apply] using hπ' _ ((hσU u).2 hu))),
      ← LinearMap.trace_conj' _ σ.toLinearEquiv, ← LieAlgebra.conj_ad_apply]
    congr 1
    ext x
    exact congrArg (fun z ↦ σ ⁅q, σ.symm (π z)⁆) (σ.apply_symm_apply x)
  refine ⟨s, hsN, hs, fun σ hσ ↦ ?_, fun q hq ↦ ?_⟩
  · have h1 : σ s - s = (σ h₀ - h₀) - (σ n - n) := by
      rw [hx, map_add]
      abel
    exact h1 ▸ sub_mem (hσh hσ) (sub_mem (hU.prop.2 σ hσ n hnU) hnU)
  · have hq' : q ∈ U.normalizer := (U.mem_normalizer_iff q).2 hq
    rw [← hh₀ hq', hx, map_add, LinearMap.add_apply, killingForm_eq_zero_of_mem_normalizer hU.prop.1 hnU hq', zero_add]

/-- The eigenvalues of the representing element in each faithful representation are rational. -/
private theorem exists_ratCast_of_apply_eq_smul {s : L} (hsN : s ∈ U.normalizer) (hs : (ad K L s).IsSemisimple)
    (htr : ∀ q, ∀ hq : ∀ u ∈ U.toSubmodule, ad K L q u ∈ U.toSubmodule,
      killingForm K L s q = trace K U.toSubmodule ((ad K L q).restrict hq))
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ρ : L →ₗ⁅K⁆ End K V}
    (hρ : Function.Injective ρ) {a : K} {v : V} (hv : ρ s v = a • v) (hv0 : v ≠ 0) : ∃ r : ℚ, a = r := by
  by_contra! h
  have ha : a ∉ ℚ ∙ (1 : K) := fun ha ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ha
    exact h r (by rw [← hr, Rat.smul_def, mul_one])
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hf1 : f 1 = 0 := by
    have h1 := Submodule.mem_map_of_mem (f := f) (Submodule.mem_span_singleton_self (R := ℚ) (1 : K))
    rw [hf] at h1
    exact (Submodule.mem_bot ℚ).1 h1
  -- the replica `y` for `f` is zero
  obtain ⟨y, hyρ, hy⟩ := exists_replica hρ hs f
  have hsU : ∀ u ∈ U.toSubmodule, ad K L s u ∈ U.toSubmodule := (U.mem_normalizer_iff s).1 hsN
  have hyU (u) (hu : u ∈ U.toSubmodule) : ad K L y u ∈ U.toSubmodule :=
    apply_mem_of_forall_apply_eq_smul hs hy hsU hu
  have h1 : f (killingForm K L s y) = 0 := by
    rw [htr y hyU, trace_restrict_eq_apply_trace hs hy hsU hyU, ← mul_one (Rat.cast _), ← Rat.smul_def, map_smul,
      hf1, smul_zero]
  have h2 : ad K L y = 0 := eq_zero_of_apply_trace_mul_eq_zero hs hy (by rwa [killingForm_apply_apply] at h1)
  have h3 : y = 0 := (ad K L).ker_eq_bot.1 (ad_ker_eq_bot_of_hasTrivialRadical K L) (h2.trans (map_zero _).symm)
  have h4 := hyρ a v hv
  rw [h3, map_zero, LinearMap.zero_apply] at h4
  exact hfa (by exact_mod_cast (smul_eq_zero.1 h4.symm).resolve_right hv0)

/-- The eigenvalues of the representing element on `U` are positive rational numbers. -/
private theorem exists_pos_ratCast_of_mem (hU : Maximal (IsNilStable S) U) {s : L} (hsN : s ∈ U.normalizer)
    (hs : (ad K L s).IsSemisimple)
    (htr : ∀ q, ∀ hq : ∀ u ∈ U.toSubmodule, ad K L q u ∈ U.toSubmodule,
      killingForm K L s q = trace K U.toSubmodule ((ad K L q).restrict hq))
    {a : K} {u : L} (hu : u ∈ U) (hu0 : u ≠ 0) (hsu : ⁅s, u⁆ = a • u) : ∃ r : ℚ, 0 < r ∧ a = r := by
  have hsU : ∀ u ∈ U.toSubmodule, ad K L s u ∈ U.toSubmodule := (U.mem_normalizer_iff s).1 hsN
  classical
  -- an eigenvector `e` in `U` that commutes with the elements of `U` of weight zero
  obtain ⟨e, heU, he0, hse, heU₀⟩ : ∃ e ∈ U, e ≠ 0 ∧ ⁅s, e⁆ = a • e ∧ ∀ x ∈ U, ⁅s, x⁆ = 0 → ⁅x, e⁆ = 0 := by
    obtain ⟨F, hF0, hFs, m, hFm⟩ := exists_filtration_ad hU.prop.1
    have hex : ∃ k, ∃ e ∈ F k, e ∈ U ∧ e ≠ 0 ∧ ⁅s, e⁆ = a • e := ⟨m, u, hFm ▸ Submodule.mem_top, hu, hu0, hsu⟩
    obtain ⟨e, heF, heU, he0, hse⟩ := Nat.find_spec hex
    refine ⟨e, heU, he0, hse, fun x hx hsx ↦ ?_⟩
    by_contra hxe
    cases hk : Nat.find hex with
    | zero =>
      rw [hk, hF0] at heF
      exact he0 ((Submodule.mem_bot K).1 heF)
    | succ k =>
      rw [hk] at heF
      exact Nat.find_min hex (m := k) (by lia) ⟨⁅x, e⁆, hFs.1 heF x hx, U.lie_mem hx heU, hxe, by
        rw [leibniz_lie, hsx, hse, zero_lie, zero_add, lie_smul]⟩
  -- a triple `(h, e, f)` whose neutral element commutes with `s`
  obtain ⟨h₁, f₁, t₁⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad (hU.prop.1 e heU) he0
  choose P hP using fun c : K ↦ exists_forall_apply_eq_smul hs fun b ↦ if b = c then 1 else 0
  have hPe (b x) : ⁅e, P b x⁆ = P (a + b) ⁅e, x⁆ := by
    refine induction_eigenvector hs (P := ⊤) (fun _ _ ↦ trivial) (p := fun x ↦ ⁅e, P b x⁆ = P (a + b) ⁅e, x⁆)
      (fun c x _ hx ↦ ?_) (by simp) (fun v w hv hw ↦ by rw [map_add, lie_add, lie_add, map_add, hv, hw]) (v := x)
      trivial
    have h1 : ad K L s ⁅e, x⁆ = (a + c) • ⁅e, x⁆ := by
      rw [ad_apply, leibniz_lie, hse, show ⁅s, x⁆ = c • x from hx, smul_lie, lie_smul, add_smul]
    rw [hP b c x hx, hP (a + b) (a + c) _ h1, lie_smul]
    simp
  have hh1 : ⁅P 0 h₁, e⁆ = 2 • e := by
    rw [← lie_skew, hPe, add_zero, ← lie_skew, t₁.lie_h_e_nsmul, map_neg, neg_neg, map_nsmul, hP a a e hse,
      ite_eq_left rfl, one_smul]
  have hh2 : P 0 h₁ ∈ LinearMap.range (ad K L e) := ⟨P (-a) f₁, by
    rw [ad_apply, hPe, add_neg_cancel, t₁.lie_e_f]⟩
  have hsh : ⁅s, P 0 h₁⁆ = 0 := by
    refine induction_eigenvector hs (P := ⊤) (fun _ _ ↦ trivial) (p := fun x ↦ ⁅s, P 0 x⁆ = 0)
      (fun c x _ hx ↦ ?_) (by simp) (fun v w hv hw ↦ by rw [map_add, lie_add, hv, hw, add_zero]) (v := h₁) trivial
    rw [hP 0 c x hx, lie_smul, show ⁅s, x⁆ = c • x from hx]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp [hc]
  have := HasUniqueDiv.of_isTorsionFree K L
  obtain ⟨f, t, -⟩ := TauCeti.existsUnique_isSl2Triple_of_isNilpotent_ad (hU.prop.1 e heU) hh1 hh2
    (TauCeti.left_ne_zero_of_lie_eq_smul hh1 two_ne_zero he0)
  set h := P 0 h₁
  -- the neutral element normalizes `U`
  have hhN : h ∈ U.normalizer := mem_normalizer_of_forall_killingForm_eq_zero hU fun u hu ↦ by
    refine induction_eigenvector hs (P := U.toSubmodule) hsU (p := fun u ↦ killingForm K L u h = 0)
      (fun b u hu hb ↦ ?_) (by simp) (fun v w hv hw ↦ by rw [map_add, LinearMap.add_apply, hv, hw, add_zero]) hu
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [← t.lie_e_f, killingForm, ← LieModule.traceForm_apply_lie_apply, heU₀ u hu (hb.trans (zero_smul _ _)),
        map_zero, LinearMap.zero_apply]
    · have h1 : b • killingForm K L u h = 0 := by
        rw [← LinearMap.smul_apply, ← map_smul, ← hb]
        exact (LieModule.traceForm_apply_lie_apply' K L L s u h).trans (by rw [hsh, map_zero, neg_zero])
      exact (smul_eq_zero.1 h1).resolve_left hb0
  have hhU : ∀ u ∈ U.toSubmodule, ad K L h u ∈ U.toSubmodule := (U.mem_normalizer_iff h).1 hhN
  have hss : (ad K L h).IsSemisimple :=
    TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (TauCeti.iSup_eigenspace_toEnd_eq_top (M := L) t)
  have hint (μ : K) (hμ : (ad K L h).HasEigenvalue μ) : ∃ m : ℤ, μ = m := TauCeti.exists_int_of_hasEigenvalue t hμ
  -- the values of the Killing form
  have hκ1 : killingForm K L s h = a * killingForm K L e f := by
    rw [← t.lie_e_f, killingForm, ← LieModule.traceForm_apply_lie_apply, hse, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  have hκ2 : killingForm K L h h = 2 * killingForm K L e f := by
    nth_rw 2 [← t.lie_e_f]
    rw [killingForm, ← LieModule.traceForm_apply_lie_apply, t.lie_h_e_smul K, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  obtain ⟨M, hM, hM'⟩ := exists_trace_mul_self_eq_intCast hss hint fun h0 ↦ t.h_ne_zero
    ((ad K L).ker_eq_bot.1 (ad_ker_eq_bot_of_hasTrivialRadical K L) (h0.trans (map_zero _).symm))
  replace hM' : killingForm K L h h = M := (killingForm_apply_apply K L h h).trans hM'
  have hM0 : (M : K) ≠ 0 := by exact_mod_cast hM.ne'
  have hfU : f ∉ U := fun hf ↦ hM0 (by
    rw [← hM', hκ2, killingForm_eq_zero_of_mem_normalizer hU.prop.1 heU (U.le_normalizer hf), mul_zero])
  obtain ⟨n, hn, hn'⟩ := exists_trace_restrict_eq_intCast (H := ad K L h) (E := ad K L e) (F := ad K L f)
    (U := U.toSubmodule) (w := f)
    (by rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, t.lie_h_e_nsmul, map_nsmul])
    (by rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul])
    (by rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, t.lie_e_f]) hss hint hhU
    (fun u hu ↦ U.lie_mem heU hu) (by rw [ad_apply, t.lie_h_f_nsmul, neg_smul, two_smul, two_smul]) hfU (by
      rw [pow_two, mul_apply_eq_comp, ad_apply, ad_apply, t.lie_e_f, ← lie_skew, t.lie_h_e_smul K]
      exact neg_mem (U.smul_mem _ heU))
  rw [← htr h hhU, hκ1] at hn'
  refine ⟨2 * n / M, by positivity, ?_⟩
  rw [hκ2] at hM'
  push_cast
  rw [eq_div_iff hM0, ← hM', ← hn']
  ring

/-- **An element that attracts a stable subalgebra of nilpotent elements.** Let `L` be a Lie algebra with
nondegenerate Killing form over an algebraically closed field of characteristic zero, `S` a set of automorphisms of
`L`, and `U₀` a subalgebra that is stable under `S` and whose elements are `ad`-nilpotent. Then there is an
`ad`-semisimple element `s` of `L` such that its eigenvalues in a given faithful representation `ρ` are rational, and
a subalgebra `U` that contains `U₀` and the differences `σ s - s` for `σ` in `S`, that `ad s` preserves, and on which
the eigenvalues of `ad s` are positive rational numbers. -/
private theorem exists_isSemisimple_ad_forall_sub_mem (S : Set (L ≃ₗ⁅K⁆ L)) {U₀ : LieSubalgebra K L}
    (hU₀ : ∀ x ∈ U₀, IsNilpotent (ad K L x)) (hS : ∀ σ ∈ S, ∀ x ∈ U₀, σ x ∈ U₀)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ρ : L →ₗ⁅K⁆ End K V}
    (hρ : Function.Injective ρ) :
    ∃ s : L, (ad K L s).IsSemisimple ∧ (∀ a : K, ∀ v ≠ 0, ρ s v = a • v → ∃ r : ℚ, a = r) ∧
      ∃ U : LieSubalgebra K L, U₀ ≤ U ∧ (∀ σ ∈ S, σ s - s ∈ U) ∧ (∀ u ∈ U, ⁅s, u⁆ ∈ U) ∧
        ∀ a : K, ∀ u ∈ U, u ≠ 0 → ⁅s, u⁆ = a • u → ∃ r : ℚ, 0 < r ∧ a = r := by
  obtain ⟨U, hU₀U, hU⟩ := exists_maximal_ge_of_wellFoundedGT (IsNilStable S) U₀ ⟨hU₀, hS⟩
  obtain ⟨s, hsN, hs, hσ, htr⟩ := exists_isSemisimple_ad hU
  exact ⟨s, hs, fun a v hv0 hv ↦ exists_ratCast_of_apply_eq_smul hsN hs htr hρ hv hv0, U, hU₀U, hσ,
    (U.mem_normalizer_iff s).1 hsN, fun a u hu hu0 h ↦ exists_pos_ratCast_of_mem hU hsN hs htr hu hu0 h⟩

end Lie

/-! ### An integral element for a reductive Lie algebra -/

/-- An eigenvalue of an endomorphism that is diagonal in a basis is a diagonal entry. -/
private theorem exists_eq_of_apply_eq_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {T : End K V} (b : Basis ι K V) {d : ι → K} (hb : ∀ i, T (b i) = d i • b i) {a : K} {v : V}
    (hv0 : v ≠ 0) (hv : T v = a • v) : ∃ i, d i = a := by
  have h : Matrix.toLin b b (Matrix.diagonal d) = T := b.ext fun i ↦ by
    rw [hb, Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  exact (hasEigenvalue_toLin_diagonal_iff d b).1
    (h ▸ End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 hv, hv0⟩)

section Reductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [HasCentralRadical K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **An integral element that attracts a stable subalgebra of nilpotent elements.** Let `L` be a Lie algebra over an
algebraically closed field of characteristic zero whose radical is its center, `S` a set of automorphisms of `L`, `U₀`
a subalgebra that is stable under `S` and whose elements are `ad`-nilpotent, and `ρ` a faithful representation of `L`.
Then there are an element `x` of `L` and a subspace `U` of `L` such that

* `ρ x` is diagonal in a basis, with integral eigenvalues,
* each element of `U₀` lies in `U` up to a central element of `L`,
* `σ x - x` lies in `U` for each `σ` in `S`,
* an element of `U` maps an eigenvector of `ρ x` for the eigenvalue `n` to a sum of eigenvectors of `ρ x` for integral
  eigenvalues greater than `n`. -/
theorem exists_basis_apply_eq_intCast_smul_of_stable (S : Set (L ≃ₗ⁅K⁆ L)) {U₀ : LieSubalgebra K L}
    (hU₀ : ∀ x ∈ U₀, IsNilpotent (ad K L x)) (hS : ∀ σ ∈ S, ∀ x ∈ U₀, σ x ∈ U₀)
    {ρ : L →ₗ⁅K⁆ End K V} (hρ : Function.Injective ρ) :
    ∃ (x : L) (b : Basis (Fin (finrank K V)) K V) (m : Fin (finrank K V) → ℤ) (U : Submodule K L),
      (∀ j, ρ x (b j) = (m j : K) • b j) ∧ (∀ u ∈ U₀, ∃ z ∈ LieAlgebra.center K L, u - z ∈ U) ∧
        (∀ σ ∈ S, σ x - x ∈ U) ∧ ∀ u ∈ U, ∀ n : ℤ, ∀ v, ρ x v = (n : K) • v →
          ρ u v ∈ ⨆ i : ℤ, ⨆ _ : n < i, (ρ x).eigenspace (i : K) := by
  let D := derivedSeries K L 1
  let π := TauCeti.derivedSeriesProj K L
  have hπ (x : L) : ((TauCeti.centerDerivedEquiv K L x).1 : L) + π x = x :=
    TauCeti.centerDerivedEquiv_fst_add_derivedSeriesProj K L x
  have hz (x : L) : ((TauCeti.centerDerivedEquiv K L x).1 : L) ∈ LieAlgebra.center K L :=
    (TauCeti.centerDerivedEquiv K L x).1.2
  have hσπ (σ : L ≃ₗ⁅K⁆ L) (x : L) : σ.derivedSeriesCongr 1 (π x) = π (σ x) := by
    have h1 : π (σ x) = π (σ (TauCeti.centerDerivedEquiv K L x).1) + π (σ (π x)) := by
      rw [← map_add, ← map_add, hπ]
    rw [h1, show π _ = 0 from TauCeti.derivedSeriesProj_center K L ⟨_, σ.apply_mem_center_iff.2 (hz x)⟩, zero_add,
      ← LieEquiv.coe_derivedSeriesCongr]
    exact (TauCeti.derivedSeriesProj_derivedSeries K L _).symm
  have hρD : Function.Injective (ρ.comp D.incl) := hρ.comp Subtype.val_injective
  obtain ⟨s, hs, hsr, U, hU, hσ, hsU, hpos⟩ := exists_isSemisimple_ad_forall_sub_mem
    ((fun σ : L ≃ₗ⁅K⁆ L ↦ σ.derivedSeriesCongr 1) '' S) (U₀ := U₀.map π) (by
      rintro _ ⟨x, hx, rfl⟩
      refine D.toLieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (x := π x) ?_
      exact (TauCeti.LieAlgebra.isNilpotent_ad_add_iff_of_mem_center_left (hz x) _).1 (by rw [hπ]; exact hU₀ x hx)) (by
      rintro _ ⟨σ, hσ, rfl⟩ _ ⟨x, hx, rfl⟩
      exact ⟨σ x, hS σ hσ x hx, (hσπ σ x).symm⟩) hρD
  have hs' : (ρ.comp D.incl s).IsSemisimple := ((ρ.comp D.incl).isSemisimple_apply_iff_isSemisimple_ad hρD s).2 hs
  obtain ⟨b, d, hb⟩ := End.exists_basis_apply_eq_smul hs'.iSup_eigenspace_eq_top
  choose r hr using fun i ↦ hsr (d i) (b i) (b.ne_zero i) (hb i)
  -- clear the denominators
  let N : ℕ := ∏ i, (r i).den
  have hN : (0 : ℚ) < N := by exact_mod_cast Finset.prod_pos fun i _ ↦ (r i).den_pos
  have hm (i) : ∃ m : ℤ, (N : ℚ) * r i = m := by
    obtain ⟨c, hc⟩ : (r i).den ∣ N := Finset.dvd_prod_of_mem (fun i ↦ (r i).den) (Finset.mem_univ i)
    refine ⟨c * (r i).num, ?_⟩
    rw [hc]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  choose m hm using hm
  have hbm (j) : ρ ((N : K) • (s : L)) (b j) = (m j : K) • b j := by
    have h : ρ (s : L) (b j) = d j • b j := hb j
    rw [map_smul, LinearMap.smul_apply, h, smul_smul, hr j]
    congr 1
    exact_mod_cast hm j
  refine ⟨(N : K) • (s : L), b, m, U.toSubmodule.map D.toSubmodule.subtype, hbm, fun u hu ↦ ?_, fun σ hσS ↦ ?_, ?_⟩
  · refine ⟨_, (TauCeti.centerDerivedEquiv K L u).1.2, π u, hU ⟨u, hu, rfl⟩, ?_⟩
    exact eq_sub_of_add_eq' (hπ u)
  · refine ⟨(N : K) • (σ.derivedSeriesCongr 1 s - s), U.smul_mem _ (hσ _ ⟨σ, hσS, rfl⟩), ?_⟩
    simp [smul_sub]
  · rintro _ ⟨u, hu, rfl⟩ n v hv
    refine induction_eigenvector hs (P := U.toSubmodule) hsU (p := fun u : D ↦ ρ (u : L) v ∈ _) (fun a u hu ha ↦ ?_)
      (by simp) (fun u w hu hw ↦ by rw [LieSubmodule.coe_add, map_add]; exact add_mem hu hw) hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨q, hq, rfl⟩ := hpos a u hu hu0 ha
    have ha' : ⁅(s : L), (u : L)⁆ = (q : K) • (u : L) := congrArg Subtype.val ha
    -- the vector `ρ u v` is an eigenvector for the eigenvalue `n + N q`
    have h : ρ ((N : K) • (s : L)) (ρ u v) = (n + N * q : K) • ρ u v := by
      have h1 := congr($(ρ.map_lie ((N : K) • (s : L)) u) v)
      rw [smul_lie, ha', smul_smul, map_smul, LieRing.of_associative_ring_bracket] at h1
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv] at h1
      rw [map_smul (ρ u), eq_sub_iff_add_eq] at h1
      rw [← h1, add_smul, add_comm]
    rcases eq_or_ne (ρ u v) 0 with h0 | h0
    · rw [h0]
      exact zero_mem _
    obtain ⟨j, hj⟩ := exists_eq_of_apply_eq_smul b hbm h0 h
    have hj' : (m j : ℚ) = n + N * q := by exact_mod_cast hj
    refine Submodule.mem_iSup_of_mem (m j) (Submodule.mem_iSup_of_mem ?_ (End.mem_eigenspace_iff.2 (by rw [h, hj])))
    exact_mod_cast hj' ▸ lt_add_of_pos_right (n : ℚ) (mul_pos hN hq)

end Reductive

end Functoriality
