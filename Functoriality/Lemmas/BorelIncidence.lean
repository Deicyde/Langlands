/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ZariskiDual
public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosureOrder
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism
import TauCeti.LinearAlgebra.ExteriorAlgebra.TopSubspace
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Borel subgroups annihilated by a linear form

Let `H` be an affine algebraic group over an algebraically closed field `k`, given by its coordinate ring, and let `A`
be a linear form on the Lie algebra of `H`. We say that `A` annihilates a Borel subgroup `B` if `A` vanishes on the Lie
algebra of the unipotent radical of `B`. This file proves that the linear forms that annihilate only finitely many
Borel subgroups form a Zariski open set, which is stable under the coadjoint action and under nonzero scalars.

Theorem 8.1 of the paper begins with two statements on such linear forms, the pieces `8.1a` and `8.1b` of the roadmap.
This file is about piece `8.1b`. The linear forms of piece `8.1a`, which annihilate exactly one Borel subgroup, are in
`Functoriality.Lemmas.WhittakerCovector`, together with the proof that they belong to the open set. The other parts of
Theorem 8.1, the version over the integers and the part about modifications of bundles, are not proved in these files.

## Main definitions and results

* `annihilatedBorels H A`: the set of the Borel subgroups annihilated by `A`.
* `finiteBorelCovectors H`: the set of the linear forms `A` for which this set is finite.
* `annihilatedBorels_dual_adjointRepresentation`, `annihilatedBorels_smul`: what the coadjoint action and nonzero
  scalars do with the annihilated Borel subgroups. So `finiteBorelCovectors H` is stable
  (`dual_adjointRepresentation_mem_finiteBorelCovectors_iff`, `smul_mem_finiteBorelCovectors_iff`).
* `isOpen_finiteBorelCovectors`: the set `finiteBorelCovectors H` is open.
* `isClosed_setOf_annihilatedBorels_nonempty`: the linear forms that annihilate at least one Borel subgroup form a
  closed set. The same is true for the linear forms that vanish on the whole Lie algebra of some Borel subgroup
  (`isClosed_setOf_exists_forall_mem_lieSubalgebra_eq_zero`).
* `mem_finiteBorelCovectors_of_contraction`: a linear form lies in this set if it can be contracted to an element of the
  set by the coadjoint action and scalars.
* `annihilatedBorels_eq_image_comapOfSurjective`, `comp_derivationComp_mem_finiteBorelCovectors_iff`: the compatibility
  with isomorphisms of groups. The compatibility with finite products of groups is in
  `Functoriality.Lemmas.BorelProduct`.
* `isClosed_setOf_exists_forall_basePointsRepresentation_eq_zero` and `isOpen_setOf_finite_image_mk`: the two general
  statements behind this, for a subspace `W` of any finite-dimensional representation `M` of `H` that is stable under a
  Borel subgroup. The linear forms on `M` that vanish on some translate of `W` form a closed set, and those that vanish
  on only finitely many translates form an open set.

## Choices

* The group `H` is any reduced affine group of finite type over an algebraically closed field of any characteristic. It
  is not necessary that `H` is reductive or connected.
* Closed subgroups are Hopf ideals of the coordinate ring, and Borel subgroups are those of TauCeti:
  `HopfIdeal.IsBorelOverAlgClosed`, the maximal smooth connected solvable closed subgroups. The Lie algebra of `H`
  consists of the derivations of the coordinate ring at the identity, and the Lie algebra of a closed subgroup of those
  that vanish on its ideal.
* The topology on the linear forms is the Zariski topology `modulePolynomialTopology` of TauCeti: closed sets are the
  zero sets of sets of polynomial functions.
* The proof of openness uses neither the dimension of fibres nor quotient varieties. It needs only that the orbit of a
  line that is stable under a Borel subgroup is closed in the projective space, and elimination theory.

## References

* Jihao Liu, preprint 2612.0205, Theorem 8.1 (pages 178–180).
-/

@[expose] public section

open CategoryTheory TauCeti Topology

namespace Functoriality

universe u

section Incidence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- Let the line of `m` be stable under a Borel subgroup. Then its orbit is closed in the projective space. So a vector
`n ≠ 0` is a multiple of a translate of `m` if all homogeneous polynomials that vanish on the orbit of `m` vanish at
`n`. -/
private theorem exists_smul_eq_of_forall_homogeneous [IsReduced H] {B : HopfIdeal k H}
    (hB : B.IsBorelOverAlgClosed k H) {m : M} (hm : m ≠ 0)
    (hstab : ∀ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      (k ∙ m).map (Comodule.basePointsRepresentation (H := H) M b) = k ∙ m)
    {n : M} (hn : n ≠ 0)
    (h : ∀ d, ∀ P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M) d,
      (∀ g : WithConv (H →ₐ[k] k),
        SymmetricAlgebra.lift (Module.Dual.eval k M (Comodule.basePointsRepresentation M g m)) P = 0) →
      SymmetricAlgebra.lift (Module.Dual.eval k M n) P = 0) :
    ∃ (g : WithConv (H →ₐ[k] k)) (c : k), c ≠ 0 ∧ n = c • Comodule.basePointsRepresentation M g m := by
  have hu {w : M} (hw : w ≠ 0) : Module.IsUnimodular k w :=
    Module.isUnimodular_iff.mpr (Module.Projective.exists_dual_eq_one k hw)
  have hm' := hu hm
  have hn' := hu hn
  -- The stabilizer of the line contains `B`, so the orbit is proper.
  have hle : (k ∙ m).stabilizerHopfIdeal H.obj ≤ B := by
    have := (smoothCommHopfAlgProperty_iff _).mp ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop.smooth
    have : IsReduced (CommHopfAlgCat.quotient H.obj B) := isReduced_of_smooth k _
    have : Algebra.FiniteType k (CommHopfAlgCat.quotient H.obj B) := inferInstance
    exact HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) fun b hb ↦
      (Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff _ _).mpr (hstab b hb)
  have : AlgebraicGeometry.IsProper (Comodule.projectiveOrbitToSpec (H := H) m hm') :=
    hB.isProper_projectiveOrbitToSpec_of_le hle (Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints m hm')
  have hmem := Comodule.projectiveOrbitMap_mem_closure_range_of_forall (H := H) m hm' n hn' h
  rw [(Comodule.isClosed_range_projectiveOrbitMap_of_isProper (H := H) m hm').closure_eq] at hmem
  -- The closed points of the orbit are the translates by rational points.
  have hmem' := Set.mem_inter hmem
    (Comodule.projectiveOrbitMap_kernelPoint_mem_closedPoints (H := H) n hn' (Bialgebra.counitAlgHom k H))
  rw [← Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints] at hmem'
  obtain ⟨g, hg⟩ := hmem'
  have hg' := (Comodule.projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := H) m hm' n hn' g 1).mp
    (by simpa [TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom] using hg)
  rw [map_one, one_apply_eq_self] at hg'
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.mp hg'
  exact ⟨g, c, c.ne_zero, hc.symm⟩

omit [IsAlgClosed k] [Comodule k H M] in
/-- The contraction of an element of `⋀ᵈ M` with the linear forms `f i` for `i ≠ j`. It is the vector on which a linear
form `A` has the value of `f 0 ∧ ⋯ ∧ A ∧ ⋯ ∧ f (d - 1)`, with `A` at the place `j`. -/
private noncomputable def wedgeContraction {d : ℕ} (j : Fin d) (f : Fin d → Module.Dual k M) : ⋀[k]^d M →ₗ[k] M :=
  (Module.evalEquiv k M).symm.toLinearMap ∘ₗ
    (exteriorPower.pairingDual k M d ∘ₗ (exteriorPower.ιMulti k d).toMultilinearMap.toLinearMap f j).flip

omit [IsAlgClosed k] in
/-- The values of the linear forms on the contraction of a pure wedge product are determinants. -/
private theorem apply_wedgeContraction_ιMulti {d : ℕ} (j : Fin d) (f : Fin d → Module.Dual k M)
    (A : Module.Dual k M) (v : Fin d → M) : A (wedgeContraction j f (exteriorPower.ιMulti k d v)) =
      (Matrix.of fun i i' ↦ Function.update f j A i' (v i)).det := by
  rw [wedgeContraction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.apply_evalEquiv_symm_apply]
  simp

attribute [local instance] Comodule.exteriorPower in
/-- **Incidence with the translates of a subspace is a closed condition.** Let `H` be an affine algebraic group over an
algebraically closed field, let `M` be a finite-dimensional representation, and let `W` be a subspace that is stable
under a Borel subgroup. Then the linear forms on `M` that vanish on some translate `gW` with `g ∈ H(k)` form a Zariski
closed set.

*Proof.* The Plücker vector `ω` of `W` in the exterior power of `M` spans a line that is stable under the Borel
subgroup. So its orbit in the projective space is closed. The condition that a linear form `A` vanishes on `gW` is a
linear condition on `gω`, and elimination theory applies (`isClosed_setOf_exists_mem_cone`). -/
theorem isClosed_setOf_exists_forall_basePointsRepresentation_eq_zero [IsReduced H] {B : HopfIdeal k H}
    (hB : B.IsBorelOverAlgClosed k H) (W : Submodule k M)
    (hW : ∀ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      ∀ w ∈ W, Comodule.basePointsRepresentation (H := H) M b w ∈ W) :
    IsClosed[modulePolynomialTopology k (Module.Dual k M)]
      {A | ∃ g : WithConv (H →ₐ[k] k), ∀ w ∈ W, A (Comodule.basePointsRepresentation M g w) = 0} := by
  classical
  -- The Plücker vectors `ω g` of the translates of `W`.
  let d := Module.finrank k W
  let w : Module.Basis (Fin d) k W := Module.finBasis k W
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  let ω (g : WithConv (H →ₐ[k] k)) : ⋀[k]^d M := exteriorPower.ιMulti k d fun i ↦ ρ g (w i)
  have hρω (g : WithConv (H →ₐ[k] k)) :
      Comodule.basePointsRepresentation (⋀[k]^d M) g (exteriorPower.ιMulti k d fun i ↦ (w i : M)) = ω g := by
    rw [Comodule.basePointsRepresentation_exteriorPower, exteriorPower.map_apply_ιMulti]
    rfl
  have hω1 (g : WithConv (H →ₐ[k] k)) : Comodule.basePointsRepresentation (⋀[k]^d M) g (ω 1) = ω g := by
    rw [← hρω, ← hρω, ← mul_apply_eq_comp, ← map_mul, mul_one]
  -- Contraction with the dual basis recovers the values of a linear form on the translated basis of `W`.
  have hdual (g : WithConv (H →ₐ[k] k)) :
      ∃ u : Fin d → Module.Dual k M, ∀ i j, u j (ρ g (w i)) = if i = j then 1 else 0 := by
    refine ⟨fun j ↦ (LinearMap.exists_extend (w.coord j)).choose ∘ₗ ρ g⁻¹, fun i j ↦ ?_⟩
    have h := LinearMap.congr_fun (LinearMap.exists_extend (w.coord j)).choose_spec (w i)
    have hg : ρ g⁻¹ (ρ g (w i)) = w i := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [LinearMap.comp_apply, hg]
    simpa [Finsupp.single_apply, eq_comm] using h
  have hdet (g : WithConv (H →ₐ[k] k)) (A : Module.Dual k M) (j : Fin d) (u : Fin d → Module.Dual k M)
      (hu : ∀ i j, u j (ρ g (w i)) = if i = j then 1 else 0) : A (wedgeContraction j u (ω g)) = A (ρ g (w j)) := by
    rw [apply_wedgeContraction_ιMulti]
    have : (Matrix.of fun i i' ↦ Function.update u j A i' (ρ g (w i))) =
        (1 : Matrix (Fin d) (Fin d) k).updateCol j fun i ↦ A (ρ g (w i)) := by
      ext i i'
      by_cases h : i' = j
      · subst h; simp
      · simp [h, hu, Matrix.one_apply]
    rw [this, ← Matrix.cramer_apply, Matrix.cramer_one, one_apply_eq_self]
  have hω (g : WithConv (H →ₐ[k] k)) : ω g ≠ 0 := by
    obtain ⟨u, hu⟩ := hdual g
    intro h0
    have h1 := exteriorPower.pairingDual_ιMulti_ιMulti (R := k) u fun i ↦ ρ g (w i)
    have h2 : (Matrix.of fun i j ↦ u j (ρ g (w i))) = (1 : Matrix (Fin d) (Fin d) k) := by
      ext i j
      simp [hu, Matrix.one_apply]
    rw [h2, Matrix.det_one, show exteriorPower.ιMulti k d (fun i ↦ ρ g (w i)) = 0 from h0, map_zero] at h1
    exact zero_ne_one h1
  -- The Borel subgroup `B` fixes the line of `ω 1`.
  have hstab : ∀ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      (k ∙ ω 1).map (Comodule.basePointsRepresentation (H := H) (⋀[k]^d M) b) = k ∙ ω 1 := by
    intro b hb
    have hmem : ω b ∈ k ∙ ω 1 := by
      have h := ExteriorAlgebra.ιMulti_mem_span_of_mem_span (R := k) (fun i ↦ ρ 1 (w i)) (fun i ↦ ρ b (w i)) fun i ↦ by
        have hW' : Submodule.span k (Set.range fun i ↦ ρ 1 (w i)) = W := by
          have h := congrArg (Submodule.map W.subtype) w.span_eq
          rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h
          simpa only [ρ, map_one, one_apply_eq_self, Function.comp_def, Submodule.subtype_apply] using h
        rw [hW']
        exact hW b hb _ (w i).2
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
      exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext (by simpa [ω] using hc)⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hω b (by rw [← hc, zero_smul])
    rw [Submodule.map_span, Set.image_singleton, hω1, ← hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) _
  -- The incidence condition is a linear condition on the cone over the orbit of `ω 1`.
  convert isClosed_setOf_exists_mem_cone (k := k) (M := ⋀[k]^d M) (V := M)
    {P | (∃ e, P ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (⋀[k]^d M)) e) ∧
      ∀ g, SymmetricAlgebra.lift (Module.Dual.eval k _ (ω g)) P = 0} (fun P hP ↦ hP.1)
    {f | ∃ j u, f = wedgeContraction j u} using 1
  ext A
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ω g, hω g, fun P hP ↦ hP.2 g, ?_⟩
    rintro _ ⟨j, u, rfl⟩
    rw [apply_wedgeContraction_ιMulti]
    exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by simpa using hg _ (w i).2
  · rintro ⟨x, hx, hxP, hxT⟩
    obtain ⟨g, c, hc, rfl⟩ := exists_smul_eq_of_forall_homogeneous hB (hω 1) hstab hx fun e P hP h ↦
      hxP P ⟨⟨e, hP⟩, fun g ↦ by simpa only [hω1] using h g⟩
    rw [hω1] at hxT
    obtain ⟨u, hu⟩ := hdual g
    have hj (j : Fin d) : A (ρ g (w j)) = 0 := by
      have := hxT _ ⟨j, u, rfl⟩
      rw [map_smul, map_smul, hdet g A j u hu, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hc
    have h0 : A ∘ₗ ρ g ∘ₗ W.subtype = 0 := w.ext fun j ↦ by simpa using hj j
    exact ⟨g, fun v hv ↦ LinearMap.congr_fun h0 ⟨v, hv⟩⟩

attribute [local instance] Comodule.Prod in
/-- **Finiteness of the incidence is an open condition.** Let `H` be an affine algebraic group over an algebraically
closed field, and let `N` be a closed subgroup that contains a Borel subgroup. Let `W` be a subspace of a
finite-dimensional representation `M` that is stable under `N`. Then the linear forms on `M` that vanish on only
finitely many of the translates `gW`, counted by the cosets `gN(k)`, form a Zariski open set.

*Proof.* Let `N` be the stabilizer of the line of a vector `v` in a representation `E`. For a linear form `A` on `M`
let `Y` be the set of the lines of the vectors `gv` for which `A` vanishes on `gW`. If `Y` is finite, then some linear
form `l` on `E` vanishes on no line in `Y`. Conversely, let `l` be such a linear form. By the previous theorem, applied
to `M × E`, the set `Z` of the pairs `(A, l)` for which this fails is closed. For every linear form `m` on `E` the
curve `(A, s m - l)` starts outside `Z`, so it meets `Z` only finitely often. This says that the ratio `m / l` has only
finitely many values on `Y`, and so `Y` is finite. So the finiteness of `Y` means that `(A, l)` is not in `Z` for some
`l`, and this is an open condition on `A`. -/
theorem isOpen_setOf_finite_image_mk [IsReduced H] {B : HopfIdeal k H} (hB : B.IsBorelOverAlgClosed k H)
    (N : HopfIdeal k H) (hNB : N ≤ B) (W : Submodule k M)
    (hW : ∀ n ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k),
      ∀ w ∈ W, Comodule.basePointsRepresentation (H := H) M n w ∈ W) :
    IsOpen[modulePolynomialTopology k (Module.Dual k M)] {A | ((QuotientGroup.mk : WithConv (H →ₐ[k] k) →
        WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) ''
      {g | ∀ w ∈ W, A (Comodule.basePointsRepresentation M g w) = 0}).Finite} := by
  classical
  obtain ⟨E, _, _, _, _, v, hv, -, hstab⟩ :=
    HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff (H := H.obj) N
  simp only [Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff] at hstab
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  let σ := Comodule.basePointsRepresentation (R := k) (H := H) E
  -- The closed set `Z` of the pairs `(A, l)` that vanish on some translate of `W` and of `v`.
  let Z : Set (Module.Dual k (M × E)) := {A | ∃ g : WithConv (H →ₐ[k] k), ∀ w ∈ W.prod (k ∙ v),
    A (Comodule.basePointsRepresentation (H := H) (M × E) g w) = 0}
  have hZ : IsClosed[modulePolynomialTopology k (Module.Dual k (M × E))] Z := by
    refine isClosed_setOf_exists_forall_basePointsRepresentation_eq_zero hB _ fun b hb w hw ↦ ?_
    have hb' := CommHopfAlgCat.quotientPointsSubgroup_antitone H.obj (CommAlgCat.of k k) hNB hb
    rw [Comodule.basePointsRepresentation_prod, LinearMap.prodMap_apply]
    exact ⟨hW b hb' _ hw.1, ((hstab b).mp hb').le (Submodule.mem_map_of_mem hw.2)⟩
  have hZmem (A : Module.Dual k M) (l : Module.Dual k E) : A.coprod l ∈ Z ↔
      ∃ g, (∀ w ∈ W, A (ρ g w) = 0) ∧ l (σ g v) = 0 := by
    refine exists_congr fun g ↦ ?_
    rw [Comodule.basePointsRepresentation_prod]
    constructor
    · intro h
      refine ⟨fun w hw ↦ ?_, ?_⟩
      · simpa using h (w, 0) ⟨hw, zero_mem _⟩
      · simpa using h (0, v) ⟨zero_mem _, Submodule.mem_span_singleton_self v⟩
    · rintro ⟨h1, h2⟩ ⟨w, x⟩ ⟨hw, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h1' := h1 w hw
      simp only [ρ, σ] at h1' h2
      simp [h1', h2]
  have hinv (g) (x : E) : σ g⁻¹ (σ g x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  -- The number of cosets is finite if and only if some linear form `l` vanishes at none of them.
  have key (A : Module.Dual k M) : ((QuotientGroup.mk : WithConv (H →ₐ[k] k) →
        WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) ''
      {g | ∀ w ∈ W, A (ρ g w) = 0}).Finite ↔ ∃ l : Module.Dual k E, A.coprod l ∉ Z := by
    constructor
    · intro hfin
      have := hfin.to_subtype
      obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
        (fun x : ((QuotientGroup.mk : WithConv (H →ₐ[k] k) →
          WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) ''
            {g | ∀ w ∈ W, A (ρ g w) = 0}) ↦ σ x.1.out v) fun x h ↦ hv.ne_zero (by rw [← hinv x.1.out v, h, map_zero])
      refine ⟨l, fun h ↦ ?_⟩
      obtain ⟨g, hg, hlg⟩ := (hZmem A l).mp h
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul
        (CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) g
      refine hl ⟨QuotientGroup.mk g, g, hg, rfl⟩ ?_
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (((hstab n).mp n.2).le (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)))
      rw [hn, map_mul, mul_apply_eq_comp, ← hc, map_smul, map_smul, hlg, smul_zero]
    · rintro ⟨l, hl⟩
      let e := Module.finBasis k E
      let out (x : WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) :
        WithConv (H →ₐ[k] k) := x.out
      have hout (x) (hx : x ∈ (QuotientGroup.mk : WithConv (H →ₐ[k] k) →
          WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) ''
            {g | ∀ w ∈ W, A (ρ g w) = 0}) : (∀ w ∈ W, A (ρ (out x) w) = 0) ∧ l (σ (out x) v) ≠ 0 := by
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul
          (CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k)) g
        have h : ∀ w ∈ W, A (ρ (out (QuotientGroup.mk g)) w) = 0 := fun w hw ↦ by
          simp only [out]
          rw [hn, map_mul, mul_apply_eq_comp]
          exact hg _ (hW n n.2 w hw)
        exact ⟨h, fun h0 ↦ hl ((hZmem A l).mpr ⟨_, h, h0⟩)⟩
      -- The ratios of the coordinates and of `l` take only finitely many values.
      have hfin (i) := finite_setOf_add_smul_mem hZ ((0 : Module.Dual k M).coprod (e.coord i)) (x := A.coprod (-l))
        fun h ↦ hl <| (hZmem A l).mpr <| by
          obtain ⟨g, hg, hg'⟩ := (hZmem A (-l)).mp h
          exact ⟨g, hg, by simpa using hg'⟩
      refine Set.Finite.of_finite_image (f := fun x i ↦ e.coord i (σ (out x) v) / l (σ (out x) v)) ?_ ?_
      · refine (Set.Finite.pi' fun i ↦ ((hfin i).image fun s ↦ s⁻¹).insert 0).subset ?_
        rintro _ ⟨x, hx, rfl⟩ i
        obtain ⟨hx1, hx2⟩ := hout x hx
        by_cases h0 : e.coord i (σ (out x) v) = 0
        · exact .inl (by simp [h0])
        · refine .inr ⟨(e.coord i (σ (out x) v) / l (σ (out x) v))⁻¹, ?_, inv_inv _⟩
          have : A.coprod (-l) + (e.coord i (σ (out x) v) / l (σ (out x) v))⁻¹ •
              (0 : Module.Dual k M).coprod (e.coord i) =
                A.coprod (-l + (e.coord i (σ (out x) v) / l (σ (out x) v))⁻¹ • e.coord i) := by
            ext <;> simp
          rw [Set.mem_ofPred_eq, this, hZmem]
          refine ⟨out x, hx1, ?_⟩
          rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, inv_div,
            div_mul_cancel₀ _ h0, neg_add_cancel]
      · -- These ratios determine the coset.
        intro x hx y hy hxy
        obtain ⟨-, hx2⟩ := hout x hx
        obtain ⟨-, hy2⟩ := hout y hy
        obtain ⟨c, hc, h⟩ : ∃ c : k, c ≠ 0 ∧ σ (out y) v = c • σ (out x) v := by
          refine ⟨l (σ (out y) v) / l (σ (out x) v), div_ne_zero hy2 hx2, e.ext_elem fun i ↦ ?_⟩
          have := congrFun hxy i
          simp only [Module.Basis.coord_apply] at this
          rw [map_smul, smul_apply, smul_eq_mul]
          field_simp at this ⊢
          exact this.symm
        have hmem : (out x)⁻¹ * out y ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj N (CommAlgCat.of k k) := by
          have h1 : σ ((out x)⁻¹ * out y) v = c • v := by
            rw [map_mul, mul_apply_eq_comp, h, map_smul, hinv]
          rw [hstab, Submodule.map_span, Set.image_singleton]
          refine (congrArg (fun x ↦ k ∙ x) h1).trans ?_
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc) v
        have := QuotientGroup.eq.mpr hmem
        rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  let := modulePolynomialTopology k (Module.Dual k M)
  let := modulePolynomialTopology k (Module.Dual k (M × E))
  simp only [ρ] at key
  simp only [key, Set.ofPred_exists]
  refine isOpen_iUnion fun l ↦ ?_
  have hcont := (LinearMap.fst k M E).dualMap.continuous_modulePolynomialTopology_add_const (l ∘ₗ LinearMap.snd k M E)
  convert hZ.isOpen_compl.preimage hcont using 1
  ext A
  rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
  congr!

end Incidence

section Borel

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The Lie algebra of an affine group with coordinate ring `A`: the derivations of `A` at the identity. -/
local notation "𝔏[" A "]" => Derivation k A (Bialgebra.CounitAlgebra k A k)

/-- The adjoint action of a point `g` maps the Lie algebra of a closed subgroup `K` to the Lie algebra of
`g K g⁻¹`. -/
theorem adjointRepresentation_mem_lieSubalgebra_conjugate_iff {I : HopfIdeal k H} {g : WithConv (H →ₐ[k] k)}
    {x : 𝔏[H]} :
    Derivation.adjointRepresentation k H k g x ∈ (I.conjugate g).lieSubalgebra (B := k) ↔
      x ∈ I.lieSubalgebra (B := k) := by
  have h : Derivation.adjointRepresentation k H k g x =
      derivationComp (B := k) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom x := by
    rw [derivationComp_pointConjugationBialgEquiv, Derivation.adjointRepresentation_apply,
      Derivation.mapValue_ofId_eq_pointInCounitAlgebra]
  rw [h, HopfIdeal.conjugate_eq_comapOfSurjective]
  exact HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff I _
    (HopfAlgebra.pointConjugationBialgEquiv_surjective g) x

/-- The adjoint action of the points of a closed subgroup preserves its Lie algebra. -/
theorem adjointRepresentation_mem_lieSubalgebra_iff {I : HopfIdeal k H} {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) {x : 𝔏[H]} :
    Derivation.adjointRepresentation k H k g x ∈ I.lieSubalgebra (B := k) ↔ x ∈ I.lieSubalgebra (B := k) := by
  have h := adjointRepresentation_mem_lieSubalgebra_conjugate_iff (I := I) (g := g) (x := x)
  rwa [HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup (H := H.obj) I hg] at h

variable (H) in
/-- The Borel subgroups `B` of `H`, given by their Hopf ideals, whose nilradical is annihilated by the linear form `A`
on the Lie algebra: `A` vanishes on the Lie algebra of the unipotent radical of `B`. This is meant for an algebraically
closed field `k`. Over other fields no closed subgroup satisfies `IsBorelOverAlgClosed`, and the set is empty. -/
def annihilatedBorels (A : Module.Dual k 𝔏[H]) : Set (HopfIdeal k H) :=
  {B | B.IsBorelOverAlgClosed k H ∧ ∀ x ∈ B.unipotentRadical.lieSubalgebra (B := k), A x = 0}

variable (H) in
/-- The set of the linear forms on the Lie algebra of `H` that annihilate the nilradicals of only finitely many Borel
subgroups. This is meant for an algebraically closed field `k`. Over other fields it is the set of all linear forms, see
`annihilatedBorels`. -/
def finiteBorelCovectors : Set (Module.Dual k 𝔏[H]) :=
  {A | (annihilatedBorels H A).Finite}

/-- The definition of the set of annihilated Borel subgroups. -/
theorem mem_annihilatedBorels {A : Module.Dual k 𝔏[H]} {B : HopfIdeal k H} : B ∈ annihilatedBorels H A ↔
    B.IsBorelOverAlgClosed k H ∧ ∀ x ∈ B.unipotentRadical.lieSubalgebra (B := k), A x = 0 :=
  .rfl

/-- The definition of the set of the linear forms that annihilate only finitely many Borel subgroups. -/
theorem mem_finiteBorelCovectors {A : Module.Dual k 𝔏[H]} :
    A ∈ finiteBorelCovectors H ↔ (annihilatedBorels H A).Finite :=
  .rfl

/-- The conjugate `g B g⁻¹` of a Borel subgroup is annihilated by a linear form `A` if and only if `B` is annihilated by
the translate `x ↦ A (g x)` of `A`. -/
theorem conjugate_mem_annihilatedBorels_iff {A : Module.Dual k 𝔏[H]} {B : HopfIdeal k H} (g : WithConv (H →ₐ[k] k)) :
    B.conjugate g ∈ annihilatedBorels H A ↔
      B ∈ annihilatedBorels H (A ∘ₗ Derivation.adjointRepresentation k H k g) := by
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.conjugate g⟩ ?_
  · simpa using h.conjugate g⁻¹
  · rw [HopfIdeal.unipotentRadical_conjugate]
    refine ⟨fun h x hx ↦ h _ (adjointRepresentation_mem_lieSubalgebra_conjugate_iff.mpr hx), fun h x hx ↦ ?_⟩
    have hx' : x = Derivation.adjointRepresentation k H k g (Derivation.adjointRepresentation k H k g⁻¹ x) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hx'] at hx ⊢
    exact h _ (adjointRepresentation_mem_lieSubalgebra_conjugate_iff.mp hx)

/-- The Borel subgroups that are annihilated by the translate of a linear form `A` under the coadjoint action of a point
`g` are the conjugates `g B g⁻¹` of the Borel subgroups `B` that are annihilated by `A`. -/
theorem annihilatedBorels_dual_adjointRepresentation (g : WithConv (H →ₐ[k] k)) (A : Module.Dual k 𝔏[H]) :
    annihilatedBorels H ((Derivation.adjointRepresentation k H k).dual g A) =
      (fun B ↦ B.conjugate g) '' annihilatedBorels H A := by
  have h (B : HopfIdeal k H) (g' : WithConv (H →ₐ[k] k)) (hg' : g' = g⁻¹) :
      B.conjugate g' ∈ annihilatedBorels H A ↔
        B ∈ annihilatedBorels H ((Derivation.adjointRepresentation k H k).dual g A) := by
    subst hg'
    exact conjugate_mem_annihilatedBorels_iff g⁻¹
  ext B
  refine ⟨fun hB ↦ ⟨B.conjugate g⁻¹, (h B _ rfl).mpr hB, HopfIdeal.conjugate_conjugate_inv B g⟩, ?_⟩
  rintro ⟨B, hB, rfl⟩
  exact (h _ _ rfl).mp (by simpa using hB)

/-- A nonzero multiple of a linear form annihilates the same Borel subgroups. -/
theorem annihilatedBorels_smul {c : k} (hc : c ≠ 0) (A : Module.Dual k 𝔏[H]) :
    annihilatedBorels H (c • A) = annihilatedBorels H A := by
  ext B
  simp [mem_annihilatedBorels, hc]

/-- The set of the linear forms that annihilate only finitely many Borel subgroups is stable under the coadjoint
action. -/
theorem dual_adjointRepresentation_mem_finiteBorelCovectors_iff (g : WithConv (H →ₐ[k] k)) {A : Module.Dual k 𝔏[H]} :
    (Derivation.adjointRepresentation k H k).dual g A ∈ finiteBorelCovectors H ↔ A ∈ finiteBorelCovectors H := by
  rw [mem_finiteBorelCovectors, annihilatedBorels_dual_adjointRepresentation, mem_finiteBorelCovectors]
  refine Set.finite_image_iff fun B _ B' _ h ↦ ?_
  simpa using congrArg (fun B ↦ B.conjugate g⁻¹) h

/-- The set of the linear forms that annihilate only finitely many Borel subgroups is stable under nonzero scalars. -/
theorem smul_mem_finiteBorelCovectors_iff {c : k} (hc : c ≠ 0) {A : Module.Dual k 𝔏[H]} :
    c • A ∈ finiteBorelCovectors H ↔ A ∈ finiteBorelCovectors H := by
  rw [mem_finiteBorelCovectors, annihilatedBorels_smul hc, mem_finiteBorelCovectors]

/-- **The linear forms that annihilate only finitely many Borel subgroups form an open set.** Let `H` be a reduced
affine algebraic group over an algebraically closed field `k`, of any characteristic. The linear forms `A` on the Lie
algebra of `H` for which only finitely many Borel subgroups `B` satisfy `A(Lie R_u B) = 0` form a Zariski open set. -/
theorem isOpen_finiteBorelCovectors [IsAlgClosed k] [IsReduced H] :
    IsOpen[modulePolynomialTopology k (Module.Dual k 𝔏[H])] (finiteBorelCovectors H) := by
  classical
  let := Derivation.adjointComodule (R := k) (H := H)
  obtain ⟨B, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  replace hB : B.IsBorelOverAlgClosed k H := (HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩
  let e : Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ[k] 𝔏[H] := Derivation.cotangentLinearEquiv (B := k)
  have he (g : WithConv (H →ₐ[k] k)) (x) : e (Comodule.basePointsRepresentation _ g x) =
      Derivation.adjointRepresentation k H k g (e x) := Derivation.cotangentLinearEquiv_basePointsRepresentation g x
  let W : Submodule k (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule.comap e.toLinearMap
  -- The Borel subgroups correspond to the cosets of the normalizer of `B`.
  have hN (g : WithConv (H →ₐ[k] k)) :=
    HopfIdeal.mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq (H := H.obj) B g
  have hopen := isOpen_setOf_finite_image_mk hB B.normalizer B.normalizer_le W fun n hn w hw ↦ by
    have := adjointRepresentation_mem_lieSubalgebra_conjugate_iff (I := B.unipotentRadical) (g := n) (x := e w)
    rw [← HopfIdeal.unipotentRadical_conjugate, (hN n).mp hn, ← he] at this
    exact this.mpr hw
  let := modulePolynomialTopology k (Module.Dual k 𝔏[H])
  let := modulePolynomialTopology k (Module.Dual k (Module.Dual k (Bialgebra.CotangentSpace k H)))
  convert hopen.preimage e.toLinearMap.dualMap.continuous_modulePolynomialTopology using 1
  ext A
  rw [mem_finiteBorelCovectors, Set.mem_preimage, LinearMap.dualMap_apply', Set.mem_ofPred_eq]
  have hout (g : WithConv (H →ₐ[k] k)) : B.conjugate (QuotientGroup.mk (s := CommHopfAlgCat.quotientPointsSubgroup
      H.obj B.normalizer (CommAlgCat.of k k)) g).out = B.conjugate g := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul
      (CommHopfAlgCat.quotientPointsSubgroup H.obj B.normalizer (CommAlgCat.of k k)) g
    rw [hn, HopfIdeal.conjugate_mul, (hN n).mp n.2]
  have himage : annihilatedBorels H A = (fun x ↦ B.conjugate (Quotient.out x)) '' ((QuotientGroup.mk :
      WithConv (H →ₐ[k] k) → WithConv (H →ₐ[k] k) ⧸ CommHopfAlgCat.quotientPointsSubgroup H.obj B.normalizer
        (CommAlgCat.of k k)) ''
      {g | ∀ w ∈ W, (A ∘ₗ e.toLinearMap) (Comodule.basePointsRepresentation _ g w) = 0}) := by
    ext B'
    constructor
    · intro hB'
      obtain ⟨g, rfl⟩ := (hB.isBorelOverAlgClosed_iff_exists_eq_conjugate B').mp hB'.1
      refine ⟨_, ⟨g, fun w hw ↦ ?_, rfl⟩, hout g⟩
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he]
      exact ((conjugate_mem_annihilatedBorels_iff g).mp hB').2 _ hw
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      simp only [hout]
      refine (conjugate_mem_annihilatedBorels_iff g).mpr ⟨hB, fun x hx ↦ ?_⟩
      obtain ⟨w, rfl⟩ := e.surjective x
      have := hg w hx
      rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he] at this
  rw [himage, Set.finite_image_iff]
  intro x _ y _ hxy
  have hmem : x.out⁻¹ * y.out ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B.normalizer (CommAlgCat.of k k) := by
    rw [hN, HopfIdeal.conjugate_mul]
    exact (congrArg (fun J ↦ J.conjugate x.out⁻¹) hxy).symm.trans (HopfIdeal.conjugate_inv_conjugate B _)
  have := QuotientGroup.eq.mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this

/-- Let `J` be an assignment of closed subgroups to closed subgroups that is compatible with conjugation. Then the
linear forms that vanish on the Lie algebra of `J B` for some Borel subgroup `B` form a closed set. -/
private theorem isClosed_setOf_exists_isBorelOverAlgClosed [IsAlgClosed k] [IsReduced H]
    {J : HopfIdeal k H → HopfIdeal k H} (hJ : ∀ B (g : WithConv (H →ₐ[k] k)), J (B.conjugate g) = (J B).conjugate g) :
    IsClosed[modulePolynomialTopology k (Module.Dual k 𝔏[H])]
      {A | ∃ B : HopfIdeal k H, B.IsBorelOverAlgClosed k H ∧ ∀ x ∈ (J B).lieSubalgebra (B := k), A x = 0} := by
  let := Derivation.adjointComodule (R := k) (H := H)
  obtain ⟨B, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  replace hB : B.IsBorelOverAlgClosed k H := (HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩
  let e : Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ[k] 𝔏[H] := Derivation.cotangentLinearEquiv (B := k)
  have he (g : WithConv (H →ₐ[k] k)) (x) : e (Comodule.basePointsRepresentation _ g x) =
      Derivation.adjointRepresentation k H k g (e x) := Derivation.cotangentLinearEquiv_basePointsRepresentation g x
  let W : Submodule k (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    ((J B).lieSubalgebra (B := k)).toSubmodule.comap e.toLinearMap
  have hclosed := isClosed_setOf_exists_forall_basePointsRepresentation_eq_zero hB W fun b hb w hw ↦ by
    have := adjointRepresentation_mem_lieSubalgebra_conjugate_iff (I := J B) (g := b) (x := e w)
    rw [← hJ, HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup (H := H.obj) B hb, ← he] at this
    exact this.mpr hw
  let := modulePolynomialTopology k (Module.Dual k 𝔏[H])
  let := modulePolynomialTopology k (Module.Dual k (Module.Dual k (Bialgebra.CotangentSpace k H)))
  convert hclosed.preimage e.toLinearMap.dualMap.continuous_modulePolynomialTopology using 1
  ext A
  constructor
  · rintro ⟨B', hB', hA⟩
    obtain ⟨g, rfl⟩ := (hB.isBorelOverAlgClosed_iff_exists_eq_conjugate B').mp hB'
    refine ⟨g, fun w hw ↦ ?_⟩
    rw [LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap, he]
    exact hA _ (by rw [hJ]; exact adjointRepresentation_mem_lieSubalgebra_conjugate_iff.mpr hw)
  · rintro ⟨g, hg⟩
    refine ⟨B.conjugate g, hB.conjugate g, fun x hx ↦ ?_⟩
    obtain ⟨x, rfl⟩ : ∃ y, Derivation.adjointRepresentation k H k g y = x :=
      ⟨Derivation.adjointRepresentation k H k g⁻¹ x, by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]⟩
    rw [hJ] at hx
    obtain ⟨w, rfl⟩ := e.surjective x
    have := hg w (adjointRepresentation_mem_lieSubalgebra_conjugate_iff.mp hx)
    rwa [LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap, he] at this

/-- **The linear forms that annihilate some Borel subgroup form a closed set.** Here `H` is a reduced affine algebraic
group over an algebraically closed field. -/
theorem isClosed_setOf_annihilatedBorels_nonempty [IsAlgClosed k] [IsReduced H] :
    IsClosed[modulePolynomialTopology k (Module.Dual k 𝔏[H])] {A | (annihilatedBorels H A).Nonempty} :=
  isClosed_setOf_exists_isBorelOverAlgClosed HopfIdeal.unipotentRadical_conjugate

/-- The linear forms that vanish on the whole Lie algebra of some Borel subgroup form a closed set. Here `H` is a
reduced affine algebraic group over an algebraically closed field. -/
theorem isClosed_setOf_exists_forall_mem_lieSubalgebra_eq_zero [IsAlgClosed k] [IsReduced H] :
    IsClosed[modulePolynomialTopology k (Module.Dual k 𝔏[H])]
      {A | ∃ B : HopfIdeal k H, B.IsBorelOverAlgClosed k H ∧ ∀ x ∈ B.lieSubalgebra (B := k), A x = 0} :=
  isClosed_setOf_exists_isBorelOverAlgClosed (J := id) fun _ _ ↦ rfl

/-- **Contraction.** Let `γ` be a polynomial curve of linear forms on the Lie algebra whose values at all `t ≠ 0` are
nonzero multiples of translates of one linear form `A` under the coadjoint action. If the value of `γ` at `0`
annihilates only finitely many Borel subgroups, then this is true for `A`. -/
theorem mem_finiteBorelCovectors_of_contraction [IsAlgClosed k] [IsReduced H] {A : Module.Dual k 𝔏[H]}
    (γ : PolynomialModule k (Module.Dual k 𝔏[H])) (h₀ : PolynomialModule.eval 0 γ ∈ finiteBorelCovectors H)
    (h : ∀ t : k, t ≠ 0 → ∃ (g : WithConv (H →ₐ[k] k)) (c : k), c ≠ 0 ∧
      PolynomialModule.eval t γ = c • (Derivation.adjointRepresentation k H k).dual g A) :
    A ∈ finiteBorelCovectors H := by
  obtain ⟨t, ht, htγ⟩ := exists_ne_zero_eval_mem isOpen_finiteBorelCovectors γ h₀
  obtain ⟨g, c, hc, hg⟩ := h t ht
  rwa [hg, smul_mem_finiteBorelCovectors_iff hc, dual_adjointRepresentation_mem_finiteBorelCovectors_iff] at htγ

end Borel

section Isomorphism

variable {k : Type u} [Field k] {H L : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The Lie algebra of an affine group with coordinate ring `A`: the derivations of `A` at the identity. -/
local notation "𝔏[" A "]" => Derivation k A (Bialgebra.CounitAlgebra k A k)

/-- The unipotent radical is compatible with isomorphisms of the ambient group. -/
theorem unipotentRadical_comapOfSurjective (e : H ≅ L) (J : HopfIdeal k L) :
    (J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2).unipotentRadical =
      J.unipotentRadical.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  ext x
  rw [HopfIdeal.mem_unipotentRadical, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_unipotentRadical,
    ← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotientIsoOfIso e J), HopfIdeal.mem_comapOfSurjective]
  have h := congrArg (fun f ↦ FiniteTypeCommHopfAlgCat.toBialgHom f x)
    (FiniteTypeCommHopfAlgCat.mkQuotient_comp_quotientIsoOfIso_hom e J)
  exact Iff.of_eq (congrArg (· ∈ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient L J)) h)

/-- **The annihilated Borel subgroups and isomorphisms of groups.** Let `e : H ≅ L` be an isomorphism of coordinate
rings, so that the group of `L` maps isomorphically to that of `H`. A Borel subgroup of the former is annihilated by the
restriction of a linear form `A` if and only if its image is annihilated by `A`. -/
theorem comapOfSurjective_mem_annihilatedBorels_iff (e : H ≅ L) {A : Module.Dual k 𝔏[H]} {J : HopfIdeal k L} :
    J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2 ∈
        annihilatedBorels H A ↔
      J ∈ annihilatedBorels L (A ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) := by
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.comapOfIso e⟩ ?_
  · simpa only [HopfIdeal.comapOfSurjective_comapOfSurjective, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp,
      Iso.symm_hom, e.inv_hom_id, FiniteTypeCommHopfAlgCat.toBialgHom_id, HopfIdeal.comapOfSurjective_id]
      using h.comapOfIso e.symm
  · rw [unipotentRadical_comapOfSurjective]
    refine ⟨fun h x hx ↦ h _ ((HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff _ _ _ x).mpr hx),
      fun h x hx ↦ ?_⟩
    have hx' : x = derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (derivationComp (B := k) (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) x) := by
      refine (derivationComp_derivationComp_eq_self_of_comp_eq_id _ _ ?_ x).symm
      rw [← FiniteTypeCommHopfAlgCat.toBialgHom_comp, e.hom_inv_id, FiniteTypeCommHopfAlgCat.toBialgHom_id]
    rw [hx'] at hx ⊢
    exact h _ ((HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff _ _ _ _).mp hx)

/-- The set of the Borel subgroups annihilated by a linear form on the Lie algebra of a group with the coordinate ring
`H`, in terms of an isomorphism `e : H ≅ L` of coordinate rings. -/
theorem annihilatedBorels_eq_image_comapOfSurjective (e : H ≅ L) (A : Module.Dual k 𝔏[H]) :
    annihilatedBorels H A =
      (fun J : HopfIdeal k L ↦ J.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
        (ConcreteCategory.bijective_of_isIso e.hom).2) ''
          annihilatedBorels L (A ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)) := by
  ext B
  constructor
  · intro hB
    have hJ : (B.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.inv)
        (ConcreteCategory.bijective_of_isIso e.inv).2).comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom e.hom)
          (ConcreteCategory.bijective_of_isIso e.hom).2 = B := by
      simp only [HopfIdeal.comapOfSurjective_comapOfSurjective, ← FiniteTypeCommHopfAlgCat.toBialgHom_comp,
        e.hom_inv_id, FiniteTypeCommHopfAlgCat.toBialgHom_id, HopfIdeal.comapOfSurjective_id]
    exact ⟨_, (comapOfSurjective_mem_annihilatedBorels_iff e).mp (hJ.symm ▸ hB), hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact (comapOfSurjective_mem_annihilatedBorels_iff e).mpr hJ

/-- For an isomorphism `e : H ≅ L` of coordinate rings, a linear form on the Lie algebra of `H` annihilates only
finitely many Borel subgroups if and only if this is true for its restriction to the Lie algebra of `L`. -/
theorem comp_derivationComp_mem_finiteBorelCovectors_iff (e : H ≅ L) {A : Module.Dual k 𝔏[H]} :
    A ∘ₗ derivationComp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) ∈ finiteBorelCovectors L ↔
      A ∈ finiteBorelCovectors H := by
  rw [mem_finiteBorelCovectors (H := H), annihilatedBorels_eq_image_comapOfSurjective e A]
  exact (Set.finite_image_iff fun I _ J _ h ↦ (HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ _).mp h).symm

end Isomorphism

end Functoriality
