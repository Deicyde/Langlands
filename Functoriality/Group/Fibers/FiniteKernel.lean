/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.TrivialIdentity
import TauCeti.Algebra.AlgebraicGroup.Connected.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.Reductive.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
import TauCeti.Algebra.Coalgebra.Comodule.AbsolutelySimple
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Simple
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.IntegralClosure.Quotient

/-!
# Simple representations with finite common kernel

Let `G` be a reduced affine group of finite type over an algebraically closed field. Its unipotent radical is trivial if
and only if `G` has finitely many simple representations whose common kernel is finite
(`exists_isSimpleWithFiniteKernel`, `IsSimpleWithFiniteKernel.unipotentRadicalDefiningIdeal_eq_augmentation`). The proof
does not use the structure theory of reductive groups.

The representations are given by their matrices, with entries in the coordinate ring of `G`. Equations say that these
are matrices of representations, the linear independence of the entries says that the representations are simple, and
the finiteness of a quotient of the coordinate ring says that the common kernel is finite (`IsSimpleWithFiniteKernel`).
In this form the criterion can be compared in different fibres of a group scheme.
-/

@[expose] public section

open Module Polynomial TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

universe u

/-- Let `H` be the coordinate ring of an affine group `G` over a field `k`. The matrices `Y i` with entries in `H` are
matrices of representations of `G`. These are simple (or zero), also over all extensions of `k`, because the entries of
`Y i` are linearly independent; this implies as well that the counit maps `Y i` to the identity matrix. The common
kernel of the representations, the closed subgroup where all `Y i` are the identity matrix, is finite. -/
structure IsSimpleWithFiniteKernel (k : Type*) {H ι : Type*} [Field k] [CommRing H] [Bialgebra k H] {n : ι → ℕ}
    (Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) H) : Prop where
  comul (i p q) : Coalgebra.comul (R := k) (Y i p q) = ∑ r, Y i p r ⊗ₜ[k] Y i r q
  linearIndependent (i) : LinearIndependent k (Function.uncurry (Y i))
  finite : Module.Finite k (H ⧸ Ideal.span (Set.range fun x : Σ i, Fin (n i) × Fin (n i) ↦ (Y x.1 - 1) x.2.1 x.2.2))

/-! ### A group with finitely many simple representations whose common kernel is finite -/

/-- The counit maps a matrix `Y` with `Δ Y = Y ⊗ Y` and linearly independent entries to the identity matrix. -/
private theorem counit_eq_of_linearIndependent {k C ι : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
    [Fintype ι] [DecidableEq ι] {Y : Matrix ι ι C}
    (hY : ∀ p q, Coalgebra.comul (R := k) (Y p q) = ∑ r, Y p r ⊗ₜ[k] Y r q)
    (h : LinearIndependent k (Function.uncurry Y)) (p q : ι) :
    Coalgebra.counit (R := k) (Y p q) = (1 : Matrix ι ι k) p q := by
  have h₁ := congr(TensorProduct.lid k C $(Coalgebra.rTensor_counit_comul (R := k) (Y p q)))
  rw [hY] at h₁
  refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (h.comp (fun r ↦ (r, q)) (Prod.mk_left_injective q))
    (fun r ↦ Coalgebra.counit (R := k) (Y p r) - (1 : Matrix ι ι k) p r) ?_ q)
  simpa [sub_smul, Matrix.one_apply, sub_eq_zero, Function.uncurry] using h₁

/-- A representation is simple or zero if its matrix coefficients are linearly independent. -/
private theorem isCompletelyReducible_of_linearIndependent {k C M ι : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M] [Fintype ι] (b : Basis ι k M)
    (h : LinearIndependent k (Function.uncurry (Comodule.coefficientMatrix (C := C) b))) :
    Comodule.IsCompletelyReducible k C M := by
  classical
  cases subsingleton_or_nontrivial M
  · exact Comodule.isCompletelyReducible_of_subsingleton
  have := Module.Finite.of_basis b
  have : IsSimpleOrder (Subcomodule k C M) := by
    refine (Comodule.isAbsolutelyIrreducible_convolutionAction_iff.mp ⟨finrank_pos, top_unique fun T _ ↦ ?_⟩).1
    -- the endomorphism `T` is the action of a functional with prescribed values at the matrix coefficients
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr h)
    let f : C →ₗ[k] k := Finsupp.linearCombination k (Function.uncurry (LinearMap.toMatrix b b T)) ∘ₗ g
    refine Submodule.subset_span ⟨toConv f, (LinearMap.toMatrix b b).injective ?_⟩
    ext i j
    have : g (Comodule.coefficientMatrix (C := C) b i j) = Finsupp.single (i, j) 1 := by
      simpa [Function.uncurry] using LinearMap.congr_fun hg (Finsupp.single (i, j) 1)
    simp [b.toMatrix_convolutionAction, f, this, Function.uncurry]
  exact Comodule.isCompletelyReducible_of_isSimpleOrder

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced H]

/-- An affine group over an algebraically closed field has a trivial unipotent radical if it has simple representations
with finite common kernel: a normal unipotent subgroup acts trivially on simple representations, so it is finite, and it
is trivial if it is also smooth and connected. -/
theorem IsSimpleWithFiniteKernel.unipotentRadicalDefiningIdeal_eq_augmentation {ι : Type*} {n : ι → ℕ}
    {Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) H} (h : IsSimpleWithFiniteKernel k Y) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H := by
  refine (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff H).mpr fun I hI ↦ ?_
  have := hI.isReduced
  have := hI.connectedSpace
  let π := (CommHopfAlgCat.mkQuotient H.obj I).hom
  have hπ : Function.Surjective π := CommHopfAlgCat.mkQuotient_surjective _ _
  have hker (x : H) : π x = 0 ↔ x ∈ I := CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I x
  -- the subgroup acts trivially on the simple representations
  have hY (i p q) : (Y i - 1) p q ∈ I := by
    let _ : Comodule k H (Fin (n i) → k) := Comodule.matrixComodule k (Y i)
      ((Comodule.map_comul_iff k (Y i)).mpr (h.comul i)) (Comodule.counit_basisFun_of_map_counit k (Y i)
        ((Comodule.map_counit_iff k (Y i)).mpr (counit_eq_of_linearIndependent (h.comul i) (h.linearIndependent i))))
    have hb : Comodule.coefficientMatrix (C := H) (Pi.basisFun k (Fin (n i))) = Y i :=
      Comodule.coefficientMatrix_matrixComodule k (Y i) _ _
    have hq := HopfIdeal.mkQuotient_coact_eq_tmul_one_of_isNormal_of_forall_isUnipotentPoint_of_isCompletelyReducible
      hI.isNormal hI.smoothUnipotent.isUnipotentPoint
      (isCompletelyReducible_of_linearIndependent _ (hb ▸ h.linearIndependent i)) (Pi.basisFun k (Fin (n i)) q)
    rw [Comodule.coact_basis_eq_sum_coefficientMatrix, hb] at hq
    have hpq : π (Y i p q) = (1 : Matrix _ _ k) p q • 1 := by
      simpa [Pi.single_apply, Matrix.one_apply, π] using
        congr(TensorProduct.equivFinsuppOfBasisLeft (Pi.basisFun k (Fin (n i))) $hq p)
    rw [← hker, Matrix.sub_apply, map_sub, hpq]
    simp [Matrix.one_apply]
  -- so it is finite
  have hle := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun x : Σ i, Fin (n i) × Fin (n i) ↦ hY x.1 x.2.1 x.2.2)
  have := h.finite
  have : Module.Finite k (CommHopfAlgCat.quotient H.obj I) :=
    .of_surjective (Ideal.Quotient.factorₐ k hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
  have hbot : (⊥ : HopfIdeal k (CommHopfAlgCat.quotient H.obj I)).comapOfSurjective π hπ = I := by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_bot, hker]
  rw [← hbot, ← HopfIdeal.augmentation_eq_bot_of_moduleFinite, HopfIdeal.comapOfSurjective_augmentation]

/-! ### Simple representations of a group with trivial unipotent radical -/

omit [IsAlgClosed k] [IsReduced H] in
/-- A point that acts trivially on all simple representations is unipotent. -/
private theorem isUnipotentPoint_of_forall_isSimpleOrder {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [IsSimpleOrder (Subcomodule k H M)],
      Comodule.basePointsRepresentation (H := H) M g = 1) : HopfAlgebra.IsUnipotentPoint g := by
  have key (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M],
      finrank k M ≤ n → (Comodule.basePointsRepresentation (H := H) M g - 1) ^ n = 0 := by
    induction n with
    | zero =>
      intro M _ _ _ _ hM
      have := finrank_zero_iff.mp (Nat.le_zero.mp hM)
      exact Subsingleton.elim _ _
    | succ n ih =>
      intro M _ _ _ _ hM
      cases subsingleton_or_nontrivial M
      · exact Subsingleton.elim _ _
      -- `g - 1` vanishes on a simple subrepresentation `S`, and its `n`-th power vanishes on `M / S`
      have : Nontrivial (Subcomodule k H M) := Subcomodule.nontrivial_iff.mpr ‹_›
      obtain ⟨S, hS, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Subcomodule k H M)).resolve_left top_ne_bot
      have := Subcomodule.isSimpleOrder_of_isAtom hS
      have hn : finrank k (M ⧸ S.toSubmodule) ≤ n := by
        have : Nontrivial S.toSubmodule := Comodule.nontrivial_of_isSimpleOrder k H S
        have : 0 < finrank k S.toSubmodule := finrank_pos
        have := S.toSubmodule.finrank_quotient_add_finrank
        lia
      have hQ : (Comodule.basePointsRepresentation (H := H) (M ⧸ S.toSubmodule) g - 1).comp S.mkQ.toLinearMap =
          S.mkQ.toLinearMap.comp (Comodule.basePointsRepresentation (H := H) M g - 1) := by
        rw [LinearMap.sub_comp, LinearMap.comp_sub, Comodule.Hom.comp_basePointsRepresentation]
        rfl
      ext x
      have hx : S.mkQ (((Comodule.basePointsRepresentation (H := H) M g - 1) ^ n) x) = 0 := by
        simpa [ih _ hn] using (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hQ n) x).symm
      rw [S.mkQ_eq_zero_iff] at hx
      have := (Subcomodule.subtype S).map_basePointsRepresentation g ⟨_, hx⟩
      rw [hg S] at this
      simpa [pow_succ', sub_eq_zero] using this.symm
  refine (HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mpr fun M ↦ ?_
  let _ := Module.addCommMonoidToAddCommGroup k (M := M)
  exact (Comodule.isNilpotent_endOfPoint_sub_one_iff g).mpr ⟨_, key _ M le_rfl⟩

/-- An affine group over an algebraically closed field with trivial unipotent radical has finitely many simple
representations with finite common kernel: the common kernel of all simple representations is a normal subgroup, and its
identity component is unipotent, hence trivial. -/
theorem exists_isSimpleWithFiniteKernel
    (hH : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H = HopfIdeal.augmentation k H) :
    ∃ (ι : Type u) (_ : Finite ι) (n : ι → ℕ) (Y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) H),
      IsSimpleWithFiniteKernel k Y := by
  classical
  -- the points that act trivially on all simple representations, and the equations of this subgroup
  let N : Subgroup (WithConv (H →ₐ[k] k)) := ⨅ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M)
    (_ : IsSimpleOrder (Subcomodule k H M)), (Comodule.basePointsRepresentation (H := H) M).ker
  let X : Set H := {x | ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M)
    (_ : IsSimpleOrder (Subcomodule k H M)) (n : ℕ) (b : Basis (Fin n) k M) (p q : Fin n),
      (Comodule.coefficientMatrix (C := H) b - 1) p q = x}
  have hN (g : WithConv (H →ₐ[k] k)) : g ∈ N ↔ ∀ x ∈ X, g.ofConv x = 0 := by
    have hX (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] {n : ℕ} (b : Basis (Fin n) k M) (p q : Fin n) :
        g.ofConv ((Comodule.coefficientMatrix (C := H) b - 1) p q) =
          b.repr (Comodule.basePointsRepresentation (H := H) M g (b q)) p - b.repr (b q) p := by
      simp [Comodule.coefficientMatrix_apply, Matrix.one_apply, Finsupp.single_apply]
    simp only [N, Subgroup.mem_iInf, MonoidHom.mem_ker]
    refine ⟨?_, fun h M _ _ _ _ ↦ ?_⟩
    · rintro h _ ⟨M, _, _, _, _, n, b, p, q, rfl⟩
      rw [hX, h M _ _ _ ‹_›, one_apply_eq_self, sub_self]
    · have : Module.Finite k M := Comodule.finite_of_isSimpleOrder (C := H)
      refine (finBasis k M).ext fun q ↦ (finBasis k M).ext_elem fun p ↦ sub_eq_zero.mp ?_
      rw [one_apply_eq_self, ← hX]
      exact h _ ⟨M, _, _, _, ‹_›, _, _, p, q, rfl⟩
  have hu {g : WithConv (H →ₐ[k] k)} (hg : g ∈ N) : HopfAlgebra.IsUnipotentPoint g := by
    simp only [N, Subgroup.mem_iInf, MonoidHom.mem_ker] at hg
    exact isUnipotentPoint_of_forall_isSimpleOrder fun M _ _ _ _ ↦ hg M _ _ _ ‹_›
  -- it is a normal reduced closed subgroup
  let I := HopfIdeal.vanishingIdeal N
  have hXI : X ⊆ I := fun x hx ↦ (HopfIdeal.mem_vanishingIdeal N x).mpr fun g ↦ (hN g).mp g.2 x hx
  have hI : I.IsNormal := by
    have : N.Normal := by
      iterate 5 refine Subgroup.normal_iInf_normal fun _ ↦ ?_
      infer_instance
    refine (HopfIdeal.normalizer_eq_bot_iff I).mp (le_bot_iff.mp ?_)
    rw [← HopfIdeal.vanishingIdeal_top (k := k)]
    exact HopfIdeal.normalizer_vanishingIdeal_le_of_le_normalizer (Subgroup.normalizer_eq_top_iff.mpr this).ge
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H I) := HopfIdeal.isReduced_quotient_vanishingIdeal N
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  -- its identity component is unipotent, hence trivial, and so the subgroup is finite
  have hI₀ : I.identityComponent = HopfIdeal.augmentation k H := by
    refine (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff H).mp hH _
      (.mk hI.identityComponent I.geometricallyConnected_identityComponent ?_)
    refine (smoothUnipotentCommHopfAlgProperty.iff_smooth_and_forall_isUnipotentPoint k).mpr
      ⟨I.smooth_identityComponent, fun g ↦ ?_⟩
    refine (HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective (CommHopfAlgCat.mkQuotient H.obj _).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _) g).mp (hu ((hN _).mpr fun x hx ↦ ?_))
    exact (congrArg g.ofConv ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr
      (I.le_identityComponent (hXI hx)))).trans (map_zero _)
  have : Module.Finite k (FiniteTypeCommHopfAlgCat.quotient H I) := by
    refine FiniteTypeCommHopfAlgCat.moduleFinite_of_identityComponentHopfIdeal_eq_augmentation _ ?_
    have hπ := CommHopfAlgCat.mkQuotient_surjective H.obj I
    refine HopfIdeal.ext (hπ.forall.mpr fun x ↦ ?_)
    rw [← HopfIdeal.mem_identityComponent, hI₀, ← HopfIdeal.comapOfSurjective_augmentation _ hπ,
      HopfIdeal.mem_comapOfSurjective]
  -- finitely many of the equations generate the same ideal; they belong to finitely many simple representations
  obtain ⟨S, hSX, hS⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).mp (IsNoetherian.noetherian (Ideal.span X))
  choose M _ _ _ _ n b p q hx using fun x : S ↦ hSX x.2
  refine ⟨S, inferInstance, n, fun x ↦ Comodule.coefficientMatrix (C := H) (b x),
    fun x ↦ Comodule.comul_coefficientMatrix_eq_sum _, fun x ↦ Comodule.linearIndependent_coefficientMatrix _, ?_⟩
  -- a function on `G` satisfies a monic equation on the subgroup, so a power of the equation is in the ideal
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨Ideal.Quotient.mk_surjective.forall.mpr fun t ↦ ?_⟩,
    inferInstance⟩
  obtain ⟨P, hP, hPt⟩ := Algebra.IsIntegral.isIntegral (R := k) ((CommHopfAlgCat.mkQuotient H.obj I).hom t)
  have hPI : aeval t P ∈ I := by
    rw [← CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I, ← hPt]
    exact (aeval_algHom_apply (CommHopfAlgCat.mkQuotient H.obj I).hom t P).symm
  obtain ⟨m, hm⟩ : aeval t P ∈ (Ideal.span X).radical := by
    refine (mem_radical_iff_forall_algHom_apply_eq_zero (k := k) (K := k) _ _).mpr fun f hf ↦ ?_
    exact (HopfIdeal.mem_vanishingIdeal N _).mp hPI ⟨toConv f, (hN _).mpr fun x hx ↦ hf (Ideal.subset_span hx)⟩
  rw [← map_pow] at hm
  refine (isIntegral_quotient_iff _ _).mpr ⟨P ^ m, hP.pow m, Ideal.span_le.mpr (fun x hxS ↦ ?_) (hS.le hm)⟩
  exact Ideal.subset_span ⟨⟨⟨x, hxS⟩, p ⟨x, hxS⟩, q ⟨x, hxS⟩⟩, hx ⟨x, hxS⟩⟩

end Functoriality
