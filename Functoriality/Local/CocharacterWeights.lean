/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.TorusParameter
public import Functoriality.Group.CocharacterModulus
public import Functoriality.Group.RootMultiplicity
import Functoriality.Lemmas.AdjointEigenspaces

/-!
# The weights of a cocharacter over a completion on the Lie algebra

Let `v` be a place of `F`, and let `l` be a cocharacter of `G` over the completion `F_v`. The multiplicative group acts
through `l` and the adjoint action on the Lie algebra of `G` over `F_v`. Suppose that `l` is conjugate, over the
algebraic closure of `F_v`, to the cocharacter `y ∈ Y` of the maximal torus of an absolute root datum `D`. Then the
weight `n` of `l` has the same dimension as the sum of the weight spaces of the characters `χ ∈ X` with `⟨χ, y⟩ = n`
(`LocalCocharacter.IsConjugateTo.finrank_adjointWeightSpace`).

The characters `χ` and `-χ` have the same multiplicity, so the sum of all weights of `l` is zero
(`LocalCocharacter.IsConjugateTo.finsum_finrank_mul_eq_zero`). If `y` is dominant, then the determinant of `l` on the
Lie algebra of the unipotent radical of its parabolic subgroup has the weight `⟨2ρ, y⟩`, where `2ρ` is the sum of the
positive roots (`LocalCocharacter.IsConjugateTo.detWeight_eq`), because every root has the multiplicity one
(`Functoriality.Group.RootMultiplicity`).

*Proof.* The weight spaces of `l` over `F_v` and of `y` over the algebraic closure of `F` are eigenspaces of the adjoint
action of the points `l(ϖ)` and `y(ϖ)`, because the powers of a uniformizer `ϖ` are pairwise different. These two points
are conjugate over the algebraic closure of `F_v`, and the dimensions of eigenspaces do not change under conjugation and
under extensions of the field (`Functoriality.Lemmas.AdjointEigenspaces`).
-/

@[expose] public section

open CategoryTheory Module TauCeti TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {v : Place k F} (D : AbsoluteRootData G ι X Y)

/-- A point of the maximal torus over the algebraic closure of `F_v`, as a point of the diagonalizable group with the
characters of the torus. -/
private theorem exists_mapDomain_torusCoordinateMap (i : PlaceEmbedding v)
    [Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    (hi : ∀ x, algebraMap (AlgebraicClosure F) (AlgebraicClosure v.Completion) x = i x)
    (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) :
    ∃ t' : WithConv (MonoidAlgebra (AlgebraicClosure F)
        (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus)) →ₐ[AlgebraicClosure F]
          AlgebraicClosure v.Completion),
      AlgHom.baseChangePointsMulEquiv (A := G.obj) (K := AlgebraicClosure F)
        (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj D.torus).hom t) =
          BialgHom.mapDomain (torusCoordinateMap D) t' ∧
        ∀ χ : X, torusCharacterValue D i χ t =
          DiagonalizableGroup.charOfPoint t'.ofConv (D.characterEquiv χ).toMul := by
  let l : AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus →ₐ[AlgebraicClosure F]
      AlgebraicClosure v.Completion :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) t.ofConv (fun _ _ ↦ Commute.all _ _)
  have hl (z) : Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) z = l z := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul a b => simp [l, hi]
  refine ⟨toConv (l.comp (MonoidAlgebra.liftGroupLikeBialgHom : _ →ₐc[AlgebraicClosure F]
    AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus).toAlgHom), ?_, fun χ ↦ ?_⟩
  · refine WithConv.ofConv_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_))
    have h := congrArg l (BialgHom.liftGroupLikeBialgHom_characterRestriction
      (CommHopfAlgCat.mkQuotient G.obj D.torus).hom
      (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top ((1 : AlgebraicClosure F) ⊗ₜ[F] a))
    simp only [l] at h ⊢
    simp at h ⊢
    exact h.symm
  · rw [torusCharacterValue, hl, DiagonalizableGroup.charOfPoint_apply_coe]
    simp

/-- The powers of a uniformizer are pairwise different. -/
private theorem injective_zpow_of_ord_eq_one {ϖ : v.Completionˣ} (hϖ : v.completionPlace.ord (ϖ : v.Completion) = 1) :
    Function.Injective fun n : ℤ ↦ ϖ ^ n := fun m n (h : ϖ ^ m = ϖ ^ n) ↦ by
  have h := congrArg (fun x : v.Completionˣ ↦ v.completionPlace.ord (x : v.Completion)) h
  simpa only [Units.val_zpow_eq_zpow_val, Place.ord_zpow, hϖ, mul_one] using h

variable {D} in
/-- **The weights of a cocharacter over `F_v` that is conjugate to `y ∈ Y`**: the weight `n` has the multiplicity
`∑ χ, weightMultiplicity D χ`, where the sum is over all `χ` with `⟨χ, y⟩ = n`. -/
theorem LocalCocharacter.IsConjugateTo.finrank_adjointWeightSpace {l : LocalCocharacter G v} {i : PlaceEmbedding v}
    {y : Y} (hl : l.IsConjugateTo D i y) (n : ℤ) :
    finrank v.Completion (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv v.Completion v.Completion ℤ).toBialgHom.comp l) (.ofAdd n)) =
      ∑ᶠ (χ : X) (_ : D.rootDatum.toLinearMap χ y = n), weightMultiplicity D χ := by
  classical
  -- the value at a uniformizer
  obtain ⟨ϖ', hϖ'⟩ := v.completionPlace.ord_surjective 1
  let ϖ : v.Completionˣ := .mk0 ϖ' (by rintro rfl; simp at hϖ')
  let c : (AlgebraicClosure v.Completion)ˣ := Units.map (algebraMap v.Completion (AlgebraicClosure v.Completion)) ϖ
  have hc : Function.Injective fun n : ℤ ↦ c ^ n := by
    refine fun m n h ↦ injective_zpow_of_ord_eq_one (ϖ := ϖ) hϖ' (Units.map_injective
      (f := (algebraMap v.Completion (AlgebraicClosure v.Completion)).toMonoidHom)
      (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective ?_)
    exact (map_zpow _ _ _).trans (h.trans (map_zpow _ _ _).symm)
  obtain ⟨g, hg⟩ := hl
  obtain ⟨t, ht, ht'⟩ := hg c
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  obtain ⟨t', h₁, h₂⟩ := exists_mapDomain_torusCoordinateMap D i (fun _ ↦ rfl) t
  -- all weight spaces are eigenspaces of the point `l c` and of its conjugate, which lies in the torus
  have h₃ : Cocharacter.pointsHom (AlgebraicClosure v.Completion) l c =
      AlgHom.baseChangePointsMulEquiv (A := G.obj) (K := v.Completion) (l.eval (AlgebraicClosure v.Completion) c) :=
    (MulEquiv.apply_symm_apply _ _).symm
  have key := (finrank_eigenspace_adjointRepresentation_baseChange (F := F) (K := AlgebraicClosure F) (H := G.obj)
    (g * l.eval (AlgebraicClosure v.Completion) c * g⁻¹) ((c ^ n : _ˣ) : AlgebraicClosure v.Completion)).trans <|
    (finrank_eigenspace_conj (Derivation.adjointRepresentation F G.obj (AlgebraicClosure v.Completion)) g
      (l.eval (AlgebraicClosure v.Completion) c) ((c ^ n : _ˣ) : AlgebraicClosure v.Completion)).trans <|
    (finrank_eigenspace_adjointRepresentation_baseChange (F := F) (K := v.Completion) (H := G.obj)
      (l.eval (AlgebraicClosure v.Completion) c) ((c ^ n : _ˣ) : AlgebraicClosure v.Completion)).symm
  rw [← h₃, finrank_eigenspace_adjointRepresentation_pointsHom l hc n, ← ht, h₁,
    finrank_eigenspace_adjointRepresentation_mapDomain] at key
  rw [← key, ← finsum_comp_equiv (D.characterEquiv.toEquiv.trans Additive.toMul)]
  refine finsum_congr fun χ ↦ ?_
  change ∑ᶠ (_ : (DiagonalizableGroup.charOfPoint t'.ofConv (D.characterEquiv χ).toMul :
    AlgebraicClosure v.Completion) = ((c ^ n : _ˣ) : _)), weightMultiplicity D χ = _
  rw [← h₂, ht', Units.val_inj, hc.eq_iff]

variable {D} in
/-- **The sum of the weights of a cocharacter is zero** on the Lie algebra of a reductive group, if they are counted
with their multiplicities. -/
theorem LocalCocharacter.IsConjugateTo.finsum_finrank_mul_eq_zero {l : LocalCocharacter G v} {i : PlaceEmbedding v}
    {y : Y} (hl : l.IsConjugateTo D i y) :
    ∑ᶠ n : ℤ, (finrank v.Completion (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv v.Completion v.Completion ℤ).toBialgHom.comp l) (.ofAdd n)) : ℤ) *
      n = 0 := by
  -- the weights `n` and `-n` have the same multiplicity
  have h (n : ℤ) : ∑ᶠ (χ : X) (_ : D.rootDatum.toLinearMap χ y = -n), weightMultiplicity D χ =
      ∑ᶠ (χ : X) (_ : D.rootDatum.toLinearMap χ y = n), weightMultiplicity D χ := by
    rw [← finsum_comp_equiv (Equiv.neg X)]
    simp only [Equiv.neg_apply, map_neg, LinearMap.neg_apply, neg_inj, weightMultiplicity_neg]
  refine self_eq_neg.1 ?_
  conv_lhs => rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  rw [← finsum_neg_distrib]
  refine finsum_congr fun n ↦ ?_
  rw [Equiv.neg_apply, hl.finrank_adjointWeightSpace, hl.finrank_adjointWeightSpace, h, mul_neg]

variable {D} in
/-- The weight of a cocharacter that is conjugate to the dominant coweight `y` on the determinant of the Lie algebra of
the unipotent radical is the sum of the numbers `⟨α, y⟩` over the positive roots `α`, each with the multiplicity of
`α`. -/
private theorem LocalCocharacter.IsConjugateTo.detWeight_eq_finsum {l : LocalCocharacter G v} {i : PlaceEmbedding v}
    {y : Y} (hl : l.IsConjugateTo D i y) (hy : IsDominantCoweight D y) :
    (⟨l⟩ : ParabolicSubgroup (localGroup G v)).detWeight = ∑ᶠ (j : ι) (_ : D.base.IsPos j),
      weightMultiplicity D (D.rootDatum.root j) * D.rootDatum.toLinearMap (D.rootDatum.root j) y := by
  classical
  have := D.finite_index
  let f (j : ι) : ℤ := D.rootDatum.toLinearMap (D.rootDatum.root j) y
  let g (j : ι) : ℤ := weightMultiplicity D (D.rootDatum.root j) * f j
  -- positive roots have a nonnegative value at `y`, so roots with a positive value at `y` are positive
  have hf {j} (hj : D.base.IsPos j) : 0 ≤ f j :=
    RootPairing.map_nonneg_of_mem_posRootCone (D.rootDatum.toLinearMap.flip y).toAddMonoidHom
      hy (root_mem_posRootCone_of_mem_posRoots _ _ ((mem_posRoots _ _ j).2 hj))
  have hf' {j} (hj : 0 < f j) : D.base.IsPos j := by
    let := D.rootDatum.indexNeg
    refine (RootPairing.Base.IsPos.or_neg D.base j).resolve_right fun h ↦ (hf h).not_gt ?_
    simpa [f, RootPairing.root_neg_index] using hj
  let S : Finset ι := (posRootsFinset D.rootDatum D.base).filter fun j ↦ 0 < f j
  have hS {j} : j ∈ S ↔ 0 < f j :=
    Finset.mem_filter.trans ⟨And.right, fun hj ↦ ⟨(mem_posRootsFinset _ _ j).2 ((mem_posRoots _ _ j).2 (hf' hj)), hj⟩⟩
  have h₁ : ∑ᶠ (j : ι) (_ : D.base.IsPos j), g j = ∑ j ∈ S, g j :=
    finsum_cond_eq_sum_of_cond_iff _ fun {j} hj ↦
      ⟨fun h ↦ hS.2 ((hf h).lt_of_ne' (right_ne_zero_of_mul hj)), fun h ↦ hf' (hS.1 h)⟩
  -- the weight `n` of `l` belongs to the roots with the value `n` at `y`
  have h₂ (n : Set.Ioi (0 : ℤ)) : ((finrank v.Completion (Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv v.Completion v.Completion ℤ).toBialgHom.comp l)
        (.ofAdd (n : ℤ))) : ℕ) : ℤ) * n = ∑ j ∈ S with f j = n, g j := by
    rw [hl.finrank_adjointWeightSpace, finsum_cond_eq_sum_of_cond_iff (t := {j ∈ S | f j = n}.map D.rootDatum.root) _
      fun {χ} hχ ↦ ?_, Finset.sum_map, Nat.cast_sum, Finset.sum_mul]
    · exact Finset.sum_congr rfl fun j hj ↦ congrArg _ (Finset.mem_filter.1 hj).2.symm
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := (weightMultiplicity_ne_zero_iff D (by rintro rfl; simpa [← h] using n.2)).1 hχ
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨hS.2 (n.2.trans_eq h.symm), h⟩)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
        exact (Finset.mem_filter.1 hj).2
  rw [h₁, ← finsum_sum_filter f S g, ParabolicSubgroup.detWeight, finsum_congr h₂,
    finsum_set_coe_eq_finsum_mem (Set.Ioi (0 : ℤ)) (f := fun n ↦ ∑ j ∈ S with f j = n, g j)]
  refine finsum_congr fun n ↦ ?_
  by_cases hn : 0 < n
  · exact finsum_eq_if.trans (ite_eq_left hn)
  · refine (finsum_eq_if.trans (ite_eq_right hn)).trans (Eq.symm ?_)
    exact Finset.sum_eq_zero fun j hj ↦ absurd (hS.1 (Finset.mem_filter.1 hj).1) ((Finset.mem_filter.1 hj).2 ▸ hn)

variable {D} in
/-- **The weight of a dominant cocharacter on the determinant of the Lie algebra of the unipotent radical**: if the
cocharacter `l` over `F_v` is conjugate to the dominant coweight `y`, then its weight is `⟨2ρ, y⟩`, where `2ρ` is the
sum of the positive roots. -/
theorem LocalCocharacter.IsConjugateTo.detWeight_eq {l : LocalCocharacter G v} {i : PlaceEmbedding v} {y : Y}
    (hl : l.IsConjugateTo D i y) (hy : IsDominantCoweight D y) :
    (⟨l⟩ : ParabolicSubgroup (localGroup G v)).detWeight = D.rootDatum.toLinearMap (sumPositiveRoots D) y := by
  have := D.finite_index
  rw [hl.detWeight_eq_finsum hy, sumPositiveRoots, twoWeylVector_def, map_sum, LinearMap.sum_apply,
    finsum_cond_eq_sum_of_cond_iff (t := posRootsFinset D.rootDatum D.base) _ fun {j} _ ↦ by simp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [weightMultiplicity_root_eq_one, Nat.cast_one, one_mul]

end Functoriality
