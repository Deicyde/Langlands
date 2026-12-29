/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.Quadrics
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Cauchy.Basic
import Functoriality.Lemmas.BoundedWidth.HighestWeight
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Cauchy.Summand
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight

/-!
# Weyl modules and the polynomials in the entries of a matrix

The Cauchy decomposition, proved in TauCeti, says that the forms of degree `d` in the entries of a generic `m × n`
matrix are the direct sum of the representations `S_μ (k ^ m) ⊗ S_μ (k ^ n)` of `GL m × GL n`, over the partitions `μ`
of `d` with at most `min m n` parts. This file derives from it the maps and the facts that the proof of Theorem 24.14
uses.

* `WeylMod k n μ` with the action `weylRep k n μ` is TauCeti's Weyl module for the Young diagram of the partition `μ`.
* `cauchyIncl μ` and `cauchyCoeff μ` are the inclusion of the summand of `μ` and the projection to it. The projection is
  defined on all polynomials, by zero on the forms of a degree different from `d`.
* A vector `u` of `S_μ (k ^ n)` gives a map `cauchyMap μ u` from `S_μ (k ^ m)` to the polynomials, and a functional `σ`
  gives a map `cauchyComponent μ σ` in the other direction. Both commute with `GL m`, and their composite is the
  multiplication by `σ u` (`cauchyComponent_cauchyMap`). By `mem_of_forall_cauchyMap_comp_mem`, a linear map with values
  in the polynomials is a sum of its composites with the maps `cauchyMap μ u ∘ₗ cauchyComponent μ σ`.
* `exists_semiinvariant`, `rowLen_eq_of_semiinvariant`: if `μ` has at most `n` parts, then `S_μ (k ^ n)` contains a
  nonzero vector on which the upper triangular matrices act through the weight `μ`, and no such vector for another
  weakly decreasing weight. The weights of all eigenvectors of the diagonal matrices have a first entry that is at most
  the first part of `μ` (`le_rowLen_zero_of_isDiag`).
* `exists_tmul_semiinvariant`: for a partition `γ` with at most `r` rows and first row at most `M`, the tensor product
  of `S_γ (k ^ r)` with the ring of polynomials in the entries of a symmetric matrix contains such a vector with a
  weight `l` that satisfies `M - i ≤ l i ≤ M`, if the entries are counted from `i = 1`.

The field `k` lies in the lowest universe here and in `Functoriality.Lemmas.BoundedWidth.NearRectangle`, because
TauCeti proves the Cauchy decomposition by counting dimensions in the category `FDRep` over a field in this universe.
The restriction is removed in `Functoriality.Lemmas.BoundedWidth.SchurFunctor`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix MvPolynomial TauCeti
open scoped Kronecker TensorProduct

namespace Functoriality

section Weyl

variable (k : Type) [Field k] [CharZero k] (n : ℕ) {d : ℕ}

/-- The Weyl module of a partition `μ`, the representation of `GL (Fin n) k` with highest weight `μ`. It is zero if
`μ` has more than `n` parts. -/
abbrev WeylMod (μ : d.Partition) : Type := (weylModuleOfShape k n (.ofPartition μ)).toSubmodule

/-- A Weyl module has a basis over the field `k`. This instance is a shortcut for the type class search. -/
instance (μ : d.Partition) : Module.Free k (WeylMod k n μ) := Module.Free.of_divisionRing k (WeylMod k n μ)

/-- The action of `GL (Fin n) k` on the Weyl module of a partition. -/
noncomputable abbrev weylRep (μ : d.Partition) : Representation k (GL (Fin n) k) (WeylMod k n μ) :=
  weylRepOfShape k n (.ofPartition μ)

variable {k n} {m : ℕ}

/-- The inclusion of the summand of `μ` in the Cauchy decomposition of the ring of polynomials in the entries of an
`m × n` matrix. -/
noncomputable def cauchyIncl (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1 →ₗ[k] MvPolynomial (Fin m × Fin n) k :=
  (homogeneousSubmodule _ k d).subtype ∘ₗ (cauchyDecomposition k m n d).toLinearMap ∘ₗ
    DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦ WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ

/-- The component of a polynomial in the entries of an `m × n` matrix in the summand of `μ` in the Cauchy
decomposition. -/
noncomputable def cauchyCoeff (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :
    MvPolynomial (Fin m × Fin n) k →ₗ[k] WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1 :=
  DirectSum.component k _ _ μ ∘ₗ (cauchyDecomposition k m n d).symm.toLinearMap ∘ₗ
    (homogeneousComponent d).codRestrict _ (homogeneousComponent_mem d)

/-- The value of `cauchyIncl`, as an element of the space of forms of degree `d`. -/
private theorem coe_cauchyDecomposition_lof (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (t : WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) :
    (cauchyDecomposition k m n d (DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
      WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ t) : MvPolynomial (Fin m × Fin n) k) = cauchyIncl μ t := rfl

/-- The value of `cauchyCoeff`. -/
private theorem cauchyCoeff_apply (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (f : MvPolynomial (Fin m × Fin n) k) :
    cauchyCoeff μ f = DirectSum.component k _ _ μ
      ((cauchyDecomposition k m n d).symm ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩) := rfl

/-- The summands of the partitions of `d` consist of forms of degree `d`. -/
theorem isHomogeneous_cauchyIncl (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (t : WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) : (cauchyIncl μ t).IsHomogeneous d :=
  (cauchyDecomposition k m n d (DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
    WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ t)).2

/-- The projection to the summand of `μ` is a left inverse of the inclusion. -/
theorem cauchyCoeff_cauchyIncl (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (t : WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) : cauchyCoeff μ (cauchyIncl μ t) = t := by
  have h : (⟨homogeneousComponent d (cauchyIncl μ t), homogeneousComponent_mem d _⟩ : homogeneousSubmodule _ k d) =
      cauchyDecomposition k m n d (DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ t) :=
    Subtype.ext (homogeneousComponent_eq_self (isHomogeneous_cauchyIncl μ t))
  rw [cauchyCoeff_apply, h, Representation.Equiv.symm_apply_apply]
  exact DirectSum.component.lof_self ..

/-- The components of a polynomial in the summands of the partitions of `d` add up to its component of degree `d`. -/
theorem sum_cauchyIncl_cauchyCoeff (d : ℕ) (f : MvPolynomial (Fin m × Fin n) k) :
    ∑ μ : {μ : d.Partition // μ.parts.card ≤ min m n}, cauchyIncl μ (cauchyCoeff μ f) = homogeneousComponent d f := by
  classical
  let x := (cauchyDecomposition k m n d).symm ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩
  have hx : cauchyDecomposition k m n d x = ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩ :=
    Representation.Equiv.apply_symm_apply ..
  have hsum : ∑ μ, DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
      WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ (DirectSum.component k _ _ μ x) = x := by
    simpa only [DirectSum.lof_eq_of, ← DirectSum.apply_eq_component] using DirectSum.sum_univ_of x
  have := congrArg (fun y ↦ (cauchyDecomposition k m n d y : MvPolynomial (Fin m × Fin n) k)) hsum
  simp only [map_sum, hx, Submodule.coe_sum, coe_cauchyDecomposition_lof] at this
  exact this

/-- The inclusion of the summand of `μ` commutes with the actions of `GL (Fin m) k` and `GL (Fin n) k`. -/
theorem cauchyIncl_map (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (g : GL (Fin m) k) (h : GL (Fin n) k)
    (t : WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) :
    cauchyIncl μ (TensorProduct.map (weylRep k m μ.1 g) (weylRep k n μ.1 h) t) =
      polynomialAction (g.1 ⊗ₖ h.1) (cauchyIncl μ t) := by
  have := (cauchyDecomposition k m n d).toIntertwiningMap.isIntertwining _ _ (g, h)
      (DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) μ t)
  simp only [Representation.Equiv.coe_toIntertwiningMap, Representation.directSum_apply, DirectSum.lmap_lof] at this
  have := congrArg Subtype.val this
  rw [coe_rectangularHomogeneousMatrixRep_apply, Representation.externalTensor_apply] at this
  exact this

/-- The projection to the summand of `μ` commutes with the actions of `GL (Fin m) k` and `GL (Fin n) k`. -/
theorem cauchyCoeff_polynomialAction (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (g : GL (Fin m) k)
    (h : GL (Fin n) k) (f : MvPolynomial (Fin m × Fin n) k) :
    cauchyCoeff μ (polynomialAction (g.1 ⊗ₖ h.1) f) =
      TensorProduct.map (weylRep k m μ.1 g) (weylRep k n μ.1 h) (cauchyCoeff μ f) := by
  have h1 : (⟨homogeneousComponent d (polynomialAction (g.1 ⊗ₖ h.1) f), homogeneousComponent_mem d _⟩ :
      homogeneousSubmodule _ k d) = rectangularHomogeneousMatrixRep d (g, h)
        ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩ :=
    Subtype.ext ((homogeneousComponent_polynomialAction _ d f).trans
      (coe_rectangularHomogeneousMatrixRep_apply (g, h) ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩).symm)
  have h2 := (cauchyDecomposition k m n d).symm.toIntertwiningMap.isIntertwining _ _ (g, h)
    ⟨homogeneousComponent d f, homogeneousComponent_mem d f⟩
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h2
  rw [cauchyCoeff_apply, h1, h2, Representation.directSum_apply, cauchyCoeff_apply, ← DirectSum.apply_eq_component,
    DirectSum.lmap_apply, Representation.externalTensor_apply]
  rfl

/-- There is a partition with prescribed rows. -/
private theorem exists_partition_rowLen {l : ℕ → ℕ} (hl : Antitone l) (h : ∑ i : Fin n, l i = d) :
    ∃ μ : d.Partition, μ.parts.card ≤ n ∧ ∀ i < n, (YoungDiagram.ofPartition μ).rowLen i = l i := by
  have hl' : Antitone fun i : Fin n ↦ l i := fun i j hij ↦ hl hij
  let D := YoungDiagram.ofRowLensFin (fun i : Fin n ↦ l i) hl'
  have hD : D.card = d := (YoungDiagram.card_ofRowLensFin _ hl').trans h
  refine ⟨D.toPartition hD, ?_, fun i hi ↦ ?_⟩
  · rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le _ hl'
  · rw [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.rowLen_ofRowLensFin _ hl' ⟨i, hi⟩

/-- Partitions with at most `n` parts are equal if their first `n` rows are. -/
private theorem partition_ext {μ ν : d.Partition} (hμ : μ.parts.card ≤ n) (hν : ν.parts.card ≤ n)
    (h : ∀ i < n, (YoungDiagram.ofPartition μ).rowLen i = (YoungDiagram.ofPartition ν).rowLen i) : μ = ν := by
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  rcases lt_or_ge i n with hi | hi
  · exact h i hi
  · rw [YoungDiagram.rowLen_eq_zero_iff.2 (((YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ).trans hi),
      YoungDiagram.rowLen_eq_zero_iff.2 (((YoungDiagram.colLen_zero_ofPartition ν).trans_le hν).trans hi)]

/-- An eigenvector of the diagonal matrices is a weight vector. -/
private theorem mem_weightSpace_of_forall {κ : d.Partition} {v : WeylMod k n κ} {l : ℕ → ℕ}
    (hv : ∀ b : GL (Fin n) k, b.1.IsDiag → weylRep k n κ b v = (∏ i, b.1 i i ^ l i) • v) :
    v ∈ weightSpace (weylRep k n κ) fun i ↦ (l i : ℤ) := by
  refine (mem_weightSpace_iff _ _ _).2 fun t ↦ (hv _ ?_).trans ?_
  · rw [GeneralLinearGroup.coe_diagonal_apply]
    exact isDiag_diagonal _
  · simp [weightChar_apply, torusCharacter_def]

/-- If the invertible upper triangular matrices act on a nonzero vector of the Weyl module of `κ` through a weakly
decreasing weight `l`, then `l` is the sequence of the rows of `κ`. -/
theorem rowLen_eq_of_semiinvariant {κ : d.Partition} (hκ : κ.parts.card ≤ n) {v : WeylMod k n κ} (hv0 : v ≠ 0)
    {l : ℕ → ℕ} (hl : Antitone l)
    (hv : ∀ b : GL (Fin n) k, b.1.IsUpperTriangular → weylRep k n κ b v = (∏ i, b.1 i i ^ l i) • v) {i : ℕ}
    (hi : i < n) : (YoungDiagram.ofPartition κ).rowLen i = l i := by
  have hw := mem_weightSpace_of_forall fun b hb ↦ hv b fun i j hij ↦ hb hij.ne'
  have hsum := (nonneg_and_sum_eq_of_weightSpace_weylRepOfShape_ne_bot
    ((Submodule.ne_bot_iff _).2 ⟨v, hw, hv0⟩)).2
  rw [YoungDiagram.card_ofPartition] at hsum
  obtain ⟨μ, hμ, hrow⟩ := exists_partition_rowLen (n := n) hl (d := d) (by exact_mod_cast hsum)
  rw [← hrow i hi]
  -- the image of `v ⊗ v` in the forms of degree `d` lies in the summands of `κ` and of `μ`
  let κ' : {μ : d.Partition // μ.parts.card ≤ min n n} := ⟨κ, by rwa [min_self]⟩
  let μ' : {μ : d.Partition // μ.parts.card ≤ min n n} := ⟨μ, by rwa [min_self]⟩
  let P := cauchyDecomposition k n n d (DirectSum.lof k _ (fun μ : {μ : d.Partition // μ.parts.card ≤ min n n} ↦
      WeylMod k n μ.1 ⊗[k] WeylMod k n μ.1) κ' (v ⊗ₜ v))
  have hP0 : P ≠ 0 := cauchyDecomposition_lof_tmul_ne_zero hv0 hv0
  have hPκ : P ∈ cauchySummand k n n d κ' := cauchyDecomposition_lof_mem_cauchySummand κ' _
  have hPμ : P ∈ cauchySummand k n n d μ' := by
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (cauchyHighestMinor_mem_cauchySummand μ')
      ((mem_span_cauchyHighestMinor_iff μ').2 fun g h hg hh ↦ Subtype.ext ?_)
    rw [coe_rectangularHomogeneousMatrixRep_apply, coe_cauchyDecomposition_lof, SetLike.val_smul,
      coe_cauchyDecomposition_lof, ← cauchyIncl_map, TensorProduct.map_tmul, hv g hg, hv h hh,
      TensorProduct.smul_tmul_smul, map_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine (Fintype.prod_equiv (finCongr (min_self n)) _ _ fun a ↦ ?_).symm
    rw [mul_pow, hrow a (a.2.trans_eq (min_self n))]
    rfl
  suffices κ' = μ' by rw [show κ = μ from congrArg Subtype.val this]
  by_contra hne
  exact hP0 ((cauchyProjector_apply_of_mem hPμ).symm.trans (cauchyProjector_apply_eq_zero_of_mem_cauchySummand hne hPκ))

/-- The Weyl module of a partition with at most `n` parts contains a nonzero vector on which the invertible upper
triangular matrices act through the rows of the partition. -/
theorem exists_semiinvariant {κ : d.Partition} (hκ : κ.parts.card ≤ n) :
    ∃ v : WeylMod k n κ, v ≠ 0 ∧ ∀ b : GL (Fin n) k, b.1.IsUpperTriangular →
      weylRep k n κ b v = (∏ i, b.1 i i ^ (YoungDiagram.ofPartition κ).rowLen i) • v := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (weightSpace_weylRepOfShape_weightOfShape_ne_bot
    (k := k) ((YoungDiagram.colLen_zero_ofPartition κ).trans_le hκ))
  refine ⟨v, hv0, fun b hb ↦ (apply_eq_weightChar_diag_smul hv (fun _ _ hij c ↦
    weylRepOfShape_apply_transvectionUnit_eq_self _ hij hv c) ⟨b, UpperTriangularGroup.mem_iff.mpr hb⟩).trans ?_⟩
  simp only [weightChar_apply, torusCharacter_def, Units.coe_prod, weightOfShape_apply, zpow_natCast,
    Units.val_pow_eq_pow_val, UpperTriangularGroup.diag_apply_val]

/-- The first entry of a weight of the Weyl module of `κ` is at most the first row of `κ`. -/
theorem le_rowLen_zero_of_isDiag {κ : d.Partition} {v : WeylMod k n κ} (hv0 : v ≠ 0) {l : ℕ → ℕ} (hn : 0 < n)
    (hv : ∀ b : GL (Fin n) k, b.1.IsDiag → weylRep k n κ b v = (∏ i, b.1 i i ^ l i) • v) :
    l 0 ≤ (YoungDiagram.ofPartition κ).rowLen 0 := by
  have hw := mem_weightSpace_of_forall hv
  have := sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ((Submodule.ne_bot_iff _).2 ⟨v, hw, hv0⟩) 1
  have h1 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < 1) = {⟨0, hn⟩} := by
    ext j
    simp [Fin.ext_iff]
  simp only [h1, Finset.sum_singleton, weightOfShape_apply] at this
  exact_mod_cast this

/-- The Weyl module of a partition with at most `n` parts is irreducible. -/
private theorem isIrreducible_weylRep {κ : d.Partition} (hκ : κ.parts.card ≤ n) :
    Representation.IsIrreducible (V := WeylMod k n κ) (weylRep k n κ) :=
  (isIrreducible_weylRepOfShape_iff _).2 ((YoungDiagram.colLen_zero_ofPartition κ).trans_le hκ)

/-- An invariant subspace of the Weyl module of a partition with at most `n` parts is the whole module if it contains a
nonzero vector. -/
theorem eq_top_of_forall_weylRep_mem {κ : d.Partition} (hκ : κ.parts.card ≤ n) (Q : Submodule k (WeylMod k n κ))
    (hQ : ∀ g, ∀ u ∈ Q, weylRep k n κ g u ∈ Q) {u : WeylMod k n κ} (hu : u ∈ Q) (hu0 : u ≠ 0) : Q = ⊤ := by
  have := isIrreducible_weylRep (k := k) hκ
  let Q' : Subrepresentation (weylRep k n κ) := ⟨Q, fun g _ hu ↦ hQ g _ hu⟩
  rcases eq_bot_or_eq_top Q' with h | h
  · have h : Q = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [h] at hu
    exact absurd ((Submodule.mem_bot k).1 hu) hu0
  · exact congrArg Subrepresentation.toSubmodule h

omit [CharZero k] in
/-- A nonzero tensor has a nonzero contraction with a functional on the second factor. -/
private theorem exists_lTensor_ne_zero {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {t : U ⊗[k] W} (ht : t ≠ 0) : ∃ w : Module.Dual k W, TensorProduct.rid k U (w.lTensor U t) ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k W
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ((TensorProduct.equivFinsuppOfBasisRight b).map_ne_zero_iff.2 ht)
  exact ⟨b.coord i, by rwa [← TensorProduct.equivFinsuppOfBasisRight_apply]⟩

omit [CharZero k] in
/-- A nonzero tensor has a nonzero contraction with a functional on the first factor. -/
private theorem exists_rTensor_ne_zero {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {t : U ⊗[k] W} (ht : t ≠ 0) : ∃ w : Module.Dual k U, TensorProduct.lid k W (w.rTensor W t) ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k U
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ((TensorProduct.equivFinsuppOfBasisLeft b).map_ne_zero_iff.2 ht)
  exact ⟨b.coord i, by rwa [← TensorProduct.equivFinsuppOfBasisLeft_apply]⟩

omit [CharZero k] in
/-- The contraction with a functional on the second factor and a map of the first factor. -/
private theorem rid_lTensor_map {U U' W W' : Type*} [AddCommMonoid U] [Module k U] [AddCommMonoid U']
    [Module k U'] [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] (A : U →ₗ[k] U') (B : W →ₗ[k] W')
    (w : Module.Dual k W') (t : U ⊗[k] W) :
    TensorProduct.rid k U' (w.lTensor U' (TensorProduct.map A B t)) =
      A (TensorProduct.rid k U ((w ∘ₗ B).lTensor U t)) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

omit [CharZero k] in
/-- The contraction with a functional on the first factor and a map of the second factor. -/
private theorem lid_rTensor_map {U U' W W' : Type*} [AddCommMonoid U] [Module k U] [AddCommMonoid U']
    [Module k U'] [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W'] (A : U →ₗ[k] U') (B : W →ₗ[k] W')
    (w : Module.Dual k U') (t : U ⊗[k] W) :
    TensorProduct.lid k W' (w.rTensor W' (TensorProduct.map A B t)) =
      B (TensorProduct.lid k W ((w ∘ₗ A).rTensor W t)) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- A nonzero polynomial has a nonzero component in the summand of some partition. -/
private theorem exists_cauchyCoeff_ne_zero {f : MvPolynomial (Fin m × Fin n) k} (hf : f ≠ 0) :
    ∃ (d : ℕ) (μ : {μ : d.Partition // μ.parts.card ≤ min m n}), cauchyCoeff μ f ≠ 0 := by
  by_contra! h
  refine hf ((sum_homogeneousComponent f).symm.trans (Finset.sum_eq_zero fun d _ ↦ ?_))
  rw [← sum_cauchyIncl_cauchyCoeff]
  exact Finset.sum_eq_zero fun μ _ ↦ by rw [h d μ, map_zero]

/-- Let `γ` be a partition with at most `r` rows and first row at most `M`. There are a weakly decreasing sequence `l`,
with `M - i ≤ l i ≤ M` if the entries are counted from `i = 1`, and a nonzero element of the tensor product of the Weyl
module of `γ` with the ring of polynomials in the entries of a symmetric matrix, on which the invertible upper
triangular matrices act through `l`. -/
theorem exists_tmul_semiinvariant {r : ℕ} (M : ℕ) {γ : d.Partition} (hγ : γ.parts.card ≤ r)
    (hM : (YoungDiagram.ofPartition γ).rowLen 0 ≤ M) :
    ∃ l : ℕ → ℕ, Antitone l ∧ (∀ i, l i ≤ M ∧ M ≤ l i + (i + 1)) ∧
      ∃ X : WeylMod k r γ ⊗[k] MvPolynomial (Sym2 (Fin r)) k, X ≠ 0 ∧
        ∀ h : GL (Fin r) k, h.1.IsUpperTriangular →
          TensorProduct.map (weylRep k r γ h) (symmetricAction h.1).toLinearMap X = (∏ i, h.1 i i ^ l i) • X := by
  obtain ⟨l, hl, hlM, F, hF0, hFl, hFr⟩ := exists_pairRing_semiinvariant k r M
    (fun _ _ h ↦ (YoungDiagram.ofPartition γ).rowLen_anti _ _ h) hM
  refine ⟨l, hl, hlM, ?_⟩
  -- a coefficient `f` of `F` with respect to the second factor
  obtain ⟨w, hw⟩ := exists_lTensor_ne_zero hF0
  set f := TensorProduct.rid k _ (w.lTensor _ F) with hf
  have hfl (g : GL (Fin r) k) (hg : g.1.IsUpperTriangular) :
      polynomialAction (g.1 ⊗ₖ (1 : GL (Fin r) k).1) f =
        (∏ i, g.1 i i ^ (YoungDiagram.ofPartition γ).rowLen i) • f := by
    have h := rid_lTensor_map (polynomialAction (g.1 ⊗ₖ (1 : GL (Fin r) k).1)).toLinearMap LinearMap.id w F
    rw [show TensorProduct.map (polynomialAction (g.1 ⊗ₖ (1 : GL (Fin r) k).1)).toLinearMap LinearMap.id F =
      _ from hFl g.1 hg, map_smul, map_smul] at h
    exact h.symm
  -- a summand in which `f` has a nonzero component `t`: it is the one of `γ`
  obtain ⟨d', κ, hκ⟩ := exists_cauchyCoeff_ne_zero hw
  have hκr : κ.1.parts.card ≤ r := κ.2.trans_eq (min_self r)
  obtain ⟨w₂, hw₂⟩ := exists_lTensor_ne_zero (U := WeylMod k r κ.1) (W := WeylMod k r κ.1) hκ
  have hrow (i : ℕ) (hi : i < r) := rowLen_eq_of_semiinvariant hκr hw₂
    (fun _ _ h ↦ (YoungDiagram.ofPartition γ).rowLen_anti _ _ h) (fun g hg ↦ by
      have h := rid_lTensor_map (weylRep k r κ.1 g) (weylRep k r κ.1 1) w₂ (cauchyCoeff κ f)
      rw [← cauchyCoeff_polynomialAction, hfl g hg, map_one, Module.End.one_eq_id, LinearMap.comp_id, map_smul,
        map_smul, map_smul] at h
      exact h.symm) hi
  obtain rfl : d' = d := by
    rw [← YoungDiagram.sum_fin_rowLen_ofPartition hκr, ← YoungDiagram.sum_fin_rowLen_ofPartition hγ]
    exact Finset.sum_congr rfl fun i _ ↦ hrow i i.2
  obtain rfl : κ.1 = γ := partition_ext hκr hγ hrow
  obtain ⟨w₁, hw₁⟩ := exists_rTensor_ne_zero (U := WeylMod k r κ.1) (W := WeylMod k r κ.1) hκ
  let A : MvPolynomial (Fin r × Fin r) k →ₗ[k] WeylMod k r κ.1 :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ w₁.rTensor _ ∘ₗ cauchyCoeff κ
  have hA (h : GL (Fin r) k) : weylRep k r κ.1 h ∘ₗ A =
      A ∘ₗ (polynomialAction ((1 : Matrix (Fin r) (Fin r) k) ⊗ₖ h.1)).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    have h1 := lid_rTensor_map (weylRep k r κ.1 1) (weylRep k r κ.1 h) w₁ (cauchyCoeff κ p)
    rw [← cauchyCoeff_polynomialAction, map_one, Module.End.one_eq_id, LinearMap.comp_id] at h1
    exact h1.symm
  refine ⟨TensorProduct.map A LinearMap.id F, fun h0 ↦ hw₁ ?_, fun h hh ↦ ?_⟩
  · have h := rid_lTensor_map A LinearMap.id w F
    rw [h0, map_zero, map_zero] at h
    exact h.symm
  · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hA, LinearMap.comp_id]
    have h1 := congrArg (TensorProduct.map A LinearMap.id) (hFr h.1 hh)
    rw [map_smul] at h1
    rw [← h1]
    change _ = TensorProduct.map A LinearMap.id (TensorProduct.map
      (polynomialAction ((1 : Matrix (Fin r) (Fin r) k) ⊗ₖ h.1)).toLinearMap (symmetricAction h.1).toLinearMap F)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- The map from the Weyl module of `μ` to the polynomials in the entries of an `m × n` matrix that a vector `u` of the
Weyl module of `μ` for the other side defines. -/
noncomputable def cauchyMap (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (u : WeylMod k n μ.1) :
    WeylMod k m μ.1 →ₗ[k] MvPolynomial (Fin m × Fin n) k :=
  cauchyIncl μ ∘ₗ (TensorProduct.mk k _ _).flip u

/-- The map from the polynomials in the entries of an `m × n` matrix to the Weyl module of `μ` that a functional `σ` on
the Weyl module of `μ` for the other side defines. -/
noncomputable def cauchyComponent (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (σ : Module.Dual k (WeylMod k n μ.1)) : MvPolynomial (Fin m × Fin n) k →ₗ[k] WeylMod k m μ.1 :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ σ.lTensor _ ∘ₗ cauchyCoeff μ

/-- The definition of `cauchyMap`, evaluated. -/
theorem cauchyMap_apply (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (u : WeylMod k n μ.1)
    (x : WeylMod k m μ.1) : cauchyMap μ u x = cauchyIncl μ (x ⊗ₜ u) := rfl

/-- The definition of `cauchyComponent`, evaluated. -/
theorem cauchyComponent_apply (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (σ : Module.Dual k (WeylMod k n μ.1))
    (f : MvPolynomial (Fin m × Fin n) k) :
    cauchyComponent μ σ f = TensorProduct.rid k _ (σ.lTensor _ (cauchyCoeff μ f)) := rfl

/-- The composite of `cauchyMap μ u` and `cauchyComponent μ σ` is the multiplication by `σ u`. -/
theorem cauchyComponent_cauchyMap (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (σ : Module.Dual k (WeylMod k n μ.1)) (u : WeylMod k n μ.1) (x : WeylMod k m μ.1) :
    cauchyComponent μ σ (cauchyMap μ u x) = σ u • x := by
  rw [cauchyComponent_apply, cauchyMap_apply, cauchyCoeff_cauchyIncl, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The map `cauchyMap μ u` commutes with the action of `GL (Fin m) k`. -/
theorem cauchyMap_weylRep (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (u : WeylMod k n μ.1) (g : GL (Fin m) k)
    (x : WeylMod k m μ.1) :
    cauchyMap μ u (weylRep k m μ.1 g x) =
      polynomialAction (g.1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) k)) (cauchyMap μ u x) := by
  have h := cauchyIncl_map μ g 1 (x ⊗ₜ u)
  rw [TensorProduct.map_tmul, map_one] at h
  exact h

/-- The action of `GL (Fin n) k` on the values of `cauchyMap μ u` is its action on `u`. -/
theorem polynomialAction_cauchyMap (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (u : WeylMod k n μ.1)
    (h : GL (Fin n) k) (x : WeylMod k m μ.1) :
    polynomialAction ((1 : Matrix (Fin m) (Fin m) k) ⊗ₖ h.1) (cauchyMap μ u x) =
      cauchyMap μ (weylRep k n μ.1 h u) x := by
  have h := cauchyIncl_map μ 1 h (x ⊗ₜ u)
  rw [TensorProduct.map_tmul, map_one] at h
  exact h.symm

/-- The map `cauchyComponent μ σ` commutes with the action of `GL (Fin m) k`. -/
theorem cauchyComponent_polynomialAction (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (σ : Module.Dual k (WeylMod k n μ.1)) (g : GL (Fin m) k) (f : MvPolynomial (Fin m × Fin n) k) :
    cauchyComponent μ σ (polynomialAction (g.1 ⊗ₖ (1 : Matrix (Fin n) (Fin n) k)) f) =
      weylRep k m μ.1 g (cauchyComponent μ σ f) := by
  have h := rid_lTensor_map (weylRep k m μ.1 g) (weylRep k n μ.1 1) σ (cauchyCoeff μ f)
  rw [← cauchyCoeff_polynomialAction, map_one, Module.End.one_eq_id, LinearMap.comp_id] at h
  exact h

/-- The expansion of an element of the summand of `μ` with respect to a basis of the second factor. -/
private theorem sum_cauchyMap_basis {ι : Type*} [Fintype ι] (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (b : Module.Basis ι k (WeylMod k n μ.1)) (y : WeylMod k m μ.1 ⊗[k] WeylMod k n μ.1) :
    ∑ t, cauchyMap μ (b t) (TensorProduct.rid k _ ((b.coord t).lTensor _ y)) = cauchyIncl μ y := by
  induction y with
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | tmul x u =>
    conv_rhs => rw [← b.sum_repr u, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, cauchyMap_apply, TensorProduct.tmul_smul, map_smul,
      Module.Basis.coord_apply]

/-- If `f` has a nonzero component in the summand of `μ`, then the Weyl module of `μ` for the side of the columns
contains a nonzero vector which is an eigenvector of all matrices of which `f` is an eigenvector, with the same
eigenvalues. -/
theorem exists_eigenvector_of_cauchyCoeff_ne_zero (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    {f : MvPolynomial (Fin m × Fin n) k} (hf : cauchyCoeff μ f ≠ 0) :
    ∃ v : WeylMod k n μ.1, v ≠ 0 ∧ ∀ (h : GL (Fin n) k) (c : k),
      polynomialAction ((1 : Matrix (Fin m) (Fin m) k) ⊗ₖ h.1) f = c • f → weylRep k n μ.1 h v = c • v := by
  obtain ⟨w, hw⟩ := exists_rTensor_ne_zero (U := WeylMod k m μ.1) (W := WeylMod k n μ.1) hf
  refine ⟨_, hw, fun h c hc ↦ ?_⟩
  have h1 := lid_rTensor_map (weylRep k m μ.1 1) (weylRep k n μ.1 h) w (cauchyCoeff μ f)
  rw [← cauchyCoeff_polynomialAction, map_one, Module.End.one_eq_id, LinearMap.comp_id] at h1
  have h2 := congrArg (cauchyCoeff μ) hc
  rw [map_smul] at h2
  rw [← h1]
  refine (congrArg (fun y ↦ TensorProduct.lid k _ (w.rTensor _ y)) h2).trans ?_
  simp only [map_smul]

omit [CharZero k] in
/-- The values of a linear map from a finite-dimensional space to polynomials have bounded degrees. -/
private theorem exists_totalDegree_le {A σ : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A]
    (f : A →ₗ[k] MvPolynomial σ k) : ∃ D : ℕ, ∀ x, (f x).totalDegree ≤ D := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := A)
  refine ⟨s.sup fun a ↦ (f a).totalDegree, fun x ↦ ?_⟩
  have : (⊤ : Submodule k A) ≤ (restrictTotalDegree σ k (s.sup fun a ↦ (f a).totalDegree)).comap f := by
    rw [← hs, Submodule.span_le]
    exact fun a ha ↦ (mem_restrictTotalDegree ..).2 (Finset.le_sup (f := fun a ↦ (f a).totalDegree) ha)
  exact (mem_restrictTotalDegree ..).1 (this (Submodule.mem_top (x := x)))

/-- Let `N` be a space of linear maps from a finite-dimensional space `A` to the polynomials in the entries of a matrix.
A map belongs to `N` if all its components in the summands of the Cauchy decomposition do. -/
theorem mem_of_forall_cauchyMap_comp_mem {A : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A]
    (N : Submodule k (A →ₗ[k] MvPolynomial (Fin m × Fin n) k)) (f : A →ₗ[k] MvPolynomial (Fin m × Fin n) k)
    (h : ∀ (d : ℕ) (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) (u : WeylMod k n μ.1)
      (σ : Module.Dual k (WeylMod k n μ.1)), cauchyMap μ u ∘ₗ cauchyComponent μ σ ∘ₗ f ∈ N) : f ∈ N := by
  classical
  obtain ⟨D, hD⟩ := exists_totalDegree_le f
  have key : f = ∑ d ∈ Finset.range (D + 1), ∑ μ : {μ : d.Partition // μ.parts.card ≤ min m n},
      ∑ t, cauchyMap μ (Module.finBasis k (WeylMod k n μ.1) t) ∘ₗ
        cauchyComponent μ ((Module.finBasis k (WeylMod k n μ.1)).coord t) ∘ₗ f := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, cauchyComponent_apply, sum_cauchyMap_basis,
      sum_cauchyIncl_cauchyCoeff]
    conv_lhs => rw [← sum_homogeneousComponent (f x)]
    refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.add_le_add_right (hD x) 1)) fun d _ hd ↦
      homogeneousComponent_eq_zero _ _ ?_
    rw [Finset.mem_range] at hd
    omega
  rw [key]
  exact sum_mem fun d _ ↦ sum_mem fun μ _ ↦ sum_mem fun t _ ↦ h d μ _ _

end Weyl

end Functoriality
