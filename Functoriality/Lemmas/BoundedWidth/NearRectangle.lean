/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.BoundedWidth.WeylModules

/-!
# Weyl modules of nearly rectangular partitions

Let `k` be a field of characteristic zero and `V = k ^ (2 * r)` with the split symmetric form. This file proves the
representation theoretic core of the first part of Theorem 24.14, for the group of all isometries of `V`.

* `IsNearRectangle r M μ`: the partition `μ` has at most `r` parts, and `M - i ≤ μᵢ ≤ M` for `1 ≤ i ≤ r`.
* `exists_sum_comp_eq_id_weylRep`: if `μ` has at most `r` parts and first part at most `M`, then the Weyl module `S_μ V`
  is, for the isometries of `V`, a direct summand of a finite direct sum of Weyl modules `S_λ V` of partitions `λ` that
  are nearly rectangles. The statement is in terms of maps: the identity of `S_μ V` is a finite sum of composites
  `S_μ V → S_λ V → S_μ V` of maps that commute with the isometries.

So the theorem is not about irreducible constituents, and it does not need complete reducibility. It implies the
statement about constituents for every group that acts on `V` by isometries, reductive or not, and for every additive
functor `F`: if `F (S_μ V)` is not zero, then `F (S_λ V)` is not zero for one of the partitions `λ`.

## The proof

Let `R` be the ring of polynomials in the entries of a `2 * r` by `r` matrix. By the Cauchy decomposition, `S_μ V` is a
direct summand of `R` for every `μ` with at most `r` parts, and by `harmonicEquiv` a polynomial is a sum of products of
monomials in the Gram quadrics, which are fixed by the isometries, and harmonic polynomials. So it is enough to treat
the composites of the inclusions `S_γ V → R` with the projection to the harmonic polynomials.

* If the first part of `γ` is at most `M`, then `S_γ (k ^ r) ⊗ k[Z]`, where `Z` is a symmetric matrix, contains a vector
  `X` with a highest weight `l` that is nearly a rectangle (`exists_tmul_semiinvariant`). Multiplication of harmonic
  polynomials with quadrics turns `X` into a map `S_γ V → R`, and its values have the weight `l`. So this map factors
  through the summands of the partition `l`. The harmonic coefficients of its values give the composite in question,
  first for one vector of `S_γ (k ^ r)`, and by irreducibility for all.
* If the first part of `γ` is larger than `M`, then the multiples of the harmonic polynomials of the type `γ` have no
  component of the type `μ`, because the weights of `S_μ (k ^ r)` have first entries at most `μ₁ ≤ M`.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Matrix MvPolynomial TauCeti
open TauCeti.AntidiagonalSpecialOrthogonal (formMatrix)
open scoped Kronecker TensorProduct

namespace Functoriality

/-- A partition is nearly a rectangle with `r` rows of length `M` if it has at most `r` parts, and if the parts
`μ₁ ≥ μ₂ ≥ ⋯ ≥ μᵣ`, filled up with zeros, satisfy `M - i ≤ μᵢ ≤ M`. (In the formula below the rows are counted from
zero.) If `M > r`, then all `r` rows are nonempty. -/
def IsNearRectangle (r M : ℕ) {d : ℕ} (μ : d.Partition) : Prop :=
  μ.parts.card ≤ r ∧ ∀ i < r, (YoungDiagram.ofPartition μ).rowLen i ≤ M ∧
    M ≤ (YoungDiagram.ofPartition μ).rowLen i + (i + 1)

section Maps

variable {r : ℕ} {k : Type} [Field k] {A B C : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  [AddCommMonoid C] [Module k C]

/-- The linear maps that commute with the actions of the isometries of the split symmetric form. -/
private def splitMaps (α : GL (Fin (2 * r)) k → Module.End k A) (β : GL (Fin (2 * r)) k → Module.End k B) :
    Submodule k (A →ₗ[k] B) where
  carrier := {f | ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)), ∀ x, f (α g x) = β g (f x)}
  add_mem' hf hf' g hg x := by simp [hf g hg, hf' g hg]
  zero_mem' g hg x := by simp
  smul_mem' c f hf g hg x := by simp [hf g hg]

variable {α : GL (Fin (2 * r)) k → Module.End k A} {β : GL (Fin (2 * r)) k → Module.End k B}
  {γ : GL (Fin (2 * r)) k → Module.End k C} {M : ℕ}

/-- Composites of such maps are such maps. -/
private theorem comp_mem_splitMaps {f : A →ₗ[k] B} {f' : B →ₗ[k] C} (hf' : f' ∈ splitMaps β γ)
    (hf : f ∈ splitMaps α β) : f' ∘ₗ f ∈ splitMaps α γ :=
  fun g hg x ↦ by rw [LinearMap.comp_apply, hf g hg, hf' g hg, LinearMap.comp_apply]

variable [CharZero k]

/-- The span of the composites of two such maps through Weyl modules of partitions that are nearly rectangles. -/
private def nearMaps (M : ℕ) (α : GL (Fin (2 * r)) k → Module.End k A) (β : GL (Fin (2 * r)) k → Module.End k B) :
    Submodule k (A →ₗ[k] B) :=
  Submodule.span k {f | ∃ (d : ℕ) (μ : d.Partition), IsNearRectangle r M μ ∧
    ∃ a ∈ splitMaps (B := WeylMod k (2 * r) μ) α (weylRep k (2 * r) μ),
      ∃ b ∈ splitMaps (A := WeylMod k (2 * r) μ) (weylRep k (2 * r) μ) β, b ∘ₗ a = f}

/-- The space `nearMaps M` is stable under composition with maps in `splitMaps` on the left. -/
private theorem comp_mem_nearMaps {f : A →ₗ[k] B} {f' : B →ₗ[k] C} (hf' : f' ∈ splitMaps β γ)
    (hf : f ∈ nearMaps M α β) : f' ∘ₗ f ∈ nearMaps M α γ := by
  suffices nearMaps M α β ≤ (nearMaps M α γ).comap (LinearMap.llcomp k A B C f') from this hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, μ, hμ, a, ha, b, hb, rfl⟩
  exact Submodule.subset_span ⟨d, μ, hμ, a, ha, f' ∘ₗ b, comp_mem_splitMaps hf' hb, rfl⟩

/-- The space `nearMaps M` is stable under composition with maps in `splitMaps` on the right. -/
private theorem comp_mem_nearMaps_right {f : A →ₗ[k] B} {f' : B →ₗ[k] C} (hf' : f' ∈ nearMaps M β γ)
    (hf : f ∈ splitMaps α β) : f' ∘ₗ f ∈ nearMaps M α γ := by
  suffices nearMaps M β γ ≤ (nearMaps M α γ).comap ((LinearMap.llcomp k A B C).flip f) from this hf'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, μ, hμ, a, ha, b, hb, rfl⟩
  exact Submodule.subset_span ⟨d, μ, hμ, a ∘ₗ f, comp_mem_splitMaps ha hf, b, hb, rfl⟩

end Maps

section Main

variable {r : ℕ} {k : Type} [Field k] [CharZero k] {d : ℕ}

variable (r k) in
omit [CharZero k] in
/-- The action of the invertible matrices on the polynomials in the entries of a `2r × r` matrix, by multiplication on
the side of the rows. -/
private noncomputable def rowAction (g : GL (Fin (2 * r)) k) : Module.End k (MvPolynomial (Fin (2 * r) × Fin r) k) :=
  (polynomialAction (g.1 ⊗ₖ (1 : Matrix (Fin r) (Fin r) k))).toLinearMap

/-- The maps `cauchyMap μ u` commute with the isometries. -/
private theorem cauchyMap_mem_splitMaps (μ : {μ : d.Partition // μ.parts.card ≤ min (2 * r) r}) (u : WeylMod k r μ.1) :
    cauchyMap μ u ∈ splitMaps (A := WeylMod k (2 * r) μ.1) (weylRep k (2 * r) μ.1) (rowAction r k) :=
  fun g _ x ↦ cauchyMap_weylRep μ u g x

/-- The maps `cauchyComponent μ σ` commute with the isometries. -/
private theorem cauchyComponent_mem_splitMaps (μ : {μ : d.Partition // μ.parts.card ≤ min (2 * r) r})
    (σ : Module.Dual k (WeylMod k r μ.1)) :
    cauchyComponent μ σ ∈ splitMaps (B := WeylMod k (2 * r) μ.1) (rowAction r k) (weylRep k (2 * r) μ.1) :=
  fun g _ f ↦ cauchyComponent_polynomialAction μ σ g f

/-- The harmonic coefficients commute with the isometries. -/
private theorem harmonicCoeff_mem_splitMaps (a : Sym2 (Fin r) →₀ ℕ) :
    harmonicCoeff a ∈ splitMaps (rowAction r k) (rowAction r k) :=
  fun g hg f ↦ harmonicCoeff_polynomialAction ((ConstantForm.mem_pointsSubgroup_iff g).1 hg) a f

omit [CharZero k] in
/-- The multiplication by a polynomial in the Gram quadrics commutes with the isometries. -/
private theorem mulLeft_quadricHom_mem_splitMaps (p : MvPolynomial (Sym2 (Fin r)) k) :
    LinearMap.mulLeft k (quadricHom r k p) ∈ splitMaps (rowAction r k) (rowAction r k) := by
  intro g hg f
  change quadricHom r k p * polynomialAction _ f = polynomialAction _ (quadricHom r k p * f)
  rw [map_mul, polynomialAction_quadricHom ((ConstantForm.mem_pointsSubgroup_iff g).1 hg), symmetricAction_one,
    AlgHom.id_apply]

omit [CharZero k] in
/-- The action on the side of the columns commutes with the isometries. -/
private theorem polynomialAction_mem_splitMaps (h : Matrix (Fin r) (Fin r) k) :
    (polynomialAction ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) k) ⊗ₖ h)).toLinearMap ∈
      splitMaps (rowAction r k) (rowAction r k) := by
  intro g _ f
  change polynomialAction _ (polynomialAction _ f) = polynomialAction _ (polynomialAction _ f)
  rw [← polynomialAction_mul_apply, ← polynomialAction_mul_apply, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- The map `x ⊗ (u ⊗ p) ↦ P (I (x ⊗ u)) * p(q)`, where `I` is the inclusion of a summand of the Cauchy decomposition,
`P` is the projection to the harmonic polynomials, and `q` is the matrix of the Gram quadrics. -/
private noncomputable def quadricPairing (γ : {γ : d.Partition // γ.parts.card ≤ min (2 * r) r}) :
    WeylMod k (2 * r) γ.1 ⊗[k] (WeylMod k r γ.1 ⊗[k] MvPolynomial (Sym2 (Fin r)) k) →ₗ[k]
      MvPolynomial (Fin (2 * r) × Fin r) k :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map (harmonicProj r k ∘ₗ cauchyIncl γ) (quadricHom r k).toLinearMap ∘ₗ
    (TensorProduct.assoc k _ _ _).symm.toLinearMap

/-- The map `quadricPairing` on pure tensors. -/
private theorem quadricPairing_tmul (γ : {γ : d.Partition // γ.parts.card ≤ min (2 * r) r})
    (x : WeylMod k (2 * r) γ.1) (u : WeylMod k r γ.1) (p : MvPolynomial (Sym2 (Fin r)) k) :
    quadricPairing γ (x ⊗ₜ (u ⊗ₜ p)) = harmonicProj r k (cauchyMap γ u x) * quadricHom r k p := rfl

/-- The map `quadricPairing` commutes with the actions of the isometries and of `GL (Fin r) k`. -/
private theorem quadricPairing_map (γ : {γ : d.Partition // γ.parts.card ≤ min (2 * r) r}) {g : GL (Fin (2 * r)) k}
    (hg : g.1 * formMatrix k (2 * r) * g.1ᵀ = formMatrix k (2 * r)) (h : GL (Fin r) k) (x : WeylMod k (2 * r) γ.1)
    (t : WeylMod k r γ.1 ⊗[k] MvPolynomial (Sym2 (Fin r)) k) :
    quadricPairing γ (weylRep k (2 * r) γ.1 g x ⊗ₜ
      TensorProduct.map (weylRep k r γ.1 h) (symmetricAction h.1).toLinearMap t) =
        polynomialAction (g.1 ⊗ₖ h.1) (quadricPairing γ (x ⊗ₜ t)) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
  | tmul u p =>
    have h1 := cauchyIncl_map γ g h (x ⊗ₜ u)
    rw [TensorProduct.map_tmul] at h1
    rw [TensorProduct.map_tmul, quadricPairing_tmul, quadricPairing_tmul, map_mul, polynomialAction_quadricHom hg,
      ← harmonicProj_polynomialAction hg, cauchyMap_apply, cauchyMap_apply, h1]
    rfl

/-- For a partition `γ` with first row at most `M`, the maps from its Weyl module to the harmonic polynomials that the
Cauchy decomposition gives are sums of composites through Weyl modules of partitions that are nearly rectangles. -/
private theorem harmonicProj_comp_cauchyMap_mem_nearMaps {M : ℕ}
    (γ : {γ : d.Partition // γ.parts.card ≤ min (2 * r) r}) (hM : (YoungDiagram.ofPartition γ.1).rowLen 0 ≤ M)
    (u : WeylMod k r γ.1) :
    harmonicProj r k ∘ₗ cauchyMap γ u ∈
      nearMaps M (A := WeylMod k (2 * r) γ.1) (weylRep k (2 * r) γ.1) (rowAction r k) := by
  classical
  have hγ : γ.1.parts.card ≤ r := γ.2.trans (min_le_right _ _)
  obtain ⟨l, hl, hlM, X, hX0, hX⟩ := exists_tmul_semiinvariant (k := k) M hγ hM
  let Φ : WeylMod k (2 * r) γ.1 →ₗ[k] MvPolynomial (Fin (2 * r) × Fin r) k :=
    quadricPairing γ ∘ₗ (TensorProduct.mk k _ _).flip X
  have hΦ : Φ ∈ splitMaps (A := WeylMod k (2 * r) γ.1) (weylRep k (2 * r) γ.1) (rowAction r k) := by
    intro g hg x
    have h := quadricPairing_map γ ((ConstantForm.mem_pointsSubgroup_iff g).1 hg) 1 x X
    rw [map_one, Units.val_one, symmetricAction_one] at h
    have hX1 : TensorProduct.map (1 : Module.End k (WeylMod k r γ.1))
        (AlgHom.id k (MvPolynomial (Sym2 (Fin r)) k)).toLinearMap X = X := by
      rw [AlgHom.toLinearMap_id, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
    exact (congrArg (fun t ↦ quadricPairing γ (weylRep k (2 * r) γ.1 g x ⊗ₜ t)) hX1).symm.trans h
  have hΦl (h : GL (Fin r) k) (hh : h.1.IsUpperTriangular) (x : WeylMod k (2 * r) γ.1) :
      polynomialAction ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) k) ⊗ₖ h.1) (Φ x) = (∏ i, h.1 i i ^ l i) • Φ x := by
    have h1 := quadricPairing_map γ (g := 1) (by simp) h x X
    rw [map_one, hX h hh, TensorProduct.tmul_smul, map_smul] at h1
    exact h1.symm
  -- the values of `Φ` are eigenvectors with the weight `l`, so they have components only in one summand
  have hΦ' : Φ ∈ nearMaps M (A := WeylMod k (2 * r) γ.1) (weylRep k (2 * r) γ.1) (rowAction r k) := by
    refine mem_of_forall_cauchyMap_comp_mem (A := WeylMod k (2 * r) γ.1) _ Φ fun d' μ v σ ↦ ?_
    by_cases h0 : ∀ x, cauchyCoeff μ (Φ x) = 0
    · convert zero_mem (nearMaps M (A := WeylMod k (2 * r) γ.1) (weylRep k (2 * r) γ.1) (rowAction r k))
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cauchyComponent_apply, h0 x]
      simp
    · push Not at h0
      obtain ⟨x, hx⟩ := h0
      obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_cauchyCoeff_ne_zero μ hx
      have hμ : μ.1.parts.card ≤ r := μ.2.trans (min_le_right _ _)
      refine Submodule.subset_span ⟨d', μ.1, ⟨hμ, fun i hi ↦ ?_⟩, cauchyComponent μ σ ∘ₗ Φ,
        comp_mem_splitMaps (B := MvPolynomial _ k) (cauchyComponent_mem_splitMaps μ σ) hΦ, cauchyMap μ v,
        cauchyMap_mem_splitMaps μ v, rfl⟩
      rw [rowLen_eq_of_semiinvariant hμ hw0 hl (fun h hh ↦ hw h _ (hΦl h hh x)) hi]
      exact hlM i
  -- the coefficients of `X` with respect to the monomials in the quadrics
  obtain ⟨b, hb⟩ := TensorProduct.eq_repr_basis_right (MvPolynomial.basisMonomials (Sym2 (Fin r)) k) X
  obtain ⟨a, ha⟩ : ∃ a, b a ≠ 0 := by
    by_contra! h
    refine hX0 ?_
    rw [← hb, show b = 0 from Finsupp.ext h, Finsupp.sum_zero_index]
  have hcoeff : harmonicProj r k ∘ₗ cauchyMap γ (b a) = harmonicCoeff a ∘ₗ Φ := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := harmonicCoeff_sum b.support (h := fun a ↦ harmonicProj r k (cauchyMap γ (b a) x))
      (fun a _ ↦ harmonicProj_mem _) (Finsupp.mem_support_iff.2 ha)
    refine h1.symm.trans (congrArg (harmonicCoeff a) ?_)
    change _ = quadricPairing γ (x ⊗ₜ X)
    rw [← hb, Finsupp.sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [quadricPairing_tmul, coe_basisMonomials]
    exact mul_comm _ _
  have hQ := eq_top_of_forall_weylRep_mem (k := k) hγ
    ((nearMaps M (A := WeylMod k (2 * r) γ.1) (weylRep k (2 * r) γ.1) (rowAction r k)).comap
      (LinearMap.llcomp k _ _ _ (harmonicProj r k ∘ₗ cauchyIncl γ) ∘ₗ (TensorProduct.mk k _ _).flip))
    (fun g v hv ↦ ?_) (u := b a) ?_ ha
  · exact (hQ ▸ Submodule.mem_top : u ∈ _)
  · have h1 : harmonicProj r k ∘ₗ cauchyMap γ (weylRep k r γ.1 g v) =
        (polynomialAction ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) k) ⊗ₖ g.1)).toLinearMap ∘ₗ
          harmonicProj r k ∘ₗ cauchyMap γ v := by
      refine LinearMap.ext fun x ↦ ?_
      have h2 := harmonicProj_polynomialAction (g := (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) k))
        (by simp) g.1 (cauchyMap γ v x)
      rw [polynomialAction_cauchyMap] at h2
      exact h2
    refine Submodule.mem_comap.2 (?_ : harmonicProj r k ∘ₗ cauchyMap γ (weylRep k r γ.1 g v) ∈ _)
    rw [h1]
    exact comp_mem_nearMaps (polynomialAction_mem_splitMaps g.1) hv
  · refine Submodule.mem_comap.2 (?_ : harmonicProj r k ∘ₗ cauchyMap γ (b a) ∈ _)
    rw [hcoeff]
    exact comp_mem_nearMaps (harmonicCoeff_mem_splitMaps a) hΦ'

omit [CharZero k] in
/-- The monomials in the entries of a symmetric matrix are eigenvectors of the diagonal matrices. -/
private theorem exists_symmetricAction_monomial (a : Sym2 (Fin r) →₀ ℕ) :
    ∃ w : ℕ → ℕ, ∀ h : Matrix (Fin r) (Fin r) k, h.IsDiag →
      symmetricAction h (monomial a 1) = (∏ i : Fin r, h i i ^ w i) • monomial a (1 : k) := by
  let S : Submonoid (MvPolynomial (Sym2 (Fin r)) k) :=
    { carrier := {p | ∃ w : ℕ → ℕ, ∀ h : Matrix (Fin r) (Fin r) k, h.IsDiag →
        symmetricAction h p = (∏ i : Fin r, h i i ^ w i) • p}
      one_mem' := ⟨0, fun h _ ↦ by simp⟩
      mul_mem' := by
        rintro p q ⟨w, hw⟩ ⟨w', hw'⟩
        refine ⟨w + w', fun h hh ↦ ?_⟩
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [map_mul, hw h hh, hw' h hh, smul_mul_smul_comm] }
  suffices monomial a (1 : k) ∈ S from this
  rw [monomial_eq, C_1, one_mul]
  refine Submonoid.prod_mem S fun s _ ↦ pow_mem ?_ _
  induction s with | _ i j =>
  refine ⟨fun l ↦ (if l = i then 1 else 0) + if l = j then 1 else 0, fun h hh ↦ ?_⟩
  have h1 : symmetricAction h (X s(i, j)) = (hᵀ.map C * symmetricX r k * h.map C : Matrix (Fin r) (Fin r) _) i j :=
    congrArg (fun M ↦ M i j) (symmetricX_map_symmetricAction h)
  obtain ⟨t, rfl⟩ : ∃ t, diagonal t = h := ⟨h.diag, hh.diagonal_diag⟩
  rw [h1, diagonal_transpose, diagonal_map C.map_zero, mul_diagonal, diagonal_mul]
  simp only [symmetricX, of_apply, diagonal_apply_eq, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Fin.val_inj, Finset.prod_ite_eq', Finset.mem_univ, ite_true, smul_eq_C_mul, C_mul]
  ring

/-- Products of harmonic polynomials in the summand of `γ` with polynomials in the quadrics have no component in the
summand of a partition `μ` whose first row is shorter than the one of `γ`. -/
private theorem cauchyComponent_mul_harmonicProj_eq_zero {d' : ℕ}
    (γ : {γ : d.Partition // γ.parts.card ≤ min (2 * r) r}) (μ : {μ : d'.Partition // μ.parts.card ≤ min (2 * r) r})
    (h : (YoungDiagram.ofPartition μ.1).rowLen 0 < (YoungDiagram.ofPartition γ.1).rowLen 0)
    (σ : Module.Dual k (WeylMod k r μ.1)) (p : MvPolynomial (Sym2 (Fin r)) k) (u : WeylMod k r γ.1)
    (x : WeylMod k (2 * r) γ.1) :
    cauchyComponent μ σ (quadricHom r k p * harmonicProj r k (cauchyMap γ u x)) = 0 := by
  have hγ : γ.1.parts.card ≤ r := γ.2.trans (min_le_right _ _)
  suffices ∀ u x p, cauchyCoeff μ (quadricPairing γ (x ⊗ₜ (u ⊗ₜ p))) = 0 by
    have h1 := this u x p
    rw [quadricPairing_tmul, mul_comm (harmonicProj r k _)] at h1
    rw [cauchyComponent_apply, h1, map_zero, map_zero]
  let Q : Submodule k (WeylMod k r γ.1) :=
    { carrier := {u | ∀ x p, cauchyCoeff μ (quadricPairing γ (x ⊗ₜ (u ⊗ₜ p))) = 0}
      add_mem' := fun hu hu' x p ↦ by
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, hu, hu', add_zero]
      zero_mem' := fun x p ↦ by rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
      smul_mem' := fun c u hu x p ↦ by
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, hu, smul_zero] }
  obtain ⟨u₀, hu₀, hw⟩ := exists_semiinvariant (k := k) hγ
  have hQ := eq_top_of_forall_weylRep_mem hγ Q (fun h u hu x p ↦ ?_) (u := u₀) ?_ hu₀
  · exact fun u ↦ (hQ ▸ Submodule.mem_top : u ∈ Q)
  · -- the condition is stable under the action of `GL (Fin r) k`
    have h1 := quadricPairing_map γ (g := 1) (by simp) h x (u ⊗ₜ symmetricAction (h⁻¹).1 p)
    have h2 : symmetricAction h.1 (symmetricAction (h⁻¹).1 p) = p := by
      rw [← AlgHom.comp_apply, ← symmetricAction_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        symmetricAction_one, AlgHom.id_apply]
    rw [map_one, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, h2] at h1
    refine (congrArg (cauchyCoeff μ) h1).trans ?_
    rw [cauchyCoeff_polynomialAction, hu, map_zero]
  · -- it holds for a highest weight vector, because the weights in the summand of `μ` begin with smaller numbers
    intro x p
    have hr : 0 < r := (YoungDiagram.rowLen_ofPartition_pos_iff.1 (Nat.zero_lt_of_lt h)).trans_le hγ
    have hmon (a : Sym2 (Fin r) →₀ ℕ) : cauchyCoeff μ (quadricPairing γ (x ⊗ₜ (u₀ ⊗ₜ monomial a (1 : k)))) = 0 := by
      by_contra h0
      obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_cauchyCoeff_ne_zero μ h0
      obtain ⟨w, hwa⟩ := exists_symmetricAction_monomial (k := k) a
      have h1 := le_rowLen_zero_of_isDiag hv0 (l := fun i ↦ (YoungDiagram.ofPartition γ.1).rowLen i + w i) hr
        fun b hb ↦ hv b _ ?_
      · omega
      · have h2 := quadricPairing_map γ (g := 1) (by simp) b x (u₀ ⊗ₜ monomial a (1 : k))
        rw [map_one, TensorProduct.map_tmul, hw b fun i j hij ↦ hb hij.ne', AlgHom.toLinearMap_apply, hwa b.1 hb,
          TensorProduct.smul_tmul_smul, TensorProduct.tmul_smul, map_smul, ← Finset.prod_mul_distrib] at h2
        simp only [pow_add]
        exact h2.symm
    have h3 : cauchyCoeff μ ∘ₗ quadricPairing γ ∘ₗ TensorProduct.mk k _ _ x ∘ₗ TensorProduct.mk k _ _ u₀ = 0 :=
      (basisMonomials _ k).ext fun a ↦ by simpa using hmon a
    exact LinearMap.congr_fun h3 p

/-- The values of a linear map from a finite-dimensional space to the polynomials in the entries of a `2r × r` matrix
are sums of products of the Gram quadrics with the harmonic coefficients, for finitely many products that do not depend
on the argument. -/
private theorem exists_sum_harmonicCoeff_comp {A : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A]
    (f : A →ₗ[k] MvPolynomial (Fin (2 * r) × Fin r) k) :
    ∃ s : Finset (Sym2 (Fin r) →₀ ℕ),
      ∑ a ∈ s, LinearMap.mulLeft k (quadricHom r k (monomial a 1)) ∘ₗ harmonicCoeff a ∘ₗ f = f := by
  classical
  let b := Module.finBasis k A
  choose s hs using fun i ↦ exists_forall_sum_harmonicCoeff (f (b i))
  refine ⟨Finset.univ.biUnion s, b.ext fun i ↦ ?_⟩
  rw [LinearMap.sum_apply]
  exact hs i _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))

/-- The identity of the Weyl module of a partition `μ` with at most `r` rows and first row at most `M` is a sum of
composites through Weyl modules of partitions that are nearly rectangles. -/
private theorem id_mem_nearMaps {M : ℕ} (μ : {μ : d.Partition // μ.parts.card ≤ min (2 * r) r})
    (hM : (YoungDiagram.ofPartition μ.1).rowLen 0 ≤ M) :
    LinearMap.id ∈ nearMaps M (A := WeylMod k (2 * r) μ.1) (B := WeylMod k (2 * r) μ.1) (weylRep k (2 * r) μ.1)
      (weylRep k (2 * r) μ.1) := by
  have hμ : μ.1.parts.card ≤ r := μ.2.trans (min_le_right _ _)
  obtain ⟨u₀, hu₀, -⟩ := exists_semiinvariant (k := k) hμ
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Module.Dual k (WeylMod k r μ.1), σ₀ u₀ = 1 :=
    Module.Projective.exists_dual_eq_one k hu₀
  -- the identity is a composite through the ring of polynomials
  have hid : cauchyComponent μ σ₀ ∘ₗ cauchyMap μ u₀ = LinearMap.id :=
    LinearMap.ext fun x ↦ by rw [LinearMap.comp_apply, cauchyComponent_cauchyMap, hσ₀, one_smul, LinearMap.id_apply]
  obtain ⟨s, hs⟩ := exists_sum_harmonicCoeff_comp (A := WeylMod k (2 * r) μ.1) (cauchyMap μ u₀)
  have hsum : LinearMap.id = ∑ a ∈ s, cauchyComponent μ σ₀ ∘ₗ
      LinearMap.mulLeft k (quadricHom r k (monomial a 1)) ∘ₗ harmonicCoeff a ∘ₗ cauchyMap μ u₀ := by
    conv_lhs => rw [← hid, ← hs]
    exact LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [hsum]
  refine sum_mem fun a _ ↦ ?_
  -- expand the harmonic coefficients with respect to the Cauchy decomposition
  have key : harmonicCoeff a ∘ₗ cauchyMap μ u₀ ∈
      (nearMaps M (A := WeylMod k (2 * r) μ.1) (B := WeylMod k (2 * r) μ.1) (weylRep k (2 * r) μ.1)
        (weylRep k (2 * r) μ.1)).comap (LinearMap.llcomp k _ _ _
          (cauchyComponent μ σ₀ ∘ₗ LinearMap.mulLeft k (quadricHom r k (monomial a 1)) ∘ₗ harmonicProj r k)) := by
    refine mem_of_forall_cauchyMap_comp_mem (A := WeylMod k (2 * r) μ.1) _ _ fun d' γ u σ ↦ Submodule.mem_comap.2 ?_
    change ((cauchyComponent μ σ₀ ∘ₗ LinearMap.mulLeft k (quadricHom r k (monomial a 1))) ∘ₗ
      (harmonicProj r k ∘ₗ cauchyMap γ u)) ∘ₗ (cauchyComponent γ σ ∘ₗ harmonicCoeff a ∘ₗ cauchyMap μ u₀) ∈ _
    rcases le_or_gt ((YoungDiagram.ofPartition γ.1).rowLen 0) M with hγ | hγ
    · refine comp_mem_nearMaps_right (B := WeylMod k (2 * r) γ.1) (β := weylRep k (2 * r) γ.1)
        (comp_mem_nearMaps (comp_mem_splitMaps (cauchyComponent_mem_splitMaps μ σ₀)
          (mulLeft_quadricHom_mem_splitMaps _)) (harmonicProj_comp_cauchyMap_mem_nearMaps γ hγ u)) ?_
      exact comp_mem_splitMaps (cauchyComponent_mem_splitMaps γ σ)
        (comp_mem_splitMaps (harmonicCoeff_mem_splitMaps a) (cauchyMap_mem_splitMaps μ u₀))
    · have h0 : (cauchyComponent μ σ₀ ∘ₗ LinearMap.mulLeft k (quadricHom r k (monomial a 1))) ∘ₗ
          (harmonicProj r k ∘ₗ cauchyMap γ u) = 0 :=
        LinearMap.ext fun x ↦ cauchyComponent_mul_harmonicProj_eq_zero γ μ (hM.trans_lt hγ) σ₀ _ u x
      rw [h0, LinearMap.zero_comp]
      exact zero_mem _
  have hproj : harmonicProj r k ∘ₗ harmonicCoeff a = harmonicCoeff (k := k) a :=
    LinearMap.ext fun f ↦ harmonicProj_eq_self (harmonicCoeff_mem a f)
  rw [← hproj]
  exact key

variable (k) in
/-- **Factorization through nearly rectangular partitions.** Let `μ` be a partition with at most `r` rows and first row
at most `M`. As a representation of the group of the matrices of size `2r` that preserve the split symmetric form, the
Weyl module of `μ` is a direct summand of a finite direct sum of Weyl modules of partitions `ν i` that are nearly
rectangles with `r` rows of length `M`: its identity is a sum `∑ i, b i ∘ a i` of composites of maps `a i` to and `b i`
from the Weyl modules of the `ν i` that commute with the group. The sizes `e i` of the `ν i` can be different. -/
theorem exists_sum_comp_eq_id_weylRep {M : ℕ} {μ : d.Partition} (hμ : μ.parts.card ≤ r)
    (hM : (YoungDiagram.ofPartition μ).rowLen 0 ≤ M) :
    ∃ (N : ℕ) (e : Fin N → ℕ) (ν : ∀ i, (e i).Partition)
      (a : ∀ i, WeylMod k (2 * r) μ →ₗ[k] WeylMod k (2 * r) (ν i))
      (b : ∀ i, WeylMod k (2 * r) (ν i) →ₗ[k] WeylMod k (2 * r) μ),
      (∀ i, IsNearRectangle r M (ν i)) ∧
      (∀ i, ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)), ∀ x,
        a i (weylRep k (2 * r) μ g x) = weylRep k (2 * r) (ν i) g (a i x)) ∧
      (∀ i, ∀ g ∈ ConstantForm.pointsSubgroup (formMatrix k (2 * r)), ∀ x,
        b i (weylRep k (2 * r) (ν i) g x) = weylRep k (2 * r) μ g (b i x)) ∧
      ∑ i, b i ∘ₗ a i = LinearMap.id := by
  have hμ' : μ.parts.card ≤ min (2 * r) r := le_min (by omega) hμ
  obtain ⟨N, c, f, hf⟩ := Submodule.mem_span_set'.1 (id_mem_nearMaps (k := k) ⟨μ, hμ'⟩ hM)
  choose e ν hν a ha b hb hab using fun i ↦ (f i).2
  refine ⟨N, e, ν, a, fun i ↦ c i • b i, hν, ha, fun i g hg x ↦ ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hb i g hg, map_smul]
  · rw [← hf]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_comp, hab]

end Main

end Functoriality
