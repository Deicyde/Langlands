/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
import Functoriality.Lemmas.SpechtModules
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Symmetric.Specht.FormRadical

/-!
# Specht modules as constituents of representations of symmetric groups

Let `k` be a field of characteristic zero and `μ` a partition of `n`. This file contains the facts about the Specht
module `[μ]` and the Young symmetrizer `c_μ` that the proof of Theorem 24.14 uses. TauCeti has the Specht modules, the
Young symmetrizers and the complete reducibility, and `Functoriality.Lemmas.SpechtModules` shows that `c_μ` does not act
as zero on `[μ]`.

* `spechtRep k μ` is the action of the symmetric group on `[μ]`, as an unbundled representation.
* `spechtModuleHomEquiv σ μ`: for every representation `σ` of the symmetric group, the space of the homomorphisms from
  `[μ]` to `σ` is isomorphic to the image of `c_μ` on `σ`. So `[μ]` embeds into `σ` if `c_μ` does not act as zero
  (`exists_injective_spechtModule`).
* `card_parts_le_and_rowLen_le_of_youngSymmetrizer_ne_zero`: if the restriction of `[μ]` to a smaller symmetric group
  `S_m` contains the Specht module of `τ`, then `τ` has at most as many rows as `μ`, and its first row is at most as
  long. This is the part of the branching rule that is needed. (The full rule says that the diagram of `τ` is contained
  in the diagram of `μ`.)
* `exists_intCast_eq_coeff_youngSymmetrizer`: the coefficients of `c_μ` are integers. So `c_μ` acts on the values of
  additive functors.

The bound for the restriction has a direct proof. The Young symmetrizer of `τ` is a product of the column
antisymmetrizer and the row symmetrizer of a tableau. If a vector of `[μ]` changes its sign under all transpositions of
`a` letters, and `a` is larger than the number of rows of `μ`, then it is zero, because each tabloid of the shape `μ`
has two of these letters in one row. If a vector is fixed by all transpositions of `b` letters, and `b` is larger than
the length of the first row, then it is zero, because each polytabloid has two of these letters in one column.

## References

* Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1, Theorem 24.14 (page 1118).
-/

@[expose] public section

open Module TauCeti YoungDiagram
open TauCeti.YoungTableau

namespace Functoriality

/-- The action of the symmetric group on the Specht module of a partition. -/
noncomputable abbrev spechtRep (k : Type*) [CommRing k] {n : ℕ} (μ : n.Partition) :
    Representation k (Equiv.Perm (Fin n)) (spechtModule (R := k) μ) :=
  (spechtModule (R := k) μ).ρ

variable {k : Type*} [Field k] [CharZero k]

/-! ### Vectors of a Specht module on which transpositions act by a sign -/

section Transpositions

variable {D : YoungDiagram}

/-- The rational Young symmetrizer with coefficients in `k` is the product of the row symmetrizer and the column
antisymmetrizer over `k`. -/
private theorem youngSymmetrizerOver_eq (t : YoungTableau D) :
    youngSymmetrizerOver k t = rowSymmetrizer (R := k) t * columnAntisymmetrizer (R := k) t := by
  rw [youngSymmetrizerOver_def, youngSymmetrizer_def, map_mul]
  congr 1 <;> ext σ <;>
    simp [MonoidAlgebra.coeff_mapAlgHom, apply_ite (Algebra.ofId ℚ k)]

/-- The coefficients of the Young symmetrizer of a partition are integers. -/
theorem exists_intCast_eq_coeff_youngSymmetrizer (k : Type*) [Field k] [CharZero k] {d : ℕ} (μ : d.Partition) :
    ∃ z : Equiv.Perm (Fin d) → ℤ, ∀ σ, (μ.youngSymmetrizer k).coeff σ = z σ := by
  set t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  let e := (finCongr (card_ofPartition μ)).permCongrHom
  have h : youngSymmetrizerOver k t =
      MonoidAlgebra.mapRingHom _ (Int.castRingHom k) (youngSymmetrizer (R := ℤ) t) := by
    rw [youngSymmetrizerOver_eq, youngSymmetrizer_def, map_mul]
    congr 1 <;> ext σ <;> simp [apply_ite (Int.cast : ℤ → k)]
  refine ⟨fun σ ↦ (youngSymmetrizer (R := ℤ) t).coeff (e.symm σ), fun σ ↦ ?_⟩
  rw [Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr, h, MonoidAlgebra.coeff_mapRingHom]
  rfl

/-- Suppose that all transpositions of elements of `A` act on a vector of the Young permutation module of `D` as `-1`,
and that `A` has more elements than `D` has rows. Then the vector is zero: every tabloid is fixed by one of these
transpositions. -/
private theorem eq_zero_of_forall_swap_eq_neg {v : (permutationModule (R := k) (shapePartition D)).V}
    {A : Finset (Fin D.card)} (hA : D.colLen 0 < A.card)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (permutationModule (R := k) (shapePartition D)).ρ (Equiv.swap x y) v = -v) :
    v = 0 := by
  ext T
  obtain ⟨u, rfl⟩ := tabloid_surjective T
  obtain ⟨x, hx, y, hy, hxy, hr⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range (D.colLen 0))
    (by rwa [Finset.card_range]) (f := rowIndex u) fun x _ ↦ by simpa using rowIndex_lt_colLen_zero u x
  have h1 := congrArg (fun w : (permutationModule (R := k) (shapePartition D)).V ↦ w.coeff (tabloid u))
    (h x hx y hy hxy)
  have h2 : (Equiv.swap x y)⁻¹ • tabloid u = tabloid u :=
    smul_tabloid_eq_self_iff.2 (inv_mem (swap_mem_rowSubgroup hr))
  dsimp only at h1
  rw [Representation.coeff_ofMulAction, h2, MonoidAlgebra.coeff_neg, neg_apply] at h1
  exact self_eq_neg.1 h1

/-- Suppose that all transpositions of elements of `B` fix a vector of the Specht module of `μ`, and that `B` has more
elements than the first row of `μ`. Then the vector is zero: every polytabloid changes its sign under one of these
transpositions, so the vector is orthogonal to the polytabloids. -/
private theorem eq_zero_of_forall_swap_eq {n : ℕ} {μ : n.Partition} {v : spechtModule (R := k) μ}
    {B : Finset (Fin (ofPartition μ).card)} (hB : (ofPartition μ).rowLen 0 < B.card)
    (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (spechtSubrepresentation (R := k) (ofPartition μ)).toRepresentation (Equiv.swap x y) v = v) :
    v = 0 := by
  have hrad : v ∈ spechtFormRadical μ := by
    refine mem_spechtFormRadical_iff_polytabloid.2 fun u ↦ ?_
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := Finset.range ((ofPartition μ).rowLen 0)) (by rwa [Finset.card_range]) (f := colIndex u) fun x _ ↦ by
        simpa using (colIndex_lt_rowLen u x).trans_le ((ofPartition μ).rowLen_anti 0 _ (Nat.zero_le _))
    have h1 := congrArg Subtype.val (h x hx y hy hxy)
    have h2 := polytabloid_relabel_of_mem_colSubgroup (R := k) (swap_mem_colSubgroup hc)
    have h3 := tabloidForm_invariant (R := k) (shapePartition (ofPartition μ)) (Equiv.swap x y) v.1 (polytabloid u)
    rw [polytabloid_relabel, Equiv.Perm.sign_swap hxy] at h2
    replace h1 : (permutationModule (R := k) (shapePartition (ofPartition μ))).ρ (Equiv.swap x y) v.1 = v.1 := h1
    rw [h2, h1] at h3
    simpa [neg_eq_self] using h3
  rwa [spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero μ (by exact_mod_cast n.factorial_ne_zero)] at hrad

omit [CharZero k] in
/-- The transposition of two labels in a column of `t` acts as `-1` on the image of the column antisymmetrizer. -/
private theorem swap_columnAntisymmetrizer {X : Type*} [AddCommGroup X] [Module k X]
    (σ : Representation k (Equiv.Perm (Fin D.card)) X) {t : YoungTableau D} {x y : Fin D.card}
    (h : colIndex t x = colIndex t y) (hxy : x ≠ y) (v : X) :
    σ (Equiv.swap x y) (σ.asAlgebraHom (columnAntisymmetrizer t) v) = -σ.asAlgebraHom (columnAntisymmetrizer t) v := by
  have := mul_columnAntisymmetrizer_left (R := k) t ⟨_, swap_mem_colSubgroup h⟩
  rw [← Representation.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul, this, Equiv.Perm.sign_swap hxy]
  simp

omit [CharZero k] in
/-- The transposition of two labels in a row of `t` fixes the image of the row symmetrizer. -/
private theorem swap_rowSymmetrizer {X : Type*} [AddCommGroup X] [Module k X]
    (σ : Representation k (Equiv.Perm (Fin D.card)) X) {t : YoungTableau D} {x y : Fin D.card}
    (h : rowIndex t x = rowIndex t y) (v : X) :
    σ (Equiv.swap x y) (σ.asAlgebraHom (rowSymmetrizer t) v) = σ.asAlgebraHom (rowSymmetrizer t) v := by
  have := mul_rowSymmetrizer_left (R := k) t ⟨_, swap_mem_rowSubgroup h⟩
  rw [← Representation.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul, this]

/-- The statement of `card_parts_le_and_rowLen_le_of_youngSymmetrizer_ne_zero` in terms of the Young diagrams. -/
private theorem colLen_le_and_rowLen_le_of_ne_zero (t : YoungTableau D) {n : ℕ} {μ : n.Partition}
    {ι : Equiv.Perm (Fin D.card) →* Equiv.Perm (Fin (ofPartition μ).card)} {e : Fin D.card ↪ Fin (ofPartition μ).card}
    (hι : ∀ x y, ι (Equiv.swap x y) = Equiv.swap (e x) (e y)) {v : spechtModule (R := k) μ}
    (hv : Representation.asAlgebraHom ((spechtSubrepresentation (R := k) (ofPartition μ)).toRepresentation.comp ι)
      (youngSymmetrizerOver k t) v ≠ 0) :
    D.colLen 0 ≤ (ofPartition μ).colLen 0 ∧ D.rowLen 0 ≤ (ofPartition μ).rowLen 0 := by
  classical
  set σ : Representation k (Equiv.Perm (Fin D.card)) (spechtModule (R := k) μ) :=
    (spechtSubrepresentation (R := k) (ofPartition μ)).toRepresentation.comp ι with hσ
  rw [youngSymmetrizerOver_eq, map_mul, mul_apply_eq_comp] at hv
  constructor
  · -- `b_t v` changes its sign under the transpositions of the labels of the first column of `t`
    by_contra! hlt
    refine hv ?_
    have hw : σ.asAlgebraHom (columnAntisymmetrizer (R := k) t) v = 0 := by
      refine Subtype.ext (eq_zero_of_forall_swap_eq_neg (A := (Finset.univ.filter fun x ↦ colIndex t x = 0).map e)
        (by rwa [Finset.card_map, card_filter_colIndex_eq]) ?_)
      intro x hx y hy hxy
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      have h := swap_columnAntisymmetrizer σ ((Finset.mem_filter.1 hx').2.trans (Finset.mem_filter.1 hy').2.symm)
        (fun h ↦ hxy (congrArg e h)) v
      rw [hσ, MonoidHom.comp_apply, hι] at h
      exact congrArg Subtype.val h
    rw [hw, map_zero]
  · -- `a_t b_t v` is fixed by the transpositions of the labels of the first row of `t`
    by_contra! hlt
    refine hv (eq_zero_of_forall_swap_eq (B := (Finset.univ.filter fun x ↦ rowIndex t x = 0).map e)
      (by rwa [Finset.card_map, card_filter_rowIndex_eq]) ?_)
    intro x hx y hy hxy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    have h := swap_rowSymmetrizer σ ((Finset.mem_filter.1 hx').2.trans (Finset.mem_filter.1 hy').2.symm)
      (σ.asAlgebraHom (columnAntisymmetrizer t) v)
    rwa [hσ, MonoidHom.comp_apply, hι] at h

end Transpositions

section Restriction

variable {m n : ℕ}

/-- **Constituents of the restriction of a Specht module.** Let `ι : S_m → S_n` be the homomorphism that belongs to an
injection `e` of `{0, …, m - 1}` into `{0, …, n - 1}`. If the Young symmetrizer of `τ` is not zero on the restriction of
the Specht module of `μ` along `ι`, then `τ` has at most as many rows as `μ`, and its first row is at most as long. -/
theorem card_parts_le_and_rowLen_le_of_youngSymmetrizer_ne_zero {τ : m.Partition} {μ : n.Partition}
    {ι : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n)} {e : Fin m ↪ Fin n}
    (hι : ∀ x y, ι (Equiv.swap x y) = Equiv.swap (e x) (e y)) {v : spechtModule (R := k) μ}
    (hv : Representation.asAlgebraHom ((spechtRep k μ).comp ι) (τ.youngSymmetrizer k) v ≠ 0) :
    τ.parts.card ≤ μ.parts.card ∧ (ofPartition τ).rowLen 0 ≤ (ofPartition μ).rowLen 0 := by
  rw [Nat.Partition.youngSymmetrizer_def, Representation.asAlgebraHom_domCongr] at hv
  rw [← colLen_zero_ofPartition τ, ← colLen_zero_ofPartition μ]
  refine colLen_le_and_rowLen_le_of_ne_zero (ι := (finCongr (card_ofPartition μ).symm).permCongrHom.toMonoidHom.comp
      (ι.comp (finCongr (card_ofPartition τ)).permCongrHom.toMonoidHom))
    (e := ((finCongr (card_ofPartition τ)).toEmbedding.trans e).trans (finCongr (card_ofPartition μ).symm).toEmbedding)
    _ (fun x y ↦ ?_) hv
  have h {a b : ℕ} (f : Fin a ≃ Fin b) (x y : Fin a) : f.permCongrHom (Equiv.swap x y) = Equiv.swap (f x) (f y) :=
    Equiv.symm_trans_swap_trans x y f
  exact (congrArg (fun g ↦ (finCongr (card_ofPartition μ).symm).permCongrHom (ι g)) (h _ x y)).trans
    ((congrArg _ (hι _ _)).trans (h _ _ _))

end Restriction

/-! ### The multiplicity space of a Specht module -/

section Multiplicity

variable {d : ℕ}

/-- The Young symmetrizer of `μ` does not kill the Specht module of `μ`. This is
`exists_youngSymmetrizer_smul_spechtModule_ne_zero` in terms of representations. -/
theorem exists_asAlgebraHom_youngSymmetrizer_spechtModule_ne_zero (μ : d.Partition) :
    ∃ v : spechtModule (R := k) μ, (spechtRep k μ).asAlgebraHom (μ.youngSymmetrizer k) v ≠ 0 :=
  exists_youngSymmetrizer_smul_spechtModule_ne_zero μ

variable (k) in
/-- A nonzero vector in the image of the Young symmetrizer of `μ` on the Specht module of `μ`. This image is a line. -/
noncomputable def spechtVector (μ : d.Partition) :
    LinearMap.range ((spechtRep k μ).asAlgebraHom (μ.youngSymmetrizer k)) :=
  ⟨_, (exists_asAlgebraHom_youngSymmetrizer_spechtModule_ne_zero μ).choose, rfl⟩

/-- The vector `spechtVector k μ` is not zero. -/
theorem spechtVector_ne_zero (μ : d.Partition) : spechtVector k μ ≠ 0 := fun h ↦
  (exists_asAlgebraHom_youngSymmetrizer_spechtModule_ne_zero μ).choose_spec (congrArg Subtype.val h)

variable (k) in
/-- The left ideal of the group algebra that the Young symmetrizer of `μ` generates is isomorphic to the Specht module
of `μ`. The isomorphism maps the Young symmetrizer to `spechtVector k μ`. -/
noncomputable def spanYoungSymmetrizerEquivSpechtModule (μ : d.Partition) :
    (Representation.ofModule' (k := k) (G := Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).Equiv
        (spechtRep k μ) :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq _ (by rw [finrank_spechtModule, finrank_spechtModule])
    (spechtVector k μ) (spechtVector_ne_zero μ)

variable {X : Type*} [AddCommGroup X] [Module k X] (σ : Representation k (Equiv.Perm (Fin d)) X)

/-- **The multiplicity space of a Specht module.** For a representation `σ` of the symmetric group, the homomorphisms
from the Specht module of `μ` to `σ` form a space that is isomorphic to the image of the Young symmetrizer of `μ` on
`σ`: a homomorphism `f` goes to its value at `spechtVector k μ`. -/
noncomputable def spechtModuleHomEquiv (μ : d.Partition) :
    (spechtRep k μ).IntertwiningMap σ ≃ₗ[k]
      LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer k)) where
  toFun f := Representation.spanSingletonHomEquivRange σ
    (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k) (μ.youngSymmetrizer_mul_self k)
    (f.comp (spanYoungSymmetrizerEquivSpechtModule k μ).toIntertwiningMap)
  map_add' f g := map_add (Representation.spanSingletonHomEquivRange σ _ _) (f.comp _) (g.comp _)
  map_smul' c f := map_smul (Representation.spanSingletonHomEquivRange σ _ _) c (f.comp _)
  invFun x := ((Representation.spanSingletonHomEquivRange σ
    (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k) (μ.youngSymmetrizer_mul_self k)).symm x).comp
      (spanYoungSymmetrizerEquivSpechtModule k μ).symm.toIntertwiningMap
  left_inv f := by
    dsimp only
    rw [LinearEquiv.symm_apply_apply]
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
    exact congrArg f ((spanYoungSymmetrizerEquivSpechtModule k μ).apply_symm_apply x)
  right_inv x := by
    refine Eq.trans (congrArg _ ?_) (LinearEquiv.apply_symm_apply _ x)
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun y ↦ ?_)
    exact congrArg (((Representation.spanSingletonHomEquivRange σ
      (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k) (μ.youngSymmetrizer_mul_self k)).symm x))
        ((spanYoungSymmetrizerEquivSpechtModule k μ).symm_apply_apply y)

/-- The value of `spechtModuleHomEquiv`. In particular, this isomorphism is natural in the representation `σ`. -/
theorem coe_spechtModuleHomEquiv_apply {μ : d.Partition} (f : (spechtRep k μ).IntertwiningMap σ) :
    (spechtModuleHomEquiv σ μ f : X) = f (spechtVector k μ) := by
  have h : spanYoungSymmetrizerEquivSpechtModule k μ (spanSingletonGenerator (μ.youngSymmetrizer k)) =
      spechtVector k μ :=
    Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_generator _ _ _ _
  exact (Representation.coe_spanSingletonHomEquivRange_apply σ _ _ _).trans (congrArg f h)

variable {σ}

/-- If the Young symmetrizer of `μ` is not zero on a representation, then the Specht module of `μ` embeds into this
representation. -/
theorem exists_injective_spechtModule {μ : d.Partition} (h : σ.asAlgebraHom (μ.youngSymmetrizer k) ≠ 0) :
    ∃ f : (spechtRep k μ).IntertwiningMap σ, Function.Injective f := by
  have : Nontrivial (LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer k))) :=
    Submodule.nontrivial_iff_ne_bot.2 fun h' ↦ h (LinearMap.range_eq_bot.1 h')
  obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.range (σ.asAlgebraHom (μ.youngSymmetrizer k)))
  refine ⟨(spechtModuleHomEquiv σ μ).symm x, ((Representation.IsIrreducible.injective_or_eq_zero _).resolve_right
    fun h' ↦ hx ?_)⟩
  rwa [LinearEquiv.symm_apply_eq, map_zero] at h'

end Multiplicity

end Functoriality
