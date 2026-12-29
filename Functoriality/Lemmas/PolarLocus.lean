/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.DualNumberDistance
public import Functoriality.Lemmas.QuadricConeJetsIrreducible

/-!
# The locus of lattices at bounded distance over dual numbers

Let `k` be an infinite field and let `m` be a natural number. The triples `(t, b, c)` of polynomials in `s⁻¹` without
constant term and of degree at most `m` form an affine space of dimension `3 m`. We study the set `polarLocus k m` of
the triples for which `t² + b c` has pole order at most `m` at `s = 0`. For a field of characteristic two and `m ≥ 2`,
this is the closure of the set of the triples for which the lattices `(O')²` and `(1 + ε Z) (O')²` have distance at most
`m`, where `Z` is the matrix with the rows `(t, b)` and `(c, t)`, and `O'` is the ring of dual numbers over the power
series ring.

## Main statements

* `isIrreducible_polarLocus`: the set `polarLocus k m` is irreducible in the Zariski topology.
* `ringKrullDim_quotient_vanishingIdeal_polarLocus`: the ring of polynomial functions on this set has dimension `2 m`.
* `closure_setOf_dualNumberStepLength_le`: for `m ≥ 2`, this set is the closure of the triples with
  `dualNumberStepLength t b c ≤ m`.
* `closure_setOf_edist_oneAddEps_le`: for `m ≥ 2` and a field of characteristic two, it is the closure of the triples
  for which `(O')²` and `(1 + ε Z) (O')²` have distance at most `m` in the graph `dualNumberStepGraph k`.

The last two statements are wrong for `m = 1`: then all triples in the affine space of dimension three have distance at
most one, but `polarLocus k 1` is a surface.

## Proof

The polynomials `T = s ^ m t`, `B = s ^ m b` and `C = s ^ m c` in `s` have degree less than `m`, and `t² + b c` has pole
order at most `m` if and only if `T² + B C` is divisible by `s ^ m`. So `polarLocus k m` is the set of jets of the
quadric cone that is studied in `Functoriality.Lemmas.QuadricConeJetsIrreducible`. In particular, the points for which
`B` and `C` have nonzero constant coefficients are dense. For these points, the pole orders of `b` and `c` are equal to
`m`, and hence `dualNumberStepLength t b c` is equal to `m`. Conversely, the pole order of `t² + b c` is at most the
maximum of `dualNumberStepLength t b c` and two.

These results are used for Theorem 39.14.
-/

@[expose] public section

open Polynomial (ofFn)
open TauCeti Topology
open scoped LaurentSeries

namespace Functoriality

variable {k : Type*} [Field k] {m : ℕ}

/-- The polynomial in `s⁻¹` without constant term and of degree at most `m`, where `s` is the variable of the field of
Laurent series: the coefficient of `s ^ (-(j + 1))` is `v j`. -/
noncomputable def polarSum (v : Fin m → k) : k⸨X⸩ :=
  ∑ j : Fin m, HahnSeries.single (-(j + 1) : ℤ) (v j)

/-- The coefficient of `s ^ (-(j + 1))` in `polarSum v` is `v j`. -/
theorem coeff_polarSum (v : Fin m → k) (j : Fin m) : (polarSum v).coeff (-(j + 1)) = v j := by
  rw [polarSum, HahnSeries.coeff_sum, Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)]
  · exact HahnSeries.coeff_single_same _ _
  · refine HahnSeries.coeff_single_of_ne fun h ↦ hi (Fin.ext ?_)
    omega

/-- The pole order of `polarSum v` is at most `m`. -/
theorem poleOrder_polarSum_le (v : Fin m → k) : poleOrder (polarSum v) ≤ m :=
  poleOrder_le_iff.2 (sum_mem fun j _ ↦ LaurentSeries.single_mem_lattice (by omega) _)

/-- The product of `s ^ m` and `polarSum v` is a polynomial in `s`, with the coefficients of `v` in reversed order. -/
private theorem polarSum_eq [DecidableEq k] (v : Fin m → k) :
    polarSum v = HahnSeries.single (-m : ℤ) 1 * algebraMap (Polynomial k) k⸨X⸩ (ofFn m fun j ↦ v j.rev) := by
  have h (n : ℕ) (a : k) : algebraMap (Polynomial k) k⸨X⸩ (.monomial n a) = HahnSeries.single (n : ℤ) a := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_hahnSeries_apply]
    simp [HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
  rw [polarSum, Polynomial.ofFn_eq_sum_monomial, map_sum, Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h, HahnSeries.single_mul_single, one_mul, Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- The set of triples `(t, b, c)` of polynomials in `s⁻¹` without constant term and of degree at most `m` for which
`t² + b c` has pole order at most `m`. The coefficients of `s ^ (-(j + 1))` in `t`, `b` and `c` are the coordinates
`x (0, j)`, `x (1, j)` and `x (2, j)`. -/
def polarLocus (k : Type*) [Field k] (m : ℕ) : Set (Fin 3 × Fin m → k) :=
  {x | poleOrder (polarSum (fun j ↦ x (0, j)) ^ 2 + polarSum (fun j ↦ x (1, j)) * polarSum (fun j ↦ x (2, j))) ≤ m}

/-- The permutation of the coordinates that reverses the order of the coefficients. -/
private def revCoord (m : ℕ) : Fin 3 × Fin m ≃ Fin 3 × Fin m :=
  (Equiv.refl _).prodCongr Fin.revPerm

/-- In terms of the polynomials `s ^ m t`, `s ^ m b` and `s ^ m c` in `s`, the set `polarLocus k m` is the set of jets
of the quadric cone. -/
private theorem polarLocus_eq_preimage : polarLocus k m = (fun x ↦ x ∘ revCoord m) ⁻¹' coneJets k m := by
  classical
  ext x
  have hs (n : ℤ) : HahnSeries.single n (1 : k) ∈ LaurentSeries.lattice k k n :=
    LaurentSeries.single_mem_lattice le_rfl 1
  have h₁ : HahnSeries.single (m : ℤ) (1 : k) * HahnSeries.single (-m : ℤ) 1 = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one]
  have h₂ : polarSum (fun j ↦ x (0, j)) ^ 2 + polarSum (fun j ↦ x (1, j)) * polarSum (fun j ↦ x (2, j)) =
      HahnSeries.single (-m : ℤ) 1 * HahnSeries.single (-m : ℤ) 1 *
        algebraMap (Polynomial k) k⸨X⸩ (coneForm (x ∘ revCoord m)) := by
    simp only [polarSum_eq, coneForm, map_add, map_mul, map_pow]
    simp only [revCoord, Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Fin.revPerm_apply]
    ring
  change poleOrder _ ≤ m ↔ Polynomial.X ^ m ∣ coneForm (x ∘ revCoord m)
  rw [h₂, poleOrder_le_iff]
  constructor
  · intro h
    refine Polynomial.X_pow_dvd_iff.2 fun d hd ↦ ?_
    have h₃ := LaurentSeries.mul_mem_lattice (LaurentSeries.mul_mem_lattice (hs m) (hs m)) h
    have h₄ (f : k⸨X⸩) : HahnSeries.single (m : ℤ) 1 * HahnSeries.single (m : ℤ) 1 *
        (HahnSeries.single (-m : ℤ) 1 * HahnSeries.single (-m : ℤ) 1 * f) = f := by
      linear_combination (HahnSeries.single (m : ℤ) 1 * HahnSeries.single (-m : ℤ) 1 + 1) * f * h₁
    rw [h₄] at h₃
    have h₅ := LaurentSeries.coeff_eq_zero_of_mem_lattice h₃ (n := d) (by omega)
    rwa [Polynomial.algebraMap_hahnSeries_apply, HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe] at h₅
  · rintro ⟨G, hG⟩
    have h₃ : algebraMap (Polynomial k) k⸨X⸩ (Polynomial.X ^ m) = HahnSeries.single (m : ℤ) 1 := by
      rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_pow, Polynomial.coe_X, HahnSeries.ofPowerSeries_X_pow]
    have h₄ (f : k⸨X⸩) : HahnSeries.single (-m : ℤ) 1 * HahnSeries.single (-m : ℤ) 1 *
        (HahnSeries.single (m : ℤ) 1 * f) = HahnSeries.single (-m : ℤ) 1 * f := by
      linear_combination HahnSeries.single (-m : ℤ) 1 * f * h₁
    rw [hG, map_mul, h₃, h₄]
    exact LaurentSeries.lattice_antitone (by omega)
      (LaurentSeries.mul_mem_lattice (hs (-m)) (LaurentSeries.coe_powerSeries_mem_lattice_zero (G : PowerSeries k)))

/-- The set `polarLocus k m` is closed in the Zariski topology. -/
theorem isClosed_polarLocus : IsClosed[polynomialTopology _ k] (polarLocus k m) := by
  let := polynomialTopology (Fin 3 × Fin m) k
  rw [polarLocus_eq_preimage]
  exact isClosed_coneJets.preimage ((revCoord m).isHomeomorph_polynomialTopology_comp (R := k)).continuous

/-- **Irreducibility.** Over an infinite field, the set `polarLocus k m` is irreducible in the Zariski topology. Used
for Theorem 39.14. -/
theorem isIrreducible_polarLocus [Infinite k] : @IsIrreducible _ (polynomialTopology _ k) (polarLocus k m) := by
  let := polynomialTopology (Fin 3 × Fin m) k
  let e := ((revCoord m).isHomeomorph_polynomialTopology_comp (R := k)).homeomorph
  have h : polarLocus k m = e.symm '' coneJets k m := by
    rw [e.image_symm, polarLocus_eq_preimage]
    rfl
  rw [h]
  exact isIrreducible_coneJets.image _ e.symm.continuous.continuousOn

/-- **Dimension.** Over an infinite field, the ring of the polynomial functions on the set `polarLocus k m` has Krull
dimension `2 m`. If `k` is algebraically closed, then this is the dimension of this set as an algebraic variety. Used
for Theorem 39.14. -/
theorem ringKrullDim_quotient_vanishingIdeal_polarLocus [Infinite k] :
    ringKrullDim (MvPolynomial (Fin 3 × Fin m) k ⧸ MvPolynomial.vanishingIdeal k (polarLocus k m)) = (2 * m : ℕ) := by
  let ψ := MvPolynomial.renameEquiv k (revCoord m)
  have h₁ : MvPolynomial.vanishingIdeal k (coneJets k m) =
      (MvPolynomial.vanishingIdeal k (polarLocus k m)).comap (ψ : _ →+* MvPolynomial (Fin 3 × Fin m) k) := by
    ext p
    have h (x : Fin 3 × Fin m → k) : MvPolynomial.aeval x (ψ p) = MvPolynomial.aeval (x ∘ revCoord m) p :=
      MvPolynomial.aeval_rename _ _ _
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, RingHom.coe_coe, h, polarLocus_eq_preimage]
    refine ⟨fun hp x hx ↦ hp _ hx, fun hp y hy ↦ ?_⟩
    have hy' : (y ∘ (revCoord m).symm) ∘ revCoord m = y := by ext; simp
    rw [← hy'] at hy ⊢
    exact hp _ hy
  have h₂ := Ideal.map_comap_of_surjective _ ψ.surjective (MvPolynomial.vanishingIdeal k (polarLocus k m))
  rw [← ringKrullDim_quotient_vanishingIdeal_coneJets (k := k) (m := m)]
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ ψ.toRingEquiv (h₁ ▸ h₂.symm))).symm

/-- The pole order of `t² + b c` is at most the number `dualNumberStepLength t b c`, except that it can be two if this
number is one. -/
private theorem poleOrder_le_max_dualNumberStepLength (t b c : k⸨X⸩) :
    poleOrder (t ^ 2 + b * c) ≤ max 2 (dualNumberStepLength t b c) := by
  obtain ⟨h, hh⟩ : ∃ h, max (poleOrder b) (poleOrder c) = h := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, max (poleOrder t) h = n := ⟨_, rfl⟩
  have h₁ : poleOrder (t ^ 2 + b * c) ≤ n + n := by
    have ht : t ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
    have hb : b ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
    have hc : c ∈ LaurentSeries.lattice k k (-n) := poleOrder_le_iff.1 (by omega)
    rw [poleOrder_le_iff, Nat.cast_add, neg_add, pow_two]
    exact add_mem (LaurentSeries.mul_mem_lattice ht ht) (LaurentSeries.mul_mem_lattice hb hc)
  simp only [dualNumberStepLength, hh, hn]
  split_ifs <;> omega

/-- **The closure of the triples with bounded step length.** Let `m ≥ 2`. Over an infinite field, the closure of the set
of the triples `(t, b, c)` of polynomials in `s⁻¹` without constant term and of degree at most `m` with
`dualNumberStepLength t b c ≤ m` is the set `polarLocus k m`. Used for Theorem 39.14. -/
theorem closure_setOf_dualNumberStepLength_le [Infinite k] (hm : 2 ≤ m) :
    closure[polynomialTopology _ k] {x : Fin 3 × Fin m → k | dualNumberStepLength (polarSum fun j ↦ x (0, j))
      (polarSum fun j ↦ x (1, j)) (polarSum fun j ↦ x (2, j)) ≤ m} = polarLocus k m := by
  let := polynomialTopology (Fin 3 × Fin m) k
  have : NeZero m := ⟨by omega⟩
  refine (closure_minimal (fun x hx ↦ ?_) isClosed_polarLocus).antisymm ?_
  · exact (poleOrder_le_max_dualNumberStepLength _ _ _).trans (max_le hm hx)
  · -- the points for which `b` and `c` have poles of order `m` are dense
    let e := ((revCoord m).isHomeomorph_polynomialTopology_comp (R := k)).homeomorph
    have h : polarLocus k m = e ⁻¹' coneJets k m := polarLocus_eq_preimage
    rw [h, ← closure_coneJets, e.preimage_closure]
    refine closure_mono ?_
    rintro x ⟨hx, h₁, -⟩
    have hx' : x ∈ polarLocus k m := h ▸ hx
    have hb : poleOrder (polarSum fun j ↦ x (1, j)) = m := by
      refine (poleOrder_polarSum_le _).antisymm ?_
      by_contra! hlt
      have h₃ := poleOrder_le_iff.1 (Nat.le_sub_one_of_lt hlt)
      refine h₁ ((coeff_polarSum (fun j ↦ x (1, j)) (Fin.rev 0)).symm.trans
        (LaurentSeries.coeff_eq_zero_of_mem_lattice h₃ ?_))
      have h₄ : ((0 : Fin m) : ℕ) = 0 := rfl
      rw [Fin.val_rev]
      omega
    have ht := poleOrder_polarSum_le fun j ↦ x (0, j)
    have hc := poleOrder_polarSum_le fun j ↦ x (2, j)
    change dualNumberStepLength _ _ _ ≤ m
    simp only [dualNumberStepLength, hb, max_eq_left hc, max_eq_right ht]
    rw [ite_eq_right (by omega), ite_eq_left trivial]
    exact max_le le_rfl hx'

/-- **The closure of the lattices of the form `(1 + ε Z) (O')²` at distance at most `m`.** Let `m ≥ 2` and let `k` be an
infinite field of characteristic two. Consider the triples `(t, b, c)` of polynomials in `s⁻¹` without constant term and
of degree at most `m` for which the lattices `(O')²` and `(1 + ε Z) (O')²` have distance at most `m` in the graph
`dualNumberStepGraph k`, where `Z` is the matrix with the rows `(t, b)` and `(c, t)`. The closure of the set of these
triples is the set `polarLocus k m`. Used for Theorem 39.14. -/
theorem closure_setOf_edist_oneAddEps_le [Infinite k] [CharP k 2] (hm : 2 ≤ m) :
    closure[polynomialTopology _ k] {x : Fin 3 × Fin m → k | (dualNumberStepGraph k).edist (QuotientGroup.mk 1)
      (QuotientGroup.mk (oneAddEps (polarSum fun j ↦ x (0, j)) (polarSum fun j ↦ x (1, j))
        (polarSum fun j ↦ x (2, j)))) ≤ m} = polarLocus k m := by
  simp only [edist_mk_oneAddEps, Nat.cast_le]
  exact closure_setOf_dualNumberStepLength_le hm

end Functoriality
