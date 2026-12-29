/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Squares
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The alternating form of a regular nilpotent element of type D

Let `V` be free with a basis `p₀, …, pₙ₊₁, q₀, …, qₙ₊₁` and dual basis `pᵢ*, qᵢ*`. The bivector
`∑_{i ≤ n} pᵢ* ∧ qᵢ₊₁* + pₙ* ∧ pₙ₊₁*` has one term for each simple root of type `D_{n+2}`: if `V`
carries the symmetric form in which `pᵢ` and `qᵢ` are dual to each other, then the corresponding
alternating form is `(x, y) ↦ ⟨e x, y⟩` for a regular nilpotent `e` in the orthogonal Lie algebra.
This file computes its radical, its rank and two isotropic subspaces, over every commutative ring
as far as possible.

* The radical is spanned by `q₀` and `pₙ₊₁ - qₙ₊₁` (`ker_regularSkewForm`), and the rank is
  `2 (n + 1)` over every field (`finrank_range_regularSkewForm`). For `n = 5` this is a form of
  rank `12` on a space of dimension `14` (`regularSkewForm_fourteen`).
* The form is a perfect pairing on every complement of the radical
  (`isPerfPair_restrict_regularSkewForm`), over every commutative ring.
* The span of `p₀, …, pₙ` and the span of `q₁, …, qₙ, pₙ₊₁ + qₙ₊₁` are isotropic. If `2` is
  invertible, then their sum is a complement of the radical (`isCompl_ker_regularSkewForm`), and
  the form pairs them perfectly (`isPerfPair_firstIsotropic_secondIsotropic`). In characteristic
  two this fails, because then `pₙ₊₁ + qₙ₊₁` lies in the radical.

The proofs evaluate the form on basis vectors. The case `n = 5` is used for Theorem 33.10, with
`2` invertible. The case `n = 3`, of type `D₅`, is the form in Theorems 32.8 and 32.9.
-/

@[expose] public section

open Module exteriorPower Submodule

namespace Functoriality

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-- The alternating form `∑_{i ≤ n} pᵢ* ∧ qᵢ₊₁* + pₙ* ∧ pₙ₊₁*` on a free module with basis
`p₀, …, pₙ₊₁, q₀, …, qₙ₊₁`, where `pᵢ = b (.inl i)` and `qᵢ = b (.inr i)`. Here `f ∧ g` stands for
the form `(x, y) ↦ f x * g y - g x * f y`. -/
noncomputable def regularSkewForm (b : Basis (Fin (n + 2) ⊕ Fin (n + 2)) R V) :
    LinearMap.BilinForm R V :=
  TauCeti.BilinForm.ofExteriorSquareDual <| pairingDual R V 2 <|
    ∑ i : Fin (n + 1), ιMulti R 2 ![b.coord (.inl i.castSucc), b.coord (.inr i.succ)] +
      ιMulti R 2 ![b.coord (.inl (Fin.last n).castSucc), b.coord (.inl (Fin.last (n + 1)))]

variable (b : Basis (Fin (n + 2) ⊕ Fin (n + 2)) R V)

/-- The values of `regularSkewForm` in coordinates. -/
theorem regularSkewForm_apply (x y : V) :
    regularSkewForm b x y =
      ∑ i : Fin (n + 1), (b.repr x (.inl i.castSucc) * b.repr y (.inr i.succ) -
        b.repr y (.inl i.castSucc) * b.repr x (.inr i.succ)) +
      (b.repr x (.inl (Fin.last n).castSucc) * b.repr y (.inl (Fin.last (n + 1))) -
        b.repr y (.inl (Fin.last n).castSucc) * b.repr x (.inl (Fin.last (n + 1)))) := by
  simp [regularSkewForm, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, mul_comm]

/-- The form `regularSkewForm` is alternating. -/
theorem isAlt_regularSkewForm : (regularSkewForm b).IsAlt :=
  TauCeti.BilinForm.isAlt_ofExteriorSquareDual _

/-! ### Values on basis vectors -/

/-- The value of the form at `(x, q₀)`. -/
private theorem apply_inr_zero (x : V) : regularSkewForm b x (b (.inr 0)) = 0 := by
  simp [regularSkewForm_apply]

/-- The value of the form at `(x, qᵢ₊₁)`. -/
private theorem apply_inr_succ (x : V) (i : Fin (n + 1)) :
    regularSkewForm b x (b (.inr i.succ)) = b.repr x (.inl i.castSucc) := by
  simp [regularSkewForm_apply, Finsupp.single_apply]

/-- The value of the form at `(x, pₙ₊₁)`. -/
private theorem apply_inl_last (x : V) :
    regularSkewForm b x (b (.inl (Fin.last (n + 1)))) = b.repr x (.inl (Fin.last n).castSucc) := by
  simp [regularSkewForm_apply]

/-- The value of the form at `(x, qₙ₊₁)`. -/
private theorem apply_inr_last (x : V) :
    regularSkewForm b x (b (.inr (Fin.last (n + 1)))) = b.repr x (.inl (Fin.last n).castSucc) := by
  rw [← Fin.succ_last, apply_inr_succ]

/-- The value of the form at `(x, pₙ)`. -/
private theorem apply_inl_castSucc_last (x : V) :
    regularSkewForm b x (b (.inl (Fin.last n).castSucc)) =
      -(b.repr x (.inr (Fin.last (n + 1))) + b.repr x (.inl (Fin.last (n + 1)))) := by
  simp [regularSkewForm_apply, Finsupp.single_apply]
  ring

/-- The value of the form at `(x, pᵢ)` for `i < n`. -/
private theorem apply_inl_castSucc (x : V) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    regularSkewForm b x (b (.inl i.castSucc)) = -b.repr x (.inr i.succ) := by
  simp [regularSkewForm_apply, Finsupp.single_apply, hi]

/-! ### Radical and rank -/

/-- The radical of `regularSkewForm` is spanned by `q₀` and `pₙ₊₁ - qₙ₊₁`, over every commutative
ring. Used for Theorem 33.10. -/
theorem ker_regularSkewForm :
    LinearMap.ker (regularSkewForm b) =
      span R {b (.inr 0), b (.inl (Fin.last (n + 1))) - b (.inr (Fin.last (n + 1)))} := by
  refine le_antisymm (fun x hx ↦ ?_) (span_le.2 ?_)
  · -- Pairing `x` with the basis vectors kills all coordinates but three, and relates two of these.
    have h (y : V) : regularSkewForm b x y = 0 := by
      rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]
    have hp (i : Fin (n + 1)) : b.repr x (.inl i.castSucc) = 0 := by rw [← apply_inr_succ, h]
    have hq (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : b.repr x (.inr i.succ) = 0 := by
      rw [← neg_eq_zero, ← apply_inl_castSucc b x hi, h]
    have hl : b.repr x (.inr (Fin.last (n + 1))) = -b.repr x (.inl (Fin.last (n + 1))) := by
      rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero, ← apply_inl_castSucc_last, h]
    refine mem_span_pair.2 ⟨b.repr x (.inr 0), b.repr x (.inl (Fin.last (n + 1))), b.ext_elem ?_⟩
    rintro (j | j)
    · induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [hp]
    · induction j using Fin.cases with
      | zero => simp
      | succ j =>
        obtain rfl | hj := eq_or_ne j (Fin.last n)
        · simp [hl]
        · simp [hq j hj, ← Fin.succ_last, hj.symm]
  · rintro x (rfl | rfl)
    · refine LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_)
      rw [← (isAlt_regularSkewForm b).neg_eq, apply_inr_zero, neg_zero, LinearMap.zero_apply]
    · refine LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_)
      rw [← (isAlt_regularSkewForm b).neg_eq, map_sub, apply_inl_last, apply_inr_last, sub_self,
        neg_zero, LinearMap.zero_apply]

/-- The functionals `y ↦ ω x y` of `ω = regularSkewForm b` are exactly the functionals that vanish
on the radical, over every commutative ring. -/
theorem range_regularSkewForm :
    LinearMap.range (regularSkewForm b) = (LinearMap.ker (regularSkewForm b)).dualAnnihilator := by
  refine le_antisymm ?_ fun ψ hψ ↦ ?_
  · rintro _ ⟨x, rfl⟩
    refine (mem_dualAnnihilator _).2 fun y hy ↦ ?_
    rw [← (isAlt_regularSkewForm b).neg_eq, LinearMap.mem_ker.1 hy, LinearMap.zero_apply, neg_zero]
  · rw [mem_dualAnnihilator, ker_regularSkewForm] at hψ
    have h0 : ψ (b (.inr 0)) = 0 := hψ _ (subset_span (by simp))
    have hl : ψ (b (.inl (Fin.last (n + 1)))) = ψ (b (.inr (Fin.last (n + 1)))) := by
      rw [← sub_eq_zero, ← map_sub]
      exact hψ _ (subset_span (by simp))
    -- The coordinates of the preimage are read off from the values on basis vectors.
    refine ⟨∑ i : Fin (n + 1), (ψ (b (.inr i.succ)) • b (.inl i.castSucc) -
      ψ (b (.inl i.castSucc)) • b (.inr i.succ)), b.ext ?_⟩
    rintro (j | j)
    · induction j using Fin.lastCases with
      | last => simp [apply_inl_last, hl, Finsupp.single_apply]
      | cast j =>
        obtain rfl | hj := eq_or_ne j (Fin.last n)
        · simp [apply_inl_castSucc_last, Finsupp.single_apply, eq_comm (a := Fin.last (n + 1)),
            Fin.succ_eq_last_succ]
        · simp [apply_inl_castSucc b _ hj, Finsupp.single_apply]
    · induction j using Fin.cases with
      | zero => rw [apply_inr_zero, h0]
      | succ j => simp [apply_inr_succ, Finsupp.single_apply]

/-- Over every field `regularSkewForm`, a form on a space of dimension `2 (n + 2)`, has rank
`2 (n + 1)`. -/
theorem finrank_range_regularSkewForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis (Fin (n + 2) ⊕ Fin (n + 2)) K V) :
    finrank K (LinearMap.range (regularSkewForm b)) = 2 * (n + 1) := by
  have : FiniteDimensional K V := b.finiteDimensional_of_finite
  have hli : LinearIndependent K
      ![b (.inr 0), b (.inl (Fin.last (n + 1))) - b (.inr (Fin.last (n + 1)))] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have hs : s = 0 := by simpa using congr(b.repr $hst (.inr 0))
    have ht : t = 0 := by simpa using congr(b.repr $hst (.inl (Fin.last (n + 1))))
    exact ⟨hs, ht⟩
  have hker : finrank K (LinearMap.ker (regularSkewForm b)) = 2 := by
    rw [ker_regularSkewForm, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli,
      Fintype.card_fin]
  have h := LinearMap.finrank_range_add_finrank_ker (regularSkewForm b)
  rw [hker, finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin] at h
  lia

/-- **The case of fourteen variables.** On a space with basis `p₀, …, p₆, q₀, …, q₆` over any field
the alternating form `∑_{i ≤ 5} pᵢ* ∧ qᵢ₊₁* + p₅* ∧ p₆*` has rank `12`, and its radical is spanned by
`q₀` and `p₆ - q₆`. Used for Theorem 33.10, where the numbering starts with `1`. -/
theorem regularSkewForm_fourteen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis (Fin 7 ⊕ Fin 7) K V) :
    finrank K (LinearMap.range (regularSkewForm (n := 5) b)) = 12 ∧
      LinearMap.ker (regularSkewForm (n := 5) b) = span K {b (.inr 0), b (.inl 6) - b (.inr 6)} :=
  ⟨finrank_range_regularSkewForm (n := 5) b, ker_regularSkewForm (n := 5) b⟩

/-! ### Complements of the radical -/

/-- The form `regularSkewForm` restricts to a perfect pairing on every complement of its radical,
over every commutative ring. Used for Theorem 33.10. -/
theorem isPerfPair_restrict_regularSkewForm {W : Submodule R V}
    (hW : IsCompl W (LinearMap.ker (regularSkewForm b))) :
    ((regularSkewForm b).restrict W).IsPerfPair := by
  have halt := isAlt_regularSkewForm b
  have hbij : Function.Bijective ((regularSkewForm b).restrict W) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun ψ ↦ ?_⟩
    · -- A vector of `W` that is orthogonal to `W` is orthogonal to everything.
      have hker : (x : V) ∈ LinearMap.ker (regularSkewForm b) := by
        refine LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_)
        obtain ⟨w, hw, k, hk, rfl⟩ := mem_sup.1 (hW.sup_eq_top ▸ mem_top (x := y))
        have h1 : regularSkewForm b x w = 0 := LinearMap.congr_fun hx ⟨w, hw⟩
        have h2 : regularSkewForm b x k = 0 := by
          rw [← halt.neg_eq, LinearMap.mem_ker.1 hk, LinearMap.zero_apply, neg_zero]
        rw [map_add, h1, h2, add_zero, LinearMap.zero_apply]
      exact Subtype.ext (disjoint_def.1 hW.disjoint x x.2 hker)
    · -- A functional on `W`, extended by zero on the radical, is the pairing with a vector.
      have hψ : ψ ∘ₗ W.projectionOnto _ hW ∈ LinearMap.range (regularSkewForm b) := by
        rw [range_regularSkewForm, mem_dualAnnihilator]
        intro k hk
        rw [LinearMap.comp_apply, (projectionOnto_apply_eq_zero_iff hW).2 hk, map_zero]
      obtain ⟨x, hx⟩ := hψ
      obtain ⟨w, hw, k, hk, rfl⟩ := mem_sup.1 (hW.sup_eq_top ▸ mem_top (x := x))
      refine ⟨⟨w, hw⟩, LinearMap.ext fun y ↦ ?_⟩
      have h := LinearMap.congr_fun hx y
      rw [map_add, LinearMap.mem_ker.1 hk, add_zero, LinearMap.comp_apply,
        projectionOnto_apply_left] at h
      exact h
  have hflip : LinearMap.flip ((regularSkewForm b).restrict W) = -(regularSkewForm b).restrict W := by
    ext x y
    exact (halt.neg_eq x y).symm
  exact ⟨hbij, by rw [hflip]; exact (LinearEquiv.neg R).bijective.comp hbij⟩

/-- The span of `p₀, …, pₙ`. -/
noncomputable def firstIsotropic : Submodule R V :=
  span R (Set.range fun i : Fin (n + 1) ↦ b (.inl i.castSucc))

/-- The span of `pₙ₊₁ + qₙ₊₁` and `q₁, …, qₙ`. -/
noncomputable def secondIsotropic : Submodule R V :=
  span R (insert (b (.inl (Fin.last (n + 1))) + b (.inr (Fin.last (n + 1))))
    (Set.range fun i : Fin n ↦ b (.inr i.castSucc.succ)))

/-- The span of a set of pairwise orthogonal isotropic vectors is isotropic. -/
private theorem span_le_orthogonal_span (ω : LinearMap.BilinForm R V) {s : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ s, ω x y = 0) : span R s ≤ ω.orthogonal (span R s) := by
  refine span_le.2 fun y hy x hx ↦ ?_
  have hle : span R s ≤ LinearMap.ker (LinearMap.flip ω y) := span_le.2 fun x hx ↦ h x hx y hy
  exact hle hx

/-- The span of `p₀, …, pₙ` is isotropic for `regularSkewForm`. Used for Theorem 33.10. -/
theorem firstIsotropic_le_orthogonal :
    firstIsotropic b ≤ (regularSkewForm b).orthogonal (firstIsotropic b) := by
  refine span_le_orthogonal_span _ ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain rfl | hj := eq_or_ne j (Fin.last n)
  · simp [apply_inl_castSucc_last]
  · simp [apply_inl_castSucc b _ hj]

/-- The span of `pₙ₊₁ + qₙ₊₁` and `q₁, …, qₙ` is isotropic for `regularSkewForm`. Used for
Theorem 33.10. -/
theorem secondIsotropic_le_orthogonal :
    secondIsotropic b ≤ (regularSkewForm b).orthogonal (secondIsotropic b) := by
  refine span_le_orthogonal_span _ ?_
  rintro _ (rfl | ⟨i, rfl⟩) _ (rfl | ⟨j, rfl⟩)
  · simp [apply_inl_last, apply_inr_last]
  · simp [apply_inr_succ]
  · simp [apply_inl_last, apply_inr_last]
  · simp [apply_inr_succ]

/-- The two isotropic submodules meet in zero. -/
theorem disjoint_firstIsotropic_secondIsotropic :
    Disjoint (firstIsotropic b) (secondIsotropic b) := by
  -- The first one is spanned by basis vectors at which all coordinates vanish on the second one.
  have h1 : firstIsotropic b ≤ ⨅ j, LinearMap.ker (b.coord (.inr j)) ⊓
      LinearMap.ker (b.coord (.inl (Fin.last (n + 1)))) := by
    refine span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp
  have h2 : secondIsotropic b ≤ ⨅ i : Fin (n + 1), LinearMap.ker (b.coord (.inl i.castSucc)) := by
    refine span_le.2 ?_
    rintro _ (rfl | ⟨i, rfl⟩) <;> simp
  refine disjoint_def.2 fun x hx hx' ↦ b.ext_elem ?_
  have hx1 := h1 hx
  have hx2 := h2 hx'
  simp only [mem_iInf, mem_inf, LinearMap.mem_ker, Basis.coord_apply] at hx1 hx2
  rintro (j | j)
  · induction j using Fin.lastCases with
    | last => simpa using (hx1 0).2
    | cast j => simpa using hx2 j
  · simpa using (hx1 j).1

/-- If `2` is invertible, then the sum of the two isotropic submodules is a complement of the
radical. Used for Theorem 33.10. -/
theorem isCompl_ker_regularSkewForm (h2 : IsUnit (2 : R)) :
    IsCompl (firstIsotropic b ⊔ secondIsotropic b) (LinearMap.ker (regularSkewForm b)) := by
  set p := b (.inl (Fin.last (n + 1))) with hp
  set q := b (.inr (Fin.last (n + 1))) with hq
  rw [ker_regularSkewForm]
  constructor
  · -- On the sum the coordinates at `p` and `q` agree and the one at `q₀` vanishes.
    have h0 : firstIsotropic b ⊔ secondIsotropic b ≤ LinearMap.ker (b.coord (.inr 0)) := by
      refine sup_le (span_le.2 ?_) (span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        simp
      · rintro _ (rfl | ⟨i, rfl⟩) <;> simp
    have h1 : firstIsotropic b ⊔ secondIsotropic b ≤
        LinearMap.ker (b.coord (.inl (Fin.last (n + 1))) - b.coord (.inr (Fin.last (n + 1)))) := by
      refine sup_le (span_le.2 ?_) (span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        simp
      · rintro _ (rfl | ⟨i, rfl⟩) <;> simp
    refine disjoint_def.2 fun x hx hx' ↦ ?_
    obtain ⟨s, t, rfl⟩ := mem_span_pair.1 hx'
    have hs : s = 0 := by simpa using h0 hx
    have ht : t + t = 0 := by simpa using h1 hx
    rw [hs, h2.mul_left_cancel (show 2 * t = 2 * 0 by rw [two_mul, ht, mul_zero])]
    simp
  · -- All basis vectors lie in the sum: `p` and `q` are combinations of `p + q` and `p - q`.
    obtain ⟨u, hu⟩ := h2.exists_right_inv
    have hsum : u • (p + q) ∈ firstIsotropic b ⊔ secondIsotropic b :=
      smul_mem _ _ (mem_sup_right (subset_span (by simp [hp, hq])))
    have hsub : u • (p - q) ∈ span R {b (.inr 0), p - q} := smul_mem _ _ (subset_span (by simp))
    have hp' : u • (p + q) + u • (p - q) = p := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul R p, smul_smul, mul_comm, hu, one_smul]
    have hq' : u • (p + q) - u • (p - q) = q := by
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul R q, smul_smul, mul_comm, hu, one_smul]
    rw [codisjoint_iff, eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨j | j, rfl⟩
    · induction j using Fin.lastCases with
      | last =>
        have h := add_mem (mem_sup_left hsum) (mem_sup_right hsub)
        rwa [hp'] at h
      | cast j => exact mem_sup_left (mem_sup_left (subset_span ⟨j, rfl⟩))
    · induction j using Fin.cases with
      | zero => exact mem_sup_right (subset_span (by simp))
      | succ j =>
        induction j using Fin.lastCases with
        | last =>
          have h := sub_mem (mem_sup_left hsum) (mem_sup_right hsub)
          rwa [hq'] at h
        | cast j =>
          exact mem_sup_left (mem_sup_right (subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))

/-- One half of the perfect pairing of two isotropic submodules `L` and `L'` with sum complementary to the
radical. -/
private theorem bijective_domRestrict₁₂ {L L' : Submodule R V} (hL : L ≤ (regularSkewForm b).orthogonal L)
    (hL' : L' ≤ (regularSkewForm b).orthogonal L') (hd : Disjoint L L')
    (h : IsCompl (L ⊔ L') (LinearMap.ker (regularSkewForm b))) :
    Function.Bijective ((regularSkewForm b).domRestrict₁₂ L L') := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun ψ ↦ ?_⟩
  · -- A vector of `L` that is orthogonal to `L'` is orthogonal to everything.
    have hker : (x : V) ∈ LinearMap.ker (regularSkewForm b) := by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun y ↦ ?_)
      obtain ⟨w, hw, k, hk, rfl⟩ := mem_sup.1 (h.sup_eq_top ▸ mem_top (x := y))
      obtain ⟨l, hl, l', hl', rfl⟩ := mem_sup.1 hw
      have h1 : regularSkewForm b x l = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 (hL hl) x x.2
      have h2 : regularSkewForm b x l' = 0 := LinearMap.congr_fun hx ⟨l', hl'⟩
      have h3 : regularSkewForm b x k = 0 := by
        rw [← (isAlt_regularSkewForm b).neg_eq, LinearMap.mem_ker.1 hk, LinearMap.zero_apply, neg_zero]
      rw [map_add, map_add, h1, h2, h3, add_zero, add_zero, LinearMap.zero_apply]
    exact Subtype.ext (disjoint_def.1 h.disjoint x (mem_sup_left x.2) hker)
  · -- A functional on `L'`, extended by zero on `L` and on the radical, is the pairing with a vector.
    have hc : IsCompl L' (L ⊔ LinearMap.ker (regularSkewForm b)) :=
      hd.symm.isCompl_sup_right_of_isCompl_sup_left (by rwa [sup_comm])
    have hψ : ψ ∘ₗ L'.projectionOnto _ hc ∈ LinearMap.range (regularSkewForm b) := by
      rw [range_regularSkewForm, mem_dualAnnihilator]
      intro k hk
      rw [LinearMap.comp_apply, (projectionOnto_apply_eq_zero_iff hc).2 (mem_sup_right hk), map_zero]
    obtain ⟨x, hx⟩ := hψ
    obtain ⟨w, hw, k, hk, rfl⟩ := mem_sup.1 (h.sup_eq_top ▸ mem_top (x := x))
    obtain ⟨l, hl, l', hl', rfl⟩ := mem_sup.1 hw
    refine ⟨⟨l, hl⟩, LinearMap.ext fun y ↦ ?_⟩
    have h1 := LinearMap.congr_fun hx y
    have h2 : regularSkewForm b l' y = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 (hL' y.2) l' hl'
    rw [map_add, LinearMap.mem_ker.1 hk, add_zero, map_add, LinearMap.add_apply, h2, add_zero, LinearMap.comp_apply,
      projectionOnto_apply_left] at h1
    exact h1

/-- If `2` is invertible, then `regularSkewForm` restricts to a perfect pairing of the span of `p₀, …, pₙ` with the
span of `pₙ₊₁ + qₙ₊₁` and `q₁, …, qₙ`. Used for Theorem 33.10. -/
theorem isPerfPair_firstIsotropic_secondIsotropic (h2 : IsUnit (2 : R)) :
    ((regularSkewForm b).domRestrict₁₂ (firstIsotropic b) (secondIsotropic b)).IsPerfPair := by
  have hc := isCompl_ker_regularSkewForm b h2
  refine ⟨bijective_domRestrict₁₂ b (firstIsotropic_le_orthogonal b) (secondIsotropic_le_orthogonal b)
    (disjoint_firstIsotropic_secondIsotropic b) hc, ?_⟩
  have hflip : LinearMap.flip ((regularSkewForm b).domRestrict₁₂ (firstIsotropic b) (secondIsotropic b)) =
      -(regularSkewForm b).domRestrict₁₂ (secondIsotropic b) (firstIsotropic b) := by
    ext x y
    exact ((isAlt_regularSkewForm b).neg_eq x y).symm
  rw [hflip]
  exact (LinearEquiv.neg R).bijective.comp <| bijective_domRestrict₁₂ b (secondIsotropic_le_orthogonal b)
    (firstIsotropic_le_orthogonal b) (disjoint_firstIsotropic_secondIsotropic b).symm (by rwa [sup_comm])

end Functoriality
