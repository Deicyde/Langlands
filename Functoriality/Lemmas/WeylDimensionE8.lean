/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ExceptionalRoots
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import TauCeti.Algebra.Lie.HighestWeight.Weyl.Dimension
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import TauCeti.LinearAlgebra.RootSystem.Duality
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# The Weyl dimension formula of type `E₈`

This file writes the Weyl dimension formula of type `E₈` as an explicit rational number, in the numbering of the nodes
of `Functoriality/Lemmas/ExceptionalRoots.lean`, and evaluates it for the multiples of the highest root `θ`.

* `Functoriality.E8.positiveRoots` is the finite set of the `120` positive roots, and `Functoriality.E8.weylDimension`
  is the product of `⟨lam + ρ, β⟩ / ⟨ρ, β⟩` over the positive roots `β`.
* `Functoriality.E8.finrank_eq_weylDimension`: this is the dimension of the irreducible representations of a Lie algebra
  of type `E₈` over an algebraically closed field of characteristic zero.
* `Functoriality.E8.rootCoefficients_highestRoot`: the highest root of a Lie algebra of type `E₈` has the coordinates
  `Functoriality.E8.highestRoot`.
* `Functoriality.E8.weylDimension_smul_highestRoot`: the value of the formula at the weight `a • θ`, with binomial
  coefficients. Of the `120` factors only `57` depend on `a`.

These statements are used for Theorems 34.4, 37.4 and 37.5, where the dimensions of the representations with highest
weights `a • θ` are needed; see `Functoriality/Lemmas/DimensionSeriesE8.lean`.

*Proof.*

* A computation lists `120` positive roots, starting with the simple roots and adding simple roots. TauCeti has a table
  of the `240` roots of type `E₈`; hence the list is complete.
* TauCeti proves the Weyl dimension formula for semisimple Lie algebras. A bijection of the simple roots that respects
  the Cartan matrices extends to the roots, and this identifies the factors.
* The pairs `(⟨θ, β⟩, ⟨ρ, β⟩)` for the positive roots `β` are found by computation: `63` positive roots are orthogonal
  to `θ`, one has `⟨θ, β⟩ = 2` (this is `θ` itself, of height `29`), and `56` have `⟨θ, β⟩ = 1`. The heights of the last
  ones are `1`, ..., `28`, and `6`, ..., `23`, and `10`, ..., `19`.
-/

@[expose] public section

open Matrix TauCeti.DynkinType

namespace Functoriality.E8

/-- The positive roots of type `E₈`: the roots between `0` and the highest root. -/
def positiveRoots : Finset (Fin 8 → ℤ) := {β ∈ Finset.Icc 0 highestRoot | IsRoot β}

/-- **The Weyl dimension formula of type `E₈`.** For a weight with values `lam i` on the simple coroots this is the
product of `⟨lam + ρ, β⟩ / ⟨ρ, β⟩` over the positive roots `β`; here `⟨ρ, β⟩` is the height of `β`. -/
def weylDimension (lam : Fin 8 → ℤ) : ℚ :=
  ∏ β ∈ positiveRoots, (∑ i, (lam i + 1) * β i : ℤ) / (∑ i, β i : ℤ)

/-! ### The list of the positive roots -/

/-- The vectors that are obtained from the roots in a list by adding a simple root, if this gives a root. -/
private def next (L : List (Fin 8 → ℤ)) : List (Fin 8 → ℤ) :=
  (L.flatMap fun β ↦ (List.finRange 8).filterMap fun i ↦
    if (cartan *ᵥ β) i = -1 then some (β + Pi.single i 1) else none).dedup

/-- The positive roots, ordered by height. -/
@[irreducible] private def table : List (Fin 8 → ℤ) :=
  (List.range 29).flatMap fun h ↦ next^[h] ((List.finRange 8).map fun i ↦ Pi.single i 1)

/-- The heights of the positive roots `β` with `⟨θ, β⟩ = 1`, for the highest root `θ`, after one root of each of the
heights `1`, ..., `28` is left out. -/
private def heights : List ℕ := List.range' 6 18 ++ List.range' 10 10

/-- The properties of the table that are checked by computation. The last one gives the numbers `⟨θ, β⟩` and the heights
of the roots `β` that are not orthogonal to the highest root `θ`. -/
private theorem table_spec : table.length = 120 ∧ table.Nodup ∧
    (∀ β ∈ table, IsRoot β ∧ 0 ≤ β ∧ β ≤ highestRoot) ∧ (∀ β ∈ table, ∑ i, β i ≠ 0) ∧
    ((table.filter fun β ↦ β 7 ≠ 0).map fun β ↦ (β 7, ∑ i, β i)).Perm
      ((2, 29) :: (List.range' 1 28 ++ heights).map fun h : ℕ ↦ ((1 : ℤ), (h : ℤ))) := by decide +kernel

/-- The numbering of the nodes in Bourbaki as a permutation. -/
private def nodes : Equiv.Perm (Fin 8) :=
  Function.Involutive.toPerm toBourbaki (show ∀ i, toBourbaki (toBourbaki i) = i by decide)

/-- The permutation of the nodes is an involution. -/
private theorem nodes_nodes (i : Fin 8) : nodes (nodes i) = i := by revert i; decide

/-- The norm in the numbering of Bourbaki. -/
private theorem form_eq (v : Fin 8 → ℤ) :
    form v v = ((v ∘ nodes) ᵥ* CartanMatrix.E 8) ⬝ᵥ (v ∘ nodes) := by
  have h : cartan = (CartanMatrix.E 8).submatrix nodes nodes := cartan_eq_submatrix
  rw [form, h, submatrix_mulVec_equiv, ← dotProduct_mulVec, ← comp_equiv_symm_dotProduct]
  rfl

/-- Every positive root is one of the positive coroots of TauCeti, in the numbering of Bourbaki. -/
private theorem exists_e8PositiveCoroot_eq {v : Fin 8 → ℤ} (hv : IsRoot v) (h0 : 0 ≤ v) :
    ∃ k, e8PositiveCoroot k = v ∘ nodes := by
  obtain ⟨k, hk⟩ := exists_e8Coroot_eq ((form_eq v).symm.trans hv)
  induction k using Fin.addCases (m := 120) (n := 120) with
  | left k => exact ⟨k, by rw [← hk, e8Coroot_castAdd]⟩
  | right k =>
    rw [Fin.natAdd_eq_addNat, e8Coroot_addNat] at hk
    have : v = 0 := by
      ext i
      have h1 := congrFun hk (nodes.symm i)
      have h2 := e8PositiveCoroot_nonneg k (nodes.symm i)
      have h3 := h0 i
      simp only [Pi.neg_apply, Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at h1 h3 ⊢
      omega
    simp [this, IsRoot, form] at hv

/-- The table contains all positive roots. -/
private theorem mem_table {v : Fin 8 → ℤ} : v ∈ table ↔ IsRoot v ∧ 0 ≤ v := by
  refine ⟨fun h ↦ (table_spec.2.2.1 v h).imp_right And.left, fun h ↦ ?_⟩
  have hinj : Function.Injective fun v : Fin 8 → ℤ ↦ v ∘ nodes := nodes.surjective.injective_comp_right
  have hsub : table.toFinset.image (· ∘ nodes) ⊆ Finset.univ.image e8PositiveCoroot := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    have := table_spec.2.2.1 u (List.mem_toFinset.1 hu)
    obtain ⟨k, hk⟩ := exists_e8PositiveCoroot_eq this.1 this.2.1
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  have hcard : (Finset.univ.image e8PositiveCoroot).card ≤ (table.toFinset.image (· ∘ nodes)).card := by
    rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup table_spec.2.1, table_spec.1]
    exact Finset.card_image_le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  obtain ⟨k, hk⟩ := exists_e8PositiveCoroot_eq h.1 h.2
  have hmem : v ∘ nodes ∈ table.toFinset.image (· ∘ nodes) := by
    rw [heq]
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 hmem
  rw [← hinj huv]
  exact List.mem_toFinset.1 hu

/-- The positive roots are the roots with nonnegative coordinates. -/
theorem mem_positiveRoots {β : Fin 8 → ℤ} : β ∈ positiveRoots ↔ IsRoot β ∧ 0 ≤ β := by
  rw [positiveRoots, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, (table_spec.2.2.1 β (mem_table.2 h)).2.2⟩, h.1⟩⟩

/-- The table lists the positive roots. -/
private theorem positiveRoots_eq : positiveRoots = table.toFinset := by
  ext β
  rw [mem_positiveRoots, List.mem_toFinset, mem_table]

/-- There are `120` positive roots. -/
theorem card_positiveRoots : positiveRoots.card = 120 := by
  rw [positiveRoots_eq, List.toFinset_card_of_nodup table_spec.2.1, table_spec.1]

/-! ### Dimensions of representations -/

section RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] {b : P.Base}

/-- The simple roots of TauCeti's root datum of type `E₈`, in the numbering of Bourbaki. -/
private noncomputable def simpleIndexEquiv : Fin 8 ≃ e8SimplyConnectedBase.support :=
  Equiv.ofBijective (fun i ↦ ⟨e8SimpleIndex i, by simp⟩)
    ⟨fun i j h ↦ e8SimpleIndex_injective (congrArg Subtype.val h), fun j ↦
      ⟨⟨j, mem_support_e8SimplyConnectedBase.1 j.2⟩, Subtype.ext (Fin.ext (by simp))⟩⟩

/-- The roots of a root pairing of type `E₈` correspond to the `240` vectors in the table of TauCeti, by their
coordinates in the simple roots. -/
private theorem exists_equiv_rootCoefficients_eq (e : Fin 8 ≃ b.support)
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = cartan i j) :
    ∃ E : ι ≃ Fin 240, ∀ i, (fun k ↦ b.rootCoefficients i (e k)) = e8Coroot (E i) ∘ nodes := by
  let ε : b.support ≃ e8SimplyConnectedBase.support := e.symm.trans (nodes.trans simpleIndexEquiv)
  have hε (i j) : e8SimplyConnectedBase.cartanMatrix (ε i) (ε j) = b.cartanMatrix i j := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have h := pairing_e8SimpleIndex (nodes i) (nodes j)
    rw [← RootPairing.algebraMap_pairingIn _ ℤ] at h
    simp only [ε, Equiv.trans_apply, Equiv.symm_apply_apply, he]
    rw [cartan_eq_submatrix]
    exact h
  refine ⟨b.indexEquivOfCartanMatrixEq e8SimplyConnectedBase ε hε, fun i ↦ funext fun k ↦ ?_⟩
  have h1 := congrFun (b.rootCoefficients_indexEquivOfCartanMatrixEq e8SimplyConnectedBase ε hε i) (ε (e k))
  have h2 : ε (e k) = ⟨e8SimpleIndex (nodes k), by simp⟩ := by
    simp only [ε, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [Function.comp_apply, Equiv.symm_apply_apply, h2, rootCoefficients_e8SimplyConnectedBase] at h1
  exact h1.symm

/-- The coordinates of the positive coroots in the simple coroots are the positive roots of type `E₈`. -/
private theorem prod_posRootsFinset (e : Fin 8 ≃ b.support) (he : ∀ i j, b.cartanMatrix (e i) (e j) = cartan i j)
    {A : Type*} [CommMonoid A] (f : (Fin 8 → ℤ) → A) :
    ∏ i ∈ posRootsFinset P b, f (fun k ↦ b.flip.rootCoefficients i (b.flipSupportEquiv.symm (e k))) =
      ∏ β ∈ positiveRoots, f β := by
  have : P.flip.IsReduced := P.flip_isReduced
  let e' : Fin 8 ≃ b.flip.support := e.trans b.flipSupportEquiv.symm
  obtain ⟨E, hE⟩ := exists_equiv_rootCoefficients_eq (b := b.flip) e' fun i j ↦ by
    rw [b.cartanMatrix_flip]
    simpa [e', he] using congrFun₂ (show cartanᵀ = cartan by decide) i j
  have hpos (i : ι) : i ∈ posRootsFinset P b ↔ 0 ≤ fun k ↦ b.flip.rootCoefficients i (e' k) := by
    rw [mem_posRootsFinset, mem_posRoots, ← RootPairing.Base.isPos_flip_iff, ← b.flip.zero_le_rootCoefficients_iff]
    exact e'.forall_congr_right.symm
  refine Finset.prod_nbij (fun i k ↦ b.flip.rootCoefficients i (e' k)) (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_)
    (fun β hβ ↦ ?_) fun i _ ↦ rfl
  · refine mem_positiveRoots.2 ⟨?_, (hpos i).1 hi⟩
    rw [hE, IsRoot, form_eq]
    have := e8Root_dotProduct_coroot (E i)
    rw [e8Root_apply] at this
    convert this <;> · ext k; simp [nodes_nodes]
  · simp only [hE] at hij
    exact E.injective (e8Coroot.injective (nodes.surjective.injective_comp_right hij))
  · obtain ⟨h1, h2⟩ := mem_positiveRoots.1 hβ
    obtain ⟨k, hk⟩ := exists_e8Coroot_eq ((form_eq β).symm.trans h1)
    have h3 : (fun k' ↦ b.flip.rootCoefficients (E.symm k) (e' k')) = β := by
      rw [hE, Equiv.apply_symm_apply, hk]
      ext k; simp [nodes_nodes]
    exact ⟨E.symm k, (hpos _).2 (h3 ▸ h2), h3⟩

/-- **The coordinates of the highest root** of a finite reduced root pairing of type `E₈` in the simple roots. -/
theorem rootCoefficients_highestRoot [Nonempty ι] (e : Fin 8 ≃ b.support)
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = cartan i j) (k : Fin 8) :
    b.rootCoefficients b.highestRoot (e k) = highestRoot k := by
  obtain ⟨E, hE⟩ := exists_equiv_rootCoefficients_eq e he
  replace hE (i : ι) (k : Fin 8) : b.rootCoefficients i (e k) = e8Coroot (E i) (nodes k) := congrFun (hE i) k
  -- The root with the index `119` in the table of TauCeti has the largest coordinates.
  have h119 : E.symm 119 = b.highestRoot := b.eq_highestRoot_of_forall_rootCoefficients_le fun j k ↦ by
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [hE, hE, Equiv.apply_symm_apply]
    exact e8Coroot_le_apply_119 _ _
  rw [← h119, hE, Equiv.apply_symm_apply, e8Coroot_apply_last_positive]
  revert k
  decide

end RootPairing

section LieAlgebra

open LieAlgebra Module TauCeti

variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {b : (IsKilling.rootSystem H).Base}

/-- **Dimensions of irreducible representations of `E₈`.** Let the simple roots of a semisimple Lie algebra over an
algebraically closed field of characteristic zero be numbered such that the Cartan matrix is the one of type `E₈`. If a
finite-dimensional module is generated by a highest weight vector of weight `lam`, then its dimension is the value of
`Functoriality.E8.weylDimension` at the values of `lam` on the simple coroots. -/
theorem finrank_eq_weylDimension (e : Fin 8 ≃ b.support) (he : ∀ i j, b.cartanMatrix (e i) (e j) = cartan i j)
    {lam : Dual K H} {v : M} (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤) :
    (finrank K M : ℚ) = weylDimension fun i ↦ coweightPairing lam (e i) := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [finrank_eq_prod_coweightPairing_div hv hgen, weylDimension, ← prod_posRootsFinset e he
    fun β ↦ ((∑ i, (coweightPairing lam (e i) + 1) * β i : ℤ) / (∑ i, β i : ℤ) : ℚ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- The pairing with a coroot is linear in the coordinates of the coroot.
  have key {mu : Dual K H} (hmu : IsIntegralWeight mu) : coweightPairing mu i =
      ∑ k, coweightPairing mu (e k) * b.flip.rootCoefficients i (b.flipSupportEquiv.symm (e k)) := by
    refine coweightPairing_eq_of_apply_coroot_eq_intCast ?_
    have h := b.flip.sum_rootCoefficients_smul_root i
    rw [← (e.trans b.flipSupportEquiv.symm).sum_comp] at h
    change mu ((IsKilling.rootSystem H).flip.root i) = _
    rw [← h, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul, intCast_coweightPairing hmu, zsmul_eq_mul, mul_comm, Equiv.trans_apply,
      RootPairing.Base.coe_flipSupportEquiv_symm_apply, RootPairing.flip_root]
  have hρ := (isDominantIntegral_weylVector (b := b)).isIntegralWeight
  have hlam := hv.isDominantIntegral.isIntegralWeight
  rw [key (hlam.add hρ), key hρ]
  simp only [coweightPairing_add_weylVector hlam (e _).2, coweightPairing_weylVector (e _).2, one_mul]

/-- The dimension of the irreducible representation of a Lie algebra of type `E₈` whose highest weight is `a` times the
highest root: the value of `Functoriality.E8.weylDimension` at `a` times the values of the highest root on the simple
coroots. -/
theorem finrank_eq_weylDimension_smul_highestRoot [Nonempty H.root] (e : Fin 8 ≃ b.support)
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = cartan i j) (a : ℕ) {v : M}
    (hv : IsHighestWeightVector b (a • (IsKilling.rootSystem H).root b.highestRoot) v)
    (hgen : LieSubmodule.lieSpan K L {v} = ⊤) :
    (finrank K M : ℚ) = weylDimension ((a : ℤ) • cartan *ᵥ highestRoot) := by
  rw [finrank_eq_weylDimension e he hv hgen]
  congr 1
  ext i
  rw [← natCast_zsmul, coweightPairing_zsmul (mem_integralWeightLattice_iff.1 (root_mem_integralWeightLattice _)),
    coweightPairing_root_eq_pairingIn, b.pairingIn_eq_sum_rootCoefficients, ← e.sum_comp, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : cartan k i = cartan i k := congrFun₂ (show cartanᵀ = cartan by decide) i k
  rw [rootCoefficients_highestRoot e he, mul_comm, ← h, ← he]
  exact congrArg (· * _) (b.cartanMatrixIn_def ℤ _ _).symm

end LieAlgebra

/-! ### Multiples of the highest root -/

/-- The Weyl dimension formula for the multiples of the highest root, as a product with `57` factors. -/
private theorem weylDimension_smul (a : ℕ) : weylDimension ((a : ℤ) • cartan *ᵥ highestRoot) =
    (2 * a + 29) / 29 * ((List.range' 1 28 ++ heights).map fun h : ℕ ↦ ((a + h) / h : ℚ)).prod := by
  let g (x : ℤ × ℤ) : ℚ := (a * x.1 + x.2) / x.2
  have hg (β : Fin 8 → ℤ) : ((∑ i, (((a : ℤ) • cartan *ᵥ highestRoot) i + 1) * β i : ℤ) / (∑ i, β i : ℤ) : ℚ) =
      g (β 7, ∑ i, β i) := by
    congr 1
    simp only [cartan_mulVec_highestRoot, Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul]
    simp
    ring
  -- The factors for the roots that are orthogonal to the highest root are `1`.
  have h1 (β) (hβ : β ∈ positiveRoots) (h : g (β 7, ∑ i, β i) ≠ 1) : β 7 ≠ 0 := fun h0 ↦ by
    rw [positiveRoots_eq, List.mem_toFinset] at hβ
    refine h ?_
    simp only [g, h0, Int.cast_zero, mul_zero, zero_add]
    exact div_self (by exact_mod_cast table_spec.2.2.2.1 β hβ)
  have h2 : table.toFinset.filter (fun β ↦ β 7 ≠ 0) = (table.filter fun β ↦ β 7 ≠ 0).toFinset := by
    ext β; simp
  have h3 := (table_spec.2.2.2.2.map g).prod_eq
  rw [List.map_map, List.map_cons, List.prod_cons, List.map_map] at h3
  rw [weylDimension, Finset.prod_congr rfl fun β _ ↦ hg β, ← Finset.prod_filter_of_ne h1, positiveRoots_eq, h2,
    List.prod_toFinset _ (table_spec.2.1.filter _)]
  refine h3.trans (congrArg₂ _ ?_ (congrArg _ (List.map_congr_left fun h _ ↦ ?_)))
  · simp [g]; ring
  · simp [g]

/-- The product of consecutive factors in the dimension formula as a quotient of binomial coefficients. -/
private theorem prod_range' (a s n : ℕ) {t : ℕ} (ht : s + n = t) :
    ((List.range' (s + 1) n).map fun h : ℕ ↦ ((a + h) / h : ℚ)).prod = (a + t).choose n / t.choose n := by
  subst ht
  induction n with
  | zero => simp
  | succ n ih =>
    have h (k : ℕ) : ((k + (n + 1)).choose (n + 1) : ℚ) = (k + n + 1) / (n + 1) * (k + n).choose n := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      exact_mod_cast (Nat.add_one_mul_choose_eq (k + n) n).symm
    have h0 : ((s + n).choose n : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_left n s)).ne'
    rw [List.range'_concat, List.map_append, List.prod_append, ih, ← add_assoc a s (n + 1), h, h, ← add_assoc a s n]
    simp only [List.map_cons, List.map_nil, List.prod_singleton]
    push_cast
    field_simp
    ring

/-- **The Weyl dimension formula for the multiples of the highest root**, with binomial coefficients. The constants in
the denominator are `33649 = Nat.choose 23 18` and `92378 = Nat.choose 19 10`. -/
theorem weylDimension_smul_highestRoot (a : ℕ) : weylDimension ((a : ℤ) • cartan *ᵥ highestRoot) =
    (2 * a + 29) * (a + 28).choose 28 * (a + 23).choose 18 * (a + 19).choose 10 / (29 * 33649 * 92378) := by
  have h1 : Nat.choose 23 18 = 33649 := by norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have h2 : Nat.choose 19 10 = 92378 := by norm_num [Nat.choose_eq_descFactorial_div_factorial]
  rw [weylDimension_smul, heights, List.map_append, List.map_append, List.prod_append, List.prod_append,
    prod_range' a 0 28 (t := 28) rfl, prod_range' a 5 18 (t := 23) rfl, prod_range' a 9 10 (t := 19) rfl,
    Nat.choose_self, h1, h2]
  push_cast
  ring

end Functoriality.E8
