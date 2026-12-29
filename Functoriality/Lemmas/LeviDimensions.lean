/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ChevalleyForm
public import TauCeti.Algebra.Lie.Weights.Borel
public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import Functoriality.Lemmas.ExceptionalCoordinates
import Functoriality.Lemmas.SimplyLacedRoots
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.TrialityD4
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.FiniteType.NumberOfRoots

/-!
# Dimensions of Levi subgroups that are stable under symmetries of the Dynkin diagram

The standard parabolic subgroups of a split semisimple group belong to the sets `J` of simple roots. The Levi subgroup
for `J` consists of the maximal torus and the root subgroups for the roots in the span of `J`, so its dimension is the
rank plus the number of these roots. This number is `leviDimension b J`, for a base `b` of any root pairing. It is also
the dimension of the Lie algebra of the Levi subgroup. This is proved for the Lie algebra that belongs to a root datum
over any field (`finrank_leviSubalgebra`), and for every semisimple Lie algebra over a field of characteristic zero with
a splitting Cartan subalgebra (`finrank_sup_rootSpaceSpan_leviRoots`).

Now let a group `Γ` of symmetries of the Dynkin diagram be given, and consider the proper subsets `J` that are stable
under `Γ`. The largest dimension of their Levi subgroups is

* `36` in type E₆ if `Γ` is not trivial (`isGreatest_leviDimension_E6`),
* `10` in type D₄ if the order of `Γ` is divisible by three (`isGreatest_leviDimension_D4`).

The groups have dimension `78` and `28`. So if `d` is the dimension of such a Levi subgroup and `g ≥ 2`, then
`(g - 1) dim G - g d ≥ 6` (`mul_leviDimension_add_six_le`). This is used for Theorem 15.3, for groups over `ℂ`, where
`g` is the genus of a curve.

*Proof of the bounds.* If a simple root is missing in `J`, then so are its images under `Γ`. In type E₆ the nontrivial
symmetry exchanges the two long arms, so the roots in the span of `J` have coefficient zero at a node and at its mirror
image. There are at most `30` such roots, with equality for the node on the short arm. In type D₄ an element of order
three of `Γ` permutes the outer nodes cyclically, so `J` misses the middle node or all outer nodes, and there are `6` or
`2` roots.
-/

@[expose] public section

open Finset Matrix Module Set TauCeti

namespace Functoriality

/-! ### The dimension of a Levi subgroup -/

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The dimension of the Levi subgroup for a set `J` of simple roots in a split semisimple group with the root datum
`P`: the number of simple roots, which is the rank, plus the number of roots in the span of `J`. -/
noncomputable def leviDimension (b : P.Base) (J : Set b.support) : ℕ := #b.support + (leviRoots P b J).ncard

/-- The dimension of the whole group is the rank plus the number of roots. For type E₆ it is `78`, for type D₄ it is
`28`. -/
theorem leviDimension_univ [IsDomain R] [CharZero R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] {b : P.Base}
    {t : DynkinType} (h : HasCartanType P b t) (ht : t.Valid) : leviDimension b univ = t.rank + t.numRoots := by
  rw [leviDimension, leviRoots_univ, Set.ncard_univ, h.card_support, h.natCard_eq_numRoots ht]

/-- A root lies in the span of a set `J` of simple roots exactly when its coefficients outside of `J` vanish. -/
theorem mem_leviRoots_iff [CharZero R] (b : P.Base) {J : Set b.support} {i : ι} :
    i ∈ leviRoots P b J ↔ ∀ k ∉ J, b.rootCoefficients i k = 0 := by
  have hv : LinearIndependent R fun k : b.support ↦ P.root k := b.linearIndepOn_root.linearIndependent
  have hi := b.sum_rootCoefficients_smul_root i
  rw [mem_leviRoots, Set.image_image]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · -- compare the expansion of the root with one that involves only simple roots of `J`
    obtain ⟨l, hl, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 h
    have hl₀ : l = (Finsupp.linearEquivFunOnFinite R R _).symm fun k ↦ (b.rootCoefficients i k : R) := by
      refine hv (hl'.trans ?_)
      rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply R]
      simp [Fintype.linearCombination_apply, ← hi, Int.cast_smul_eq_zsmul]
    have hk₀ : l k = 0 := not_not.1 fun h₀ ↦ hk (hl (Finsupp.mem_support_iff.2 h₀))
    simpa [hl₀] using hk₀
  · rw [← hi]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : k ∈ J
    · exact zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem _ hk)) _
    · simp [h k hk]

/-- In type E₆ the simple roots can be numbered as in the paper, and a nontrivial symmetry of the Dynkin diagram
exchanges the arms `2, 3` and `4, 5`. -/
private theorem exists_numbering_E6 [P.IsCrystallographic] {b : P.Base} (h : HasCartanType P b .E6) :
    ∃ e : Fin 6 ≃ b.support, (∀ i j, E6.cartan i j = b.cartanMatrix (e i) (e j)) ∧
      ∀ σ ∈ matrixSymmetryGroup b.cartanMatrix, σ = 1 ∨ ∀ k, σ (e k) = e (E6.opposition k) := by
  obtain ⟨(f : b.support ≃ Fin 6), hf⟩ := (hasCartanType_iff b _).1 h
  have hf' (i j) : b.cartanMatrix i j = CartanMatrix.E 6 (f i) (f j) :=
    (hf i j).trans (congrFun₂ DynkinType.cartanMatrix_E6 _ _)
  let τ : Equiv.Perm (Fin 6) := E6.toBourbaki_involutive.toPerm
  refine ⟨τ.trans f.symm, fun i j ↦ ?_, fun σ hσ ↦ ?_⟩
  · simp only [hf', Equiv.trans_apply, Equiv.apply_symm_apply, E6.cartan_eq_submatrix]
    rfl
  · have hσ' : f.permCongr σ = 1 ∨ f.permCongr σ = graphPermE6 :=
      DynkinType.mem_diagramSymmetry_E6_iff.1 (DynkinType.mem_diagramSymmetry_of_mem_matrixSymmetryGroup hf hσ)
    refine hσ'.imp (fun h ↦ ?_) fun h k ↦ ?_
    · ext x
      simpa [Equiv.permCongr_apply] using congrArg f.symm (DFunLike.congr_fun h (f x))
    · have h1 := congrArg f.symm (DFunLike.congr_fun h (τ k))
      have h2 : graphPermE6 (τ k) = τ (E6.opposition k) := (E6.toBourbaki_opposition k).symm
      simpa [Equiv.permCongr_apply, h2] using h1

variable [IsDomain R] [CharZero R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- Let `b` be a base of simply laced type, and number the simple roots, with the matrix `A` as Cartan matrix. The
dimension of the Levi subgroup for a set `S` of nodes is the number of nodes plus the number of integral vectors `v`
with `v ⬝ A v = 2` that vanish outside of `S`. -/
theorem leviDimension_image_eq {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {κ : Type*} [Fintype κ] (e : κ ≃ b.support) {A : Matrix κ κ ℤ}
    (hA : ∀ i j, A i j = b.cartanMatrix (e i) (e j)) (S : Set κ) :
    leviDimension b (e '' S) = Fintype.card κ + {v ∈ A.normTwoShell | ∀ k ∉ S, v k = 0}.ncard := by
  have hinj : Function.Injective fun i ↦ b.rootCoefficients i ∘ e :=
    e.surjective.injective_comp_right.comp b.rootCoefficients_injective
  rw [leviDimension, Fintype.card_congr e, Fintype.card_coe, ← Set.ncard_image_of_injective _ hinj,
    ← range_rootCoefficients_comp_eq_normTwoShell h ht hv e hA]
  congr 2
  ext v
  simp only [Set.mem_image, mem_leviRoots_iff, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, fun k hk ↦ hi _ fun ⟨k', hk', h⟩ ↦ hk (e.injective h ▸ hk')⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, fun k hk ↦ by simpa using hi (e.symm k) fun h ↦ hk ⟨_, h, by simp⟩, rfl⟩

/-- If `J` misses the simple roots in the image of a set `T` of nodes, then the vectors that vanish on `T` give a bound
for the dimension of the Levi subgroup. -/
private theorem leviDimension_le {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {κ : Type*} [Fintype κ] (e : κ ≃ b.support) {A : Matrix κ κ ℤ}
    (hA : ∀ i j, A i j = b.cartanMatrix (e i) (e j)) {J : Set b.support} {T : Set κ} (hT : ∀ k ∈ T, e k ∉ J) :
    leviDimension b J ≤ Fintype.card κ + {v ∈ A.normTwoShell | ∀ k ∈ T, v k = 0}.ncard := by
  rw [← Set.image_preimage_eq J e.surjective, leviDimension_image_eq h ht hv e hA]
  have hfin : A.normTwoShell.Finite :=
    range_rootCoefficients_comp_eq_normTwoShell h ht hv e hA ▸ Set.finite_range _
  refine Nat.add_le_add_left (Set.ncard_le_ncard ?_ (hfin.subset (Set.sep_subset _ _))) _
  exact fun v hv ↦ ⟨hv.1, fun k hk ↦ hv.2 k (hT k hk)⟩

/-! ### The largest stable Levi subgroups in types E₆ and D₄ -/

/-- Let `Γ` be a nontrivial group of symmetries of a Dynkin diagram of type E₆. The largest dimension of the Levi
subgroup for a proper `Γ`-stable set of simple roots is `36`. Used for Theorem 15.3. -/
theorem isGreatest_leviDimension_E6 {b : P.Base} (h : HasCartanType P b .E6) {Γ : Subgroup (Equiv.Perm b.support)}
    (hΓ : Γ ≤ matrixSymmetryGroup b.cartanMatrix) (hΓ₁ : Γ ≠ ⊥) :
    IsGreatest (leviDimension b '' {J | J ≠ univ ∧ ∀ σ ∈ Γ, MapsTo σ J J}) 36 := by
  obtain ⟨e, he, hsymm⟩ := exists_numbering_E6 h
  have ht := DynkinType.isSimplyLaced_E6
  have hv := DynkinType.valid_E6
  constructor
  · -- all nodes but the one on the short arm
    refine ⟨e '' {k | k ≠ 1}, ⟨fun hJ ↦ ?_, fun σ hσ ↦ ?_⟩, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := hJ.ge (Set.mem_univ (e 1))
      exact hk (e.injective hk')
    · rcases hsymm σ (hΓ hσ) with rfl | hσ
      · exact fun x hx ↦ hx
      · rintro _ ⟨k, hk, rfl⟩
        have hk' : ∀ k, k ≠ 1 → E6.opposition k ≠ 1 := by decide
        exact ⟨_, hk' k hk, (hσ k).symm⟩
    · rw [leviDimension_image_eq h ht hv e he]
      have hset : {v ∈ E6.cartan.normTwoShell | ∀ k ∉ {k : Fin 6 | k ≠ 1}, v k = 0} = {v | E6.IsRoot v ∧ v 1 = 0} := by
        ext v
        simp [E6.mem_normTwoShell_cartan]
      rw [hset, E6.ncard_isRoot_and]
      decide
  · rintro _ ⟨J, ⟨hJ, hΓJ⟩, rfl⟩
    -- a node that is missing in `J`, and its mirror image
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem J).1 hJ
    obtain ⟨k, rfl⟩ := e.surjective x
    obtain ⟨⟨σ, hσ⟩, hσ₁⟩ := Γ.ne_bot_iff_exists_ne_one.1 hΓ₁
    have hσk := (hsymm σ (hΓ hσ)).resolve_left (fun h ↦ hσ₁ (Subtype.ext h)) k
    have hx' : e (E6.opposition k) ∉ J := fun hJ' ↦ hx <| by
      simpa [← hσk] using hΓJ σ⁻¹ (inv_mem hσ) hJ'
    refine (leviDimension_le h ht hv e he (T := {k, E6.opposition k}) ?_).trans ?_
    · rintro _ (rfl | rfl) <;> assumption
    · have hset : {v ∈ E6.cartan.normTwoShell | ∀ j ∈ ({k, E6.opposition k} : Set (Fin 6)), v j = 0} =
          {v | E6.IsRoot v ∧ v k = 0 ∧ v (E6.opposition k) = 0} := by
        ext v
        simp [E6.mem_normTwoShell_cartan]
      rw [hset, E6.ncard_isRoot_and]
      clear hset hx' hσk hx
      revert k
      decide

/-- To count the roots of type D₄ with a property, count in the list of TauCeti. -/
private theorem ncard_normTwoShell_D4 (p : (Fin 4 → ℤ) → Prop) [DecidablePred p] :
    {v ∈ (CartanMatrix.D 4).normTwoShell | p v}.ncard =
      #{x : Bool × Fin 12 | p (if x.1 then -D4Triality.positiveRoot x.2 else D4Triality.positiveRoot x.2)} := by
  let r (x : Bool × Fin 12) : Fin 4 → ℤ := D4Triality.rootEquiv x
  have hr (x) : r x = if x.1 then -D4Triality.positiveRoot x.2 else D4Triality.positiveRoot x.2 := by
    rw [← D4Triality.coe_root, ← D4Triality.rootEquiv_apply]
  have hinj : Function.Injective r := Subtype.val_injective.comp D4Triality.rootEquiv.injective
  simp only [← hr]
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext v
  constructor
  · rintro ⟨hv, hp⟩
    obtain ⟨x, hx⟩ := D4Triality.rootEquiv.surjective ⟨v, hv⟩
    obtain rfl : r x = v := congrArg Subtype.val hx
    exact ⟨x, by simpa using hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(D4Triality.rootEquiv x).2, by simpa using hx⟩

/-- Let `Γ` be a group of symmetries of a Dynkin diagram of type D₄ whose order is divisible by three. The largest
dimension of the Levi subgroup for a proper `Γ`-stable set of simple roots is `10`. Used for Theorem 15.3. -/
theorem isGreatest_leviDimension_D4 {b : P.Base} (h : HasCartanType P b (.D 4))
    {Γ : Subgroup (Equiv.Perm b.support)} (hΓ : Γ ≤ matrixSymmetryGroup b.cartanMatrix) (hΓ₃ : 3 ∣ Nat.card Γ) :
    IsGreatest (leviDimension b '' {J | J ≠ univ ∧ ∀ σ ∈ Γ, MapsTo σ J J}) 10 := by
  obtain ⟨(f : b.support ≃ Fin 4), hf⟩ := (hasCartanType_iff b _).1 h
  have hf₀ (i j) : b.cartanMatrix i j = CartanMatrix.D 4 (f i) (f j) :=
    (hf i j).trans (congrFun₂ (DynkinType.cartanMatrix_D 4) _ _)
  have hf' (i j : Fin 4) : CartanMatrix.D 4 i j = b.cartanMatrix (f.symm i) (f.symm j) := by simp [hf₀]
  have ht := DynkinType.isSimplyLaced_D 4
  have hv : (DynkinType.D 4).Valid := DynkinType.valid_D.2 le_rfl
  -- symmetries of the diagram fix the middle node
  have hsymm (σ) (hσ : σ ∈ Γ) : f.permCongr σ 2 = 2 :=
    DynkinType.mem_diagramSymmetry_D4_iff.1 (DynkinType.mem_diagramSymmetry_of_mem_matrixSymmetryGroup hf (hΓ hσ))
  constructor
  · -- all outer nodes
    refine ⟨f.symm '' {k | k ≠ 2}, ⟨fun hJ ↦ ?_, fun σ hσ ↦ ?_⟩, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := hJ.ge (Set.mem_univ (f.symm 2))
      exact hk (f.symm.injective hk')
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨f.permCongr σ k, fun h ↦ hk ((f.permCongr σ).injective (h.trans (hsymm σ hσ).symm)), ?_⟩
      simp [Equiv.permCongr_apply]
    · rw [leviDimension_image_eq h ht hv f.symm hf']
      have hset : {v ∈ (CartanMatrix.D 4).normTwoShell | ∀ k ∉ {k : Fin 4 | k ≠ 2}, v k = 0} =
          {v ∈ (CartanMatrix.D 4).normTwoShell | v 2 = 0} := by
        ext v
        simp
      rw [hset, ncard_normTwoShell_D4]
      decide
  · rintro _ ⟨J, ⟨hJ, hΓJ⟩, rfl⟩
    -- an element of order three, which permutes the outer nodes cyclically
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨σ, hσ⟩, hσ₃⟩ := exists_prime_orderOf_dvd_card' 3 hΓ₃
    rw [Subgroup.orderOf_mk] at hσ₃
    have hs := hsymm σ hσ
    have hs₀ : orderOf (f.permCongr σ) = 3 := (f.permCongrHom.orderOf_eq σ).trans hσ₃
    have hs₃ : f.permCongr σ ^ 3 = 1 := hs₀ ▸ pow_orderOf_eq_one _
    have hs₁ : f.permCongr σ ≠ 1 := fun h ↦ by simp [h] at hs₀
    -- a node that is missing in `J`, and its images
    have hJσ (k : Fin 4) (hk : f.symm k ∉ J) : f.symm (f.permCongr σ k) ∉ J := fun hJ' ↦ hk <| by
      simpa [Equiv.permCongr_apply] using hΓJ σ⁻¹ (inv_mem hσ) hJ'
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem J).1 hJ
    obtain ⟨k, rfl⟩ := f.symm.surjective x
    generalize f.permCongr σ = s at hs hs₃ hs₁ hJσ
    refine (leviDimension_le h ht hv f.symm hf' (T := {k, s k, s (s k)}) ?_).trans ?_
    · rintro _ (rfl | rfl | rfl)
      exacts [hx, hJσ _ hx, hJσ _ (hJσ _ hx)]
    · have hset : {v ∈ (CartanMatrix.D 4).normTwoShell | ∀ j ∈ ({k, s k, s (s k)} : Set (Fin 4)), v j = 0} =
          {v ∈ (CartanMatrix.D 4).normTwoShell | v k = 0 ∧ v (s k) = 0 ∧ v (s (s k)) = 0} := by
        ext v
        simp
      rw [hset, ncard_normTwoShell_D4]
      clear hset hJσ hx
      revert s k
      decide

/-- Let `Γ` be a group of symmetries of a Dynkin diagram of type E₆ or D₄. Assume that `Γ` is not trivial in type E₆ and
that its order is divisible by three in type D₄. Let `d` be the dimension of the Levi subgroup for a proper `Γ`-stable
set of simple roots, and `g ≥ 2`. Then `(g - 1) dim G - g d ≥ 6`. Used for Theorem 15.3. -/
theorem mul_leviDimension_add_six_le {b : P.Base} {Γ : Subgroup (Equiv.Perm b.support)}
    (hΓ : Γ ≤ matrixSymmetryGroup b.cartanMatrix)
    (h : HasCartanType P b .E6 ∧ Γ ≠ ⊥ ∨ HasCartanType P b (.D 4) ∧ 3 ∣ Nat.card Γ) {J : Set b.support}
    (hJ : J ≠ univ) (hΓJ : ∀ σ ∈ Γ, MapsTo σ J J) {g : ℕ} (hg : 2 ≤ g) :
    g * leviDimension b J + 6 ≤ (g - 1) * leviDimension b univ := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rcases h with ⟨h, hΓ'⟩ | ⟨h, hΓ'⟩
  · have h₁ := Nat.mul_le_mul_left (g + 2) ((isGreatest_leviDimension_E6 h hΓ hΓ').2 ⟨J, ⟨hJ, hΓJ⟩, rfl⟩)
    rw [show leviDimension b univ = 78 from leviDimension_univ h DynkinType.valid_E6]
    omega
  · have h₁ := Nat.mul_le_mul_left (g + 2) ((isGreatest_leviDimension_D4 h hΓ hΓ').2 ⟨J, ⟨hJ, hΓJ⟩, rfl⟩)
    rw [show leviDimension b univ = 28 from leviDimension_univ h (DynkinType.valid_D.2 le_rfl)]
    omega

end RootPairing

/-! ### Levi subalgebras -/

section ChevalleyLieAlgebra

open RootPairing TensorProduct

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y] {P : RootPairing ι ℤ X Y}

/-- Let `K` be a field of any characteristic. In the split reductive group over `K` with the root datum `P`, the Lie
algebra of the Levi subgroup for a set `J` of simple roots has as its dimension the rank of the cocharacter lattice `Y`
plus the number of roots in the span of `J`. If the group is semisimple, then the rank of `Y` is the number of simple
roots, and this is `leviDimension b J`. -/
theorem finrank_leviSubalgebra (K : Type*) [Field K] (c : P.ChevalleyConstants) (b : P.Base) (J : Set b.support) :
    finrank K (leviSubalgebra K c b J) = finrank ℤ Y + (leviRoots P b J).ncard := by
  have : IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  let e := ChevalleyLieAlgebra.baseChangeEquiv c K
  -- in coordinates, the Levi subalgebra is a product
  have h : (leviSubalgebra K c b J).toSubmodule =
      ((⊤ : Submodule K (K ⊗[ℤ] Y)).prod (Finsupp.supported K K (leviRoots P b J))).comap e.toLinearMap := by
    ext x
    simp [mem_leviSubalgebra, Finsupp.mem_supported', e]
  have := Fintype.ofFinite (leviRoots P b J)
  change finrank K (leviSubalgebra K c b J).toSubmodule = _
  rw [h, ((e.ofSubmodule' _).trans ((Submodule.prodEquiv _ _).trans
    (Submodule.topEquiv.prodCongr (Finsupp.supportedEquivFinsupp _)))).finrank_eq, finrank_prod, finrank_baseChange,
    finrank_finsupp_self, Set.ncard_eq_toFinset_card', Set.toFinset_card]

end ChevalleyLieAlgebra

section LieAlgebra

open LieAlgebra LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The dimension of a splitting Cartan subalgebra is the number of simple roots. -/
private theorem finrank_cartan (b : (IsKilling.rootSystem H).Base) : finrank K H = #b.support := by
  rw [← Subspace.dual_finrank_eq, finrank_eq_card_basis b.toWeightBasis, Fintype.card_coe]

/-- Let `L` be a semisimple Lie algebra over a field of characteristic zero with a splitting Cartan subalgebra `H`. The
standard Levi subalgebra for a set `J` of simple roots is the sum of `H` and of the root spaces for the roots in the
span of `J`. Its dimension is `leviDimension b J`. -/
theorem finrank_sup_rootSpaceSpan_leviRoots (b : (IsKilling.rootSystem H).Base) (J : Set b.support) :
    finrank K ↥(H.toSubmodule ⊔ (rootSpaceSpan H (leviRoots (IsKilling.rootSystem H) b J)).toSubmodule) =
      leviDimension b J := by
  have hdisj : Disjoint (rootSpace H 0) (rootSpaceSpan H (leviRoots (IsKilling.rootSystem H) b J)) := by
    rw [rootSpaceSpan_eq_iSup]
    exact ((iSupIndep_genWeightSpace K H L).disjoint_biSup (y := {χ | χ ≠ 0}) (by simp)).mono_right
      (iSup_le fun α ↦ le_biSup (fun χ : H → K ↦ genWeightSpace L χ) (H.isNonZero_coe_root α))
  rw [← LieSubmodule.disjoint_toSubmodule, rootSpace_zero_eq K L H, H.coe_toLieSubmodule] at hdisj
  have h := Submodule.finrank_sup_add_finrank_inf_eq H.toSubmodule
    (rootSpaceSpan H (leviRoots (IsKilling.rootSystem H) b J)).toSubmodule
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h
  rw [leviDimension, ← finrank_cartan b, ← finrank_rootSpaceSpan H]
  exact h

/-- The dimension of the whole Lie algebra is `leviDimension b univ`. -/
theorem finrank_eq_leviDimension_univ (b : (IsKilling.rootSystem H).Base) :
    finrank K L = leviDimension b Set.univ := by
  rw [finrank_eq_finrank_cartan_add_card_root H, finrank_cartan b, leviDimension, leviRoots_univ, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The bound of `mul_leviDimension_add_six_le` for a split semisimple Lie algebra `L` of type E₆ or D₄ and its standard
Levi subalgebras `𝔩`: `(g - 1) dim L - g dim 𝔩 ≥ 6` for `g ≥ 2`. Used for Theorem 15.3. -/
theorem mul_finrank_sup_rootSpaceSpan_add_six_le {b : (IsKilling.rootSystem H).Base}
    {Γ : Subgroup (Equiv.Perm b.support)} (hΓ : Γ ≤ matrixSymmetryGroup b.cartanMatrix)
    (h : HasCartanType _ b .E6 ∧ Γ ≠ ⊥ ∨ HasCartanType _ b (.D 4) ∧ 3 ∣ Nat.card Γ) {J : Set b.support}
    (hJ : J ≠ Set.univ) (hΓJ : ∀ σ ∈ Γ, MapsTo σ J J) {g : ℕ} (hg : 2 ≤ g) :
    g * finrank K ↥(H.toSubmodule ⊔ (rootSpaceSpan H (leviRoots (IsKilling.rootSystem H) b J)).toSubmodule) + 6 ≤
      (g - 1) * finrank K L := by
  rw [finrank_sup_rootSpaceSpan_leviRoots, finrank_eq_leviDimension_univ b]
  exact mul_leviDimension_add_six_le hΓ h hJ hΓJ hg

end LieAlgebra

end Functoriality
