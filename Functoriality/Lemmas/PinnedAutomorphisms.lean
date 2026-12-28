/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Isomorphism
public import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Weights.Root.String

/-!
# An automorphism that fixes a pinning is the identity

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero. A pinning of `G`
consists of a maximal torus `T`, a Borel subgroup that contains `T`, and a generator of the root space of every simple
root. The theorem `eq_refl_of_comapOfIso_eq` says that only the identity of `G` fixes a pinning. So an isomorphism of
connected reductive groups is determined by what it does to a pinning (`comapOfIso_injective`).

*Proof.* Since `G` is connected and the characteristic is zero, it is enough that the differential `D` of the
automorphism is the identity of the Lie algebra. The Lie algebra is the sum of the Lie algebra of `T`, on which `D` is
the identity, and of the root spaces. These are lines, and `D` preserves them.

* On the root space of a simple root `D` is the identity, because it fixes the generator.
* A positive root that is not simple is the sum of two positive roots. The bracket of their root spaces is not zero
  (`lie_ne_zero_of_mem_adjointWeightSpace`). By induction (`isPositiveRoot_induction`) `D` is the identity on the root
  spaces of all positive roots.
* Every other root is the negative of a positive root (`isPositiveRoot_or_neg`). A nonzero vector `x` of its root space
  has a nonzero bracket with a vector `y` of the opposite root space, and `⁅x, y⁆` lies in the Lie algebra of `T`. Since
  `D` multiplies `x` by a number and fixes `y` and `⁅x, y⁆`, the number is `1`.

The two facts about positive roots follow from a theorem of TauCeti: the Borel subgroup is the one defined by a
cocharacter `ψ` of `T` with `⟨α, ψ⟩ ≠ 0` for all roots `α`, and its positive roots are the ones with `⟨α, ψ⟩ > 0`.

In the proof of `lie_ne_zero_of_mem_adjointWeightSpace`, the choice of a tangent vector of `T` on which no root vanishes
and its two properties are adapted from the private lemmas `SplitMaximalTorus.exists_regular` and
`SplitMaximalTorus.isSemisimple_ad` of TauCeti (`TauCeti/Algebra/AlgebraicGroup/Reductive/RootSpace.lean`, commit
`cfcbe3f`, copyright 2026 The Tau Ceti contributors, Apache-2.0).

## References

* B. Conrad, *Reductive group schemes* (2014), Theorem 6.1.17: the isomorphism theorem, over any base.
* M. Demazure, *Groupes réductifs : unicité des groupes épinglés*, SGA 3, Exposé XXIII, Théorème 4.1: the uniqueness
  theorem for pinned reductive groups in general.
* J. E. Humphreys, *Introduction to Lie algebras and representation theory* (1972), §8.4: brackets of root spaces in a
  semisimple Lie algebra.
-/

@[expose] public section

open CategoryTheory Module TauCeti

universe u

namespace Functoriality

/-! ### Brackets of root vectors in a reductive Lie algebra -/

section LieAlgebra

open _root_.LieAlgebra LieModule

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- An eigenvector of `ad t` with a nonzero eigenvalue lies in the derived algebra. -/
theorem mem_derivedSeries_of_lie_eq_smul {t x : L} {a : K} (ha : a ≠ 0) (h : ⁅t, x⁆ = a • x) :
    x ∈ derivedSeries K L 1 := by
  have h₁ : ⁅t, x⁆ ∈ derivedSeries K L 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top t) (LieSubmodule.mem_top x)
  rw [h] at h₁
  simpa [smul_smul, inv_mul_cancel₀ ha] using (derivedSeries K L 1).smul_mem a⁻¹ h₁

/-- **The bracket of two root vectors is not zero if the sum of the roots is a root**, in a reductive Lie algebra `L`.

The roots are not mentioned. Instead there is an element `t` with semisimple `ad t`, and `x`, `y` and `z` are common
eigenvectors of the centralizer of `t`. The eigenvalues of `z` are the sums of those of `x` and `y`, and the three
eigenvalues of `t` are not zero.

*Proof.* The three vectors lie in the derived algebra, which is semisimple. The projection of `t` to it lies in a Cartan
subalgebra `C`. Since `C` commutes with `t`, the three vectors are root vectors for `C`, and the statement is known for
semisimple Lie algebras. -/
theorem lie_ne_zero_of_lie_eq_smul [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [HasCentralRadical K L]
    {t x y z : L} (ht : (ad K L t).IsSemisimple) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a + b ≠ 0) (htx : ⁅t, x⁆ = a • x) (hty : ⁅t, y⁆ = b • y) (htz : ⁅t, z⁆ = (a + b) • z)
    (h : ∀ s : L, ⁅t, s⁆ = 0 → ∃ c d : K, ⁅s, x⁆ = c • x ∧ ⁅s, y⁆ = d • y ∧ ⁅s, z⁆ = (c + d) • z) :
    ⁅x, y⁆ ≠ 0 := by
  obtain ⟨C, hC, htC⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple_ad (isSemisimple_ad_derivedSeriesProj K L ht)
  -- `t` differs from its projection by a central element
  have hact (w : L) : ⁅t, w⁆ = ⁅(derivedSeriesProj K L t : L), w⁆ := by
    conv_lhs => rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L t]
    rw [add_lie, ← lie_skew, (mem_maxTrivSubmodule K L L _).1 (centerDerivedEquiv K L t).1.property, neg_zero,
      zero_add]
  have hcomm (s : C) : ⁅t, ((s : derivedSeries K L 1) : L)⁆ = 0 := by
    rw [hact]
    exact congrArg Subtype.val (LieSubalgebra.lie_eq_zero_of_mem htC s.2)
  choose c d hcx hdy hcz using fun s : C ↦ h _ (hcomm s)
  -- the three vectors as root vectors for `C`
  let x' : derivedSeries K L 1 := ⟨x, mem_derivedSeries_of_lie_eq_smul ha htx⟩
  let y' : derivedSeries K L 1 := ⟨y, mem_derivedSeries_of_lie_eq_smul hb hty⟩
  let z' : derivedSeries K L 1 := ⟨z, mem_derivedSeries_of_lie_eq_smul hab htz⟩
  have hx' : x' ∈ rootSpace C c :=
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun s ↦ Subtype.ext (hcx s))
  have hy' : y' ∈ rootSpace C d :=
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun s ↦ Subtype.ext (hdy s))
  have hz' : z' ∈ rootSpace C (c + d) :=
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun s ↦ Subtype.ext (hcz s))
  have hx₀ : x' ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have hy₀ : y' ≠ 0 := fun h ↦ hy (congrArg Subtype.val h)
  have hz₀ : z' ≠ 0 := fun h ↦ hz (congrArg Subtype.val h)
  let α : Weight K C (derivedSeries K L 1) := ⟨c, fun h ↦ hx₀ ((LieSubmodule.mem_bot _).mp (h.le hx'))⟩
  let β : Weight K C (derivedSeries K L 1) := ⟨d, fun h ↦ hy₀ ((LieSubmodule.mem_bot _).mp (h.le hy'))⟩
  have hα : α.IsNonZero := fun h₀ ↦ by
    have h₁ : c ⟨_, htC⟩ = 0 := congrFun h₀.eq _
    have h₂ := hcx ⟨_, htC⟩
    rw [h₁, zero_smul, ← hact, htx] at h₂
    exact smul_ne_zero ha hx h₂
  have hβ : β.IsNonZero := fun h₀ ↦ by
    have h₁ : d ⟨_, htC⟩ = 0 := congrFun h₀.eq _
    have h₂ := hdy ⟨_, htC⟩
    rw [h₁, zero_smul, ← hact, hty] at h₂
    exact smul_ne_zero hb hy h₂
  have hne := lie_ne_zero_of_mem_rootSpace hα hβ (fun h ↦ hz₀ ((LieSubmodule.mem_bot _).mp (h.le hz'))) hx' hx₀ hy' hy₀
  exact fun h ↦ hne (Subtype.ext h)

end LieAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-! ### Root spaces of a reductive group -/

section RootSpace

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of the product of two characters is the sum of the differentials. -/
private theorem algEquivSelf_apply_single_mul {R X : Type*} [CommRing R] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R)) (x y : X) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R (d (MonoidAlgebra.single (x * y) 1)) =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R (d (MonoidAlgebra.single x 1)) +
        Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) R (d (MonoidAlgebra.single y 1)) := by
  have h (x : X) (m : Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R) : MonoidAlgebra.single x (1 : R) • m = m := by
    rw [Algebra.smul_def, Bialgebra.CounitAlgebra.algebraMap_apply, MonoidAlgebra.counit_single,
      CommSemiring.counit_apply, map_one]
    exact one_mul m
  rw [← map_add, ← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, d.leibniz, one_mul, h, h, add_comm]

/-- **The bracket of two root spaces is not zero if the sum of the roots is a root**, in a reductive group. The group of
characters is written multiplicatively. -/
theorem lie_ne_zero_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α β : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hβ : β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hαβ : α * β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {x y : Dual k (Bialgebra.CotangentSpace k H)} (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α)
    (hx₀ : x ≠ 0) (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom β) (hy₀ : y ≠ 0) : ⁅x, y⁆ ≠ 0 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  let π := T.coordinateMap.hom
  -- a tangent vector `e` of the torus on which no root vanishes
  obtain ⟨e, he⟩ :=
    ((Derivation.finite_nontrivialAdjointWeights π).insert 1).exists_splitTorus_derivation_injOn (K := k)
  have hne {χ} (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) :
      Bialgebra.CounitAlgebra.algEquivSelf k _ k (e (MonoidAlgebra.single χ 1)) ≠ 0 := fun h ↦
    ((Derivation.mem_nontrivialAdjointWeights ..).mp hχ).1 (he (Set.mem_insert_of_mem _ hχ) (Set.mem_insert 1 _)
      (h.trans (Derivation.algEquivSelf_apply_single_one e).symm))
  obtain ⟨z, hz, hz₀⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp hαβ).2
  have hlie (d : Derivation k _ (Bialgebra.CounitAlgebra k _ k)) {χ} {w : Dual k (Bialgebra.CotangentSpace k H)}
      (hw : w ∈ Derivation.adjointWeightSpace π χ) :=
    Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hw
  have hss : (LieAlgebra.ad k (Dual k (Bialgebra.CotangentSpace k H))
      (Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) π e))).IsSemisimple := by
    convert DiagonalizableGroup.isSemisimple_differential (V := Dual k (Bialgebra.CotangentSpace k H)) π e using 1
    ext1 w
    rw [Derivation.differential_adjointComodule, LieAlgebra.ad_apply]
  refine lie_ne_zero_of_lie_eq_smul hss hx₀ hy₀ hz₀ (hne hα) (hne hβ)
    (by rw [← algEquivSelf_apply_single_mul]; exact hne hαβ) (hlie e hx) (hlie e hy)
    (by rw [← algEquivSelf_apply_single_mul]; exact hlie e hz) fun s hs ↦ ?_
  -- what commutes with `e` has weight zero, so it comes from the torus
  have h₁ : s ∈ Derivation.adjointWeightSpace π 1 := by
    rw [Derivation.adjointWeightSpace_eq_weightSpace,
      DiagonalizableGroup.weightSpace_eq_eigenspace_differential_of_injOn _ π e (fun χ hχ ↦ ?_) he
        (Set.mem_insert 1 _), End.mem_eigenspace_iff, Derivation.differential_adjointComodule, hs,
      Derivation.algEquivSelf_apply_single_one, zero_smul]
    rw [Set.mem_insert_iff, not_or] at hχ
    exact (Derivation.adjointWeightSpace_eq_weightSpace π χ).symm.trans
      (Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hχ.1 hχ.2)
  have h₂ := (T.mem_adjointWeightSpace_one_iff hH).mp h₁
  rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at h₂
  obtain ⟨d, hd⟩ := h₂
  obtain rfl : Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) π d) = s := by
    rw [LieEquiv.symm_apply_eq, Derivation.cotangentDualLieEquiv_apply, ← hd, derivationCompLieHom_apply]
  exact ⟨_, _, hlie d hx, hlie d hy, by rw [← algEquivSelf_apply_single_mul]; exact hlie d hz⟩

end RootSpace

omit [IsAlgClosed k] in
/-- The root spaces of a reductive group are lines: a nonzero vector generates its root space. -/
theorem exists_smul_eq_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) (hx₀ : x ≠ 0)
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) : ∃ c : k, c • x = y := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx⟩ (by simpa using hx₀)).mp
    (T.finrank_adjointWeightSpace_eq_one hH hα) ⟨y, hy⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-! ### Positive roots -/

section PositiveRoots

variable {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}

/-- Let `B` be a Borel subgroup that contains the maximal torus `T`. There is a homomorphism `ψ` from the characters of
`T` to `ℤ` that vanishes on no root, such that the positive roots are the roots with `ψ α > 0`. -/
theorem exists_isPositiveRoot_iff_pos (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal) :
    ∃ ψ : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, ∀ α : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        ψ α ≠ 0 ∧ (T.IsPositiveRoot B α ↔ 0 < ψ α) := by
  obtain ⟨ψ, hψ, rfl⟩ := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.mp
    hB).exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBT
  refine ⟨AddMonoidHom.toMultiplicative.symm ψ, fun α hα ↦ ?_⟩
  have h := hψ _ hα
  have h' := T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ (α := α)
  rw [DiagonalizableGroup.pairing_def] at h h'
  exact ⟨h, h'.trans ((and_iff_right hα).trans ⟨fun h₀ ↦ lt_of_le_of_ne h₀ (Ne.symm h), le_of_lt⟩)⟩

/-- For a Borel subgroup that contains the maximal torus, **every root or its negative is positive**. -/
theorem isPositiveRoot_or_neg (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.IsPositiveRoot B α ∨ T.IsPositiveRoot B (-α) := by
  obtain ⟨ψ, hψ⟩ := exists_isPositiveRoot_iff_pos hH hB hBT
  rw [(hψ α hα).2, (hψ (-α) ((T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr hα)).2, map_neg]
  have := (hψ α hα).1
  omega

/-- **Induction on positive roots**: a statement holds for all positive roots if it holds for the simple ones, and for a
positive root `β + γ` whenever it holds for the positive roots `β` and `γ`. -/
theorem isPositiveRoot_induction (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal) {p : (ULift.{u} (Fin r) →₀ ℤ) → Prop}
    (simple : ∀ α, T.IsSimpleRoot B α → p α)
    (add : ∀ β γ, T.IsPositiveRoot B β → T.IsPositiveRoot B γ → T.IsPositiveRoot B (β + γ) → p β → p γ → p (β + γ))
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : p α := by
  obtain ⟨ψ, hψ⟩ := exists_isPositiveRoot_iff_pos hH hB hBT
  have hpos {β} (hβ : T.IsPositiveRoot B β) : 0 < ψ β := (hψ β ((T.isPositiveRoot_iff B β).mp hβ).1).2.mp hβ
  induction hn : (ψ α).toNat using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hs : T.IsSimpleRoot B α
    · exact simple α hs
    · obtain ⟨β, γ, hβ, hγ, rfl⟩ : ∃ β γ, T.IsPositiveRoot B β ∧ T.IsPositiveRoot B γ ∧ α = β + γ := by
        by_contra! h
        exact hs ((T.isSimpleRoot_iff B α).mpr ⟨hα, h⟩)
      have h₁ := hpos hβ
      have h₂ := hpos hγ
      rw [map_add] at hn
      exact add β γ hβ hγ hα (ih _ (by omega) hβ rfl) (ih _ (by omega) hγ rfl)

end PositiveRoots

/-! ### Automorphisms that fix a pinning -/

/-- The differential of a homomorphism of affine groups respects the Lie brackets. -/
theorem dualCotangentMap_lie {R A A' : Type*} [CommRing R] [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A']
    (f : A →ₐc[R] A') (x y : Dual R (Bialgebra.CotangentSpace R A')) :
    Derivation.dualCotangentMap f ⁅x, y⁆ = ⁅Derivation.dualCotangentMap f x, Derivation.dualCotangentMap f y⁆ := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := A) (B := R)).injective
  simp only [Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.cotangentLinearEquiv_bracket,
    ← derivationCompLieHom_apply, LieHom.map_lie]

variable [Algebra.Smooth k H]

/-- The differential of an automorphism that fixes a pinning is the identity. -/
theorem dualCotangentMap_eq_self_of_comapOfIso_eq {P : Pinning k H r} {e : H ≅ H} (he : P.comapOfIso e = P)
    (x : Dual k (Bialgebra.CotangentSpace k H)) : Derivation.dualCotangentMap e.hom.hom x = x := by
  have hH := P.reductive.reductiveCommHopfAlgProperty
  let T := P.torus
  let π := T.coordinateMap.hom
  let D := Derivation.dualCotangentMap e.hom.hom
  have hπ : π.comp e.hom.hom = π := by
    have h : e.hom ≫ T.coordinateMap = T.coordinateMap := by
      rw [← SplitMaximalTorus.comapOfIso_coordinateMap, ← Pinning.comapOfIso_torus, he]
    exact congrArg CommHopfAlgCat.Hom.hom h
  -- the Lie algebra of the torus
  have hone {x} (hx : x ∈ Derivation.adjointWeightSpace π 1) : D x = x := by
    have h := (T.mem_adjointWeightSpace_one_iff hH).mp hx
    rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at h
    obtain ⟨d, hd⟩ := h
    apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
    rw [Derivation.cotangentLinearEquiv_dualCotangentMap, ← hd, derivationCompLieHom_apply]
    refine Derivation.ext fun a ↦ ?_
    rw [derivationComp_apply, derivationComp_apply, derivationComp_apply]
    exact congrArg d (DFunLike.congr_fun hπ a)
  -- the root spaces of the positive roots
  have hpos {α} (hα : T.IsPositiveRoot P.borel α) :
      ∀ y ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd α), D y = y := by
    refine isPositiveRoot_induction hH P.isBorel P.borel_le_torus
      (p := fun α ↦ ∀ y ∈ Derivation.adjointWeightSpace π (Multiplicative.ofAdd α), D y = y) ?_ ?_ hα
    · intro α hα y hy
      have h : D (P.rootVector ⟨α, hα⟩) = P.rootVector ⟨α, hα⟩ :=
        (P.comapOfIso_rootVector e ⟨α, (P.isSimpleRoot_comapOfIso_iff e α).mpr hα⟩).symm.trans
          (Pinning.rootVector_congr he α _ hα)
      have h₀ : P.rootVector ⟨α, hα⟩ ≠ 0 := fun h₀ ↦
        one_ne_zero (α := k) (P.smul_rootVector_injective ⟨α, hα⟩ (by simp only [h₀, smul_zero]))
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_adjointWeightSpace hH T
        ((T.isPositiveRoot_iff _ α).mp ((T.isSimpleRoot_iff _ α).mp hα).1).1 (P.rootVector_mem ⟨α, hα⟩) h₀ hy
      rw [map_smul, h]
    · intro β γ hβ hγ hβγ h₁ h₂ y hy
      have wβ := ((T.isPositiveRoot_iff _ _).mp hβ).1
      have wγ := ((T.isPositiveRoot_iff _ _).mp hγ).1
      have wβγ : Multiplicative.ofAdd β * Multiplicative.ofAdd γ ∈ Derivation.nontrivialAdjointWeights π :=
        ((T.isPositiveRoot_iff _ _).mp hβγ).1
      obtain ⟨x, hx, hx₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp wβ).2
      obtain ⟨z, hz, hz₀⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp wγ).2
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_adjointWeightSpace hH T wβγ
        (Derivation.lie_mem_adjointWeightSpace_mul hx hz)
        (lie_ne_zero_of_mem_adjointWeightSpace hH T wβ wγ wβγ hx hx₀ hz hz₀) hy
      rw [map_smul, dualCotangentMap_lie, h₁ x hx, h₂ z hz]
  -- all weight spaces
  have hall (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
      Derivation.adjointWeightSpace π χ ≤ LinearMap.eqLocus D LinearMap.id := by
    intro x hx
    rw [LinearMap.mem_eqLocus, LinearMap.id_apply]
    by_cases hχ : χ = 1
    · exact hone (hχ ▸ hx)
    by_cases hx₀ : x = 0
    · rw [hx₀, map_zero]
    have hw : χ ∈ Derivation.nontrivialAdjointWeights π :=
      (Derivation.mem_nontrivialAdjointWeights ..).mpr ⟨hχ, fun h ↦ hx₀ ((Submodule.eq_bot_iff _).mp h x hx)⟩
    rcases isPositiveRoot_or_neg hH P.isBorel P.borel_le_torus (α := χ.toAdd) hw with h | h
    · exact hpos h x hx
    · obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH (α := χ.toAdd)
        (fun h ↦ hχ (toAdd_eq_zero.mp h)) hx hx₀
      have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace π 1 := by
        have h₂ : χ * Multiplicative.ofAdd (-χ.toAdd) = 1 := by rw [ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
        exact h₂ ▸ Derivation.lie_mem_adjointWeightSpace_mul hx hy
      have hDx : D x ∈ Derivation.adjointWeightSpace π χ := by
        have h₂ := e.hom.hom.dualCotangentMap_mem_adjointWeightSpace π χ hx
        rwa [hπ] at h₂
      obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_adjointWeightSpace hH T hw hx hx₀ hDx
      have h₂ := hone h₁
      rw [dualCotangentMap_lie, hpos h y hy, ← hc, smul_lie] at h₂
      have h₃ : (c - 1) • ⁅x, y⁆ = 0 := by rw [sub_smul, one_smul, h₂, sub_self]
      rw [← hc, sub_eq_zero.mp ((smul_eq_zero.mp h₃).resolve_right hxy), one_smul]
  have h : (⊤ : Submodule k _) ≤ LinearMap.eqLocus D LinearMap.id := by
    rw [← Derivation.sup_iSup_adjointWeightSpace_eq_top π]
    exact sup_le (hall 1) (iSup₂_le fun χ _ ↦ hall χ)
  exact h Submodule.mem_top

/-- **An automorphism of a connected reductive group that fixes a pinning is the identity.** -/
theorem eq_refl_of_comapOfIso_eq {P : Pinning k H r} {e : H ≅ H} (he : P.comapOfIso e = P) : e = Iso.refl H := by
  have hH := P.reductive.reductiveCommHopfAlgProperty
  refine Iso.ext (CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
    hH.geometricallyConnected _ _ (LieHom.ext fun d ↦ ?_))
  have h := congrArg (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k))
    (dualCotangentMap_eq_self_of_comapOfIso_eq he
      ((Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).symm d))
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply] at h
  rw [derivationCompLieHom_apply, h, Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, derivationCompLieHom_id,
    LieHom.id_apply]

/-- An isomorphism of connected reductive groups is **determined by what it does to a pinning**. -/
theorem comapOfIso_injective {L : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k L] [Algebra.Smooth k L]
    (P : Pinning k L r) : Function.Injective fun e : H ≅ L ↦ P.comapOfIso e := by
  intro e e' (h : P.comapOfIso e = P.comapOfIso e')
  have h₁ : (P.comapOfIso e).comapOfIso (e' ≪≫ e.symm) = P.comapOfIso e := by
    rw [Pinning.comapOfIso_comapOfIso, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, h]
  rw [← Iso.refl_trans e, ← eq_refl_of_comapOfIso_eq h₁, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end Functoriality
