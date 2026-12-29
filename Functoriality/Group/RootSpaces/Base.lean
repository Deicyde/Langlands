/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Ported.TauCeti.SplitRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import Functoriality.Group.RootSpaces.Borel
import Functoriality.Group.RootSpaces.Parabolic
import Functoriality.Ported.TauCeti.PinningExistence
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Borel subgroups that contain a split maximal torus, and bases of the root datum

Let `G` be a connected reductive group over a field `k` of arbitrary characteristic, and let `T` be a split maximal
torus with root datum `P = SplitMaximalTorus.rootDatum hH T`. The Borel subgroups of `G` over `k` that contain `T`
correspond to the bases of `P`.

* For a base `b` let `borelOfBase hH T b` be the dynamic parabolic subgroup `P(2ρ^∨)` of the sum `2ρ^∨` of the positive
  coroots of `b`. It is a Borel subgroup over `k` that contains `T` (`isBorelOver_borelOfBase`,
  `borelOfBase_le_definingIdeal`).
* The positive roots of `(T, borelOfBase hH T b)`, that is, the roots whose root space lies in the Lie algebra of the
  Borel subgroup, are the positive roots of `b` (`isPositiveRoot_borelOfBase_iff`), and the simple roots in the sense of
  `TauCeti.SplitMaximalTorus.IsSimpleRoot` are those of `b` (`isSimpleRoot_borelOfBase_iff`).
* For every Borel subgroup `B` over `k` that contains `T` there is exactly one base `b` with `borelOfBase hH T b = B`
  (`existsUnique_borelOfBase_eq`).

So `T` is contained in a Borel subgroup over `k`, and `G` has a pinning with the torus `T`
(`exists_pinning_borel_eq_borelOfBase`). The field need not be algebraically closed for this.

As an example, for the diagonal torus of `GL₂` and the base that consists of the root `e₁ - e₂` of the upper triangular
matrices, `2ρ^∨` is `t ↦ diag(t, t⁻¹)`, the limit of `2ρ^∨(t) g 2ρ^∨(t)⁻¹` for `t → 0` exists exactly for the upper
triangular matrices `g`, and `borelOfBase` is the group of these. So the positive roots are those with a *positive*
pairing with `2ρ^∨`, both here and in `TauCeti.SplitMaximalTorus.IsPositiveRoot`.

## Regular cocharacters

A cocharacter `ψ` of `T` is regular if `⟨α, ψ⟩ ≠ 0` for every root `α`. For a regular `ψ` the group `P(ψ)` is a Borel
subgroup over `k` (`isBorelOver_parabolicDefiningHopfIdeal_cocharacter`). It is the Borel subgroup of the base whose
positive roots are the roots `α` with `⟨α, ψ⟩ > 0` (`exists_borelOfBase_eq_parabolicDefiningHopfIdeal_cocharacter`).
There is such a base for every linear form on the characters that is not zero on any root
(`RootPairing.exists_base_forall_isPos_iff`).

Let `B` be a Borel subgroup over `k` that contains `T`. Over an algebraic closure of `k` it is `P(ψ)` for a regular `ψ`
(`Functoriality.exists_eq_parabolicDefiningHopfIdeal_cocharacter`). The cocharacters of the split torus `T` do not
change under the extension of the field, so `ψ` is defined over `k`, and `B = P(ψ)` already over `k`. A base is
determined by its simple roots, so the base of `B` is unique.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§21.d and 21.h.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.2.
-/

@[expose] public section

open CategoryTheory TauCeti

universe u

namespace Functoriality

/-! ### The base of a linear form -/

/-- **The base of a linear form.** Let `P` be a finite reduced integral root datum, and let `f` be a linear form on the
characters with `f α ≠ 0` for every root `α`. Then there is a base whose positive roots are the roots `α` with
`f α > 0`. The roots need not span the characters. -/
theorem _root_.RootPairing.exists_base_forall_isPos_iff {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ Y] (P : RootPairing ι ℤ X Y) [P.IsReduced] (f : X →+ ℤ) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.Base, ∀ i, b.IsPos i ↔ 0 < f (P.root i) := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  have : (P.baseChange ℚ).IsReduced := P.isReduced_baseChange_of_charZero ℚ
  -- the roots form a root system in the vector space over `ℚ` that they span, and `f` extends to this space
  let Q := (P.baseChange ℚ).restrictScalars' ℚ
  let g : Module.Dual ℚ (Submodule.span ℚ (Set.range (P.baseChange ℚ).root)) :=
    (Algebra.TensorProduct.rid ℤ ℚ ℚ).toLinearMap ∘ₗ f.toIntLinearMap.baseChange ℚ ∘ₗ Submodule.subtype _
  have hg (i) : g (Q.root i) = f (P.root i) := by simp [g, Q]
  obtain ⟨b, hb⟩ := Q.exists_base_indivisible_forall_pos_iff g fun i ↦ by rw [hg]; exact_mod_cast hf i
  -- all roots are indivisible, and the bijection of the indices preserves the pairings, so it carries `b` to a base
  have : HasUniqueDiv (Submodule.span ℚ (Set.range (P.baseChange ℚ).root)) := .of_module_rat _
  let e : {i // Q.IsIndivisible i} ≃ ι := Equiv.subtypeUnivEquiv Q.isIndivisible_of_isReduced
  have he (i j) : P.pairingIn ℤ (e i) (e j) = Q.indivisible.pairingIn ℤ i j := by
    rw [RootPairing.indivisible_pairingIn, RootPairing.restrictScalars'_pairingIn, RootPairing.baseChange_pairingIn]
    rfl
  refine ⟨b.mapOfPairingIn e he, fun i ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [RootPairing.Base.isPos_mapOfPairingIn_iff, RootPairing.Base.isPos_iff_root_mem_closure,
    RootPairing.indivisible_root, ← hb, hg]
  exact Int.cast_pos

namespace SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-! ### The groups `P(ψ)` over a field -/

/-- The homomorphism of group algebras given by a cocharacter `ψ` of a diagonalizable group commutes with the extension
of the field. -/
private theorem mapAlgHom_cocharacter_id {X : Type*} [CommGroup X] (ψ : X →* Multiplicative ℤ) (K : Type u) [Field K]
    [Algebra k K] (y : MonoidAlgebra k X) :
    AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k K) ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ y) =
      (BialgHom.id K (MonoidAlgebra K X)).cocharacter ψ (MonoidAlgebra.mapAlgHom X (Algebra.ofId k K) y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single χ a => simp [BialgHom.cocharacter_id_single]

/-- The formation of the cocharacter of `G` that belongs to a cocharacter `ψ` of the split maximal torus commutes with
the extension of the field. -/
theorem baseChangeCocharacter_cocharacter (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (K : Type u) [Field K] [Algebra k K] :
    (T.coordinateMap.hom.cocharacter ψ).baseChangeCocharacter K = (T.baseChange K).coordinateMap.hom.cocharacter ψ := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)
  rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
  refine congrArg (s • ·) ?_
  refine ((T.coordinateMap.hom.cocharacter ψ).baseChangeCocharacter_tmul K 1 x).trans ?_
  rw [one_smul, ← T.coordinateMap.hom.cocharacter_id_comp ψ, ← (T.baseChange K).coordinateMap.hom.cocharacter_id_comp ψ]
  refine (mapAlgHom_cocharacter_id ψ K (T.coordinateMap.hom x)).trans ?_
  exact congrArg _ (T.baseChange_coordinateMap_hom_one_tmul K x).symm

/-- The formation of the group `P(ψ)` of a cocharacter `ψ` of the split maximal torus commutes with the extension of the
field. -/
theorem baseChangeHopfIdeal_parabolicDefiningHopfIdeal_cocharacter (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (K : Type u) [Field K] [Algebra k K] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) =
      Cocharacter.parabolicDefiningHopfIdeal ((T.baseChange K).coordinateMap.hom.cocharacter ψ) := by
  rw [← baseChangeCocharacter_cocharacter]
  exact Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal _

/-- If `⟨α, ψ⟩ ≠ 0` for every root `α` of a connected reductive group over a field `k`, then the group `P(ψ)` is a Borel
subgroup over `k`. -/
theorem isBorelOver_parabolicDefiningHopfIdeal_cocharacter
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) :
    (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).IsBorelOver k H := by
  let K := AlgebraicClosure k
  refine HopfIdeal.isBorelOver_iff_isBorel.mpr ((HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange k H _).mpr ?_)
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal_cocharacter]
  exact isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter (hH.baseChange (K := K)) (T.baseChange K)
    fun α hα ↦ hψ α (by rwa [T.nontrivialAdjointWeights_baseChange K] at hα)

/-! ### The Borel subgroup of a base -/

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)

/-- A split maximal torus has only finitely many roots. -/
instance finite_nontrivialAdjointWeights (T : SplitMaximalTorus k H r) :
    Finite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype

/-- The root with the index `α`, written multiplicatively, is the character `α`. -/
theorem ofAdd_rootDatum_root (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Multiplicative.ofAdd ((rootDatum hH T).root α) = α.val := by
  rw [rootDatum_root]
  rfl

/-- The **Borel subgroup of a base** `b` of the root datum of `(G, T)`: the dynamic parabolic subgroup of the sum of the
positive coroots. -/
noncomputable def borelOfBase (b : (rootDatum hH T).Base) : HopfIdeal k H :=
  Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ((rootDatum hH T).twoWeylCocharacter b))

variable (b : (rootDatum hH T).Base)

/-- The Borel subgroup of a base contains the torus. -/
theorem borelOfBase_le_definingIdeal : borelOfBase hH T b ≤ T.definingIdeal :=
  parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal T _

/-- The Borel subgroup of a base is a Borel subgroup over `k`. -/
theorem isBorelOver_borelOfBase : (borelOfBase hH T b).IsBorelOver k H := by
  refine isBorelOver_parabolicDefiningHopfIdeal_cocharacter hH T fun α hα ↦ ?_
  have h := (rootDatum hH T).pairing_ofAdd_root_twoWeylCocharacter_ne_zero b ⟨α, hα⟩
  rwa [ofAdd_rootDatum_root] at h

/-- A root is positive if and only if its pairing with `2ρ^∨` is not negative. -/
private theorem pairing_twoWeylCocharacter_nonneg_iff (i : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    0 ≤ DiagonalizableGroup.pairing (Multiplicative.ofAdd ((rootDatum hH T).root i))
      ((rootDatum hH T).twoWeylCocharacter b) ↔ b.IsPos i := by
  rw [RootPairing.pairing_ofAdd_root_twoWeylCocharacter, RootPairing.Base.isPos_iff']
  lia

/-- The positive roots of the Borel subgroup of a base are the positive roots of the base. -/
theorem isPositiveRoot_borelOfBase_iff {χ : ULift.{u} (Fin r) →₀ ℤ} :
    T.IsPositiveRoot (borelOfBase hH T b) χ ↔ ∃ i, b.IsPos i ∧ (rootDatum hH T).root i = χ := by
  rw [borelOfBase, SplitMaximalTorus.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : (rootDatum hH T).root ⟨_, h₁⟩ = χ := by
      rw [rootDatum_root]
      rfl
    exact ⟨⟨_, h₁⟩, (pairing_twoWeylCocharacter_nonneg_iff hH T b _).1 (by rwa [h]), h⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by simpa only [ofAdd_rootDatum_root] using i.2, (pairing_twoWeylCocharacter_nonneg_iff hH T b i).2 hi⟩

/-- The simple roots of the Borel subgroup of a base are the simple roots of the base. -/
theorem isSimpleRoot_borelOfBase_iff {χ : ULift.{u} (Fin r) →₀ ℤ} :
    T.IsSimpleRoot (borelOfBase hH T b) χ ↔ ∃ i ∈ b.support, (rootDatum hH T).root i = χ := by
  -- on both sides the simple roots are the positive roots that are not the sum of two positive roots
  simp only [SplitMaximalTorus.isSimpleRoot_iff, isPositiveRoot_borelOfBase_iff,
    mem_support_iff_isPos_and_forall_ne_add]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    exact ⟨i, ⟨hi, fun j k hj hk ↦ h _ _ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩⟩, rfl⟩
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    refine ⟨⟨i, hi, rfl⟩, ?_⟩
    rintro _ _ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
    exact h j k hj hk

/-- Different bases have different Borel subgroups. -/
theorem borelOfBase_injective : Function.Injective (borelOfBase hH T) := by
  have key (b : (rootDatum hH T).Base) (i) :
      i ∈ b.support ↔ T.IsSimpleRoot (borelOfBase hH T b) ((rootDatum hH T).root i) := by
    rw [isSimpleRoot_borelOfBase_iff]
    exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨j, hj, h⟩ ↦ (rootDatum hH T).root.injective h ▸ hj⟩
  intro b b' h
  ext i
  rw [key, key, h]

/-- If `⟨α, ψ⟩ ≠ 0` for every root `α`, then the group `P(ψ)` is the Borel subgroup of a base. The positive roots of
this base are the roots `α` with `⟨α, ψ⟩ > 0`. -/
theorem exists_borelOfBase_eq_parabolicDefiningHopfIdeal_cocharacter
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) :
    ∃ b : (rootDatum hH T).Base,
      (∀ α, b.IsPos α ↔ 0 < DiagonalizableGroup.pairing α.val ψ) ∧
        borelOfBase hH T b = Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  let f : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ := AddMonoidHom.toMultiplicative.symm ψ
  have hf (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      f ((rootDatum hH T).root α) = DiagonalizableGroup.pairing α.val ψ := by
    rw [rootDatum_root, DiagonalizableGroup.pairing_def]
    rfl
  obtain ⟨b, hb⟩ := (rootDatum hH T).exists_base_forall_isPos_iff f fun α ↦ by rw [hf]; exact hψ _ α.2
  simp only [hf] at hb
  -- the same roots have a nonnegative pairing with `ψ` and with `2ρ^∨`
  have h {α} (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      0 ≤ DiagonalizableGroup.pairing α ((rootDatum hH T).twoWeylCocharacter b) ↔
        0 ≤ DiagonalizableGroup.pairing α ψ := by
    have h₁ := pairing_twoWeylCocharacter_nonneg_iff hH T b ⟨α, hα⟩
    rw [ofAdd_rootDatum_root, hb] at h₁
    exact h₁.trans ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hψ α hα).symm⟩
  exact ⟨b, hb, le_antisymm
    ((BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H) ..).mpr
      fun α hα ↦ (h hα).mpr)
    ((BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H) ..).mpr
      fun α hα ↦ (h hα).mp)⟩

/-- **Every Borel subgroup over `k` that contains the split maximal torus `T` is the Borel subgroup of exactly one
base** of the root datum. -/
theorem existsUnique_borelOfBase_eq {B : HopfIdeal k H} (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal) :
    ∃! b : (rootDatum hH T).Base, borelOfBase hH T b = B := by
  let K := AlgebraicClosure k
  -- over the algebraic closure `B` is `P(ψ)` for a cocharacter `ψ` with `⟨α, ψ⟩ ≠ 0` for every root `α`
  obtain ⟨ψ, hψ, hψB⟩ := exists_eq_parabolicDefiningHopfIdeal_cocharacter (hH.baseChange (K := K)) (T.baseChange K)
    (hB.geometricFiber K) (by rw [T.definingIdeal_baseChange K]; exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT)
  -- so this holds over `k`
  rw [T.nontrivialAdjointWeights_baseChange K] at hψ
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal_cocharacter] at hψB
  obtain ⟨b, -, hb⟩ := exists_borelOfBase_eq_parabolicDefiningHopfIdeal_cocharacter hH T hψ
  have h : borelOfBase hH T b = B := hb.trans (CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) hψB.symm)
  exact ⟨b, h, fun b' hb' ↦ borelOfBase_injective hH T (hb'.trans h.symm)⟩

/-- **Every split maximal torus is the torus of a pinning**, over every field. The Borel subgroup of the pinning can be
that of any base of the root datum. There is a base by `RootPairing.nonempty_base_int`. -/
theorem exists_pinning_borel_eq_borelOfBase [Algebra.Smooth k H] :
    ∃ P : Pinning k H r, P.torus = T ∧ P.borel = borelOfBase hH T b :=
  exists_pinning hH T (isBorelOver_borelOfBase hH T b) (borelOfBase_le_definingIdeal hH T b)

end SplitMaximalTorus

end Functoriality
