/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import Functoriality.Group.RootSpaces.Levi
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Existence of pinnings

Let `G` be a connected reductive group over a field `k` of arbitrary characteristic, let `T` be a split maximal torus of
`G`, and let `B` be a Borel subgroup of `G` that contains `T`. The simple roots of `(T, B)` are nontrivial weights of
`T` on `Lie G`, and their weight spaces are lines (`Functoriality.finrank_adjointWeightSpace_eq_one`). So a pinning of
`G` with torus `T` and Borel subgroup `B` is the same as a choice of a nonzero vector in each simple root space, and in
particular such a pinning exists.

Over an algebraically closed field every reductive group has a split maximal torus, and every split maximal torus lies
in a Borel subgroup, so every reductive group has a pinning.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`, file `TauCeti/Algebra/AlgebraicGroup/Pinning/Existence.lean`, where the
characteristic is zero. The proofs are the original ones, with the dimension of the root spaces in every characteristic
from `Functoriality.Group.RootSpaces.Levi`. One theorem of the original file is not here: that a split maximal torus is
the torus of a pinning holds over every field, and it is `SplitMaximalTorus.exists_pinning_borel_eq_borelOfBase` in
`Functoriality.Group.RootSpaces.Base`. The file can be deleted when the project moves to a version of TauCeti with these
theorems in every characteristic.

The names are the original ones, but in the namespace `Functoriality`. For a split maximal torus `T` the notation
`T.exists_pinning` therefore means the theorem of TauCeti for characteristic zero, and the theorem of this file has to
be written as `SplitMaximalTorus.exists_pinning hH T`.

## Main declarations

* `SplitMaximalTorus.pinningOfRootVector`: the pinning with torus `T`, Borel subgroup `B` and given nonzero vectors in
  the simple root spaces as root vectors, with `SplitMaximalTorus.pinningOfRootVector_rootVector`.
* `SplitMaximalTorus.existsUnique_pinning_rootVector_eq`: nonzero vectors in the simple root spaces of `(T, B)` are the
  root vectors of a unique pinning with torus `T` and Borel subgroup `B`.
* `SplitMaximalTorus.exists_pinning`: every split maximal torus `T` and every Borel subgroup `B ⊇ T` are the torus and
  the Borel subgroup of a pinning.
* `Pinning.exists_nonempty_of_isAlgClosed`: over an algebraically closed field, every reductive group has a pinning.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.6 and §21.1.
-/

public section

open CategoryTheory Module TauCeti

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ}

namespace SplitMaximalTorus

/-- A nonzero vector `x` of the root space of a simple root trivializes it by `c ↦ c • x`. -/
private theorem bijective_toSpanSingleton_of_isSimpleRoot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsSimpleRoot B α)
    {x : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)}
    (hx₀ : x ≠ 0) : Function.Bijective (LinearMap.toSpanSingleton k _ x) :=
  ⟨smul_left_injective k hx₀, (finrank_eq_one_iff_of_ne_zero' _ hx₀).mp
    (finrank_adjointWeightSpace_eq_one hH T ((T.isPositiveRoot_iff B α).mp
      ((T.isSimpleRoot_iff B α).mp hα).1).1)⟩

/-- **The pinning with given root vectors.** Let `T` be a split maximal torus of a reductive group over a field, and let
`B` be a Borel subgroup that contains `T`. If `x α` is a nonzero vector of the root space of `α` for every simple root
`α` of `(T, B)`, this is the pinning with torus `T`, Borel subgroup `B` and root vectors `x α`. The values of `x` at the
other characters of `T` do not matter. -/
noncomputable def pinningOfRootVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal)
    (x : (ULift.{u} (Fin r) →₀ ℤ) → Dual k (Bialgebra.CotangentSpace k H))
    (hx : ∀ α, T.IsSimpleRoot B α →
      x α ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : ∀ α, T.IsSimpleRoot B α → x α ≠ 0) : Pinning k H r where
  reductive := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH
  torus := T
  borel := B
  isBorel := hB
  borel_le_torus := hBT
  rootSpaceEquiv α := LinearEquiv.ofBijective _
    (bijective_toSpanSingleton_of_isSimpleRoot hH T α.property (x := ⟨x α, hx α α.property⟩)
      (by simpa using hx₀ α α.property))

section pinningOfRootVector

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
  (hBT : B ≤ T.definingIdeal)
  (x : (ULift.{u} (Fin r) →₀ ℤ) → Dual k (Bialgebra.CotangentSpace k H))
  (hx : ∀ α, T.IsSimpleRoot B α →
    x α ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
  (hx₀ : ∀ α, T.IsSimpleRoot B α → x α ≠ 0)

/-- The torus of the pinning with given root vectors is the given torus. -/
@[simp]
theorem pinningOfRootVector_torus : (pinningOfRootVector hH T hB hBT x hx hx₀).torus = T :=
  (rfl)

/-- The Borel subgroup of the pinning with given root vectors is the given Borel subgroup. -/
@[simp]
theorem pinningOfRootVector_borel : (pinningOfRootVector hH T hB hBT x hx hx₀).borel = B :=
  (rfl)

/-- The root vectors of the pinning with given root vectors are the given ones. -/
@[simp↓]
theorem pinningOfRootVector_rootVector
    (α : {α // (pinningOfRootVector hH T hB hBT x hx hx₀).torus.IsSimpleRoot
      (pinningOfRootVector hH T hB hBT x hx hx₀).borel α}) :
    (pinningOfRootVector hH T hB hBT x hx hx₀).rootVector α = x α.val := by
  rw [Pinning.rootVector_def]
  -- By definition, the trivialization of `pinningOfRootVector` at `α` sends `c` to `c • x α`.
  exact one_smul k (x α.val)

include hH hB hBT hx hx₀ in
/-- **Nonzero simple root vectors determine a pinning.** Let `T` be a split maximal torus of a reductive group over a
field, and let `B` be a Borel subgroup that contains `T`. If `x α` is a nonzero vector of the root space of `α` for
every simple root `α` of `(T, B)`, then exactly one pinning has torus `T`, Borel subgroup `B` and root vectors `x α`,
namely `Functoriality.SplitMaximalTorus.pinningOfRootVector`. The values of `x` at the other characters of `T` do not
matter. -/
theorem existsUnique_pinning_rootVector_eq :
    ∃! P : Pinning k H r, P.torus = T ∧ P.borel = B ∧
      ∀ α (hα : P.torus.IsSimpleRoot P.borel α), P.rootVector ⟨α, hα⟩ = x α := by
  refine ⟨pinningOfRootVector hH T hB hBT x hx hx₀,
    ⟨pinningOfRootVector_torus .., pinningOfRootVector_borel ..,
      fun α hα ↦ pinningOfRootVector_rootVector hH T hB hBT x hx hx₀ ⟨α, hα⟩⟩, ?_⟩
  rintro Q ⟨hT, hQB, hQ⟩
  exact Pinning.ext_rootVector (by rw [hT, pinningOfRootVector_torus])
    (by rw [hQB, pinningOfRootVector_borel]) fun α hα _ ↦ by
      rw [hQ α hα, pinningOfRootVector_rootVector]

end pinningOfRootVector

/-- **Existence of pinnings.** Every split maximal torus `T` of a reductive group over a field and every Borel subgroup
`B` that contains `T` are the torus and the Borel subgroup of a pinning. -/
theorem exists_pinning (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ P : Pinning k H r, P.torus = T ∧ P.borel = B := by
  have h (α : ULift.{u} (Fin r) →₀ ℤ) : ∃ x : Dual k (Bialgebra.CotangentSpace k H),
      T.IsSimpleRoot B α →
        x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ∧ x ≠ 0 := by
    by_cases hα : T.IsSimpleRoot B α
    · obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        ((Derivation.mem_nontrivialAdjointWeights ..).mp ((T.isPositiveRoot_iff B α).mp
          ((T.isSimpleRoot_iff B α).mp hα).1).1).2
      exact ⟨x, fun _ ↦ ⟨hx, hx₀⟩⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  choose x hx using h
  exact ⟨pinningOfRootVector hH T hB hBT x (fun α hα ↦ (hx α hα).1) fun α hα ↦ (hx α hα).2,
    pinningOfRootVector_torus .., pinningOfRootVector_borel ..⟩

end SplitMaximalTorus

/-- **Every reductive group over an algebraically closed field has a pinning**, whose torus has some rank `r`. -/
theorem Pinning.exists_nonempty_of_isAlgClosed [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    ∃ r : ℕ, Nonempty (Pinning k H r) := by
  obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (H := H)
  obtain ⟨B, hBT, hB⟩ := HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le
    (H := FiniteTypeCommHopfAlgCat.of k H) T.isMaximalTorus_definingIdeal
  obtain ⟨P, -⟩ := SplitMaximalTorus.exists_pinning hH T
    (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.mpr hB) hBT
  exact ⟨r, ⟨P⟩⟩

end Functoriality
