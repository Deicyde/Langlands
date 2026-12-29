/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Points of a split maximal torus and of its normalizer

Let `T` be a split maximal torus of a connected reductive group `G` over a field `k`, let `X` be its group of characters
and `N(T)` its normalizer. A point `n` of `N(T)` acts on `X` by an automorphism, `BialgHom.normalizerCharacterHom`. The
automorphisms that occur form the Weyl group `BialgHom.weylGroup`. This file contains the facts about the points of `T`
and `N(T)` that are used for Borel subgroups.

## Main results

* `pointsHom_cocharacter_mem_quotientPointsSubgroup`: the points of a cocharacter of `T` lie in `T`.
* `exists_mapDomain_eq_of_mem_quotientPointsSubgroup_definingIdeal`: every point of `T`, as a closed subgroup of `G`,
  comes from a point of the group algebra of `X`.
* `normalizerCharacterHom_eq_one_iff_mem_quotientPointsSubgroup_definingIdeal`: a point of `N(T)` acts trivially on `X`
  if and only if it lies in `T`, because `T` is its own centralizer.
* `conjugate_eq_conjugate_of_normalizerCharacterHom_eq`: so the conjugate of a closed subgroup `B ⊇ T` by a point of
  `N(T)` depends only on the action of the point on `X`.
* `exists_normalizerPoints_conjugate_eq`: over an algebraically closed field, two Borel subgroups that contain `T` are
  conjugate by a point of `N(T)`. Hence the Weyl group acts transitively on the set of Borel subgroups that contain `T`.
* `exists_conjugate_eq_and_conjugate_eq`: over an algebraically closed field, two pairs of a Borel subgroup and a
  maximal torus in it are conjugate by one point. This holds for every affine group of finite type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 17 and 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11 and 13.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter WithConv

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The points of a cocharacter of a torus lie in the torus. -/
theorem pointsHom_cocharacter_mem_quotientPointsSubgroup (T : SplitMaximalTorus k H r)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) (t : kˣ) :
    pointsHom k (T.coordinateMap.hom.cocharacter ψ) t ∈
      CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  have h : T.coordinateMap.hom.cocharacter ψ x = 0 :=
    T.coordinateMap.hom.ker_le_ker_cocharacter ψ ((T.mem_definingIdeal x).mp hx)
  rw [pointsHom_apply, BialgHom.mapDomain_apply]
  exact (congrArg _ h).trans (map_zero (laurentEval t))

/-- Every point of a split maximal torus, seen in the whole group, comes from a point of the split torus. -/
theorem exists_mapDomain_eq_of_mem_quotientPointsSubgroup_definingIdeal (T : SplitMaximalTorus k H r)
    {t : WithConv (H →ₐ[k] k)}
    (ht : t ∈ CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k)) :
    ∃ t' : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k),
      BialgHom.mapDomain T.coordinateMap.hom t' = t :=
  (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range T.coordinateMap.hom T.surjective (CommAlgCat.of k k)).le
    (T.definingIdeal_eq_kerOfSurjective ▸ ht)

/-- A point of the normalizer of the torus acts trivially on the characters of the torus if and only if it lies in the
torus. -/
theorem normalizerCharacterHom_eq_one_iff_mem_quotientPointsSubgroup_definingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n = 1 ↔
      (n : WithConv (H →ₐ[k] k)) ∈
        CommHopfAlgCat.quotientPointsSubgroup H T.definingIdeal (CommAlgCat.of k k) := by
  rw [← MonoidHom.mem_ker, BialgHom.ker_normalizerCharacterHom, Subgroup.mem_subgroupOf,
    BialgHom.centralizerPointsSubgroup, centralizerHopfIdeal_eq_definingIdeal hH T]
  rfl

/-- Two points of the normalizer of the torus that act in the same way on the characters of the torus conjugate a closed
subgroup that contains the torus into the same closed subgroup. -/
theorem conjugate_eq_conjugate_of_normalizerCharacterHom_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hB : B ≤ T.definingIdeal) {n₁ n₂ : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective}
    (h : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n₁ =
      BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n₂) :
    B.conjugate (n₁ : WithConv (H →ₐ[k] k)) = B.conjugate (n₂ : WithConv (H →ₐ[k] k)) := by
  obtain ⟨t, ht⟩ := exists_mapDomain_eq_of_mem_quotientPointsSubgroup_definingIdeal T
    ((normalizerCharacterHom_eq_one_iff_mem_quotientPointsSubgroup_definingIdeal hH T (n₁⁻¹ * n₂)).mp
      (by rw [map_mul, map_inv, h, inv_mul_cancel]))
  have h₂ : (n₂ : WithConv (H →ₐ[k] k)) = n₁ * BialgHom.mapDomain T.coordinateMap.hom t := by
    rw [ht, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  rw [h₂, HopfIdeal.conjugate_mul, T.conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal t hB]

/-- Over an algebraically closed field, two Borel subgroups that contain the same maximal torus are conjugate by a point
of the normalizer of the torus. -/
theorem exists_normalizerPoints_conjugate_eq (T : SplitMaximalTorus k H r) {B C : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) C) (hBT : B ≤ T.definingIdeal)
    (hCT : C ≤ T.definingIdeal) :
    ∃ n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective, B.conjugate (n : WithConv (H →ₐ[k] k)) = C := by
  obtain ⟨n, hn, h⟩ := T.isMaximalTorus_definingIdeal.exists_mem_stabilizer_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of k H) hB hC hBT hCT
  exact ⟨⟨n, (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
    (T.definingIdeal_eq_kerOfSurjective ▸ MulAction.mem_stabilizer_iff.mp hn)⟩, h⟩

/-- **Conjugacy of pairs.** Let `B` and `C` be Borel subgroups of an affine group over an algebraically closed field,
and let `S` and `T` be maximal tori of the group that lie in `B` and in `C`. Then there is a point that conjugates `B`
to `C` and `S` to `T`. -/
theorem exists_conjugate_eq_and_conjugate_eq {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B C S T : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k H B) (hC : HopfIdeal.IsBorelOverAlgClosed k H C)
    (hS : HopfIdeal.IsMaximalTorus k H.obj S) (hT : HopfIdeal.IsMaximalTorus k H.obj T) (hBS : B ≤ S) (hCT : C ≤ T) :
    ∃ g : WithConv (H →ₐ[k] k), B.conjugate g = C ∧ S.conjugate g = T := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hC
  -- the maximal tori `g S g⁻¹` and `T` of `g B g⁻¹` are conjugate by one of its points `b`
  obtain ⟨b, hb, hbT⟩ := (hS.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hT
    (HopfIdeal.conjugate_mono g hBS) hCT
  exact ⟨b * g, by rw [HopfIdeal.conjugate_mul, HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb],
    by rw [HopfIdeal.conjugate_mul, hbT]⟩

end Functoriality
