/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.RootSpaces.Levi
import Functoriality.Group.RootSpaces.Reflection
import Functoriality.Ported.TauCeti.FiniteReflectionGroup
import Functoriality.Ported.TauCeti.WeylGroupBaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The root datum of a split reductive group

Let `G` be a connected reductive group over a field `k` of arbitrary characteristic, with a split maximal torus `T` of
rank `r`. This file constructs the root datum of `(G, T)`. The character lattice is `ℤ^r = X^*(T)`, the cocharacter
lattice is its dual, paired by `TauCeti.SplitTorus.dotPairing`, and the roots are the nontrivial weights of `T` on the
Lie algebra of `G`.

The coroot of a root `α` is read off from the Weyl group. Over an algebraic closure `K` of `k`, some point of `G`
normalizing `T` acts on the characters by a reflection `χ ↦ χ - ⟨χ, α^∨⟩ • α`
(`Functoriality.exists_reflection_mem_weylGroup`). The Weyl group is finite, and a finite group
contains at most one reflection in a given vector, so this determines `α^∨`, also when the roots do not span the
characters. The axioms of a root datum follow from the finiteness of the Weyl group and its action on the roots
(`RootPairing.ofFiniteReflectionGroup`). The root datum is reduced, because the only multiples of a root `α` that are
roots are `±α` (`Functoriality.eq_or_eq_inv_of_zpow_eq_zpow`).

Conversely, the Weyl group of the root datum is the whole Weyl group `N_G(T)(K) / T(K)` of `T`. That every element of it
is induced by a point over `k` is proved here only for algebraically closed `k`.

This file is adapted from [TauCeti](https://github.com/TauCetiProject/TauCeti), pull request 73168, commit
`cb849ed1db380a286c51552af7a8abd593969466`, file `TauCeti/Algebra/AlgebraicGroup/SplitTorus/RootDatum/Reductive.lean`,
where the characteristic is zero. The construction and its proofs are the original ones, with the facts on root spaces
in every characteristic from `Functoriality.Group.RootSpaces`. A corollary on the points over `k` that normalize `T` is
left out, because it is not used here. The file can be deleted when the project moves to a version of TauCeti with
`TauCeti.SplitMaximalTorus.rootDatum` in every characteristic.

## Main definition

* `SplitMaximalTorus.rootDatum`: the root datum of a reductive group with a split maximal torus.

## Main results

* `SplitMaximalTorus.range_ofAdd_rootDatum_root`: the roots are the nontrivial adjoint weights.
* `SplitMaximalTorus.isReduced_rootDatum`: the root datum is reduced.
* `SplitMaximalTorus.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange` and
  `SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup_baseChange`: the reflections are induced by points normalizing
  the torus over the algebraic closure, and this determines the coroots.
* `SplitMaximalTorus.weylGroup_baseChange_eq_map_weylGroup_rootDatum` and
  `SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum`: the Weyl group of the torus over an algebraic closure, or
  over `k` if `k` is algebraically closed, is that of the root datum.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4.
-/

public section

open CategoryTheory Module TauCeti

namespace Functoriality.SplitMaximalTorus

universe u

noncomputable section

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- Linear automorphisms of the character lattice, as automorphisms of the character group. -/
private abbrev toCharacterAut (r : ℕ) : ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) →*
    MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
  MulDistribMulAction.toMulAut _ _

/-- Written additively, the automorphism of the character group is the given one of the character lattice. -/
private theorem toAdd_toCharacterAut_apply (g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
    (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) : (toCharacterAut r g χ).toAdd = g χ.toAdd :=
  rfl

/-- A linear automorphism of the character lattice is determined by the automorphism of the character group. -/
private theorem toCharacterAut_injective : Function.Injective (toCharacterAut.{u} r) :=
  fun _ _ h ↦ LinearEquiv.ext fun m ↦ Multiplicative.ofAdd.injective (DFunLike.congr_fun h (Multiplicative.ofAdd m))

/-- The Weyl group over the algebraic closure, acting linearly on the character lattice. -/
private def geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Subgroup ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) :=
  (BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
    (T.baseChange (AlgebraicClosure k)).surjective).comap (toCharacterAut r)

/-- Membership in the linear Weyl group is membership of the automorphism of the character group. -/
private theorem mem_geometricWeylGroup (T : SplitMaximalTorus k H r)
    {g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)} :
    g ∈ geometricWeylGroup T ↔ toCharacterAut r g ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  Iff.rfl

/-- The linear Weyl group is finite. -/
private instance finite_geometricWeylGroup (T : SplitMaximalTorus k H r) : Finite (geometricWeylGroup T) :=
  Finite.of_injective (fun g ↦ (⟨_, g.property⟩ :
    BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (T.baseChange (AlgebraicClosure k)).surjective)) fun _ _ h ↦
    Subtype.ext (toCharacterAut_injective (congrArg Subtype.val h))

/-- A Weyl group element acting by the reflection formula is the reflection. -/
private theorem toCharacterAut_reflection_eq {α : ULift.{u} (Fin r) →₀ ℤ} {y : ULift.{u} (Fin r) → ℤ}
    (h : SplitTorus.dotPairing.flip y α = 2) {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - SplitTorus.dotPairing χ y • α) :
    toCharacterAut r (Module.reflection h) = w :=
  MulEquiv.ext fun χ ↦ Multiplicative.toAdd.injective <| by
    rw [toAdd_toCharacterAut_apply, Module.reflection_apply, ← ofAdd_toAdd χ, hw, toAdd_ofAdd, LinearMap.flip_apply]

/-- The roots, as elements of the character lattice written additively. -/
private def rootEmbedding (T : SplitMaximalTorus k H r) :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↪ (ULift.{u} (Fin r) →₀ ℤ) :=
  ⟨fun α ↦ Multiplicative.toAdd α.val, Multiplicative.toAdd.injective.comp Subtype.val_injective⟩

/-- The embedding of the roots is the inclusion, written additively. -/
private theorem rootEmbedding_apply (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) : rootEmbedding T α = Multiplicative.toAdd α.val :=
  rfl

/-- The Weyl group over the algebraic closure permutes the roots. -/
private theorem apply_rootEmbedding_mem_range (T : SplitMaximalTorus k H r) :
    ∀ g ∈ geometricWeylGroup T, ∀ α, g (rootEmbedding T α) ∈ Set.range (rootEmbedding T) := by
  intro g hg α
  have hK := T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)
  exact ⟨⟨toCharacterAut r g α.val, hK.le <|
    (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ _ hg _).mpr (hK.ge α.property)⟩, rfl⟩

/-- There are finitely many roots. -/
private instance finite_nontrivialAdjointWeights (T : SplitMaximalTorus k H r) :
    Finite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype

/-- The reflection of a root, over an algebraically closed field, in the coordinates of the cocharacter lattice. -/
private theorem exists_linearReflection_mem_weylGroup [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y α = 2,
      toCharacterAut r (Module.reflection h) ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  obtain ⟨c, hcα, w, hw, hc⟩ := exists_reflection_mem_weylGroup hH T hα
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right
    (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).surjective c.toIntLinearMap
  have hyc (χ) : SplitTorus.dotPairing.flip y χ = c χ := LinearMap.congr_fun hy χ
  refine ⟨y, (hyc α).trans hcα, ?_⟩
  rwa [toCharacterAut_reflection_eq _ fun χ ↦ by rw [hc, ← hyc, LinearMap.flip_apply]]

/-- The reflection of a root lies in the linear Weyl group. -/
private theorem exists_reflection_mem_geometricWeylGroup
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y (rootEmbedding T α) = 2, Module.reflection h ∈ geometricWeylGroup T :=
  exists_linearReflection_mem_weylGroup (hH.baseChange (K := AlgebraicClosure k)) (T.baseChange (AlgebraicClosure k))
    ((T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)).ge α.property)

/-- The coroot of a root: the linear form of the reflection in this root in the Weyl group. -/
private def corootVector (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ULift.{u} (Fin r) → ℤ :=
  (exists_reflection_mem_geometricWeylGroup hH T α).choose

/-- The pairing of a root with its coroot is two. -/
private theorem dotPairing_corootVector (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    SplitTorus.dotPairing.flip (corootVector hH T α) (rootEmbedding T α) = 2 :=
  (exists_reflection_mem_geometricWeylGroup hH T α).choose_spec.choose

/-- The reflection of a root and its coroot lies in the linear Weyl group. -/
private theorem reflection_corootVector_mem (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Module.reflection (dotPairing_corootVector hH T α) ∈ geometricWeylGroup T :=
  (exists_reflection_mem_geometricWeylGroup hH T α).choose_spec.choose_spec

/-- **The root datum of a reductive group with a split maximal torus** over a field of arbitrary characteristic. The
lattices are the characters and cocharacters of the torus in coordinates, the roots are the nontrivial weights of the
torus on the Lie algebra, and the coroot of `α` is the cocharacter `y` with `⟨α, y⟩ = 2` for which the reflection
`χ ↦ χ - ⟨χ, y⟩ • α` is induced by a point normalizing the torus over the algebraic closure. -/
def rootDatum (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r) :
    RootDatum (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) (ULift.{u} (Fin r) →₀ ℤ)
      (ULift.{u} (Fin r) → ℤ) :=
  RootPairing.ofFiniteReflectionGroup SplitTorus.dotPairing (rootEmbedding T) (corootVector hH T)
    (dotPairing_corootVector hH T)
    (fun α ↦ apply_rootEmbedding_mem_range T _ (reflection_corootVector_mem hH T α))
    (geometricWeylGroup T) (reflection_corootVector_mem hH T)

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)

/-- The pairing of the root datum is the pairing of characters and cocharacters of the torus. -/
@[simp]
theorem rootDatum_toLinearMap : (rootDatum hH T).toLinearMap = SplitTorus.dotPairing := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_toLinearMap]

/-- The roots are the nontrivial weights of the torus on the Lie algebra. -/
@[simp]
theorem rootDatum_root (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (rootDatum hH T).root α = Multiplicative.toAdd α.val := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_root, rootEmbedding_apply]

/-- The set of roots is the set of nontrivial weights of the torus on the Lie algebra. -/
theorem range_ofAdd_rootDatum_root :
    Set.range (fun α ↦ Multiplicative.ofAdd ((rootDatum hH T).root α)) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  simp only [rootDatum_root]
  exact Subtype.range_coe

/-- The reflections of the root datum lie in the linear Weyl group. -/
private theorem reflection_rootDatum_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (rootDatum hH T).reflection α ∈ geometricWeylGroup T := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_reflection]
  exact reflection_corootVector_mem hH T α

/-- Twice a root is not a root, so the root datum is reduced. -/
instance isReduced_rootDatum : (rootDatum hH T).IsReduced := by
  refine (rootDatum hH T).isReduced_of_forall_isIndivisible fun α ↦ RootPairing.isIndivisible_iff.mpr fun β h ↦ ?_
  rw [rootDatum_root, rootDatum_root] at h
  -- if `α = 2β`, then `α = ±β`, and `β` is trivial
  have h' : α.val = β.val ^ (2 : ℤ) := Multiplicative.toAdd.injective (h.trans (toAdd_zpow _ _).symm)
  have hβ := ((Derivation.mem_nontrivialAdjointWeights ..).mp β.property).1
  rcases eq_or_eq_inv_of_zpow_eq_zpow hH T β.property α.property two_ne_zero one_ne_zero
    (by rw [h', zpow_one]) with h₂ | h₂
  · rw [h', zpow_two, mul_eq_left] at h₂
    exact hβ h₂
  · refine hβ ((IsMulTorsionFree.zpow_eq_one_iff_left (n := 3) three_ne_zero).mp ?_)
    rw [h', eq_inv_iff_mul_eq_one] at h₂
    rw [← h₂, ← zpow_add_one]
    norm_num

/-- The action of a reflection of the root datum on the character group is that of the linear reflection. -/
private theorem toMulAut_reflection_rootDatum (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    MulDistribMulAction.toMulAut (rootDatum hH T).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (rootDatum hH T) α) = toCharacterAut r ((rootDatum hH T).reflection α) := by
  rw [← RootPairing.Equiv.reflection_weightEquiv, ← RootPairing.Equiv.weightHom_apply]
  exact MulEquiv.ext fun χ ↦ congrArg Multiplicative.ofAdd
    (RootPairing.Equiv.weightHom_apply_eq_smul (rootDatum hH T) _ χ.toAdd).symm

/-- **The reflections of the root datum are induced by points normalizing the torus**, over the algebraic closure. -/
theorem toMulAut_reflection_rootDatum_mem_weylGroup_baseChange
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    MulDistribMulAction.toMulAut (rootDatum hH T).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (rootDatum hH T) α) ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective := by
  rw [toMulAut_reflection_rootDatum]
  exact reflection_rootDatum_mem_geometricWeylGroup hH T α

/-- A finite group contains at most one reflection in a given root. -/
private theorem coroot'_rootDatum_eq_of_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {f : Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)}
    (hf : f ((rootDatum hH T).root α) = 2) (h : Module.reflection hf ∈ geometricWeylGroup T) :
    (rootDatum hH T).coroot' α = f :=
  Dual.eq_of_reflection_mem (geometricWeylGroup T) ((rootDatum hH T).coroot_root_two α) hf
    (reflection_rootDatum_mem_geometricWeylGroup hH T α) h

/-- **The reflections determine the coroots.** If `⟨α, y⟩ = 2` and the reflection `χ ↦ χ - ⟨χ, y⟩ • α` is induced by a
point normalizing the torus over the algebraic closure, then `y` is the coroot of `α`. -/
theorem coroot_rootDatum_eq_of_mem_weylGroup_baseChange
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {y : ULift.{u} (Fin r) → ℤ}
    (hy : SplitTorus.dotPairing ((rootDatum hH T).root α) y = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (T.baseChange (AlgebraicClosure k)).surjective)
    (h : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd =
      χ - SplitTorus.dotPairing χ y • (rootDatum hH T).root α) :
    (rootDatum hH T).coroot α = y := by
  have hy' : SplitTorus.dotPairing.flip y ((rootDatum hH T).root α) = 2 := (LinearMap.flip_apply ..).trans hy
  refine (LinearMap.IsPerfPair.bijective_right (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).injective ?_
  rw [← coroot'_rootDatum_eq_of_mem_geometricWeylGroup hH T α hy' (by
    rwa [mem_geometricWeylGroup, toCharacterAut_reflection_eq hy' h]), ← rootDatum_toLinearMap hH T]

/-- **The Weyl group over the algebraic closure is the Weyl group of the root datum.** -/
theorem weylGroup_baseChange_eq_map_weylGroup_rootDatum :
    BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective =
      (rootDatum hH T).weylGroup.map (MulDistribMulAction.toMulAut (rootDatum hH T).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have hK := hH.baseChange (K := AlgebraicClosure k)
  have := hK.smooth
  have := hK.geometricallyConnected.connectedSpace
  obtain ⟨b⟩ := (rootDatum hH T).nonempty_base_int
  exact BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) b
    ((T.nontrivialAdjointWeights_baseChange _).trans (range_ofAdd_rootDatum_root hH T).symm)
    (toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hH T)

/-- The Weyl group of the torus over `k` is contained in that over the algebraic closure. -/
private theorem weylGroup_le_weylGroup_baseChange :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  BialgHom.weylGroup_le_weylGroup_of_baseChange _ _ _
    (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure k) T)

/-- **The Weyl group of a maximal torus is the Weyl group of the root datum**, over an algebraically closed field. -/
theorem weylGroup_eq_map_weylGroup_rootDatum [IsAlgClosed k] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      (rootDatum hH T).weylGroup.map (MulDistribMulAction.toMulAut (rootDatum hH T).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨b⟩ := (rootDatum hH T).nonempty_base_int
  refine BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) b
    (range_ofAdd_rootDatum_root hH T).symm fun α ↦ ?_
  -- The reflection found over `k` stays a reflection over the algebraic closure, so by uniqueness it is the reflection
  -- of the root datum.
  obtain ⟨y, hy, hw⟩ : ∃ y, ∃ hy : SplitTorus.dotPairing.flip y ((rootDatum hH T).root α) = 2,
      toCharacterAut r (Module.reflection hy) ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    rw [rootDatum_root]
    exact exists_linearReflection_mem_weylGroup hH T α.property
  have h := coroot'_rootDatum_eq_of_mem_geometricWeylGroup hH T α hy (weylGroup_le_weylGroup_baseChange T hw)
  rw [toMulAut_reflection_rootDatum]
  convert hw using 2
  ext1 χ
  rw [_root_.RootPairing.reflection_apply, Module.reflection_apply, h]

end

end Functoriality.SplitMaximalTorus
