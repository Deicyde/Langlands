/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ParametrizedTorus
public import Functoriality.Lemmas.TorusRootDatum
import Functoriality.Lemmas.PinningRootDatum
import TauCeti.LinearAlgebra.Reflection
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism

/-!
# The root datum of a reductive group is unique up to conjugation

Let `G` be an affine group of finite type over a field, and `T` a maximal torus of `G` with a root datum
(`HasRootDatum`).

* `HasRootDatum.exists_equiv`: the root datum is determined by the torus. An isomorphism of the characters that relates
  two parametrizations of `T` is an isomorphism of the root data. It carries roots to roots, because these are the
  weights on the Lie algebra. It carries coroots to coroots, because the Weyl group is finite, and a finite group
  contains only one reflection in a given root.
* `HasRootDatum.exists_equiv_pointConjugation`: over an algebraically closed field any two root data of `G` with bases
  are isomorphic, by an isomorphism that is induced by conjugation by a point of `G` and that respects the bases. The
  maximal tori are conjugate, and the Weyl group acts transitively on the bases.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv

namespace Functoriality

universe u v w

variable {K H M₁ M₂ : Type u} {ι₁ ι₂ : Type v} {N₁ N₂ : Type w} [Field K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] [AddCommGroup M₁] [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂]
  {π₁ : H →ₐc[K] MonoidAlgebra K (Multiplicative M₁)} {π₂ : H →ₐc[K] MonoidAlgebra K (Multiplicative M₂)}
  {P₁ : RootDatum ι₁ M₁ N₁} {P₂ : RootDatum ι₂ M₂ N₂}

/-- The linear automorphisms of a lattice as automorphisms of the multiplicative group. -/
private def toMulAut (M : Type u) [AddCommGroup M] : (M ≃ₗ[ℤ] M) →* MulAut (Multiplicative M) where
  toFun f := AddEquiv.toMultiplicative f.toAddEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- An automorphism of a lattice is determined by its multiplicative version. -/
private theorem toMulAut_injective (M : Type u) [AddCommGroup M] : Function.Injective (toMulAut M) :=
  fun _ _ h ↦ LinearEquiv.ext fun x ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun h (Multiplicative.ofAdd x))

/-- An isomorphism of the characters that relates two parametrizations of a torus carries roots to roots. -/
private theorem exists_root_eq_iff (h₁ : HasRootDatum π₁ P₁) (h₂ : HasRootDatum π₂ P₂)
    {j : Multiplicative M₁ ≃* Multiplicative M₂} (hj : reindexTorus π₁ j = π₂) (m : Multiplicative M₁) :
    (∃ i, Multiplicative.ofAdd (P₂.root i) = j m) ↔ ∃ i, Multiplicative.ofAdd (P₁.root i) = m := by
  subst hj
  have h := mem_nontrivialAdjointWeights_reindexTorus_iff π₁ j m
  rwa [h₁.nontrivialAdjointWeights_eq, h₂.nontrivialAdjointWeights_eq] at h

/-- An isomorphism of the characters that relates two parametrizations of a torus carries reflections to elements of the
Weyl group. -/
private theorem conj_reflection_mem_weylGroup (h₁ : HasRootDatum π₁ P₁) (h₂ : Function.Surjective π₂)
    {j : Multiplicative M₁ ≃* Multiplicative M₂} (hj : reindexTorus π₁ j = π₂) (i : ι₁) :
    (j.symm.trans (MulDistribMulAction.toMulAut P₁.Aut (Multiplicative M₁)
      (RootPairing.Equiv.reflection P₁ i))).trans j ∈ BialgHom.weylGroup π₂ h₂ := by
  subst hj
  exact conj_mem_weylGroup_reindexTorus h₁.surjective j (h₁.reflection_mem_weylGroup i)

/-- The conjugate of a reflection under an isomorphism of lattices. -/
private theorem reflection_comp_symm_apply (f : M₁ ≃ₗ[ℤ] M₂) (i : ι₁) {a : M₂} (ha : f (P₁.root i) = a)
    (hg : (P₁.coroot' i ∘ₗ f.symm.toLinearMap) a = 2) (x : M₁) :
    Module.reflection hg (f x) = f (P₁.reflection i x) := by
  subst ha
  rw [Module.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul]
  simp

/-- An isomorphism of the characters that relates two parametrizations of a torus carries coroots to coroots, since the
Weyl group is finite and contains only one reflection in a root. -/
private theorem coroot'_eq_of_reindexTorus_eq (h₁ : HasRootDatum π₁ P₁) (h₂ : HasRootDatum π₂ P₂) (f : M₁ ≃ₗ[ℤ] M₂)
    (hj : reindexTorus π₁ (AddEquiv.toMultiplicative f.toAddEquiv) = π₂) {i : ι₁} {i' : ι₂}
    (hi : f (P₁.root i) = P₂.root i') (x : M₁) : P₂.coroot' i' (f x) = P₁.coroot' i x := by
  let W := (BialgHom.weylGroup π₂ h₂.surjective).comap (toMulAut M₂)
  have : Finite W := Finite.of_injective
    (fun w : W ↦ (⟨toMulAut M₂ w, w.2⟩ : BialgHom.weylGroup π₂ h₂.surjective))
    fun w w' h ↦ Subtype.ext (toMulAut_injective M₂ (congrArg Subtype.val h))
  have hg : (P₁.coroot' i ∘ₗ f.symm.toLinearMap) (P₂.root i') = 2 := by
    rw [← hi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact P₁.root_coroot'_eq_pairing i i ▸ P₁.pairing_same i
  have hgW : Module.reflection hg ∈ W := by
    refine Subgroup.mem_comap.mpr ?_
    convert conj_reflection_mem_weylGroup h₁ h₂.surjective hj i using 1
    refine MulEquiv.ext fun m ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, Multiplicative.ofAdd (f x) = m := ⟨f.symm m.toAdd, congrArg _ (f.apply_symm_apply _)⟩
    refine (congrArg Multiplicative.ofAdd (reflection_comp_symm_apply f i hi hg x)).trans ?_
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
    have h₃ : (AddEquiv.toMultiplicative f.toAddEquiv).symm (Multiplicative.ofAdd (f x)) = Multiplicative.ofAdd x :=
      congrArg Multiplicative.ofAdd (f.symm_apply_apply x)
    rw [h₃]
    rfl
  have hW : Module.reflection (P₂.coroot_root_two i') ∈ W := by
    refine Subgroup.mem_comap.mpr ?_
    convert h₂.reflection_mem_weylGroup i' using 1
    exact MulEquiv.ext fun m ↦ rfl
  have h := Module.Dual.eq_of_reflection_mem W (P₂.coroot_root_two i') hg hW hgW
  refine (LinearMap.congr_fun h (f x)).trans ?_
  simp

/-- **The root datum of a maximal torus is unique**: an isomorphism of the characters that relates two parametrizations
of the torus is an isomorphism of the root data. -/
theorem HasRootDatum.exists_equiv (h₁ : HasRootDatum π₁ P₁) (h₂ : HasRootDatum π₂ P₂)
    {j : Multiplicative M₁ ≃* Multiplicative M₂} (hj : reindexTorus π₁ j = π₂) :
    ∃ e : P₁.Equiv P₂, ∀ x, Multiplicative.ofAdd (e.weightEquiv x) = j (Multiplicative.ofAdd x) := by
  let f : M₁ ≃ₗ[ℤ] M₂ := (AddEquiv.toMultiplicative.symm j).toIntLinearEquiv
  have hroots := exists_root_eq_iff h₁ h₂ hj
  choose e he using fun i ↦ (hroots _).mpr ⟨i, rfl⟩
  have he' (i : ι₁) : f (P₁.root i) = P₂.root (e i) := (congrArg Multiplicative.toAdd (he i)).symm
  have hbij : Function.Bijective e := by
    refine ⟨fun i i' hi ↦ P₁.root.injective (f.injective (by rw [he', he', hi])), fun i ↦ ?_⟩
    obtain ⟨m, hm⟩ := j.surjective (Multiplicative.ofAdd (P₂.root i))
    obtain ⟨i', rfl⟩ := (hroots m).mp ⟨i, hm.symm⟩
    exact ⟨i', P₂.root.injective (Multiplicative.ofAdd.injective ((he i').trans hm))⟩
  exact ⟨RootPairing.Equiv.ofWeightEquiv P₁ P₂ f (Equiv.ofBijective e hbij) he'
    fun i ↦ coroot'_eq_of_reindexTorus_eq h₁ h₂ f hj (he' i), fun x ↦ by
      rw [RootPairing.Equiv.weightEquiv_ofWeightEquiv]
      rfl⟩

/-- The elements of the Weyl group of the root datum are induced by points that normalize the torus. -/
theorem HasRootDatum.exists_pointConjugation_of_mem_weylGroup (h : HasRootDatum π₁ P₁) {w : P₁.Aut}
    (hw : w ∈ P₁.weylGroup) : ∃ n : WithConv (H →ₐ[K] K), ∀ x, π₁ (HopfAlgebra.pointConjugationAlgHom n x) =
      MonoidAlgebra.domCongr K K (MulDistribMulAction.toMulAut P₁.Aut (Multiplicative M₁) w) (π₁ x) := by
  have hle : P₁.weylGroup.map (MulDistribMulAction.toMulAut P₁.Aut (Multiplicative M₁)) ≤
      BialgHom.weylGroup π₁ h.surjective := by
    rw [RootPairing.weylGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h.reflection_mem_weylGroup i
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff ..).mp (hle (Subgroup.mem_map_of_mem _ hw))
  exact ⟨g⁻¹, fun x ↦ DFunLike.congr_fun hg x⟩

/-- **Two root data with bases of the same group are conjugate**: over an algebraically closed field there is an
isomorphism of the root data that carries the one base to the other, and it is induced by conjugation by a point. -/
theorem HasRootDatum.exists_equiv_pointConjugation [IsAlgClosed K] (h₁ : HasRootDatum π₁ P₁) (h₂ : HasRootDatum π₂ P₂)
    (b₁ : P₁.Base) (b₂ : P₂.Base) :
    ∃ e : P₁.Equiv P₂, (∀ i, e.indexEquiv i ∈ b₂.support ↔ i ∈ b₁.support) ∧ ∃ g : WithConv (H →ₐ[K] K), ∀ x,
      reindexTorus π₁ (AddEquiv.toMultiplicative e.weightEquiv.toAddEquiv) (HopfAlgebra.pointConjugationAlgHom g x) =
        π₂ x := by
  classical
  have := h₂.finite_index
  obtain ⟨g, j, hj⟩ := exists_reindexTorus_pointConjugation_eq h₁.surjective h₂.surjective h₁.isMaximalTorus
    h₂.isMaximalTorus
  have hc (x : H) : HopfAlgebra.pointConjugationBialgEquiv g x = HopfAlgebra.pointConjugationAlgHom g x :=
    DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) x
  obtain ⟨e, he⟩ := (h₁.comp_bialgEquiv (HopfAlgebra.pointConjugationBialgEquiv g)).exists_equiv h₂ (j := j)
    (BialgHom.ext fun x ↦ (congrArg (reindexTorus π₁ j) (hc x)).trans (hj x))
  -- correct the isomorphism by an element of the Weyl group
  have := b₂.isReduced
  obtain ⟨⟨v, hv⟩, hvb, -⟩ := (b₁.map e).existsUnique_map_eq b₂
  obtain ⟨n, hn⟩ := h₂.exists_pointConjugation_of_mem_weylGroup (inv_mem hv)
  refine ⟨RootPairing.Equiv.comp v e, fun i ↦ ?_, n * g, fun x ↦ ?_⟩
  · have hi : (RootPairing.Equiv.comp v e).indexEquiv i = v.indexEquiv (e.indexEquiv i) := rfl
    rw [hi, ← hvb, RootPairing.Base.mem_support_map_iff, Equiv.symm_apply_apply, RootPairing.Base.support_map_eq,
      Finset.mem_image]
    exact ⟨fun ⟨i', hi', h⟩ ↦ e.indexEquiv.injective h ▸ hi', fun h ↦ ⟨i, h, rfl⟩⟩
  · let u := MulDistribMulAction.toMulAut P₂.Aut (Multiplicative M₂)
    have hJ : AddEquiv.toMultiplicative (RootPairing.Equiv.comp v e).weightEquiv.toAddEquiv = j.trans (u v) :=
      MulEquiv.ext fun m ↦ (congrArg (u v) (he m.toAdd) :)
    rw [hJ, ← reindexTorus_reindexTorus, HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply, reindexTorus_apply,
      hj, hn, ← reindexTorus_apply π₂, ← reindexTorus_apply, reindexTorus_reindexTorus]
    have hrefl : (u v⁻¹).trans (u v) = MulEquiv.refl _ := MulEquiv.ext fun m ↦ smul_inv_smul v m
    rw [hrefl, reindexTorus_apply, MonoidAlgebra.domCongr_refl]
    rfl

end Functoriality
