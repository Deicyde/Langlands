/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ZExtension.RootDatum
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Reflection
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# Morphisms of root data from maps on characters

Let `E → M` be a surjective homomorphism of connected reductive groups with a central torus as kernel. It induces an
injective map `e : X → X'` between the characters of maximal tori, and what one knows about `e` from the groups is the
following: it maps the roots to the roots, the reflections of the two root data lie in finite groups that correspond to
each other under `e`, and `e` is equivariant for the Galois group up to elements of the Weyl group. This file shows that
this is enough for a morphism of root data in the sense of `Functoriality/Group/ZExtension/RootDatum.lean`.

## Main results

* `exists_rootHom_of_reflection_mem`: the coroots are respected.
* `exists_rootHom_comp_eq`: after a change by an element of the Weyl group, the morphism maps a given base to a given
  base, and then it is equivariant for the actions that preserve the bases (`rootHom_comp_eq_of_mem_basedAut`). There is
  only one such morphism (`rootHom_eq_of_support_eq`).
* `rootHom_coweightMap_surjective`, `isRootZExtension_iff_of_exact`: the conditions of a z-extension in terms of an
  exact sequence `0 → X → X' → C → 0`, where `C` stands for the characters of the kernel.
-/

@[expose] public section

open Module Representation

namespace Functoriality

variable {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'}

/-! ### Reflections -/

/-- **Morphisms of root data from maps on characters.** Let `e : X → X'` be an injective map that maps the roots of `P`
onto the roots of `P'`. Let `W` be a finite group of automorphisms of `X` that contains the reflections of `P` and the
restrictions of the reflections of `P'`. Then `e` respects the coroots, so it belongs to a morphism `P.Hom P'`. The
reason is that a finite group contains at most one reflection that maps a given vector to its negative. -/
theorem exists_rootHom_of_reflection_mem {e : X →ₗ[ℤ] X'} (he : Function.Injective e)
    (hroot : e '' Set.range P.root = Set.range P'.root) (W : Subgroup (X ≃ₗ[ℤ] X)) [Finite W]
    (hP : ∀ i, P.reflection i ∈ W) (hP' : ∀ j, ∃ w ∈ W, ∀ x, e (w x) = P'.reflection j (e x)) :
    ∃ f : P.Hom P', f.weightMap = e := by
  have h (i : ι) : ∃ j, P'.root j = e (P.root i) := hroot.le ⟨_, ⟨i, rfl⟩, rfl⟩
  choose j hj using h
  have hbij : Function.Bijective j := by
    refine ⟨fun i i' hi ↦ P.root.injective (he (by rw [← hj, ← hj, hi])), fun i' ↦ ?_⟩
    obtain ⟨-, ⟨i, rfl⟩, hi⟩ := hroot.ge ⟨i', rfl⟩
    exact ⟨i, P'.root.injective ((hj i).trans hi)⟩
  -- the coroots of `P'` restrict to the coroots of `P`
  have hcoroot (i : ι) : P'.coroot' (j i) ∘ₗ e = P.coroot' i := by
    have hf : (P'.coroot' (j i) ∘ₗ e) (P.root i) = 2 := by
      rw [LinearMap.comp_apply, ← hj]
      exact P'.root_coroot'_eq_pairing (j i) (j i) ▸ P'.pairing_same (j i)
    refine Module.Dual.eq_of_reflection_mem W hf (P.coroot_root_two i) ?_ (hP i)
    obtain ⟨w, hw, h⟩ := hP' (j i)
    convert hw
    refine LinearEquiv.ext fun x ↦ he ?_
    rw [h, Module.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul, hj]
    rfl
  refine ⟨{ weightMap := e
            coweightMap := P.flip.toLinearMap.toPerfPair.symm.toLinearMap ∘ₗ e.dualMap ∘ₗ P'.flip.toLinearMap
            indexEquiv := .ofBijective j hbij
            weight_coweight_transpose := ?_
            root_weightMap := ?_
            coroot_coweightMap := ?_ }, rfl⟩
  · ext y x
    simp
  · ext i
    simp [hj]
  · ext i'
    obtain ⟨i, rfl⟩ := hbij.surjective i'
    refine P.flip.toLinearMap.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
    have := LinearMap.congr_fun (hcoroot i) x
    simpa using this

/-! ### Weyl groups -/

/-- A morphism of root data is determined by its map on characters. -/
theorem rootHom_ext_weightMap {f g : P.Hom P'} (h : ∀ x, f.weightMap x = g.weightMap x) : f = g :=
  rootHom_ext <| LinearMap.ext fun y ↦ P.flip.toLinearMap.toPerfPair.injective <| LinearMap.ext fun x ↦ by
    simp [← rootHom_toLinearMap_weightMap, h]

/-- A linear map that vanishes on the roots is invariant under the Weyl group. -/
theorem map_smul_eq_of_mem_weylGroup {C : Type*} [AddCommGroup C] {r : X →ₗ[ℤ] C} (hr : ∀ i, r (P.root i) = 0)
    {w : P.Aut} (hw : w ∈ P.weylGroup) (x : X) : r (w • x) = r x := by
  induction hw using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    rw [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, map_sub, map_smul, hr, smul_zero, sub_zero]
  | one => rw [one_smul]
  | mul w₁ w₂ _ _ h₁ h₂ => rw [mul_smul, h₁, h₂]

/-- The elements of the Weyl group of `P` lift to elements of the Weyl group of `P'`. -/
theorem exists_mem_weylGroup_smul_weightMap (f : P.Hom P') {w : P.Aut} (hw : w ∈ P.weylGroup) :
    ∃ w' ∈ P'.weylGroup, ∀ x, f.weightMap (w • x) = w' • f.weightMap x := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    exact ⟨_, RootPairing.reflection_mem_weylGroup P' (f.indexEquiv i), fun x ↦ f.weightMap_reflection i x⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul w₁ w₂ _ _ h₁ h₂ =>
    obtain ⟨v₁, hv₁, h₁⟩ := h₁
    obtain ⟨v₂, hv₂, h₂⟩ := h₂
    exact ⟨v₁ * v₂, mul_mem hv₁ hv₂, fun x ↦ by rw [mul_smul, h₁, h₂, mul_smul]⟩

/-- The only element of the Weyl group that preserves a base is the identity. -/
private theorem eq_one_of_mem_weylGroup_of_mem_basedAut [Finite ι] [P.IsReduced] (b : P.Base) {g : P.Aut}
    (hg : g ∈ P.weylGroup) (hb : g ∈ b.basedAut) : g = 1 := by
  have h := b.basedPart_coe ⟨g, hb⟩
  rw [MonoidHom.mem_ker.1 (b.ker_basedPart ▸ hg : g ∈ b.basedPart.ker)] at h
  exact congrArg Subtype.val h.symm

/-- **Uniqueness of morphisms that respect the bases.** If two morphisms `P.Hom P'` map the base `b` to the same base
`b'` and differ by an element of the Weyl group of `P'`, then they are equal. -/
theorem rootHom_eq_of_support_eq [Finite ι] [P'.IsReduced] {f f' : P.Hom P'} (b : P.Base) (b' : P'.Base)
    (hf : b'.support = b.support.map f.indexEquiv.toEmbedding)
    (hf' : b'.support = b.support.map f'.indexEquiv.toEmbedding)
    (h : ∃ w ∈ P'.weylGroup, ∀ x, f'.weightMap x = w • f.weightMap x) : f = f' := by
  have : Finite ι' := .of_equiv ι f.indexEquiv
  obtain ⟨w, hw, h⟩ := h
  -- the element `w` maps the simple roots to simple roots
  have hi (i : ι) : w.indexEquiv (f.indexEquiv i) = f'.indexEquiv i := P'.root.injective (by
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, ← f.root_weightMap_apply, ← h, f'.root_weightMap_apply])
  have hwb : w ∈ b'.basedAut := by
    rw [RootPairing.Base.mem_basedAut_iff_forall_mem_support]
    intro j hj
    obtain ⟨i, hib, rfl⟩ := Finset.mem_map.1 (hf ▸ hj)
    rw [hf']
    exact Finset.mem_map.2 ⟨i, hib, (hi i).symm⟩
  exact rootHom_ext_weightMap fun x ↦ by rw [h, eq_one_of_mem_weylGroup_of_mem_basedAut _ hw hwb, one_smul]

/-- Let `b` and `b'` be bases of `P` and `P'`. A morphism `P.Hom P'` with surjective map on cocharacters maps `b` to
`b'` after a change by an element of the Weyl group of `P'`. -/
private theorem exists_rootHomBase_eq [Finite ι] [P.IsReduced] (f : P.Hom P')
    (hf : Function.Surjective f.coweightMap) (b : P.Base) (b' : P'.Base) :
    ∃ (f' : P.Hom P') (hf' : Function.Surjective f'.coweightMap), rootHomBase f' hf' b = b' ∧
      ∃ v ∈ P'.weylGroup, ∀ x, f'.weightMap x = v • f.weightMap x := by
  have : Finite ι' := .of_equiv ι f.indexEquiv
  have : P'.IsReduced := f.isReduced (rootHom_weightMap_injective hf)
  obtain ⟨v, hv, -⟩ := (rootHomBase f hf b).existsUnique_map_eq b'
  refine ⟨(v : P'.Aut).toHom.comp f, hf.comp (v : P'.Aut).coweightEquiv.surjective, ?_, v, v.2, fun x ↦ rfl⟩
  rw [← hv]
  classical
  refine RootPairing.Base.ext ?_
  rw [RootPairing.Base.support_map_eq]
  ext i
  change i ∈ b.support.map ((v : P'.Aut).toHom.comp f).indexEquiv.toEmbedding ↔ _
  simp [← Equiv.eq_symm_apply]

/-- Let `τ` and `τ'` be automorphisms of `P` and `P'` that preserve corresponding bases. If `f` commutes with them up to
an element of the Weyl group, then it commutes with them. -/
private theorem weightMap_smul_of_mem_basedAut [Finite ι] [P.IsReduced] {f : P.Hom P'}
    (hf : Function.Surjective f.coweightMap) (b : P.Base) {τ : P.Aut} {τ' : P'.Aut} (hτ : τ ∈ b.basedAut)
    (hτ' : τ' ∈ (rootHomBase f hf b).basedAut)
    (h : ∃ w ∈ P'.weylGroup, ∀ x, τ' • f.weightMap x = w • f.weightMap (τ • x)) (x : X) :
    f.weightMap (τ • x) = τ' • f.weightMap x := by
  have : Finite ι' := .of_equiv ι f.indexEquiv
  have : P'.IsReduced := f.isReduced (rootHom_weightMap_injective hf)
  obtain ⟨w, hw, h⟩ := h
  -- the element `w` maps the simple roots to simple roots
  have hwb : w ∈ (rootHomBase f hf b).basedAut := by
    rw [RootPairing.Base.mem_basedAut_iff_forall_mem_support] at hτ' ⊢
    intro j hj
    rw [support_rootHomBase, Finset.mem_map_equiv] at hj
    have hi : f.indexEquiv.symm j ∈ (b.support : Set ι) := hj
    rw [← RootPairing.Base.mem_basedAut_iff.1 hτ] at hi
    obtain ⟨i, hi, hij⟩ := hi
    have hj : w.indexEquiv j = τ'.indexEquiv (f.indexEquiv i) := P'.root.injective (by
      rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul,
        ← f.root_weightMap_apply, h, ← RootPairing.Equiv.root_indexEquiv_eq_smul P i τ, f.root_weightMap_apply, hij,
        Equiv.apply_symm_apply])
    rw [hj]
    exact hτ' _ (by simpa using hi)
  rw [h, eq_one_of_mem_weylGroup_of_mem_basedAut _ hw hwb, one_smul]

/-- **Equivariance for actions that preserve the bases.** Let `f : P.Hom P'` be a morphism with surjective map on
cocharacters, and let `b` be a base of `P`. Let `ν` and `ν'` be actions of a group on `P` and `P'` such that `f` is
equivariant up to elements of the Weyl group of `P'`. Let `μ` and `μ'` be actions that preserve the corresponding bases
and differ from `ν` and `ν'` by elements of the Weyl groups. Then `f` is equivariant for `μ` and `μ'`. -/
theorem rootHom_comp_eq_of_mem_basedAut [Finite ι] [P.IsReduced] {Γ : Type*} [Group Γ] {f : P.Hom P'}
    (hf : Function.Surjective f.coweightMap) (b : P.Base) {ν μ : Γ →* P.Aut} {ν' μ' : Γ →* P'.Aut}
    (hν : ∀ σ, ∃ w ∈ P'.weylGroup, ∀ x, ν' σ • f.weightMap x = w • f.weightMap (ν σ • x))
    (hμ : ∀ σ, μ σ ∈ b.basedAut) (hμ' : ∀ σ, μ' σ ∈ (rootHomBase f hf b).basedAut)
    (hw : ∀ σ, ∃ w ∈ P.weylGroup, w * ν σ = μ σ) (hw' : ∀ σ, ∃ w ∈ P'.weylGroup, w * ν' σ = μ' σ) (σ : Γ) :
    f.comp (μ σ).toHom = (μ' σ).toHom.comp f := by
  refine rootHom_ext_weightMap fun x ↦ weightMap_smul_of_mem_basedAut hf b (hμ σ) (hμ' σ) ?_ x
  obtain ⟨w, hw₀, h⟩ := hν σ
  obtain ⟨w₁, hw₁, h₁⟩ := hw σ
  obtain ⟨w₂, hw₂, h₂⟩ := hw' σ
  obtain ⟨w₃, hw₃, h₃⟩ := exists_mem_weylGroup_smul_weightMap f (inv_mem hw₁)
  refine ⟨w₂ * w * w₃, mul_mem (mul_mem hw₂ hw₀) hw₃, fun x ↦ ?_⟩
  have hx : ν σ • x = w₁⁻¹ • μ σ • x := by rw [← h₁, mul_smul, inv_smul_smul]
  rw [← h₂, mul_smul, h, hx, h₃, mul_smul, mul_smul]

/-- **Morphisms that respect the bases.** Let `f₀ : P.Hom P'` be a morphism with surjective map on cocharacters, and let
`b` and `b'` be bases. Let `ν` and `ν'` be actions of a group on `P` and `P'` such that `f₀` is equivariant up to
elements of the Weyl group of `P'`. Let `μ` and `μ'` be actions that preserve the bases and differ from `ν` and `ν'` by
elements of the Weyl groups. Then there is a morphism `f : P.Hom P'` that differs from `f₀` by an element of the Weyl
group, maps `b` to `b'` and is equivariant for `μ` and `μ'`. -/
theorem exists_rootHom_comp_eq [Finite ι] [P.IsReduced] {Γ : Type*} [Group Γ] {f₀ : P.Hom P'}
    (hf₀ : Function.Surjective f₀.coweightMap) (b : P.Base) (b' : P'.Base) {ν μ : Γ →* P.Aut} {ν' μ' : Γ →* P'.Aut}
    (hν : ∀ σ, ∃ w ∈ P'.weylGroup, ∀ x, ν' σ • f₀.weightMap x = w • f₀.weightMap (ν σ • x))
    (hμ : ∀ σ, μ σ ∈ b.basedAut) (hμ' : ∀ σ, μ' σ ∈ b'.basedAut) (hw : ∀ σ, ∃ w ∈ P.weylGroup, w * ν σ = μ σ)
    (hw' : ∀ σ, ∃ w ∈ P'.weylGroup, w * ν' σ = μ' σ) :
    ∃ (f : P.Hom P') (hf : Function.Surjective f.coweightMap), rootHomBase f hf b = b' ∧
      (∃ v ∈ P'.weylGroup, ∀ x, f.weightMap x = v • f₀.weightMap x) ∧
        ∀ σ, f.comp (μ σ).toHom = (μ' σ).toHom.comp f := by
  obtain ⟨f, hf, hb, v, hv, hfv⟩ := exists_rootHomBase_eq f₀ hf₀ b b'
  refine ⟨f, hf, hb, ⟨v, hv, hfv⟩, rootHom_comp_eq_of_mem_basedAut hf b (fun σ ↦ ?_) hμ (hb ▸ hμ') hw hw'⟩
  -- the Weyl group is normal, so `f` is equivariant up to the Weyl group as well
  obtain ⟨w, hw₀, h⟩ := hν σ
  refine ⟨ν' σ * v * (ν' σ)⁻¹ * w * v⁻¹, mul_mem (mul_mem
    ((inferInstance : P'.weylGroup.Normal).conj_mem v hv _) hw₀) (inv_mem hv), fun x ↦ ?_⟩
  simp only [hfv, mul_smul, inv_smul_smul]
  rw [← h, inv_smul_smul]

/-! ### Exact sequences of characters -/

/-- If the map on characters of a morphism of root data is bijective, then the map on cocharacters is bijective. -/
theorem rootHom_coweightMap_bijective {f : P.Hom P'} (hf : Function.Bijective f.weightMap) :
    Function.Bijective f.coweightMap := by
  let e : Y' ≃ₗ[ℤ] Y := (P'.flip.toLinearMap.toPerfPair.trans (LinearEquiv.ofBijective _ hf).dualMap).trans
    P.flip.toLinearMap.toPerfPair.symm
  have he (y : Y') : f.coweightMap y = e y := by
    rw [LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
    exact LinearMap.ext fun x ↦ (rootHom_toLinearMap_weightMap f x y).symm
  exact (funext he : ⇑f.coweightMap = e) ▸ e.bijective

/-- If there is an exact sequence `0 → X → X' → C → 0` with a free abelian group `C`, where the first map is the map on
characters of a morphism of root data, then the map on cocharacters is surjective. -/
theorem rootHom_coweightMap_surjective {f : P.Hom P'} (hf : Function.Injective f.weightMap) {C : Type*} [AddCommGroup C]
    [Module.Projective ℤ C] {r : X' →ₗ[ℤ] C} (hr : Function.Surjective r) (h : Function.Exact f.weightMap r) :
    Function.Surjective f.coweightMap := fun y ↦ by
  -- a functional on `X` extends to `X'`, because the sequence splits
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r .id hr
  obtain ⟨l, hl⟩ : ∃ l, l ∘ₗ f.weightMap = .id := ((h.split_tfae hf hr).out 1 2 rfl rfl).1 ⟨s, hs⟩
  refine ⟨P'.flip.toLinearMap.toPerfPair.symm (P.flip.toLinearMap y ∘ₗ l),
    P.flip.toLinearMap.toPerfPair.injective <| LinearMap.ext fun x ↦ ?_⟩
  have hx : l (f.weightMap x) = x := LinearMap.congr_fun hl x
  simp [← rootHom_toLinearMap_weightMap, hx]

variable {Γ : Type*} [Group Γ] {μ : Γ →* P.Aut} {μ' : Γ →* P'.Aut}

/-- **Z-extensions in terms of characters.** Let `f : P.Hom P'` be an equivariant morphism of root data on lattices of
finite rank. Let `0 → X → X' → C → 0` be an exact sequence of `Γ`-modules whose first map is the map on characters,
where `C` is free. Then `f` is a z-extension if and only if `Γ` permutes a basis of `C` and the quotient of `Y'` by the
subgroup generated by the coroots is torsion-free. For groups, `C` is the character group of the kernel. -/
theorem isRootZExtension_iff_of_exact [Module.Finite ℤ X'] {f : P.Hom P'}
    (hf : ∀ σ, f.comp (μ σ).toHom = (μ' σ).toHom.comp f) (hinj : Function.Injective f.weightMap) {C : Type*}
    [AddCommGroup C] [Module.Free ℤ C] {r : X' →ₗ[ℤ] C} (hr : Function.Surjective r)
    (h : Function.Exact f.weightMap r) {ρ : Representation ℤ Γ C} (hrρ : ∀ σ x, r (μ' σ • x) = ρ σ (r x)) :
    IsRootZExtension f μ μ' ↔ ρ.IsPermutation ∧ Module.IsTorsionFree ℤ (Y' ⧸ P'.corootSpan ℤ) := by
  have hsurj := rootHom_coweightMap_surjective hinj hr h
  have : Module.Finite ℤ C := .of_surjective r hr
  have : Module.IsReflexive ℤ X' := .of_isPerfPair P'.toLinearMap
  have : Module.Finite ℤ Y' := .equiv P'.flip.toLinearMap.toPerfPair.symm
  have : Module.Finite ℤ Y := .of_surjective f.coweightMap hsurj
  have : Module.IsReflexive ℤ Y' := .of_isPerfPair P'.flip.toLinearMap
  -- the restriction of characters identifies `C` with the functionals on the kernel of `Y' → Y`
  have hker : LinearMap.ker r = LinearMap.ker (restrictCharacter f) :=
    (LinearMap.exact_iff.1 h).trans (LinearMap.exact_iff.1 (exact_restrictCharacter hsurj)).symm
  let e : C ≃ₗ[ℤ] Dual ℤ (LinearMap.ker f.coweightMap) := (r.quotKerEquivOfSurjective hr).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((restrictCharacter f).quotKerEquivOfSurjective (restrictCharacter_surjective hsurj)))
  have he (x : X') : e (r x) = restrictCharacter f x := by
    have hx : (r.quotKerEquivOfSurjective hr).symm (r x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [e, LinearEquiv.trans_apply, hx]
    rfl
  -- this is an invariant perfect pairing of `C` with the kernel
  let B : C →ₗ[ℤ] (coweightIntertwiningMap f hf).ker.toSubmodule →ₗ[ℤ] ℤ := e.toLinearMap
  have hB (x : X') (y : (coweightIntertwiningMap f hf).ker.toSubmodule) : B (r x) y = P'.toLinearMap x y :=
    LinearMap.congr_fun (he x) y
  have : B.IsPerfPair := .of_bijective B e.bijective
  have hBρ (σ : Γ) (c : C) (y : (coweightIntertwiningMap f hf).ker.toSubmodule) :
      B (ρ σ c) ((coweightIntertwiningMap f hf).ker.toRepresentation σ y) = B c y := by
    obtain ⟨x, rfl⟩ := hr c
    rw [← hrρ, hB, hB]
    change P'.toLinearMap (μ' σ • x) (P'.dualGaloisRepresentation μ' σ y) = _
    rw [RootPairing.dualGaloisRepresentation_apply_eq_coweightEquiv_symm]
    exact ((μ' σ).toLinearMap_weightEquiv x _).trans (by rw [LinearEquiv.apply_symm_apply])
  exact ⟨fun hfz ↦ ⟨hfz.isPermutation_ker.of_isPerfPair B.flip fun σ y c ↦ hBρ σ c y, hfz.isTorsionFree⟩,
    fun ⟨hρ, htf⟩ ↦ ⟨hf, hsurj, hρ.of_isPerfPair B hBρ, htf⟩⟩

end Functoriality
