/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
import TauCeti.RingTheory.Noetherian.Hopfian

/-!
# Weights and Weyl groups along a central extension

Let `f : E → M` be a homomorphism of affine groups over a field `k`, and let `T ⊆ E` and `S ⊆ M` be closed subgroups
that are tori. Let `K` be an extension of `k` over which the tori split. Assume that for a point `g` of `E` over `K` the
group `g T g⁻¹` is the inverse image of `S` under `f`. Then `t ↦ f (g t g⁻¹)` is a surjective homomorphism `T → S`
over `K`. This file compares the characters of `T` and of `S` along this homomorphism `ψ`. Since `ψ` is defined over
`K` only, it need not commute with the Galois action on characters, but it does so up to the Weyl group of `T`.

This is the algebra behind `Functoriality/Group/ZExtension/MaximalTorus.lean`, where `f` is a central extension of `M`
by a torus, and `T` and `S` are maximal tori over an algebraic closure. All groups are given by their coordinate Hopf
algebras, so the arrows are reversed: `f` is a map `φ : A → B` with `A = O(M)` and `B = O(E)`, the subgroups are
surjections `q₀ : A → S` and `q : B → T`, and `ψ` is a map from the coordinate ring of `S` to the one of `T`. The
automorphism `x ↦ g x g⁻¹` of `E` is TauCeti's `HopfAlgebra.pointConjugationAlgHom g`.

## Main results

* `nontrivialAdjointWeights_comp_of_isCentral`: the nontrivial weights of a diagonalizable group on the Lie algebra do
  not change along a surjective homomorphism with smooth central kernel.
* `mem_weylGroup_of_comp_eq`: for `g = 1` and tori that are split over `k`, an automorphism of the characters of `T`
  that is induced by a normalizing point of `E` over `k` restricts to one of the characters of `S` that is induced by a
  normalizing point of `M` over `k`.
* `exists_injective_bialgHom`: the homomorphism `ψ : T → S` is surjective.
* `nontrivialAdjointWeights_eq_image_mapGroupLike`: if `f` is surjective with smooth central kernel, the nontrivial
  weights of `T` are the images of those of `S`.
* `exists_mem_weylGroup_mapGroupLike_eq`: an automorphism of `T` that is induced by a normalizing point of `E` induces
  one of `S`, and this is induced by a normalizing point of `M`.
* `exists_mem_weylGroup_smul_mapGroupLike_eq`: the map on characters commutes with an automorphism of `K` over `k` up to
  an automorphism of `T` that is induced by a normalizing point of `E`.
* `exists_mem_weylGroup_mapGroupLike_eq_apply`, `exists_mapGroupLike_eq_of_mem_weylGroup`: the choice of the point `g`
  changes the map on characters exactly by such automorphisms.
* `exists_isShortExact_bialgHom`: if `N` is the kernel of `f` and central, then `N ⊆ T`, and `1 → N → T → S → 1` is
  exact.
-/

@[expose] public section

open CategoryTheory TauCeti
open Derivation HopfAlgebra TensorProduct WithConv

namespace Functoriality

universe u

/-! ### Homomorphisms that vanish on a kernel -/

section

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [HopfAlgebra R A] [HopfAlgebra R B]
  [HopfAlgebra R C]

/-- A homomorphism of Hopf algebras that vanishes on the kernel of a surjective homomorphism factors through it. -/
theorem exists_bialgHom_forall_eq {q : A →ₐc[R] B} (hq : Function.Surjective q) (f : A →ₐc[R] C)
    (h : ∀ x, q x = 0 → f x = 0) : ∃ g : B →ₐc[R] C, ∀ x, g (q x) = f x := by
  let g : B →ₐ[R] C := AlgHom.liftOfSurjective q.toAlgHom hq f.toAlgHom fun x hx ↦ h x hx
  have hg (x : A) : g (q x) = f x := AlgHom.liftOfSurjective_apply _ _ _ _ x
  refine ⟨BialgHom.ofAlgHom g ?_ ?_, hg⟩
  · refine AlgHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hq y
    simp [hg]
  · refine AlgHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hq y
    have hgq (z : A ⊗[R] A) : Algebra.TensorProduct.map g g (TensorProduct.map (q : A →ₗ[R] B) (q : A →ₗ[R] B) z) =
        TensorProduct.map (f : A →ₗ[R] C) (f : A →ₗ[R] C) z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [hg]
      | add a b ha hb => simp only [map_add, ha, hb]
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hg]
    rw [← CoalgHomClass.map_comp_comul_apply q, ← CoalgHomClass.map_comp_comul_apply f]
    exact hgq _

end

/-! ### Weights on the Lie algebra -/

section

variable {k : Type u} [Field k] {Q G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k Q] [Algebra.FiniteType k G]
  {X X₀ : Type u} [CommGroup X] [CommGroup X₀]

/-- **Weights and central extensions.** Let `G → Q` be a surjective homomorphism of affine groups with a smooth central
kernel. Then a diagonalizable group that maps to `G` has the same nontrivial weights on the Lie algebras of `G` and of
`Q`. -/
theorem nontrivialAdjointWeights_comp_of_isCentral {p : Q ⟶ G} (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hc : (CommHopfAlgCat.kernelHopfIdeal p).IsCentral)
    (hs : Algebra.Smooth k (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p)))
    (π : G →ₐc[k] MonoidAlgebra k X) :
    nontrivialAdjointWeights (π.comp p.hom) = nontrivialAdjointWeights π := by
  refine (CommHopfAlgCat.nontrivialAdjointWeights_subset_comp_of_isCentral_kernel p hc π).antisymm' fun α hα ↦ ?_
  rw [mem_nontrivialAdjointWeights] at hα ⊢
  refine ⟨hα.1, fun h ↦ hα.2 ?_⟩
  -- the differential of `G → Q` is surjective
  have hsurj : Function.Surjective (dualCotangentMap p.hom) := by
    rw [dualCotangentMap_eq_dualMap, LinearMap.dualMap_surjective_iff]
    exact (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p hp).cotangentSpaceMap_injective_of_smooth
  -- if `α` is not a weight on the Lie algebra of `G`, the other weight spaces generate both Lie algebras
  have htop := (iSup_adjointWeightSpace_eq_top_iff π (· ≠ α)).2 fun β hβ ↦ by rwa [not_not.1 hβ]
  refine (iSup_adjointWeightSpace_eq_top_iff (π.comp p.hom) (· ≠ α)).1 (top_le_iff.1 ?_) α (by simp)
  rw [← LinearMap.range_eq_top.2 hsurj, LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
  refine iSup_mono fun β ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_mono fun hβ ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact p.hom.dualCotangentMap_mem_adjointWeightSpace π β hx

/-- Let `D(X) → D(X₀)` be a surjective homomorphism of diagonalizable groups, given by an injective map `e : X₀ → X` on
characters. The nontrivial weights of `D(X)` for a homomorphism `D(X) → D(X₀) → G` are the images of those of `D(X₀)`
under `e`. -/
theorem nontrivialAdjointWeights_mapDomain (π : Q →ₐc[k] MonoidAlgebra k X₀) {e : X₀ →* X}
    (he : Function.Injective e) :
    nontrivialAdjointWeights ((MonoidAlgebra.mapDomainBialgHom k e).comp π) = e '' nontrivialAdjointWeights π := by
  have h (β : X₀) : e β ∈ nontrivialAdjointWeights ((MonoidAlgebra.mapDomainBialgHom k e).comp π) ↔
      β ∈ nontrivialAdjointWeights π := by
    rw [mem_nontrivialAdjointWeights, mem_nontrivialAdjointWeights, adjointWeightSpace_mapDomainBialgHom_comp,
      ← Set.image_singleton, he.preimage_image, map_ne_one_iff e he]
    simp
  refine Set.Subset.antisymm (fun α hα ↦ ?_) (Set.image_subset_iff.2 fun β ↦ (h β).2)
  obtain ⟨β, rfl⟩ : α ∈ Set.range e := by
    by_contra hne
    rw [mem_nontrivialAdjointWeights, adjointWeightSpace_mapDomainBialgHom_comp,
      Set.preimage_singleton_eq_empty.2 hne] at hα
    exact hα.2 (by simp)
  exact ⟨β, (h β).1 hα, rfl⟩

omit [Algebra.FiniteType k Q] [Algebra.FiniteType k G] in
/-- Let `f : E → M` be a homomorphism of affine groups that maps a diagonalizable subgroup `D(X) ⊆ E` onto a
diagonalizable subgroup `D(X₀) ⊆ M`, and let `e : X₀ → X` be the injective map on characters. If an automorphism of `X`
is induced by a normalizing point of `E` and preserves `X₀`, then its restriction to `X₀` is induced by a normalizing
point of `M`. -/
theorem mem_weylGroup_of_comp_eq {φ : Q →ₐc[k] G} {π₀ : Q →ₐc[k] MonoidAlgebra k X₀} {π : G →ₐc[k] MonoidAlgebra k X}
    (hπ₀ : Function.Surjective π₀) (hπ : Function.Surjective π) {e : X₀ →* X} (he : Function.Injective e)
    (h : π.comp φ = (MonoidAlgebra.mapDomainBialgHom k e).comp π₀) {w₀ : MulAut X₀} {w : MulAut X}
    (hw₀ : ∀ χ, e (w₀ χ) = w (e χ)) (hw : w ∈ BialgHom.weylGroup π hπ) : w₀ ∈ BialgHom.weylGroup π₀ hπ₀ := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).1 hw
  refine (BialgHom.mem_weylGroup_iff _ _).2 ⟨BialgHom.mapDomain φ g, AlgHom.ext fun x ↦
    MonoidAlgebra.mapDomain_injective he ?_⟩
  have h₀ (x : Q) : π (φ x) = MonoidAlgebra.mapDomainBialgHom k e (π₀ x) := DFunLike.congr_fun h x
  have h₁ : φ (pointConjugationAlgHom (BialgHom.mapDomain φ g⁻¹) x) = pointConjugationAlgHom g⁻¹ (φ x) :=
    AlgHom.congr_fun (φ.comp_pointConjugationAlgHom_mapDomain g⁻¹) x
  have h₂ : π (pointConjugationAlgHom g⁻¹ (φ x)) = MonoidAlgebra.domCongr k k w (π (φ x)) :=
    AlgHom.congr_fun hg (φ x)
  have h₃ (y : MonoidAlgebra k X₀) : MonoidAlgebra.mapDomainBialgHom k e (MonoidAlgebra.domCongr k k w₀ y) =
      MonoidAlgebra.domCongr k k w (MonoidAlgebra.mapDomainBialgHom k e y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | single χ a => simp [hw₀]
  rw [← map_inv]
  exact ((h₀ _).symm.trans (congrArg _ h₁)).trans (h₂.trans ((congrArg _ (h₀ x)).trans (h₃ _).symm))

end

/-! ### Conjugation by points

In this section `K` is a field, `φ : A → B` belongs to a homomorphism `f : E → M` of affine groups over `K`, and
`q₀ : A → S`, `q : B → T` belong to closed subgroups `S ⊆ M` and `T ⊆ E`. -/

section

variable {K A B S T : Type*} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T] [HopfAlgebra K A]
  [HopfAlgebra K B] [HopfAlgebra K S] [HopfAlgebra K T] {φ : A →ₐc[K] B} {q₀ : A →ₐc[K] S} {q : B →ₐc[K] T}

/-- The conjugation by a point as a homomorphism of Hopf algebras. -/
private theorem pointConjugationBialgEquiv_apply (g : WithConv (B →ₐ[K] K)) (y : B) :
    pointConjugationBialgEquiv g y = pointConjugationAlgHom g y := by
  rw [← pointConjugationBialgEquiv_toAlgHom]
  rfl

/-- If `n T n⁻¹ ⊆ T`, then the conjugation by `n` induces an automorphism of `T`. -/
private theorem exists_bialgEquiv_forall_eq [Algebra.FiniteType K T] (hq : Function.Surjective q)
    {n : WithConv (B →ₐ[K] K)} (hn : ∀ y, q y = 0 → q (pointConjugationAlgHom n y) = 0) :
    ∃ u : T ≃ₐc[K] T, ∀ y, u (q y) = q (pointConjugationAlgHom n y) := by
  obtain ⟨u, hu⟩ := exists_bialgHom_forall_eq hq (q.comp (pointConjugationBialgEquiv n).toBialgHom) fun y hy ↦ by
    simpa [pointConjugationBialgEquiv_apply] using hn y hy
  replace hu (y : B) : u (q y) = q (pointConjugationAlgHom n y) := by
    simp [hu, pointConjugationBialgEquiv_apply]
  -- a surjective endomorphism of a finitely generated algebra is bijective
  have hsurj : Function.Surjective u := fun t ↦ by
    obtain ⟨y, rfl⟩ := hq t
    exact ⟨q (pointConjugationAlgHom n⁻¹ y), by simp [hu]⟩
  have := Algebra.FiniteType.isNoetherianRing K T
  have hinj : Function.Injective u := RingHom.injective_of_surjective_of_isNoetherianRing (u : T →+* T) hsurj
  exact ⟨.ofBijective u ⟨hinj, hsurj⟩, fun y ↦ (BialgEquiv.ofBijective_apply ..).trans (hu y)⟩

/-- **The homomorphism `T → S`.** Let `g` be a point of `E` such that a function on `M` vanishes on `f (g T g⁻¹)` if and
only if it vanishes on `S`. Then there is a homomorphism `ψ : T → S`, `t ↦ f (g t g⁻¹)`, and it is injective on
functions. -/
theorem exists_injective_bialgHom (hq₀ : Function.Surjective q₀) {g : WithConv (B →ₐ[K] K)}
    (h : ∀ x, q (pointConjugationAlgHom g (φ x)) = 0 ↔ q₀ x = 0) :
    ∃ ψ : S →ₐc[K] T, Function.Injective ψ ∧ ∀ x, ψ (q₀ x) = q (pointConjugationAlgHom g (φ x)) := by
  obtain ⟨ψ, hψ⟩ := exists_bialgHom_forall_eq hq₀ ((q.comp (pointConjugationBialgEquiv g).toBialgHom).comp φ)
    fun x hx ↦ by simpa [pointConjugationBialgEquiv_apply] using (h x).2 hx
  replace hψ (x : A) : ψ (q₀ x) = q (pointConjugationAlgHom g (φ x)) := by
    simp [hψ, pointConjugationBialgEquiv_apply]
  refine ⟨ψ, (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_, hψ⟩
  obtain ⟨x, rfl⟩ := hq₀ s
  rwa [hψ, h] at hs

/-- If a point `n` of `E` normalizes `T`, then the point `f (g n g⁻¹)` of `M` normalizes `S`, and `ψ : T → S` commutes
with the two automorphisms. -/
private theorem exists_bialgEquiv_of_forall_eq [Algebra.FiniteType K S] (hq₀ : Function.Surjective q₀)
    {ψ : S →ₐc[K] T} (hψ : Function.Injective ψ) {g : WithConv (B →ₐ[K] K)}
    (h : ∀ x, ψ (q₀ x) = q (pointConjugationAlgHom g (φ x))) {n : WithConv (B →ₐ[K] K)} {u : T →ₐc[K] T}
    (hu : ∀ y, u (q y) = q (pointConjugationAlgHom n y)) :
    ∃ u₀ : S ≃ₐc[K] S, (∀ x, u₀ (q₀ x) = q₀ (pointConjugationAlgHom (BialgHom.mapDomain φ (g * n * g⁻¹)) x)) ∧
      ∀ s, ψ (u₀ s) = u (ψ s) := by
  have key (x : A) : ψ (q₀ (pointConjugationAlgHom (BialgHom.mapDomain φ (g * n * g⁻¹)) x)) = u (ψ (q₀ x)) := by
    have h₁ : φ (pointConjugationAlgHom (BialgHom.mapDomain φ (g * n * g⁻¹)) x) =
        pointConjugationAlgHom (g * n * g⁻¹) (φ x) :=
      AlgHom.congr_fun (φ.comp_pointConjugationAlgHom_mapDomain (g * n * g⁻¹)) x
    have h₂ (y : B) : pointConjugationAlgHom g (pointConjugationAlgHom (g * n * g⁻¹) y) =
        pointConjugationAlgHom n (pointConjugationAlgHom g y) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← pointConjugationAlgHom_mul, ← pointConjugationAlgHom_mul,
        inv_mul_cancel_right]
    rw [h, h₁, h₂, h, hu]
  obtain ⟨u₀, hu₀⟩ := exists_bialgEquiv_forall_eq hq₀ (n := BialgHom.mapDomain φ (g * n * g⁻¹)) fun x hx ↦
    hψ (by rw [key, hx, map_zero, map_zero])
  refine ⟨u₀, hu₀, fun s ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hq₀ s
  rw [hu₀, key]

/-- Let `g` and `g'` be points of `E` such that `g T g⁻¹` contains the inverse image of `S`, and such that `f` maps
`g' T g'⁻¹` to `S`. Then `n = g⁻¹ g'` normalizes `T`, and the conjugations by `g` and `g'` differ on `T` by the
automorphism that `n` induces. -/
private theorem exists_bialgEquiv_conjugation_eq [Algebra.FiniteType K T] (hq : Function.Surjective q)
    {g g' : WithConv (B →ₐ[K] K)}
    (hker : ∀ y, q (pointConjugationAlgHom g y) = 0 → y ∈ Ideal.span (φ '' {x | q₀ x = 0}))
    (hg' : ∀ x, q₀ x = 0 → q (pointConjugationAlgHom g' (φ x)) = 0) :
    ∃ (n : WithConv (B →ₐ[K] K)) (u : T ≃ₐc[K] T), (∀ y, u (q y) = q (pointConjugationAlgHom n y)) ∧
      ∀ y, q (pointConjugationAlgHom g' y) = u (q (pointConjugationAlgHom g y)) := by
  have hmul (y : B) : pointConjugationAlgHom (g⁻¹ * g') y =
      pointConjugationAlgHom g' (pointConjugationAlgHom g⁻¹ y) := by
    rw [pointConjugationAlgHom_mul, AlgHom.comp_apply]
  obtain ⟨u, hu⟩ := exists_bialgEquiv_forall_eq hq (n := g⁻¹ * g') fun y hy ↦ by
    have hle : Ideal.span (φ '' {x | q₀ x = 0}) ≤
        RingHom.ker (q.toAlgHom.comp (pointConjugationAlgHom g')).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hg' x hx
    rw [hmul]
    exact hle (hker _ (by rwa [pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]))
  exact ⟨_, u, hu, fun y ↦ by rw [hu, hmul, pointConjugationAlgHom_inv_apply_pointConjugationAlgHom]⟩

/-- Let `σ` act on all rings, compatibly with `φ`, `q₀` and `q`, and let `σ g = g'`. If `g T g⁻¹` contains the inverse
image of `S`, then the conjugate of `ψ` by `σ` is the composition of `ψ` with an automorphism of `T` that is induced by
a point `n` of the normalizer. -/
private theorem exists_bialgEquiv_smul_eq [Algebra.FiniteType K T] {Γ : Type*} [Group Γ] [DistribMulAction Γ A]
    [DistribMulAction Γ B] [DistribMulAction Γ S] [DistribMulAction Γ T] (hφσ : ∀ (σ : Γ) x, φ (σ • x) = σ • φ x)
    (hq₀σ : ∀ (σ : Γ) x, q₀ (σ • x) = σ • q₀ x) (hqσ : ∀ (σ : Γ) y, q (σ • y) = σ • q y)
    (hq₀ : Function.Surjective q₀) (hq : Function.Surjective q) {ψ : S →ₐc[K] T} {g : WithConv (B →ₐ[K] K)}
    (h : ∀ x, ψ (q₀ x) = q (pointConjugationAlgHom g (φ x)))
    (hker : ∀ y, q (pointConjugationAlgHom g y) = 0 → y ∈ Ideal.span (φ '' {x | q₀ x = 0}))
    {σ : Γ} {g' : WithConv (B →ₐ[K] K)}
    (hg : ∀ y, σ • pointConjugationAlgHom g y = pointConjugationAlgHom g' (σ • y)) :
    ∃ (n : WithConv (B →ₐ[K] K)) (u : T ≃ₐc[K] T), (∀ y, u (q y) = q (pointConjugationAlgHom n y)) ∧
      ∀ s, σ • ψ (σ⁻¹ • s) = u (ψ s) := by
  have key (x : A) : σ • ψ (σ⁻¹ • q₀ x) = q (pointConjugationAlgHom g' (φ x)) := by
    rw [← hq₀σ, h, hφσ, ← hqσ, hg, smul_inv_smul]
  obtain ⟨n, u, hu, hgu⟩ := exists_bialgEquiv_conjugation_eq hq hker fun x hx ↦
    (key x).symm.trans (by rw [hx, smul_zero, map_zero, smul_zero])
  refine ⟨n, u, hu, fun s ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hq₀ s
  rw [key, h, hgu]

end

section

variable {K A B S T N : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T] [CommRing N]
  [HopfAlgebra K A] [HopfAlgebra K B] [HopfAlgebra K S] [HopfAlgebra K T] [HopfAlgebra K N] {φ : A →ₐc[K] B}
  {q₀ : A →ₐc[K] S} {q : B →ₐc[K] T} {i : B →ₐc[K] N}

/-- Conjugation by a point is trivial on a central subgroup. -/
private theorem apply_pointConjugationAlgHom_of_isCentral {I : HopfIdeal K B} (hI : I.IsCentral)
    (hi : ∀ x ∈ I, i x = 0) (g : WithConv (B →ₐ[K] K)) (y : B) : i (pointConjugationAlgHom g y) = i y := by
  -- the inclusion of the subgroup is a central point over its own coordinate ring
  have hc : IsCentralPoint (toConv i.toAlgHom : WithConv (B →ₐ[K] N)) :=
    CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup (.of K B) I hI (.of K N)
      ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).2 hi)
  have h := toConv_comp_pointConjugationBialgEquiv i g
  rw [(hc.commute _).symm.eq, mul_inv_cancel_right] at h
  rw [← pointConjugationBialgEquiv_toAlgHom]
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h) y

/-- Let `r` belong to a homomorphism `N → T`. If a function `y` on `E` vanishes on the image of `N` in `g T g⁻¹` if and
only if it lies in the ideal of the kernel of `f`, then `1 → N → T → S → 1` is exact. -/
private theorem isShortExact_of_forall_eq (hq₀ : Function.Surjective q₀) (hq : Function.Surjective q)
    {ψ : S →ₐc[K] T} (hψ : Function.Injective ψ) {g : WithConv (B →ₐ[K] K)}
    (h : ∀ x, ψ (q₀ x) = q (pointConjugationAlgHom g (φ x))) {r : T →ₐc[K] N} (hr : Function.Surjective r)
    (hker : ∀ y, r (q (pointConjugationAlgHom g y)) = 0 ↔
      y ∈ Ideal.span (φ '' {x | Coalgebra.counit (R := K) x = 0})) :
    CommHopfAlgCat.IsShortExact (_root_.CommHopfAlgCat.ofHom ψ) (_root_.CommHopfAlgCat.ofHom r) where
  faithfullyFlat := _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective (_root_.CommHopfAlgCat.ofHom ψ) hψ
  surjective := hr
  ker_eq := by
    rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal]
    have hmem (x : A) : q₀ x ∈ (HopfIdeal.augmentation K S).toIdeal ↔ Coalgebra.counit (R := K) x = 0 := by
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation, CoalgHomClass.counit_comp_apply]
    refine le_antisymm (fun t ht ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun s hs ↦ ?_)
    · obtain ⟨y, rfl⟩ := hq t
      -- the conjugation maps the ideal of the kernel into the ideal generated by the augmentation ideal of `S`
      have hle : Ideal.span (φ '' {x | Coalgebra.counit (R := K) x = 0}) ≤
          (Ideal.map (ψ : S →+* T) (HopfIdeal.augmentation K S).toIdeal).comap
            (q.toAlgHom.comp (pointConjugationAlgHom g)).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have h' : ψ (q₀ x) ∈ _ := Ideal.mem_map_of_mem (ψ : S →+* T) ((hmem x).2 hx)
        rw [h] at h'
        exact Ideal.mem_comap.2 h'
      have hy : r (q (pointConjugationAlgHom g (pointConjugationAlgHom g⁻¹ y))) = 0 := by
        rwa [pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
      have h' : q (pointConjugationAlgHom g (pointConjugationAlgHom g⁻¹ y)) ∈ _ :=
        Ideal.mem_comap.1 (hle ((hker _).1 hy))
      rwa [pointConjugationAlgHom_apply_pointConjugationAlgHom_inv] at h'
    · obtain ⟨x, rfl⟩ := hq₀ s
      change r (ψ (q₀ x)) = 0
      rw [h, hker]
      exact Ideal.subset_span ⟨x, (hmem x).1 hs, rfl⟩

end

/-! ### Extension of scalars

Now `k ⊆ K` are fields, `f : E → M` and the closed subgroups `S ⊆ M`, `T ⊆ E` are defined over `k`, and `g` is a point
of `E` over `K`. The homomorphism `ψ : T → S`, `t ↦ f (g t g⁻¹)`, is defined over `K`. The characters are those over
`K`, that is, the group-like elements of the coordinate rings over `K`. -/

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A B S T : Type u} [CommRing A] [CommRing B] [CommRing S]
  [CommRing T] [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k S] [HopfAlgebra k T] {φ : A →ₐc[k] B}
  {q₀ : A →ₐc[k] S} {q : B →ₐc[k] T}

/-- Automorphisms of `K` over `k` map conjugations by points to conjugations by points. -/
private theorem exists_forall_smul_pointConjugationAlgHom (σ : K ≃ₐ[k] K) (g : WithConv (K ⊗[k] B →ₐ[K] K)) :
    ∃ g' : WithConv (K ⊗[k] B →ₐ[K] K), ∀ y, σ • pointConjugationAlgHom g y = pointConjugationAlgHom g' (σ • y) := by
  refine ⟨(SemilinearAut.standard B σ).toPointsAut g, fun y ↦ ?_⟩
  -- TauCeti has the formula for the conjugation of an arbitrary homomorphism; take the identity
  have h := CommHopfAlgCat.scalarConj_innerConjugation (H := .of k B) (G := .of k B) σ g (𝟙 _)
  have h₁ : BialgHom.scalarConj σ
      (_root_.CommHopfAlgCat.Hom.hom (𝟙 (CommHopfAlgCat.baseChange (K := K) (.of k B)))) =
      _root_.CommHopfAlgCat.Hom.hom (𝟙 (CommHopfAlgCat.baseChange (K := K) (.of k B))) :=
    AlgEquiv.scalarConj_bialgHom_id σ
  rw [Category.comp_id, h₁, _root_.CommHopfAlgCat.ofHom_hom, Category.comp_id,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, _root_.CommHopfAlgCat.innerConjugationIso_hom_hom] at h
  have h' (y : K ⊗[k] B) : σ • pointConjugationAlgHom g (σ⁻¹ • y) =
      pointConjugationAlgHom ((SemilinearAut.standard B σ).toPointsAut g) y := by
    rw [← pointConjugationBialgEquiv_apply, ← pointConjugationBialgEquiv_apply]
    exact (BialgHom.scalarConj_apply σ (pointConjugationBialgEquiv g).toBialgHom y).symm.trans (DFunLike.congr_fun h y)
  exact (congrArg (fun z ↦ σ • pointConjugationAlgHom g z) (inv_smul_smul σ y).symm).trans (h' (σ • y))

/-- The extension of scalars of a surjective homomorphism is surjective. -/
private theorem baseChange_surjective (hq : Function.Surjective q) :
    Function.Surjective (Bialgebra.TensorProduct.map (.id K K) q) :=
  Algebra.TensorProduct.map_surjective (AlgHom.id K K) q.toAlgHom Function.surjective_id hq

variable {ψ : K ⊗[k] S →ₐc[K] K ⊗[k] T} {g : WithConv (K ⊗[k] B →ₐ[K] K)}
  (h : ∀ x, ψ (Bialgebra.TensorProduct.map (.id K K) q₀ x) =
    Bialgebra.TensorProduct.map (.id K K) q (pointConjugationAlgHom g (Bialgebra.TensorProduct.map (.id K K) φ x)))
  (hS : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] S))) = ⊤)
  (hT : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] T))) = ⊤)

include h

/-- The restrictions of functions to the split tori `T` and `S`, in terms of characters. -/
private theorem characterRestriction_comp :
    ((q.characterRestriction hT).comp (pointConjugationBialgEquiv g).toBialgHom).comp
        (Bialgebra.TensorProduct.map (.id K K) φ) =
      (MonoidAlgebra.mapDomainBialgHom K ψ.mapGroupLike).comp (q₀.characterRestriction hS) := by
  have hlift (y : MonoidAlgebra K (GroupLike K (K ⊗[k] S))) :
      MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.mapDomainBialgHom K ψ.mapGroupLike y) =
        ψ (MonoidAlgebra.liftGroupLikeBialgHom y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single χ a => simp
  refine BialgHom.ext fun x ↦ GroupLike.liftGroupLikeBialgHom_injective K (K ⊗[k] T) ?_
  rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgHom.liftGroupLikeBialgHom_characterRestriction,
    BialgHom.comp_apply, hlift, BialgHom.liftGroupLikeBialgHom_characterRestriction, h]
  exact congrArg _ (pointConjugationBialgEquiv_apply g _)

/-- **Roots.** Let `f : E → M` be surjective with a smooth central kernel. Then the nontrivial weights of `T` on the Lie
algebra of `E` are the images of the nontrivial weights of `S` on the Lie algebra of `M` under the map on characters
that belongs to `ψ : T → S`. -/
theorem nontrivialAdjointWeights_eq_image_mapGroupLike [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (hψ : Function.Injective ψ)
    (hp : (Bialgebra.TensorProduct.map (.id K K) φ).toAlgHom.toRingHom.FaithfullyFlat)
    (hc : (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))).IsCentral)
    (hs : Algebra.Smooth K (CommHopfAlgCat.quotient (.of K (K ⊗[k] B)) (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))))) :
    nontrivialAdjointWeights (q.characterRestriction hT) =
      ψ.mapGroupLike '' nontrivialAdjointWeights (q₀.characterRestriction hS) := by
  have hinj : Function.Injective ψ.mapGroupLike := BialgHom.mapGroupLike_injective hψ
  rw [← nontrivialAdjointWeights_mapDomain (Q := .of K (K ⊗[k] A)) (q₀.characterRestriction hS) hinj,
    ← characterRestriction_comp h hS hT]
  have h₁ := nontrivialAdjointWeights_comp_of_isCentral (Q := .of K (K ⊗[k] A)) (G := .of K (K ⊗[k] B))
    (p := _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ)) hp hc hs
    ((q.characterRestriction hT).comp (pointConjugationBialgEquiv g).toBialgHom)
  rw [_root_.CommHopfAlgCat.hom_ofHom] at h₁
  rw [h₁, nontrivialAdjointWeights_comp_bialgEquiv]

/-- **Weyl groups.** Every automorphism `w` of the characters of `T` that is induced by a normalizing point of `E` comes
from an automorphism `w₀` of the characters of `S` that is induced by a normalizing point of `M`. -/
theorem exists_mem_weylGroup_mapGroupLike_eq [Algebra.FiniteType k S] (hq₀ : Function.Surjective q₀)
    (hq : Function.Surjective q) (hψ : Function.Injective ψ) {w : MulAut (GroupLike K (K ⊗[k] T))}
    (hw : w ∈ BialgHom.weylGroup (q.characterRestriction hT) (BialgHom.characterRestriction_surjective hT hq)) :
    ∃ w₀ ∈ BialgHom.weylGroup (q₀.characterRestriction hS) (BialgHom.characterRestriction_surjective hS hq₀),
      ∀ χ, ψ.mapGroupLike (w₀ χ) = w (ψ.mapGroupLike χ) := by
  rw [BialgHom.mem_weylGroup_characterRestriction_iff hT hq] at hw
  obtain ⟨n, u, hu, hn⟩ := hw
  obtain ⟨u₀, hu₀, hψu⟩ := exists_bialgEquiv_of_forall_eq (baseChange_surjective hq₀) hψ h fun y ↦ (hn y).symm
  refine ⟨u₀.mapGroupLike, ?_, fun χ ↦ GroupLike.val_injective ?_⟩
  · rw [BialgHom.mem_weylGroup_characterRestriction_iff hS hq₀]
    refine ⟨(BialgHom.mapDomain (Bialgebra.TensorProduct.map (.id K K) φ) (g * n⁻¹ * g⁻¹))⁻¹, u₀.toBialgHom,
      fun χ ↦ (u₀.val_mapGroupLike χ).symm, fun x ↦ ?_⟩
    rw [inv_inv]
    exact (hu₀ x).symm
  · rw [BialgHom.val_mapGroupLike, BialgEquiv.val_mapGroupLike, hψu, ← hu, BialgHom.val_mapGroupLike]

/-- **The Galois action.** Assume that `g T g⁻¹` contains the inverse image of `S`. For an automorphism `σ` of `K` over
`k`, the map `χ ↦ ψ^* χ` on characters commutes with `σ` up to an automorphism of the characters of `T` that is induced
by a normalizing point of `E`. -/
theorem exists_mem_weylGroup_smul_mapGroupLike_eq [Algebra.FiniteType k T] (hq₀ : Function.Surjective q₀)
    (hq : Function.Surjective q)
    (hker : ∀ y, Bialgebra.TensorProduct.map (.id K K) q (pointConjugationAlgHom g y) = 0 →
      y ∈ Ideal.span (Bialgebra.TensorProduct.map (.id K K) φ ''
        {x | Bialgebra.TensorProduct.map (.id K K) q₀ x = 0})) (σ : K ≃ₐ[k] K) :
    ∃ w ∈ BialgHom.weylGroup (q.characterRestriction hT) (BialgHom.characterRestriction_surjective hT hq),
      ∀ χ, σ • ψ.mapGroupLike χ = w (ψ.mapGroupLike (σ • χ)) := by
  obtain ⟨g', hg'⟩ := exists_forall_smul_pointConjugationAlgHom σ g
  obtain ⟨n, u, hu, hψu⟩ := exists_bialgEquiv_smul_eq (fun τ x ↦ ScalarAut.baseChangeMap_smul φ.toAlgHom τ x)
    (fun τ x ↦ ScalarAut.baseChangeMap_smul q₀.toAlgHom τ x) (fun τ x ↦ ScalarAut.baseChangeMap_smul q.toAlgHom τ x)
    (baseChange_surjective hq₀) (baseChange_surjective hq) h hker hg'
  refine ⟨u.mapGroupLike, ?_, fun χ ↦ GroupLike.val_injective ?_⟩
  · rw [BialgHom.mem_weylGroup_characterRestriction_iff hT hq]
    refine ⟨n⁻¹, u.toBialgHom, fun χ ↦ (u.val_mapGroupLike χ).symm, fun y ↦ ?_⟩
    rw [inv_inv]
    exact (hu y).symm
  · rw [ScalarAut.val_smul, BialgHom.val_mapGroupLike, BialgEquiv.val_mapGroupLike, BialgHom.val_mapGroupLike,
      ← hψu, ScalarAut.val_smul]
    exact congrArg (fun s ↦ σ • ψ s) (inv_smul_smul σ χ.val).symm

omit hS in
/-- **Uniqueness up to the Weyl group.** Assume that `g T g⁻¹` contains the inverse image of `S`, and let `g'` be
another point of `E` over `K` with a homomorphism `ψ' : T → S`, `t ↦ f (g' t g'⁻¹)`. Then the maps `ψ^*` and `ψ'^*` on
characters differ by an automorphism of the characters of `T` that is induced by a normalizing point of `E`. -/
theorem exists_mem_weylGroup_mapGroupLike_eq_apply [Algebra.FiniteType k T] (hq₀ : Function.Surjective q₀)
    (hq : Function.Surjective q)
    (hker : ∀ y, Bialgebra.TensorProduct.map (.id K K) q (pointConjugationAlgHom g y) = 0 →
      y ∈ Ideal.span (Bialgebra.TensorProduct.map (.id K K) φ ''
        {x | Bialgebra.TensorProduct.map (.id K K) q₀ x = 0}))
    {ψ' : K ⊗[k] S →ₐc[K] K ⊗[k] T} {g' : WithConv (K ⊗[k] B →ₐ[K] K)}
    (h' : ∀ x, ψ' (Bialgebra.TensorProduct.map (.id K K) q₀ x) = Bialgebra.TensorProduct.map (.id K K) q
      (pointConjugationAlgHom g' (Bialgebra.TensorProduct.map (.id K K) φ x))) :
    ∃ w ∈ BialgHom.weylGroup (q.characterRestriction hT) (BialgHom.characterRestriction_surjective hT hq),
      ∀ χ, ψ'.mapGroupLike χ = w (ψ.mapGroupLike χ) := by
  obtain ⟨n, u, hu, hgu⟩ := exists_bialgEquiv_conjugation_eq (baseChange_surjective hq) hker fun x hx ↦
    (h' x).symm.trans (by rw [hx, map_zero])
  refine ⟨u.mapGroupLike, ?_, fun χ ↦ GroupLike.val_injective ?_⟩
  · rw [BialgHom.mem_weylGroup_characterRestriction_iff hT hq]
    refine ⟨n⁻¹, u.toBialgHom, fun χ ↦ (u.val_mapGroupLike χ).symm, fun y ↦ ?_⟩
    rw [inv_inv]
    exact (hu y).symm
  · obtain ⟨x, hx⟩ := baseChange_surjective hq₀ χ.val
    rw [BialgHom.val_mapGroupLike, BialgEquiv.val_mapGroupLike, BialgHom.val_mapGroupLike, ← hx, h', h, hgu]

omit hS in
/-- Let `w` be an automorphism of the characters of `T` that is induced by a normalizing point of `E`. Then `w ∘ ψ^*` is
the map on characters that belongs to `T → S`, `t ↦ f (g' t g'⁻¹)`, for some point `g'` of `E`. -/
theorem exists_mapGroupLike_eq_of_mem_weylGroup (hq : Function.Surjective q) {w : MulAut (GroupLike K (K ⊗[k] T))}
    (hw : w ∈ BialgHom.weylGroup (q.characterRestriction hT) (BialgHom.characterRestriction_surjective hT hq)) :
    ∃ (g' : WithConv (K ⊗[k] B →ₐ[K] K)) (ψ' : K ⊗[k] S →ₐc[K] K ⊗[k] T),
      (∀ x, ψ' (Bialgebra.TensorProduct.map (.id K K) q₀ x) = Bialgebra.TensorProduct.map (.id K K) q
        (pointConjugationAlgHom g' (Bialgebra.TensorProduct.map (.id K K) φ x))) ∧
      ∀ χ, ψ'.mapGroupLike χ = w (ψ.mapGroupLike χ) := by
  rw [BialgHom.mem_weylGroup_characterRestriction_iff hT hq] at hw
  obtain ⟨n, u, hu, hn⟩ := hw
  refine ⟨g * n⁻¹, u.comp ψ, fun x ↦ ?_, fun χ ↦ GroupLike.val_injective ?_⟩
  · rw [pointConjugationAlgHom_mul, AlgHom.comp_apply, hn, BialgHom.comp_apply, h]
  · rw [BialgHom.val_mapGroupLike, BialgHom.comp_apply, ← hu, BialgHom.val_mapGroupLike]

omit hS hT in
/-- **The kernel.** Assume that `g T g⁻¹` contains the inverse image of `S` and that the kernel `N` of `f : E → M` is
central. Then `N` is contained in `T`, and `1 → N → T → S → 1` is an exact sequence over `K`. The inclusion `N → T`
is defined over `k`. -/
theorem exists_isShortExact_bialgHom {N : Type u} [CommRing N] [HopfAlgebra k N] {i : B →ₐc[k] N}
    (hq₀ : Function.Surjective q₀) (hq : Function.Surjective q) (hi : Function.Surjective i)
    (hexact : CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) i)))
    (hc : (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))).IsCentral)
    (hψ : Function.Injective ψ)
    (hker : ∀ y, Bialgebra.TensorProduct.map (.id K K) q (pointConjugationAlgHom g y) = 0 →
      y ∈ Ideal.span (Bialgebra.TensorProduct.map (.id K K) φ ''
        {x | Bialgebra.TensorProduct.map (.id K K) q₀ x = 0})) :
    ∃ r : T →ₐc[k] N, (∀ y, r (q y) = i y) ∧ CommHopfAlgCat.IsShortExact (_root_.CommHopfAlgCat.ofHom ψ)
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) r)) := by
  have hker_i (y : K ⊗[k] B) : Bialgebra.TensorProduct.map (.id K K) i y = 0 ↔
      y ∈ (CommHopfAlgCat.kernelHopfIdeal
        (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))).toIdeal := by
    rw [← hexact.ker_eq]
    rfl
  have hspan : (CommHopfAlgCat.kernelHopfIdeal
      (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map (.id K K) φ))).toIdeal =
      Ideal.span (Bialgebra.TensorProduct.map (.id K K) φ '' {x | Coalgebra.counit (R := K) x = 0}) := by
    rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, Ideal.map]
    congr 2
    ext x
    exact HopfIdeal.mem_augmentation _ _
  -- the conjugation is trivial on the kernel
  have hconj (y : K ⊗[k] B) : Bialgebra.TensorProduct.map (.id K K) i (pointConjugationAlgHom g y) =
      Bialgebra.TensorProduct.map (.id K K) i y :=
    apply_pointConjugationAlgHom_of_isCentral hc (fun x hx ↦ (hker_i x).2 hx) g y
  -- so the kernel lies in `T`
  have hle (y : K ⊗[k] B) (hy : Bialgebra.TensorProduct.map (.id K K) q y = 0) :
      Bialgebra.TensorProduct.map (.id K K) i y = 0 := by
    have h₁ := hker (pointConjugationAlgHom g⁻¹ y)
      (by rwa [pointConjugationAlgHom_apply_pointConjugationAlgHom_inv])
    rw [← pointConjugationAlgHom_apply_pointConjugationAlgHom_inv g y, hconj, hker_i, hspan]
    refine Ideal.span_mono (Set.image_mono fun x hx ↦ ?_) h₁
    rw [Set.mem_ofPred] at hx ⊢
    rw [← CoalgHomClass.counit_comp_apply (Bialgebra.TensorProduct.map (.id K K) q₀), hx, map_zero]
  obtain ⟨r, hr⟩ := exists_bialgHom_forall_eq hq i fun x hx ↦ by
    have h₁ : (1 : K) ⊗ₜ[k] i x = 0 := hle (1 ⊗ₜ x) (by simp [hx])
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective (h₁.trans (map_zero _).symm)
  have hrK (y : K ⊗[k] B) : Bialgebra.TensorProduct.map (.id K K) r (Bialgebra.TensorProduct.map (.id K K) q y) =
      Bialgebra.TensorProduct.map (.id K K) i y := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp [hr]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrs : Function.Surjective r := fun n ↦ by
    obtain ⟨b, rfl⟩ := hi n
    exact ⟨q b, hr b⟩
  refine ⟨r, hr, isShortExact_of_forall_eq (baseChange_surjective hq₀) (baseChange_surjective hq) hψ h
    (baseChange_surjective hrs) fun y ↦ ?_⟩
  rw [hrK, hconj, hker_i, hspan]

end

end Functoriality
