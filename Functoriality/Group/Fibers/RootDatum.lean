/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Fibers.SplitModel
public import Functoriality.Ported.TauCeti.SplitRootDatum
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.Fibers.Reductive
import Functoriality.Group.MaximalTorus.SplitCriterion
import Functoriality.Group.RootSpaces.Base
import Functoriality.Group.RootSpaces.BorelDimension
import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Group.RootSpaces.RootDatumBaseChange
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.InvSubmonoid
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Split reductive groups over finite extensions of a small field

Let `G` be a connected reductive group over an algebraically closed field `K`, with a maximal torus `T`, and let `k₀` be
any subfield of `K`, for example the prime field. Then there are a finite extension `L` of `k₀` and a connected
reductive group over `L` with a split maximal torus that has the same rank, the same roots and the same coroots as
`(G, T)` (`Functoriality.exists_finite_rootDatum_equiv`). The group over `L` is a fibre of a model of `G`. It is not a
form of `G`, because `L` need not be contained in `K`.

This is a step of the proof that every quasi-split group has a pinned form
(`Functoriality.PinnedForm.nonempty_of_isBorelOver`), see `Functoriality.Group.RootGroups`.

## The proof

1. For every root `α` choose a point of `G` over `K` that normalizes `T` and induces the reflection in `α`.
2. There is a model of `G` and `T` over a finitely generated `k₀`-algebra `O` in `K` for which these points are integral
   (`exists_splitModel`). After inverting finitely many elements of `O` the cotangent space of the model along the unit
   section and all weight spaces of the torus on the Lie algebra are free over `O`. So the dimensions of the weight
   spaces are the same in all fibres (`SplitModel.finrank_adjointWeightSpace`).
3. Almost all fibres of the model are connected reductive groups (`forAlmostAllFibers_reductive`). As `O` is a finitely
   generated algebra over a field, it has a homomorphism to a finite extension `L` of `k₀` such that the fibre over `L`
   is one of them.
4. The torus is maximal in this fibre because the space of fixed vectors in the Lie algebra has the right dimension
   (`exists_splitMaximalTorus_of_finrank_eq`), and the weights on the Lie algebra are those of `T`.
5. The fibre has points that induce the reflections in the roots, by the choice in step 1. This determines the coroots
   (`SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup`).

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV₃, §§8, 9.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIX, §2 and Exposé XXII, §1.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

universe u

namespace Functoriality

/-- Finitely many finitely generated modules over a noetherian domain become free after inverting one element. -/
private theorem exists_ne_zero_forall_free {O ι : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O] (s : Finset ι)
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module O (N i)] [∀ i, Module.Finite O (N i)] :
    ∃ f : O, f ≠ 0 ∧ ∀ i ∈ s, Module.Free (Localization.Away f) (Localization.Away f ⊗[O] N i) := by
  obtain ⟨f, hf, h⟩ := Module.exists_free_tensor_away s N ⟨⊥, Ideal.isPrime_bot⟩ fun i _ ↦
    ⟨Module.finitePresentation_of_finite O _, mem_of_mem_nhds (Module.freeLocus_mem_nhds_bot (B := O) (N i))⟩
  exact ⟨f, by simpa using hf, h⟩

/-- **Generic freeness of the weight spaces.** Let `π` be a homomorphism from a diagonalizable group to an affine group
of finite type over a noetherian domain, whose cotangent space along the unit section is free. After inverting one
element of the domain all weight spaces of the diagonalizable group on the Lie algebra are free. -/
private theorem exists_ne_zero_free_adjointWeightSpace {O : Type u} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {A : Type u} [CommRing A] [HopfAlgebra O A] [Algebra.FiniteType O A] {X : Type*} [CommGroup X]
    (π : A →ₐc[O] MonoidAlgebra O X) [Module.Free O (Bialgebra.CotangentSpace O A)] :
    ∃ f : O, f ≠ 0 ∧ ∀ χ, Module.Free (Localization.Away f)
      (Derivation.adjointWeightSpace (π.monoidAlgebraBaseChange (Localization.Away f)) χ) := by
  classical
  let W := insert 1 (Derivation.finite_nontrivialAdjointWeights π).toFinset
  obtain ⟨f, hf, h⟩ := exists_ne_zero_forall_free (O := O) W fun χ ↦ Derivation.adjointWeightSpace π χ
  refine ⟨f, hf, fun χ ↦ ?_⟩
  by_cases hχ : χ ∈ W
  · have := h χ hχ
    exact .of_equiv (Derivation.adjointWeightSpaceBaseChangeEquiv (S := Localization.Away f) π _ (by simp) χ)
  · have : Derivation.adjointWeightSpace π χ = ⊥ :=
      Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights
        (fun h ↦ hχ (by simp [W, h])) (fun h ↦ hχ (by simp [W, h]))
    have h0 : Derivation.adjointWeightSpace (π.monoidAlgebraBaseChange (Localization.Away f)) χ = ⊥ := by
      rw [Derivation.adjointWeightSpace_baseChange π _ (by simp) χ, this, Submodule.baseChange_bot, Submodule.map_bot]
    rw [h0]
    infer_instance

/-- Let `O` be a subring of a field `K`, and let `f` be a nonzero element of `O`. Then `O[1/f]` is a subring of `K`. -/
private theorem exists_algebra_away {O K : Type*} [CommRing O] [Field K] [Algebra O K] [FaithfulSMul O K] {f : O}
    (hf : f ≠ 0) :
    IsDomain (Localization.Away f) ∧ ∃ _ : Algebra (Localization.Away f) K, IsScalarTower O (Localization.Away f) K ∧
      FaithfulSMul (Localization.Away f) K := by
  have : IsDomain O := (FaithfulSMul.algebraMap_injective O K).isDomain (algebraMap O K)
  have hu : IsUnit (algebraMap O K f) := by simpa using hf
  let g : Localization.Away f →+* K := IsLocalization.Away.lift f hu
  have hg : g.comp (algebraMap O (Localization.Away f)) = algebraMap O K := IsLocalization.Away.lift_comp f hu
  have hinj : Function.Injective g :=
    IsLocalization.lift_injective_iff .. |>.2 fun x y ↦ by
      simp only [(FaithfulSMul.algebraMap_injective O K).eq_iff]
      exact ⟨fun h ↦ IsLocalization.injective (Localization.Away f)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hf) h, fun h ↦ h ▸ rfl⟩
  let _ : Algebra (Localization.Away f) K := g.toAlgebra
  exact ⟨IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf), inferInstance,
    .of_algebraMap_eq' hg.symm, (faithfulSMul_iff_algebraMap_injective _ _).2 hinj⟩

/-- The rings `O` over which we take models: finitely generated algebras over `k₀` that are contained in `K`. -/
private structure IsBase (k₀ O K : Type u) [Field k₀] [CommRing O] [Field K] [Algebra k₀ K] [Algebra k₀ O]
    [Algebra O K] : Prop where
  isDomain : IsDomain O
  finiteType : Algebra.FiniteType k₀ O
  faithfulSMul : FaithfulSMul O K
  isScalarTower : IsScalarTower k₀ O K

/-- One can invert a nonzero element. -/
private theorem IsBase.away {k₀ O K : Type u} [Field k₀] [CommRing O] [Field K] [Algebra k₀ K] [Algebra k₀ O]
    [Algebra O K] (h : IsBase k₀ O K) {f : O} (hf : f ≠ 0) :
    ∃ _ : Algebra (Localization.Away f) K, IsScalarTower O (Localization.Away f) K ∧
      IsBase k₀ (Localization.Away f) K := by
  have := h.faithfulSMul
  have := h.finiteType
  have := h.isScalarTower
  obtain ⟨h1, i, h2, h3⟩ := exists_algebra_away (K := K) hf
  have : Algebra.FiniteType O (Localization.Away f) := IsLocalization.finiteType_of_monoid_fg (.powers f) _
  exact ⟨i, h2, h1, .trans h.finiteType this, h3, .to₁₃₄ k₀ O (Localization.Away f) K⟩

variable {K : Type u} [Field K] {H : CommHopfAlgCat.{u} K} [Algebra.FiniteType K H] {r : ℕ}

/-- **The weight spaces in the fibres of a split model.** If the cotangent space along the unit section and the weight
spaces of the torus on the Lie algebra of a split model of `(G, T)` over `O` are free over `O`, then in every fibre the
weight spaces have the same dimensions as for `T` on the Lie algebra of `G`. -/
theorem SplitModel.finrank_adjointWeightSpace {O : Type u} [CommRing O] [Algebra O K] {T : SplitMaximalTorus K H r}
    (M : SplitModel O T)
    [Module.Free O (Bialgebra.CotangentSpace O M.obj)] [∀ χ, Module.Free O (Derivation.adjointWeightSpace M.torus χ)]
    (L : Type u) [Field L] [Algebra O L] (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    Module.finrank L (Derivation.adjointWeightSpace (M.torus.monoidAlgebraBaseChange L) χ) =
      Module.finrank K (Derivation.adjointWeightSpace T.coordinateMap.hom χ) := by
  let e : K ⊗[O] M.obj ≃ₐc[K] H := .ofBijective M.iso.hom.hom (ConcreteCategory.bijective_of_isIso M.iso.hom)
  have he : T.coordinateMap.hom.comp e.toBialgHom = M.torus.monoidAlgebraBaseChange K := by
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ ?_))
    exact (M.torus_compat a).trans (by simp)
  rw [Derivation.finrank_adjointWeightSpace_baseChange M.torus (M.torus.monoidAlgebraBaseChange L) (by simp) χ,
    ← Derivation.finrank_adjointWeightSpace_baseChange M.torus (M.torus.monoidAlgebraBaseChange K) (by simp) χ, ← he]
  exact (Derivation.adjointWeightSpaceEquiv e T.coordinateMap.hom χ).finrank_eq.symm

section

variable {k₀ : Type u} [Field k₀] [Algebra k₀ K] {T : SplitMaximalTorus K H r}

/-- The cotangent space along the unit section is free after inverting an element. -/
private theorem SplitModel.exists_free₁ {O : Type u} [CommRing O] [Algebra k₀ O] [Algebra O K] (hO : IsBase k₀ O K)
    (M : SplitModel O T) :
    ∃ (O' : Type u) (_ : CommRing O') (_ : Algebra k₀ O') (_ : Algebra O' K) (_ : Algebra O O')
      (_ : IsScalarTower O O' K),
      IsBase k₀ O' K ∧ Module.Free O' (Bialgebra.CotangentSpace O' (M.baseChange O').obj) := by
  have := hO.isDomain
  have := hO.finiteType
  have : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing k₀ _
  obtain ⟨f₁, hf₁, h₁⟩ := exists_ne_zero_forall_free (O := O) {()} fun _ ↦ Bialgebra.CotangentSpace O M.obj
  obtain ⟨_, _, h⟩ := hO.away hf₁
  have := h₁ () (by simp)
  exact ⟨Localization.Away f₁, inferInstance, inferInstance, ‹_›, inferInstance, ‹_›, h,
    .of_equiv (Bialgebra.cotangentSpaceBaseChangeEquiv O (Localization.Away f₁) M.obj)⟩

/-- The weight spaces on the Lie algebra are free after inverting an element. -/
private theorem SplitModel.exists_free₂ {O : Type u} [CommRing O] [Algebra k₀ O] [Algebra O K] (hO : IsBase k₀ O K)
    (M : SplitModel O T) [Module.Free O (Bialgebra.CotangentSpace O M.obj)] :
    ∃ (O' : Type u) (_ : CommRing O') (_ : Algebra k₀ O') (_ : Algebra O' K) (_ : Algebra O O')
      (_ : IsScalarTower O O' K),
      IsBase k₀ O' K ∧ ∃ _ : Module.Free O' (Bialgebra.CotangentSpace O' (M.baseChange O').obj),
        ∀ χ, Module.Free O' (Derivation.adjointWeightSpace (M.baseChange O').torus χ) := by
  have := hO.isDomain
  have := hO.finiteType
  have : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing k₀ _
  obtain ⟨f₂, hf₂, h₂⟩ := exists_ne_zero_free_adjointWeightSpace M.torus
  obtain ⟨_, _, h⟩ := hO.away hf₂
  exact ⟨Localization.Away f₂, inferInstance, inferInstance, ‹_›, inferInstance, ‹_›, h,
    (inferInstance : Module.Free (Localization.Away f₂) (Bialgebra.CotangentSpace (Localization.Away f₂)
      (Localization.Away f₂ ⊗[O] M.obj))), h₂⟩

/-- There is a split model for which finitely many given points are integral and the weight spaces are free. -/
private theorem exists_splitModel_free (k₀ : Type u) [Field k₀] [Algebra k₀ K] (T : SplitMaximalTorus K H r)
    (s : Finset (WithConv (H →ₐ[K] K))) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k₀ O) (_ : Algebra O K) (_ : IsBase k₀ O K) (M : SplitModel O T)
      (_ : ∀ g ∈ s, M.IsIntegralPoint g) (_ : Module.Free O (Bialgebra.CotangentSpace O M.obj)),
        ∀ χ, Module.Free O (Derivation.adjointWeightSpace M.torus χ) := by
  obtain ⟨O, hO, M, hM⟩ := exists_splitModel k₀ T s
  have h : IsBase k₀ O K := ⟨inferInstance, (Subalgebra.fg_iff_finiteType _).1 hO, inferInstance, inferInstance⟩
  obtain ⟨O₁, i1, i2, i3, i4, i5, h₁, h₁'⟩ := M.exists_free₁ h
  obtain ⟨O₂, j1, j2, j3, j4, j5, h₂, h, h'⟩ := (M.baseChange O₁).exists_free₂ h₁
  have p₁ : ∀ g ∈ s, (M.baseChange O₁).IsIntegralPoint g := fun g hg ↦ (hM g hg).baseChange O₁
  have p₂ : ∀ g ∈ s, ((M.baseChange O₁).baseChange O₂).IsIntegralPoint g := fun g hg ↦ (p₁ g hg).baseChange O₂
  exact ⟨O₂, j1, j2, j3, h₂, (M.baseChange O₁).baseChange O₂, p₂, h, h'⟩

end

open SplitMaximalTorus in
/-- **Split reductive groups over finite extensions of a small field.** Let `G` be a connected reductive group over an
algebraically closed field `K`, with a maximal torus `T` of rank `r`, and let `k₀` be a subfield of `K`. Then there are
a finite extension `L` of `k₀` and a connected reductive group `G₀` over `L` with a split maximal torus `T₀` of rank `r`
such that `(G₀, T₀)` and `(G, T)` have the same roots and the same coroots in `ℤ ^ r`. -/
theorem exists_finite_rootDatum_equiv [IsAlgClosed K]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) (k₀ : Type u) [Field k₀]
    [Algebra k₀ K] (T : SplitMaximalTorus K H r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k₀ L) (_ : Module.Finite k₀ L) (H₀ : CommHopfAlgCat.{u} L)
      (_ : Algebra.FiniteType L H₀) (h₀ : reductiveCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.of L H₀))
      (T₀ : SplitMaximalTorus L H₀ r) (e : Derivation.nontrivialAdjointWeights T₀.coordinateMap.hom ≃
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom), ∀ α,
      (rootDatum h₀ T₀).root α = (rootDatum hH T).root (e α) ∧
        (rootDatum h₀ T₀).coroot α = (rootDatum hH T).coroot (e α) := by
  classical
  let P := rootDatum hH T
  have := finite_nontrivialAdjointWeights T
  have := Fintype.ofFinite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  -- 1. a point `n α` for the reflection in every root
  let w (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
    MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (RootPairing.Equiv.reflection P α)
  have hw (α) : w α ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    rw [weylGroup_eq_map_weylGroup_rootDatum hH T]
    exact ⟨_, P.reflection_mem_weylGroup α, rfl⟩
  choose n hn using fun α ↦ (BialgHom.mem_weylGroup_iff _ T.surjective).1 (hw α)
  -- 2. the model
  obtain ⟨O, _, _, _, hO, M, hM, _, _⟩ := exists_splitModel_free k₀ T (Finset.univ.image n)
  have := hO.faithfulSMul
  have := hO.isDomain
  have := hO.finiteType
  have := hO.isScalarTower
  have : IsNoetherianRing O := Algebra.FiniteType.isNoetherianRing k₀ _
  have hwO (α) : w α ∈ BialgHom.weylGroup M.torus M.torus_surjective :=
    M.mem_weylGroup_of_isIntegralPoint (hM _ (by simp)) (hn α)
  -- 3. almost all fibres are reductive
  let F := FractionRing O
  let A : FiniteTypeCommHopfAlgCat.{u, u} O := FiniteTypeCommHopfAlgCat.of O M.obj
  have hA : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.baseChange (K := F) A) := by
    let : Algebra F K := FractionRing.liftAlgebra O K
    have : IsScalarTower O F K := FractionRing.isScalarTower_liftAlgebra O K
    refine .of_baseChange (K := K) ?_
    refine (reductiveCommHopfAlgProperty K).prop_of_iso ?_ hH
    exact ObjectProperty.isoMk _ (M.iso.symm ≪≫ (CommHopfAlgCat.baseChangeTowerIso O K M.obj).symm)
  obtain ⟨s, hs, hsL⟩ := forAlmostAllFibers_reductive F A hA
  -- 4. a field over `O` in which `s` is not zero and that is finite over `k₀`
  obtain ⟨L, _, _, _, _, _, hLs⟩ : ∃ (L : Type u) (_ : Field L) (_ : Algebra k₀ L) (_ : Algebra O L)
      (_ : IsScalarTower k₀ O L), Module.Finite k₀ L ∧ algebraMap O L s ≠ 0 := by
    obtain ⟨_, _, h'⟩ := hO.away hs
    have := h'.isDomain
    have := h'.finiteType
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization.Away s)
    let _ := Ideal.Quotient.field m
    have : Algebra.FiniteType k₀ (Localization.Away s ⧸ m) := .trans h'.finiteType inferInstance
    exact ⟨Localization.Away s ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance,
      finite_of_finite_type_of_isJacobsonRing k₀ _,
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).map (Ideal.Quotient.mk m)).ne_zero⟩
  have hred := hsL L hLs
  have : Algebra.FiniteType L (CommHopfAlgCat.baseChange (K := L) M.obj) :=
    inferInstanceAs (Algebra.FiniteType L (L ⊗[O] M.obj))
  -- 5. the torus is maximal, and the roots are the same
  have hdim := M.finrank_adjointWeightSpace L
  have hsurj : Function.Surjective (M.torus.monoidAlgebraBaseChange L) := by
    rw [BialgHom.monoidAlgebraBaseChange_def]
    exact (MonoidAlgebra.scalarTensorBialgEquiv O L (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))).surjective.comp
      (Algebra.TensorProduct.map_surjective (AlgHom.id L L) M.torus.toAlgHom Function.surjective_id M.torus_surjective)
  have hone : Module.finrank L (Derivation.adjointWeightSpace (M.torus.monoidAlgebraBaseChange L) 1) = r := by
    have h1 : Derivation.adjointWeightSpace T.coordinateMap.hom 1 =
        (T.definingIdeal.lieSubalgebra (B := K)).toSubmodule.comap
          (Derivation.cotangentLinearEquiv (R := K) (A := H) (B := K)).toLinearMap :=
      Submodule.ext fun x ↦ mem_adjointWeightSpace_one_iff hH T
    rw [hdim 1, h1, Submodule.comap_equiv_eq_map_symm]
    exact (LinearEquiv.finrank_map_eq _ _).trans (finrank_lieSubalgebra_definingIdeal T)
  obtain ⟨S, hS⟩ := exists_splitMaximalTorus_of_finrank_eq (A := CommHopfAlgCat.baseChange (K := L) M.obj) hred
    (M.torus.monoidAlgebraBaseChange L) hsurj hone
  have hS' (a : M.obj) : S.coordinateMap.hom (1 ⊗ₜ a) = MonoidAlgebra.mapAlgHom _ (Algebra.ofId O L) (M.torus a) := by
    rw [hS]
    simp
  have hSw : Derivation.nontrivialAdjointWeights S.coordinateMap.hom =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
    ext χ
    rw [Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights, hS]
    refine and_congr_right' (not_congr ?_)
    rw [← Submodule.finrank_eq_zero (S := Derivation.adjointWeightSpace (M.torus.monoidAlgebraBaseChange L) χ), hdim,
      Submodule.finrank_eq_zero]
  -- 6. the coroots are the same
  let e : Derivation.nontrivialAdjointWeights S.coordinateMap.hom ≃
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom := Equiv.subtypeEquivRight fun x ↦ by rw [hSw]
  refine ⟨L, _, _, ‹_›, _, this, hred, S, e, fun α ↦ ?_⟩
  have hroot : (rootDatum hred S).root α = P.root (e α) := by
    rw [rootDatum_root, rootDatum_root]
    rfl
  refine ⟨hroot, coroot_rootDatum_eq_of_mem_weylGroup M.torus_surjective hS' hred α ?_
    (hwO (e α)) fun χ ↦ ?_⟩
  · rw [hroot, ← rootDatum_toLinearMap hH T]
    exact P.root_coroot_two _
  · rw [hroot, ← rootDatum_toLinearMap hH T]
    exact P.reflection_apply (e α) χ

end Functoriality
