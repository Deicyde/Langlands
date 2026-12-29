/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.WeylGroup
import Functoriality.Group.RootSpaces.Levi.BorelLine
import Functoriality.Group.RootSpaces.Levi.OrbitDimension
import Functoriality.Group.RootSpaces.Levi.Regular
import Functoriality.Group.RootSpaces.Parabolic
import Functoriality.Group.RootSpaces.TorusPoints
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Naturality
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Root spaces of reductive groups of semisimple rank one

Let `G` be a connected reductive group over an algebraically closed field with a maximal torus `T`, and suppose that all
roots are multiples of one character `α₀`. This is the case of semisimple rank at most one. Let `α` be a root. This file
proves that the root space of `α` is a line, that `α⁻¹` is a root, and that there are no other roots
(`finrank_adjointWeightSpace_eq_one_and_forall_eq_or_eq_inv`). The characteristic is arbitrary. The proof does not use
the classification of the groups of rank one, and does not show that the derived group is `SL₂` or `PGL₂`.

## The proof

* The kernel of `α₀` in `T` acts trivially on the Lie algebra of `G`. Its centralizer is smooth and `G` is connected, so
  the centralizer is `G` (`centralizerKerHopfIdeal_eq_bot`). Hence every element of the Weyl group `W` acts trivially on
  the kernel of `α₀` (`weylGroup_le_centralizerKerWeylGroup`). It follows that `W` has at most two elements, and that an
  element `w ≠ 1` satisfies `w α₀ = α₀⁻¹`.
* Since there is a root, `W` has an element `w ≠ 1` (`exists_normalizerCharacterHom_ne_one`). Let `n` be a point of the
  normalizer of `T` that represents it.
* Let `ψ` be a cocharacter that does not vanish on any root, let `C` be a Borel subgroup that contains `P(ψ)`, and let
  `B = n C n⁻¹`. Then `B` and `C` are the only Borel subgroups that contain `T`.
* Let `B` be the stabilizer of a line `[m]` with a closed orbit. The dimension of this orbit is less than the number of
  elements of `W`, so it is at most one.
* A smooth connected subgroup of `U(ψ)` that fixes `[m]` lies in `B`, and it lies in `C`, because `C` contains `P(ψ)`.
  So it is trivial, by `Functoriality.Group.RootSpaces.Levi.UnipotentIntersection`. Hence the orbit of `[m]` under
  `U(ψ)` has the dimension of `U(ψ)`, and `U(ψ)` has dimension at most one
  (`finrank_lieSubalgebra_unipotentDefiningHopfIdeal_le_one`).
* The Lie algebra of `U(ψ)` is the sum of the root spaces of the roots `β` with `⟨β, ψ⟩ > 0`. So there is at most one
  such root, and its root space is a line. Choose `ψ` with `⟨α, ψ⟩ > 0`. Then `α` is this root. The element `w` inverts
  all roots, so `α⁻¹` is a root, and it is the only root `β` with `⟨β, ψ⟩ < 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 20 and 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Chapter 7.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti TauCeti.Cocharacter TauCeti.Comodule WithConv

namespace Functoriality

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- If all roots are multiples of `α₀`, then the kernel of `α₀` in the torus is central in the group. -/
private theorem centralizerKerHopfIdeal_eq_bot (hHs : smoothCommHopfAlgProperty k H)
    (hHc : geometricallyConnectedCommHopfAlgProperty k H) (T : SplitMaximalTorus k H r) {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀)) :
    T.centralizerKerHopfIdeal α₀ = ⊥ := by
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp hHs
  have : Algebra.Smooth k (H ⧸ (T.centralizerKerHopfIdeal α₀).toIdeal) := by
    rw [T.centralizerKerHopfIdeal_def]
    exact (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal (H := FiniteTypeCommHopfAlgCat.of k H) _)
  refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top hHc _ (LieSubalgebra.toSubmodule_injective ?_)
  rw [T.lieSubalgebra_centralizerKerHopfIdeal_toSubmodule]
  have htop : ⨆ n : ℤ, Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (n • α₀)) = ⊤ := by
    refine top_le_iff.mp ((iSup_adjointWeightSpace_eq_top T.coordinateMap.hom).ge.trans (iSup_le fun χ ↦ ?_))
    by_cases hχ : Derivation.adjointWeightSpace T.coordinateMap.hom χ = ⊥
    · exact hχ.le.trans bot_le
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, χ = ofAdd (n • α₀) := by
      by_cases h₁ : χ = 1
      · exact ⟨0, h₁.trans (by rw [zero_smul]; rfl)⟩
      · exact h χ ((Derivation.mem_nontrivialAdjointWeights ..).mpr ⟨h₁, hχ⟩)
    exact le_iSup (fun n : ℤ ↦ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (n • α₀))) n
  rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)]
  rfl

/-- If all roots are multiples of `α₀`, then every element of the Weyl group acts trivially on the kernel of `α₀`. -/
theorem weylGroup_le_centralizerKerWeylGroup (hHs : smoothCommHopfAlgProperty k H)
    (hHc : geometricallyConnectedCommHopfAlgProperty k H) (T : SplitMaximalTorus k H r) {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀)) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤ T.centralizerKerWeylGroup α₀ := by
  intro w hw
  obtain ⟨n, rfl⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mp hw
  refine (T.mem_centralizerKerWeylGroup_iff α₀ _).mpr ⟨n, (T.mem_centralizerKerNormalizerPoints_iff α₀ n).mpr ?_, rfl⟩
  refine (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq _ _).mp ?_
  rw [← T.centralizerKerHopfIdeal_def, centralizerKerHopfIdeal_eq_bot hHs hHc T h]
  exact bot_le

/-- If all roots are multiples of one character, then the Weyl group has at most two elements. -/
private theorem enatCard_weylGroup_le_two (hHs : smoothCommHopfAlgProperty k H)
    (hHc : geometricallyConnectedCommHopfAlgProperty k H) (T : SplitMaximalTorus k H r) {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀)) :
    ENat.card (BialgHom.weylGroup T.coordinateMap.hom T.surjective) ≤ 2 :=
  (ENat.card_le_card_of_injective
    (Subgroup.inclusion_injective (weylGroup_le_centralizerKerWeylGroup hHs hHc T h))).trans
      (T.enatCard_centralizerKerWeylGroup_le_two α₀)

/-- If all roots are multiples of `α₀`, then a nontrivial element of the Weyl group inverts `α₀`. -/
private theorem apply_ofAdd_eq_of_mem_weylGroup (hHs : smoothCommHopfAlgProperty k H)
    (hHc : geometricallyConnectedCommHopfAlgProperty k H) (T : SplitMaximalTorus k H r) {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀))
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) (hw₁ : w ≠ 1) :
    w (ofAdd α₀) = ofAdd (-α₀) :=
  have hw' := weylGroup_le_centralizerKerWeylGroup hHs hHc T h hw
  (T.apply_eq_self_or_inv_of_mem_centralizerKerWeylGroup α₀ hw').resolve_left fun h₁ ↦
    hw₁ (T.eq_one_of_apply_eq_self_of_mem_centralizerKerWeylGroup α₀ hw' h₁)

/-- If all roots are multiples of one character, then the Weyl group has at most one nontrivial element. -/
private theorem eq_of_mem_weylGroup_of_ne_one (hHs : smoothCommHopfAlgProperty k H)
    (hHc : geometricallyConnectedCommHopfAlgProperty k H) (T : SplitMaximalTorus k H r) {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀))
    {w w' : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) (hw₁ : w ≠ 1)
    (hw' : w' ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) (hw₁' : w' ≠ 1) : w = w' :=
  have hle := weylGroup_le_centralizerKerWeylGroup hHs hHc T h
  congrArg Subtype.val <| T.injective_eval_centralizerKerWeylGroup α₀ (a₁ := ⟨w, hle hw⟩) (a₂ := ⟨w', hle hw'⟩) <|
    (apply_ofAdd_eq_of_mem_weylGroup hHs hHc T h hw hw₁).trans
      (apply_ofAdd_eq_of_mem_weylGroup hHs hHc T h hw' hw₁').symm

/-- Let all roots be multiples of one character, and let the point `n` of the normalizer of the torus represent a
nontrivial element of the Weyl group. Then a Borel subgroup `C` that contains the torus and its conjugate by `n` are the
only Borel subgroups that contain the torus. -/
private theorem eq_conjugate_or_eq_of_isBorelOverAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀))
    {n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective}
    (hn : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n ≠ 1) {C D : HopfIdeal k H}
    (hC : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) C) (hCT : C ≤ T.definingIdeal)
    (hD : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) D) (hDT : D ≤ T.definingIdeal) :
    D = C.conjugate (n : WithConv (H →ₐ[k] k)) ∨ D = C := by
  have hW {w} := BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq (w := w) T.coordinateMap.hom T.surjective
  obtain ⟨n', rfl⟩ := exists_normalizerPoints_conjugate_eq T hC hD hCT hDT
  by_cases h₁ : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n' = 1
  · right
    rw [conjugate_eq_conjugate_of_normalizerCharacterHom_eq hH T hCT (h₁.trans (map_one _).symm), Subgroup.coe_one,
      C.conjugate_one]
  · exact .inl <| conjugate_eq_conjugate_of_normalizerCharacterHom_eq hH T hCT <|
      eq_of_mem_weylGroup_of_ne_one ((smoothCommHopfAlgProperty_iff _).mpr hH.smooth) hH.geometricallyConnected T h
        (hW.mpr ⟨n', rfl⟩) h₁ (hW.mpr ⟨n, rfl⟩) hn

variable [IsAlgClosed k]

/-- Let all roots be multiples of one character, and let no root pair to zero with `ψ`. If the Weyl group is not
trivial, then the unipotent group `U(ψ)` has dimension at most one. -/
private theorem finrank_lieSubalgebra_unipotentDefiningHopfIdeal_le_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀))
    {n : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective}
    (hn : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective n ≠ 1)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing β ψ ≠ 0) :
    Module.finrank k ((T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := k)) ≤ 1 := by
  have := hH.smooth
  have : IsReduced H := isReduced_of_smooth k H
  let l := T.coordinateMap.hom.cocharacter ψ
  let U := l.unipotentDefiningHopfIdeal
  let S := CommHopfAlgCat.quotient H U
  let q : H →ₐc[k] S := (CommHopfAlgCat.mkQuotient H U).hom
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective H U
  have hUs : Algebra.Smooth k S := (smoothCommHopfAlgProperty_iff _).mp
    (BialgHom.smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal (H := FiniteTypeCommHopfAlgCat.of k H) l)
  have : IsReduced S := isReduced_of_smooth k S
  have : Algebra.FiniteType k S := inferInstance
  -- Let `C` be a Borel subgroup that contains `P(ψ)`, and let `B` be its conjugate by `n`.
  obtain ⟨C, hC, hCP⟩ := exists_isBorelOverAlgClosed_le_parabolicDefiningHopfIdeal hH T hψ
  have hCT : C ≤ T.definingIdeal := hCP.trans (parabolicDefiningHopfIdeal_cocharacter_le_definingIdeal T ψ)
  let B := C.conjugate (n : WithConv (H →ₐ[k] k))
  have hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B := hC.conjugate _
  have hBT : B ≤ T.definingIdeal := by
    have hn' := (BialgHom.mem_normalizerPoints _ T.surjective (n : WithConv (H →ₐ[k] k))).mp n.2
    rw [← T.definingIdeal_eq_kerOfSurjective] at hn'
    exact (HopfIdeal.conjugate_mono _ hCT).trans hn'.le
  -- The Borel subgroup `B` is the stabilizer of a line `[m]` with a closed orbit, which has dimension at most one.
  obtain ⟨M, _, _, _, _, m, hm, -, hclosed, hstab⟩ :=
    exists_isClosed_range_projectiveOrbitMap_forall_mem_iff_of_isBorelOverAlgClosed hB
  have hdim : topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm)) ≤ 1 := by
    by_contra! hlt
    have h₂ : ((2 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) m hm)) := by
      exact_mod_cast Order.succ_le_of_lt hlt
    have h₃ := (add_one_le_card_weylGroup_of_le_topologicalKrullDim hH T hm hclosed (fun t ht ↦
      (hstab t).mp (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hBT _ ht)) h₂).trans
        (enatCard_weylGroup_le_two ((smoothCommHopfAlgProperty_iff _).mpr hH.smooth) hH.geometricallyConnected T h)
    exact absurd h₃ (by norm_num)
  let _ : Comodule k S M := Corestrict q.toCoalgHom
  -- A smooth connected subgroup of `U(ψ)` that fixes `[m]` lies in `B` and in `C`, so it is trivial. Hence the orbit of
  -- `[m]` under `U(ψ)` has the dimension of `U(ψ)`.
  have hS : topologicalKrullDim (Set.range (projectiveOrbitMap (H := S) m hm)) = ringKrullDim S := by
    refine topologicalKrullDim_range_projectiveOrbitMap_eq_ringKrullDim hm fun V hVs hVc hVm ↦ ?_
    let e : CommHopfAlgCat.quotient H (V.comapOfSurjective q hq) ≅ CommHopfAlgCat.quotient S V :=
      (CommHopfAlgCat.mkQuotient H U).quotientIsoOfSurjective hq V
    have hUV : U ≤ V.comapOfSurjective q hq := by
      intro x hx
      rw [HopfIdeal.mem_comapOfSurjective, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem V
    have hJs : smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H (V.comapOfSurjective q hq)) :=
      (smoothCommHopfAlgProperty k).prop_of_iso e.symm hVs
    have : Algebra.Smooth k (CommHopfAlgCat.quotient H (V.comapOfSurjective q hq)) :=
      (smoothCommHopfAlgProperty_iff _).mp hJs
    have : IsReduced (CommHopfAlgCat.quotient H (V.comapOfSurjective q hq)) := isReduced_of_smooth k _
    rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff q hq, HopfIdeal.comapOfSurjective_augmentation]
    refine eq_augmentation_of_unipotentDefiningHopfIdeal_le hH T hUV hJs
      ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e.symm hVc) fun D hD hDT ↦ ?_
    rcases eq_conjugate_or_eq_of_isBorelOverAlgClosed hH T h hn hC hCT hD hDT with rfl | rfl
    · refine HopfIdeal.le_of_quotientPointsSubgroup_le (H := H) (K := k) fun x hx ↦ (hstab x).mpr ?_
      obtain ⟨u, hu, rfl⟩ := (q.quotientPointsSubgroup_comapOfSurjective_eq_map hq V (CommAlgCat.of k k)).le hx
      rw [← basePointsRepresentation_corestrict q u]
      exact hVm u hu
    · exact (hCP.trans (BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)).trans hUV
  have hle : ringKrullDim S ≤ 1 := by
    have hsub : Set.range (projectiveOrbitMap (H := S) m hm) ⊆ Set.range (projectiveOrbitMap (H := H) m hm) := by
      rw [BialgHom.projectiveOrbitMap_corestrict q m hm]
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    exact hS.ge.trans ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans hdim)
  have hfin := HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth U
  exact_mod_cast hfin.ge.trans hle

omit [IsAlgClosed k] in
/-- If the sum of some members of an independent family of subspaces has dimension at most one, then at most one of
these members is nonzero, and it is a line. -/
private theorem finrank_eq_one_and_forall_eq_of_finrank_iSup_le_one {ι V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {p : ι → Submodule k V} (hp : iSupIndep p) {P : ι → Prop}
    (hle : Module.finrank k (⨆ (i) (_ : P i), p i : Submodule k V) ≤ 1) {i : ι} (hi : P i) (hpi : p i ≠ ⊥) :
    Module.finrank k (p i) = 1 ∧ ∀ j, P j → p j ≠ ⊥ → j = i := by
  have hS {j : ι} (hj : P j) (hpj : p j ≠ ⊥) : p j = ⨆ (i) (_ : P i), p i :=
    Submodule.eq_of_le_of_finrank_le (le_iSup₂ (f := fun i (_ : P i) ↦ p i) j hj)
      (hle.trans (Submodule.one_le_finrank_iff.mpr hpj))
  refine ⟨le_antisymm (hS hi hpi ▸ hle) (Submodule.one_le_finrank_iff.mpr hpi), fun j hj hpj ↦ ?_⟩
  by_contra hne
  have hdisj := hp.pairwiseDisjoint hne
  rw [Function.onFun, hS hj hpj, ← hS hi hpi, disjoint_self] at hdisj
  exact hpi hdisj

/-- Let all roots of a connected reductive group over an algebraically closed field be multiples of one character. Then
the root space of a root `α` is a line, `α⁻¹` is a root, and there are no other roots. -/
theorem finrank_adjointWeightSpace_eq_one_and_forall_eq_or_eq_inv
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α₀ : ULift.{u} (Fin r) →₀ ℤ}
    (h : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, ∃ n : ℤ, β = ofAdd (n • α₀))
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Module.finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 ∧
      α⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
      ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, β = α ∨ β = α⁻¹ := by
  obtain ⟨ψ, hαψ, hψ⟩ := exists_pairing_pos_forall_pairing_ne_zero T hα
  obtain ⟨n, hn⟩ := exists_normalizerCharacterHom_ne_one hH T hα
  -- The sum of the root spaces of the roots that are positive on `ψ` has dimension at most one.
  have hdim := finrank_lieSubalgebra_unipotentDefiningHopfIdeal_le_one hH T h hn hψ
  rw [show Module.finrank k ((T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := k)) =
    Module.finrank k _ from congrArg (fun S : Submodule k _ ↦ Module.finrank k S)
      (BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule T.coordinateMap.hom ψ),
    LinearEquiv.finrank_map_eq] at hdim
  obtain ⟨h₁, huniq⟩ := finrank_eq_one_and_forall_eq_of_finrank_iSup_le_one
    (iSupIndep_adjointWeightSpace T.coordinateMap.hom) hdim hαψ ((Derivation.mem_nontrivialAdjointWeights ..).mp hα).2
  -- The nontrivial element of the Weyl group inverts all roots.
  have hinv {β : SplitTorus.characterGroup (ULift.{u} (Fin r))}
      (hβ : β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
      β⁻¹ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
    obtain ⟨j, rfl⟩ := h β hβ
    have hw := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq T.coordinateMap.hom T.surjective).mpr
      ⟨n, rfl⟩
    have hw₀ := apply_ofAdd_eq_of_mem_weylGroup ((smoothCommHopfAlgProperty_iff _).mpr hH.smooth)
      hH.geometricallyConnected T h hw hn
    have hwβ := (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ T.surjective hw _).mpr hβ
    rwa [ofAdd_zsmul, map_zpow, hw₀, ofAdd_neg, inv_zpow] at hwβ
  refine ⟨h₁, hinv hα, fun β hβ ↦ ?_⟩
  rcases (hψ β hβ).lt_or_gt with hneg | hpos
  · refine .inr (inv_eq_iff_eq_inv.mp (huniq β⁻¹ ?_ ((Derivation.mem_nontrivialAdjointWeights ..).mp (hinv hβ)).2))
    rw [← zpow_neg_one, DiagonalizableGroup.pairing_zpow_left]
    linarith
  · exact .inl (huniq β hpos ((Derivation.mem_nontrivialAdjointWeights ..).mp hβ).2)

end Functoriality
