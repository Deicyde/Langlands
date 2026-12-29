/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.BorelAtPlaces.Normalizer
import Functoriality.Group.BorelAtPlaces.Scalars
import Functoriality.Local.ConjugateCocharacters
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic

/-!
# A Borel subgroup over a finite Galois extension and its Galois conjugates

A connected reductive group `G` over a field `F` need not have a Borel subgroup over `F`. It has one over a finite
Galois extension `E` of `F`, and this file finds one that is conjugate to its Galois conjugates: every automorphism of
`E` over `F` carries it to its conjugate by a point of `G(E)` (`exists_isBorelOver_forall_exists_conjugate`). The only
hypothesis is that over the algebraic closure the dynamic subgroup `P(ψ)` of every regular cocharacter `ψ` of a maximal
torus is a Borel subgroup. A cocharacter is regular if its pairing with every root is not zero.

## The proof

Let `T` be the maximal torus of an absolute root datum of `G`. There is a finite Galois extension `E` of `F` such that
`T` splits over `E` and the Weyl group of `T` over the algebraic closure is induced by points of `G(E)`
(`exists_finiteGalois_forall_mem_absoluteWeylGroup_exists_conjugatesBy`). A cocharacter `ψ` of `T` over `E`, or over the
algebraic closure, is a homomorphism from the group of characters to `ℤ`. The characters are the same over both fields,
so `P(ψ)` over the algebraic closure is the extension of scalars of `P(ψ)` over `E`
(`baseChangeHopfIdeal_dynamicSubgroup`).

Let `ψ = 2ρ^∨` be the sum of the positive coroots. Its value at a root is twice the height of the root, so `ψ` is
regular, and `P(ψ)` is a Borel subgroup over the algebraic closure and hence over `E`. An automorphism `σ` of `E`
carries `P(ψ)` to `P(σ ψ)`. The Galois group acts on the characters of `T` by automorphisms of the root datum, and up to
the Weyl group these preserve the base and so fix `2ρ^∨`. Hence `σ ψ = ψ ∘ w` for an element `w` of the Weyl group
(`exists_regular_cocharacter`), and a point of `G(E)` that induces `w` conjugates `P(ψ)` to `P(ψ ∘ w)`.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TensorProduct

namespace Functoriality

/-! ### Dynamic subgroups and extension of scalars -/

section Scalars

-- `f` is the coordinate map of a homomorphism `T → G` of groups over `F`, and `T` splits over `K` and over `L`.
variable {F K L A : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} [CommRing A] [HopfAlgebra F A] (f : G.obj →ₐc[F] A)
  (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] A))) = ⊤)
  (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[F] A))) = ⊤)
  {ψ : GroupLike K (K ⊗[F] A) →* Multiplicative ℤ} {ψ' : GroupLike L (L ⊗[F] A) →* Multiplicative ℤ}

/-- The dynamic subgroup `P(ψ)` of `G` over `K`, for a cocharacter `ψ` of `T` over `K`. -/
private noncomputable abbrev dynamicSubgroup (ψ : GroupLike K (K ⊗[F] A) →* Multiplicative ℤ) :
    HopfIdeal K (CommHopfAlgCat.baseChange (K := K) G.obj) :=
  Cocharacter.parabolicDefiningHopfIdeal ((f.characterRestriction hK).cocharacter ψ)

/-- An isomorphism of groups carries the dynamic subgroup of a cocharacter to the one of its image. -/
private theorem comapOfSurjective_parabolicDefiningHopfIdeal_of_bijective {R B C : Type*} [CommRing R] [CommRing B]
    [HopfAlgebra R B] [CommRing C] [HopfAlgebra R C] {φ : B →ₐc[R] C} (hφ : Function.Bijective φ)
    (l : C →ₐc[R] LaurentPolynomial R) :
    (Cocharacter.parabolicDefiningHopfIdeal l).comapOfSurjective φ hφ.2 =
      Cocharacter.parabolicDefiningHopfIdeal (l.comp φ) := by
  rw [BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective φ hφ.2 l,
    HopfIdeal.comapOfSurjective_map_of_bijective _ _ hφ]

open FiniteTypeCommHopfAlgCat in
/-- **Extension of scalars of a dynamic subgroup.** If the cocharacters `ψ` over `K` and `ψ'` over `L` agree on the
characters over `K`, then `P(ψ')` is the extension of scalars of `P(ψ)` to `L`. -/
private theorem baseChangeHopfIdeal_dynamicSubgroup [Algebra K L] [IsScalarTower F K L]
    (hψ : ∀ χ, ψ' (groupLikeScalarTowerEquiv hK χ) = ψ χ) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := L) (dynamicSubgroup f hK ψ) =
      (dynamicSubgroup f hL ψ').comapOfSurjective (toBialgHom (baseChangeTowerIso (E := K) F L G).hom)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := K) F L G).hom).2 := by
  -- it suffices to compare the two cocharacters of `G` over `L`, on functions that are defined over `K`
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  refine Eq.trans (congrArg _ ?_)
    (comapOfSurjective_parabolicDefiningHopfIdeal_of_bijective (ConcreteCategory.bijective_of_isIso _) _).symm
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  have hx : toBialgHom (baseChangeTowerIso (E := K) F L G).hom (1 ⊗ₜ[K] x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom F K L) (AlgHom.id F G) x := by
    rw [toBialgHom, baseChangeTowerIso_hom_hom]
    exact CommHopfAlgCat.baseChangeTowerIso_hom_one_tmul F L G.obj x
  -- the values of the cocharacters of `T` on a linear combination `y` of characters
  have hy (y : MonoidAlgebra K (GroupLike K (K ⊗[F] A))) :
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K L) ((BialgHom.id K _).cocharacter ψ y) =
        (BialgHom.id L _).cocharacter ψ' (MonoidAlgebra.domCongr L L (groupLikeScalarTowerEquiv hK)
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K L) y)) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single χ a => simp [hψ]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
    BialgHom.coe_toAlgHom, BialgHom.comp_apply, hx, BialgHom.baseChangeCocharacter_tmul, one_smul]
  rw [← BialgHom.cocharacter_id_comp, ← BialgHom.cocharacter_id_comp (f.characterRestriction hL), BialgHom.comp_apply,
    BialgHom.comp_apply, BialgHom.characterRestriction_baseChange f hK hL, hy]

/-- An isomorphism `e : K ≃ L` over `F` carries `P(ψ)` to `P(ψ')`, if `ψ'` is the image of `ψ` under `e`. -/
private theorem mapBaseChangeHopfIdeal_dynamicSubgroup (e : K ≃ₐ[F] L)
    (hψ : ∀ χ χ', χ'.val = Algebra.TensorProduct.map (e : K →ₐ[F] L) (AlgHom.id F A) χ.val → ψ' χ' = ψ χ) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e (dynamicSubgroup f hK ψ) = dynamicSubgroup f hL ψ' := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun a ↦ (e.commutes a).symm
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e fun _ ↦ rfl,
    baseChangeHopfIdeal_dynamicSubgroup f hK hL fun χ ↦ hψ _ _ (val_groupLikeScalarTowerEquiv ..)]
  exact HopfIdeal.ext fun x ↦ by
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective,
      FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply]

/-- **Galois conjugates of a dynamic subgroup.** Suppose that the automorphism `σ` of `K` carries the cocharacter `ψ` to
`ψ ∘ w`, and that the point `g` of `G(K)` acts on the characters of `T` through `w`. Then `σ` carries `P(ψ)` to its
conjugate by `g`. -/
private theorem mapBaseChangeHopfIdeal_dynamicSubgroup_eq_conjugate (σ : K ≃ₐ[F] K)
    {w : MulAut (GroupLike K (K ⊗[F] A))} (hψ : ∀ χ, ψ (w (σ • χ)) = ψ χ) {g : WithConv (G.obj →ₐ[F] K)}
    (hg : (f.characterRestriction hK).ConjugatesBy (AlgHom.baseChangePointsMulEquiv g) w.toMonoidHom) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal σ (dynamicSubgroup f hK ψ) =
      (dynamicSubgroup f hK ψ).conjugate (AlgHom.baseChangePointsMulEquiv g) := by
  -- the conjugate of `P(ψ)` by `g` is `P(ψ ∘ w)`
  rw [← BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, hg.conjCocharacter_cocharacter]
  refine mapBaseChangeHopfIdeal_dynamicSubgroup f hK hK σ fun χ χ' hχ ↦ ?_
  obtain rfl : χ' = σ • χ := GroupLike.val_injective <| hχ.trans <| by
    rw [ScalarAut.val_smul, ← ScalarAut.algebraTensorProductMap_eq_smul]
  exact hψ χ

end Scalars

/-! ### Borel subgroups over an algebraically closed field -/

/-- The hypothesis of the main theorem, about tori with character group `ℤʳ`, gives the same for a maximal torus `T`
with character group `X ≅ ℤⁿ`. -/
private theorem isBorelOverAlgClosed_parabolicDefiningHopfIdeal {K : Type} [Field K] [IsAlgClosed K]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} K}
    (h : ∀ (r : ℕ) (T : SplitMaximalTorus K G.obj r)
      (ψ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) →
        HopfIdeal.IsBorelOverAlgClosed K G
          (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)))
    {T : HopfIdeal K G.obj} (hT : HopfIdeal.IsMaximalTorus K G.obj T) {X : Type} [CommGroup X] {n : ℕ}
    (c : Additive X ≃+ (Fin n →₀ ℤ)) {π : G.obj →ₐc[K] MonoidAlgebra K X} (hπ : Function.Surjective π)
    (hπT : ∀ x, x ∈ T ↔ π x = 0) {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing α ψ ≠ 0) :
    HopfIdeal.IsBorelOverAlgClosed K G (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)) := by
  -- a basis of `X` gives coordinates `S` of the torus
  let c' : X ≃* Multiplicative (ULift.{0} (Fin n) →₀ ℤ) :=
    AddEquiv.toMultiplicativeRight (c.trans (Finsupp.domCongr Equiv.ulift.symm))
  let e := MonoidAlgebra.domCongrBialgEquiv K K c'
  have hs : Function.Surjective (e.toBialgHom.comp π) := e.surjective.comp hπ
  have hker : HopfIdeal.kerOfSurjective (e.toBialgHom.comp π) hs = T := HopfIdeal.ext fun x ↦ by
    rw [HopfIdeal.mem_kerOfSurjective, hπT]
    exact map_eq_zero_iff e e.injective
  let S : SplitMaximalTorus K G.obj n :=
    ⟨_root_.CommHopfAlgCat.ofHom (e.toBialgHom.comp π), hs, fun K' _ _ _ ↦ by
      have := hT.baseChange K'
      rwa [← hker] at this⟩
  -- the cocharacter `ψ` in these coordinates
  have hc : (e.toBialgHom.comp π).cocharacter (ψ.comp c'.symm.toMonoidHom) = π.cocharacter ψ := by
    rw [← BialgHom.cocharacter_id_comp, ← BialgHom.cocharacter_id_comp π, ← BialgHom.comp_assoc]
    congr 1
    exact MonoidAlgebra.bialgHom_ext (fun χ ↦ by simp [e, -BialgHom.cocharacter_id_comp]) (Subsingleton.elim _ _)
  rw [← hc]
  refine h n S (ψ.comp c'.symm.toMonoidHom) fun α hα ↦ ?_
  obtain ⟨β, rfl⟩ := c'.surjective α
  have hβ : β ∈ Derivation.nontrivialAdjointWeights π := by
    simpa [S, e, Derivation.mem_nontrivialAdjointWeights, Derivation.adjointWeightSpace_domCongr] using hα
  simpa [DiagonalizableGroup.pairing_def] using hψ β hβ

/-! ### The cocharacter `2ρ^∨` and the main theorem -/

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- **The cocharacter `2ρ^∨`.** The maximal torus of an absolute root datum has a regular cocharacter over the algebraic
closure that is conjugate to its Galois conjugates under the Weyl group. -/
private theorem exists_regular_cocharacter (D : AbsoluteRootData G ι X Y) :
    ∃ ψ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus) →* Multiplicative ℤ,
      (∀ α ∈ D.torus.absoluteRoots D.isTorus, DiagonalizableGroup.pairing α.toMul ψ ≠ 0) ∧
        ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∃ w ∈ D.torus.absoluteWeylGroup D.isTorus,
          ∀ χ, ψ (τ • χ) = ψ (w χ) := by
  have := D.finite_index
  let c : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus) ≃* Multiplicative X :=
    AddEquiv.toMultiplicativeRight D.characterEquiv.symm.toAddEquiv
  have hc (x : X) : c (D.characterEquiv x).toMul = Multiplicative.ofAdd x := by simp [c]
  refine ⟨(D.rootDatum.twoWeylCocharacter D.base).comp c.toMonoidHom, fun α hα ↦ ?_, fun τ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := D.mem_absoluteRoots_iff.1 hα
    simpa only [DiagonalizableGroup.pairing_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hc] using
      D.rootDatum.pairing_ofAdd_root_twoWeylCocharacter_ne_zero D.base i
  · -- `τ` acts on the characters as `s' u`, where `u` is in the Weyl group and `s'` preserves the base
    let s := Field.absoluteGaloisGroup.toAlgEquiv.symm τ
    obtain ⟨u, hu, hs⟩ := D.exists_weylGroup_mul_eq_galoisAction s⁻¹
    rw [map_inv, map_inv, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at hs
    obtain ⟨w, hw, hwu⟩ := exists_mem_absoluteWeylGroup D hu
    refine ⟨w, hw, fun χ ↦ ?_⟩
    obtain ⟨x, hx⟩ := D.characterEquiv.surjective (Additive.ofMul χ)
    obtain rfl : (D.characterEquiv x).toMul = χ := congrArg Additive.toMul hx
    have hτ : τ • (D.characterEquiv x).toMul = (D.characterEquiv (D.torusGaloisAction s • x)).toMul := by
      rw [D.characterEquiv_torusGaloisAction_smul, CommHopfAlgCat.toMul_smul,
        AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
    rw [hτ, ← hwu, ← hs, mul_smul]
    -- an automorphism that preserves the base permutes the positive coroots, so it fixes their sum
    exact Multiplicative.toAdd.injective <| by
      simpa only [DiagonalizableGroup.pairing_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hc] using
        D.rootDatum.pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut D.base (D.galoisAction_mem_basedAut s) (u • x)

/-- **A Borel subgroup over a finite Galois extension that is conjugate to its Galois conjugates.** Let `G` be a
connected reductive group over a field `F`. Suppose that over the algebraic closure of `F` the dynamic subgroup `P(ψ)`
is a Borel subgroup for every split maximal torus of `G` and every cocharacter `ψ` of it with `⟨α, ψ⟩ ≠ 0` for all
roots `α`. Then `G` has a Borel subgroup `B` over a finite Galois extension `E` of `F` such that every automorphism of
`E` over `F` carries `B` to its conjugate by a point of `G(E)`. -/
theorem exists_isBorelOver_forall_exists_conjugate (D : AbsoluteRootData G ι X Y)
    (h : ∀ (r : ℕ) (T : SplitMaximalTorus (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj r)
      (ψ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) →
        HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange G)
          (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) :
    ∃ (E : FiniteGaloisIntermediateField F (AlgebraicClosure F))
      (I : HopfIdeal E (CommHopfAlgCat.baseChange (K := E) G.obj)), I.IsBorelOver E _ ∧
        ∀ σ : E ≃ₐ[F] E, ∃ g : WithConv (G.obj →ₐ[F] E),
          CommHopfAlgCat.mapBaseChangeHopfIdeal σ I = I.conjugate (AlgHom.baseChangePointsMulEquiv g) := by
  have : Algebra.Smooth F G.obj := D.reductive.smooth
  let f := (CommHopfAlgCat.mkQuotient G.obj D.torus).hom
  have hf : Function.Surjective f := CommHopfAlgCat.mkQuotient_surjective G.obj D.torus
  have hF := (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top
  obtain ⟨ψ, hreg, hψ⟩ := exists_regular_cocharacter D
  -- `P(2ρ^∨)` is a Borel subgroup over the algebraic closure
  obtain ⟨n, ⟨c⟩⟩ := exists_characterLattice_addEquiv_of_torus F _ D.isTorus
  have hB : HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange G)
      (dynamicSubgroup f hF ψ) :=
    isBorelOverAlgClosed_parabolicDefiningHopfIdeal h D.isMaximalTorus_baseChange c
      (BialgHom.characterRestriction_surjective hF hf) (fun x ↦ by
        rw [BialgHom.characterRestriction_eq_iff, map_zero, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
          CommHopfAlgCat.hom_baseChangeMap])
      fun α hα ↦ hreg (.ofMul α) ((D.torus.mem_absoluteRoots_iff D.isTorus).2 hα)
  obtain ⟨E, hE, hW⟩ := exists_finiteGalois_forall_mem_absoluteWeylGroup_exists_conjugatesBy D.torus D.isTorus
  refine ⟨E, dynamicSubgroup f hE (ψ.comp (groupLikeScalarTowerEquiv hE).toMonoidHom),
    isBorelOver_of_isBorelOver_baseChange (L := AlgebraicClosure F) (G := .baseChange G) ?_, fun σ ↦ ?_⟩
  · rw [baseChangeHopfIdeal_dynamicSubgroup f hE hF fun _ ↦ rfl]
    exact HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.2 (hB.comapOfIso _)
  · -- extend `σ` to an automorphism `τ` of the algebraic closure, and write `τ ψ = ψ ∘ w`
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) σ
    obtain ⟨w, hw, hτ⟩ := hψ τ⁻¹
    obtain ⟨g, hg⟩ := hW w hw
    obtain ⟨w', hg', hw'⟩ := exists_conjugatesBy_characterRestriction f hE hF hg
    refine ⟨g, mapBaseChangeHopfIdeal_dynamicSubgroup_eq_conjugate f hE _ (fun χ ↦ ?_) hg'⟩
    have hχ : groupLikeScalarTowerEquiv (K := AlgebraicClosure F) hE (AlgEquiv.restrictNormalHom E τ • χ) =
        τ • groupLikeScalarTowerEquiv hE χ :=
      groupLikeScalarTowerEquiv_smul hE τ _ (fun a ↦ (AlgEquiv.restrictNormal_commutes τ E a).symm) χ
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw', hχ, ← hτ, inv_smul_smul]

end Functoriality
