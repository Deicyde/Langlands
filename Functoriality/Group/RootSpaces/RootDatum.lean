/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Ported.TauCeti.SplitRootDatum
import Functoriality.Ported.TauCeti.WeylGroupBaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.LinearAlgebra.RootSystem.Base.Integral

/-!
# The root datum of a connected reductive group with a maximal torus, in every characteristic

Let `G` be a connected reductive group over a field `F` of arbitrary characteristic, and let `T` be a torus of `G` over
`F` that is a maximal torus over the algebraic closure of `F`. The torus need not split over `F`. This file proves that
`G` has an absolute root datum (`TauCeti.AbsoluteRootData`) with the torus `T`.

## The construction

Over the algebraic closure `K` the torus `T` is split. A basis of its characters makes it a `TauCeti.SplitMaximalTorus`
of `G` over `K`, and the root datum is `Functoriality.SplitMaximalTorus.rootDatum`. An absolute root datum has to
satisfy two conditions, in which the characters of `T` over `K` occur without coordinates:

* the roots are the nontrivial weights of `T` over `K` on the Lie algebra of `G`;
* the reflections are induced by points of `G` over `K` that normalize `T`.

The root datum of the split torus has both properties, and the choice of the basis respects weights and Weyl group
(`Derivation.apply_mem_nontrivialAdjointWeights_domCongr_iff`, `BialgHom.conj_mem_weylGroup_domCongr`).

An absolute root datum also contains a base and a finite Galois extension of `F` that splits `T`. Here they are
arbitrary: a base exists because the root datum is reduced (`RootPairing.nonempty_base_int`), and a splitting field
exists for every torus (`TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`). The Galois action is not part of
the data, TauCeti constructs it from them.

## Main results

* `exists_absoluteRootData_torus_eq`: an absolute root datum of `G` with a given torus.
* `exists_absoluteRootData_of_isMaximalTorus`: if `G` has such a torus, then `G` has an absolute root datum.

## References

* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998, §7.4.
* T. A. Springer, *Reductive groups*, Proc. Sympos. Pure Math. 33 (1979), Part 1, §3.2.
-/

@[expose] public section

open TauCeti CategoryTheory
open scoped TensorProduct

namespace Functoriality

section Torus

universe u

variable {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G.obj}

/-- A torus that is maximal over the algebraic closure is a split maximal torus there. The isomorphism `e` gives its
characters in terms of a basis. The coordinate map is the restriction of functions to the torus, written in this
basis. -/
private theorem exists_splitMaximalTorus
    (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I))
    (hspan : Submodule.span (AlgebraicClosure F) (Set.range (GroupLike.val (R := AlgebraicClosure F)
      (A := AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj I))) = ⊤) :
    ∃ (r : ℕ) (T : SplitMaximalTorus (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj r)
      (e : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient G.obj I)),
      ∀ x, (CommHopfAlgCat.mkQuotient G.obj I).hom.characterRestriction hspan x =
        MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F) (AddEquiv.toMultiplicativeLeft e.toAddEquiv)
          (T.coordinateMap.hom x) := by
  let K := AlgebraicClosure F
  obtain ⟨r, ⟨e₀⟩⟩ := exists_characterLattice_addEquiv_of_torus F _ hI.of_baseChange_of_isAlgebraic.torus
  let e : (ULift.{u} (Fin r) →₀ ℤ) ≃+ CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient G.obj I) :=
    (e₀.trans (Finsupp.domCongr Equiv.ulift.symm)).symm
  let π := (CommHopfAlgCat.mkQuotient G.obj I).hom.characterRestriction hspan
  let ε := MonoidAlgebra.domCongrBialgEquiv K K (AddEquiv.toMultiplicativeLeft e).symm
  have hs : Function.Surjective (CommHopfAlgCat.ofHom (ε.toBialgHom.comp π)).hom :=
    ε.surjective.comp (BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _))
  -- the closed subgroup of this coordinate map is the base change of the torus
  have hker : HopfIdeal.kerOfSurjective _ hs = CommHopfAlgCat.baseChangeHopfIdeal (K := K) I := by
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, EmbeddingLike.map_eq_zero_iff,
      BialgHom.characterRestriction_eq_iff, map_zero, CommHopfAlgCat.hom_baseChangeMap]
  refine ⟨r, ⟨_, hs, fun k _ _ _ ↦ hker ▸ hI.baseChange k⟩, e.toIntLinearEquiv, fun x ↦ ?_⟩
  change π x = MonoidAlgebra.domCongr K K (AddEquiv.toMultiplicativeLeft e)
    (MonoidAlgebra.domCongr K K (AddEquiv.toMultiplicativeLeft e).symm (π x))
  rw [← MonoidAlgebra.domCongr_symm, AlgEquiv.apply_symm_apply]

/-- **A connected reductive group has an absolute root datum for every maximal torus.** Let `T` be a torus of `G` over
the base field, given by the Hopf ideal `I`, that is a maximal torus over the algebraic closure. Then `G` has an
absolute root datum with the torus `T`. The characteristic is arbitrary. The characters and cocharacters of `T` are
given in coordinates, and the roots are labelled by some type `ι`. -/
theorem exists_absoluteRootData_torus_eq (hG : reductiveCommHopfAlgProperty F G)
    (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I)) :
    ∃ (r : ℕ) (ι : Type u) (D : AbsoluteRootData G ι (ULift.{u} (Fin r) →₀ ℤ) (ULift.{u} (Fin r) → ℤ)),
      D.torus = I := by
  have hT := hI.of_baseChange_of_isAlgebraic.torus
  have hK := hG.baseChange (K := AlgebraicClosure F)
  obtain ⟨r, T, e, he⟩ := exists_splitMaximalTorus hI (hT.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top
  obtain ⟨E, hE⟩ := hT.exists_finiteGalois_split
  let Ψ := SplitMaximalTorus.rootDatum hK T
  have : Ψ.IsReduced := SplitMaximalTorus.isReduced_rootDatum hK T
  have := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype
  obtain ⟨b⟩ := Ψ.nonempty_base_int
  refine ⟨r, _, {
    reductive := hG
    torus := I
    isMaximalTorus_baseChange := hI
    rootDatum := Ψ
    isReduced := inferInstance
    base := b
    characterEquiv := e
    image_range_root := ?_
    exists_reflection := fun i ↦ ?_
    splittingField := E
    split := hE }, rfl⟩
  · -- the roots are the nontrivial weights of the torus on the Lie algebra
    ext χ
    obtain ⟨x, rfl⟩ := e.surjective χ
    have hx : x ∈ Set.range Ψ.root ↔
        Multiplicative.ofAdd x ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
      Set.ext_iff.mp (SplitMaximalTorus.range_ofAdd_rootDatum_root hK T) (Multiplicative.ofAdd x)
    rw [e.injective.mem_set_image, hx, HopfIdeal.mem_absoluteRoots_iff]
    exact (Derivation.apply_mem_nontrivialAdjointWeights_domCongr_iff _ he (Multiplicative.ofAdd x)).symm
  · -- the reflections are induced by points that normalize the torus
    have hw := (SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum hK T).ge
      (Subgroup.mem_map_of_mem _ (RootPairing.weylGroup.ofIdx Ψ i).property)
    refine ⟨_, HopfIdeal.absoluteWeylGroup_def I hT ▸ BialgHom.conj_mem_weylGroup_domCongr _ _ he hw, fun x ↦ ?_⟩
    have he' (y) : (e y).toMul = AddEquiv.toMultiplicativeLeft e.toAddEquiv (Multiplicative.ofAdd y) := rfl
    rw [he', he', MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
      ← RootPairing.Equiv.reflection_smul]
    rfl

end Torus

/-- A connected reductive group with a torus over the base field that is a maximal torus over the algebraic closure has
an absolute root datum. -/
theorem exists_absoluteRootData_of_isMaximalTorus {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
    (hG : reductiveCommHopfAlgProperty F G) {I : HopfIdeal F G.obj}
    (hI : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) I)) :
    ∃ (ι X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y), Nonempty (AbsoluteRootData G ι X Y) := by
  obtain ⟨r, ι, D, -⟩ := exists_absoluteRootData_torus_eq hG hI
  exact ⟨ι, _, _, _, _, ⟨D⟩⟩

end Functoriality
