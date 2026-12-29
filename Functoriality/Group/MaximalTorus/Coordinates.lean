/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# Coordinates of a maximal torus over the algebraic closure

Let `T` be a torus of an affine group `G` over a field `F` that is a maximal torus over the algebraic closure of `F`.
Many theorems about reductive groups are stated for a split maximal torus with coordinates, that is, for a surjection
from the ring of functions on the group to the group algebra of `ℤ ^ r` (`SplitMaximalTorus`). This file provides such
coordinates for `T`.

* `exists_splitMaximalTorus_characterRestriction`: over the algebraic closure of `F` a basis of the character group of
  `T` gives coordinates. The coordinate map is the restriction of functions to `T`, followed by the isomorphism `c` of
  the character group with `ℤ ^ r` that belongs to the basis.
* `exists_splitMaximalTorus_baseChange_baseChange`: the same for the torus of an absolute root datum `D` of `G`, over a
  field `E` that contains an extension `K` of `F` and, by an embedding `i`, the algebraic closure of `F`. At a place `v`
  of a global field `K` is the completion `F_v`, and `E` is the algebraic closure of `F_v`. The characters of the torus
  are the elements of the lattice `X` of `D`, and its roots are the roots of `D`.

## The group over `E`

The group `G` over `E` is written as the base change to `E` of the base change to `K`, because the local objects at a
place are defined by the group over `F_v`. On the other hand the coordinates come from the algebraic closure of `F`. The
proof of the second theorem compares the two base changes of `G`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct WithConv

namespace Functoriality

universe u

/-- **Coordinates of a maximal torus over the algebraic closure.** Let `T` be a torus of `G` over `F` that is a maximal
torus over the algebraic closure. A basis of the group of characters over the algebraic closure, which is given here by
the isomorphism `c`, describes this torus as a split maximal torus. -/
theorem exists_splitMaximalTorus_characterRestriction {F : Type u} [Field F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    {T : HopfIdeal F G.obj} (hT : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G T))
    (hT' : HopfIdeal.IsMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T)) :
    ∃ (r : ℕ) (S : SplitMaximalTorus (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj r)
      (c : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T) ≃*
        Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      S.coordinateMap.hom = (MonoidAlgebra.domCongrBialgEquiv _ _ c).toBialgHom.comp
          ((CommHopfAlgCat.mkQuotient G.obj T).hom.characterRestriction
            (hT.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top) ∧
        S.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T := by
  obtain ⟨n, ⟨c⟩⟩ := exists_characterLattice_addEquiv_of_torus F _ hT
  let c' : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T) ≃*
      Multiplicative (ULift.{u} (Fin n) →₀ ℤ) :=
    AddEquiv.toMultiplicativeRight (c.trans (Finsupp.domCongr Equiv.ulift.symm))
  let e := MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure F) (AlgebraicClosure F) c'
  let π := (CommHopfAlgCat.mkQuotient G.obj T).hom.characterRestriction
    (hT.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top
  have hπ : Function.Surjective π :=
    BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective G.obj T)
  have hs : Function.Surjective (e.toBialgHom.comp π) := e.surjective.comp hπ
  -- the kernel is the ideal of the maximal torus
  have hker : HopfIdeal.kerOfSurjective (e.toBialgHom.comp π) hs =
      CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure F) T := HopfIdeal.ext fun x ↦ by
    rw [HopfIdeal.mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.hom_baseChangeMap]
    exact (map_eq_zero_iff e e.injective).trans ((BialgHom.characterRestriction_eq_iff _ _).trans (by rw [map_zero]))
  let S : SplitMaximalTorus (AlgebraicClosure F)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj n :=
    ⟨_root_.CommHopfAlgCat.ofHom (e.toBialgHom.comp π), hs, fun K _ _ _ ↦ by
      have := hT'.baseChange K
      rwa [← hker] at this⟩
  exact ⟨n, S, c', rfl, S.definingIdeal_eq_kerOfSurjective.trans hker⟩

/-- Let `t` be a point of `Spec A` at which every character `χ` over `K` has the value `u ^ ⟨χ, ψ⟩`. Then the value at
`t` of a linear combination `z` of characters is given by the cocharacter `ψ`. Here the characters are renamed by an
isomorphism `c`. -/
private theorem laurentEval_cocharacter_mapAlgHom {F K E A M : Type*} [Field F] [Field K] [Field E] [Algebra F K]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] [CommRing A] [HopfAlgebra F A] [CommGroup M]
    (c : GroupLike K (K ⊗[F] A) ≃* M) {ψ : M →* Multiplicative ℤ} {u : Eˣ} {t : A →ₐ[F] E}
    (ht : ∀ χ : GroupLike K (K ⊗[F] A), AlgHom.liftEquiv F K A E t χ.val =
      ((u ^ DiagonalizableGroup.pairing (c χ) ψ : Eˣ) : E)) (z : MonoidAlgebra K (GroupLike K (K ⊗[F] A))) :
    laurentEval (R := E) u ((BialgHom.id E _).cocharacter ψ (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K E)
      (MonoidAlgebra.domCongrBialgEquiv K K c z))) =
        AlgHom.liftEquiv F K A E t (MonoidAlgebra.liftGroupLikeBialgHom z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single χ a =>
    rw [MonoidAlgebra.domCongrBialgEquiv_single, MonoidAlgebra.mapAlgHom_single, BialgHom.cocharacter_id_single,
      GroupLike.liftGroupLikeBialgHom_single, map_smul, ht, DiagonalizableGroup.pairing_def, ← laurentEval_T (R := E),
      LaurentPolynomial.T, Algebra.smul_def, ← Algebra.ofId_apply, ← smul_eq_mul, ← map_smul,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y) {K E : Type} [Field K] [Field E] [Algebra F K] [Algebra K E] [Algebra F E]
  [IsScalarTower F K E] (i : AlgebraicClosure F →ₐ[F] E)

/-- **The torus of an absolute root datum in coordinates.** Let `D` be an absolute root datum of `G` over `F` with the
character lattice `X`, let `E / K / F` be fields, and let `i` be an embedding over `F` of the algebraic closure of `F`
into `E`. There are a split maximal torus `T` of the group `G` over `E` and an isomorphism `c` of `X` with the character
group `ℤ ^ r` of `T` such that

* the roots of `T` are the images of the roots of `D`;
* if a point `t` of the torus of `D` has the value `u ^ ⟨χ, ψ⟩` at every character `χ ∈ X`, for a homomorphism
  `ψ : X → ℤ` and a unit `u`, then `t` is the value at `u` of the cocharacter of `T` that belongs to `ψ`. -/
theorem exists_splitMaximalTorus_baseChange_baseChange : ∃ (r : ℕ)
    (T : SplitMaximalTorus E
      (FiniteTypeCommHopfAlgCat.baseChange (K := E) (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)).obj r)
    (c : Multiplicative X ≃* Multiplicative (ULift.{0} (Fin r) →₀ ℤ)),
    (∀ α, α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      ∃ j, c (Multiplicative.ofAdd (D.rootDatum.root j)) = α) ∧
    ∀ (ψ : Multiplicative X →* Multiplicative ℤ) (u : Eˣ)
      (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] E)),
      (∀ χ : X, Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) (D.characterEquiv χ).toMul.val =
        ((u ^ DiagonalizableGroup.pairing (Multiplicative.ofAdd χ) ψ : Eˣ) : E)) →
      AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.baseChangePointsMulEquiv (K := K)
        (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj D.torus).hom t)) =
          Cocharacter.pointsHom E (T.coordinateMap.hom.cocharacter (ψ.comp c.symm.toMonoidHom)) u := by
  let _ : Algebra (AlgebraicClosure F) E := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) E := .of_algebraMap_eq fun a ↦ (i.commutes a).symm
  obtain ⟨r, T, c, hT, -⟩ := exists_splitMaximalTorus_characterRestriction D.isTorus D.isMaximalTorus_baseChange
  -- the isomorphism between the two extensions of scalars of `G` to `E`
  let e : (FiniteTypeCommHopfAlgCat.baseChange (K := E) (FiniteTypeCommHopfAlgCat.baseChange (K := K) G)).obj ≅
      (FiniteTypeCommHopfAlgCat.baseChange (K := E)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G)).obj :=
    (ObjectProperty.ι _).mapIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) F E G ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure F) F E G).symm)
  let c' : Multiplicative X ≃* CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus) :=
    AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv
  have hc' (x : X) : c' (Multiplicative.ofAdd x) = (D.characterEquiv x).toMul := rfl
  refine ⟨r, (T.baseChange E).comapOfIso e, c'.trans c, fun α ↦ ?_, fun ψ u t ht ↦ ?_⟩
  · have h : Derivation.nontrivialAdjointWeights ((T.baseChange E).comapOfIso e).coordinateMap.hom =
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
      rw [SplitMaximalTorus.hom_comapOfIso_coordinateMap, Derivation.nontrivialAdjointWeights_comp_bialgEquiv]
      exact T.nontrivialAdjointWeights_baseChange E
    obtain ⟨χ, rfl⟩ := c.surjective α
    rw [h, hT, Derivation.mem_nontrivialAdjointWeights, Derivation.adjointWeightSpace_domCongr, Ne,
      EmbeddingLike.map_eq_one_iff]
    have h' := (D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)).symm.trans D.mem_absoluteRoots_iff
    rw [Derivation.mem_nontrivialAdjointWeights] at h'
    exact h'.trans (exists_congr fun j ↦ c.injective.eq_iff.symm)
  · -- both points are determined by their values at the functions on `G`
    refine WithConv.ofConv_injective (Algebra.TensorProduct.ext_ring (Algebra.TensorProduct.ext_ring
      (AlgHom.ext fun h ↦ ?_)))
    have ht' (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus)) :
        AlgHom.liftEquiv F (AlgebraicClosure F) (CommHopfAlgCat.quotient G.obj D.torus) E t.ofConv χ.val =
          ((u ^ DiagonalizableGroup.pairing (c χ) (ψ.comp (c'.trans c).symm.toMonoidHom) : Eˣ) : E) := by
      obtain ⟨x, rfl⟩ := c'.surjective χ
      have hp : DiagonalizableGroup.pairing (c (c' x)) (ψ.comp (c'.trans c).symm.toMonoidHom) =
          DiagonalizableGroup.pairing x ψ := by
        simp [DiagonalizableGroup.pairing_def]
      rw [hp]
      refine Eq.trans ?_ (ht x.toAdd)
      have hl : (AlgHom.liftEquiv F (AlgebraicClosure F) (CommHopfAlgCat.quotient G.obj D.torus) E
          t.ofConv).restrictScalars F = Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      exact DFunLike.congr_fun hl _
    let π := (CommHopfAlgCat.mkQuotient G.obj D.torus).hom.characterRestriction
      (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top
    -- the restriction to the torus of a function that is defined over `F`
    have he : e.hom.hom ((1 : E) ⊗ₜ[K] ((1 : K) ⊗ₜ[F] h)) =
        (1 : E) ⊗ₜ[AlgebraicClosure F] ((1 : AlgebraicClosure F) ⊗ₜ[F] h) :=
      (congrArg _ ((FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_apply F E G (1 : E) (1 : K) h).trans
        (by rw [one_smul]))).trans (FiniteTypeCommHopfAlgCat.baseChangeTowerIso_inv_apply F E G (1 : E) h)
    have hcoord : ((T.baseChange E).comapOfIso e).coordinateMap.hom ((1 : E) ⊗ₜ[K] ((1 : K) ⊗ₜ[F] h)) =
        MonoidAlgebra.mapAlgHom _ (Algebra.ofId (AlgebraicClosure F) E)
          (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure F) (AlgebraicClosure F) c (π (1 ⊗ₜ h))) := by
      rw [SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, he]
      refine (T.baseChange_coordinateMap_hom_one_tmul E _).trans (congrArg _ ?_)
      rw [hT]
      rfl
    have key := laurentEval_cocharacter_mapAlgHom c ht' (π (1 ⊗ₜ h))
    rw [← hcoord, BialgHom.liftGroupLikeBialgHom_characterRestriction] at key
    have h₁ : AlgHom.liftEquiv F (AlgebraicClosure F) (CommHopfAlgCat.quotient G.obj D.torus) E t.ofConv
        (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure F) (AlgebraicClosure F))
          (CommHopfAlgCat.mkQuotient G.obj D.torus).hom (1 ⊗ₜ h)) =
        t.ofConv ((CommHopfAlgCat.mkQuotient G.obj D.torus).hom h) := by simp
    rw [h₁] at key
    refine Eq.trans ?_ (key.symm.trans ?_)
    · simp
    · rw [← BialgHom.cocharacter_id_comp ((T.baseChange E).comapOfIso e).coordinateMap.hom, Cocharacter.pointsHom_apply,
        BialgHom.mapDomain_apply]
      rfl

end Functoriality
