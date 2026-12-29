/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GaloisDescent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import Functoriality.Group.CocharacterPoints
import Functoriality.Local.ConjugateCocharacters
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# Central cocharacters of a reductive group

Let `G` be a connected reductive group over a field `F` with absolute root datum `D`. The lattice `Y` of `D` consists of
the cocharacters of the maximal torus `T` over the algebraic closure of `F`. This file describes the ones that belong to
cocharacters `𝔾ₘ → G` over `F` with central image. They form the subgroup `centralCoweights D` of `Y`: the elements that
are orthogonal to all roots and fixed by the Galois group.

* `existsUnique_splitCharacterMap_eq`: homomorphisms from a diagonalizable group to a group of multiplicative type over
  `F` are the homomorphisms of the characters that are invariant under the Galois group.
* `IsTorusCocharacter D y z`: the homomorphism `z : 𝔾ₘ → T` over `F` is the cocharacter `y ∈ Y`. The elements of `Y`
  that are fixed by the Galois group, for its action on `T`, are exactly the ones that are defined over `F` in this
  sense, and `y` and `z` determine each other (`existsUnique_isTorusCocharacter`,
  `existsUnique_coweight_isTorusCocharacter` and `IsTorusCocharacter.toLinearMap_weightAction`).
* `isCentralPoint_comp_mkQuotient_iff`: a homomorphism from a diagonalizable group to `T` is central in `G` exactly if
  all roots of `T` are trivial on it. So a cocharacter of `T` is central exactly if it is orthogonal to all roots
  (`IsTorusCocharacter.isCentralPoint_iff`).
* `centralCocharacter y`: the central cocharacter `𝔾ₘ → G` over `F` that belongs to `y ∈ centralCoweights D`.
* `centralCocharacter_injective`, `range_centralCocharacter`: every central cocharacter over `F` is obtained in this way
  from exactly one `y`. In particular `T` contains the images of all central cocharacters.

The Galois group acts on `Y` in two ways: through its action on the torus `T`, and through the action on the based root
datum, which is the one that defines the dual group. The two differ by elements of the Weyl group. These act trivially
on the elements that are orthogonal to the roots, so the condition in `centralCoweights D` is the same for both actions
(`mem_centralCoweights_iff_weightAction`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct

namespace Functoriality

variable {F : Type} [Field F]

section Descent

/-- The map of characters induced by a homomorphism from a diagonalizable group does not change if the splitting field
is extended. -/
private theorem splitCharacterMap_groupLikeScalarTowerEquiv {L K A : Type} [Field L] [Field K] [Algebra F L]
    [Algebra F K] [Algebra L K] [IsScalarTower F L K] [CommRing A] [Bialgebra F A] {N : Type*} [CommMonoid N]
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[F] A))) = ⊤)
    (f : A →ₐc[F] MonoidAlgebra F N) (χ : GroupLike L (L ⊗[F] A)) :
    f.splitCharacterMap K (groupLikeScalarTowerEquiv (K := K) hspan χ) = f.splitCharacterMap L χ := by
  have h (x : L ⊗[F] A) : Bialgebra.TensorProduct.map (.id K K) f
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F L K) (.id F A) x) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom F L K) (.id F _)
          (Bialgebra.TensorProduct.map (.id L L) f x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [BialgHom.splitCharacterMap_apply_eq_iff, val_groupLikeScalarTowerEquiv, h,
    BialgHom.map_val_eq_tmul_splitCharacterMap]
  simp

/-- **Homomorphisms from diagonalizable groups to groups of multiplicative type**: let `T` be a group of multiplicative
type over `F` and let `N` be a commutative monoid. Every homomorphism from the characters of `T` over the algebraic
closure to `N` that is invariant under the Galois group is induced by exactly one homomorphism `D(N) → T` over `F`. -/
theorem existsUnique_splitCharacterMap_eq {T : FiniteTypeCommHopfAlgCat.{0, 0} F}
    (hT : multiplicativeTypeCommHopfAlgProperty F T) {N : Type*} [CommMonoid N]
    (φ : CommHopfAlgCat.geometricCharacterGroup T.obj →* N)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup F) χ, φ (σ • χ) = φ χ) :
    ∃! f : T.obj →ₐc[F] MonoidAlgebra F N, f.splitCharacterMap (AlgebraicClosure F) = φ := by
  -- the group `T` splits over the separable closure, which has the same characters and is Galois over `F`
  have hspan := hT.span_groupLike_separableClosure_eq_top
  let e := groupLikeScalarTowerEquiv (K := AlgebraicClosure F) hspan
  obtain ⟨f, hf⟩ := BialgHom.exists_splitCharacterMap_eq hspan (φ.comp e.toMonoidHom) fun τ χ ↦ by
    have h := groupLikeScalarTowerEquiv_smul hspan (τ.liftNormal (AlgebraicClosure F)) τ
      (τ.liftNormal_commutes (AlgebraicClosure F)) χ
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [h, ← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
    exact hφ _ _
  have hf' : f.splitCharacterMap (AlgebraicClosure F) = φ := MonoidHom.ext fun χ ↦ by
    obtain ⟨χ, rfl⟩ := e.surjective χ
    exact (splitCharacterMap_groupLikeScalarTowerEquiv hspan f χ).trans (DFunLike.congr_fun hf χ)
  exact ⟨f, hf', fun f' h ↦ BialgHom.splitCharacterMap_injective hT.span_groupLike_algebraicClosure_eq_top
    (h.trans hf'.symm)⟩

/-- Over an extension that splits `T`, a homomorphism `D(N) → T → G` is given by the map of characters that belongs to
`D(N) → T`. -/
private theorem monoidAlgebraBaseChange_comp_eq {K A B : Type} [Field K] [Algebra F K] [CommRing A] [HopfAlgebra F A]
    [CommRing B] [HopfAlgebra F B] {N : Type*} [CommMonoid N] (g : B →ₐc[F] A)
    (hspan : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[F] A))) = ⊤)
    (f : A →ₐc[F] MonoidAlgebra F N) :
    (f.comp g).monoidAlgebraBaseChange K =
      (MonoidAlgebra.mapDomainBialgHom K (f.splitCharacterMap K)).comp (g.characterRestriction hspan) := by
  have h (y : MonoidAlgebra K (GroupLike K (K ⊗[F] A))) : MonoidAlgebra.scalarTensorBialgEquiv F K
      (Bialgebra.TensorProduct.map (.id K K) f (MonoidAlgebra.liftGroupLikeBialgHom y)) =
        MonoidAlgebra.mapDomainBialgHom K (f.splitCharacterMap K) y := by
    -- both sides are linear in `y`, so it is enough to compare them on the characters
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single χ a =>
      rw [← mul_one a, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
      simp [BialgHom.map_val_eq_tmul_splitCharacterMap]
  refine BialgHom.ext fun x ↦ ?_
  rw [BialgHom.monoidAlgebraBaseChange_def, TauCeti.Bialgebra.TensorProduct.map_id_comp, BialgHom.comp_apply,
    BialgHom.comp_apply, BialgHom.comp_apply, ← BialgHom.liftGroupLikeBialgHom_characterRestriction g hspan]
  exact h _

/-- **Central homomorphisms to a torus**: let `T` be a torus in a connected group `G` over `F` and let `f` be a
homomorphism from a diagonalizable group `D(N)` to `T`. Then `D(N) → T → G` is central exactly if all roots of `T`,
the nontrivial weights of `T` on the Lie algebra of `G`, are trivial on `D(N)`. -/
theorem isCentralPoint_comp_mkQuotient_iff {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
    (hG : geometricallyConnectedCommHopfAlgProperty F G.obj) {T : HopfIdeal F G.obj}
    (hT : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient G T)) {N : Type} [CommGroup N]
    (f : CommHopfAlgCat.quotient G.obj T →ₐc[F] MonoidAlgebra F N) :
    HopfAlgebra.IsCentralPoint (toConv (f.comp (CommHopfAlgCat.mkQuotient G.obj T).hom).toAlgHom) ↔
      ∀ χ ∈ T.absoluteRoots hT, f.splitCharacterMap (AlgebraicClosure F) χ.toMul = 1 := by
  have := hG.connectedSpace_algebraicClosureBaseChange
  rw [← BialgHom.isCentralPoint_monoidAlgebraBaseChange_iff (K := AlgebraicClosure F),
    ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    monoidAlgebraBaseChange_comp_eq _ (hT.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top,
    BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff]
  exact ⟨fun h χ hχ ↦ h ((HopfIdeal.mem_absoluteRoots_iff ..).mp hχ),
    fun h χ hχ ↦ h (.ofMul χ) ((HopfIdeal.mem_absoluteRoots_iff ..).mpr hχ)⟩

end Descent

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]

section Coweights

variable (D : AbsoluteRootData G ι X Y)

/-- The **central coweights** of a reductive group: the cocharacters `y ∈ Y` that are orthogonal to all roots and fixed
by the Galois group, for its action on the based root datum. They are the cocharacters over `F` of the centre of `G`;
see `centralCocharacter` and `range_centralCocharacter`. -/
def centralCoweights : AddSubgroup Y where
  carrier := {y | (∀ i, D.rootDatum.toLinearMap (D.rootDatum.root i) y = 0) ∧
    ∀ σ, RootPairing.dualGaloisAction D.galoisAction σ • y = y}
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ ↦ smul_zero _⟩
  add_mem' hy hz := ⟨fun i ↦ by rw [map_add, hy.1, hz.1, add_zero], fun σ ↦ by rw [smul_add, hy.2, hz.2]⟩
  neg_mem' hy := ⟨fun i ↦ by rw [map_neg, hy.1, neg_zero], fun σ ↦ by rw [smul_neg, hy.2]⟩

variable {D}

/-- A cocharacter `y ∈ Y` is a central coweight if it is orthogonal to all roots and fixed by the Galois group. -/
theorem mem_centralCoweights_iff {y : Y} : y ∈ centralCoweights D ↔
    (∀ i, D.rootDatum.toLinearMap (D.rootDatum.root i) y = 0) ∧
      ∀ σ, RootPairing.dualGaloisAction D.galoisAction σ • y = y :=
  Iff.rfl

/-- The Weyl group fixes the cocharacters that are orthogonal to all roots. -/
private theorem autFlip_smul_of_mem_weylGroup {y : Y} (hy : ∀ i, D.rootDatum.toLinearMap (D.rootDatum.root i) y = 0)
    {u : D.rootDatum.Aut} (hu : u ∈ D.rootDatum.weylGroup) : RootPairing.Equiv.autFlip D.rootDatum u • y = y := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    have h : D.rootDatum.flip.coroot' j y = 0 := hy j
    rw [RootPairing.Equiv.autFlip_reflection, RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, h,
      zero_smul, sub_zero]
  | one => rw [map_one, one_smul]
  | mul u u' _ _ h h' => rw [map_mul, mul_smul, h', h]
  | inv u _ h => rw [map_inv, inv_smul_eq_iff, h]

/-- A cocharacter that is orthogonal to all roots is a central coweight exactly if its pairings with the characters are
invariant under the Galois group, for its action on the maximal torus. -/
theorem mem_centralCoweights_iff_weightAction {y : Y} : y ∈ centralCoweights D ↔
    (∀ i, D.rootDatum.toLinearMap (D.rootDatum.root i) y = 0) ∧ ∀ (σ : Field.absoluteGaloisGroup F) (x : X),
      D.rootDatum.toLinearMap (D.weightAction σ x) y = D.rootDatum.toLinearMap x y := by
  refine and_congr_right fun hy ↦ forall_congr' fun σ ↦ ?_
  let t := D.torusGaloisAction σ
  have ht (x : X) : D.weightAction σ x = t • x :=
    D.characterEquiv.injective (by rw [D.characterEquiv_weightAction, D.characterEquiv_torusGaloisAction_smul])
  -- the two actions of `σ` differ by an element `u` of the Weyl group, which fixes `y`
  obtain ⟨u, hu, hσ⟩ := D.exists_weylGroup_mul_eq_galoisAction σ
  rw [RootPairing.dualGaloisAction_apply, ← hσ, map_mul, mul_smul, ← eq_inv_smul_iff, ← map_inv,
    autFlip_smul_of_mem_weylGroup hy (inv_mem hu)]
  refine ⟨fun h x ↦ ?_, fun h ↦ (LinearMap.IsPerfPair.bijective_right D.rootDatum.toLinearMap).injective
    (LinearMap.ext fun x ↦ ?_)⟩
  · rw [ht, ← toLinearMap_smul_autFlip_smul D t x y]
    exact congrArg _ h.symm
  · obtain ⟨x, rfl⟩ := MulAction.surjective t x
    exact (toLinearMap_smul_autFlip_smul D t x y).trans ((h x).symm.trans (by rw [ht]; rfl))

end Coweights

section Cocharacters

/-- The composite of a geometric character `χ` with a cocharacter `z` is `u ↦ u ^ n`, written for the group algebra of
`ℤ` and for Laurent polynomials. -/
private theorem splitCharacterMap_toMultiplicative_comp_eq_iff {A : Type} [CommRing A] [HopfAlgebra F A]
    (z : A →ₐc[F] LaurentPolynomial F) (χ : GroupLike (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] A)) (n : ℤ) :
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp z).splitCharacterMap (AlgebraicClosure F) χ =
      .ofAdd n ↔ z.baseChangeCocharacter (AlgebraicClosure F) χ.val = LaurentPolynomial.T n := by
  let K := AlgebraicClosure F
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ
  let e' := AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ
  -- the two notions of base change agree
  have h : (e.toBialgHom.comp z).monoidAlgebraBaseChange K = e'.toBialgHom.comp (z.baseChangeCocharacter K) := by
    refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ ?_))
    ext m
    refine .trans ?_ (BialgHom.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul K z a m).symm
    simp [Algebra.ofId_apply, e]
  have h' : (e.toBialgHom.comp z).monoidAlgebraBaseChange K χ.val = e' (z.baseChangeCocharacter K χ.val) :=
    DFunLike.congr_fun h _
  rw [BialgHom.monoidAlgebraBaseChange_def] at h'
  rw [BialgHom.splitCharacterMap_apply_eq_iff, ← MonoidAlgebra.scalarTensorBialgEquiv_symm_single F K]
  refine (MonoidAlgebra.scalarTensorBialgEquiv F K (G := Multiplicative ℤ)).toEquiv.eq_symm_apply.trans ?_
  exact (Eq.congr h' (AddMonoidAlgebra.toMultiplicativeBialgEquiv_single ..).symm).trans (EquivLike.injective e').eq_iff

/-- The homomorphism `z : 𝔾ₘ → T` over `F` to the maximal torus of `D` **is the cocharacter `y ∈ Y`**: its composite
with every character `x ∈ X` of `T` over the algebraic closure is `u ↦ u ^ ⟨x, y⟩`. -/
def IsTorusCocharacter (D : AbsoluteRootData G ι X Y) (y : Y)
    (z : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F) : Prop :=
  ∀ x : X, z.baseChangeCocharacter (AlgebraicClosure F) (D.characterEquiv x).toMul.val =
    LaurentPolynomial.T (D.rootDatum.toLinearMap x y)

variable {D : AbsoluteRootData G ι X Y} {y : Y} {z : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F}

/-- The condition that `z` is the cocharacter `y`, in terms of the map from the characters of `T` to `ℤ` that is
induced by `z`. -/
private theorem isTorusCocharacter_iff : IsTorusCocharacter D y z ↔ ∀ x : X,
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp z).splitCharacterMap (AlgebraicClosure F)
      (D.characterEquiv x).toMul = .ofAdd (D.rootDatum.toLinearMap x y) :=
  forall_congr' fun _ ↦ (splitCharacterMap_toMultiplicative_comp_eq_iff z _ _).symm

/-- **Galois descent for cocharacters of the maximal torus**: let `y ∈ Y` be a cocharacter of the maximal torus `T` over
the algebraic closure whose pairings with the characters are invariant under the Galois group. Then `y` is defined over
`F`: there is exactly one homomorphism `𝔾ₘ → T` over `F` that is the cocharacter `y`. -/
theorem existsUnique_isTorusCocharacter (D : AbsoluteRootData G ι X Y) {y : Y}
    (hy : ∀ (σ : Field.absoluteGaloisGroup F) (x : X),
      D.rootDatum.toLinearMap (D.weightAction σ x) y = D.rootDatum.toLinearMap x y) :
    ∃! z, IsTorusCocharacter D y z := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ
  let φ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicativeRight
      ((D.rootDatum.toLinearMap.flip y).comp D.characterEquiv.symm.toLinearMap).toAddMonoidHom
  have hφ (x : X) : φ (D.characterEquiv x).toMul = .ofAdd (D.rootDatum.toLinearMap x y) := by simp [φ]
  have hsurj : Function.Surjective fun x : X ↦ (D.characterEquiv x).toMul :=
    Additive.toMul.surjective.comp D.characterEquiv.surjective
  have h (z) : IsTorusCocharacter D y z ↔ (e.toBialgHom.comp z).splitCharacterMap (AlgebraicClosure F) = φ := by
    rw [isTorusCocharacter_iff, DFunLike.ext_iff, hsurj.forall]
    exact forall_congr' fun x ↦ by rw [hφ]
  obtain ⟨f, hf, hf'⟩ := existsUnique_splitCharacterMap_eq (T := FiniteTypeCommHopfAlgCat.quotient G D.torus)
    (D.isTorus.multiplicativeType F _) φ fun σ χ ↦ by
      obtain ⟨x, rfl⟩ := hsurj χ
      exact (congrArg φ (congrArg Additive.toMul (D.characterEquiv_weightAction σ x)).symm).trans
        ((hφ _).trans ((congrArg _ (hy σ x)).trans (hφ x).symm))
  refine ⟨e.symm.toBialgHom.comp f, (h _).mpr (.trans (congrArg _ ?_) hf), fun z hz ↦ ?_⟩
  · ext x : 1
    simp [e]
  · rw [← hf' _ ((h z).mp hz)]
    ext x : 1
    simp

/-- **Every cocharacter over `F` of the maximal torus** belongs to exactly one element of `Y`. -/
theorem existsUnique_coweight_isTorusCocharacter (D : AbsoluteRootData G ι X Y)
    (z : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F) : ∃! y, IsTorusCocharacter D y z := by
  let φ := ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp z).splitCharacterMap
    (AlgebraicClosure F)
  have hperf := LinearMap.IsPerfPair.bijective_right D.rootDatum.toLinearMap
  obtain ⟨y, hy⟩ := hperf.surjective
    ((AddMonoidHom.toMultiplicativeRight.symm φ).toIntLinearMap ∘ₗ D.characterEquiv.toLinearMap)
  have hy : IsTorusCocharacter D y z := isTorusCocharacter_iff.mpr fun x ↦
    congrArg Multiplicative.ofAdd (DFunLike.congr_fun hy x).symm
  exact ⟨y, hy, fun y' hy' ↦ hperf.injective (LinearMap.ext fun x ↦ Multiplicative.ofAdd.injective
    ((isTorusCocharacter_iff.mp hy' x).symm.trans (isTorusCocharacter_iff.mp hy x)))⟩

/-- If a cocharacter of the maximal torus is defined over `F`, then its pairings with the characters are invariant under
the Galois group. This is the converse of `existsUnique_isTorusCocharacter`. -/
theorem IsTorusCocharacter.toLinearMap_weightAction (hz : IsTorusCocharacter D y z) (σ : Field.absoluteGaloisGroup F)
    (x : X) : D.rootDatum.toLinearMap (D.weightAction σ x) y = D.rootDatum.toLinearMap x y := by
  refine Multiplicative.ofAdd.injective ((isTorusCocharacter_iff.mp hz _).symm.trans
    (.trans ?_ (isTorusCocharacter_iff.mp hz x)))
  rw [D.characterEquiv_weightAction, CommHopfAlgCat.toMul_smul]
  exact BialgHom.splitCharacterMap_smul ..

/-- The value of a character `x ∈ X` of the maximal torus at the value `z(u)` of the cocharacter `y` is `u ^ ⟨x, y⟩`,
for every unit `u` of an extension `Ω` of the algebraic closure of `F`. -/
theorem IsTorusCocharacter.lift_pointsHom (hz : IsTorusCocharacter D y z) {Ω : Type} [CommRing Ω] [Algebra F Ω]
    (i : AlgebraicClosure F →ₐ[F] Ω) (u : Ωˣ) (x : X) :
    Algebra.TensorProduct.lift i (Cocharacter.pointsHom Ω z u).ofConv (fun _ _ ↦ Commute.all _ _)
      (D.characterEquiv x).toMul.val = (u ^ D.rootDatum.toLinearMap x y : Ωˣ) := by
  let _ : Algebra (AlgebraicClosure F) Ω := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  refine (DFunLike.congr_fun (congrArg WithConv.ofConv
    (Cocharacter.baseChangePointsMulEquiv_pointsHom (S := AlgebraicClosure F) z u)) _).trans ?_
  rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, hz x]
  simp

/-- **A cocharacter over `F` of the maximal torus is central in `G` exactly if it is orthogonal to all roots.** -/
theorem IsTorusCocharacter.isCentralPoint_iff (hz : IsTorusCocharacter D y z) :
    HopfAlgebra.IsCentralPoint (toConv (z.comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom).toAlgHom) ↔
      ∀ i, D.rootDatum.toLinearMap (D.rootDatum.root i) y = 0 := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ
  have h (x : X) : (e.toBialgHom.comp z).splitCharacterMap (AlgebraicClosure F) (D.characterEquiv x).toMul = 1 ↔
      D.rootDatum.toLinearMap x y = 0 := by
    rw [isTorusCocharacter_iff.mp hz x]
    exact ofAdd_eq_one
  have he : toConv ((e.toBialgHom.comp z).comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom).toAlgHom =
      AlgHom.mapValue e.toBialgHom.toAlgHom
        (toConv (z.comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom).toAlgHom) := by
    ext a : 2
    simp [AlgHom.mapValue_apply]
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff (φ := e.toBialgHom.toAlgHom) e.injective, ← he,
    isCentralPoint_comp_mkQuotient_iff ((reductiveCommHopfAlgProperty_iff F G).mp D.reductive).2.1 D.isTorus]
  simp only [D.mem_absoluteRoots_iff, forall_exists_index, forall_apply_eq_imp_iff, h]

/-- The cocharacter `𝔾ₘ → T` over `F` of the maximal torus that belongs to a central coweight. -/
noncomputable def centralTorusCocharacter (y : centralCoweights D) :
    CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F :=
  (existsUnique_isTorusCocharacter D (mem_centralCoweights_iff_weightAction.mp y.2).2).choose

/-- The **central cocharacter** `𝔾ₘ → T → G` over `F` that belongs to a central coweight. -/
noncomputable def centralCocharacter (y : centralCoweights D) : G.obj →ₐc[F] LaurentPolynomial F :=
  (centralTorusCocharacter y).comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom

/-- The cocharacter that belongs to a central coweight `y` is the cocharacter `y` of the maximal torus. -/
theorem isTorusCocharacter_centralTorusCocharacter (y : centralCoweights D) :
    IsTorusCocharacter D (y : Y) (centralTorusCocharacter y) :=
  (existsUnique_isTorusCocharacter D (mem_centralCoweights_iff_weightAction.mp y.2).2).choose_spec.1

/-- The cocharacter that belongs to a central coweight `y` is the only one that is the cocharacter `y`. -/
theorem IsTorusCocharacter.eq_centralTorusCocharacter {y : centralCoweights D} (hz : IsTorusCocharacter D (y : Y) z) :
    z = centralTorusCocharacter y :=
  (existsUnique_isTorusCocharacter D hz.toLinearMap_weightAction).unique hz
    (isTorusCocharacter_centralTorusCocharacter y)

/-- The cocharacter `𝔾ₘ → G` that belongs to a central coweight is **central**: its values lie in the centre of `G`,
also over every `F`-algebra. -/
theorem isCentralPoint_centralCocharacter (y : centralCoweights D) :
    HopfAlgebra.IsCentralPoint (toConv (centralCocharacter y).toAlgHom) :=
  (isTorusCocharacter_centralTorusCocharacter y).isCentralPoint_iff.mpr y.2.1

/-- The central cocharacter that belongs to `y` determines `y`. -/
theorem centralCocharacter_injective : Function.Injective (centralCocharacter (D := D)) := fun y y' h ↦ by
  have hz : centralTorusCocharacter y = centralTorusCocharacter y' := BialgHom.ext fun a ↦ by
    obtain ⟨a, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ _ a
    exact DFunLike.congr_fun h a
  exact Subtype.ext ((existsUnique_coweight_isTorusCocharacter D _).unique
    (isTorusCocharacter_centralTorusCocharacter y) (hz ▸ isTorusCocharacter_centralTorusCocharacter y'))

/-- The product of the cocharacters `y` and `y'` of the maximal torus is the cocharacter `y + y'`. -/
private theorem IsTorusCocharacter.convMul [Coalgebra.IsCocomm F (CommHopfAlgCat.quotient G.obj D.torus)] {y' : Y}
    {z' : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F} (hz : IsTorusCocharacter D y z)
    (hz' : IsTorusCocharacter D y' z') : IsTorusCocharacter D (y + y') (toConv z * toConv z').ofConv := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ
  have h : e.toBialgHom.comp (toConv z * toConv z').ofConv =
      (toConv (e.toBialgHom.comp z) * toConv (e.toBialgHom.comp z')).ofConv := by
    simpa only [BialgHom.convPostcomp_apply] using
      congrArg ofConv (map_mul (BialgHom.convPostcomp _ e.toBialgHom) (toConv z) (toConv z'))
  refine isTorusCocharacter_iff.mpr fun x ↦ ?_
  rw [h, BialgHom.splitCharacterMap_convMul, mul_apply]
  exact (congrArg₂ (· * ·) (isTorusCocharacter_iff.mp hz x) (isTorusCocharacter_iff.mp hz' x)).trans
    ((ofAdd_add _ _).symm.trans (congrArg _ (map_add _ y y').symm))

/-- The values of the product of two cocharacters of a commutative group are the products of the values. -/
private theorem pointsHom_convMul {A B : Type*} [CommRing A] [HopfAlgebra F A] [Coalgebra.IsCocomm F A] [CommRing B]
    [Algebra F B] (z z' : WithConv (A →ₐc[F] LaurentPolynomial F)) (u : Bˣ) :
    Cocharacter.pointsHom B (z * z').ofConv u =
      Cocharacter.pointsHom B z.ofConv u * Cocharacter.pointsHom B z'.ofConv u := by
  have h (w : WithConv (A →ₐc[F] LaurentPolynomial F)) : Cocharacter.pointsHom B w.ofConv u =
      AlgHom.mapValue (laurentEval (R := F) u) (BialgHom.convToAlgHom F _ _ w) := by
    ext a
    simp [Cocharacter.pointsHom_apply, AlgHom.mapValue_apply]
  rw [h, h, h, map_mul, map_mul]

/-- The central cocharacter that belongs to a sum of central coweights is the product of the ones that belong to the
summands. -/
theorem pointsHom_centralCocharacter_add {A : Type*} [CommRing A] [Algebra F A] (y y' : centralCoweights D) (u : Aˣ) :
    Cocharacter.pointsHom A (centralCocharacter (y + y')) u =
      Cocharacter.pointsHom A (centralCocharacter y) u * Cocharacter.pointsHom A (centralCocharacter y') u := by
  have : Coalgebra.IsCocomm F (CommHopfAlgCat.quotient G.obj D.torus) := D.isTorus.isCocomm
  have h := IsTorusCocharacter.eq_centralTorusCocharacter (y := y + y')
    ((isTorusCocharacter_centralTorusCocharacter y).convMul (isTorusCocharacter_centralTorusCocharacter y'))
  simp only [centralCocharacter, ← mapDomain_pointsHom, ← h, pointsHom_convMul, map_mul]

/-- Over an algebraically closed field, every maximal torus contains the image of every central cocharacter. -/
private theorem apply_eq_zero_of_isMaximalTorus {K : Type} [Field K] [IsAlgClosed K]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} K} {T : HopfIdeal K G.obj} (hT : HopfIdeal.IsMaximalTorus K G.obj T)
    {z : G.obj →ₐc[K] LaurentPolynomial K} (hz : HopfAlgebra.IsCentralPoint (toConv z.toAlgHom)) {a : G.obj}
    (ha : a ∈ T) : z a = 0 := by
  -- the image of `z` is a torus, so it lies in a maximal torus, which is conjugate to `T`
  obtain ⟨T', hT', h⟩ := HopfIdeal.exists_isMaximalTorus_le G
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom z))
  obtain ⟨g, rfl⟩ := hT.exists_conjugate_eq h
  have hg : HopfAlgebra.pointConjugationAlgHom g⁻¹ a ∈ T.conjugate g := by
    rwa [HopfIdeal.mem_conjugate, ← AlgHom.comp_apply, ← HopfAlgebra.pointConjugationAlgHom_mul, inv_mul_cancel,
      HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]
  -- conjugation does not change `z`
  exact (DFunLike.congr_fun (hz.comp_pointConjugationAlgHom_eq_self g⁻¹) a).symm.trans
    ((HopfIdeal.mem_ker z).mp (hT' hg))

/-- **The maximal torus contains the images of all central cocharacters** over `F`: a central cocharacter vanishes on
the ideal of the maximal torus. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.apply_eq_zero_of_mem_torus (D : AbsoluteRootData G ι X Y)
    {z : G.obj →ₐc[F] LaurentPolynomial F} (hz : HopfAlgebra.IsCentralPoint (toConv z.toAlgHom)) {a : G.obj}
    (ha : a ∈ D.torus) : z a = 0 := by
  let K := AlgebraicClosure F
  have hK : HopfAlgebra.IsCentralPoint (toConv (z.baseChangeCocharacter K).toAlgHom) := by
    rw [← HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff (k := F)]
    convert hz.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId F K)) using 1
    ext x
    simp [AlgHom.mapValue_apply]
  have h := apply_eq_zero_of_isMaximalTorus (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) G)
    D.isMaximalTorus_baseChange hK (CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal ha)
  rw [BialgHom.baseChangeCocharacter_tmul, one_smul] at h
  exact AddMonoidAlgebra.mapAlgHom_injective (FaithfulSMul.algebraMap_injective F K) (h.trans (map_zero _).symm)

/-- **Every central cocharacter belongs to a central coweight**: the cocharacters `𝔾ₘ → G` over `F` with central image
are exactly the cocharacters `centralCocharacter y`. By `centralCocharacter_injective` the element `y` is unique. -/
theorem range_centralCocharacter (D : AbsoluteRootData G ι X Y) :
    Set.range (centralCocharacter (D := D)) = {z | HopfAlgebra.IsCentralPoint (toConv z.toAlgHom)} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr isCentralPoint_centralCocharacter) fun z hz ↦ ?_
  -- the cocharacter `z` factors through the maximal torus
  let t : CommHopfAlgCat.quotient G.obj D.torus →ₐc[F] LaurentPolynomial F :=
    (CommHopfAlgCat.liftQuotient D.torus (CommHopfAlgCat.ofHom z) fun _ ↦ hz.apply_eq_zero_of_mem_torus D).hom
  have ht : t.comp (CommHopfAlgCat.mkQuotient G.obj D.torus).hom = z :=
    congrArg (·.hom) (CommHopfAlgCat.mkQuotient_comp_liftQuotient D.torus (CommHopfAlgCat.ofHom z) _)
  obtain ⟨y, hy, -⟩ := existsUnique_coweight_isTorusCocharacter D t
  let y' : centralCoweights D := ⟨y, mem_centralCoweights_iff_weightAction.mpr
    ⟨hy.isCentralPoint_iff.mp (ht.symm ▸ hz), hy.toLinearMap_weightAction⟩⟩
  exact ⟨y', by rw [centralCocharacter, ← hy.eq_centralTorusCocharacter (y := y'), ht]⟩

end Cocharacters

end Functoriality
