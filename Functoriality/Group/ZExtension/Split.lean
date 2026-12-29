/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.SplitRootData
public import Functoriality.Group.ZExtension.AbsoluteRootData
public import Functoriality.Group.ZExtension.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.ZExtension.Characters
import Functoriality.Group.ZExtension.InducedTorus
import Functoriality.Group.ZExtension.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Rational
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Quotients of split groups by central tori

Let `E → M` be a surjective homomorphism of affine groups over a field `k` whose kernel is a central torus, and let `T`
be a split maximal torus of `E` with coordinates, so that its character group is `ℤʳ`. Then the image of `T` in `M` is a
split maximal torus (`splitMaximalTorusImage`). Its characters are a subgroup of `ℤʳ`, and coordinates are given by an
injective map `ℤˢ → ℤʳ`.

Assume that `T` and a root datum `P'` on `ℤʳ` satisfy the assumptions of `AbsoluteRootData.ofSplit` in
`Functoriality/Group/SplitRootData.lean`: the roots are the nontrivial weights of `T` on the Lie algebra, and the
reflections are induced by points of `E` over `k`. Let `P` be a root datum on `ℤˢ` such that `ℤˢ → ℤʳ` belongs to a
morphism `f : P.Hom P'`. Then the image of `T` and `P` satisfy these assumptions as well
(`range_root_eq_nontrivialAdjointWeights_of_hom`, `exists_mem_weylGroup_reflection_of_hom`), so both groups have an
absolute root datum by `AbsoluteRootData.ofSplit`. The morphism `f` is the one that is induced by `E → M`
(`isInducedRootHom_ofSplit`). In this way one obtains the induced morphism of root data in examples; see
`Functoriality/Examples/GeneralLinearZExtension.lean`.

If the Galois group acts trivially on the based root datum of `E`, for example if `E` is split, then central tori of
`E` are split. So `E → M` is a z-extension if and only if the derived group of `E` is simply connected
(`isZExtension_iff_of_galoisAction_eq_one`).
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace Functoriality

universe u

variable {k : Type u} [Field k] {M E : FiniteTypeCommHopfAlgCat.{u, u} k} {p : M ⟶ E}

/-! ### The image of a split maximal torus -/

variable {r s : ℕ}

/-- **The image of a split maximal torus.** Let `E → M` be a surjective homomorphism of affine groups whose kernel is a
torus, let `T` be a split maximal torus of `E` with character group `ℤʳ`, and let `π` be a closed immersion of the split
torus with character group `ℤˢ` into `M`. If the homomorphism `T → M` is the composition of `π` with the homomorphism of
split tori that belongs to an injective map `e : ℤˢ → ℤʳ` on characters, then `π` is a split maximal torus of `M`. -/
noncomputable def splitMaximalTorusImage (T : SplitMaximalTorus k E.obj r)
    (hp : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hN : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    (π : M.obj ⟶ (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin s)))).obj)
    (hπ : Function.Surjective π.hom) {e : (ULift.{u} (Fin s) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)}
    (he : Function.Injective e) (h : T.coordinateMap.hom.comp p.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k e.toAddMonoidHom.toMultiplicative).comp π.hom) :
    SplitMaximalTorus k M.obj s where
  coordinateMap := π
  surjective := hπ
  maximal K _ _ _ := by
    have hK := (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p.hom hp).baseChange K
    have hker : HopfIdeal.kerOfSurjective π.hom hπ = T.definingIdeal.comap p.hom.hom := by
      ext x
      have hx : T.coordinateMap.hom (p.hom.hom x) =
          MonoidAlgebra.mapDomainBialgHom k e.toAddMonoidHom.toMultiplicative (π.hom x) := DFunLike.congr_fun h x
      rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_comap, SplitMaximalTorus.mem_definingIdeal, hx]
      exact (map_eq_zero_iff _ (MonoidAlgebra.mapDomain_injective he)).symm
    rw [hker, baseChangeHopfIdeal_comap]
    exact isMaximalTorus_comap (Q := FiniteTypeCommHopfAlgCat.baseChange (K := K) M)
      (G := FiniteTypeCommHopfAlgCat.baseChange (K := K) E) (CommHopfAlgCat.baseChangeMap (K := K) p.hom)
      hK.faithfullyFlat
      ((torusCommHopfAlgProperty K).prop_of_iso (ObjectProperty.isoMk _ hK.kernelIso.symm) (hN.baseChange K))
      (T.isMaximalTorus_geometricFiber K)

/-- The coordinates of the image of a split maximal torus. -/
@[simp]
theorem splitMaximalTorusImage_coordinateMap (T : SplitMaximalTorus k E.obj r)
    (hp : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hN : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    (π : M.obj ⟶ (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin s)))).obj)
    (hπ : Function.Surjective π.hom) {e : (ULift.{u} (Fin s) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)}
    (he : Function.Injective e) (h : T.coordinateMap.hom.comp p.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k e.toAddMonoidHom.toMultiplicative).comp π.hom) :
    (splitMaximalTorusImage T hp hN π hπ he h).coordinateMap = π := rfl

/-! ### Root data -/

section

variable {S : SplitMaximalTorus k M.obj s} {T : SplitMaximalTorus k E.obj r} {ι ι' Y Y' : Type*} [AddCommGroup Y]
  [AddCommGroup Y'] {P : RootDatum ι (ULift.{u} (Fin s) →₀ ℤ) Y} {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
  {f : P.Hom P'} (h : T.coordinateMap.hom.comp p.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k f.weightMap.toAddMonoidHom.toMultiplicative).comp S.coordinateMap.hom)

include h

/-- **The roots of a quotient by a central torus.** Let `E → M` be a surjective homomorphism of affine groups whose
kernel is a central torus, and let it map the split maximal torus `T` of `E` to the split maximal torus `S` of `M`, such
that the map on characters belongs to a morphism `f : P.Hom P'` of root data and is injective. If the roots of `P'` are
the nontrivial weights of `T` on the Lie algebra of `E`, then the roots of `P` are the nontrivial weights of `S` on the
Lie algebra of `M`. -/
theorem range_root_eq_nontrivialAdjointWeights_of_hom (hf : Function.Injective f.weightMap)
    (hp : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat) (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral)
    (hN : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (P'.root i)) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Set.range (fun i ↦ Multiplicative.ofAdd (P.root i)) =
      Derivation.nontrivialAdjointWeights S.coordinateMap.hom := by
  have hf' : Function.Injective f.weightMap.toAddMonoidHom.toMultiplicative := hf
  refine hf'.image_injective ?_
  rw [← nontrivialAdjointWeights_mapDomain (Q := M.obj) S.coordinateMap.hom hf', ← h,
    nontrivialAdjointWeights_comp_of_isCentral hp hc hN.reductive.smooth, ← hroot, ← Set.range_comp,
    ← f.indexEquiv.surjective.range_comp]
  exact congrArg _ (funext fun i ↦ congrArg Multiplicative.ofAdd (f.root_weightMap_apply _ _ i))

/-- **The reflections of a quotient.** Let the homomorphism `E → M` map the split maximal torus `T` of `E` to the split
maximal torus `S` of `M`, such that the map on characters belongs to a morphism `f : P.Hom P'` of root data and is
injective. Let `i` be the index of a root of `P`. If the reflection of `P'` that corresponds to `i` is induced by a
normalizing point of `E` over `k`, then the reflection of `P` is induced by a normalizing point of `M` over `k`. -/
theorem exists_mem_weylGroup_reflection_of_hom (hf : Function.Injective f.weightMap) {i : ι}
    (hrefl : ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ m, w (Multiplicative.ofAdd m) = Multiplicative.ofAdd (P'.reflection (f.indexEquiv i) m)) :
    ∃ w ∈ BialgHom.weylGroup S.coordinateMap.hom S.surjective,
      ∀ m, w (Multiplicative.ofAdd m) = Multiplicative.ofAdd (P.reflection i m) := by
  obtain ⟨w, hw, hw'⟩ := hrefl
  let w₀ : MulAut (Multiplicative (ULift.{u} (Fin s) →₀ ℤ)) := (P.reflection i).toAddEquiv.toMultiplicative
  refine ⟨w₀, mem_weylGroup_of_comp_eq _ _ hf h (w₀ := w₀) (fun χ ↦ ?_) hw, fun m ↦ rfl⟩
  exact (congrArg Multiplicative.ofAdd (f.weightMap_reflection i χ.toAdd)).trans (hw' _).symm

end

/-- **The induced morphism of root data.** Let the homomorphism `E → M` of connected reductive groups map the split
maximal torus `T` of `E` to the split maximal torus `S` of `M`, such that the map on characters belongs to a morphism
`f : P.Hom P'` of root data. Then `f` is a morphism between the absolute root data of `M` and `E` that is induced by
`E → M`. -/
theorem isInducedRootHom_ofSplit {F : Type} [Field F] {M E : FiniteTypeCommHopfAlgCat.{0, 0} F} {p : M ⟶ E}
    {S : SplitMaximalTorus F M.obj s} {T : SplitMaximalTorus F E.obj r} {ι ι' Y Y' : Type} [AddCommGroup Y]
    [AddCommGroup Y'] {P : RootDatum ι (ULift.{0} (Fin s) →₀ ℤ) Y} {P' : RootDatum ι' (ULift.{0} (Fin r) →₀ ℤ) Y'}
    {f : P.Hom P'} (h : T.coordinateMap.hom.comp p.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom F f.weightMap.toAddMonoidHom.toMultiplicative).comp S.coordinateMap.hom)
    (hM : reductiveCommHopfAlgProperty F M) (hE : reductiveCommHopfAlgProperty F E) (b : P.Base) (b' : P'.Base)
    (hroot) (hrefl) (hroot') (hrefl') :
    IsInducedRootHom p (AbsoluteRootData.ofSplit hM S P b hroot hrefl)
      (AbsoluteRootData.ofSplit hE T P' b' hroot' hrefl') f := by
  have h₀ (x : M.obj) : T.coordinateMap.hom (p.hom.hom x) = MonoidAlgebra.mapDomainBialgHom F
      f.weightMap.toAddMonoidHom.toMultiplicative (S.coordinateMap.hom x) := DFunLike.congr_fun h x
  have hle : S.definingIdeal.map p.hom.hom ≤ T.definingIdeal := HopfIdeal.map_le_iff.2 fun x hx ↦ by
    rw [SplitMaximalTorus.mem_definingIdeal] at hx ⊢
    rw [h₀, hx, map_zero]
  -- the homomorphism `T → S` over the algebraic closure
  let ψ := Bialgebra.TensorProduct.map (.id (AlgebraicClosure F) (AlgebraicClosure F))
    (CommHopfAlgCat.quotientMap S.definingIdeal T.definingIdeal p.hom hle).hom
  have hψ (a : AlgebraicClosure F) (x : M.obj) : ψ (a ⊗ₜ (CommHopfAlgCat.mkQuotient M.obj S.definingIdeal).hom x) =
      a ⊗ₜ (CommHopfAlgCat.mkQuotient E.obj T.definingIdeal).hom (p.hom.hom x) :=
    congrArg (fun f : M.obj ⟶ CommHopfAlgCat.quotient E.obj T.definingIdeal ↦ a ⊗ₜ[F] f.hom x)
      (CommHopfAlgCat.mkQuotient_comp_quotientMap _ _ p.hom hle)
  have hψ' (x : AlgebraicClosure F ⊗[F] M.obj) :
      ψ (Bialgebra.TensorProduct.map (.id (AlgebraicClosure F) (AlgebraicClosure F))
        (CommHopfAlgCat.mkQuotient M.obj S.definingIdeal).hom x) =
      Bialgebra.TensorProduct.map (.id (AlgebraicClosure F) (AlgebraicClosure F))
        (CommHopfAlgCat.mkQuotient E.obj T.definingIdeal).hom
          (Bialgebra.TensorProduct.map (.id (AlgebraicClosure F) (AlgebraicClosure F)) p.hom.hom x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => exact hψ a x
  refine ⟨ψ.mapGroupLike, ⟨1, ψ, fun x ↦ ?_, rfl⟩, fun x ↦ GroupLike.val_injective ?_⟩
  · rw [HopfAlgebra.pointConjugationAlgHom_one, AlgHom.id_apply]
    exact hψ' x
  · -- let `y` be a function on `M` that restricts to the character `x` of `S`
    obtain ⟨y, hy⟩ := S.surjective (MonoidAlgebra.single (Multiplicative.ofAdd x) 1)
    have hy' : T.coordinateMap.hom (p.hom.hom y) = MonoidAlgebra.single (Multiplicative.ofAdd (f.weightMap x)) 1 := by
      rw [h₀, hy]
      exact MonoidAlgebra.mapDomainBialgHom_single ..
    have h₁ := SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq S hy
    have h₂ := SplitMaximalTorus.val_characterEquiv_of_coordinateMap_eq T hy'
    exact (h₂.trans ((hψ 1 y).symm.trans (congrArg ψ h₁).symm)).trans (ψ.val_mapGroupLike _).symm

/-! ### Z-extensions of split groups -/

/-- **Z-extensions and inner forms of split groups.** Let `E → M` be a surjective homomorphism of connected reductive
groups whose kernel is a central torus, and assume that the Galois group acts trivially on the based root datum of `E`,
for example that `E` is split. Then the kernel is a split torus, so `E → M` is a z-extension if and only if the derived
group of `E` is simply connected. -/
theorem isZExtension_iff_of_galoisAction_eq_one (hp : p.hom.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hc : (CommHopfAlgCat.kernelHopfIdeal p.hom).IsCentral)
    (hN : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom)))
    {ι ι' X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
    (D : AbsoluteRootData M ι X Y) (D' : AbsoluteRootData E ι' X' Y') (hD' : D'.galoisAction = 1) :
    IsZExtension p ↔ HasSimplyConnectedDerivedGroup E := by
  refine ⟨fun h ↦ h.hasSimplyConnectedDerivedGroup, fun hE ↦ ⟨hp, hc, ⟨hN, isInduced_of_split ?_⟩, hE⟩⟩
  let i : E ⟶ FiniteTypeCommHopfAlgCat.quotient E (CommHopfAlgCat.kernelHopfIdeal p.hom) :=
    ObjectProperty.homMk (CommHopfAlgCat.mkQuotient E.obj (CommHopfAlgCat.kernelHopfIdeal p.hom))
  obtain ⟨-, r, -, -, -, -, -, -, hr, hrσ⟩ := exists_rootHom_of_isShortExact (i := i)
    (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p.hom hp) hc hN D D'
  -- all characters of the kernel are restrictions of characters of the maximal torus of `E`
  refine hN.splitTorusCommHopfAlgProperty_iff_forall_smul_eq.2 fun σ χ ↦ ?_
  obtain ⟨x, hx⟩ := hr (Additive.ofMul χ)
  obtain ⟨x, rfl⟩ := D'.characterEquiv.surjective x
  have h := hrσ σ x
  rw [hD', one_apply, one_smul, hx] at h
  exact (congrArg Additive.toMul h).symm

end Functoriality
