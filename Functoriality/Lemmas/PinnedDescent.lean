/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PinningConjugacy
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Isomorphisms that respect pinnings are defined over small fields

Let `K` be an algebraically closed field, and `k` a perfect subfield. Let `S₁` and `S₂` be split reductive groups over
`k` with pinnings.

* An isomorphism of `S₁` and `S₂` over `K` that respects the pinnings, up to a renaming of the characters of the tori,
  is defined over `k` (`HasRootDatum.exists_iso_baseChangeMap_eq`). Its conjugates under the automorphisms of `K` over
  `k` respect the pinnings, too, so they are equal to it, and `k` is the fixed field of these automorphisms.
* Let `S₁` and `S₂` be isomorphic over `K` to the same group `H` over a field `F` between `k` and `K`. Then the two
  isomorphisms differ by an isomorphism of `S₁` and `S₂` over `k` and the conjugation with a point `g` of `H` over `K`.
  This conjugation commutes with all automorphisms of `K` over `F` that act on `S₁` and `S₂` through automorphisms that
  respect the pinnings (`HasRootDatum.exists_pointConjugationAlgHom_eq`).

Both statements rest on the conjugates of a pinning under an automorphism `τ` of `K`: the torus, the Borel subgroup and
the root vectors are transported by `τ`. A pinning that is defined over `k` is its own conjugate if `τ` fixes `k`.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

universe u v w

section Conjugate

variable {K : Type u} [Field K] {G G' : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K G] [Algebra.Smooth K G]
  [Algebra.FiniteType K G'] [Algebra.Smooth K G'] {r : ℕ}

/-- Let `t` be a semilinear automorphism of the coordinate algebra of `G`, for the automorphism `τ` of the field. The
pinning `Q'` is the conjugate of the pinning `Q` if the torus, the Borel subgroup and the root vectors of `Q'` are
obtained from those of `Q` by the action of `t` and `τ`. -/
private structure IsConjugatePinning (τ : K →+* K) (t : G → G) (Q Q' : Pinning K G r) : Prop where
  torus (a : G) : Q'.torus.coordinateMap.hom (t a) = MonoidAlgebra.mapRingHom _ τ (Q.torus.coordinateMap.hom a)
  borel (a : G) : t a ∈ Q'.borel ↔ a ∈ Q.borel
  isSimpleRoot (α) : Q'.torus.IsSimpleRoot Q'.borel α ↔ Q.torus.IsSimpleRoot Q.borel α
  rootVector (α) (h : Q.torus.IsSimpleRoot Q.borel α) (h' : Q'.torus.IsSimpleRoot Q'.borel α) (a : G) :
    Q'.rootVector ⟨α, h'⟩ (Bialgebra.cotangentMap K G (t a)) = τ (Q.rootVector ⟨α, h⟩ (Bialgebra.cotangentMap K G a))

namespace IsConjugatePinning

variable {τ : K →+* K} {t : G → G}

/-- The conjugate of a pinning is unique. -/
private theorem eq (ht : Function.Surjective t) {Q Q₁ Q₂ : Pinning K G r} (h₁ : IsConjugatePinning τ t Q Q₁)
    (h₂ : IsConjugatePinning τ t Q Q₂) : Q₁ = Q₂ := by
  refine Pinning.ext_rootVector (SplitMaximalTorus.ext (_root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_)))
    (HopfIdeal.ext fun a ↦ ?_) fun α hα₁ hα₂ ↦ LinearMap.ext fun x ↦ ?_
  · obtain ⟨a, rfl⟩ := ht a
    exact (h₁.torus _).trans (h₂.torus _).symm
  · obtain ⟨a, rfl⟩ := ht a
    exact (h₁.borel _).trans (h₂.borel _).symm
  · obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective K G x
    obtain ⟨a, rfl⟩ := ht a
    exact (h₁.rootVector α ((h₁.isSimpleRoot α).mp hα₁) hα₁ _).trans (h₂.rootVector α _ hα₂ _).symm

/-- The conjugate of the transport of a pinning along an isomorphism is the transport of the conjugate along the
conjugate isomorphism. -/
private theorem comapOfIso {Q Q' : Pinning K G r} (h : IsConjugatePinning τ t Q Q') {t' : G' → G'} {e e' : G' ≅ G}
    (he : ∀ a, e'.hom.hom (t' a) = t (e.hom.hom a)) :
    IsConjugatePinning τ t' (Q.comapOfIso e) (Q'.comapOfIso e') where
  torus a := by
    rw [Pinning.comapOfIso_torus, Pinning.comapOfIso_torus]
    simp only [SplitMaximalTorus.hom_comapOfIso_coordinateMap, BialgHom.comp_apply]
    exact (congrArg _ (he a)).trans (h.torus _)
  borel a := by
    rw [Pinning.comapOfIso_borel, Pinning.comapOfIso_borel, HopfIdeal.mem_comapOfSurjective,
      HopfIdeal.mem_comapOfSurjective, he, h.borel]
  isSimpleRoot α := by
    rw [Pinning.isSimpleRoot_comapOfIso_iff, Pinning.isSimpleRoot_comapOfIso_iff, h.isSimpleRoot]
  rootVector α hα hα' a := by
    rw [Pinning.comapOfIso_rootVector, Pinning.comapOfIso_rootVector, Derivation.dualCotangentMap_apply_cotangentMap,
      Derivation.dualCotangentMap_apply_cotangentMap, he, h.rootVector]

/-- Conjugation of pinnings commutes with a renaming of the characters of the torus. -/
private theorem reindex {Q Q' : Pinning K G r} (h : IsConjugatePinning τ t Q Q')
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    IsConjugatePinning τ t (Q.reindex φ) (Q'.reindex φ) where
  torus a := by
    rw [Pinning.reindex_torus, Pinning.reindex_torus]
    simp only [SplitMaximalTorus.reindex_coordinateMap, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
      SplitTorus.hom_characterCoordinateRingIso_hom]
    rw [h.torus]
    exact (MonoidAlgebra.mapRingHom_domCongr τ (AddEquiv.toMultiplicative φ) _).symm
  borel a := by rw [Pinning.reindex_borel, Pinning.reindex_borel, h.borel]
  isSimpleRoot α := by rw [Pinning.isSimpleRoot_reindex_iff, Pinning.isSimpleRoot_reindex_iff, h.isSimpleRoot]
  rootVector α hα hα' a := by
    rw [Pinning.reindex_rootVector, Pinning.reindex_rootVector]
    exact h.rootVector _ _ _ a

end IsConjugatePinning

variable {k : Type u} [Field k] [Algebra k K] {S : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k S]
  [Algebra.Smooth k S]

/-- An automorphism of the scalars fixes the elements with coefficients in the ground field. -/
private theorem mapRingHom_mapAlgHom {M : Type u} [CommGroup M] (τ : K ≃ₐ[k] K) (z : MonoidAlgebra k M) :
    MonoidAlgebra.mapRingHom M (τ : K →+* K) (MonoidAlgebra.mapAlgHom M (Algebra.ofId k K) z) =
      MonoidAlgebra.mapAlgHom M (Algebra.ofId k K) z := by
  ext
  simp [Algebra.ofId_apply]

/-- A pinning that is defined over the ground field is its own conjugate under every automorphism of the scalars. -/
private theorem isConjugatePinning_baseChange (τ : K ≃ₐ[k] K) (p : Pinning k S r) :
    IsConjugatePinning (G := CommHopfAlgCat.baseChange (K := K) S) (τ : K →+* K) (fun a : K ⊗[k] S ↦ τ • a)
      (p.baseChange K) (p.baseChange K) where
  torus a := by
    have h : ActsThrough τ (p.baseChange K).torus.coordinateMap.hom (MulEquiv.refl _) := by
      refine actsThrough_of_span (span_one_tmul_eq_top (X := (_root_.id : S → S)) (by simp)) ?_
      rintro _ ⟨s, rfl⟩
      rw [ScalarAut.smul_tmul, map_one, Pinning.baseChange_torus,
        SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul, MonoidAlgebra.domCongr_refl]
      exact (mapRingHom_mapAlgHom τ _).symm
    exact (h a).trans (by rw [MonoidAlgebra.domCongr_refl]; rfl)
  borel a := by
    have h (σ : K ≃ₐ[k] K) {x : K ⊗[k] S} (hx : x ∈ (p.baseChange K).borel) : σ • x ∈ (p.baseChange K).borel := by
      rw [Pinning.baseChange_borel] at hx ⊢
      rw [← ScalarAut.tensorProductMap_eq_smul]
      exact CommHopfAlgCat.map_mem_baseChangeHopfIdeal p.borel σ.toAlgHom hx
    refine ⟨fun ha ↦ ?_, h τ⟩
    have h' := h τ⁻¹ ha
    have h'' : τ⁻¹ • τ • (a : K ⊗[k] S) = a := inv_smul_smul τ a
    rwa [h''] at h'
  isSimpleRoot α := Iff.rfl
  rootVector α hα hα' a := by
    rw [Pinning.baseChange_rootVector]
    induction a using TensorProduct.inductionOn with
    | tmul c s =>
      have h (c : K) : Derivation.cotangentDualBaseChangeEquiv k K S
          (1 ⊗ₜ p.rootVector ⟨α, (p.isSimpleRoot_baseChange_iff K _).mp hα⟩)
            (Bialgebra.cotangentMap K (K ⊗[k] S) (c ⊗ₜ s)) =
          c * algebraMap k K (p.rootVector ⟨α, (p.isSimpleRoot_baseChange_iff K _).mp hα⟩
            (Bialgebra.cotangentMap k S s)) := by
        rw [Bialgebra.cotangentMap_tmul, map_smul,
          Derivation.cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, one_mul, smul_eq_mul]
      dsimp only
      rw [ScalarAut.smul_tmul]
      refine (h _).trans (.trans ?_ (congrArg τ (h c)).symm)
      rw [map_mul, τ.commutes]
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- The action of an automorphism of the scalars is surjective. -/
private theorem smul_surjective {k A : Type u} [Field k] [Algebra k K] [CommRing A] [Algebra k A] (τ : K ≃ₐ[k] K) :
    Function.Surjective fun a : K ⊗[k] A ↦ τ • a :=
  fun a ↦ ⟨τ⁻¹ • a, smul_inv_smul τ a⟩

end Conjugate

section Descent

variable {k K X : Type u} {ι : Type v} {Y : Type w} [Field k] [Field K] [Algebra k K]
  {S₁ S₂ : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k S₁] [Algebra.Smooth k S₁] [Algebra.FiniteType k S₂]
  [Algebra.Smooth k S₂] {r : ℕ} [IsAlgClosed K] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}

/-- **An isomorphism that respects pinnings defined over the ground field is defined over the ground field.** Let `K` be
an algebraically closed extension of a perfect field `k`, and let `S₁` and `S₂` be reductive groups over `k` with
pinnings `p₁` and `p₂`. An isomorphism `e` over `K` that carries `p₁` to `p₂`, up to a renaming of the characters of the
torus, is the base change of an isomorphism over `k`: the conjugates of `e` have the same property, and such an
isomorphism is unique. -/
theorem HasRootDatum.exists_iso_baseChangeMap_eq [PerfectField k]
    {π : K ⊗[k] S₂ →ₐc[K] MonoidAlgebra K (Multiplicative X)} [ConnectedSpace (PrimeSpectrum (K ⊗[k] S₂))]
    (h : HasRootDatum π P) (b : P.Base) (p₁ : Pinning k S₁ r) (p₂ : Pinning k S₂ r)
    (e : CommHopfAlgCat.baseChange (K := K) S₂ ≅ CommHopfAlgCat.baseChange (K := K) S₁)
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (he : (p₁.baseChange K).comapOfIso e = (p₂.baseChange K).reindex φ) :
    ∃ ψ : S₂ ≅ S₁, CommHopfAlgCat.baseChangeMap (K := K) ψ.hom = e.hom := by
  have key (τ : K ≃ₐ[k] K) : e.hom.hom.scalarConj τ = e.hom.hom := by
    -- the conjugate of the isomorphism
    let e' : CommHopfAlgCat.baseChange (K := K) S₂ ≅ CommHopfAlgCat.baseChange (K := K) S₁ :=
      { hom := _root_.CommHopfAlgCat.ofHom (e.hom.hom.scalarConj τ)
        inv := _root_.CommHopfAlgCat.ofHom (e.inv.hom.scalarConj τ)
        hom_inv_id := by
          refine _root_.CommHopfAlgCat.hom_ext ((BialgHom.scalarConj_comp τ _ _).symm.trans ?_)
          rw [← _root_.CommHopfAlgCat.hom_comp, e.hom_inv_id]
          exact AlgEquiv.scalarConj_bialgHom_id τ
        inv_hom_id := by
          refine _root_.CommHopfAlgCat.hom_ext ((BialgHom.scalarConj_comp τ _ _).symm.trans ?_)
          rw [← _root_.CommHopfAlgCat.hom_comp, e.inv_hom_id]
          exact AlgEquiv.scalarConj_bialgHom_id τ }
    -- it respects the pinnings, too
    have h' : (p₁.baseChange K).comapOfIso e' = (p₂.baseChange K).reindex φ := by
      refine ((isConjugatePinning_baseChange τ p₁).comapOfIso (e := e) fun a ↦ ?_).eq (smul_surjective τ)
        (he ▸ (isConjugatePinning_baseChange τ p₂).reindex φ)
      have ha : τ⁻¹ • τ • (a : K ⊗[k] S₂) = a := inv_smul_smul τ a
      exact (BialgHom.scalarConj_apply τ e.hom.hom (τ • a)).trans (by rw [ha])
    -- so it is equal to the given one
    obtain ⟨π', j, hπ', hj⟩ := h.exists_coordinateMap_eq ((p₂.baseChange K).reindex φ).torus
    have h₁ : e' ≪≫ e.symm = Iso.refl _ := by
      refine hπ'.eq_refl_of_comapOfIso_eq b ((p₂.baseChange K).reindex φ) hj ?_
      rw [← he, Pinning.comapOfIso_comapOfIso, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, h', he]
    have h₂ : e' = e := by
      rw [← Iso.trans_refl e', ← Iso.symm_self_id e, ← Iso.trans_assoc, h₁, Iso.refl_trans]
    exact congrArg (fun e ↦ e.hom.hom) h₂
  exact ⟨CommHopfAlgCat.galoisDescendIso e key, CommHopfAlgCat.baseChangeMap_galoisDescendIso_hom e key⟩

end Descent

section Inner

variable {k F K X : Type u} {ι : Type v} {Y : Type w} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
  [Algebra F K] [IsScalarTower k F K] {S S₁ S₂ : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k S]
  [Algebra.Smooth k S] [Algebra.FiniteType k S₁] [Algebra.Smooth k S₁]
  [Algebra.FiniteType k S₂] [Algebra.Smooth k S₂] {H : _root_.CommHopfAlgCat.{u} F} [Algebra.FiniteType F H]
  [Algebra.Smooth F H] {r r₁ r₂ : ℕ}

/-- The pinning of a group `H` over `K` that comes from a pinned group `S` over a subfield `k` and an isomorphism
`K ⊗ S ≃ K ⊗ H`. -/
private noncomputable def transportPinning (p : Pinning k S r) (ε : K ⊗[k] S ≃ₐc[K] K ⊗[F] H) :
    Pinning K (CommHopfAlgCat.baseChange (K := K) H) r :=
  (p.baseChange K).comapOfIso (_root_.CommHopfAlgCat.isoMk ε :
    CommHopfAlgCat.baseChange (K := K) S ≅ CommHopfAlgCat.baseChange (K := K) H).symm

/-- The inverse of an isomorphism that respects two pinnings, up to a renaming of the characters. -/
private theorem comapOfIso_symm_eq {G₁ G₂ : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K G₁] [Algebra.Smooth K G₁]
    [Algebra.FiniteType K G₂] [Algebra.Smooth K G₂] {Q₁ : Pinning K G₁ r} {Q₂ : Pinning K G₂ r} {e : G₂ ≅ G₁}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} (h : Q₁.comapOfIso e = Q₂.reindex φ) :
    Q₂.comapOfIso e.symm = Q₁.reindex φ.symm := by
  have h₂ : Q₂ = (Q₁.comapOfIso e).reindex φ.symm := by
    rw [h, Pinning.reindex_reindex, AddEquiv.self_trans_symm, Pinning.reindex_refl]
  rw [h₂, Pinning.comapOfIso_reindex, Pinning.comapOfIso_comapOfIso, Iso.symm_self_id, Pinning.comapOfIso_refl]

/-- If the Galois group acts on the group `S` through automorphisms that preserve the pinning of `S`, up to a renaming
of the characters of the torus, then the conjugates of the pinning of `H` are the pinning of `H` with renamed
characters. -/
private theorem exists_isConjugatePinning_transportPinning (p : Pinning k S r) (ε : K ⊗[k] S ≃ₐc[K] K ⊗[F] H)
    {σ : K ≃ₐ[F] K} {a : S ≅ S} (ha : ∀ s : S, σ • ε (1 ⊗ₜ s) = ε (1 ⊗ₜ a.hom.hom s))
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} (hφ : p.comapOfIso a = p.reindex φ) :
    IsConjugatePinning (G := CommHopfAlgCat.baseChange (K := K) H) (σ : K →+* K) (fun x : K ⊗[F] H ↦ σ • x)
      (transportPinning p ε) ((transportPinning p ε).reindex φ.symm) := by
  let τ : K ≃ₐ[k] K := σ.restrictScalars k
  let E : CommHopfAlgCat.baseChange (K := K) S ≅ CommHopfAlgCat.baseChange (K := K) H := _root_.CommHopfAlgCat.isoMk ε
  let A : CommHopfAlgCat.baseChange (K := K) S ≅ CommHopfAlgCat.baseChange (K := K) S :=
    (CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso a
  have hA : (p.baseChange K).comapOfIso A.symm = (p.baseChange K).reindex φ.symm := by
    refine comapOfIso_symm_eq ?_
    rw [← Pinning.baseChange_reindex, ← hφ, Pinning.baseChange_comapOfIso]
  have hσ (y : K ⊗[k] S) : σ • ε y = ε (A.hom.hom (τ • y)) := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, ScalarAut.smul_add_tensor, hx, hy, ScalarAut.smul_add_tensor, map_add, map_add]
    | tmul c s =>
      have h₁ (c : K) (s : S) : ε (c ⊗ₜ s) = c • ε (1 ⊗ₜ s) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h₂ : A.hom.hom (τ • (c ⊗ₜ[k] s)) = σ c ⊗ₜ[k] a.hom.hom s := by
        rw [ScalarAut.smul_tmul]
        exact CommHopfAlgCat.baseChangeMap_apply_tmul a.hom _ _
      rw [h₂, h₁, ScalarAut.smul_smulₛₗ, ha, ← h₁]
  have h := (isConjugatePinning_baseChange τ p).comapOfIso (t' := fun x : K ⊗[F] H ↦ σ • x) (e := E.symm)
    (e' := E.symm ≪≫ A.symm) fun x ↦ by
      obtain ⟨y, rfl⟩ : ∃ y, ε y = x := ⟨ε.symm x, ε.apply_symm_apply x⟩
      have h₁ (z : K ⊗[k] S) : E.symm.hom.hom (ε z) = z := ε.symm_apply_apply z
      have h₂ (z : K ⊗[k] S) : A.symm.hom.hom (A.hom.hom z) = z :=
        DFunLike.congr_fun (congrArg (fun f ↦ f.hom) A.hom_inv_id) z
      dsimp only
      rw [h₁, hσ, Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
      exact (congrArg _ (h₁ _)).trans (h₂ _)
  rw [← Pinning.comapOfIso_comapOfIso, hA, Pinning.comapOfIso_reindex] at h
  exact h

variable [IsAlgClosed K] [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {π : K ⊗[F] H →ₐc[K] MonoidAlgebra K (Multiplicative X)}

/-- **Two pinned forms of a group are conjugate.** Let `K` be an algebraically closed field, `F` a subfield and `k` a
perfect subfield of `F`. Let `H` be a reductive group over `F`, and let `ε₁` and `ε₂` be isomorphisms over `K` of `H`
with the pinned groups `S₁` and `S₂` over `k`. There are a point `g` of `H` over `K` and an isomorphism `ψ` of `S₁` and
`S₂` over `k` such that the conjugation with `g` corresponds to `ψ`. If automorphisms `σ` of `K` over `F` act on `S₁`
and `S₂` through automorphisms that preserve the pinnings, up to a renaming of the characters of the tori, then the
conjugation with `g` commutes with `σ`. -/
theorem HasRootDatum.exists_pointConjugationAlgHom_eq [PerfectField k] [ConnectedSpace (PrimeSpectrum (K ⊗[F] H))]
    (h : HasRootDatum π P) (b : P.Base) (p₁ : Pinning k S₁ r₁) (p₂ : Pinning k S₂ r₂)
    (ε₁ : K ⊗[k] S₁ ≃ₐc[K] K ⊗[F] H) (ε₂ : K ⊗[k] S₂ ≃ₐc[K] K ⊗[F] H) :
    ∃ (g : WithConv (K ⊗[F] H →ₐ[K] K)) (ψ : S₂ ≅ S₁),
      (∀ s, HopfAlgebra.pointConjugationAlgHom g (ε₂ (1 ⊗ₜ s)) = ε₁ (1 ⊗ₜ ψ.hom.hom s)) ∧
      ∀ (σ : K ≃ₐ[F] K) (a₁ : S₁ ≅ S₁) (a₂ : S₂ ≅ S₂),
        (∀ s, σ • ε₁ (1 ⊗ₜ s) = ε₁ (1 ⊗ₜ a₁.hom.hom s)) → (∀ s, σ • ε₂ (1 ⊗ₜ s) = ε₂ (1 ⊗ₜ a₂.hom.hom s)) →
        (∃ φ, p₁.comapOfIso a₁ = p₁.reindex φ) → (∃ φ, p₂.comapOfIso a₂ = p₂.reindex φ) →
        ∀ x, HopfAlgebra.pointConjugationAlgHom g (σ • x) = σ • HopfAlgebra.pointConjugationAlgHom g x := by
  let G : _root_.CommHopfAlgCat.{u} K := CommHopfAlgCat.baseChange (K := K) H
  let Q₁ : Pinning K G r₁ := transportPinning p₁ ε₁
  let Q₂ : Pinning K G r₂ := transportPinning p₂ ε₂
  obtain rfl : r₁ = r₂ := rank_eq_of_splitMaximalTorus Q₁.torus Q₂.torus
  obtain ⟨g, φ, hg⟩ := h.exists_comapOfIso_innerConjugationIso_eq_reindex (H := G) b Q₁ Q₂
  have hc (g : WithConv (K ⊗[F] H →ₐ[K] K)) (x : K ⊗[F] H) :
      (G.innerConjugationIso g).hom.hom x = HopfAlgebra.pointConjugationAlgHom g x :=
    DFunLike.congr_fun (CommHopfAlgCat.innerConjugationIso_hom_toAlgHom G g) x
  -- the conjugation with `g` is an isomorphism of the pinned groups over `K`, so it is defined over `k`
  let E₁ : CommHopfAlgCat.baseChange (K := K) S₁ ≅ G := _root_.CommHopfAlgCat.isoMk ε₁
  let E₂ : CommHopfAlgCat.baseChange (K := K) S₂ ≅ G := _root_.CommHopfAlgCat.isoMk ε₂
  have he : (p₁.baseChange K).comapOfIso (E₂ ≪≫ G.innerConjugationIso g ≪≫ E₁.symm) =
      (p₂.baseChange K).reindex φ := by
    have hQ₂ : Q₂.comapOfIso E₂ = p₂.baseChange K := by
      rw [show Q₂ = (p₂.baseChange K).comapOfIso E₂.symm from rfl, Pinning.comapOfIso_comapOfIso, Iso.self_symm_id,
        Pinning.comapOfIso_refl]
    rw [← hQ₂, ← Pinning.comapOfIso_reindex, ← hg, Pinning.comapOfIso_comapOfIso, ← Iso.trans_assoc,
      ← Pinning.comapOfIso_comapOfIso]
    rfl
  have : ConnectedSpace (PrimeSpectrum (K ⊗[k] S₂)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (ε₂ : K ⊗[k] S₂ ≃+* K ⊗[F] H)).symm.surjective.connectedSpace
      (PrimeSpectrum.homeomorphOfRingEquiv (ε₂ : K ⊗[k] S₂ ≃+* K ⊗[F] H)).symm.continuous
  obtain ⟨ψ, hψ⟩ := (h.comp_bialgEquiv ε₂).exists_iso_baseChangeMap_eq b p₁ p₂ _ he
  refine ⟨g, ψ, fun s ↦ ?_, fun σ a₁ a₂ ha₁ ha₂ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ x ↦ ?_⟩
  · have h₁ := DFunLike.congr_fun (congrArg (fun f ↦ f.hom) hψ) ((1 : K) ⊗ₜ[k] s)
    have h₂ : ε₁.symm (HopfAlgebra.pointConjugationAlgHom g (ε₂ (1 ⊗ₜ s))) = 1 ⊗ₜ ψ.hom.hom s :=
      (congrArg ε₁.symm (hc g _)).symm.trans
        (h₁.symm.trans (CommHopfAlgCat.baseChangeMap_apply_tmul ψ.hom _ _))
    rw [← h₂, ε₁.apply_symm_apply]
  · -- the conjugates of the two pinnings of `H` are the same pinnings with renamed characters
    have h₁ := exists_isConjugatePinning_transportPinning p₁ ε₁ ha₁ hφ₁
    have h₂ := exists_isConjugatePinning_transportPinning p₂ ε₂ ha₂ hφ₂
    let gσ := (SemilinearAut.standard H σ).toPointsAut g
    have h₃ := h₁.comapOfIso (t' := fun x : K ⊗[F] H ↦ σ • x) (e := G.innerConjugationIso g)
      (e' := G.innerConjugationIso gσ) fun x ↦ by
        exact (hc gσ (σ • x)).trans ((pointConjugationAlgHom_smul σ g x).trans (congrArg (σ • ·) (hc g x)).symm)
    have h₄ := h₃.eq (smul_surjective σ) (hg ▸ h₂.reindex φ)
    have h₅ : Q₁.comapOfIso (G.innerConjugationIso gσ) = ((Q₂.reindex φ₂.symm).reindex φ).reindex φ₁ := by
      rw [← h₄, Pinning.comapOfIso_reindex, Pinning.reindex_reindex, AddEquiv.symm_trans_self, Pinning.reindex_refl]
    -- so the conjugations with `σ(g)` and with `g` differ by an inner automorphism that preserves a pinning
    have h₆ : Q₂.comapOfIso (G.innerConjugationIso (gσ * g⁻¹)) =
        (((Q₂.reindex φ₂.symm).reindex φ).reindex φ₁).reindex φ.symm := by
      have hQ₂ : Q₂ = (Q₁.comapOfIso (G.innerConjugationIso g)).reindex φ.symm := by
        rw [hg, Pinning.reindex_reindex, AddEquiv.self_trans_symm, Pinning.reindex_refl]
      conv_lhs => rw [hQ₂]
      rw [← h₅, Pinning.comapOfIso_reindex, Pinning.comapOfIso_comapOfIso, CommHopfAlgCat.innerConjugationIso_mul,
        CommHopfAlgCat.innerConjugationIso_inv_point, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    simp only [Pinning.reindex_reindex] at h₆
    have h₇ := h.innerConjugationIso_eq_refl (H := G) b Q₂ h₆
    have h₈ : G.innerConjugationIso gσ = G.innerConjugationIso g := by
      rw [← inv_mul_cancel_right gσ g, CommHopfAlgCat.innerConjugationIso_mul, h₇, Iso.refl_trans]
    rw [← hc g, ← h₈, hc gσ]
    exact pointConjugationAlgHom_smul σ g x

end Inner

end Functoriality
