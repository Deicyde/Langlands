/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.Hopf.TwoSidedTranslation
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
import TauCeti.RingTheory.Smooth.SeparablePoint

/-!
# The Weyl group of a torus over a finite Galois extension

Let `T` be a torus in a smooth affine group `G` over a field `k`. The absolute Weyl group of `T` consists of the
automorphisms of the characters of `T` over the algebraic closure that are induced by points of `G` normalizing `T`.
This file shows that points over a single finite Galois extension of `k` are enough
(`exists_finiteGalois_forall_mem_absoluteWeylGroup_exists_conjugatesBy`). A point `n` induces the automorphism `w` if
`n t = w(t) n` for all points `t` of `T`. This condition is called `BialgHom.ConjugatesBy`.

## The proof

Let `D(X) → G` be a homomorphism from a diagonalizable group to a smooth affine group over a field `K`, and let `w` be
an endomorphism of `X`. The points `n` of `G` with `n t = w(t) n` for all points `t` of `D(X)` are the fixed points of
the action `(n, t) ↦ w(t)⁻¹ n t` of `D(X)` on `G`. The fixed points of a diagonalizable group on a smooth affine scheme
form a smooth closed subscheme. If it is not empty, then it has a point over every separably closed extension of `K`
(`exists_conjugatesBy_of_isSepClosed`).

For `K` we take the separable closure of `k`, over which `T` splits. It follows that every element `w` of the absolute
Weyl group is induced by a point of `G` over the separable closure. This point is defined over a finite Galois extension
of `k`, because the coordinate ring of `G` is of finite type. Since the absolute Weyl group is finite, there is one
finite Galois extension `E` that works for all `w`, and we may enlarge it so that `T` splits over `E`. The characters of
`T` over `E` and over the algebraic closure are the same, and a point over `E` acts on both in the same way
(`exists_conjugatesBy_characterRestriction`).
-/

@[expose] public section

open TauCeti CategoryTheory WithConv
open scoped TensorProduct

namespace Functoriality

universe u

section Smooth

-- `H` is the coordinate ring of `G`. Below, `π` is the coordinate map of a homomorphism `D(X) → G` of groups over `K`.
variable {K H X : Type*} [Field K] [CommRing H] [HopfAlgebra K H] [CommGroup X]

open Algebra.TensorProduct DiagonalizableGroup in
/-- A point `(n, t)` of `G × D(X)` satisfies `w(t)⁻¹ n t = n` if and only if `n t = w(t) n`. -/
private theorem comp_twoSidedTranslationCoactAlgHom_eq_iff (π : H →ₐc[K] MonoidAlgebra K X) (w : X →* X)
    {C : Type*} [CommRing C] [Algebra K C] (ψ : H ⊗[K] MonoidAlgebra K X →ₐ[K] C) :
    ψ.comp (BialgHom.twoSidedTranslationCoactAlgHom ((MonoidAlgebra.mapDomainBialgHom K w).comp π) π) =
        ψ.comp includeLeft ↔
      toConv (ψ.comp includeLeft) * π.mapDomain (toConv (ψ.comp includeRight)) =
        π.mapDomain (pointsMap w (toConv (ψ.comp includeRight))) * toConv (ψ.comp includeLeft) := by
  rw [← toConv_injective.eq_iff, BialgHom.toConv_comp_twoSidedTranslationCoactAlgHom, mul_assoc, inv_mul_eq_iff_eq_mul,
    BialgHom.mapDomain_comp]
  rfl

open Algebra.TensorProduct in
/-- The action `(n, t) ↦ w(t)⁻¹ n t` of `D(X)` on `G` fixes `n` if and only if `n` acts on `D(X)` through `w`. -/
private theorem fixedPointIdeal_le_ker_iff_conjugatesBy (π : H →ₐc[K] MonoidAlgebra K X) (w : X →* X)
    {B : Type*} [CommRing B] [Algebra K B] (n : WithConv (H →ₐ[K] B)) :
    letI := BialgHom.twoSidedTranslationComoduleAlgebra ((MonoidAlgebra.mapDomainBialgHom K w).comp π) π
    Comodule.fixedPointIdeal K X H ≤ RingHom.ker (n.ofConv : H →+* B) ↔ π.ConjugatesBy n w := by
  let _ := BialgHom.twoSidedTranslationComoduleAlgebra ((MonoidAlgebra.mapDomainBialgHom K w).comp π) π
  have h := comp_twoSidedTranslationCoactAlgHom_eq_iff π w (map n.ofConv (.id K _))
  rw [map_comp_includeLeft, map_comp_includeRight, AlgHom.comp_id, AlgHom.ext_iff, ← AlgHom.mapValue_apply] at h
  simp only [Comodule.fixedPointIdeal_le_ker_iff, BialgHom.twoSidedTranslationComoduleAlgebra_coact_apply]
  refine h.trans ⟨fun h ↦ (BialgHom.conjugatesBy_iff _).2 fun t ↦ ?_, fun h ↦ h.mapValue_mul_mapDomain _ _⟩
  -- every point `t` is an image of the universal point
  have h' := congrArg (AlgHom.mapValue (productMap (IsScalarTower.toAlgHom K B (MonoidAlgebra B X)) t.ofConv)) h
  rw [map_mul, map_mul] at h'
  simpa [← AlgHom.comp_assoc] using h'

/-- **Points that act on a diagonalizable group through a given endomorphism.** Let `G` be a smooth affine group over a
field `K` with a homomorphism `D(X) → G`, and let `w` be an endomorphism of `X`. If some point of `G` with values in a
nonzero `K`-algebra acts on `D(X)` through `w`, then there is such a point over every separably closed extension
of `K`. -/
theorem exists_conjugatesBy_of_isSepClosed [Algebra.Smooth K H] {π : H →ₐc[K] MonoidAlgebra K X} {w : X →* X}
    {B : Type*} [CommRing B] [Nontrivial B] [Algebra K B] {n : WithConv (H →ₐ[K] B)} (h : π.ConjugatesBy n w)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] : ∃ m : WithConv (H →ₐ[K] Ω), π.ConjugatesBy m w := by
  let _ := BialgHom.twoSidedTranslationComoduleAlgebra ((MonoidAlgebra.mapDomainBialgHom K w).comp π) π
  let I := Comodule.fixedPointIdeal K X H
  -- the scheme of fixed points is smooth and not empty
  have : Algebra.Smooth K (H ⧸ I) := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have : Nontrivial (H ⧸ I) := Ideal.Quotient.nontrivial_iff.2 <|
    ne_top_of_le_ne_top (RingHom.ker_ne_top _) ((fixedPointIdeal_le_ker_iff_conjugatesBy π w n).2 h)
  obtain ⟨x, -⟩ := Algebra.Smooth.exists_algHom_apply_ne_zero (k := K) Ω (one_ne_zero (α := H ⧸ I))
  refine ⟨toConv (x.comp (Ideal.Quotient.mkₐ K I)), (fixedPointIdeal_le_ker_iff_conjugatesBy π w _).1 fun a ha ↦ ?_⟩
  exact (congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero x)

end Smooth

section Tower

open DiagonalizableGroup in
/-- The condition `n t = w(t) n` for a group `D(X)` over `K`, as an equation between points of `G` over `k`. -/
private theorem conjugatesBy_baseChange_iff_groupLikePoint {k K B H X : Type*} [Field k] [Field K] [CommRing B]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B] [CommRing H] [HopfAlgebra k H] [CommGroup X]
    (π : K ⊗[k] H →ₐc[K] MonoidAlgebra K X) (n : WithConv (H →ₐ[k] B)) (w : X →* X) :
    π.ConjugatesBy (AlgHom.baseChangePointsMulEquiv n) w ↔
      AlgHom.mapValue (IsScalarTower.toAlgHom k B (MonoidAlgebra B X)) n *
          AlgHom.baseChangePointsMulEquiv.symm (π.mapDomain (groupLikePoint K B (.id X))) =
        AlgHom.baseChangePointsMulEquiv.symm (π.mapDomain (groupLikePoint K B w)) *
          AlgHom.mapValue (IsScalarTower.toAlgHom k B (MonoidAlgebra B X)) n := by
  rw [BialgHom.conjugatesBy_iff_groupLikePoint, AlgHom.mapValue_baseChangePointsMulEquiv,
    IsScalarTower.restrictScalars_toAlgHom, ← AlgHom.baseChangePointsMulEquiv.symm.injective.eq_iff, map_mul, map_mul,
    MulEquiv.symm_apply_apply]

-- `f` is the coordinate map of a homomorphism `T → G` of groups over `k`, and `T` splits over `K` and over `L`.
variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  {H A : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A] (f : H →ₐc[k] A)
  (hK : Submodule.span K (Set.range (GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤)
  (hL : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)

open DiagonalizableGroup in
/-- Whether a point of `G` over `L` acts on `T` through `w` can be tested on the characters of `T` over `K`. -/
private theorem conjugatesBy_characterRestriction_iff (n : WithConv (H →ₐ[k] L)) {w : MulAut (GroupLike L (L ⊗[k] A))}
    {w' : MulAut (GroupLike K (K ⊗[k] A))}
    (h : ∀ χ, groupLikeScalarTowerEquiv hK (w' χ) = w (groupLikeScalarTowerEquiv hK χ)) :
    (f.characterRestriction hL).ConjugatesBy (AlgHom.baseChangePointsMulEquiv (K := L) n) w.toMonoidHom ↔
      (f.characterRestriction hK).ConjugatesBy (AlgHom.baseChangePointsMulEquiv (K := K) n) w'.toMonoidHom := by
  -- the isomorphism between the group algebras of the characters over `K` and over `L` matches the two equations
  let E := MonoidAlgebra.domCongr L L (groupLikeScalarTowerEquiv (K := L) hK)
  have ht {g : GroupLike K (K ⊗[k] A) →* GroupLike K (K ⊗[k] A)}
      {g' : GroupLike L (L ⊗[k] A) →* GroupLike L (L ⊗[k] A)}
      (hg : ∀ χ, groupLikeScalarTowerEquiv hK (g χ) = g' (groupLikeScalarTowerEquiv hK χ)) :
      AlgHom.mapValue (E.toAlgHom.restrictScalars k)
          (AlgHom.baseChangePointsMulEquiv.symm ((f.characterRestriction hK).mapDomain (groupLikePoint K L g))) =
        AlgHom.baseChangePointsMulEquiv.symm ((f.characterRestriction hL).mapDomain (groupLikePoint L L g')) := by
    have hE : (E.toAlgHom.restrictScalars K).comp (groupLikePoint K L g).ofConv =
        (((groupLikePoint L L g').ofConv.comp E.toAlgHom).restrictScalars K).comp
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId K L)) := by
      ext χ
      simp [E, hg]
    refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
    have hx := BialgHom.characterRestriction_baseChange f hK hL (1 ⊗ₜ x)
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hx
    simpa [hx] using AlgHom.congr_fun hE (f.characterRestriction hK (1 ⊗ₜ x))
  rw [conjugatesBy_baseChange_iff_groupLikePoint, conjugatesBy_baseChange_iff_groupLikePoint,
    ← (AlgHom.mapValue_injective (φ := E.toAlgHom.restrictScalars k) E.injective).eq_iff, map_mul, map_mul,
    AlgHom.mapValue_mapValue, ht (g' := .id _) fun _ ↦ rfl, ht (g' := w.toMonoidHom) h,
    show (E.toAlgHom.restrictScalars k).comp (IsScalarTower.toAlgHom k L _) = IsScalarTower.toAlgHom k L _ from
      AlgHom.ext E.commutes]

/-- Whether a point of `G` over `K` acts on `T` through `w'` can be tested over `L`. -/
private theorem conjugatesBy_characterRestriction_mapValue_iff (n : WithConv (H →ₐ[k] K))
    {w : MulAut (GroupLike L (L ⊗[k] A))} {w' : MulAut (GroupLike K (K ⊗[k] A))}
    (h : ∀ χ, groupLikeScalarTowerEquiv hK (w' χ) = w (groupLikeScalarTowerEquiv hK χ)) :
    (f.characterRestriction hL).ConjugatesBy
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (IsScalarTower.toAlgHom k K L) n)) w.toMonoidHom ↔
      (f.characterRestriction hK).ConjugatesBy (AlgHom.baseChangePointsMulEquiv n) w'.toMonoidHom := by
  rw [conjugatesBy_characterRestriction_iff f hK hL _ h,
    ← BialgHom.conjugatesBy_mapValue_iff (φ := IsScalarTower.toAlgHom K K L) (algebraMap K L).injective,
    AlgHom.mapValue_baseChangePointsMulEquiv, IsScalarTower.restrictScalars_toAlgHom]

/-- Every automorphism of the characters of `T` over `L` comes from an automorphism of the characters over `K`. -/
private theorem exists_forall_groupLikeScalarTowerEquiv_apply_eq (w : MulAut (GroupLike L (L ⊗[k] A))) :
    ∃ w' : MulAut (GroupLike K (K ⊗[k] A)), ∀ χ,
      groupLikeScalarTowerEquiv hK (w' χ) = w (groupLikeScalarTowerEquiv hK χ) :=
  ⟨((groupLikeScalarTowerEquiv hK).trans w).trans (groupLikeScalarTowerEquiv hK).symm, fun χ ↦ by simp⟩

/-- If a point of `G` over `K` acts on the characters of `T` over `L` through `w`, then it acts on the characters of `T`
over `K` through the restriction of `w`. -/
theorem exists_conjugatesBy_characterRestriction {n : WithConv (H →ₐ[k] K)} {w : MulAut (GroupLike L (L ⊗[k] A))}
    (h : (f.characterRestriction hL).ConjugatesBy
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (IsScalarTower.toAlgHom k K L) n)) w.toMonoidHom) :
    ∃ w' : MulAut (GroupLike K (K ⊗[k] A)),
      (f.characterRestriction hK).ConjugatesBy (AlgHom.baseChangePointsMulEquiv n) w'.toMonoidHom ∧
        ∀ χ, groupLikeScalarTowerEquiv hK (w' χ) = w (groupLikeScalarTowerEquiv hK χ) :=
  (exists_forall_groupLikeScalarTowerEquiv_apply_eq hK w).imp fun _ hw' ↦
    ⟨(conjugatesBy_characterRestriction_mapValue_iff f hK hL n hw').1 h, hw'⟩

variable {f} (hf : Function.Surjective f)

include hK in
/-- If `K` is separably closed, then every element of the Weyl group over `L` is induced by a point of `G` over `K`. -/
private theorem exists_conjugatesBy_of_mem_weylGroup [IsSepClosed K] [Algebra.Smooth k H]
    {w : MulAut (GroupLike L (L ⊗[k] A))}
    (hw : w ∈ BialgHom.weylGroup (f.characterRestriction hL) (BialgHom.characterRestriction_surjective hL hf)) :
    ∃ n : WithConv (H →ₐ[k] K), (f.characterRestriction hL).ConjugatesBy
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (IsScalarTower.toAlgHom k K L) n)) w.toMonoidHom := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).1 hw
  obtain ⟨n, hn⟩ := AlgHom.baseChangePointsMulEquiv.surjective g⁻¹
  obtain ⟨w', hw'⟩ := exists_forall_groupLikeScalarTowerEquiv_apply_eq hK w
  rw [← BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom, ← hn,
    conjugatesBy_characterRestriction_iff f hK hL n hw'] at hg
  obtain ⟨m, hm⟩ := exists_conjugatesBy_of_isSepClosed hg K
  obtain ⟨n, rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective m
  exact ⟨n, (conjugatesBy_characterRestriction_mapValue_iff f hK hL n hw').2 hm⟩

end Tower

/-- A point of `G` over the separable closure is defined over every sufficiently large finite Galois extension. -/
private theorem exists_finiteGalois_forall_exists_mapValue_eq {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (n : WithConv (H →ₐ[k] separableClosure k (AlgebraicClosure k))) :
    ∃ E₀ : FiniteGaloisIntermediateField k (AlgebraicClosure k), ∀ E ≥ E₀, ∃ m : WithConv (H →ₐ[k] E),
      AlgHom.mapValue (IsScalarTower.toAlgHom k E (AlgebraicClosure k)) m =
        AlgHom.mapValue (IsScalarTower.toAlgHom k _ (AlgebraicClosure k)) n := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let ψ := (separableClosure k (AlgebraicClosure k)).val.comp n.ofConv
  -- the values of the finitely many generators generate a finite separable extension
  let F := IntermediateField.adjoin k (ψ '' s)
  have : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Algebra.IsSeparable k F := (IntermediateField.isSeparable_adjoin_iff_isSeparable k _).2 <|
    Set.forall_mem_image.2 fun a _ ↦ mem_separableClosure_iff.1 (n.ofConv a).2
  refine ⟨⟨IntermediateField.normalClosure k F (AlgebraicClosure k)⟩, fun E hE ↦ ?_⟩
  have h : ⊤ ≤ E.toSubalgebra.comap ψ := by
    rw [← hs, Algebra.adjoin_le_iff]
    exact fun a ha ↦ hE (IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩))
  refine ⟨toConv (ψ.codRestrict E.toSubalgebra fun _ ↦ h Algebra.mem_top), ?_⟩
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply]
  rfl

/-- **The absolute Weyl group is realized over a finite Galois extension.** Let `T` be a torus in a smooth affine group
`G` over a field `k`. There is a finite Galois extension `E` of `k` over which `T` splits and such that every element
`w` of the absolute Weyl group of `T` is induced by a point `n` of `G` over `E`: over the algebraic closure
`n t = w(t) n` for all points `t` of `T`. -/
theorem exists_finiteGalois_forall_mem_absoluteWeylGroup_exists_conjugatesBy {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H.obj] (T : HopfIdeal k H.obj)
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T)) :
    ∃ E : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      Submodule.span E (Set.range (GroupLike.val (R := E) (A := E ⊗[k] CommHopfAlgCat.quotient H.obj T))) = ⊤ ∧
      ∀ w ∈ T.absoluteWeylGroup hT, ∃ n : WithConv (H.obj →ₐ[k] E),
        ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
          (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top).ConjugatesBy
            (AlgHom.baseChangePointsMulEquiv
              (AlgHom.mapValue (IsScalarTower.toAlgHom k E (AlgebraicClosure k)) n)) w.toMonoidHom := by
  have hM := hT.multiplicativeType k _
  choose n hn using fun w : T.absoluteWeylGroup hT ↦ exists_conjugatesBy_of_mem_weylGroup
    hM.span_groupLike_separableClosure_eq_top hM.span_groupLike_algebraicClosure_eq_top
    (CommHopfAlgCat.mkQuotient_surjective H.obj T) ((T.absoluteWeylGroup_def hT).le w.2)
  choose E' hE' using fun w ↦ exists_finiteGalois_forall_exists_mapValue_eq (n w)
  -- the absolute Weyl group is finite, so one extension is large enough for all of its elements
  obtain ⟨E₁, hE₁⟩ := Finite.exists_le E'
  obtain ⟨E₀, hE₀⟩ := hM.exists_finiteGalois_groupLikeSpanned_baseChange
  let E := E₀ ⊔ E₁
  let _ : Algebra E₀ E := (IntermediateField.inclusion (le_sup_left : E₀ ≤ E)).toRingHom.toAlgebra
  have : IsScalarTower k E₀ E := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨E, span_groupLike_eq_top_of_scalarTower (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).1 hE₀)), fun w hw ↦ ?_⟩
  obtain ⟨m, hm⟩ := hE' ⟨w, hw⟩ E ((hE₁ _).trans le_sup_right)
  exact ⟨m, hm ▸ hn ⟨w, hw⟩⟩

end Functoriality
