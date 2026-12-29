/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import TauCeti.NumberTheory.LocalField.Unramified.Points
import Functoriality.Group.ReductiveModel
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Henselian.Strict
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Unramified places of an extension, and smooth models at almost all places

Let `F` be a global function field, `F_v` its completion at a place `v`, and `Breve F_v` the completed maximal
unramified extension of `F_v`. This file proves two statements about almost all places `v`:

* A finite Galois extension `E` of `F` embeds into `Breve F_v`, and the Frobenius of `Breve F_v` induces an automorphism
  of `E` (`eventually_exists_algHom_breve`).
* A connected reductive group over `F` has a smooth model with connected fibres over the integers of `F_v`, and a given
  point of the group over an algebraic extension of `F` is integral for this model (`eventually_exists_smoothModel`).

## The proof

The field `F` is the fraction field of a Dedekind domain `O` such that every nonzero element of `O` is a unit in the
integers of `F_v` for almost all `v` (`exists_isDedekindDomain_forall_isUnit_integer`). So it suffices to find finitely
many nonzero elements of `O` such that the statement holds at every place where they are units.

For the first statement, `E` is the splitting field of a separable polynomial `q` with coefficients in `O`. Where the
leading coefficient and the discriminant of `q` are units, the reduction of `q` is separable. So it splits over the
residue field of `Breve F_v`, which is algebraically closed, and `q` splits over `Breve F_v` by Hensel's lemma. This
gives an embedding of `E`. Its composition with the Frobenius is another one, and two embeddings of a normal extension
differ by an automorphism.

For the second statement, the group has a model of finite type over `O` whose base change to the integers of `F_v` is
reductive for almost all `v` (`exists_model_forall_smooth_reductive`). The values of the given point on finitely many
generators of this model are algebraic over `F`, and they are integral where a common denominator is a unit.
-/

@[expose] public section

open TauCeti CategoryTheory Filter ValuativeRel MaxUnramifiedCompletion
open scoped PlaceCompletionExtension TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- If `O → F_v` factors through the integers of `F_v`, then `O → Breve F_v` factors through the integers of
`Breve F_v`, and each unit in the integers of `F_v` is a unit there. -/
private theorem exists_ringHom_integer_breve {O : Subalgebra k F} {v : Place k F} {φ : O →+* 𝒪[v.Completion]}
    (hφ : ∀ a : O, algebraMap F v.Completion a = φ a) {s : O} (hs : IsUnit (φ s)) :
    ∃ ψ : O →+* 𝒪[Breve v.Completion], (algebraMap 𝒪[Breve v.Completion] (Breve v.Completion)).comp ψ =
      (algebraMap F (Breve v.Completion)).comp (algebraMap O F) ∧ IsUnit (ψ s) := by
  refine ⟨(algebraMap 𝒪[v.Completion] 𝒪[Breve v.Completion]).comp φ, RingHom.ext fun a ↦ ?_,
    hs.map (algebraMap 𝒪[v.Completion] 𝒪[Breve v.Completion])⟩
  simp [algebraMap_algebraMap_integer_breve, ← hφ, IsScalarTower.algebraMap_apply F v.Completion (Breve v.Completion)]

open Polynomial in
/-- Let `p` be a separable polynomial over the fraction field `F` of a domain `O`. There is a nonzero `s` in `O` such
that `p` splits over an extension `L` of `F` whenever `O → L` factors through a strictly henselian local ring in which
`s` is a unit. -/
private theorem exists_forall_splits_map {O F : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] {p : F[X]} (hp : p.Separable) :
    ∃ s : O, s ≠ 0 ∧ ∀ {R L : Type} [CommRing R] [IsStrictlyHenselianLocalRing R] [Field L] [Algebra R L] [Algebra F L]
      {φ : O →+* R}, (algebraMap R L).comp φ = (algebraMap F L).comp (algebraMap O F) → IsUnit (φ s) →
        (p.map (algebraMap F L)).Splits := by
  -- a multiple `q` of `p` has coefficients in `O`
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) p
  set q := IsLocalization.integerNormalization (nonZeroDivisors O) p
  have hb0 : algebraMap O F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [← algebraMap_smul F b p, smul_eq_C_mul] at hq
  have hqs : (q.map (algebraMap O F)).Separable := hq ▸ hp.unit_mul (isUnit_C.2 hb0.isUnit)
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h ↦ hqs.ne_zero (by rw [h, Polynomial.map_zero])
  have hd : q.discr ≠ 0 := fun h ↦
    (q.separable_map_iff_map_discr_ne_zero _ (by simpa using hlc)).1 hqs (by rw [h, map_zero])
  refine ⟨q.leadingCoeff * q.discr, mul_ne_zero hlc hd, fun {R L} _ _ _ _ _ φ hφ hs ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hs
  -- the reduction of `q` is separable, so it splits, and `q` splits over `R` by Hensel's lemma
  have := IsStrictlyHenselianLocalRing.isSepClosed_residueField (S := R)
  have : HenselianRing R (RingHom.ker (IsLocalRing.residue R)) := by
    rw [IsLocalRing.ker_residue]
    infer_instance
  have hr : ((q.map φ).map (IsLocalRing.residue R)).Separable := by
    rw [Polynomial.map_map]
    exact (q.separable_map_iff_map_discr_ne_zero _ (hs.1.map (IsLocalRing.residue R)).ne_zero).2
      (hs.2.map (IsLocalRing.residue R)).ne_zero
  have hR : (q.map φ).Splits := .of_splits_map_of_separable_map IsLocalRing.residue_surjective
    (IsSepClosed.splits_of_separable _ hr) hr (leadingCoeff_map_of_leadingCoeff_ne_zero φ hs.1.ne_zero ▸ hs.1)
  have hL := hR.map (algebraMap R L)
  rwa [Polynomial.map_map, hφ, ← Polynomial.map_map, hq, Polynomial.map_mul, map_C,
    splits_mul_iff_right (by simpa using hb0) (.C _)] at hL

/-- **A finite Galois extension is unramified at almost all places.** At almost all places `v` the finite Galois
extension `E` of `F` embeds into the completed maximal unramified extension of `F_v`, and the Frobenius induces an
automorphism of `E`. -/
theorem eventually_exists_algHom_breve (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] :
    ∀ᶠ v : Place k F in cofinite, ∃ (ι : E →ₐ[F] Breve v.Completion) (σ : E ≃ₐ[F] E),
      ∀ x, frobenius v.Completion (ι x) = ι (σ x) := by
  -- `E` is the splitting field of a separable polynomial, which splits over `Breve F_v` at almost all places
  obtain ⟨p, hp, _⟩ := IsGalois.is_separable_splitting_field F E
  obtain ⟨O, _, _, hO⟩ := exists_isDedekindDomain_forall_isUnit_integer k F
  obtain ⟨s, hs, hsp⟩ := exists_forall_splits_map (O := O) hp
  filter_upwards [hO s hs] with v ⟨φ, hφ, hφs⟩
  obtain ⟨ψ, hψ, hψs⟩ := exists_ringHom_integer_breve hφ hφs
  let ι : E →ₐ[F] Breve v.Completion := Polynomial.IsSplittingField.lift E p (hsp hψ hψs)
  -- the embedding and its composition with the Frobenius differ by an automorphism, since `E` is normal
  obtain ⟨σ, hσ⟩ := ι.exists_comp_eq_of_normal
    (((MaxUnramifiedCompletion.frobenius v.Completion).restrictScalars F : Breve v.Completion →ₐ[F] _).comp ι)
  exact ⟨ι, σ, fun x ↦ (DFunLike.congr_fun hσ x).symm⟩

/-- Let `A` be an algebra of finite type over a domain `O` with fraction field `F`, and `h` a homomorphism from `A` to
an algebraic extension `E` of `F`. There is a nonzero `s` in `O` such that the values of `h` are integral over a ring
`R` under every embedding of `E` into an extension `L` of `F` whenever `O → L` factors through `R` and `s` is a unit
in `R`. -/
private theorem exists_forall_isIntegral {O F A E : Type*} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] [CommRing A] [Algebra O A] [Algebra.FiniteType O A] [Field E] [Algebra F E] [Algebra O E]
    [IsScalarTower O F E] [Algebra.IsAlgebraic F E] (h : A →ₐ[O] E) :
    ∃ s : O, s ≠ 0 ∧ ∀ {R L : Type} [CommRing R] [Field L] [Algebra R L] [Algebra F L] {φ : O →+* R},
      (algebraMap R L).comp φ = (algebraMap F L).comp (algebraMap O F) → IsUnit (φ s) →
        ∀ (ι : E →ₐ[F] L) (a : A), IsIntegral R (ι (h a)) := by
  classical
  have : Algebra.IsAlgebraic O E := .trans O F E
  -- `s` is a common denominator of the values of `h` on a finite set of generators
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType O A).out
  obtain ⟨s, hs, hsS⟩ := Algebra.IsAlgebraic.exists_integral_multiples O (S.image h)
  refine ⟨s, hs, fun {R L} _ _ _ _ φ hφ hφs ι a ↦ ?_⟩
  have hι : (algebraMap R L).comp φ = (ι : E →+* L).comp (algebraMap O E) := by
    rw [hφ, IsScalarTower.algebraMap_eq O F E, ← RingHom.comp_assoc, ι.comp_algebraMap]
  have ha : a ∈ Algebra.adjoin O (S : Set A) := hS ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := hφs.exists_left_inv
    have hsx := (hsS _ (Finset.mem_image_of_mem h hx)).map_of_comp_eq φ _ hι
    rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, ← hι, mul_comm] at hsx
    exact .of_mul_unit (by rw [RingHom.comp_apply, ← map_mul, hr, map_one]) hsx
  | algebraMap r =>
    rw [h.commutes, ← RingHom.coe_coe ι, ← RingHom.comp_apply, ← hι]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy => simpa using hx.add hy
  | mul x y _ _ hx hy => simpa using hx.mul hy

/-- **Smooth models at almost all places.** Let `G` be a connected reductive group over `F` and `g` a point of `G` over
an algebraic extension `E` of `F`. At almost all places `v` the group `G` has a smooth model with connected fibres over
the integers of `F_v` such that `g` is an integral point of the model for every embedding of `E` into the completed
maximal unramified extension of `F_v`. -/
theorem eventually_exists_smoothModel {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (hG : reductiveCommHopfAlgProperty F G)
    {E : Type} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (g : WithConv (G.obj →ₐ[F] E)) :
    ∀ᶠ v : Place k F in cofinite, ∃ 𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v),
      𝒢.HasConnectedFibers ∧ ∀ (ι : E →ₐ[F] Breve v.Completion) (a : 𝒢.coord),
        (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj) (AlgHom.mapValue ι g)).ofConv
          (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ a)) ∈ 𝒪[Breve v.Completion] := by
  -- a model `A` of `G` over a Dedekind domain `O` that is reductive where `s` is a unit
  obtain ⟨O, _, _, hO⟩ := exists_isDedekindDomain_forall_isUnit_integer k F
  obtain ⟨A, e, s, hs, hA⟩ := exists_model_forall_smooth_reductive O hG
  -- the values `h` of `g` on `A` are integral where `t` is a unit
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ ↦ rfl
  let h : A →ₐ[O] E := (AlgHom.liftEquiv O F A E).symm (g.ofConv.comp (FiniteTypeCommHopfAlgCat.toBialgHom e.hom))
  obtain ⟨t, ht, htA⟩ := exists_forall_isIntegral (F := F) h
  filter_upwards [hO _ (mul_ne_zero hs ht)] with v ⟨φ, hφ, hst⟩
  rw [map_mul, IsUnit.mul_iff] at hst
  obtain ⟨ψ, hψ, hψt⟩ := exists_ringHom_integer_breve hφ hst.2
  let _ := φ.toAlgebra
  obtain ⟨hAs, hAr⟩ := hA 𝒪[v.Completion] hst.1
  obtain ⟨i, h𝒢, hi⟩ := exists_iso_isReductive_baseChange (L := v.Completion) hφ hG e hAs hAr
  refine ⟨⟨FiniteTypeCommHopfAlgCat.baseChange A, hAs, i⟩, h𝒢.hasConnectedFibers,
    fun ι (a : 𝒪[v.Completion] ⊗[O] A) ↦ ?_⟩
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [TensorProduct.tmul_add, map_add] using add_mem hx hy
  | tmul r a =>
    -- the value at `r ⊗ a` is the product of `r` and `h a`, and both are integral
    have hr : algebraMap v.Completion (Breve v.Completion) r ∈ 𝒪[Breve v.Completion] :=
      algebraMap_algebraMap_integer_breve r ▸ SetLike.coe_mem _
    have ha : ι (h a) ∈ 𝒪[Breve v.Completion] := by
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (htA hψ hψt ι a)
      exact hy ▸ y.2
    have hra : r ⊗ₜ[O] a = r • (1 ⊗ₜ[O] a) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hra, TensorProduct.tmul_smul, ← algebraMap_smul v.Completion r, map_smul, hi, map_smul,
      Algebra.smul_def (R := v.Completion) (A := Breve v.Completion), AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      AlgHom.liftEquiv_tmul, one_smul, AlgHom.mapValue_apply]
    exact mul_mem hr ha

end Functoriality
