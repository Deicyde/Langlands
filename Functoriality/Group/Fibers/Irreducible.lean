/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Fibers.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Functoriality.Group.Fibers.Hypersurface
import Functoriality.Ported.Stacks.PolynomialIrreducibility
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Regular.SMul
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.RingTheory.Flat.QuotientRegular
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Irreducibility of almost all fibres

Let `A` be an algebra of finite type over a domain `O`, and let `Ω ⊇ O` be an algebraically closed field. If `Ω ⊗ A` is
a domain, then almost all fibres of `A` are irreducible (`forAlmostAllFibers_irreducibleSpace`). The theorem speaks
about all fields `L` over `O` at once, the algebraically closed ones included. So almost all fibres are even
geometrically irreducible.

*Proof.* We compare `A` with a hypersurface, for which the claim is a statement about one polynomial.

* Over `Ω` the integral variety `Spec (Ω ⊗ A)` is dominated by an open set `h ≠ 0` in an irreducible hypersurface
  `P = 0` (`exists_injective_algHom_away_quotient_irreducible`). Finitely many coefficients describe the hypersurface
  and the map. They lie in a finitely generated `O`-subalgebra `O'` of `Ω`, and we may replace `O` by `O'`
  (`ForAlmostAllFibers.of_finiteType`).
* `P` stays irreducible over almost all fields over `O` (`MvPolynomial.exists_away_irreducible_map`). So almost all
  fibres of the hypersurface are irreducible.
* The map is defined over `Ω` only, but it restricts to a map between the images of the two algebras in their base
  changes to `Ω`. By generic flatness an algebra and its image have the same fibres at almost all points.
* An injective map `B → S` from a domain `B` is dominant in almost all fibres. Indeed the image of `Spec S` contains an
  open set `D(g)` with `g ≠ 0`. By generic flatness of `B / g` the element `g` is a nonzerodivisor in almost all fibres,
  so `D(g)` is dense in them. Hence almost all fibres of `A` are dominated by an irreducible space.

## References

* [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559): the theorem for morphisms of schemes. The
  second proof there also uses a hypersurface, but one that is birational to the generic fibre.
-/

@[expose] public section

open scoped TensorProduct

namespace Functoriality

universe u

/-- If the image of `Spec B` in `Spec A` is dense and `Spec B` is irreducible or empty, then so is `Spec A`. -/
private theorem preirreducibleSpace_of_denseRange {A B : Type*} [CommRing A] [CommRing B]
    [PreirreducibleSpace (PrimeSpectrum B)] {f : A →+* B} (hf : DenseRange (PrimeSpectrum.comap f)) :
    PreirreducibleSpace (PrimeSpectrum A) := by
  constructor
  rw [← hf.closure_range, ← Set.image_univ]
  exact (PreirreducibleSpace.isPreirreducible_univ.image _ (PrimeSpectrum.continuous_comap f).continuousOn).closure

/-- If a ring `B` has an irreducible or empty spectrum, then so has every ring that embeds into `B`. -/
private theorem preirreducibleSpace_of_injective {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] [PreirreducibleSpace (PrimeSpectrum B)] (f : F) (hf : Function.Injective f) :
    PreirreducibleSpace (PrimeSpectrum A) :=
  preirreducibleSpace_of_denseRange (RingHom.denseRange_comap_of_injective (f : A →+* B) hf)

variable {O : Type u} [CommRing O] [IsDomain O]

/-- **Generic flatness.** An algebra of finite type over `O` becomes flat over `O[1/a]` for some `a ≠ 0`. -/
private theorem exists_flat_localizationAway_tensorProduct (B : Type u) [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] :
    ∃ a : O, a ≠ 0 ∧ Module.Flat (Localization.Away a) (Localization.Away a ⊗[O] B) := by
  obtain ⟨a, ha, _⟩ := Module.exists_flat_localizedModule_away_of_finiteType (A := O) (B := B) B
  exact ⟨a, ha, .of_linearEquiv (LocalizedModule.equivTensorProduct (.powers a) B).symm⟩

omit [IsDomain O] in
/-- A field over `O` in which `a ≠ 0` is a field over `O[1/a]`. -/
private theorem exists_algebra_localizationAway {a : O} {L : Type*} [Field L] [Algebra O L]
    (ha : algebraMap O L a ≠ 0) :
    ∃ _ : Algebra (Localization.Away a) L, IsScalarTower O (Localization.Away a) L :=
  let := (IsLocalization.Away.lift a ha.isUnit : Localization.Away a →+* L).toAlgebra
  ⟨this, .of_algebraMap_eq' (IsLocalization.Away.lift_comp a ha.isUnit).symm⟩

/-- A nonzero element of a domain `B` of finite type over `O` is a nonzerodivisor in almost all fibres of `B`. -/
private theorem forAlmostAllFibers_mem_nonZeroDivisors {B : Type u} [CommRing B] [IsDomain B] [Algebra O B]
    [Algebra.FiniteType O B] {g : B} (hg : g ≠ 0) :
    ForAlmostAllFibers O fun L _ _ ↦ (1 : L) ⊗ₜ[O] g ∈ nonZeroDivisors (L ⊗[O] B) := by
  -- `B / g` is flat over `O' = O[1/a]`, so `g` stays a nonzerodivisor under every base change from `O'`.
  obtain ⟨a, ha, _⟩ := exists_flat_localizationAway_tensorProduct (O := O) (B ⧸ Ideal.span {g})
  refine ⟨a, ha, fun L _ _ haL ↦ ?_⟩
  obtain ⟨_, _⟩ := exists_algebra_localizationAway haL
  let O' := Localization.Away a
  have : Module.Flat O' ((O' ⊗[O] B) ⧸ Ideal.span {(1 : O') ⊗ₜ[O] g}) := by
    have := Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.tensorQuotientEquiv (R := O) O' B O' (Ideal.span {g})).symm.toLinearEquiv
    rwa [Ideal.map_span, Set.image_singleton] at this
  have hg' : IsSMulRegular (O' ⊗[O] B) ((1 : O') ⊗ₜ[O] g) := by
    rw [Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (mul_right_injective₀ hg)
  exact (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mp <|
    ((Algebra.TensorProduct.cancelBaseChange O O' L L B).toEquiv.isSMulRegular_congr fun x ↦ by simp).mp
      (Module.Flat.isSMulRegular_one_tmul_of_quotient_span_singleton (R := O') hg' L)

/-- An injective map from a domain `B` to `S`, both of finite type over `O`, is dominant in almost all fibres. -/
private theorem forAlmostAllFibers_denseRange {B S : Type u} [CommRing B] [IsDomain B] [CommRing S] [Algebra O B]
    [Algebra O S] [Algebra.FiniteType O B] [Algebra.FiniteType O S] (φ : B →ₐ[O] S) (hφ : Function.Injective φ) :
    ForAlmostAllFibers O fun L _ _ ↦
      DenseRange (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id L L) φ).toRingHom) := by
  algebraize [φ.toRingHom]
  have : FaithfulSMul B S := (faithfulSMul_iff_algebraMap_injective B S).mpr hφ
  have : Algebra.FiniteType B S := .of_restrictScalars_finiteType O B S
  -- The image of `Spec S` contains an open set `D(g)`, and `D(g)` is dense in almost all fibres.
  obtain ⟨g, hg, hgS⟩ := exists_basicOpen_subset_range_comap B S
  refine (forAlmostAllFibers_mem_nonZeroDivisors hg).mono fun L _ _ hL ↦ ?_
  refine (PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors hL).mono fun q hq ↦ ?_
  let : Algebra B (L ⊗[O] B) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨Q, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap (L ⊗[O] B) ((L ⊗[O] B) ⊗[B] S))) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    exact hgS hq
  let ψ : L ⊗[O] S →ₐ[L] (L ⊗[O] B) ⊗[B] S := Algebra.TensorProduct.lift (Algebra.ofId _ _)
    ((Algebra.TensorProduct.includeRight : S →ₐ[B] (L ⊗[O] B) ⊗[B] S).restrictScalars O) fun _ _ ↦ .all _ _
  have hψ : ψ.comp (Algebra.TensorProduct.map (AlgHom.id L L) φ) =
      IsScalarTower.toAlgHom L (L ⊗[O] B) ((L ⊗[O] B) ⊗[B] S) := by
    ext b
    suffices (1 : L ⊗[O] B) ⊗ₜ[B] φ b = (1 : L) ⊗ₜ[O] b ⊗ₜ[B] 1 by simpa [ψ]
    exact (Algebra.TensorProduct.includeRight : S →ₐ[B] (L ⊗[O] B) ⊗[B] S).commutes b
  refine ⟨PrimeSpectrum.comap ψ.toRingHom Q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact congr(PrimeSpectrum.comap (RingHomClass.toRingHom $hψ) Q)

/-- Almost all fibres of an algebra `C` of finite type agree with those of its image in `Ω ⊗ C`, for a field `Ω ⊇ O`. -/
private theorem forAlmostAllFibers_nonempty_equiv_range (Ω : Type u) [Field Ω] [Algebra O Ω] [FaithfulSMul O Ω]
    (C : Type u) [CommRing C] [Algebra O C] [Algebra.FiniteType O C] :
    ForAlmostAllFibers O fun L _ _ ↦
      Nonempty (L ⊗[O] C ≃ₐ[L] L ⊗[O] (Algebra.TensorProduct.includeRight : C →ₐ[O] Ω ⊗[O] C).range) := by
  set φ := (Algebra.TensorProduct.includeRight : C →ₐ[O] Ω ⊗[O] C)
  -- `O' ⊗ C` is flat over `O' = O[1/a]`, so it embeds into `Ω ⊗ C`. Hence the kernel of `φ` vanishes in `O' ⊗ C`.
  obtain ⟨a, ha, _⟩ := exists_flat_localizationAway_tensorProduct (O := O) C
  let O' := Localization.Away a
  have hφ (z : C) (hz : φ z = 0) : (1 : O') ⊗ₜ[O] z = 0 := by
    obtain ⟨_, _⟩ := exists_algebra_localizationAway (a := a) (L := Ω) (by simpa)
    have hΩ : Function.Injective (algebraMap O' Ω) :=
      IsLocalization.injective_of_map_algebraMap_zero (M := .powers a) O' _ fun x hx ↦ by
        simp_all [← IsScalarTower.algebraMap_apply]
    refine Algebra.TensorProduct.includeRight_injective hΩ
      ((Algebra.TensorProduct.cancelBaseChange O O' Ω Ω C).injective ?_)
    simpa [φ] using hz
  -- So it vanishes in `L ⊗ C` if `a ≠ 0` in `L`.
  refine ⟨a, ha, fun L _ _ haL ↦ ⟨.ofBijective (Algebra.TensorProduct.map (.id L L) φ.rangeRestrict)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id φ.rangeRestrict_surjective⟩⟩⟩
  replace hx : x ∈ (RingHom.ker (φ.rangeRestrict : C →+* φ.range)).map Algebra.TensorProduct.includeRightRingHom := by
    rw [← Algebra.TensorProduct.lTensor_ker _ φ.rangeRestrict_surjective]
    exact hx
  refine (Ideal.map_le_iff_le_comap (K := ⊥)).mpr (fun z hz ↦ ?_) hx
  obtain ⟨_, _⟩ := exists_algebra_localizationAway haL
  simpa using congr(Algebra.TensorProduct.map (IsScalarTower.toAlgHom O O' L) (.id O C) $(hφ z congr(($hz).val)))

/-- Let `f` be an injective map `Ω ⊗ C₁ → Ω ⊗ C₂` over a field `Ω ⊇ O` that sends `C₁` to the image of `C₂`, and let
`Ω ⊗ C₁` be a domain. If almost all fibres of `C₂` are irreducible or empty, then so are almost all fibres of `C₁`. -/
private theorem forAlmostAllFibers_preirreducibleSpace_of_injective {Ω : Type u} [Field Ω]
    [Algebra O Ω] [FaithfulSMul O Ω] {C₁ C₂ : Type u} [CommRing C₁] [CommRing C₂] [Algebra O C₁] [Algebra O C₂]
    [Algebra.FiniteType O C₁] [Algebra.FiniteType O C₂] [IsDomain (Ω ⊗[O] C₁)]
    (f : Ω ⊗[O] C₁ →ₐ[O] Ω ⊗[O] C₂) (hf : Function.Injective f)
    (hfC : ∀ c, f (1 ⊗ₜ c) ∈ (Algebra.TensorProduct.includeRight : C₂ →ₐ[O] Ω ⊗[O] C₂).range)
    (h : ForAlmostAllFibers O fun L _ _ ↦ PreirreducibleSpace (PrimeSpectrum (L ⊗[O] C₂))) :
    ForAlmostAllFibers O fun L _ _ ↦ PreirreducibleSpace (PrimeSpectrum (L ⊗[O] C₁)) := by
  -- `f` restricts to an injective map between the images `B₁` of `C₁` and `B₂` of `C₂`.
  let B₁ := (Algebra.TensorProduct.includeRight : C₁ →ₐ[O] Ω ⊗[O] C₁).range
  let B₂ := (Algebra.TensorProduct.includeRight : C₂ →ₐ[O] Ω ⊗[O] C₂).range
  have : Algebra.FiniteType O B₁ := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  have : Algebra.FiniteType O B₂ := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  let φ : B₁ →ₐ[O] B₂ := (f.comp B₁.val).codRestrict B₂ (by rintro ⟨_, c, rfl⟩; exact hfC c)
  have hφ : Function.Injective φ := fun x y hxy ↦ Subtype.ext (hf congr(($hxy).val))
  -- In almost all fibres it is dominant, and `B₁` and `B₂` agree with `C₁` and `C₂`.
  refine (((forAlmostAllFibers_nonempty_equiv_range Ω C₁).and (forAlmostAllFibers_nonempty_equiv_range Ω C₂)).and
    ((forAlmostAllFibers_denseRange φ hφ).and h)).mono fun L _ _ ⟨⟨⟨e₁⟩, ⟨e₂⟩⟩, hd, _⟩ ↦ ?_
  have := preirreducibleSpace_of_injective e₂.symm e₂.symm.injective
  have := preirreducibleSpace_of_denseRange hd
  exact preirreducibleSpace_of_injective e₁ e₁.injective

/-- The coordinate ring of the open set `h ≠ 0` in the hypersurface `P = 0`. -/
private abbrev HypersurfaceAway {R σ : Type*} [CommRing R] (P h : MvPolynomial σ R) : Type _ :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) h)

omit [IsDomain O] in
/-- Base change of an open set in a hypersurface. -/
private theorem exists_tensorProduct_hypersurfaceAway_equiv {σ : Type*} (P h : MvPolynomial σ O) (O' : Type u)
    [CommRing O'] [Algebra O O'] :
    ∃ e : O' ⊗[O] HypersurfaceAway P h ≃ₐ[O'] HypersurfaceAway (P.map (algebraMap O O')) (h.map (algebraMap O O')),
      ∀ G : MvPolynomial σ O, e (1 ⊗ₜ algebraMap _ _ G) = algebraMap _ _ (G.map (algebraMap O O')) := by
  let e₀ := ((Ideal.span {P}).tensorQuotientMvPolynomialEquiv (B := O')).trans
    (Ideal.quotientEquivAlgOfEq O' (by rw [Ideal.map_span, Set.image_singleton] :
      _ = Ideal.span {P.map (algebraMap O O')}))
  have he₀ (G) : e₀ (1 ⊗ₜ Ideal.Quotient.mk (Ideal.span {P}) G) =
      Ideal.Quotient.mk (Ideal.span {P.map (algebraMap O O')}) (G.map (algebraMap O O')) := by
    simp [e₀]
  refine ⟨(IsLocalization.Away.tensorProductEquivTMulRight O O' (Ideal.Quotient.mk (Ideal.span {P}) h) _).trans
    (IsLocalization.algEquivOfAlgEquiv (M := .powers ((1 : O') ⊗ₜ[O] Ideal.Quotient.mk (Ideal.span {P}) h))
      (T := .powers (Ideal.Quotient.mk _ (h.map (algebraMap O O')))) _ _ e₀ ?_), fun G ↦ ?_⟩
  · simp [Submonoid.map_powers, he₀]
  · rw [IsScalarTower.algebraMap_apply _ (MvPolynomial σ O ⧸ Ideal.span {P}), AlgEquiv.trans_apply,
      IsLocalization.Away.tensorProductEquivTMulRight_tmul, IsLocalization.algEquivOfAlgEquiv_eq,
      Ideal.Quotient.algebraMap_eq, he₀]
    rfl

/-- Almost all fibres of an open set in an absolutely irreducible hypersurface are irreducible or empty. -/
private theorem forAlmostAllFibers_preirreducibleSpace_hypersurfaceAway (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra O Ω] [FaithfulSMul O Ω] {n : ℕ} (P h : MvPolynomial (Fin n) O)
    (hP : Irreducible (P.map (algebraMap O Ω))) :
    ForAlmostAllFibers O fun L _ _ ↦ PreirreducibleSpace (PrimeSpectrum (L ⊗[O] HypersurfaceAway P h)) := by
  let := FractionRing.liftAlgebra O Ω
  obtain ⟨s, hs, hsP⟩ := MvPolynomial.exists_away_irreducible_map O (FractionRing O) Ω (Fin n) P
    (by rwa [← IsScalarTower.algebraMap_eq])
  refine ⟨s, hs, fun L _ _ hsL ↦ ?_⟩
  -- `P` stays irreducible over `L`, so it defines an irreducible hypersurface.
  have hPL := hsP L (IsLocalization.Away.lift s hsL.isUnit)
  rw [IsLocalization.Away.lift_comp] at hPL
  have : (Ideal.span {P.map (algebraMap O L)}).IsPrime := (Ideal.span_singleton_prime hPL.ne_zero).mpr hPL.prime
  have : PreirreducibleSpace (PrimeSpectrum (HypersurfaceAway (P.map (algebraMap O L)) (h.map (algebraMap O L)))) :=
    (PrimeSpectrum.localization_away_isOpenEmbedding _ (Ideal.Quotient.mk (Ideal.span {P.map (algebraMap O L)})
      (h.map (algebraMap O L)))).preirreducibleSpace
  obtain ⟨e, -⟩ := exists_tensorProduct_hypersurfaceAway_equiv P h L
  exact preirreducibleSpace_of_injective e e.injective

/-- Finitely many polynomials over a field `Ω ⊇ O` are defined over a finitely generated `O`-subalgebra `O'` of `Ω`. -/
private theorem exists_finiteType_forall_mem_range_map {Ω : Type u} {σ : Type*} [Field Ω] [Algebra O Ω]
    [FaithfulSMul O Ω] (X : Finset (MvPolynomial σ Ω)) :
    ∃ (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : Algebra O O') (_ : Algebra O' Ω) (_ : IsScalarTower O O' Ω)
      (_ : FaithfulSMul O O') (_ : FaithfulSMul O' Ω) (_ : Algebra.FiniteType O O'),
      ∀ G ∈ X, G ∈ Set.range (MvPolynomial.map (algebraMap O' Ω)) := by
  classical
  let O' := Algebra.adjoin O (X.biUnion MvPolynomial.coeffs : Set Ω)
  have : Algebra.FiniteType O O' := O'.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _)
  refine ⟨O', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    this, fun G hG ↦ ?_⟩
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset, Subalgebra.setRange_algebraMap]
  exact (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem _ hG)).trans Algebra.subset_adjoin

/-- **Almost all fibres are irreducible.** Let `A` be an algebra of finite type over a domain `O` whose base change to
an algebraically closed field `Ω ⊇ O` is a domain. Then almost all fibres of `A` have an irreducible spectrum. -/
theorem forAlmostAllFibers_irreducibleSpace (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω]
    [FaithfulSMul O Ω] (A : Type u) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] [IsDomain (Ω ⊗[O] A)] :
    ForAlmostAllFibers O fun L _ _ ↦ IrreducibleSpace (PrimeSpectrum (L ⊗[O] A)) := by
  classical
  -- `A` contains `O`, so almost all fibres are not empty.
  have : FaithfulSMul O (Ω ⊗[O] A) := .trans O Ω _
  have : FaithfulSMul O A := (faithfulSMul_iff_algebraMap_injective O A).mpr fun x y hxy ↦
    FaithfulSMul.algebraMap_injective O (Ω ⊗[O] A)
      (by simpa using congr((Algebra.TensorProduct.includeRight : A →ₐ[O] Ω ⊗[O] A) $hxy))
  suffices ForAlmostAllFibers O fun L _ _ ↦ PreirreducibleSpace (PrimeSpectrum (L ⊗[O] A)) from
    (this.and (.nontrivial_tensorProduct A)).mono fun L _ _ ⟨_, _⟩ ↦ { toNonempty := inferInstance }
  -- An open set `h ≠ 0` in an irreducible hypersurface `P = 0` dominates `Spec (Ω ⊗ A)`.
  obtain ⟨n, P, h, hP, -, f, hf⟩ := exists_injective_algHom_away_quotient_irreducible Ω (Ω ⊗[O] A)
  -- `P`, `h` and the numerators `G a` of the images of generators `a` of `A` are defined over some `O' ⊆ Ω`.
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType O A›.out
  have (a : A) : ∃ (N : ℕ) (G : MvPolynomial (Fin n) Ω),
      f (1 ⊗ₜ a) * algebraMap _ _ h ^ N = algebraMap _ (HypersurfaceAway P h) G := by
    obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {P}) h) (f (1 ⊗ₜ a))
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨N, G, hx⟩
  choose N G hG using this
  obtain ⟨O', _, _, _, _, _, _, _, _, hO'⟩ :=
    exists_finiteType_forall_mem_range_map (O := O) ({P, h} ∪ s.image G)
  obtain ⟨P, rfl⟩ := hO' P (by simp)
  obtain ⟨h, rfl⟩ := hO' h (by simp)
  -- So over `O'` the map sends `O' ⊗ A` to the image `T` of the coordinate ring of the hypersurface.
  obtain ⟨e, he⟩ := exists_tensorProduct_hypersurfaceAway_equiv P h Ω
  let c := Algebra.TensorProduct.cancelBaseChange O O' Ω Ω A
  have : IsDomain (Ω ⊗[O'] (O' ⊗[O] A)) := c.toMulEquiv.isDomain
  let g : Ω ⊗[O'] (O' ⊗[O] A) →ₐ[O'] Ω ⊗[O'] HypersurfaceAway P h :=
    ((e.symm.toAlgHom.comp f).comp c.toAlgHom).restrictScalars O'
  have hg : Function.Injective g := e.symm.injective.comp (hf.comp c.injective)
  let T := (Algebra.TensorProduct.includeRight : HypersurfaceAway P h →ₐ[O'] Ω ⊗[O'] HypersurfaceAway P h).range
  have hT : (⊤ : Subalgebra O' (O' ⊗[O] A)) ≤ T.comap (g.comp Algebra.TensorProduct.includeRight) := by
    rw [← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    -- The image of a generator `a` is `G a / h ^ N a`, and both polynomials are defined over `O'`.
    obtain ⟨G₀, hG₀⟩ := hO' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem G ha))
    obtain ⟨u, hu⟩ : IsUnit (algebraMap (MvPolynomial (Fin n) O') (HypersurfaceAway P h) h) :=
      IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (Ideal.span {P}) h)
    let ι := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRightRingHom
    have hι (G : MvPolynomial (Fin n) O') : ι (algebraMap _ _ G) = algebraMap _ _ (G.map (algebraMap O' Ω)) := he G
    refine ⟨algebraMap _ _ G₀ * ↑u⁻¹ ^ N a, e.injective ?_⟩
    calc ι (algebraMap _ _ G₀ * ↑u⁻¹ ^ N a) = f (1 ⊗ₜ a) * ι (u * ↑u⁻¹) ^ N a := by
          rw [map_mul, map_pow, hι, hG₀, ← hG, ← hι, ← hu, map_mul, mul_pow, mul_assoc]
      _ = e (g (1 ⊗ₜ (1 ⊗ₜ a))) := by simp [g, c]
  have h' := forAlmostAllFibers_preirreducibleSpace_of_injective g hg (fun x ↦ hT (Algebra.mem_top (x := x)))
    (forAlmostAllFibers_preirreducibleSpace_hypersurfaceAway Ω P h hP)
  -- This proves the claim for the fibres of `O' ⊗ A`. They are the fibres of `A`, up to an extension of `L`.
  refine .of_finiteType (O' := O') (fun L L' _ _ _ _ _ _ _ ↦ ?_) (h'.mono fun L' _ _ _ ↦ ?_)
  · have := preirreducibleSpace_of_injective (Algebra.TensorProduct.cancelBaseChange O L L' L' A) (AlgEquiv.injective _)
    exact preirreducibleSpace_of_injective (Algebra.TensorProduct.includeRight : L ⊗[O] A →ₐ[L] L' ⊗[L] (L ⊗[O] A))
      (Algebra.TensorProduct.includeRight_injective (algebraMap L L').injective)
  · let : Algebra O L' := ((algebraMap O' L').comp (algebraMap O O')).toAlgebra
    have : IsScalarTower O O' L' := .of_algebraMap_eq' rfl
    exact preirreducibleSpace_of_injective (Algebra.TensorProduct.cancelBaseChange O O' L' L' A).symm
      (AlgEquiv.injective _)

end Functoriality
