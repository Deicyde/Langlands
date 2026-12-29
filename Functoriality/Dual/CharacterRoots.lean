/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.CharacterPairing
import Functoriality.Group.RootSpaces.Centralizer
import Functoriality.Lemmas.CharacterRoots
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Rational
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.Bialgebra.GroupLike.Galois

/-!
# Primitive characters of a reductive group

Let `G` be a connected reductive group over `F` with an absolute root datum `D`, and let `χ` be a character of `G` over
`F`. The restriction of `χ` to the maximal torus of `D` is an element of `X`. It determines `χ`, and `χ` is divisible by
`n` if its restriction is divisible by `n` in `X`. So every character of `G` is a multiple of a primitive one.

## Main results

* `restrictedCharacter_injective`: a character of `G` is determined by its restriction to the maximal torus.
* `exists_nsmul_eq_of_nsmul_eq_restrictedCharacter`: a character of `G` is divisible by `n ≠ 0` if its restriction is.
* `exists_eq_characterPairing_smul`: for every character `χ` of `G` there are a character `χ₀` of `G` and a cocharacter
  `y ∈ Y` of the torus with `χ = ⟨χ, y⟩ χ₀`. If `χ ≠ 0`, then this gives `⟨χ₀, y⟩ = 1`, so `χ₀` is primitive.

## The proof

The torus splits over a finite Galois extension `E` of `F`. Over `E` there is a cocharacter whose centralizer is the
maximal torus, so the results of `Functoriality.Lemmas.CharacterRoots` give a root of `χ` over `E`. Roots of characters
are unique, so the Galois group of `E` over `F` fixes this root, and it is defined over `F`.
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)

/-- The maximal torus of an absolute root datum is a maximal torus over every algebraically closed extension of `F`. -/
private theorem isMaximalTorus_baseChange_of_isAlgClosed (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] :
    HopfIdeal.IsMaximalTorus K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) D.torus) := by
  let f : AlgebraicClosure F →ₐ[F] K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) K := f.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have h := D.isMaximalTorus_baseChange.baseChange K
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal] at h
  refine (HopfIdeal.IsMaximalTorus.comapOfIso_iff
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure F) F K G) _).1 ?_
  simpa only [FiniteTypeCommHopfAlgCat.toBialgHom, FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_hom] using h

/-- Over the splitting field the maximal torus of an absolute root datum is a split maximal torus. -/
private theorem exists_splitMaximalTorus_splittingField :
    ∃ (r : ℕ) (T : SplitMaximalTorus D.splittingField
      (FiniteTypeCommHopfAlgCat.baseChange (K := D.splittingField) G).obj r),
        T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal D.torus := by
  let E := D.splittingField
  let I := CommHopfAlgCat.baseChangeHopfIdeal (K := E) D.torus
  let GE := FiniteTypeCommHopfAlgCat.baseChange (K := E) G
  have hs : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.quotient GE I) :=
    (splitTorusCommHopfAlgProperty E).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := E) D.torus).symm) D.split
  obtain ⟨r, ⟨q⟩⟩ := (splitTorusCommHopfAlgProperty_iff E _).1 hs
  let e : CommHopfAlgCat.quotient GE.obj I ≅ _ := ((ObjectProperty.ι _).mapIso q).symm
  refine ⟨r, ⟨CommHopfAlgCat.mkQuotient GE.obj I ≫ e.hom, CommHopfAlgCat.mkQuotient_comp_hom_surjective e,
    fun K _ _ _ ↦ ?_⟩, HopfIdeal.ext fun x ↦ ?_⟩
  · let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
    rw [CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom, CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal]
    simpa only [FiniteTypeCommHopfAlgCat.toBialgHom, FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_hom] using
      (isMaximalTorus_baseChange_of_isAlgClosed D K).comapOfIso
        (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := E) F K G)
  · rw [SplitMaximalTorus.mem_definingIdeal, ← HopfIdeal.mem_kerOfSurjective _
      (CommHopfAlgCat.mkQuotient_comp_hom_surjective e), CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom]

/-- Over the splitting field there is a cocharacter whose centralizer is the maximal torus. -/
private theorem exists_leviDefiningHopfIdeal_eq :
    ∃ l : (FiniteTypeCommHopfAlgCat.baseChange (K := D.splittingField) G).obj →ₐc[D.splittingField]
      LaurentPolynomial D.splittingField, leviDefiningHopfIdeal l = CommHopfAlgCat.baseChangeHopfIdeal D.torus := by
  obtain ⟨r, T, hT⟩ := exists_splitMaximalTorus_splittingField D
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom) fun h ↦
      (Derivation.mem_nontrivialAdjointWeights.1 h).1 rfl
  exact ⟨_, (leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (D.reductive.baseChange (K := D.splittingField)) T hψ).trans hT⟩

/-- If the function `x` vanishes on the maximal torus, then so does its base change. -/
private theorem one_tmul_mem {x : G.obj} (hx : x ∈ D.torus) :
    (1 : D.splittingField) ⊗ₜ[F] x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := D.splittingField) D.torus := by
  have h : (CommHopfAlgCat.mkQuotient G.obj D.torus).hom x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
  rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff, CommHopfAlgCat.baseChangeMap_apply_tmul, h, TensorProduct.tmul_zero]

/-- **A character of `G` over `F` is determined by its restriction to the maximal torus.** -/
theorem restrictedCharacter_injective : Function.Injective (restrictedCharacter D) := by
  refine (injective_iff_map_eq_zero _).2 fun χ hχ ↦ ?_
  obtain ⟨l, hl⟩ := exists_leviDefiningHopfIdeal_eq D
  have hE := D.reductive.baseChange (K := D.splittingField)
  have := hE.smooth
  have := hE.geometricallyConnected.connectedSpace
  have h₁ : (CommHopfAlgCat.mkQuotient G.obj D.torus).hom.mapGroupLike χ.toMul = 1 :=
    groupLikeBaseChange_injective (K := AlgebraicClosure F) (by
      rw [← characterEquiv_restrictedCharacter, hχ, map_zero, toMul_zero, map_one])
  have h₂ : χ.toMul.val - 1 ∈ D.torus :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ((BialgHom.val_mapGroupLike _ _).symm.trans (congrArg GroupLike.val h₁))
  have h₃ : (groupLikeBaseChange (K := D.splittingField) χ.toMul).val - 1 ∈ leviDefiningHopfIdeal l := by
    rw [hl, val_groupLikeBaseChange, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
    exact one_tmul_mem D h₂
  exact Additive.toMul.injective (groupLikeBaseChange_injective
    ((eq_one_of_sub_one_mem_leviDefiningHopfIdeal l h₃).trans (map_one _).symm))

/-- **Divisible characters.** Let `χ` be a character of `G` over `F`, and let `n ≠ 0`. If the restriction of `χ` to the
maximal torus is `n` times an element of `X`, then `χ` is `n` times a character of `G` over `F`. -/
theorem exists_nsmul_eq_of_nsmul_eq_restrictedCharacter {χ : Additive (GroupLike F G.obj)} {x : X} {n : ℕ} (hn : n ≠ 0)
    (hx : n • x = restrictedCharacter D χ) : ∃ χ₀ : Additive (GroupLike F G.obj), n • χ₀ = χ := by
  obtain ⟨l, hl⟩ := exists_leviDefiningHopfIdeal_eq D
  have hE := D.reductive.baseChange (K := D.splittingField)
  have := hE.smooth
  have := hE.geometricallyConnected.connectedSpace
  let ξ := (D.characterEquiv x).toMul
  have hξ : ξ ^ n = groupLikeBaseChange (K := AlgebraicClosure F)
      ((CommHopfAlgCat.mkQuotient G.obj D.torus).hom.mapGroupLike χ.toMul) := by
    rw [← characterEquiv_restrictedCharacter, ← hx, map_nsmul]
    rfl
  -- the Galois group fixes `ξ`, so `ξ` is defined over `F`
  have hξ' (σ : Field.absoluteGaloisGroup F) : σ • ξ = ξ := by
    have hT := D.isTorus.baseChange (AlgebraicClosure F)
    have : Algebra.Smooth (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus) :=
      (smoothCommHopfAlgProperty_iff _).1 (hT.smooth _ _)
    have : ConnectedSpace (PrimeSpectrum (AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj D.torus)) :=
      (hT.geometricallyConnected _ _).connectedSpace
    exact groupLike_eq_of_pow_eq_pow hn (by rw [← smul_pow', hξ, CommHopfAlgCat.smul_groupLikeBaseChange])
  obtain ⟨g, hg⟩ := (D.isTorus.multiplicativeType F _).exists_groupLikeBaseChange_eq_of_forall_smul_eq hξ'
  have hgn : g ^ n = (CommHopfAlgCat.mkQuotient G.obj D.torus).hom.mapGroupLike χ.toMul :=
    groupLikeBaseChange_injective (K := AlgebraicClosure F) (by rw [map_pow, hg, hξ])
  -- a function on `G` that is equal to this character on the torus
  obtain ⟨a, ha⟩ := CommHopfAlgCat.mkQuotient_surjective G.obj D.torus g.val
  have ha1 : Coalgebra.counit (R := F) a = 1 := by
    rw [← CoalgHomClass.counit_comp_apply (CommHopfAlgCat.mkQuotient G.obj D.torus).hom, ha]
    exact g.isGroupLikeElem_val.counit_eq_one
  have han : a ^ n - χ.toMul.val ∈ D.torus := by
    refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 ?_
    exact ((map_pow _ a n).trans (congrArg (· ^ n) ha)).trans
      ((congrArg GroupLike.val hgn).trans (BialgHom.val_mapGroupLike _ _))
  -- over the splitting field `χ` has an `n`-th root `f`
  obtain ⟨f, hf⟩ := exists_pow_eq_of_sub_mem_leviDefiningHopfIdeal l
    (χ := groupLikeBaseChange (K := D.splittingField) χ.toMul) (h := 1 ⊗ₜ a) hn (by simp [ha1]) (by
      rw [hl, val_groupLikeBaseChange, Algebra.TensorProduct.tmul_pow, one_pow, ← TensorProduct.tmul_sub]
      exact one_tmul_mem D han)
  -- roots are unique, so the Galois group fixes `f`, and `f` is defined over `F`
  have hf' (σ : D.splittingField ≃ₐ[F] D.splittingField) : σ • f = f :=
    groupLike_eq_of_pow_eq_pow hn (by
      rw [← smul_pow', hf, (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).1 ⟨χ.toMul, rfl⟩])
  obtain ⟨χ₀, h₀⟩ := (exists_groupLikeBaseChange_eq_iff_forall_smul_eq f).2 hf'
  refine ⟨.ofMul χ₀, Additive.toMul.injective (groupLikeBaseChange_injective (K := D.splittingField) ?_)⟩
  rw [toMul_nsmul, toMul_ofMul, map_pow, h₀, hf]

/-- **Every character of `G` over `F` is a multiple of a primitive one**: for every character `χ` there are a character
`χ₀` of `G` over `F` and a cocharacter `y ∈ Y` of the maximal torus with `χ = ⟨χ, y⟩ χ₀`. If `χ ≠ 0`, then this gives
`⟨χ₀, y⟩ = 1`. -/
theorem exists_eq_characterPairing_smul (χ : Additive (GroupLike F G.obj)) :
    ∃ (χ₀ : Additive (GroupLike F G.obj)) (y : Y), χ = characterPairing D χ y • χ₀ := by
  -- the values of the pairing with `χ` are the multiples of one of them
  obtain ⟨⟨m, y, rfl⟩, hm⟩ := IsAddCyclic.exists_generator (α := (characterPairing D χ).range)
  have hdvd (y' : Y) : characterPairing D χ y ∣ characterPairing D χ y' := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hm ⟨_, y', rfl⟩)
    exact ⟨k, by rw [mul_comm]; exact (congrArg Subtype.val hk).symm⟩
  -- dividing by it gives a character `x` of the torus
  let φ : Y →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun y' ↦ characterPairing D χ y' / characterPairing D χ y) fun a b ↦ by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd a)]).toIntLinearMap
  let x := D.rootDatum.toLinearMap.toPerfPair.symm φ
  have hx : characterPairing D χ y • x = restrictedCharacter D χ := by
    refine D.rootDatum.toLinearMap.toPerfPair.injective (LinearMap.ext fun y' ↦ ?_)
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact Int.mul_ediv_cancel' (hdvd y')
  obtain h₀ | h₀ := eq_or_ne (characterPairing D χ y) 0
  · refine ⟨0, y, restrictedCharacter_injective D ?_⟩
    rw [smul_zero, map_zero, ← hx, h₀, zero_smul]
  -- the theorem on roots is for positive multiples, so we split off the sign
  obtain ⟨χ₀, hχ₀⟩ := exists_nsmul_eq_of_nsmul_eq_restrictedCharacter D (Int.natAbs_ne_zero.2 h₀)
    (x := (characterPairing D χ y).sign • x) (χ := χ) (by
      rw [← natCast_zsmul, smul_smul, mul_comm, Int.sign_mul_natAbs, hx])
  refine ⟨(characterPairing D χ y).sign • χ₀, y, ?_⟩
  rw [smul_smul, mul_comm, Int.sign_mul_self_eq_natAbs, natCast_zsmul, hχ₀]

end Functoriality
