/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PinnedLieAlgebra
import Functoriality.Lemmas.PinnedHomomorphism
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Reflections in a pinned group

Consider a connected reductive group over an algebraically closed field of characteristic zero, with a maximal torus
`T`, simple roots `a i`, simple coroots `c i` and root vectors `e i` as in the structure `IsPinnedBy`. Let `O` be a
nonempty finite set of simple roots and `m` an integer such that the pairing of `m • ∑ i ∈ O, c i` with every root in
`O` is `2`. If `O` has only one element, then `m = 1`. Another example is an orbit of an automorphism of the Dynkin
diagram, with `m = 1` or `m = 2`.

We construct a point `n` of the group that acts on `T` like a reflection for the set `O`, and that is fixed by all
automorphisms which preserve `T` and the data for `O`.

## Main results

* `maximalTorusPoint`: the point of `T` with given values on the characters.
* `IsPinnedBy.exists_isSl2Triple`: the elements `m • ∑ i ∈ O, c i` and `∑ i ∈ O, e i` of the Lie algebra belong to an
  `sl₂`-triple.
* `IsPinnedBy.exists_reflectionPoint`: the point `n` and its properties.

## The construction

The `sl₂`-triple gives a homomorphism `Φ` from `SL₂` to the group (`IsSl2Triple.sl2CoordinateMap` in TauCeti), and `n`
is the image of the matrix `[[0, -1], [1, 0]]`.

* *Invariance.* Let `ψ` be an endomorphism of the group whose differential fixes the first two elements of the triple.
  It also fixes the third one, because the first two determine it. So `ψ ∘ Φ = Φ`, and `ψ` fixes `n`.
* *Conjugation.* Let `μ` be the cocharacter `m • ∑ i ∈ O, c i`. Then `μ z` is the image of the diagonal matrix with the
  entries `z` and `z⁻¹`, and `n * μ z * n⁻¹ = (μ z)⁻¹`. Let `t` be a point of `T` at which the roots in `O` have the
  same value, and let `z ^ 2` be this value. Then `t = t₀ * μ z` for a point `t₀` at which the roots in `O` have the
  value `1`. The conjugation with `t₀` fixes the triple, so `t₀` commutes with the image of `Φ`. Therefore
  `n * t * n⁻¹ = t₀ * (μ z)⁻¹ = t * (μ (z ^ 2))⁻¹`.
-/

@[expose] public section

open CategoryTheory Module TauCeti

universe u

namespace Functoriality

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The point of a split maximal torus with given values on the characters. -/
noncomputable def maximalTorusPoint (T : SplitMaximalTorus k H r) :
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* kˣ) →* WithConv (H →ₐ[k] k) :=
  (BialgHom.mapDomain T.coordinateMap.hom).comp (DiagonalizableGroup.pointsMulEquiv (R := k) (A := k)).symm.toMonoidHom

/-! ### The homomorphism from `SL₂` that belongs to an `sl₂`-triple -/

/-- The differential of a cocharacter `c` of a split torus takes the value `c χ` on the character `χ`. -/
private theorem derivationComp_cocharacter_id {I : Type*} [Finite I] (c : (I →₀ ℤ) →+ ℤ) :
    derivationComp (B := k) ((BialgHom.id k (MonoidAlgebra k (Multiplicative (I →₀ ℤ)))).cocharacter
        c.toMultiplicative) ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
      (characterDifferentialEquiv I).symm ((Int.castAddHom k).comp c) := by
  refine characterDifferential_injective (AddMonoidHom.ext fun χ ↦ ?_)
  rw [characterDifferential_characterDifferentialEquiv_symm, characterDifferential_apply,
    algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, BialgHom.cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, zsmul_one]
  rfl

/-- The differential of a cocharacter `c` of the torus is `cocharacterLie T c`. -/
private theorem derivationComp_cocharacter (T : SplitMaximalTorus k H r) (c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ) :
    derivationComp (B := k) (T.coordinateMap.hom.cocharacter c.toMultiplicative)
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
      Derivation.cotangentDualLieEquiv (cocharacterLie T c) := by
  have h := congrArg (derivationComp (B := k) T.coordinateMap.hom) (derivationComp_cocharacter_id c)
  rw [← LinearMap.comp_apply, ← derivationComp_comp, BialgHom.cocharacter_id_comp] at h
  rw [cocharacterLie_apply, cotangentDualLieEquiv_torusLie, derivationCompLieHom_apply]
  exact h

/-- The Weyl element of `SL₂` inverts the diagonal matrices. -/
private theorem weylPoint_mul_pointsHom_mul_inv (z : kˣ) :
    SpecialLinear.weylPoint k * Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) z *
        (SpecialLinear.weylPoint k)⁻¹ =
      Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) z⁻¹ := by
  apply (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).injective
  rw [map_mul, map_mul, map_inv, map_inv, map_inv, SpecialLinear.pointsMulEquiv_weylPoint,
    SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero]
  refine Matrix.SpecialLinearGroup.S_mul_mul_S_inv_of_isSymm ?_
  rw [Matrix.SpecialLinearGroup.diag2nUnit_coe]
  exact Matrix.isSymm_diagonal _

variable [CharZero k] {T : SplitMaximalTorus k H r} {d : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}

/-- If the differential of an endomorphism `ψ` of a group fixes the elements `h` and `e` of an `sl₂`-triple, then the
homomorphism from `SL₂` that belongs to the triple does not change under the composition with `ψ`. -/
private theorem comp_sl2CoordinateMap {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (t : IsSl2Triple h e f) {ψ : H ⟶ H} (hh : derivationCompLieHom (B := k) ψ.hom h = h)
    (he : derivationCompLieHom (B := k) ψ.hom e = e) : ψ ≫ t.sl2CoordinateMap = t.sl2CoordinateMap := by
  have hf {h' e' f' : Derivation k H (Bialgebra.CounitAlgebra k H k)} (t' : IsSl2Triple h' e' f') (hh : h' = h)
      (he : e' = e) : t'.sl2CoordinateMap = t.sl2CoordinateMap := by
    subst hh he
    obtain rfl := t.f_eq_of_isSl2Triple k t'
    rfl
  have h₀ : derivationCompLieHom (B := k) ψ.hom h ≠ 0 := by rw [hh]; exact t.h_ne_zero
  exact (t.sl2CoordinateMap_map ψ h₀).symm.trans (hf _ hh he)

/-- The homomorphism from the points of `SL₂` to the points of the group that belongs to an `sl₂`-triple. -/
private noncomputable def sl2Points {h e f : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h e f) :
    WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k) →* WithConv (H →ₐ[k] k) :=
  BialgHom.mapDomain (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).sl2CoordinateMap.hom

/-- An endomorphism `ψ` of the group that maps the torus to itself and fixes the first two elements of an `sl₂`-triple
`(d, e, f)`, where `d` is a cocharacter of the torus, fixes the points in the image of `SL₂`. -/
private theorem mapDomain_sl2Points {e f : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple (cocharacterLie T d) e f) {ψ : H ⟶ H}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hT : T.coordinateMap.hom.comp ψ.hom =
      (MonoidAlgebra.mapDomainBialgHom k φ.toMultiplicative).comp T.coordinateMap.hom)
    (hd : ∀ χ, d (φ χ) = d χ) (he : Derivation.dualCotangentMap ψ.hom e = e) (x) :
    BialgHom.mapDomain ψ.hom (sl2Points t x) = sl2Points t x := by
  rw [sl2Points, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← CommHopfAlgCat.hom_comp,
    comp_sl2CoordinateMap]
  · rw [cocharacterLie_apply, cotangentDualLieEquiv_torusLie, ← LieHom.comp_apply, ← derivationCompLieHom_comp, hT,
      derivationCompLieHom_comp, LieHom.comp_apply]
    refine congrArg _ (characterDifferential_injective (AddMonoidHom.ext fun χ ↦ ?_))
    rw [characterDifferential_derivationCompLieHom_mapDomainBialgHom,
      characterDifferential_characterDifferentialEquiv_symm]
    exact congrArg (Int.castAddHom k) (hd χ)
  · rw [derivationCompLieHom_apply, Derivation.cotangentDualLieEquiv_apply,
      ← Derivation.cotangentLinearEquiv_dualCotangentMap, he]

/-- The image of the diagonal matrix with the entries `z` and `z⁻¹` is the value of the cocharacter `d` at `z`. -/
private theorem sl2Points_pointsHom {e f : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple (cocharacterLie T d) e f) (z : kˣ) :
    sl2Points t (Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) z) =
      maximalTorusPoint T ((zpowersHom kˣ z).comp d.toMultiplicative) := by
  let s := t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))
  have h₁ : s.cocharacter = T.coordinateMap.hom.cocharacter d.toMultiplicative :=
    BialgHom.eq_of_derivationComp_eq (s.derivationComp_cocharacter_unit.trans (derivationComp_cocharacter T d).symm)
  have h₂ := T.coordinateMap.hom.pointsHom_cocharacter d.toMultiplicative (A := k) z
  rw [← h₁, IsSl2Triple.cocharacter_def, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, ← Cocharacter.pointsHom_apply] at h₂
  refine h₂.trans (congrArg (BialgHom.mapDomain T.coordinateMap.hom) ((MulEquiv.eq_symm_apply _).2 ?_))
  refine MonoidHom.ext fun χ ↦ ?_
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom, DiagonalizableGroup.pairing_def]
  rfl

end

/-! ### The reflection for a set of simple roots -/

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

namespace IsPinnedBy

variable {S : Type*} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {a : S → ULift.{u} (Fin r) →₀ ℤ}
  {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} {e : S → Dual k (Bialgebra.CotangentSpace k H)}

/-- Let `O` be a nonempty finite set of simple roots such that the pairing of `m • ∑ i ∈ O, c i` with every root in `O`
is `2`. Then this multiple of the sum of the coroots and the sum of the root vectors belong to an `sl₂`-triple. -/
theorem exists_isSl2Triple [Finite S] (h : IsPinnedBy T B a c e) {O : Finset S} (hO : O.Nonempty) {m : ℤ}
    (hm : ∀ j ∈ O, m * ∑ i ∈ O, c i (a j) = 2) :
    ∃ f, IsSl2Triple (cocharacterLie T (m • ∑ i ∈ O, c i)) (∑ i ∈ O, e i) f := by
  choose f hf hef using h.exists_lie_eq_cocharacterLie
  have hp (j) (hj : j ∈ O) : (m • ∑ i ∈ O, c i) (a j) = 2 := by
    rw [AddMonoidHom.smul_apply, sum_apply, smul_eq_mul, hm j hj]
  obtain ⟨j, hj⟩ := hO
  refine ⟨m • ∑ i ∈ O, f i, fun h₀ ↦ ?_, ?_, ?_, ?_⟩
  · -- the first element is not zero, because it acts on `e j` as multiplication by `2`
    have h₁ := cocharacterLie_lie T (m • ∑ i ∈ O, c i) (h.rootVector_mem j)
    rw [h₀, zero_lie, hp j hj, ← Int.cast_smul_eq_zsmul k] at h₁
    exact h.rootVector_ne_zero j ((smul_eq_zero.1 h₁.symm).resolve_left (by norm_num))
  · rw [lie_zsmul, map_zsmul, map_sum, lie_sum]
    refine congrArg (m • ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [sum_lie, Finset.sum_eq_single j (fun i _ hij ↦ h.lie_rootVector_eq_zero hij (hf j)) (absurd hj), hef]
  · rw [lie_sum]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans Finset.smul_sum.symm
    rw [cocharacterLie_lie T _ (h.rootVector_mem j), hp j hj, ofNat_zsmul]
  · rw [lie_zsmul, lie_sum, smul_comm 2 m, ← smul_neg, Finset.smul_sum (r := 2), ← Finset.sum_neg_distrib]
    refine congrArg (m • ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [cocharacterLie_lie T _ (hf j), map_neg, hp j hj, neg_smul, ofNat_zsmul]

/-- **The reflection for a set of simple roots.** Let `O` be a nonempty finite set of simple roots such that the pairing
of `m • ∑ i ∈ O, c i` with every root in `O` is `2`. Then the group has a point `n` with the following properties.

* It is fixed by every endomorphism `ψ` of the group that maps the maximal torus to itself, preserves the sum of the
  coroots `c i` for `i ∈ O`, and whose differential preserves the sum of the root vectors `e i` for `i ∈ O`.
* Let `t` be a point of the maximal torus at which all roots in `O` have the same value, and let `i ∈ O`. Then
  `n * t * n⁻¹` is the point of the torus with the value `t (χ - (m * ∑ j ∈ O, c j χ) • a i)` at the character `χ`. -/
theorem exists_reflectionPoint [Finite S] (h : IsPinnedBy T B a c e) {O : Finset S} (hO : O.Nonempty) {m : ℤ}
    (hm : ∀ j ∈ O, m * ∑ i ∈ O, c i (a j) = 2) :
    ∃ n : WithConv (H →ₐ[k] k),
      (∀ (ψ : H ⟶ H) (φ : (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ)),
        T.coordinateMap.hom.comp ψ.hom =
          (MonoidAlgebra.mapDomainBialgHom k φ.toMultiplicative).comp T.coordinateMap.hom →
        (∀ χ, ∑ i ∈ O, c i (φ χ) = ∑ i ∈ O, c i χ) →
        Derivation.dualCotangentMap ψ.hom (∑ i ∈ O, e i) = ∑ i ∈ O, e i → BialgHom.mapDomain ψ.hom n = n) ∧
      ∀ t t' : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* kˣ, ∀ i ∈ O,
        (∀ j ∈ O, t (.ofAdd (a j)) = t (.ofAdd (a i))) →
        (∀ χ, t' (.ofAdd χ) = t (.ofAdd (χ - (m * ∑ j ∈ O, c j χ) • a i))) →
        n * maximalTorusPoint T t * n⁻¹ = maximalTorusPoint T t' := by
  obtain ⟨f, s⟩ := h.exists_isSl2Triple hO hm
  have hd (χ) : (m • ∑ i ∈ O, c i) χ = m * ∑ i ∈ O, c i χ := by
    rw [AddMonoidHom.smul_apply, sum_apply, smul_eq_mul]
  refine ⟨sl2Points s (SpecialLinear.weylPoint k), fun ψ φ hT hc he ↦
    mapDomain_sl2Points s hT (fun χ ↦ by rw [hd, hd, hc]) he _, fun t t' i hi ht ht' ↦ ?_⟩
  let μ (z : kˣ) : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* kˣ :=
    (zpowersHom kˣ z).comp (m • ∑ i ∈ O, c i).toMultiplicative
  have hμ (z : kˣ) (χ) : μ z (.ofAdd χ) = z ^ (m * ∑ i ∈ O, c i χ) := congrArg (z ^ ·) (hd χ)
  -- the point `t` is the product of a point `μ z` and of a point `t₀` at which the roots in `O` have the value `1`
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_sq_eq_units (t (.ofAdd (a i)))
  obtain ⟨t₀, h₀⟩ : ∃ t₀, t₀ = t * (μ z)⁻¹ := ⟨_, rfl⟩
  have ht₀ (j) (hj : j ∈ O) : t₀ (.ofAdd (a j)) = 1 := by
    rw [h₀, mul_apply, inv_apply, hμ, hm j hj, ht j hj, ← hz, zpow_ofNat, mul_inv_cancel]
  have ht₁ : t = t₀ * μ z := h₀ ▸ (inv_mul_cancel_right t (μ z)).symm
  have ht₂ : t' = t₀ * μ z⁻¹ := by
    refine MonoidHom.ext fun χ ↦ ?_
    obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
    rw [ht', ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, ← hz, h₀, mul_apply, mul_apply, inv_apply, hμ, hμ, inv_zpow,
      mul_assoc, ← mul_inv, ← mul_zpow, ← pow_two, div_eq_mul_inv]
  -- the point `t₀` commutes with the image of `SL₂`
  have hcomm (x) : maximalTorusPoint T t₀ * sl2Points s x * (maximalTorusPoint T t₀)⁻¹ = sl2Points s x := by
    rw [← HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, ← CommHopfAlgCat.innerConjugationIso_hom_hom]
    refine mapDomain_sl2Points s (ψ := (H.innerConjugationIso (maximalTorusPoint T t₀)).hom) (φ := AddMonoidHom.id _)
      ?_ (fun _ ↦ rfl) ?_ x
    · have h₁ := congrArg (fun U ↦ U.coordinateMap.hom) (T.comapOfIso_innerConjugationIso
        ((DiagonalizableGroup.pointsMulEquiv (R := k) (A := k)).symm t₀))
      rw [SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp] at h₁
      refine h₁.trans (BialgHom.ext fun x ↦ ?_)
      exact (DFunLike.congr_fun MonoidAlgebra.mapDomainBialgHom_id (T.coordinateMap.hom x)).symm
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [CommHopfAlgCat.innerConjugationIso_hom_hom, Derivation.dualCotangentMap_pointConjugationBialgEquiv]
      have h₁ : DiagonalizableGroup.charOfPoint
          ((DiagonalizableGroup.pointsMulEquiv (R := k) (A := k)).symm t₀).ofConv = t₀ :=
        (DiagonalizableGroup.pointsMulEquiv (R := k) (A := k)).apply_symm_apply t₀
      refine (Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace _ _ (h.rootVector_mem j)).trans ?_
      exact (congrArg (· • e j) ((DFunLike.congr_fun h₁ _).trans (ht₀ j hj))).trans (one_smul _ _)
  -- the Weyl element of `SL₂` inverts the diagonal matrices
  have h₂ := mul_inv_eq_iff_eq_mul.1 (hcomm (SpecialLinear.weylPoint k))
  rw [ht₁, ht₂, map_mul, map_mul, ← sl2Points_pointsHom s, ← sl2Points_pointsHom s, ← weylPoint_mul_pointsHom_mul_inv,
    map_mul, map_mul, map_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc, h₂]

end IsPinnedBy

end Functoriality
