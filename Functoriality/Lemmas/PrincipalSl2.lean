/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PinnedLieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.WeylPoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap

/-!
# The principal `SL₂` of a pinned group

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero with a maximal torus
`T`, simple roots `a i`, simple coroots `c i` and simple root vectors `e i` (`IsPinnedBy`). Let `y` be a cocharacter of
`T` that is an integral combination of the simple coroots and has the pairing `2` with every simple root. (The sum of
the positive coroots is the only such cocharacter, but this is not needed here.)

* `IsPinnedBy.exists_isSl2TripleOrZero`: the tangent vector of `y` and the sum of the vectors `e i` are the first two
  elements of an `sl₂`-triple in the Lie algebra, the principal `sl₂`-triple. If there are no simple roots, that is, if
  `G` is a torus, then all three elements are zero.
* `IsPinnedBy.existsUnique_principalSl2`: there is exactly one homomorphism `SL₂ → G` that is `y` on the diagonal
  matrices and whose differential maps the elementary matrix `E₀₁` to the sum of the vectors `e i`. This is the
  **principal `SL₂`**.
* `IsPinnedBy.exists_conj_pointsHom_eq_inv`: a point `n` of `G` with `n * y(u) * n⁻¹ = y(u)⁻¹` for all `u`, the image of
  the Weyl element of `SL₂`. It is fixed by every endomorphism of `G` that fixes `y` and the sum of the vectors `e i`.
  For example, the automorphisms of `G` that permute the simple root vectors and fix `y` have this property.

*Proof.* Let `f i` be the vector of weight `-a i` with `⁅e i, f i⁆ = c i`, and let `y = ∑ m i • c i`. Since `e i` and
`f j` commute for `i ≠ j`, the bracket of `∑ e i` and `∑ m i • f i` is `y`. The other relations of an `sl₂`-triple hold
because the pairing of `y` and `a i` is `2`. In characteristic zero an `sl₂`-triple belongs to a homomorphism from
`SL₂`. The homomorphism is unique, because the first two elements of a triple determine the third one, and a
homomorphism from `SL₂` is determined by its differential.

## References

* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple Lie group*,
  Amer. J. Math. 81 (1959), 973–1032.
-/

@[expose] public section

open CategoryTheory Module TauCeti WithConv
open LieAlgebra.SpecialLinear (single singleSubSingle)

universe u

namespace Functoriality

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

namespace IsPinnedBy

variable {S : Type*} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {a : S → ULift.{u} (Fin r) →₀ ℤ}
  {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} {e : S → Dual k (Bialgebra.CotangentSpace k H)}

/-- **The principal `sl₂`-triple.** Let `y = ∑ m j • c j` be an integral combination of the simple coroots that has the
pairing `2` with every simple root. Then the tangent vector of `y` and the sum of the simple root vectors are the first
two elements of an `sl₂`-triple, or they are zero. The second case occurs if there are no simple roots. -/
theorem exists_isSl2TripleOrZero [Fintype S] (h : IsPinnedBy T B a c e) {m : S → ℤ}
    (hm : ∀ i, (∑ j, m j • c j) (a i) = 2) :
    ∃ f, IsSl2TripleOrZero (cocharacterLie T (∑ j, m j • c j)) (∑ i, e i) f := by
  classical
  choose f hf hef using h.exists_lie_eq_cocharacterLie
  refine ⟨∑ j, m j • f j, ?_, ?_, ?_⟩
  · -- the vectors `e i` and `f j` commute for `i ≠ j`
    simp only [sum_lie, lie_sum, lie_zsmul, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ h.lie_rootVector_eq_zero hij (hf i))
      fun hi ↦ absurd (Finset.mem_univ i) hi, hef]
  · rw [lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cocharacterLie_lie T _ (h.rootVector_mem i), hm, ofNat_zsmul]
  · rw [lie_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_zsmul, cocharacterLie_lie T _ (hf i), map_neg, hm, neg_smul, ofNat_zsmul, smul_neg, smul_comm]

omit [CharZero k] [IsAlgClosed k] in
/-- The differential of a cocharacter `y` of the torus maps the standard tangent vector of the multiplicative group to
the tangent vector of `y`. -/
private theorem derivationComp_cocharacter (T : SplitMaximalTorus k H r) (y : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ) :
    derivationComp (B := k) (T.coordinateMap.hom.cocharacter y.toMultiplicative)
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
        Derivation.cotangentDualLieEquiv (cocharacterLie T y) := by
  have h : derivationComp (B := k)
      ((BialgHom.id k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))).cocharacter y.toMultiplicative)
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
        (characterDifferentialEquiv _).symm ((Int.castAddHom k).comp y) := by
    refine characterDifferential_injective (AddMonoidHom.ext fun χ ↦ ?_)
    rw [characterDifferential_characterDifferentialEquiv_symm, characterDifferential_apply,
      algEquivSelf_derivationComp_apply]
    refine (congrArg (fun x ↦ Bialgebra.CounitAlgebra.algEquivSelf k (LaurentPolynomial k) k
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1 x))
        (BialgHom.cocharacter_id_single y.toMultiplicative (Multiplicative.ofAdd χ) (1 : k))).trans ?_
    refine (MultiplicativeGroup.tangentLinearEquiv_symm_apply_T (R := k) (1 : k) _).trans ?_
    simp
  rw [cocharacterLie_apply, cotangentDualLieEquiv_torusLie, derivationCompLieHom_apply, ← h, ← LinearMap.comp_apply,
    ← derivationComp_comp]
  exact congrArg (derivationComp (B := k) · _) (BialgHom.cocharacter_id_comp T.coordinateMap.hom _).symm

omit [CharZero k] [IsAlgClosed k] in
/-- Let `φ` be a homomorphism from `SL₂` that is the cocharacter `y` of the torus on the diagonal matrices. The
differential of `φ` maps the elementary matrices `E₀₁` and `E₁₀` to the last two elements of an `sl₂`-triple that begins
with the tangent vector of `y`, or to zero. -/
private theorem isSl2TripleOrZero_derivationCompLieHom {φ : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2}
    {y : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} (hφ : (SpecialLinear.simpleCorootCocharacter 1 k 0).comp φ.hom =
      T.coordinateMap.hom.cocharacter y.toMultiplicative) :
    IsSl2TripleOrZero (Derivation.cotangentDualLieEquiv (cocharacterLie T y))
      (derivationCompLieHom (B := k) φ.hom
        ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm (single 0 1 zero_ne_one 1)))
      (derivationCompLieHom (B := k) φ.hom
        ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm (single 1 0 one_ne_zero 1))) := by
  have h : derivationCompLieHom (B := k) φ.hom ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
      (singleSubSingle 0 1 1)) = Derivation.cotangentDualLieEquiv (cocharacterLie T y) := by
    rw [derivationCompLieHom_apply, ← derivationComp_cocharacter, ← hφ, derivationComp_comp, LinearMap.comp_apply,
      SpecialLinear.derivationComp_simpleCorootCocharacter, map_smul, LinearEquiv.apply_symm_apply, one_smul]
    rfl
  rw [← h]
  exact (isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).isSl2TripleOrZero.map
    ((derivationCompLieHom (B := k) φ.hom).comp
      (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom)

/-- **The principal `SL₂`.** Let `y` be a cocharacter of the maximal torus that is an integral combination of the simple
coroots and has the pairing `2` with every simple root. There is exactly one homomorphism `SL₂ → G` that is `y` on the
diagonal matrices and whose differential maps the elementary matrix `E₀₁` to the sum of the simple root vectors. It is
given here by the homomorphism `φ` of coordinate rings. -/
theorem existsUnique_principalSl2 [Fintype S] (h : IsPinnedBy T B a c e) {y : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
    {m : S → ℤ} (hm : y = ∑ j, m j • c j) (hy : ∀ i, y (a i) = 2) :
    ∃! φ : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2,
      (SpecialLinear.simpleCorootCocharacter 1 k 0).comp φ.hom =
          T.coordinateMap.hom.cocharacter y.toMultiplicative ∧
        derivationCompLieHom (B := k) φ.hom ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
          (single 0 1 zero_ne_one 1)) = Derivation.cotangentDualLieEquiv (∑ i, e i) := by
  refine existsUnique_of_exists_of_unique ?_ fun φ φ' hφ hφ' ↦ ?_
  · obtain ⟨f, hf⟩ := h.exists_isSl2TripleOrZero (m := m) (by rwa [← hm])
    rw [← hm] at hf
    by_cases h₀ : cocharacterLie T y = 0
    · -- if the triple is zero, then `φ` is the trivial homomorphism
      refine ⟨CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)),
        BialgHom.eq_of_derivationComp_eq ?_, ?_⟩
      · rw [derivationComp_cocharacter, h₀, map_zero, CommHopfAlgCat.hom_ofHom, derivationComp_comp,
          derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_comp, LinearMap.zero_apply]
      · have := HasUniqueDiv.of_isTorsionFree k (Dual k (Bialgebra.CotangentSpace k H))
        rw [hf.e_eq_zero_iff.2 h₀, map_zero, CommHopfAlgCat.hom_ofHom, derivationCompLieHom_apply,
          derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]
    · -- otherwise it is the homomorphism that belongs to the triple
      have t := (Derivation.cotangentDualLieEquiv.isSl2TripleOrZero_apply_iff.2 hf).isSl2Triple
        fun h' ↦ h₀ (Derivation.cotangentDualLieEquiv.injective (h'.trans (map_zero _).symm))
      refine ⟨t.sl2CoordinateMap, BialgHom.eq_of_derivationComp_eq ?_, ?_⟩
      · rw [← t.cocharacter_def, t.derivationComp_cocharacter_unit, derivationComp_cocharacter]
      · rw [derivationCompLieHom_apply, t.derivationComp_sl2CoordinateMap_symm,
          t.isSl2TripleOrZero.toLieHom_single_zero_one k]
  · -- the first two elements of a triple determine the third one, so the differentials of `φ` and `φ'` are equal
    have h₁ := isSl2TripleOrZero_derivationCompLieHom hφ.1
    have h₂ := isSl2TripleOrZero_derivationCompLieHom hφ'.1
    rw [hφ.2] at h₁
    rw [hφ'.2] at h₂
    refine CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2) φ φ' (LieHom.ext fun d ↦ ?_)
    obtain ⟨x, rfl⟩ := (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.surjective d
    refine LieHom.congr_fun (lieHom_ext_slFinTwo (φ := (derivationCompLieHom (B := k) φ.hom).comp
      (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom)
        (ψ := (derivationCompLieHom (B := k) φ'.hom).comp
          (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom) ?_ ?_) x
    · exact hφ.2.trans hφ'.2.symm
    · exact IsSl2TripleOrZero.f_eq_of_isSl2TripleOrZero k h₁ h₂

omit [CharZero k] [IsAlgClosed k] in
/-- The Weyl element of `SL₂` conjugates `diag(u, u⁻¹)` to its inverse. -/
private theorem weylPoint_mul_pointsHom_mul_inv (u : kˣ) : SpecialLinear.weylPoint k *
    Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) u * (SpecialLinear.weylPoint k)⁻¹ =
      Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) u⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  refine (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).injective (Subtype.ext ?_)
  rw [map_mul, map_mul, SpecialLinear.pointsMulEquiv_weylPoint,
    SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero,
    SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.S]

/-- **A point that inverts the principal cocharacter.** Let `y` be the cocharacter of the principal `SL₂`. There is a
point `n` with `n * y(u) * n⁻¹ = y(u)⁻¹` for all `u` that is fixed by every endomorphism of the group that fixes `y` and
the sum of the simple root vectors. The endomorphism is given here by the homomorphism `E` of coordinate rings. The
point `n` is the image of the Weyl element of `SL₂`. -/
theorem exists_conj_pointsHom_eq_inv [Fintype S] (h : IsPinnedBy T B a c e) {y : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
    {m : S → ℤ} (hm : y = ∑ j, m j • c j) (hy : ∀ i, y (a i) = 2) : ∃ n : WithConv (H →ₐ[k] k),
      (∀ u : kˣ, n * Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y.toMultiplicative) u * n⁻¹ =
        Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y.toMultiplicative) u⁻¹) ∧
      ∀ E : H ⟶ H, (T.coordinateMap.hom.cocharacter y.toMultiplicative).comp E.hom =
          T.coordinateMap.hom.cocharacter y.toMultiplicative →
        Derivation.dualCotangentMap E.hom (∑ i, e i) = ∑ i, e i → BialgHom.mapDomain E.hom n = n := by
  obtain ⟨φ, ⟨hφ, hφe⟩, hφu⟩ := h.existsUnique_principalSl2 hm hy
  refine ⟨BialgHom.mapDomain φ.hom (SpecialLinear.weylPoint k), fun u ↦ ?_, fun E hE hEe ↦ ?_⟩
  · have hu (u : kˣ) : Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter y.toMultiplicative) u =
        BialgHom.mapDomain φ.hom (Cocharacter.pointsHom k (SpecialLinear.simpleCorootCocharacter 1 k 0) u) := by
      rw [← hφ, Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp]
      rfl
    rw [hu, hu, ← weylPoint_mul_pointsHom_mul_inv, map_mul, map_mul, map_inv]
  · -- the composite of the principal `SL₂` and `E` has the same properties, so it is the principal `SL₂`
    have hE' : E ≫ φ = φ := by
      refine hφu _ ⟨?_, ?_⟩
      · rw [CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc, hφ, hE]
      · rw [CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.comp_apply, hφe, derivationCompLieHom_apply,
          Derivation.cotangentDualLieEquiv_apply, ← Derivation.cotangentLinearEquiv_dualCotangentMap, hEe]
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← CommHopfAlgCat.hom_comp, hE']

end IsPinnedBy

end Functoriality
