/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import TauCeti.Algebra.Lie.HighestWeight.Verma
public import TauCeti.Algebra.Lie.Weights.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Identity

/-!
# The Weyl dimension formula with a parameter

Let `V` be the irreducible representation with highest weight `λ` of a semisimple Lie algebra, and let `ρ` be half the
sum of the positive roots. The quotient of the products of `1 - X ^ ⟨λ + ρ, α^∨⟩` and of `1 - X ^ ⟨ρ, α^∨⟩` over the
positive roots `α` is a polynomial in `X` with nonnegative integer coefficients, and its value at `X = 1` is the
dimension of `V`. More precisely, the coefficient of `X ^ n` is the sum of the dimensions of the weight spaces of `V`
for the weights that one gets from `λ` by subtracting `n` simple roots. This is
`exists_polynomial_mul_prod_one_sub_X_pow_eq_prod`; the form without a given `V`, for every dominant integral weight
`λ`, is `exists_polynomial_mul_prod_one_sub_X_pow_eq_prod_of_isDominantIntegral`. The paper needs it for Theorem 14.5,
where the quotient is the Hilbert series of a finite-dimensional graded algebra. There the root system is written as the
dual of the one of `V`: the coroots `α^∨` are the roots `β` of the group in question, and `λ` is one of its dominant
coweights.

*Proof.* Let `ht` be the linear function on the weights with the value `1` at every simple root. It is the pairing with
half the sum of the positive coroots. In the character formula of Weyl replace every `e ^ ν` by `q ^ (ht λ - ht ν)`. The
character of `V` becomes the polynomial that is described above. The alternating sum over the Weyl group on the other
side becomes a product (`prod_one_sub_single_coroot'_eq_sum`), because it is an image of the alternating sum in the
denominator identity for the dual root system. TauCeti has the denominator identity over ordered fields. The rational
span of the roots gives it over all fields of characteristic zero (`weylDenominator_eq_weylNumerator_zero_of_charZero`).
-/

@[expose] public section

open AddMonoidAlgebra Finset RootPairing Submodule TauCeti

namespace Functoriality

/-! ### Alternating sums over the Weyl group -/

section RootSystem

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  [Invertible (2 : K)]

/-- **The denominator identity of Weyl** for a reduced crystallographic root system over a field of characteristic zero:
the product of `1 - e ^ (-α)` over the positive roots `α` is the alternating sum of `e ^ (w ρ - ρ)` over the Weyl
group. -/
theorem weylDenominator_eq_weylNumerator_zero_of_charZero [Fintype P.weylGroup] :
    weylDenominator P b = weylNumerator P b 0 := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  let : Module ℚ N := Module.compHom N (algebraMap ℚ K)
  have : IsScalarTower ℚ K M := ⟨fun a x m ↦ by
    change (a • x) • m = algebraMap ℚ K a • (x • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have : IsScalarTower ℚ K N := ⟨fun a x m ↦ by
    change (a • x) • m = algebraMap ℚ K a • (x • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have : P.IsValuedIn ℚ := IsValuedIn.trans P ℚ ℤ
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  -- the root system `Q` on the rational span of the roots has the same Weyl group, with the same signs
  let Q := P.restrictScalars' ℚ
  let c : Q.Base := b.restrictScalars' ℚ
  let e : P.weylGroup ≃* Q.weylGroup := P.weylGroupRestrictScalars'Equiv ℚ
  let : Fintype Q.weylGroup := Fintype.ofEquiv _ e.toEquiv
  have hpos : posRootsFinset Q c = posRootsFinset P b := posRootsFinset_restrictScalars' ℚ b
  have hsign (w : P.weylGroup) : weylSign Q c (e w) = weylSign P b w :=
    DFunLike.congr_fun (eq_weylSign_of_forall_ofIdx P b (f := (weylSign Q c).comp e.toMonoidHom) fun i ↦
      (congrArg (weylSign Q c) (P.weylGroupRestrictScalars'Equiv_ofIdx ℚ i)).trans (weylSign_ofIdx Q c i)) w
  have hsmul (w : P.weylGroup) (x : span ℚ (Set.range P.root)) :
      ((e w • x : span ℚ (Set.range P.root)) : M) = w • (x : M) := by
    rw [Subgroup.smul_def, Subgroup.smul_def, coe_weylGroupRestrictScalars'Equiv, Equiv.restrictScalars'Hom_apply,
      coe_restrictScalars'_smul]
  have hρ : ((weylVector Q c : span ℚ (Set.range P.root)) : M) = weylVector P b := by
    have h2 : ((twoWeylVector Q c : span ℚ (Set.range P.root)) : M) = twoWeylVector P b := by
      rw [twoWeylVector_def, twoWeylVector_def, hpos, Submodule.coe_sum]
      exact sum_congr rfl fun i _ ↦ restrictScalars_coe_root P ℚ i
    refine smul_right_injective M (two_ne_zero (α := K)) ?_
    change (2 : K) • _ = (2 : K) • _
    rw [two_smul_weylVector, ← h2, ← two_smul_weylVector Q c, two_smul, two_smul]
    rfl
  -- the identity for `Q`, mapped to the group algebra of `M`
  let g : span ℚ (Set.range P.root) →+ M := (Submodule.subtype _).toAddMonoidHom
  have hg (x : span ℚ (Set.range P.root)) : g x = x := rfl
  have h := congrArg (mapDomainRingHom ℤ g) (TauCeti.weylDenominator_eq_weylNumerator_zero Q c)
  rw [weylDenominator_def, map_prod, weylNumerator_def, map_sum, hpos] at h
  simp only [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, hg, dotAction_def, zero_add] at h
  rw [weylDenominator_def, weylNumerator_def]
  refine Eq.trans (prod_congr rfl fun i _ ↦ ?_) (h.trans (Fintype.sum_equiv e.toEquiv _ _ fun w ↦ ?_).symm)
  · rw [Submodule.coe_neg, restrictScalars_coe_root]
  · rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hsign, Submodule.coe_sub, hsmul, hρ, dotAction_def, zero_add]

/-- The height of a weight, the linear function with the value `1` at every simple root, is the pairing with half the
sum of the positive coroots. -/
theorem heightLinearMap_eq_toLinearMap_weylVector_flip (x : M) :
    heightLinearMap P b x = P.toLinearMap x (weylVector P.flip b.flip) := by
  have := P.flip_isReduced
  have h : heightLinearMap P b = P.toLinearMap.flip (weylVector P.flip b.flip) := by
    refine b.toWeightBasis.ext fun i ↦ ?_
    rw [Base.toWeightBasis_apply, heightLinearMap_simpleRoot]
    exact (coroot'_weylVector P.flip b.flip (i := i) i.2).symm
  exact LinearMap.congr_fun h x

/-- **An alternating sum over the Weyl group that is a product.** For every weight `x` the product of `1 - q ^ ⟨x, α^∨⟩`
over the positive roots `α` is the alternating sum of `q ^ (ht x - ht (w x))` over the Weyl group, where `ht` is the
height function. The exponents of `q` are elements of the field `K`, and `q ^ a` is `single a 1`. -/
theorem prod_one_sub_single_coroot'_eq_sum [Fintype P.weylGroup] (x : M) :
    ∏ i ∈ posRootsFinset P b, (1 - single (P.coroot' i x) (1 : ℤ)) =
      ∑ w : P.weylGroup, single (heightLinearMap P b x - heightLinearMap P b (w • x)) (weylSign P b w : ℤ) := by
  have : P.flip.IsReduced := P.flip_isReduced
  -- the dual root system has the same Weyl group, with the same signs
  let e : P.weylGroup ≃* P.flip.weylGroup := P.weylGroupFlipEquiv
  let : Fintype P.flip.weylGroup := Fintype.ofEquiv _ e.toEquiv
  have hsign (w : P.weylGroup) : weylSign P.flip b.flip (e w) = weylSign P b w :=
    DFunLike.congr_fun (eq_weylSign_of_forall_ofIdx P b (f := (weylSign P.flip b.flip).comp e.toMonoidHom) fun i ↦
      (congrArg (weylSign P.flip b.flip) (Subtype.ext ((P.coe_weylGroupFlipEquiv_apply _).trans
        (Equiv.autFlip_reflection i)) : e (weylGroup.ofIdx P i) = weylGroup.ofIdx P.flip i)).trans
          (weylSign_ofIdx P.flip b.flip i)) w
  have hpos : posRootsFinset P.flip b.flip = posRootsFinset P b := by
    ext i
    simp [mem_posRootsFinset]
  -- its denominator identity, mapped by `e ^ y ↦ q ^ (- ⟨x, y⟩)`
  have h := congrArg (mapDomainRingHom ℤ (-(P.toLinearMap x).toAddMonoidHom))
    (weylDenominator_eq_weylNumerator_zero_of_charZero P.flip b.flip)
  rw [weylDenominator_def, map_prod, weylNumerator_def, map_sum, hpos] at h
  simp only [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, dotAction_def, zero_add, map_neg,
    neg_apply, LinearMap.toAddMonoidHom_coe, neg_neg] at h
  refine h.trans (Fintype.sum_equiv ((_root_.Equiv.inv _).trans e.toEquiv) _ _ fun w ↦ ?_).symm
  have h₁ := P.toLinearMap_smul_weylGroupFlipEquiv_smul w⁻¹ (w • x) (weylVector P.flip b.flip)
  have h₂ : weylSign P b w⁻¹ = weylSign P b w := by rw [map_inv, Int.units_inv_eq_self]
  rw [inv_smul_smul] at h₁
  rw [Equiv.trans_apply, Equiv.inv_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hsign, h₂,
    heightLinearMap_eq_toLinearMap_weylVector_flip, heightLinearMap_eq_toLinearMap_weylVector_flip, ← h₁,
    neg_sub_neg]

/-- The numerator of the character formula for the weight `x` becomes a product under `e ^ ν ↦ q ^ (ht x - ht ν)`. -/
private theorem single_mul_mapDomainRingHom_weylNumerator [Fintype P.weylGroup] (x : M) :
    single (heightLinearMap P b x) 1 *
        mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom) (weylNumerator P b x) =
      ∏ i ∈ posRootsFinset P b, (1 - single (P.coroot' i (x + weylVector P b)) (1 : ℤ)) := by
  rw [prod_one_sub_single_coroot'_eq_sum, weylNumerator_def, map_sum, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single, one_mul, dotAction_def, neg_apply,
    LinearMap.toAddMonoidHom_coe, map_sub, map_add]
  congr 1
  ring

/-- **The character formula of Weyl along the height.** Let `f` be an element of the group algebra of the weights that
satisfies the character formula for the weight `lam`: its product with the denominator is the numerator for `lam`. Let
`F` be the image of `f` under `e ^ ν ↦ q ^ (ht lam - ht ν)`, where `ht` is the height function. Then the product of `F`
with the product of `1 - q ^ ⟨ρ, α^∨⟩` over the positive roots `α` is the product of `1 - q ^ ⟨lam + ρ, α^∨⟩` over the
positive roots. The exponents of `q` are elements of the field `K`, and `q ^ a` is `single a 1`. -/
theorem single_mul_mapDomainRingHom_mul_prod_eq_prod [Fintype P.weylGroup] {lam : M} {f : AddMonoidAlgebra ℤ M}
    (hf : f * weylDenominator P b = weylNumerator P b lam) :
    single (heightLinearMap P b lam) 1 * mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom) f *
        ∏ i ∈ posRootsFinset P b, (1 - single (P.coroot' i (weylVector P b)) (1 : ℤ)) =
      ∏ i ∈ posRootsFinset P b, (1 - single (P.coroot' i (lam + weylVector P b)) (1 : ℤ)) := by
  have h₀ := single_mul_mapDomainRingHom_weylNumerator P b 0
  rw [map_zero, ← one_def, one_mul, zero_add, ← weylDenominator_eq_weylNumerator_zero_of_charZero] at h₀
  rw [← single_mul_mapDomainRingHom_weylNumerator, ← hf, map_mul, ← h₀, mul_assoc]

end RootSystem

/-! ### Highest weight modules -/

section Lie

open LieAlgebra LieModule Module Polynomial

variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [AddCommGroup V] [Module K V]
  [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {b : (IsKilling.rootSystem H).Base}
  {lam : Dual K H} {v : V} [Invertible (2 : K)]

open scoped Classical in
/-- **The Weyl dimension formula with a parameter.** Let `V` be a finite-dimensional representation of a semisimple Lie
algebra that is generated by a highest weight vector of weight `lam`, and let `ρ` be half the sum of the positive roots.
Then there is a polynomial `p` with natural numbers as coefficients such that `p` times the product of
`1 - X ^ ⟨ρ, α^∨⟩` over the positive roots `α` is the product of `1 - X ^ ⟨lam + ρ, α^∨⟩` over the positive roots. Its
value at `1` is the dimension of `V`, and the coefficient of `X ^ n` is the sum of the dimensions of the weight spaces
for the weights `χ` such that `lam - χ` has height `n`. The function `Int.toNat` in the exponents changes nothing,
because these integers are positive for all positive roots. Used for Theorem 14.5. -/
theorem exists_polynomial_mul_prod_one_sub_X_pow_eq_prod (hv : IsHighestWeightVector b lam v)
    (hgen : LieSubmodule.lieSpan K L {v} = ⊤) :
    ∃ p : ℕ[X], p.map (Nat.castRingHom ℤ) * ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
          (1 - X ^ (coweightPairing (weylVector (IsKilling.rootSystem H) b) i).toNat) =
        ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
          (1 - X ^ (coweightPairing (lam + weylVector (IsKilling.rootSystem H) b) i).toNat) ∧
      p.eval 1 = finrank K V ∧
      ∀ n, p.coeff n = ∑ χ : Weight K H V with
        heightLinearMap (IsKilling.rootSystem H) b (lam - χ.toLinear) = n, finrank K (genWeightSpace V χ) := by
  -- the character formula fixes the instance `invertibleTwo`
  obtain rfl : ‹Invertible (2 : K)› = invertibleTwo := Subsingleton.elim _ _
  have := RootPairing.finite_weylGroup (IsKilling.rootSystem H)
  let := Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
  let P := IsKilling.rootSystem H
  have hlam : IsDominantIntegral b lam := hv.isDominantIntegral
  have hρ : IsDominantIntegral b (weylVector P b) := isDominantIntegral_weylVector
  -- for every weight `χ` of `V` the height of `lam - χ` is a natural number `h χ`
  have hht (χ : Weight K H V) : ∃ n : ℕ, heightLinearMap P b (lam - χ.toLinear) = n :=
    exists_natCast_eq_heightLinearMap_of_mem_posRootCone P b
      (sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen
        χ.genWeightSpace_ne_bot)
  choose h hh using hht
  let p : ℕ[X] := ∑ χ : Weight K H V, C (finrank K (genWeightSpace V χ)) * X ^ h χ
  -- the polynomials embed into the group algebra of `K`
  let ψ : ℤ[X] →+* AddMonoidAlgebra ℤ K := mapDomainRingHom ℤ (Nat.castAddMonoidHom K)
  have hψinj : Function.Injective ψ := mapDomain_injective (Nat.cast_injective (R := K))
  have hψ (n : ℕ) : ψ (X ^ n) = single (n : K) 1 := by
    rw [map_pow, Polynomial.X_eq_single]
    simp [ψ, single_pow]
  have hp : ψ (p.map (Nat.castRingHom ℤ)) = single (heightLinearMap P b lam) 1 *
      mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom) (formalCharacter K H V) := by
    rw [formalCharacter_eq_sum_single, map_sum, mul_sum, Polynomial.map_sum, map_sum]
    refine sum_congr rfl fun χ _ ↦ ?_
    have h₁ : (C (finrank K (genWeightSpace V χ)) * X ^ h χ : ℕ[X]).map (Nat.castRingHom ℤ) =
        finrank K (genWeightSpace V χ) • X ^ h χ := by simp
    rw [h₁, map_nsmul, hψ, ← hh χ, mapDomainRingHom_apply, mapDomain_single, single_mul_single, one_mul,
      neg_apply, LinearMap.toAddMonoidHom_coe, map_sub, smul_single, nsmul_one, sub_eq_add_neg]
  have hprod (μ : Dual K H) (hμ : IsIntegralWeight μ) (hμ' : ∀ i ∈ posRoots P b, 0 ≤ coweightPairing μ i) :
      ψ (∏ i ∈ posRootsFinset P b, (1 - X ^ (coweightPairing μ i).toNat)) =
        ∏ i ∈ posRootsFinset P b, (1 - single (P.coroot' i μ) 1) := by
    rw [map_prod]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [map_sub, map_one, hψ, rootSystem_coroot'_apply, ← intCast_coweightPairing hμ, ← Int.cast_natCast,
      Int.toNat_of_nonneg (hμ' i ((mem_posRootsFinset P b i).1 hi))]
  refine ⟨p, hψinj ?_, ?_, fun n ↦ ?_⟩
  · rw [map_mul, hprod _ hρ.isIntegralWeight fun i hi ↦ hρ.coweightPairing_nonneg_of_mem_posRoots hi,
      hprod _ (hlam.isIntegralWeight.add hρ.isIntegralWeight) fun i hi ↦ ?_, hp]
    · exact single_mul_mapDomainRingHom_mul_prod_eq_prod P b
        (formalCharacter_mul_weylDenominator_eq_weylNumerator hv hgen)
    · rw [coweightPairing_add hlam.isIntegralWeight hρ.isIntegralWeight]
      exact add_nonneg (hlam.coweightPairing_nonneg_of_mem_posRoots hi) (hρ.coweightPairing_nonneg_of_mem_posRoots hi)
  · rw [finrank_eq_sum_finrank_of_isInternal (isInternal_genWeightSpace K H V)]
    simp [p, eval_finsetSum]
  · simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, sum_filter]
    refine sum_congr rfl fun χ _ ↦ if_congr ?_ rfl rfl
    have h₁ : heightLinearMap P b (lam - χ.toLinear) = n ↔ n = h χ := by rw [hh χ, Nat.cast_inj, eq_comm]
    exact h₁.symm

/-- **The Weyl dimension formula with a parameter for every dominant weight.** Let `lam` be a dominant integral weight
of a semisimple Lie algebra, and let `ρ` be half the sum of the positive roots. Then the product of
`1 - X ^ ⟨lam + ρ, α^∨⟩` over the positive roots `α` is the product of `1 - X ^ ⟨ρ, α^∨⟩` over the positive roots times
a polynomial with natural numbers as coefficients, and the value of this polynomial at `1` is the dimension of the
irreducible representation with highest weight `lam`. The function `Int.toNat` in the exponents changes nothing, because
these integers are positive for all positive roots. Used for Theorem 14.5. -/
theorem exists_polynomial_mul_prod_one_sub_X_pow_eq_prod_of_isDominantIntegral (hlam : IsDominantIntegral b lam) :
    ∃ p : ℕ[X], p.map (Nat.castRingHom ℤ) * ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
          (1 - X ^ (coweightPairing (weylVector (IsKilling.rootSystem H) b) i).toNat) =
        ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
          (1 - X ^ (coweightPairing (lam + weylVector (IsKilling.rootSystem H) b) i).toNat) ∧
      p.eval 1 = finrank K (irreducibleQuotient b lam) := by
  have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
  obtain ⟨p, hp, hp1, -⟩ := exists_polynomial_mul_prod_one_sub_X_pow_eq_prod
    (isHighestWeightVector_irreducibleQuotientGenerator b lam) (lieSpan_irreducibleQuotientGenerator_eq_top b lam)
  exact ⟨p, hp, hp1⟩

/-- **The value at one determines the dimension.** In the situation of
`exists_polynomial_mul_prod_one_sub_X_pow_eq_prod`, let `h` be any polynomial with integer coefficients that satisfies
the same equation, for example a Hilbert series that is known to be the quotient of the two products. Then the value of
`h` at `1` is the dimension of `V`. Used for Theorem 14.5. -/
theorem eval_one_eq_finrank_of_mul_prod_one_sub_X_pow_eq_prod (hv : IsHighestWeightVector b lam v)
    (hgen : LieSubmodule.lieSpan K L {v} = ⊤) {h : ℤ[X]}
    (hh : h * ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
        (1 - X ^ (coweightPairing (weylVector (IsKilling.rootSystem H) b) i).toNat) =
      ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
        (1 - X ^ (coweightPairing (lam + weylVector (IsKilling.rootSystem H) b) i).toNat)) :
    h.eval 1 = finrank K V := by
  obtain ⟨p, hp, hp1, -⟩ := exists_polynomial_mul_prod_one_sub_X_pow_eq_prod hv hgen
  have hne : ∏ i ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (1 - X ^ (coweightPairing (weylVector (IsKilling.rootSystem H) b) i).toNat : ℤ[X]) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i hi h0 ↦ ?_
    have hi := isDominantIntegral_weylVector.coweightPairing_nonneg_of_mem_posRoots ((mem_posRootsFinset _ b i).1 hi)
    have h1 : (coweightPairing (weylVector (IsKilling.rootSystem H) b) i).toNat ≠ 0 := by
      have := coweightPairing_weylVector_ne_zero (b := b) i
      omega
    have h2 := congrArg (eval 0) h0
    simp [h1] at h2
  rw [← mul_right_cancel₀ hne (hp.trans hh.symm), ← hp1]
  simp [eval_map, eval₂_at_one]

end Lie

end Functoriality
