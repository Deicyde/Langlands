/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootGroups.Basic
import Functoriality.Group.RootGroups.Cocharacter
import Functoriality.Group.RootGroups.WeightGenerators
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Commuting homomorphisms from the additive group

Let `G` be an affine group of finite type over a field, and let `x`, `y : 𝔾ₐ → G` be homomorphisms that a diagonalizable
group `D(X) → G` normalizes through characters `α` and `β`. Suppose that `α` and `β` are both positive on some
cocharacter `ψ`. If no `αⁱβʲ` with `i, j ≥ 1` is a weight of `D(X)` on the Lie algebra of `G`, then `x(a)` and `y(b)`
commute (`BialgHom.HasConjugationWeight.commute_mapDomain`).

For the proof consider the commutator of `x(a)` and `y(b)`. It is a morphism `𝔾ₐ × 𝔾ₐ → U(ψ)`, because `x` and `y` have
values in `U(ψ)` (`BialgHom.HasConjugationWeight.mapDomain_mem_unipotent`). The coordinate ring of `U(ψ)` is generated
by functions `f` of some weight `γ`, where `γ` is a weight of the Lie algebra
(`exists_finset_weightVectors_adjoin_eq_top`). The value of `f` at the commutator is a polynomial in `a` and `b` that
vanishes for `a = 0` and for `b = 0`, and all its monomials `aⁱbʲ` satisfy `αⁱβʲ = γ`. So it is zero.

In particular the root groups of a simple root `α` and of `-β`, for another simple root `β`, commute
(`TauCeti.SplitMaximalTorus.RootGroups.commute_rootPoints_reflectionPerm`). This is the only case of the commutator
formula of Chevalley that is needed for the isomorphism theorem of split reductive groups.

## References

* R. Steinberg, *The isomorphism and isogeny theorems for reductive algebraic groups*, J. Algebra 216 (1999), 366–383.
-/

public section

open TauCeti TauCeti.AdditiveGroup TauCeti.DiagonalizableGroup WithConv
open scoped commutatorElement TensorProduct

universe u

namespace Functoriality

/-! ### The commutator of `x(a)` and `y(b)` -/

/-- The commutator of `x(a)` and `y(b)`. -/
private noncomputable def commutatorPoint {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A]
    [Algebra R A] (x y : H →ₐc[R] SymmetricAlgebra R R) (a b : A) : WithConv (H →ₐ[R] A) :=
  ⁅x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)), y.mapDomain (gaPointsMulEquiv.symm (.ofAdd b))⁆

section commutatorPoint

variable {R H X A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommRing A] [Algebra R A]
  {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α β : X}

/-- The commutator is natural in the ring of values. -/
private theorem mapValue_commutatorPoint {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (a b : A) :
    AlgHom.mapValue φ (commutatorPoint x y a b) = commutatorPoint x y (φ a) (φ b) := by
  simp only [commutatorPoint, map_commutatorElement, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm]

/-- The commutator of `x(a)` and `y(b)` is the value of the universal commutator at `(a, b)`. -/
private theorem mapValue_aeval_commutatorPoint (a b : A) :
    AlgHom.mapValue (MvPolynomial.aeval ![a, b]) (commutatorPoint x y (.X 0 : MvPolynomial (Fin 2) R) (.X 1)) =
      commutatorPoint x y a b := by
  rw [mapValue_commutatorPoint, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

/-- The commutator is trivial for `a = 0`. -/
private theorem commutatorPoint_zero_left (b : A) : commutatorPoint x y 0 b = 1 := by
  rw [commutatorPoint, ofAdd_zero, map_one, map_one, commutatorElement_one_left]

/-- The commutator is trivial for `b = 0`. -/
private theorem commutatorPoint_zero_right (a : A) : commutatorPoint x y a 0 = 1 := by
  rw [commutatorPoint, ofAdd_zero, map_one, map_one, commutatorElement_one_right]

/-- Conjugation by a point `t` of `D(X)` replaces `a` and `b` by `α(t) a` and `β(t) b`. -/
private theorem conj_commutatorPoint (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) (a b : A) :
    π.mapDomain t * commutatorPoint x y a b * (π.mapDomain t)⁻¹ =
      commutatorPoint x y (t.ofConv (.single α 1) * a) (t.ofConv (.single β 1) * b) := by
  rw [commutatorPoint, commutatorPoint, conjugate_commutatorElement, hx.mapDomain_mul_mapDomain,
    hy.mapDomain_mul_mapDomain, mul_inv_cancel_right, mul_inv_cancel_right]

/-- The commutator lies in `U(ψ)` if `α` and `β` are positive on `ψ`. -/
private theorem commutatorPoint_mem_unipotent (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    {ψ : X →* Multiplicative ℤ} (hα : 0 < pairing α ψ) (hβ : 0 < pairing β ψ) (a b : A) :
    commutatorPoint x y a b ∈ Cocharacter.unipotent A (π.cocharacter ψ) := by
  have ha := hx.mapDomain_mem_unipotent hα a
  have hb := hy.mapDomain_mem_unipotent hβ b
  rw [commutatorPoint, commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

end commutatorPoint

open MvPolynomial in
/-- The value of a polynomial `p` at `(e₀ α a, e₁ β b)`, for characters `α`, `β` and constants `e₀`, `e₁`: the
coefficient of `αⁱβʲ aⁱbʲ` is `e₀ⁱ e₁ʲ` times that of `aⁱbʲ` in `p`. -/
private theorem coeff_aeval_single {k X : Type*} [Field k] [CommGroup X] (α β : X) (e₀ e₁ : k)
    (p : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ) :
    ((aeval ![MonoidAlgebra.single α (C e₀ * .X 0 : MvPolynomial (Fin 2) k),
      MonoidAlgebra.single β (C e₁ * .X 1)] p).coeff (α ^ m 0 * β ^ m 1)).coeff m =
        p.coeff m * (e₀ ^ m 0 * e₁ ^ m 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, add_apply, hp, hq, add_mul]
  | monomial d c =>
    have h : C c * ((C e₀ * .X 0) ^ d 0 * (C e₁ * .X 1) ^ d 1) = monomial d (c * (e₀ ^ d 0 * e₁ ^ d 1)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two, map_mul, map_mul, map_pow,
        map_pow]
      ring
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single]
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MvPolynomial.algebraMap_eq, MonoidAlgebra.single_mul_single,
      one_mul, h, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    obtain rfl | hdm := eq_or_ne d m
    · simp
    · split_ifs <;> simp [coeff_monomial, hdm.symm]

open MvPolynomial in
/-- Let `f` be a function of weight `γ` on the group with `f(1) = 0`, and suppose that `αⁱβʲ ≠ γ` for `i, j ≥ 1`. Then
`f` is zero at the commutator of `x(a)` and `y(b)`, for the variables `a` and `b`. -/
private theorem commutatorPoint_ofConv_eq_zero {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {x y : H →ₐc[k] SymmetricAlgebra k k} {α β γ : X}
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β) {f : H}
    (hf : BialgHom.conjugationCoactAlgHom π f = f ⊗ₜ[k] MonoidAlgebra.single γ 1)
    (hf₀ : Coalgebra.counit (R := k) f = 0) (h : ∀ i j : ℕ, 0 < i → 0 < j → α ^ i * β ^ j ≠ γ) :
    (commutatorPoint x y (.X 0 : MvPolynomial (Fin 2) k) (.X 1)).ofConv f = 0 := by
  -- the value of `f` at the commutator is a polynomial `p(a, b)`
  set p := (commutatorPoint x y (.X 0 : MvPolynomial (Fin 2) k) (.X 1)).ofConv f with hp
  have hv (u v : MonoidAlgebra (MvPolynomial (Fin 2) k) X) :
      aeval ![u, v] p = (commutatorPoint x y u v).ofConv f := by
    rw [← mapValue_aeval_commutatorPoint, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  have hone : (1 : WithConv (H →ₐ[k] MonoidAlgebra (MvPolynomial (Fin 2) k) X)).ofConv f = 0 := by
    rw [AlgHom.convOne_apply, hf₀, map_zero]
  -- it vanishes for `a = 0` and for `b = 0`
  have h₀ (v : MonoidAlgebra (MvPolynomial (Fin 2) k) X) : aeval ![0, v] p = 0 := by
    rw [hv, commutatorPoint_zero_left, hone]
  have h₁ (u : MonoidAlgebra (MvPolynomial (Fin 2) k) X) : aeval ![u, 0] p = 0 := by
    rw [hv, commutatorPoint_zero_right, hone]
  -- conjugation by the universal point of `D(X)` shows that `p(α a, β b) = γ p(a, b)`
  have hγ : aeval ![MonoidAlgebra.single α (.X 0 : MvPolynomial (Fin 2) k), MonoidAlgebra.single β (.X 1)] p =
      MonoidAlgebra.single γ p := by
    let t : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra (MvPolynomial (Fin 2) k) X) :=
      toConv (MonoidAlgebra.mapAlgHom X (Algebra.ofId k (MvPolynomial (Fin 2) k)))
    let φ : MvPolynomial (Fin 2) k →ₐ[k] MonoidAlgebra (MvPolynomial (Fin 2) k) X := IsScalarTower.toAlgHom k _ _
    have ht (χ : X) : t.ofConv (.single χ 1) = .single χ 1 := by simp [t]
    have hφ (q) : φ q = .single 1 q := by simp [φ]
    have h₂ := BialgHom.conj_mapDomain_ofConv_apply hf t (commutatorPoint x y (φ (.X 0)) (φ (.X 1)))
    rw [conj_commutatorPoint hx hy, ← mapValue_commutatorPoint, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply, ← hp] at h₂
    simp only [ht, hφ, MonoidAlgebra.single_mul_single, one_mul, mul_one] at h₂
    rw [hv, h₂]
  -- so there is no monomial `aⁱbʲ` in `p` with `i = 0`, with `j = 0`, or with `i, j ≥ 1`
  ext m
  have key (e₀ e₁ : k) := coeff_aeval_single α β e₀ e₁ p m
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  obtain hm₀ | hm₀ := Nat.eq_zero_or_pos (m 0)
  · simpa [hm₀, h₀] using (key 0 1).symm
  obtain hm₁ | hm₁ := Nat.eq_zero_or_pos (m 1)
  · simpa [hm₁, h₁] using (key 1 0).symm
  simpa [hγ, MonoidAlgebra.coeff_single, Finsupp.single_apply, (h _ _ hm₀ hm₁).symm] using (key 1 1).symm

/-- **Homomorphisms `x`, `y` from the additive group commute**, if a diagonalizable group normalizes them through
characters `α`, `β` that are positive on a common cocharacter `ψ`, and if no `αⁱβʲ` with `i, j ≥ 1` is a weight of the
Lie algebra. -/
theorem _root_.BialgHom.HasConjugationWeight.commute_mapDomain {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {x y : H →ₐc[k] SymmetricAlgebra k k}
    {α β : X} (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β) {ψ : X →* Multiplicative ℤ}
    (hα : 0 < pairing α ψ) (hβ : 0 < pairing β ψ)
    (h : ∀ i j : ℕ, 0 < i → 0 < j → α ^ i * β ^ j ∉ Derivation.nontrivialAdjointWeights π)
    {A : Type*} [CommRing A] [Algebra k A] (a b : A) :
    Commute (x.mapDomain (gaPointsMulEquiv.symm (.ofAdd a))) (y.mapDomain (gaPointsMulEquiv.symm (.ofAdd b))) := by
  -- it is enough that the universal commutator is trivial
  suffices hc : commutatorPoint x y (.X 0 : MvPolynomial (Fin 2) k) (.X 1) = 1 by
    have hab := mapValue_aeval_commutatorPoint (x := x) (y := y) a b
    rw [hc, map_one] at hab
    exact commutatorElement_eq_one_iff_commute.mp hab.symm
  -- it lies in `U(ψ)`, as the identity does, so both are given by homomorphisms from the coordinate ring of `U(ψ)`
  have hU {g : WithConv (H →ₐ[k] MvPolynomial (Fin 2) k)} (hg : g ∈ Cocharacter.unipotent _ (π.cocharacter ψ)) :
      ∀ f ∈ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal, g.ofConv f = 0 := by
    rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg
    exact hg
  have hc := hU (commutatorPoint_mem_unipotent hx hy hα hβ (.X 0) (.X 1))
  have h₁ := hU (one_mem _)
  -- the weight vectors that generate this ring vanish at both points
  have key : Ideal.Quotient.liftₐ _ _ hc = Ideal.Quotient.liftₐ _ _ h₁ := by
    obtain ⟨s, hs, hsU⟩ := exists_finset_weightVectors_adjoin_eq_top π ψ
    refine AlgHom.ext_of_adjoin_eq_top hsU ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hf₀, γ, hγ, -, hfγ⟩ := hs f hf
    have hcf := commutatorPoint_ofConv_eq_zero hx hy hfγ hf₀ fun i j hi hj hij ↦ h i j hi hj (hij ▸ hγ)
    have hf₁ : (1 : WithConv (H →ₐ[k] MvPolynomial (Fin 2) k)).ofConv f = 0 := by
      rw [AlgHom.convOne_apply, hf₀, map_zero]
    exact hcf.trans hf₁.symm
  exact WithConv.ext (AlgHom.ext fun f ↦ AlgHom.congr_fun key (Ideal.Quotient.mk _ f))

/-! ### Root groups of simple roots -/

/-- For different simple roots `α` and `β` and `m, n ≥ 1`, the character `m α - n β` is not a root. -/
private theorem nsmul_root_sub_nsmul_root_notMem_range {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) {i j : ι} (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : m • P.root i - n • P.root j ∉ Set.range P.root := by
  classical
  let f : ι → ℤ := Pi.single i (m : ℤ) - Pi.single j (n : ℤ)
  have hfi : f i = m := by simp [f, hij]
  have hfj : f j = -n := by simp [f, hij.symm]
  have hf₀ : f.support ⊆ b.support := fun l hl ↦ by
    by_contra h
    have hli : l ≠ i := fun e ↦ h (e ▸ hi)
    have hlj : l ≠ j := fun e ↦ h (e ▸ hj)
    exact hl (by simp [f, hli, hlj])
  have hf : ∑ l ∈ b.support, f l • P.root l = m • P.root i - n • P.root j := by
    simp [f, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, hi, hj]
  -- the coefficients of a root all have the same sign
  intro h
  rcases b.pos_or_neg_of_sum_smul_root_mem f (hf ▸ h) hf₀ with h | h
  · have : 0 ≤ f j := h.le j
    lia
  · have : f i ≤ 0 := h.le i
    lia

/-- **The root groups of a simple root `α` and of `-β`, for another simple root `β`, commute**, because `i α - j β` is
not a root for `i, j ≥ 1`. -/
theorem _root_.TauCeti.SplitMaximalTorus.RootGroups.commute_rootPoints_reflectionPerm {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} {T : SplitMaximalTorus k H r} {ι Y : Type*} [Finite ι]
    [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) (b : P.Base) {i j : ι}
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j) {A : Type*} [CommRing A] [Algebra k A] (u v : A) :
    Commute (D.rootPoints i (.ofAdd u)) (D.rootPoints (P.reflectionPerm j j) (.ofAdd v)) := by
  -- the cocharacter `α^∨ - β^∨` is positive on `α` and on `-β`, because `⟨α, β^∨⟩ ≤ 0` and `⟨β, α^∨⟩ ≤ 0`
  have h₁ : P.pairing i j ≤ 0 := (P.algebraMap_pairingIn ℤ i j).ge.trans (b.pairingIn_le_zero_of_ne hij hi hj)
  have h₂ : P.pairing j i ≤ 0 := (P.algebraMap_pairingIn ℤ j i).ge.trans (b.pairingIn_le_zero_of_ne hij.symm hj hi)
  rw [D.rootPoints_ofAdd, D.rootPoints_ofAdd]
  refine (D.hasConjugationWeight i).commute_mapDomain (D.hasConjugationWeight (P.reflectionPerm j j))
    (ψ := P.toLinearMap.coweightCocharacter (P.coroot i - P.coroot j)) ?_ ?_ (fun m n hm hn h ↦ ?_) u v
  · refine lt_of_lt_of_eq ?_ (P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i)) _).symm
    rw [toAdd_ofAdd, map_sub, P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same]
    lia
  · refine lt_of_lt_of_eq ?_
      (P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root (P.reflectionPerm j j))) _).symm
    rw [toAdd_ofAdd, RootPairing.root_reflectionPerm_self, map_neg, LinearMap.neg_apply, map_sub,
      P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same]
    lia
  · rw [← D.range_ofAdd_root, RootPairing.root_reflectionPerm_self] at h
    obtain ⟨l, hl⟩ := h
    have hl' : P.root l = m • P.root i + n • -P.root j := congrArg Multiplicative.toAdd hl
    exact nsmul_root_sub_nsmul_root_notMem_range b hi hj hij hm hn ⟨l, by rw [hl', smul_neg, sub_eq_add_neg]⟩

end Functoriality
