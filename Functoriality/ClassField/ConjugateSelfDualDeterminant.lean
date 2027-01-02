/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.GeometricCharacter
public import Functoriality.Lemmas.UnitaryParameters
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.FieldTheory.Finite.Galois.ZHat

/-!
# Determinants of conjugate self-dual Galois representations

Let `F/k` be a global function field and let `ℓ` be invertible in `k`. A continuous
`ℚ̄_ℓ`-representation of the Galois group of a quadratic extension whose conjugate is its
contragredient has finite-order determinant. We prove this for any open normal subgroup of
the absolute Galois group, assuming conjugate self-duality for one element of the larger group.

The arithmetic input is finiteness of characters on the degree-zero subgroup of the Weil group.
It transfers to the geometric subgroup of the absolute Galois group because every automorphism
acting trivially on the algebraic closure of the constants lifts with degree zero. The commutator
`x s x⁻¹ s⁻¹` is geometric, and anti-invariance makes its image the square of the character at
`x`. Thus all character values have a common finite exponent. No finiteness of the image of the
representation itself is asserted.

The final corollary attaches the finite-order determinants to the existing elliptic unitary
parameter decomposition. It uses semisimplicity of the restriction as in v2 Lemma 7.2(1); it
does not prove that earlier lemma. This proves the determinant step used in Jihao Liu, preprint
2612.0205 v2, Proposition 7.4(1), pages 66–67, and also needed in v1 Theorem 6.14, pages 154–155.
-/

@[expose] public section

open Matrix SemidirectProduct TauCeti

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {ℓ : ℕ} [Fact ℓ.Prime]

variable (k F) in
/-- A continuous `ℓ`-adic character of an open finite-index subgroup of the absolute Galois
group has finite image on the subgroup acting trivially on the algebraic closure of the
constants. This is the Galois-group form of the corresponding Weil-group theorem. -/
theorem finiteGeometricCharacters_absoluteGaloisGroup (hℓ : (ℓ : k) ≠ 0) :
    FiniteGeometricCharacters (PadicAlgCl ℓ) (constantAction k F).ker := by
  let f : WeilGroup k F →ₜ* Field.absoluteGaloisGroup F :=
    ⟨WeilGroup.toGalois k F, WeilGroup.continuous_toGalois k F⟩
  refine (finiteGeometricCharacters_weilGroup k F hℓ).of_le_map f ?_
  intro g hg
  refine ⟨⟨(g, .ofAdd 0), ?_⟩, ?_, rfl⟩
  · change constantAction k F g = constantFrobenius k F ^ (0 : ℤ)
    simpa only [zpow_zero] using (show constantAction k F g = 1 from hg)
  · rfl

/-- The restriction of a conjugate automorphism to the algebraic closure of the constants is
unchanged: the absolute Galois group of the finite constant field is abelian. -/
private theorem constantAction_conjugate (s x : Field.absoluteGaloisGroup F) :
    constantAction k F (s * x * s⁻¹) = constantAction k F x := by
  have : Finite k := IsGlobalFunctionField.finite F
  let : Fintype k := Fintype.ofFinite k
  have : IsAlgClosed (algebraicClosure k (AlgebraicClosure F)) := IsAlgClosure.isAlgClosed k
  let e := TauCeti.FiniteField.galoisGroupEquivZHat k (algebraicClosure k (AlgebraicClosure F))
  apply e.injective
  simp only [map_mul, map_inv]
  rw [mul_comm' (e (constantAction k F s)) (e (constantAction k F x)), mul_assoc,
    mul_inv_cancel, mul_one]

variable {H : Subgroup (Field.absoluteGaloisGroup F)} [H.Normal] {s : Field.absoluteGaloisGroup F}

private theorem geometricImage_card_pos_and_pow_eq_one (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) (χ : H →ₜ* (PadicAlgCl ℓ)ˣ)
    (hχ : ∀ x : H, χ (MulAut.conjNormal s x) = (χ x)⁻¹) :
    let S := ((constantAction k F).ker.subgroupOf H).map (χ : H →* (PadicAlgCl ℓ)ˣ)
    0 < Nat.card S ∧ (χ : H →* (PadicAlgCl ℓ)ˣ) ^ (2 * Nat.card S) = 1 := by
  let P := (constantAction k F).ker.subgroupOf H
  let S := P.map (χ : H →* (PadicAlgCl ℓ)ˣ)
  have hIndex : H.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.2 (H.quotient_finite_of_isOpen hH)
  let : Finite S := finiteGeometricCharacters_absoluteGaloisGroup k F hℓ H hH hIndex χ
  have hsquare (x : H) : χ x ^ 2 ∈ S := by
    let y : H := x * (MulAut.conjNormal s x)⁻¹
    refine ⟨y, ?_, ?_⟩
    · change constantAction k F ((x : Field.absoluteGaloisGroup F) * (s * x * s⁻¹)⁻¹) = 1
      rw [map_mul, map_inv, constantAction_conjugate, mul_inv_cancel]
    · change χ (x * (MulAut.conjNormal s x)⁻¹) = χ x ^ 2
      rw [map_mul, map_inv, hχ, inv_inv, pow_two]
  let N := 2 * Nat.card S
  have hpow (x : H) : χ x ^ N = 1 := by
    rw [show N = 2 * Nat.card S from rfl, pow_mul]
    exact congrArg (fun a : S ↦ (a : (PadicAlgCl ℓ)ˣ))
      (pow_card_eq_one' (x := (⟨χ x ^ 2, hsquare x⟩ : S)))
  change 0 < Nat.card S ∧ (χ : H →* (PadicAlgCl ℓ)ˣ) ^ N = 1
  refine ⟨Nat.card_pos, MonoidHom.ext fun x ↦ ?_⟩
  simpa using hpow x

/-- The order of a conjugate-inverse `ℓ`-adic character divides twice the order of its
geometric image. In particular the bound concerns the entire open subgroup and does not
assume the non-geometric character values are already torsion. -/
theorem orderOf_dvd_twice_card_geometricImage_of_conjugate_inverse (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) (χ : H →ₜ* (PadicAlgCl ℓ)ˣ)
    (hχ : ∀ x : H, χ (MulAut.conjNormal s x) = (χ x)⁻¹) :
    orderOf (χ : H →* (PadicAlgCl ℓ)ˣ) ∣
      2 * Nat.card (((constantAction k F).ker.subgroupOf H).map (χ : H →* (PadicAlgCl ℓ)ˣ)) :=
  orderOf_dvd_iff_pow_eq_one.2 (geometricImage_card_pos_and_pow_eq_one hℓ hH χ hχ).2

/-- A continuous `ℓ`-adic character of an open normal subgroup which is taken to its inverse
by conjugation has finite order as a character, and finite image. The same exponent kills
its values on the whole subgroup, not just on geometric elements. -/
theorem isOfFinOrder_and_finite_range_of_conjugate_inverse (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) (χ : H →ₜ* (PadicAlgCl ℓ)ˣ)
    (hχ : ∀ x : H, χ (MulAut.conjNormal s x) = (χ x)⁻¹) :
    IsOfFinOrder (χ : H →* (PadicAlgCl ℓ)ˣ) ∧ Finite (χ : H →* (PadicAlgCl ℓ)ˣ).range := by
  let S := ((constantAction k F).ker.subgroupOf H).map (χ : H →* (PadicAlgCl ℓ)ˣ)
  let N := 2 * Nat.card S
  obtain ⟨hS, hpow⟩ := geometricImage_card_pos_and_pow_eq_one hℓ hH χ hχ
  have hN : 0 < N := Nat.mul_pos (by decide) hS
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hpow⟩, ?_⟩
  have hRange : (χ : H →* (PadicAlgCl ℓ)ˣ).range ≤ rootsOfUnity N (PadicAlgCl ℓ) := by
    rintro _ ⟨x, rfl⟩
    apply (mem_rootsOfUnity _ _).2
    simpa only [pow_apply, one_apply] using DFunLike.congr_fun hpow x
  exact .of_injective _ (Subgroup.inclusion_injective hRange)

variable {V : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
  [FiniteDimensional (PadicAlgCl ℓ) V] [TopologicalSpace V] [IsModuleTopology (PadicAlgCl ℓ) V]

omit [IsModuleTopology (PadicAlgCl ℓ) V] in
private theorem det_conjugate_inverse_of_equiv_conjDual {ρ : ContinuousRep H (PadicAlgCl ℓ) V}
    (hρ : Nonempty (ρ.toRepresentation.Equiv (conjDual (MulAut.conjNormal s) ρ.toRepresentation))) (x : H) :
    ρ.det (MulAut.conjNormal s x) = (ρ.det x)⁻¹ := by
  obtain ⟨e⟩ := hρ
  have hd := e.detChar_eq
  rw [conjDual, Representation.detChar_dual, Representation.detChar_comp] at hd
  rw [ρ.det_eq_detChar]
  have hx := DFunLike.congr_fun hd x
  change ρ.toRepresentation.detChar x =
    (ρ.toRepresentation.detChar (MulAut.conjNormal s x))⁻¹ at hx
  rw [hx, inv_inv]

/-- The order of the actual determinant character of a continuous representation isomorphic
to its conjugate dual divides twice the order of its geometric determinant image. -/
theorem orderOf_det_dvd_twice_card_geometricImage_of_equiv_conjDual (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) {ρ : ContinuousRep H (PadicAlgCl ℓ) V}
    (hρ : Nonempty (ρ.toRepresentation.Equiv (conjDual (MulAut.conjNormal s) ρ.toRepresentation))) :
    orderOf ρ.det ∣ 2 * Nat.card (((constantAction k F).ker.subgroupOf H).map ρ.det) := by
  let χ : H →ₜ* (PadicAlgCl ℓ)ˣ := ⟨ρ.det, ρ.continuous_det⟩
  exact orderOf_dvd_twice_card_geometricImage_of_conjugate_inverse hℓ hH χ
    (det_conjugate_inverse_of_equiv_conjDual hρ)

/-- A continuous finite-dimensional representation isomorphic to its conjugate dual has
finite-order determinant and finite determinant image. No exchange sign, irreducibility,
or finite image of the representation itself is needed for this arithmetic step. -/
theorem finiteOrder_det_of_equiv_conjDual (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) {ρ : ContinuousRep H (PadicAlgCl ℓ) V}
    (hρ : Nonempty (ρ.toRepresentation.Equiv (conjDual (MulAut.conjNormal s) ρ.toRepresentation))) :
    IsOfFinOrder ρ.det ∧ Finite ρ.det.range := by
  let χ : H →ₜ* (PadicAlgCl ℓ)ˣ := ⟨ρ.det, ρ.continuous_det⟩
  exact isOfFinOrder_and_finite_range_of_conjugate_inverse hℓ hH χ
    (det_conjugate_inverse_of_equiv_conjDual hρ)

/-- The signed form obtained for a constituent of a unitary parameter in particular gives
the conjugate dual isomorphism needed for a finite determinant. -/
theorem IsConjSelfDual.finiteOrder_det (hℓ : (ℓ : k) ≠ 0)
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F))) {u : H} {ε : PadicAlgCl ℓ}
    {ρ : ContinuousRep H (PadicAlgCl ℓ) V}
    (hρ : IsConjSelfDual (MulAut.conjNormal s) u ε ρ.toRepresentation) :
    IsOfFinOrder ρ.det ∧ Finite ρ.det.range :=
  finiteOrder_det_of_equiv_conjDual (s := s) hℓ hH hρ.nonempty_equiv

/-- For an elliptic unitary parameter with semisimple restriction, the irreducible constituents
given by the finite-centralizer criterion have finite-order determinants. The pairwise
inequivalence, conjugate self-dual signs and internal direct sum are retained. Semisimplicity of
the restriction is the separate input of preprint 2612.0205 v2, Lemma 7.2(1). -/
theorem IsExtension.exists_finset_finiteOrder_det_of_finite_centralizer {n : ℕ}
    {Δ : Type*} [Group Δ] {π : Field.absoluteGaloisGroup F →* Δ}
    {α : Δ →* MulAut (GL (Fin (n + 1)) (PadicAlgCl ℓ))}
    {r : H →ₜ* GL (Fin (n + 1)) (PadicAlgCl ℓ)}
    {σ : Field.absoluteGaloisGroup F →* GL (Fin (n + 1)) (PadicAlgCl ℓ) ⋊[α] Δ}
    [(Representation.ofGL r.toMonoidHom).IsSemisimpleRepresentation]
    (hℓ : (ℓ : k) ≠ 0) (hH : IsOpen (H : Set (Field.absoluteGaloisGroup F)))
    (hα : IsUnitaryAction H π α) (hH₂ : H.index = 2) (hs : s ∉ H) {u : H}
    (hu : (u : Field.absoluteGaloisGroup F) = s * s)
    (hσ : IsExtension π r.toMonoidHom σ)
    (hfin : {x : GL (Fin (n + 1)) (PadicAlgCl ℓ) | ∀ γ, inl x * σ γ = σ γ * inl x}.Finite) :
    ∃ S : Finset (Subrepresentation (Representation.ofGL r.toMonoidHom)),
      (∀ U ∈ S, U.toRepresentation.IsIrreducible ∧
        IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ n) U.toRepresentation ∧
        IsOfFinOrder U.toRepresentation.detChar ∧ Finite U.toRepresentation.detChar.range) ∧
      (∀ U ∈ S, ∀ U' ∈ S, Nonempty (U.toRepresentation.Equiv U'.toRepresentation) → U = U') ∧
        iSupIndep (fun U : S ↦ U.1.toSubmodule) ∧ ⨆ U ∈ S, U.toSubmodule = ⊤ := by
  obtain ⟨S, hS, hIso, hIndep, hTop⟩ :=
    (hσ.finite_centralizer_iff_exists_finset two_ne_zero hα hH₂ hs hu).1 hfin
  refine ⟨S, ?_, hIso, hIndep, hTop⟩
  intro U hU
  let R : ContinuousRep H (PadicAlgCl ℓ) (Fin (n + 1) → PadicAlgCl ℓ) :=
    ⟨Representation.ofGL r.toMonoidHom, by
      simp only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      exact ((Units.continuous_val.comp (map_continuous r)).comp continuous_fst).matrix_mulVec
        continuous_snd⟩
  let U' : Subrepresentation R.toRepresentation := U
  let R' := R.subrepresentation U'.toSubmodule U'.apply_mem_toSubmodule
  have hRestr : R'.toRepresentation = U.toRepresentation :=
    R.toRepresentation_subrepresentation_toSubmodule U'
  obtain ⟨hIrr, hSelf⟩ := hS U hU
  refine ⟨hIrr, hSelf, ?_⟩
  have hSelf' : IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ n) R'.toRepresentation :=
    hRestr.symm ▸ hSelf
  rw [← hRestr, ← R'.det_eq_detChar]
  exact hSelf'.finiteOrder_det hℓ hH

end Functoriality
