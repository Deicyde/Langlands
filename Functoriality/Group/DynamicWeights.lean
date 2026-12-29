/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Inclusions between the dynamic subgroups of two cocharacters

Let `G` be an affine group with a homomorphism from a diagonalizable group `D(X)`, given by `π`. Every cocharacter `ψ`
of `D(X)` gives the subgroups `P(ψ)`, `U(ψ)` and `Z(ψ)` of `G`. If `G` is smooth and connected over a field, the
inclusions between these subgroups for two cocharacters can be read off from the nontrivial weights of `D(X)` on the Lie
algebra of `G`. For two groups `P(ψ)` this is `BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff` of TauCeti. This
file has the other cases that we use, for a field of any characteristic.

* `leviDefiningHopfIdeal_cocharacter_le_iff`: `Z(ψ) ⊆ Z(ψ')` if and only if every weight that pairs to zero with `ψ`
  pairs to zero with `ψ'`.
* `parabolicDefiningHopfIdeal_cocharacter_le_leviDefiningHopfIdeal_iff`: the same for `Z(ψ) ⊆ P(ψ')`.
* `unipotent_cocharacter_le_parabolic_cocharacter`, `unipotent_cocharacter_le_unipotent_cocharacter`: sufficient
  conditions for `U(ψ) ⊆ P(ψ')` and `U(ψ) ⊆ U(ψ')`, for points with values in any algebra over the field.
* `mem_nontrivialAdjointWeights_liftBialgHom_leviDefiningHopfIdeal_iff`: the weights on the Lie algebra of `Z(ψ)`.
* `pairing_ne_zero_of_isCocomm_quotient_leviDefiningHopfIdeal`: if `Z(ψ)` is commutative, then no weight pairs to zero
  with `ψ`.
* `limit_mem_parabolic_cocharacter`, `limit_mem_unipotent_cocharacter`: the limit homomorphism `P(ψ') → Z(ψ')` respects
  the subgroups `P(ψ)` and `U(ψ)`.

The group `U(ψ)` need not contain the image of `D(X)`, so the criterion for subgroups that contain it does not apply to
the inclusion `U(ψ) ⊆ P(ψ')`. We first show `U(ψ) ⊆ P(ψ ^ a * ψ')` for large `a` by a computation with functions
(`exists_forall_unipotent_le_parabolic`), and then compare two groups `P`.
-/

@[expose] public section

open CategoryTheory TauCeti WithConv

namespace Functoriality

/-! ### Large multiples of a cocharacter -/

section Large

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  {l m : H →ₐc[R] LaurentPolynomial R}

/-- A nonnegative power of the parameter is a polynomial. -/
private theorem T_mem_range {n : ℤ} (hn : 0 ≤ n) :
    (LaurentPolynomial.T n : LaurentPolynomial A) ∈ (Polynomial.toLaurentAlg (R := A)).range := by
  lift n to ℕ using hn
  exact ⟨Polynomial.X ^ n, by simp⟩

/-- A constant is a polynomial. -/
private theorem C_mem_range (x : A) :
    (LaurentPolynomial.C x : LaurentPolynomial A) ∈ (Polynomial.toLaurentAlg (R := A)).range :=
  ⟨Polynomial.C x, Polynomial.toLaurent_C x⟩

/-- The conjugate of a point `u` of `U(l)` with `l(t ^ a)` is trivial up to multiples of `t ^ a` by polynomials. -/
private theorem exists_eq_add_T_mul {u : WithConv (H →ₐ[R] A)} (hu : u ∈ Cocharacter.unipotent A l) (a : ℕ) (x : H) :
    ∃ q ∈ (Polynomial.toLaurentAlg (R := A)).range,
      (Cocharacter.pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A ^ a) *
        Cocharacter.constPoint A u *
        (Cocharacter.pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A ^ a))⁻¹).ofConv x =
      LaurentPolynomial.C (algebraMap R A (Coalgebra.counit x)) + LaurentPolynomial.T a * q := by
  obtain ⟨hP, hlim⟩ := Cocharacter.mem_unipotent_iff.mp (Cocharacter.constPoint_mem_unipotent hu)
  have h₀ : ((Cocharacter.extend (LaurentPolynomial A) l ⟨_, hP⟩).ofConv x).coeff 0 =
      LaurentPolynomial.C (algebraMap R A (Coalgebra.counit x)) := by
    have h := (Cocharacter.limit_eq_one_iff_coeff_conjugate.mp hlim) x
    rw [← Cocharacter.limit_apply_eq_coeff_conjugate, Cocharacter.limit_apply, Cocharacter.evalZeroPoint_apply,
      ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
      ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h.trans (by rw [IsScalarTower.algebraMap_apply R A (LaurentPolynomial A), LaurentPolynomial.C_eq_algebraMap])
  have hT : ((LaurentPolynomial.genericUnit A ^ a : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) =
      LaurentPolynomial.T a := by
    simp [LaurentPolynomial.genericUnit_val, LaurentPolynomial.T_pow]
  rw [← Cocharacter.toConv_aeval_unit_comp_extend ⟨_, hP⟩ (LaurentPolynomial.genericUnit A ^ a), hT, ← h₀,
    ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  have hc (d : ℕ) := Cocharacter.coeff_extend ⟨_, hP⟩ x d
  generalize (Cocharacter.extend (LaurentPolynomial A) l ⟨_, hP⟩).ofConv x = p at hc ⊢
  refine ⟨Polynomial.aeval (LaurentPolynomial.T a : LaurentPolynomial A) p.divX, ?_, ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun d _ ↦ ?_
    rw [Polynomial.coeff_divX, hc, Cocharacter.constPoint_ofConv_apply, smul_eq_mul]
    exact mul_mem (C_mem_range _) (pow_mem (T_mem_range (Int.natCast_nonneg a)) _)
  · conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply, add_comm, mul_comm]

/-- The value at the parameter of a Laurent polynomial with coefficients `cₙ` is a polynomial if all `cₙ * t ^ n` are
polynomials. -/
private theorem laurentEval_genericUnit_mem {f : LaurentPolynomial (LaurentPolynomial A)}
    (hf : ∀ n, f.coeff n * LaurentPolynomial.T n ∈ (Polynomial.toLaurentAlg (R := A)).range) :
    laurentEval (R := LaurentPolynomial A) (LaurentPolynomial.genericUnit A) f ∈
      (Polynomial.toLaurentAlg (R := A)).range := by
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine sum_mem fun n _ ↦ ?_
  rw [LaurentPolynomial.single_eq_C_mul_T, map_mul, AlgHom.apply_laurentPolynomial_C, laurentEval_T]
  simpa [LaurentPolynomial.genericUnit_val] using hf n

/-- **For large `a` the group `U(l)` is contained in the group `P` of the cocharacter `t ↦ m(t) l(t) ^ a`**, if this map
is a cocharacter `L a` for every `a`. The cocharacters `l` and `m` need not commute. -/
theorem exists_forall_unipotent_le_parabolic [Algebra.FiniteType R H]
    (l m : H →ₐc[R] LaurentPolynomial R) {L : ℕ → H →ₐc[R] LaurentPolynomial R}
    (hL : ∀ a, Cocharacter.genericPoint A (L a) =
      Cocharacter.genericPoint A m * Cocharacter.genericPoint A l ^ a) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, Cocharacter.unipotent A l ≤ Cocharacter.parabolic A (L a) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  refine ⟨s.sup fun h ↦ (Cocharacter.conjugationAlgHom m h).coeff.support.sup Int.natAbs, fun a ha u hu ↦ ?_⟩
  rw [Cocharacter.mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  suffices h : (⊤ : Subalgebra R H) ≤ ((Polynomial.toLaurentAlg (R := A)).range.restrictScalars R).comap
      (Cocharacter.conjugate A (L a) u).ofConv by
    intro x n hn
    obtain ⟨p, hp⟩ := h (Algebra.mem_top (x := x))
    exact (congrArg (fun f : LaurentPolynomial A ↦ f.coeff n) hp).symm.trans
      (LaurentPolynomial.coeff_toLaurent_eq_zero_of_neg p hn)
  rw [← hs, Algebra.adjoin_le_iff]
  intro x hx
  rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
  -- conjugation with `m(t) l(t) ^ a` is conjugation with `l(t ^ a)`, followed by conjugation with `m(t)`
  have h₁ : Cocharacter.conjugate A (L a) u =
      AlgHom.mapValue ((laurentEval (R := LaurentPolynomial A) (LaurentPolynomial.genericUnit A)).restrictScalars R)
        (Cocharacter.conjugate (LaurentPolynomial A) m
          (Cocharacter.pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A ^ a) *
            Cocharacter.constPoint A u *
            (Cocharacter.pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A ^ a))⁻¹)) := by
    rw [BialgHom.mapValue_laurentEval_conjugate, Cocharacter.conjugate_apply, hL,
      Cocharacter.genericPoint_eq_pointsHom, Cocharacter.genericPoint_eq_pointsHom, map_pow]
    group
  rw [h₁, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  refine laurentEval_genericUnit_mem fun n ↦ ?_
  rw [Cocharacter.coeff_conjugate]
  by_cases hn : (Cocharacter.conjugationAlgHom m x).coeff n = 0
  · rw [hn, map_zero, zero_mul]
    exact zero_mem _
  have hn' : n.natAbs ≤ a := le_trans (le_trans (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hn))
    (Finset.le_sup (f := fun h ↦ (Cocharacter.conjugationAlgHom m h).coeff.support.sup Int.natAbs) hx)) ha
  obtain ⟨q, hq, h⟩ := exists_eq_add_T_mul hu a ((Cocharacter.conjugationAlgHom m x).coeff n)
  -- the coefficient of `t ^ n` vanishes at the identity if `n ≠ 0`
  have hε : algebraMap R A (Coalgebra.counit ((Cocharacter.conjugationAlgHom m x).coeff n)) =
      if n = 0 then algebraMap R A (Coalgebra.counit x) else 0 := by
    have h' := Cocharacter.coeff_conjugate m (1 : WithConv (H →ₐ[R] A)) x n
    rw [map_one, AlgHom.convOne_apply, AlgHom.convOne_apply, IsScalarTower.algebraMap_apply R A (LaurentPolynomial A),
      ← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at h'
    exact h'.symm
  rw [h, add_mul, hε, mul_right_comm, ← LaurentPolynomial.T_add]
  refine add_mem ?_ (mul_mem (T_mem_range (by omega)) hq)
  split_ifs with h₀
  · rw [h₀, LaurentPolynomial.T_zero, mul_one]
    exact C_mem_range _
  · rw [map_zero, zero_mul]
    exact zero_mem _

end Large

/-! ### The limit along a cocharacter -/

section Limit

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

/-- The limit along `l` of a point of a subgroup that is stable under conjugation with `l` lies in the subgroup. -/
theorem limit_mem_quotientPointsSubgroup {l : H →ₐc[R] LaurentPolynomial R} {I : HopfIdeal R H}
    (hI : I.IsCocharacterStable l) {g : WithConv (H →ₐ[R] A)} (hg : g ∈ Cocharacter.parabolic A l)
    (hg' : g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R A)) :
    Cocharacter.limit A l ⟨g, hg⟩ ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R A) := by
  have h := hI.conjugate_mem hg'
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h ⊢
  intro x hx
  exact (Cocharacter.limit_apply_eq_coeff_conjugate _ _).trans (by rw [h x hx]; rfl)

end Limit

/-! ### Cocharacters of a diagonalizable subgroup -/

section Weights

variable {k : Type} [Field k] {H : FiniteTypeCommHopfAlgCat.{0, 0} k} {X : Type} [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) {ψ ψ' : X →* Multiplicative ℤ}

/-- **The nontrivial weights of `D(X)` on the Lie algebra of `Z(ψ)`** are the nontrivial weights `χ` on the Lie algebra
of the group with `⟨χ, ψ⟩ = 0`. -/
theorem mem_nontrivialAdjointWeights_liftBialgHom_leviDefiningHopfIdeal_iff (ψ : X →* Multiplicative ℤ) {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights (Bialgebra.Quotient.liftBialgHom
        (Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal π
        (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)) ↔
      χ ∈ Derivation.nontrivialAdjointWeights π ∧ DiagonalizableGroup.pairing χ ψ = 0 := by
  set I := Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)
  set πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  have hφ : Function.Surjective φ := Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal
  have hπ : πI.comp φ = π := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  -- the differential of the inclusion of `Z(ψ)` is injective, and its image is the sum of the weight spaces of the
  -- characters that pair to zero with `ψ`
  have hrange (y : Module.Dual k (Bialgebra.CotangentSpace k H)) :
      y ∈ LinearMap.range (Derivation.dualCotangentMap φ) ↔
        y ∈ ⨆ (χ) (_ : DiagonalizableGroup.pairing χ ψ = 0), Derivation.adjointWeightSpace π χ := by
    let e := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
    let e' := Derivation.cotangentLinearEquiv (R := k) (A := H ⧸ I.toIdeal) (B := k)
    have he (S : Submodule k (Module.Dual k (Bialgebra.CotangentSpace k H))) :
        y ∈ S ↔ e y ∈ S.map e.toLinearMap :=
      ⟨Submodule.mem_map_of_mem, fun ⟨z, hz, h⟩ ↦ e.injective h ▸ hz⟩
    rw [he (⨆ _, _), ← π.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule ψ,
      LieSubalgebra.mem_toSubmodule, HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range,
      LinearMap.mem_range, ← e'.toEquiv.exists_congr_right]
    refine exists_congr fun z ↦ ?_
    rw [LinearEquiv.coe_toEquiv, HopfIdeal.quotientLieHom_apply,
      ← Derivation.cotangentLinearEquiv_dualCotangentMap, e.injective.eq_iff]
  have hinj := φ.dualCotangentMap_injective_of_surjective hφ
  have hmem (z : Module.Dual k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal))) :
      Derivation.dualCotangentMap φ z ∈ Derivation.adjointWeightSpace π χ ↔
        z ∈ Derivation.adjointWeightSpace πI χ := by
    rw [← hπ]
    exact Derivation.dualCotangentMap_mem_adjointWeightSpace_iff φ hφ πI χ z
  simp only [Derivation.mem_nontrivialAdjointWeights, and_assoc, Submodule.ne_bot_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz, hz₀⟩
    refine ⟨⟨_, (hmem z).mpr hz, (map_ne_zero_iff _ hinj).mpr hz₀⟩, by_contra fun hχ ↦ hz₀ ?_⟩
    classical
    have hdisj := (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep.disjoint_biSup
      (y := {χ | DiagonalizableGroup.pairing χ ψ = 0}) hχ
    exact (map_eq_zero_iff _ hinj).mp
      (Submodule.disjoint_def.mp hdisj _ ((hmem z).mpr hz) ((hrange _).mp ⟨z, rfl⟩))
  · rintro ⟨⟨y, hy, hy₀⟩, hχ⟩
    obtain ⟨z, rfl⟩ := (hrange y).mpr (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ hy))
    exact ⟨z, (hmem z).mp hy, fun h ↦ hy₀ (by rw [h, map_zero])⟩

/-- If `Z(ψ)` is commutative, then no nontrivial weight of `D(X)` on the Lie algebra pairs to zero with `ψ`. -/
theorem pairing_ne_zero_of_isCocomm_quotient_leviDefiningHopfIdeal
    [Coalgebra.IsCocomm k (H ⧸ (Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)).toIdeal)] {χ : X}
    (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) : DiagonalizableGroup.pairing χ ψ ≠ 0 := fun h ↦ by
  have h' := (mem_nontrivialAdjointWeights_liftBialgHom_leviDefiningHopfIdeal_iff π ψ).mpr ⟨hχ, h⟩
  rw [Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm] at h'
  exact h'

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Inclusion of centralizers of cocharacters.** Let `ψ` and `ψ'` be cocharacters of a diagonalizable group `D(X)`
with a homomorphism to a smooth connected affine group over a field. Then `Z(ψ)` is contained in `Z(ψ')` if and only if
every nontrivial weight of `D(X)` on the Lie algebra that pairs to zero with `ψ` pairs to zero with `ψ'`. -/
theorem leviDefiningHopfIdeal_cocharacter_le_iff :
    Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ') ≤ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 →
        DiagonalizableGroup.pairing χ ψ' = 0 := by
  set I := Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)
  let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  have hsurj := Bialgebra.Quotient.mkBialgHom_surjective (R := k) I.toIdeal
  have hπ : πI.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) = π :=
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
  have h := BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff (H := FiniteTypeCommHopfAlgCat.quotient H I)
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal πI ψ'
  rw [BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective _ hsurj, BialgHom.cocharacter_comp, hπ,
    HopfIdeal.map_eq_bot_iff_le_ker _ _ hsurj, HopfIdeal.kerOfSurjective_mkBialgHom] at h
  rw [h]
  simp_rw [πI, I, mem_nontrivialAdjointWeights_liftBialgHom_leviDefiningHopfIdeal_iff π ψ, and_imp]

/-- `Z(ψ)` is contained in `P(ψ')` if and only if every nontrivial weight of `D(X)` on the Lie algebra that pairs to
zero with `ψ` has a nonnegative pairing with `ψ'`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_leviDefiningHopfIdeal_iff :
    Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ') ≤ Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 →
        0 ≤ DiagonalizableGroup.pairing χ ψ' := by
  set I := Cocharacter.leviDefiningHopfIdeal (π.cocharacter ψ)
  let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
  have h := BialgHom.parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff I
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal πI ψ'
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at h
  rw [h]
  simp_rw [πI, I, mem_nontrivialAdjointWeights_liftBialgHom_leviDefiningHopfIdeal_iff π ψ, and_imp]

end Weights

/-! ### Points of the dynamic subgroups of two cocharacters -/

section Points

variable {k : Type} [Field k] {H : FiniteTypeCommHopfAlgCat.{0, 0} k} {X : Type} [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) {ψ ψ' : X →* Multiplicative ℤ} {A : Type} [CommRing A] [Algebra k A]

/-- For large `a` the pairing of the characters of a finite set with `ψ ^ a * ψ'` has the sign of the pairing with `ψ`,
or, if this is zero, of the pairing with `ψ'`. -/
theorem exists_forall_pairing_pow_mul_iff {S : Set X} (hS : S.Finite) (ψ ψ' : X →* Multiplicative ℤ) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ χ ∈ S,
      (0 < DiagonalizableGroup.pairing χ (ψ ^ a * ψ') ↔ 0 < DiagonalizableGroup.pairing χ ψ ∨
        DiagonalizableGroup.pairing χ ψ = 0 ∧ 0 < DiagonalizableGroup.pairing χ ψ') ∧
      (DiagonalizableGroup.pairing χ (ψ ^ a * ψ') = 0 ↔
        DiagonalizableGroup.pairing χ ψ = 0 ∧ DiagonalizableGroup.pairing χ ψ' = 0) := by
  obtain ⟨b, hb⟩ := (hS.image fun χ ↦ |DiagonalizableGroup.pairing χ ψ'|).bddAbove
  refine ⟨b.toNat + 1, fun a ha χ hχ ↦ ?_⟩
  have h₁ : |DiagonalizableGroup.pairing χ ψ'| ≤ b := hb ⟨χ, hχ, rfl⟩
  have h₂ : DiagonalizableGroup.pairing χ (ψ ^ a * ψ') =
      a * DiagonalizableGroup.pairing χ ψ + DiagonalizableGroup.pairing χ ψ' := by
    rw [DiagonalizableGroup.pairing_mul_right, ← zpow_natCast, DiagonalizableGroup.pairing_zpow_right]
  have h₃ : b < a := by omega
  obtain ⟨h₄, h₅⟩ := abs_le.mp h₁
  rw [h₂]
  rcases lt_trichotomy (DiagonalizableGroup.pairing χ ψ) 0 with h | h | h
  · have : a * DiagonalizableGroup.pairing χ ψ + DiagonalizableGroup.pairing χ ψ' < 0 := by nlinarith
    omega
  · simp [h]
  · have : 0 < a * DiagonalizableGroup.pairing χ ψ + DiagonalizableGroup.pairing χ ψ' := by nlinarith
    omega

/-- The values of the powers of a cocharacter are the powers of the values. -/
theorem pointsHom_cocharacter_pow (ψ : X →* Multiplicative ℤ) (n : ℕ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter (ψ ^ n)) u = Cocharacter.pointsHom A (π.cocharacter ψ) u ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, BialgHom.pointsHom_cocharacter_one]
  | succ n ih => rw [pow_succ, pow_succ, BialgHom.pointsHom_cocharacter_mul, ih]

/-- The cocharacter `ψ'` factors through `P(ψ)`. -/
private theorem parabolicDefiningHopfIdeal_le_ker (ψ ψ' : X →* Multiplicative ℤ) :
    (Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ)).toIdeal ≤
      RingHom.ker (π.cocharacter ψ').toAlgHom.toRingHom :=
  (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ).trans (π.ker_le_ker_cocharacter ψ')

/-- The limit homomorphism `P(ψ') → Z(ψ')` maps `P(ψ') ∩ P(ψ)` to `P(ψ)`. -/
theorem limit_mem_parabolic_cocharacter {g : WithConv (H →ₐ[k] A)}
    (hg : g ∈ Cocharacter.parabolic A (π.cocharacter ψ')) (hg' : g ∈ Cocharacter.parabolic A (π.cocharacter ψ)) :
    Cocharacter.limit A (π.cocharacter ψ') ⟨g, hg⟩ ∈ Cocharacter.parabolic A (π.cocharacter ψ) := by
  rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg' ⊢
  exact limit_mem_quotientPointsSubgroup
    (HopfIdeal.isCocharacterStable_of_le_ker (parabolicDefiningHopfIdeal_le_ker π ψ ψ')) hg hg'

/-- The limit homomorphism `P(ψ') → Z(ψ')` maps `P(ψ') ∩ U(ψ)` to `U(ψ)`. -/
theorem limit_mem_unipotent_cocharacter {g : WithConv (H →ₐ[k] A)}
    (hg : g ∈ Cocharacter.parabolic A (π.cocharacter ψ')) (hg' : g ∈ Cocharacter.unipotent A (π.cocharacter ψ)) :
    Cocharacter.limit A (π.cocharacter ψ') ⟨g, hg⟩ ∈ Cocharacter.unipotent A (π.cocharacter ψ) := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hg' ⊢
  exact limit_mem_quotientPointsSubgroup
    (HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal_of_le_ker (parabolicDefiningHopfIdeal_le_ker π ψ ψ'))
    hg hg'

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- `U(ψ)` is contained in `P(ψ')` if every nontrivial weight on the Lie algebra with a positive pairing with `ψ` has a
nonnegative pairing with `ψ'`. -/
theorem unipotent_cocharacter_le_parabolic_cocharacter
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < DiagonalizableGroup.pairing χ ψ →
      0 ≤ DiagonalizableGroup.pairing χ ψ') :
    Cocharacter.unipotent A (π.cocharacter ψ) ≤ Cocharacter.parabolic A (π.cocharacter ψ') := by
  -- `U(ψ)` is contained in `P(ψ ^ a * ψ')` for large `a`, and this group is contained in `P(ψ')`
  obtain ⟨a₀, ha₀⟩ := exists_forall_unipotent_le_parabolic (A := A) (π.cocharacter ψ) (π.cocharacter ψ')
    (L := fun a ↦ π.cocharacter (ψ ^ a * ψ')) fun a ↦ by
      rw [mul_comm (ψ ^ a), Cocharacter.genericPoint_eq_pointsHom, Cocharacter.genericPoint_eq_pointsHom,
        Cocharacter.genericPoint_eq_pointsHom, BialgHom.pointsHom_cocharacter_mul, pointsHom_cocharacter_pow]
  obtain ⟨b₀, hb₀⟩ := exists_forall_pairing_pow_mul_iff (Derivation.finite_nontrivialAdjointWeights π) ψ ψ'
  refine (ha₀ (max a₀ b₀) (le_max_left _ _)).trans ?_
  rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
    ((π.parabolicDefiningHopfIdeal_cocharacter_le_iff _ _).mpr fun χ hχ h₀ ↦ ?_) _
  obtain ⟨h₁, h₂⟩ := hb₀ (max a₀ b₀) (le_max_right _ _) χ hχ
  rcases h₀.lt_or_eq with h₀ | h₀
  · exact (h₁.mp h₀).elim (h χ hχ) fun h' ↦ h'.2.le
  · exact (h₂.mp h₀.symm).2.ge

/-- `U(ψ)` is contained in `U(ψ')` if every nontrivial weight on the Lie algebra with a positive pairing with `ψ` has a
positive pairing with `ψ'`. -/
theorem unipotent_cocharacter_le_unipotent_cocharacter
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < DiagonalizableGroup.pairing χ ψ →
      0 < DiagonalizableGroup.pairing χ ψ') :
    Cocharacter.unipotent A (π.cocharacter ψ) ≤ Cocharacter.unipotent A (π.cocharacter ψ') := by
  intro u hu
  have hP := unipotent_cocharacter_le_parabolic_cocharacter π (fun χ hχ h₀ ↦ (h χ hχ h₀).le) hu
  refine Cocharacter.mem_unipotent_iff.mpr ⟨hP, ?_⟩
  -- the limit along `ψ'` lies in `U(ψ)` and in `Z(ψ')`, hence in the opposite of `P(ψ)`
  have h₁ := limit_mem_unipotent_cocharacter π hP hu
  have h₂ : Cocharacter.limit A (π.cocharacter ψ') ⟨u, hP⟩ ∈ Cocharacter.parabolic A (π.cocharacter ψ⁻¹) := by
    have h₃ := Cocharacter.limit_mem_levi ⟨u, hP⟩
    rw [← Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ (CommAlgCat.of k A)] at h₃
    rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
      ((parabolicDefiningHopfIdeal_cocharacter_le_leviDefiningHopfIdeal_iff π).mpr fun χ hχ h₀ ↦ ?_) _ h₃
    rw [DiagonalizableGroup.pairing_inv_right, Left.nonneg_neg_iff]
    exact not_lt.mp fun h' ↦ (h χ hχ h').ne' h₀
  rw [BialgHom.cocharacter_inv] at h₂
  exact Subgroup.disjoint_def.mp (Cocharacter.disjoint_unipotent_parabolic_oppositeCocharacter _) h₁ h₂

end Points

end Functoriality
