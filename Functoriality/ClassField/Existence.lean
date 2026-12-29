/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.ClassField.Correspondence
import Functoriality.Chebotarev.Dense
import Functoriality.Chebotarev.ZetaFunction
import Functoriality.ClassField.ArtinSchreierExistence
import Functoriality.ClassField.Descent
import Functoriality.ClassField.KummerExistence
import Functoriality.FunctionField.IdeleTopology
import Functoriality.Weil.Abelianization
import Functoriality.Weil.CharacterDivisible
import Functoriality.Weil.Density
import Functoriality.Weil.Topology
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Group.Coprime
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# The existence theorem of global class field theory

This is the place to begin with the class field theory of the project. The file has the main theorem and the last steps
of its proof. The other steps are in other files, and the text below says where. File names without a folder belong to
the folder `Functoriality/ClassField`, the other ones to `Functoriality`.

Let `F` be a global function field with `q` constants, `𝔸ˣ` its group of ideles and `W_F` its Weil group. By a character
we mean a continuous homomorphism to `ℂˣ`. It need not be unitary.

## The theorem

To a character `c` of `W_F` belongs a character `ideleCharacter c` of `𝔸ˣ` (`IdeleCharacter.lean`). It is trivial on
`Fˣ` by the reciprocity law (`Reciprocity.lean`), and it determines `c` by Chebotarev's theorem
(`Correspondence.lean`). The existence theorem says that there are no other characters: every character of `𝔸ˣ` that is
trivial on `Fˣ` belongs to a character of `W_F` (`exists_ideleCharacter_eq`). So the characters of `W_F` correspond to
the characters of the group `𝔸ˣ/Fˣ` of idele classes (`ideleCharacterEquiv`). We describe the characters of `𝔸ˣ/Fˣ` as
the characters of `𝔸ˣ` that are trivial on `Fˣ` (`ideleClassCharacters`).

The characters of finite order of `W_F` are the restrictions of the characters of the absolute Galois group of `F`
(`Weil/Abelianization.lean`). So the characters of finite order of `𝔸ˣ/Fˣ` correspond to the characters of the absolute
Galois group (`existsUnique_ideleCharacter_comp_toGalois_eq`).

These files continue from here:

* `ReciprocityMap.lean`: the reciprocity map, which is an isomorphism from `𝔸ˣ/Fˣ` to the abelianized Weil group.
* `NormGroup.lean`: the classical form of the theory. The finite abelian extensions of `F` correspond to the open
  subgroups of finite index of `𝔸ˣ` that contain `Fˣ`.
* `GaloisReciprocity.lean`: for a finite Galois extension `F'` of `F`, the reciprocity isomorphism from the quotient of
  `𝔸ˣ` by `Fˣ` and the norms from `F'` to the abelianized Galois group.
* `GlobalCharacter.lean`, `InertiaCharacter.lean`: characters with given components at finitely many places.

## The proof

Let `χ` be a character of `𝔸ˣ` that is trivial on `Fˣ`. "The theorem holds for `χ`" means that `χ` belongs to a
character of `W_F`.

1. *Kummer characters.* Let `n` divide `q - 1`. Then to every `a ∈ Fˣ` belongs a character of `W_F` with values in the
  `n`-th roots of unity (`KummerCharacter.lean`). The theorem holds if `χ ^ n = 1`, and in this case `χ` belongs to a
  Kummer character (`KummerExistence.lean`). This is proved by counting: there is a subgroup of finite index in `𝔸ˣ` on
  which `χ` is trivial, and its index is the number of the Kummer characters that are trivial there
  (`CountingCharacters.lean`). The index is computed from the group of `S`-units (`FunctionField/SUnit.lean`) and the
  index of the `n`-th powers in `F_vˣ`.
2. *Artin–Schreier characters.* Let `p` be the characteristic. To every `a ∈ F` belongs a character of `W_F` with values
  in the `p`-th roots of unity (`ArtinSchreierCharacter.lean`). The theorem holds if `χ ^ p = 1`, and in this case `χ`
  belongs to an Artin–Schreier character (`ArtinSchreierExistence.lean`). The proof is the same, with the theorem of
  Riemann and Roch and the index of the `p`-th powers in the groups of units of `F_v` (`Local/PowerIndex.lean`).
3. *Powers of the characteristic.* Every character of `W_F` is a `p`-th power, because `H²(G, ℤ/p) = 0` for the absolute
  Galois group `G` of `F` (`Weil/CharacterDivisible.lean`). So by induction the theorem holds if the order of `χ` is a
  power of `p` (`mem_range_ideleCharacter_of_pow_char_pow_eq_one`).
4. *Extensions of the constants.* Let `F' = F k'` for an extension `k'` of the constants of degree `M`. Then `W_F'` is
  the subgroup of the elements of `W_F` whose degree is a multiple of `M` (`Weil/FiniteExtension.lean`). The restriction
  of characters to this subgroup corresponds to the composition with the norm `N` (`NormFunctoriality.lean`, with
  `FunctionField/IdeleNorm.lean` and `Weil/PlaceExtension.lean`). If the theorem holds for the character `χ ∘ N` over
  `F'`, then the character of `W_F'` extends to a character `c` of `W_F` (`Descent.lean`), and `χ` and
  `ideleCharacter c` agree on the norms. The norms contain the elements of the groups `F_vˣ` whose degree is a multiple
  of `M`. So after multiplication with a character for which the theorem holds, `χ` is trivial at these elements
  (`exists_trivialAtMultiples_mul_inv`).
5. *Primes that divide `q - 1`.* Let `ℓ` be a prime that divides `q - 1`, and let `χ ^ ℓ ^ a = 1`. Then `ℓ ^ a` divides
  `q ^ M - 1` for `M = ℓ ^ a`, so by Kummer theory over `F'` we are in the situation of step 4. A character `χ` that is
  trivial at the elements of the groups `F_vˣ` whose degree is a multiple of `M` is a power of the degree
  (`exists_ideleCharacter_degreeCharacter_eq`). This follows by induction from Kummer theory over `F` and from
  Chebotarev's theorem: a character of `W_F` of finite order that is trivial at the Frobenius elements whose degree is a
  multiple of `M` is trivial on all elements of degree zero (`WeilGroup.apply_eq_one_of_forall_dvd_degree`). The powers
  of the degree belong to characters of `W_F`, so the theorem holds for `χ`.
6. *The other primes.* Let `ℓ` be a prime that does not divide `q`, and let `χ ^ ℓ ^ a = 1`. Then `ℓ` divides
  `q ^ M - 1` for `M = ℓ - 1`. By step 5 over `F'` we are in the situation of step 4 again. It follows that the theorem
  holds for `χ ^ M`, and so for `χ`, because `M` is prime to the order of `χ`.
7. *The general case.* A character of finite order is a product of characters whose orders are powers of primes. For
  every `χ` there is a power of the degree such that the product of both has finite order
  (`exists_isOfFinOrder_mul_ideleCharacter_degreeCharacter`). The reason is that an open subgroup of `𝔸ˣ` that contains
  `Fˣ` and an idele whose degree is not zero has finite index (`FunctionField/IdeleTopology.lean`).
-/

@[expose] public section

open TauCeti Filter

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-! ### Reduction to characters of finite order (step 7) -/

/-- Up to a power of the degree, a continuous character of the ideles that is trivial on `Fˣ` has finite order. -/
theorem exists_isOfFinOrder_mul_ideleCharacter_degreeCharacter {χ : Idele k F →ₜ* ℂˣ}
    (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) :
    ∃ z : ℂˣ, IsOfFinOrder (χ * ideleCharacter (WeilGroup.degreeCharacter k F z)) := by
  -- some idele `x` has a degree that is not zero, for example a uniformizer at some place
  obtain ⟨x, hx⟩ : ∃ x : Idele k F, Idele.degree x ≠ 1 := by
    obtain ⟨v⟩ := Place.nonempty (IsGlobalFunctionField.isFunctionField k F)
    obtain ⟨ϖ, hϖ, h⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    have := v.one_le_degree_of_isFunctionField (IsGlobalFunctionField.isFunctionField k F)
    exact ⟨Idele.ofLocal v (.mk0 ϖ hϖ), by
      rw [Idele.degree_ofLocal, Units.val_mk0, h, one_mul, Ne, ofAdd_eq_one]; omega⟩
  -- let `ψ` be the product of `χ` and the power of the degree with the value `(χ x)⁻¹` at `x`
  obtain ⟨z, hz⟩ := IsRootableBy.surjective_pow ℂˣ ℤ (mt toAdd_eq_zero.1 hx) (χ x)
  let ψ := χ * ideleCharacter (WeilGroup.degreeCharacter k F z)
  -- its kernel is open and contains `Fˣ` and `x`, so it has finite index
  have hψ : ψ.ker.FiniteIndex := by
    refine Idele.finiteIndex_of_isOpen (ψ.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)) (fun a ↦ ?_)
      (x := x) ?_ hx
    · change χ _ * ideleCharacter _ _ = 1
      rw [hχ, ideleCharacter_rational, one_mul]
    · change χ _ * ideleCharacter _ _ = 1
      rw [ideleCharacter_degreeCharacter, ← hz, zpow_neg, mul_inv_cancel]
  exact ⟨z, isOfFinOrder_iff_pow_eq_one.2 ⟨ψ.ker.index, Nat.pos_of_ne_zero hψ.index_ne_zero,
    ContinuousMonoidHom.ext fun y ↦ (pow_apply ψ _ y).trans ((map_pow ψ y _).symm.trans (ψ.ker.pow_index_mem y))⟩⟩

/-! ### Characters of the Weil group that are powers of the degree (step 5) -/

/-- A character of the Weil group of finite order that is trivial at the geometric Frobenius elements of almost all
places whose degree is a multiple of `M` is trivial on the elements of degree zero, by Chebotarev's theorem. -/
private theorem WeilGroup.apply_eq_one_of_forall_dvd_degree {M n : ℕ} (hM : M ≠ 0) (hn : n ≠ 0)
    {c : WeilGroup k F →ₜ* ℂˣ} (hc : c ^ n = 1)
    (h : ∀ᶠ v : Place k F in cofinite, M ∣ v.degree → ∀ Φ : GeometricFrobenius v, c Φ.element = 1)
    {w : WeilGroup k F} (hw : WeilGroup.degree k F w = 1) : c w = 1 := by
  have : NeZero M := ⟨hM⟩
  have : NeZero n := ⟨hn⟩
  -- the pair `φ` of `c` and the degree modulo `M` extends to a homomorphism `f` on the absolute Galois group
  let d : WeilGroup k F →* Multiplicative (ZMod M) := (Int.castAddHom (ZMod M)).toMultiplicative.comp (degree k F)
  let φ : WeilGroup k F →* rootsOfUnity n ℂ × Multiplicative (ZMod M) :=
    ((c : WeilGroup k F →* ℂˣ).codRestrict _ fun w ↦
      (mem_rootsOfUnity _ _).2 ((pow_apply c n w).symm.trans (DFunLike.congr_fun hc w))).prod d
  have hφ : IsOpen (φ.ker : Set (WeilGroup k F)) := by
    refine Subgroup.isOpen_mono (H₁ := c.ker ⊓ (degree k F).ker) (fun w hw ↦ ?_)
      ((c.isOpen_ker_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)).inter
        ((isOpen_discrete {1}).preimage (continuous_degree k F)))
    exact Prod.ext (Subtype.ext hw.1) (by simp [φ, d, show degree k F w = 1 from hw.2])
  obtain ⟨f, hf, hfφ⟩ := exists_apply_toGalois_eq φ hφ
  -- by Chebotarev's theorem some Frobenius element `Φ` has the same image as `w`
  obtain ⟨_, ⟨v, hv, Φ, rfl⟩, hΦ⟩ := (dense_setOf_toGalois_geometricFrobenius (eventually_cofinite.1 h)).exists_mem_open
    (hf.preimage (continuous_const_mul (toGalois k F w)⁻¹)) ⟨toGalois k F w, by simp⟩
  have hΦ' : φ Φ.element = φ w := by
    rw [← hfφ, ← hfφ]
    exact (MonoidHom.eq_iff _).2 hΦ
  -- so the degree of `v` is a multiple of `M`
  have hdvd : M ∣ v.degree := by
    have : d Φ.element = d w := congrArg Prod.snd hΦ'
    simpa [d, hw, Φ.degree_element, ZMod.natCast_eq_zero_iff] using this
  exact (congrArg (fun x ↦ (x.1 : ℂˣ)) hΦ').symm.trans (not_not.1 hv hdvd Φ)

/-- The powers of the degree are multiplicative in the base. -/
private theorem WeilGroup.degreeCharacter_mul (z z' : ℂˣ) :
    degreeCharacter k F (z * z') = degreeCharacter k F z * degreeCharacter k F z' :=
  ContinuousMonoidHom.ext fun _ ↦ mul_zpow z z' _

/-- The powers of the degree are compatible with powers of the base. -/
private theorem WeilGroup.degreeCharacter_pow (z : ℂˣ) (n : ℕ) :
    degreeCharacter k F (z ^ n) = degreeCharacter k F z ^ n :=
  ContinuousMonoidHom.ext fun w ↦ by
    rw [pow_apply, degreeCharacter_apply, degreeCharacter_apply, ← zpow_natCast, zpow_comm, zpow_natCast]

/-- The character `χ` is trivial at the elements of the groups `F_vˣ` whose degree is a multiple of `M`. -/
private def TrivialAtMultiples (M : ℕ) (χ : Idele k F →ₜ* ℂˣ) : Prop :=
  ∀ (v : Place k F) (x : v.Completionˣ), (M : ℤ) ∣ v.completionPlace.ord (x : v.Completion) * v.degree →
    χ (Idele.ofLocal v x) = 1

/-- If `χ` is trivial at the elements of the groups `F_vˣ` whose degree is a multiple of `M`, then `χ ^ M = 1`. -/
private theorem TrivialAtMultiples.pow_eq_one {M : ℕ} {χ : Idele k F →ₜ* ℂˣ} (h : TrivialAtMultiples M χ) :
    χ ^ M = 1 := by
  refine ContinuousMonoidHom.ext fun x ↦ Idele.mem_of_forall_ofLocal_toLocal_mem (N := (χ ^ M).ker)
    (χ ^ M).isClosed_ker fun v ↦ (pow_apply χ M _).trans ?_
  rw [← map_pow, ← map_pow]
  exact h v _ (by rw [Units.val_pow_eq_pow_val, Place.ord_pow, mul_assoc]; exact dvd_mul_right _ _)

/-- A character `c` of the Weil group is a power of the degree if its character of the ideles is trivial at the elements
of the groups `F_vˣ` whose degree is a multiple of `M`, for some `M ≠ 0`. -/
private theorem WeilGroup.exists_degreeCharacter_eq {M : ℕ} (hM : M ≠ 0) {c : WeilGroup k F →ₜ* ℂˣ}
    (h : TrivialAtMultiples M (ideleCharacter c)) : ∃ z, degreeCharacter k F z = c := by
  have hc : c ^ M = 1 := ideleCharacter_injective (by rw [map_pow, h.pow_eq_one, map_one])
  -- by Chebotarev's theorem `c` is trivial on the elements of degree zero
  have h₁ {w : WeilGroup k F} : degree k F w = 1 → c w = 1 := by
    refine apply_eq_one_of_forall_dvd_degree hM hM hc ?_
    filter_upwards [eventually_apply_isInertiaElement_eq_one c] with v hv hdvd Φ
    obtain ⟨ϖ, hϖ, h₀⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
    have := h v (.mk0 ϖ hϖ) (by rw [Units.val_mk0, h₀, one_mul]; exact_mod_cast hdvd)
    rwa [ideleCharacter_ofLocal, ideleCharacterAt_eq_zpow hv Φ, Units.val_mk0, h₀, zpow_one] at this
  -- so it is determined by its value at an element `t` of degree one
  obtain ⟨t, ht⟩ := surjective_degree k F (.ofAdd 1)
  refine ⟨c t, ContinuousMonoidHom.ext fun w ↦ ?_⟩
  rw [degreeCharacter_apply, ← map_zpow, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact h₁ (by simp [ht, ← ofAdd_zsmul])

/-! ### Characters of prime power order (steps 3 to 6) -/

/-- Let `ℓ` be a prime that divides `q - 1`, and let `χ` be a character of the ideles that is trivial on `Fˣ` and whose
order is a power of `ℓ`. If `χ` is trivial at the elements of the groups `F_vˣ` whose degree is a multiple of `M`, for
some `M ≠ 0`, then `χ` is a power of the degree. -/
private theorem exists_ideleCharacter_degreeCharacter_eq {ℓ b M : ℕ} (hℓ : ℓ.Prime) (hℓk : ℓ ∣ Nat.card k - 1)
    (hM : M ≠ 0) {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) (hb : χ ^ ℓ ^ b = 1)
    (h : TrivialAtMultiples M χ) : ∃ z, ideleCharacter (WeilGroup.degreeCharacter k F z) = χ := by
  induction b generalizing χ with
  | zero =>
    rw [pow_zero, pow_one] at hb
    exact ⟨1, ContinuousMonoidHom.ext fun x ↦ by rw [ideleCharacter_degreeCharacter, one_zpow, hb, one_apply]⟩
  | succ b ih =>
    -- by induction `χ ^ ℓ` is a power of the degree, so it is `δ ^ ℓ` for a power `δ` of the degree
    obtain ⟨z, hz⟩ := ih (χ := χ ^ ℓ) (fun a ↦ by rw [pow_apply, hχ, one_pow])
      (by rw [← pow_mul, ← pow_succ', hb]) fun v x hx ↦ by rw [pow_apply, h v x hx, one_pow]
    obtain ⟨y, rfl⟩ := IsRootableBy.surjective_pow ℂˣ ℕ hℓ.ne_zero z
    let δ := ideleCharacter (WeilGroup.degreeCharacter k F y)
    have hδ : δ ^ ℓ = χ ^ ℓ := by rw [← hz, ← map_pow, ← WeilGroup.degreeCharacter_pow]
    have hy : y ^ ℓ ^ (b + 1) = 1 := by
      have : δ ^ ℓ ^ (b + 1) = 1 := by rw [pow_succ', pow_mul, hδ, ← pow_mul, ← pow_succ', hb]
      rw [← map_pow, ← WeilGroup.degreeCharacter_pow, ← map_one ideleCharacter] at this
      obtain ⟨t, ht⟩ := WeilGroup.surjective_degree k F (.ofAdd 1)
      simpa [ht] using DFunLike.congr_fun (ideleCharacter_injective this) t
    -- by Kummer theory `χ * δ⁻¹` belongs to a character `c` of the Weil group
    obtain ⟨c, hc⟩ : ∃ c : WeilGroup k F →ₜ* ℂˣ, ideleCharacter c = χ * δ⁻¹ :=
      have ⟨_, h⟩ := exists_ideleCharacter_kummerCharacter_eq hℓk (χ := χ * δ⁻¹)
        (fun a ↦ by rw [mul_apply, inv_apply, hχ, ideleCharacter_rational, inv_one, one_mul])
        (by rw [mul_pow, inv_pow, hδ, mul_inv_cancel])
      ⟨_, h⟩
    -- `χ` and `δ` are trivial where the degree is a multiple of `M * ℓ ^ (b + 1)`, so `c` is a power of the degree
    have hcM : TrivialAtMultiples (M * ℓ ^ (b + 1)) (ideleCharacter c) := fun v x hx ↦ by
      rw [Nat.cast_mul] at hx
      obtain ⟨m, hm⟩ := (dvd_mul_left _ _).trans hx
      have hδx : δ (Idele.ofLocal v x) = 1 := by
        rw [ideleCharacter_degreeCharacter, Idele.degree_ofLocal, toAdd_ofAdd, hm, zpow_neg, zpow_mul, zpow_natCast, hy,
          one_zpow, inv_one]
      rw [hc, mul_apply, inv_apply, h v x ((dvd_mul_right _ _).trans hx), hδx, inv_one, one_mul]
    obtain ⟨u, rfl⟩ := WeilGroup.exists_degreeCharacter_eq (mul_ne_zero hM (pow_ne_zero _ hℓ.ne_zero)) hcM
    exact ⟨u * y, by rw [WeilGroup.degreeCharacter_mul, map_mul, hc, inv_mul_cancel_right]⟩

/-- Let `χ` be a character of the ideles that is trivial on `Fˣ`, with `χ ^ n = 1`, and suppose that the existence
theorem holds for the characters `χ'` with `χ' ^ n = 1` over the global function fields with `q ^ M` constants. Then `χ`
agrees with a character that belongs to a character of the Weil group at the elements of the groups `F_vˣ` whose degree
is a multiple of `M`. -/
private theorem exists_trivialAtMultiples_mul_inv {M n : ℕ} (hM : M ≠ 0) {χ : Idele k F →ₜ* ℂˣ}
    (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) (hn : χ ^ n = 1)
    (H : ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] [IsGlobalFunctionField k' F'],
      Nat.card k' = Nat.card k ^ M → ∀ χ' : Idele k' F' →ₜ* ℂˣ, (∀ a : F'ˣ, χ' (Idele.rational k' a) = 1) →
        χ' ^ n = 1 → χ' ∈ (ideleCharacter (k := k') (F := F')).range) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, TrivialAtMultiples M (χ * (ideleCharacter c)⁻¹) := by
  have : Finite k := IsGlobalFunctionField.finite F
  -- let `F'` be the extension of the constants of degree `M`
  obtain ⟨F', k', _, rfl, h⟩ := exists_finrank_eq_and_constantCompositum_eq_top k F hM
  have : IsGlobalFunctionField k' F' := .of_constantCompositum_eq_top (k := k) (F := F) h
  have : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  -- there is `c` such that `χ` and the character of `c` agree on the norms from `F'`
  obtain ⟨c, hc⟩ := exists_ideleCharacter_comp_norm_eq h <| H k' F' (Module.natCard_eq_pow_finrank (K := k))
    (χ.comp (Idele.norm k k' F F')) (fun b ↦ (congrArg χ (Idele.norm_rational b)).trans (hχ _))
    (ContinuousMonoidHom.ext fun x ↦ (pow_apply _ n x).trans ((pow_apply χ n _).symm.trans (DFunLike.congr_fun hn _)))
  refine ⟨c, fun v x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := Idele.exists_norm_eq_ofLocal h hx
  rw [mul_apply, inv_apply, mul_inv_eq_one, ← hy]
  exact (DFunLike.congr_fun hc y).symm

/-- If `ℓ` divides `q - 1`, then `ℓ ^ a` divides `q ^ (ℓ ^ a) - 1`. -/
private theorem pow_dvd_pow_pow_sub_one {q ℓ : ℕ} (hq : 0 < q) (h : ℓ ∣ q - 1) (a : ℕ) :
    ℓ ^ a ∣ q ^ ℓ ^ a - 1 := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_pred hq] at h
  rw [← Int.natCast_dvd_natCast, Nat.cast_pred (pow_pos hq _)]
  simpa using (pow_dvd_pow _ a.le_succ).trans (dvd_sub_pow_of_dvd_sub h a)

/-- The existence theorem for characters whose order is a power of a prime `ℓ` that divides `q - 1`. -/
private theorem mem_range_ideleCharacter_of_pow_pow_eq_one_of_dvd {ℓ a : ℕ} (hℓ : ℓ.Prime)
    (hℓk : ℓ ∣ Nat.card k - 1) {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1)
    (h : χ ^ ℓ ^ a = 1) : χ ∈ (ideleCharacter (k := k) (F := F)).range := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hM : ℓ ^ a ≠ 0 := pow_ne_zero a hℓ.ne_zero
  obtain ⟨c, hc⟩ := exists_trivialAtMultiples_mul_inv hM hχ h fun k' F' _ _ _ _ hk' _ hχ' h' ↦
    have ⟨_, h⟩ := exists_ideleCharacter_kummerCharacter_eq (hk' ▸ pow_dvd_pow_pow_sub_one Nat.card_pos hℓk a) hχ' h'
    ⟨_, h⟩
  obtain ⟨z, hz⟩ := exists_ideleCharacter_degreeCharacter_eq hℓ hℓk hM
    (fun a ↦ by rw [mul_apply, inv_apply, hχ, ideleCharacter_rational, inv_one, one_mul])
    hc.pow_eq_one hc
  exact ⟨WeilGroup.degreeCharacter k F z * c, by rw [map_mul, hz, inv_mul_cancel_right]⟩

/-- The existence theorem for characters whose order is a power of a prime `ℓ` that is not the characteristic. -/
private theorem mem_range_ideleCharacter_of_pow_pow_eq_one_of_not_dvd {ℓ a : ℕ} (hℓ : ℓ.Prime)
    (hℓk : ¬ ℓ ∣ Nat.card k) {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1)
    (h : χ ^ ℓ ^ a = 1) : χ ∈ (ideleCharacter (k := k) (F := F)).range := by
  have : Finite k := IsGlobalFunctionField.finite F
  have hM : ℓ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hℓ.one_lt
  -- by Fermat's little theorem `ℓ` divides `q ^ (ℓ - 1) - 1`
  have hdvd : ℓ ∣ Nat.card k ^ (ℓ - 1) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ Nat.card_pos)).1
    (Nat.ModEq.pow_card_sub_one_eq_one hℓ (hℓ.coprime_iff_not_dvd.2 hℓk).symm).symm
  obtain ⟨c, hc⟩ := exists_trivialAtMultiples_mul_inv hM hχ h fun k' F' _ _ _ _ hk' _ ↦
    mem_range_ideleCharacter_of_pow_pow_eq_one_of_dvd hℓ (hk' ▸ hdvd)
  -- so `χ ^ (ℓ - 1)` belongs to `c ^ (ℓ - 1)`, and `ℓ - 1` is prime to the order of `χ`
  have hχc : ideleCharacter (c ^ (ℓ - 1)) = χ ^ (ℓ - 1) := by
    have := hc.pow_eq_one
    rwa [mul_pow, inv_pow, mul_inv_eq_one, ← map_pow, eq_comm] at this
  have hcop : IsCoprime ((ℓ - 1 : ℕ) : ℤ) (ℓ ^ a : ℕ) := Nat.isCoprime_iff_coprime.2 <|
    (hℓ.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hM) (by omega))).symm.pow_right a
  exact hcop.mem_of_zpow_mem (by rw [zpow_natCast]; exact ⟨_, hχc⟩) (by rw [zpow_natCast, h]; exact one_mem _)

/-- The existence theorem for characters whose order is a power of the characteristic. -/
private theorem mem_range_ideleCharacter_of_pow_char_pow_eq_one (p : ℕ) [Fact p.Prime] [CharP F p] {a : ℕ}
    {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) (h : χ ^ p ^ a = 1) :
    χ ∈ (ideleCharacter (k := k) (F := F)).range := by
  induction a generalizing χ with
  | zero =>
    rw [pow_zero, pow_one] at h
    exact h ▸ one_mem _
  | succ a ih =>
    -- by induction `χ ^ p` belongs to a character of the Weil group, and this character is a power `d ^ p`
    obtain ⟨c, hc⟩ := ih (χ := χ ^ p) (fun a ↦ by rw [pow_apply, hχ, one_pow]) (by rw [← pow_mul, ← pow_succ', h])
    obtain ⟨d, rfl⟩ := WeilGroup.exists_pow_eq_of_charP p c
    -- so `(χ * d⁻¹) ^ p = 1`
    obtain ⟨a, ha⟩ := exists_ideleCharacter_artinSchreierCharacter_eq (k := k) p (χ := χ * (ideleCharacter d)⁻¹)
      (fun a ↦ by rw [mul_apply, inv_apply, hχ, ideleCharacter_rational, inv_one, one_mul])
      (by rw [mul_pow, inv_pow, ← map_pow, hc, mul_inv_cancel])
    exact ⟨artinSchreierCharacter k F p (.ofAdd a) * d, by rw [map_mul, ha, inv_mul_cancel_right]⟩

/-! ### The existence theorem (step 7) -/

/-- The existence theorem for characters of finite order. -/
private theorem mem_range_ideleCharacter_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {χ : Idele k F →ₜ* ℂˣ}
    (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) (h : χ ^ n = 1) :
    χ ∈ (ideleCharacter (k := k) (F := F)).range := by
  have : Finite k := IsGlobalFunctionField.finite F
  -- let `n = ℓ ^ a * m`, where the prime `ℓ` does not divide `m`: it is enough to treat all characters `χ ^ m`
  refine mem_of_forall_prime_exists_pow_mem fun ℓ hℓ ↦ ?_
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.ne_one
  have hχm (a : Fˣ) : (χ ^ m) (Idele.rational k a) = 1 := by rw [pow_apply, hχ, one_pow]
  have hm' : (χ ^ m) ^ ℓ ^ a = 1 := by rw [← pow_mul, mul_comm, h]
  refine ⟨m, hm, ?_⟩
  by_cases hℓk : ℓ ∣ Nat.card k
  · have := Fact.mk hℓ
    have : CharP F ℓ := by
      let _ := Fintype.ofFinite k
      have h₀ : (ℓ : k) = 0 := by
        by_contra h₀
        exact not_isUnit_prime_of_dvd_card (Nat.card_eq_fintype_card (α := k) ▸ hℓk) (isUnit_iff_ne_zero.2 h₀)
      exact (CharP.charP_iff_prime_eq_zero hℓ).2 (by rw [← map_natCast (algebraMap k F), h₀, map_zero])
    exact mem_range_ideleCharacter_of_pow_char_pow_eq_one ℓ hχm hm'
  · exact mem_range_ideleCharacter_of_pow_pow_eq_one_of_not_dvd hℓ hℓk hχm hm'

/-- **The existence theorem of global class field theory**: every continuous character of the ideles that is trivial on
`Fˣ` belongs to a continuous character of the Weil group. -/
theorem exists_ideleCharacter_eq {χ : Idele k F →ₜ* ℂˣ} (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) :
    ∃ c : WeilGroup k F →ₜ* ℂˣ, ideleCharacter c = χ := by
  obtain ⟨z, h⟩ := exists_isOfFinOrder_mul_ideleCharacter_degreeCharacter hχ
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨c, hc⟩ := mem_range_ideleCharacter_of_pow_eq_one hn.ne'
    (fun a ↦ by rw [mul_apply, hχ, ideleCharacter_rational, one_mul]) h
  exact ⟨c * (WeilGroup.degreeCharacter k F z)⁻¹, by rw [map_mul, map_inv, hc, mul_inv_cancel_right]⟩

/-- **The existence theorem for characters of finite order**: every continuous character of the ideles that is trivial
on `Fˣ` and has finite order belongs to exactly one continuous character of the absolute Galois group of `F`. The
normalization is geometric: if the character `f` of the Galois group is unramified at a place, then the value of the
character of the ideles at a uniformizer is the value of `f` at a geometric Frobenius element. -/
theorem existsUnique_ideleCharacter_comp_toGalois_eq {χ : Idele k F →ₜ* ℂˣ}
    (hχ : ∀ a : Fˣ, χ (Idele.rational k a) = 1) (h : IsOfFinOrder χ) :
    ∃! f : Field.absoluteGaloisGroup F →ₜ* ℂˣ,
      ideleCharacter (f.comp ⟨WeilGroup.toGalois k F, WeilGroup.continuous_toGalois k F⟩) = χ := by
  obtain ⟨c, rfl⟩ := exists_ideleCharacter_eq hχ
  obtain ⟨f, hf⟩ := WeilGroup.isOfFinOrder_iff_exists_apply_toGalois_eq.1
    (ideleCharacter_injective.isOfFinOrder_iff.1 h)
  refine ⟨f, congrArg ideleCharacter (ContinuousMonoidHom.ext hf), fun g hg ↦ ?_⟩
  -- the Weil group is dense in the absolute Galois group, so `f` is determined by its restriction
  exact DFunLike.coe_injective <| WeilGroup.denseRange_toGalois.equalizer (map_continuous g) (map_continuous f) <|
    funext fun w ↦ (DFunLike.congr_fun (ideleCharacter_injective hg) w).trans (hf w).symm

variable (k F) in
/-- **The characters of the group of idele classes**: the continuous characters of the ideles that are trivial on
`Fˣ`. -/
def ideleClassCharacters : Subgroup (Idele k F →ₜ* ℂˣ) where
  carrier := {χ | ∀ a : Fˣ, χ (Idele.rational k a) = 1}
  one_mem' _ := rfl
  mul_mem' hχ hψ a := by rw [mul_apply, hχ, hψ, one_mul]
  inv_mem' hχ a := by rw [inv_apply, hχ, inv_one]

/-- The characters of the group of idele classes are the characters of the ideles that are trivial on `Fˣ`. -/
theorem mem_ideleClassCharacters_iff {χ : Idele k F →ₜ* ℂˣ} :
    χ ∈ ideleClassCharacters k F ↔ ∀ a : Fˣ, χ (Idele.rational k a) = 1 := Iff.rfl

variable (k F) in
/-- **Global class field theory** for characters: the continuous characters of the Weil group correspond to the
continuous characters of the ideles that are trivial on `Fˣ`. The normalization is geometric: at a place where the
character `c` of the Weil group is unramified, the value of the corresponding character at a uniformizer is the value of
`c` at a geometric Frobenius element. -/
noncomputable def ideleCharacterEquiv : (WeilGroup k F →ₜ* ℂˣ) ≃* ideleClassCharacters k F :=
  .ofBijective (ideleCharacter.codRestrict _ ideleCharacter_rational)
    ⟨fun _ _ h ↦ ideleCharacter_injective (congrArg Subtype.val h),
      fun χ ↦ (exists_ideleCharacter_eq χ.2).imp fun _ ↦ Subtype.ext⟩

/-- The bijection of global class field theory sends a character of the Weil group to its character of the ideles. -/
@[simp]
theorem coe_ideleCharacterEquiv (c : WeilGroup k F →ₜ* ℂˣ) :
    (ideleCharacterEquiv k F c : Idele k F →ₜ* ℂˣ) = ideleCharacter c := rfl

/-- The inverse of the bijection of global class field theory sends a character `χ` of the group of idele classes to the
character of the Weil group that belongs to `χ`. -/
@[simp]
theorem ideleCharacter_ideleCharacterEquiv_symm (χ : ideleClassCharacters k F) :
    ideleCharacter ((ideleCharacterEquiv k F).symm χ) = χ :=
  congrArg Subtype.val ((ideleCharacterEquiv k F).apply_symm_apply χ)

end Functoriality
