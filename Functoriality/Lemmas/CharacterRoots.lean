/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FractionField
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Character
import TauCeti.Algebra.Bialgebra.GroupLike.Torsion
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Characters of a connected group and the centralizer of a cocharacter

Let `G = Spec A` be a smooth connected affine group over a field `k`, and let `λ` be a cocharacter of `G` over `k`. The
characters of `G` over `k` are the group-like elements of `A`. A character of `G` is determined by its restriction to
the centralizer `Z(λ)`, and it has an `n`-th root if its restriction has one.

## Main results

* `eq_one_of_sub_one_mem_leviDefiningHopfIdeal`: a character of `G` that is trivial on `Z(λ)` is trivial.
* `exists_pow_eq_of_sub_mem_leviDefiningHopfIdeal`: if a character `χ` of `G` is equal to `h ^ n` on `Z(λ)`, for a
  function `h` with `h(1) = 1` and `n ≠ 0`, then `χ` is the `n`-th power of a character of `G`.
* `isGroupLikeElem_of_pow`: a function `f` on `G` with `f(1) = 1` is a character if `f ^ n` is a character for some
  `n ≠ 0`.
* `groupLike_eq_of_pow_eq_pow`: the `n`-th root of a character is unique for `n ≠ 0`.

## The proof

The big cell `U(λ) × P(-λ)` is open and dense in `G`. A character is trivial on the unipotent group `U(λ)`, and on
`P(-λ)` it is the pullback of its restriction to `Z(λ)` along the limit homomorphism `P(-λ) → Z(λ)`. So the character
`χ` is the `n`-th power of a function on the big cell. This function extends to `G`, because `A` is integrally closed.
Finally, let `f` be a function on `G` such that `f(1) = 1` and `f ^ n` is a character. Then the function
`f(x y) / (f(x) f(y))` on `G × G` is a root of unity with the value `1` at the identity, so it is equal to `1`, because
`G × G` is integral. No assumption on the characteristic of `k` is needed.
-/

@[expose] public section

open TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace Functoriality

universe u

variable {k A : Type u} [Field k] [CommRing A]

/-- Let `R` be a domain over a field `k` with an augmentation `ε : R → k`. A root of unity `u` in `R` with `ε u = 1`
is equal to `1`. -/
private theorem eq_one_of_pow_eq_one_of_map_eq_one {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    (ε : R →ₐ[k] k) {u : R} {n : ℕ} (hn : n ≠ 0) (hu : u ^ n = 1) (h : ε u = 1) : u = 1 := by
  have hI : u - 1 ∈ RingHom.ker ε.toRingHom := (RingHom.mem_ker).2 (by simp [h])
  obtain ⟨p, hp⟩ := ExpChar.exists k
  cases hp with
  | zero => exact eq_one_of_pow_eq_one_of_sub_one_mem (by simpa [RingHom.mem_ker] using hn) hu hI
  | prime hp =>
    have : ExpChar k p := .prime hp
    have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    refine eq_one_of_pow_eq_one_of_sub_one_mem (n := m) ?_ ((ExpChar.pow_prime_pow_mul_eq_one_iff p a m u).1 hu) hI
    rwa [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero_iff k p]

variable [HopfAlgebra k A] [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)]

/-- For a smooth connected affine group `G` the product `G × G` is integral. -/
private theorem isDomain_tensorProduct_self : IsDomain (A ⊗[k] A) := by
  have h : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.of k A) := .of_connectedSpace k _
  have := (h.tensorProduct _ _ h).connectedSpace
  have : Algebra.Smooth k (A ⊗[k] A) := Algebra.Smooth.comp k A _
  have : IsReduced (A ⊗[k] A) := isReduced_of_smooth k _
  exact CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k (CommHopfAlgCat.of k (A ⊗[k] A))

/-- **Roots of characters are characters.** Let `f` be a function on a smooth connected affine group over a field, with
`f(1) = 1`. If `f ^ n` is a character for some `n ≠ 0`, then `f` is a character. -/
theorem isGroupLikeElem_of_pow {f : A} {n : ℕ} (hn : n ≠ 0) (hf : IsGroupLikeElem k (f ^ n))
    (h1 : Coalgebra.counit (R := k) f = 1) : IsGroupLikeElem k f := by
  refine ⟨h1, ?_⟩
  have := isDomain_tensorProduct_self (k := k) (A := A)
  -- the quotient of `Δ f` and `f ⊗ f` is a root of unity, because `f ^ n` is group-like
  let Δ := Bialgebra.comulAlgHom k A
  let ε : A ⊗[k] A →ₐ[k] k := (Algebra.TensorProduct.lmul' k).comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k A))
  have hpow : Δ f ^ n = (f ⊗ₜ[k] f) ^ n := by
    rw [← map_pow, Algebra.TensorProduct.tmul_pow]
    exact hf.comul_eq_tmul_self
  have hu : IsUnit (f ⊗ₜ[k] f) := by
    have hf' : IsUnit f := (isUnit_pow_iff hn).1 hf.isUnit
    simpa using (hf'.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)).mul
      (hf'.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A))
  obtain ⟨v, hv⟩ := hu
  have hεΔ : ε (Δ f) = 1 := (Coalgebra.mul'_map_counit_counit_comul f).trans h1
  have hεv : ε (v : A ⊗[k] A) = 1 := by
    rw [hv]; simp [ε, h1]
  have key := eq_one_of_pow_eq_one_of_map_eq_one ε (u := Δ f * ↑v⁻¹) hn (by
    rw [mul_pow, hpow, ← hv, ← mul_pow, Units.mul_inv, one_pow]) (by
    have : ε (↑v⁻¹ : A ⊗[k] A) = 1 := by
      have h := congrArg ε v.mul_inv
      rwa [map_mul, hεv, one_mul, map_one] at h
    rw [map_mul, hεΔ, this, one_mul])
  exact ((Units.mul_inv_eq_one).1 key).trans hv

variable (l : A →ₐc[k] LaurentPolynomial k)

omit [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)] in
/-- The restriction of a character to the big cell `U(λ) × P(-λ)` is the pullback of its restriction to the
centralizer of `λ`. -/
private theorem bigCellCoordinateMap_val (χ : GroupLike k A) :
    l.bigCellCoordinateMap χ.val = 1 ⊗ₜ l.oppositeCocharacter.parabolicLimitToLeviCoordinateMap.hom
      ((CommHopfAlgCat.mkQuotient (.of k A) (leviDefiningHopfIdeal l.oppositeCocharacter)).hom χ.val) := by
  let G := CommHopfAlgCat.of k A
  -- the restriction to a smaller closed subgroup in two steps
  have hle {I J : HopfIdeal k A} (h : I ≤ J) : (CommHopfAlgCat.quotientMapOfLe G h).hom.mapGroupLike
      ((CommHopfAlgCat.mkQuotient G I).hom.mapGroupLike χ) = (CommHopfAlgCat.mkQuotient G J).hom.mapGroupLike χ := by
    refine GroupLike.val_injective ?_
    rw [BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike,
      ← CommHopfAlgCat.comp_apply (CommHopfAlgCat.mkQuotient _ _), CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
  -- the character is trivial on the unipotent group, because it is trivial there as a character of `P(λ)`
  have h₁ := congrArg GroupLike.val <| (hle l.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal).symm.trans
    (l.mapGroupLike_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one _)
  rw [BialgHom.val_mapGroupLike, GroupLike.val_one] at h₁
  -- a character of `P(-λ)` is the pullback of its restriction to the centralizer
  have h₂ := congrArg GroupLike.val <|
    (l.oppositeCocharacter.mapGroupLike_parabolicLimitToLeviCoordinateMap_quotientMapOfLe
      ((CommHopfAlgCat.mkQuotient G (parabolicDefiningHopfIdeal l.oppositeCocharacter)).hom.mapGroupLike χ))
  rw [hle, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike] at h₂
  calc l.bigCellCoordinateMap χ.val
    _ = (CommHopfAlgCat.mkQuotient G l.unipotentDefiningHopfIdeal).hom χ.val ⊗ₜ
        (CommHopfAlgCat.mkQuotient G (parabolicDefiningHopfIdeal l.oppositeCocharacter)).hom χ.val := by
      refine (LinearMap.congr_fun l.bigCellCoordinateMap_toLinearMap χ.val).trans ?_
      rw [LinearMap.comp_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]
      rfl
    _ = _ := congrArg₂ (· ⊗ₜ ·) h₁ h₂.symm

/-- Restriction of functions to the big cell of a smooth connected group is injective. -/
private theorem bigCellCoordinateMap_injective : Function.Injective l.bigCellCoordinateMap := fun x y h ↦
  l.injective_map_unipotent_parabolic_oppositeCocharacter_comp_comul <|
    ((LinearMap.congr_fun l.bigCellCoordinateMap_toLinearMap x).symm.trans h).trans
      (LinearMap.congr_fun l.bigCellCoordinateMap_toLinearMap y)

omit [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)] in
/-- The value of a function at the identity, in terms of its restriction to the big cell. -/
private theorem lmul'_map_counit_bigCellCoordinateMap (x : A) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k _) (Bialgebra.counitAlgHom k _)
      (l.bigCellCoordinateMap x)) = Coalgebra.counit (R := k) x := by
  rw [← Coalgebra.mul'_map_counit_counit_comul x]
  refine (congrArg (fun z ↦ Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k _)
    (Bialgebra.counitAlgHom k _) z)) (LinearMap.congr_fun l.bigCellCoordinateMap_toLinearMap x)).trans ?_
  rw [LinearMap.comp_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **A character that is trivial on the centralizer of a cocharacter is trivial.** This holds for the characters of a
smooth connected affine group over a field. -/
theorem eq_one_of_sub_one_mem_leviDefiningHopfIdeal {χ : GroupLike k A} (hχ : χ.val - 1 ∈ leviDefiningHopfIdeal l) :
    χ = 1 := by
  rw [← leviDefiningHopfIdeal_oppositeCocharacter] at hχ
  refine GroupLike.val_injective (bigCellCoordinateMap_injective l ?_)
  rw [bigCellCoordinateMap_val, GroupLike.val_one, map_one]
  have h : (CommHopfAlgCat.mkQuotient (.of k A) (leviDefiningHopfIdeal l.oppositeCocharacter)).hom χ.val = 1 :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hχ
  rw [h, map_one]
  rfl

/-- **Roots of characters.** Let `χ` be a character of a smooth connected affine group over a field, and let `λ` be a
cocharacter of the group. If `χ` is equal to `h ^ n` on the centralizer of `λ`, for a function `h` with `h(1) = 1` and
`n ≠ 0`, then `χ` is the `n`-th power of a character of the group. -/
theorem exists_pow_eq_of_sub_mem_leviDefiningHopfIdeal {χ : GroupLike k A} {h : A} {n : ℕ} (hn : n ≠ 0)
    (h1 : Coalgebra.counit (R := k) h = 1) (hχ : h ^ n - χ.val ∈ leviDefiningHopfIdeal l) :
    ∃ χ₀ : GroupLike k A, χ₀ ^ n = χ := by
  rw [← leviDefiningHopfIdeal_oppositeCocharacter] at hχ
  let G := CommHopfAlgCat.of k A
  let L := leviDefiningHopfIdeal l.oppositeCocharacter
  let m := l.oppositeCocharacter.parabolicLimitToLeviCoordinateMap.hom ((CommHopfAlgCat.mkQuotient G L).hom h)
  -- on the big cell `U(λ) × P(-λ)` the character is the `n`-th power of the function `1 ⊗ m`
  have hm : ((1 : A ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗ₜ[k] m) ^ n = l.bigCellCoordinateMap χ.val := by
    have h' : (CommHopfAlgCat.mkQuotient G L).hom (h ^ n) = (CommHopfAlgCat.mkQuotient G L).hom χ.val :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hχ
    rw [Algebra.TensorProduct.tmul_pow, one_pow, bigCellCoordinateMap_val, ← h', map_pow, map_pow]
  -- so this function extends to the group
  obtain ⟨f, hf⟩ := l.mem_range_bigCellCoordinateMap_of_pow_mem_range hn ⟨χ.val, hm.symm⟩
  have hfn : f ^ n = χ.val := bigCellCoordinateMap_injective l (by
    rw [map_pow, ← hm]
    exact congrArg (· ^ n) hf)
  have hf' : l.bigCellCoordinateMap f = 1 ⊗ₜ m := hf
  refine ⟨⟨f, isGroupLikeElem_of_pow hn (hfn ▸ χ.isGroupLikeElem_val) ?_⟩, GroupLike.val_injective hfn⟩
  have hm1 : Coalgebra.counit (R := k) m = 1 :=
    (CoalgHomClass.counit_comp_apply _ _).trans ((CoalgHomClass.counit_comp_apply _ _).trans h1)
  rw [← lmul'_map_counit_bigCellCoordinateMap l, hf']
  simp [hm1]

/-- **Roots of characters are unique** on a smooth connected affine group over a field. -/
theorem groupLike_eq_of_pow_eq_pow {n : ℕ} (hn : n ≠ 0) {χ χ' : GroupLike k A} (h : χ ^ n = χ' ^ n) : χ = χ' :=
  have : IsReduced A := isReduced_of_smooth k A
  have := isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace k A
  (Commute.all χ χ').eq_of_pow_eq_pow hn h

end Functoriality
