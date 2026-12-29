/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import Functoriality.Group.DiagonalizableLift.Infinitesimal
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.Algebra.Coalgebra.Convolution.Ideal
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian

/-!
# Homomorphisms from diagonalizable groups over complete rings

Let `R → κ` be a surjective homomorphism of rings with the kernel `I`, for example the residue field of a local ring,
let `G = Spec H` be an affine group over `R`, and let `D(M)` be the diagonalizable group with the character group `M`.
This file compares the homomorphisms `D(M) → G` over `R` with those over `κ`. Cocharacters are the case `M = ℤ`, and
`Functoriality.Group.LiftCocharacter` states the results for them.

The coordinate ring of `D(M)` is the group algebra `R[M]`. So a homomorphism `D(M) → G` over `R` is a homomorphism of
bialgebras `ψ : H →ₐc[R] MonoidAlgebra R M`, and its base change to `κ`, which we call its reduction, is
`ψ.monoidAlgebraBaseChange κ`.

## Main results

Let `R` be complete for `I` and `G` smooth.

* `exists_monoidAlgebraBaseChange_eq`: every homomorphism `D(M) → G` over `κ` lifts to a homomorphism over `R`, if `R`
  is noetherian.
* `exists_comp_pointConjugationBialgEquiv_eq`: two homomorphisms with the same reduction are conjugate by an element of
  the kernel of `G(R) → G(κ)`.

The other results are rigidity statements. They need no smoothness.

* `eq_unitBialgHom_comp_counitBialgHom_of_monoidAlgebraBaseChange_eq`: a homomorphism with a trivial reduction is
  trivial, if `R` is separated for `I`.
* `monoidAlgebraBaseChange_injective_of_isCocomm`: if `G` is commutative, then homomorphisms with the same reduction are
  equal.
* `isCentralPoint_monoidAlgebraBaseChange_iff_of_surjective`: a homomorphism is central if and only if its reduction is
  central, if `H` is separated for `I`.
* `surjective_of_monoidAlgebraBaseChange_surjective`: a homomorphism whose reduction is a closed immersion is a closed
  immersion, if `I` is contained in the Jacobson radical of `R`.
* `bijective_of_monoidAlgebraBaseChange_bijective`: a homomorphism whose reduction is an isomorphism is an isomorphism,
  if moreover `H` is separated for `I`. So a smooth group over a complete noetherian ring is diagonalizable if its
  reduction is, with the same condition on `H` (`exists_bialgEquiv_monoidAlgebraBaseChange_eq`).

The condition that `H` is separated for `I`, so `⋂ n, I ^ n • H = 0`, holds if `H` is a noetherian domain
(`isHausdorff_of_isDomain`), for example if `R` is a discrete valuation ring and `G` is smooth with a geometrically
connected generic fibre. It cannot be omitted, because the reduction does not see components of `G` without points over
`κ`. For example, let `R` be a discrete valuation ring with the residue field `κ`, and let `C` be the constant group
`ℤ/2` over `R` without the closed point of the component of `1`. This is a smooth affine group with a trivial reduction.
So the trivial homomorphism `D(1) → C` is an isomorphism over `κ`, but not over `R`. Let `C` act on `𝔾ₘ` by inversion.
Then the inclusion of `𝔾ₘ` in the semidirect product with `C` is central over `κ`, but not over `R`.

## The proofs

A homomorphism `f : D(M) → G` over an `R`-algebra `S` is a point of `G` over `S[M]`, as in
`Functoriality.Group.DiagonalizableLift.Infinitesimal`. For a character `m` let `p m : H → S` be the linear map that
takes the coefficient at `m` of the values of `f`. The equation `f (x * y) = f x * f y` says that the `p m` are
orthogonal idempotents for the convolution product (`IsHomPoint.coeffHom_mul_coeffHom`).

* *Existence and conjugacy.* We lift step by step over the rings `R ⧸ I ^ (n + 1)`, where the kernels have square zero.
  For the conjugating elements the limit exists because `R` is complete. For the homomorphisms it is only clear that
  there is a limit with values in the completion of `R[M]`. To see that its values lie in `R[M]`, let `h` be an element
  of `H`, let `W` be a finitely generated subcomodule of `H` that contains `h`, and let `N ⊆ H` be a finitely generated
  submodule with `Δ W ⊆ W ⊗ N`. For almost all `m` the map `p m` vanishes on `N` modulo `I`. Since `p m` is idempotent,
  it then maps `W` into all powers of `I`, so `p m h = 0`.
* *Trivial homomorphisms.* If the reduction is trivial, then for `m ≠ 1` the values of `p m` lie in `I`. Since `p m` is
  idempotent, they lie in all powers of `I`.
* *Central homomorphisms.* Conjugation by `f` is an action of `D(M)` on `G`, so a grading of `H` by `M`. If the
  reduction is central, then for `m ≠ 1` the projector to the part of degree `m` has values in `I • H`, hence in all
  `I ^ n • H`. So `H` is the part of degree `1`.
* *Isomorphisms.* The image of `ψ : H → R[M]` contains the homogeneous parts of its elements. So `ψ` is surjective if
  this is true modulo the Jacobson radical. Then `ψ` has a linear section, and the projector to the kernel of `ψ` along
  its image vanishes by the same argument as before.

## References

* [SGA3] M. Demazure, A. Grothendieck, *Schémas en groupes*, Exposé IX, Théorème 3.6 for lifts over nilpotent
  thickenings and §7 for the passage to the limit.
-/

@[expose] public section

open TauCeti WithConv
open scoped TensorProduct

namespace Functoriality

namespace DiagonalizableLift

variable {R S S' H K L M : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
  [CommRing H] [HopfAlgebra R H] [CommGroup K] [CommGroup L] [CommGroup M]

/-! ### The coefficients of a homomorphism -/

/-- The coefficients at the character `m` of the values of a point of `G` over `S[M]`. -/
private noncomputable def coeffHom (f : WithConv (H →ₐ[R] MonoidAlgebra S M)) (m : M) : WithConv (H →ₗ[R] S) :=
  toConv { toFun h := (f.ofConv h).coeff m, map_add' _ _ := by simp, map_smul' _ _ := by simp }

/-- The values of `coeffHom`. -/
private theorem coeffHom_apply (f : WithConv (H →ₐ[R] MonoidAlgebra S M)) (m : M) (h : H) :
    (coeffHom f m).ofConv h = (f.ofConv h).coeff m := rfl

variable (R) in
/-- The coefficients of `p ⊗ q` in `S[M × M]`. -/
private theorem coeff_mapDomain_inl_mul_mapDomain_inr (p q : MonoidAlgebra S M) (m n : M) :
    (MonoidAlgebra.mapDomainAlgHom R S (MonoidHom.inl M M) p *
      MonoidAlgebra.mapDomainAlgHom R S (MonoidHom.inr M M) q).coeff (m, n) = p.coeff m * q.coeff n := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p p' hp hp' =>
    rw [map_add, add_mul, MonoidAlgebra.coeff_add, add_apply, hp, hp', MonoidAlgebra.coeff_add, add_apply, add_mul]
  | single k r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q q' hq hq' =>
      rw [map_add, mul_add, MonoidAlgebra.coeff_add, add_apply, hq, hq', MonoidAlgebra.coeff_add, add_apply, mul_add]
    | single l s => by_cases hk : k = m <;> by_cases hl : l = n <;> simp [MonoidAlgebra.single_mul_single, hk, hl]

variable (R) in
/-- The coefficients of the image of `p` under the diagonal `S[M] → S[M × M]`. -/
private theorem coeff_mapDomain_diag [DecidableEq M] (p : MonoidAlgebra S M) (m n : M) :
    (MonoidAlgebra.mapDomainAlgHom R S (diag M) p).coeff (m, n) = if m = n then p.coeff m else 0 := by
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective (f := diag M) (fun _ _ h ↦ congrArg Prod.fst h) _ m
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨x, hx⟩
    exact h ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))

namespace IsHomPoint

variable {f g : WithConv (H →ₐ[R] MonoidAlgebra S M)}

/-- The coefficients of a homomorphism are orthogonal idempotents for the convolution product. -/
private theorem coeffHom_mul_coeffHom [DecidableEq M] (hf : IsHomPoint f) (m n : M) :
    coeffHom f m * coeffHom f n = if m = n then coeffHom f m else 0 := by
  refine ofConv_injective (LinearMap.ext fun h ↦ ?_)
  -- compare the coefficients at `(m, n)` of the two sides of `f (x * y) = f x * f y`
  have h₁ := congr((($hf).ofConv h).coeff (m, n))
  rw [push_apply, coeff_mapDomain_diag, AlgHom.convMul_apply] at h₁
  have h₂ : (coeffHom f m * coeffHom f n).ofConv h = if m = n then (f.ofConv h).coeff m else 0 := by
    rw [h₁, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := R) h with
    | tmul a b => simpa [coeffHom_apply] using (coeff_mapDomain_inl_mul_mapDomain_inr R _ _ _ _).symm
    | add a b ha hb => simp [ha, hb]
  rw [h₂]
  split_ifs <;> rfl

/-- If all values of a coefficient of a homomorphism lie in `J`, then they lie in all powers of `J`. -/
private theorem coeff_mem_pow (hf : IsHomPoint f) {J : Ideal S} {m : M} (h : ∀ a : H, (f.ofConv a).coeff m ∈ J)
    (n : ℕ) (a : H) : (f.ofConv a).coeff m ∈ J ^ n := by
  classical
  have h' : IsIdempotentElem (coeffHom f m) := by simp [IsIdempotentElem, hf.coeffHom_mul_coeffHom]
  refine Ideal.pow_le_pow_right n.le_succ ?_
  rw [← coeffHom_apply, ← h'.pow_succ_eq n]
  exact LinearMap.convPow_apply_mem_ideal_pow h (n + 1) a

/-- **Local finiteness.** For each `h` in `H` there is a finitely generated module `N ⊆ H` such that a coefficient of a
homomorphism vanishes at `h` if its values on `N` lie in a nilpotent ideal. -/
private theorem exists_fg_forall_coeff_eq_zero [IsNoetherianRing R] [Module.Flat R H] (h : H) :
    ∃ N : Submodule R H, N.FG ∧ ∀ {S : Type*} [CommRing S] [Algebra R S] {f : WithConv (H →ₐ[R] MonoidAlgebra S M)},
      IsHomPoint f → ∀ {J : Ideal S}, IsNilpotent J → ∀ {m : M}, (∀ a ∈ N, (f.ofConv a).coeff m ∈ J) →
        (f.ofConv h).coeff m = 0 := by
  classical
  -- a finite subcomodule `W` that contains `h`, and a finite submodule `N` with `Δ W ⊆ W ⊗ N`
  obtain ⟨W, hW, hhW⟩ := Subcomodule.exists_finite_subcomodule_mem_of_flat (R := R) (C := H) h
  have : Module.Finite R W := hW
  obtain ⟨N, hN, hWN⟩ := Subcomodule.exists_finite_coact_mem_range_lTensor (R := R) (C := H) (M := W)
  refine ⟨N.toSubmodule, Module.Finite.iff_fg.1 hN, fun {S} _ _ f hf J ⟨n, hn⟩ m hJ ↦ ?_⟩
  -- the coefficient `p` satisfies `p a = ∑ p a₁ * p a₂`, so `p W ⊆ J ^ n` implies `p W ⊆ J ^ (n + 1)`
  suffices hW : ∀ n, ∀ a ∈ W, (f.ofConv a).coeff m ∈ J ^ n by simpa [hn] using hW n h hhW
  have hm : coeffHom f m * coeffHom f m = coeffHom f m := by simp [hf.coeffHom_mul_coeffHom]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    obtain ⟨x, hx⟩ := hWN ⟨a, ha⟩
    have hx' : TensorProduct.map (SMulMemClass.subtype W) N.toSubmodule.subtype x = Coalgebra.comul (R := R) a := by
      rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hx]
      exact W.subtype_rTensor_coact ⟨a, ha⟩
    rw [← coeffHom_apply, ← hm, LinearMap.convMul_apply, ← hx', pow_succ]
    clear hx hx'
    induction x with
    | tmul b c => exact Ideal.mul_mem_mul (ih b b.2) (hJ c c.2)
    | add x y hx hy => simpa using add_mem hx hy

end IsHomPoint

/-! ### Passage to the limit -/

/-- The reduction map `R ⧸ I ^ (n + 2) → R ⧸ I ^ (n + 1)`. -/
private abbrev transition (I : Ideal R) (n : ℕ) : R ⧸ I ^ (n + 1 + 1) →ₐ[R] R ⧸ I ^ (n + 1) :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (n + 1).le_succ)

/-- Compatible residue classes modulo the powers of `I` come from an element if `R` is complete for `I`. -/
private theorem exists_forall_mk_eq {I : Ideal R} [IsAdicComplete I R] {a : ∀ n : ℕ, R ⧸ I ^ (n + 1)}
    (ha : ∀ n, transition I n (a (n + 1)) = a n) : ∃ r : R, ∀ n, Ideal.Quotient.mkₐ R (I ^ (n + 1)) r = a n := by
  choose b hb using fun n ↦ Ideal.Quotient.mk_surjective (a n)
  have hb' (n : ℕ) : b n - b (n + 1) ∈ I ^ (n + 1) := by
    rw [← Ideal.Quotient.eq, hb, ← ha, ← hb (n + 1)]
    rfl
  obtain ⟨r, hr⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance (f := b) fun {m n} h ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih => simpa using add_mem ih (Ideal.pow_le_pow_right (h.trans n.le_succ) (hb' n))
  refine ⟨r, fun n ↦ ?_⟩
  have := hr (n + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  rw [← hb n]
  exact (Ideal.Quotient.eq.2 (by simpa using add_mem (hb' n) this)).symm

/-- An element of `R[K]` is determined by its reductions modulo the powers of `I` if `R` is separated for `I`. -/
private theorem eq_of_forall_mapAlgHom_eq (I : Ideal R) [IsHausdorff I R] {p q : MonoidAlgebra R K}
    (h : ∀ n : ℕ, MonoidAlgebra.mapAlgHom K (Ideal.Quotient.mkₐ R (I ^ (n + 1))) p =
      MonoidAlgebra.mapAlgHom K (Ideal.Quotient.mkₐ R (I ^ (n + 1))) q) : p = q := by
  ext k
  refine (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ ?_
  have h' : Ideal.Quotient.mk (I ^ (n + 1)) (p.coeff k) = Ideal.Quotient.mk _ (q.coeff k) := by
    simpa using congr(($(h n)).coeff k)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.1 h')

/-- A point of `G` over `R[K]` is determined by its reductions modulo the powers of `I` if `R` is separated for `I`. -/
private theorem eq_of_forall_coeffMap_eq (I : Ideal R) [IsHausdorff I R] {f g : WithConv (H →ₐ[R] MonoidAlgebra R K)}
    (h : ∀ n : ℕ, coeffMap K (Ideal.Quotient.mkₐ R (I ^ (n + 1))) f =
      coeffMap K (Ideal.Quotient.mkₐ R (I ^ (n + 1))) g) : f = g :=
  ofConv_injective (AlgHom.ext fun a ↦ eq_of_forall_mapAlgHom_eq I fun n ↦ by simpa using congr(($(h n)).ofConv a))

/-- An algebra homomorphism whose values lie in the image of an injective homomorphism `q` factors through `q`. -/
private theorem exists_comp_eq_of_injective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] {q : B →ₐ[R] C} (hq : Function.Injective q) {F : A →ₐ[R] C}
    (hF : ∀ a, ∃ b, q b = F a) : ∃ g : A →ₐ[R] B, ∀ a, q (g a) = F a :=
  ⟨(AlgEquiv.ofInjective q hq).symm.toAlgHom.comp (F.codRestrict q.range hF),
    fun a ↦ congrArg Subtype.val ((AlgEquiv.ofInjective q hq).apply_symm_apply ⟨F a, hF a⟩)⟩

/-- A compatible sequence of points of `G` over the rings `R ⧸ I ^ (n + 1)` comes from a point over `R`. -/
private theorem exists_forall_mapValue_mkₐ_eq {I : Ideal R} [IsAdicComplete I R]
    {x : ∀ n : ℕ, WithConv (H →ₐ[R] R ⧸ I ^ (n + 1))}
    (hx : ∀ n, AlgHom.mapValue (transition I n) (x (n + 1)) = x n) :
    ∃ y : WithConv (H →ₐ[R] R), ∀ n, AlgHom.mapValue (Ideal.Quotient.mkₐ R (I ^ (n + 1))) y = x n := by
  let q : R →ₐ[R] ∀ n : ℕ, R ⧸ I ^ (n + 1) := AlgHom.pi fun n ↦ Ideal.Quotient.mkₐ R (I ^ (n + 1))
  have hq : Function.Injective q := fun a b h ↦ (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.1 (congrFun h n))
  obtain ⟨y, hy⟩ := exists_comp_eq_of_injective hq (F := AlgHom.pi fun n ↦ (x n).ofConv) fun a ↦
    (exists_forall_mk_eq (a := fun n ↦ (x n).ofConv a) fun n ↦ by
      simpa [AlgHom.mapValue_apply] using congr(($(hx n)).ofConv a)).imp fun r hr ↦ funext hr
  refine ⟨toConv y, fun n ↦ ofConv_injective (AlgHom.ext fun a ↦ ?_)⟩
  simpa [AlgHom.mapValue_apply, q] using congrFun (hy a) n

/-- **Passage to the limit.** Let `R` be a noetherian ring that is complete for `I`, and let `H` be a flat Hopf algebra
over `R`. Then a compatible sequence of homomorphisms over the rings `R ⧸ I ^ (n + 1)` comes from a homomorphism over
`R`. -/
private theorem exists_forall_coeffMap_eq [IsNoetherianRing R] [Module.Flat R H] {I : Ideal R} [IsAdicComplete I R]
    {f : ∀ n : ℕ, WithConv (H →ₐ[R] MonoidAlgebra (R ⧸ I ^ (n + 1)) M)} (hf : ∀ n, IsHomPoint (f n))
    (hf' : ∀ n, coeffMap M (transition I n) (f (n + 1)) = f n) :
    ∃ g : WithConv (H →ₐ[R] MonoidAlgebra R M),
      IsHomPoint g ∧ ∀ n, coeffMap M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) g = f n := by
  classical
  -- the coefficients of the values at `a` are compatible
  have hc (n : ℕ) (a : H) (m : M) :
      transition I n (((f (n + 1)).ofConv a).coeff m) = ((f n).ofConv a).coeff m := by
    simpa using congr((($(hf' n)).ofConv a).coeff m)
  have hle (n : ℕ) : I ^ (n + 1) ≤ I ^ (0 + 1) := Ideal.pow_le_pow_right (Nat.succ_le_succ n.zero_le)
  have hc₀ (n : ℕ) (a : H) (m : M) :
      Ideal.Quotient.factorₐ R (hle n) (((f n).ofConv a).coeff m) = ((f 0).ofConv a).coeff m := by
    induction n with
    | zero => rw [Ideal.Quotient.factorₐ_refl, AlgHom.id_apply]
    | succ n ih => rw [← ih, ← hc n, ← AlgHom.comp_apply, Ideal.Quotient.factorₐ_comp]
  -- outside a finite set of characters all these coefficients vanish
  have hfin (a : H) : ∃ F : Finset M, ∀ m ∉ F, ∀ n, ((f n).ofConv a).coeff m = 0 := by
    obtain ⟨N, ⟨s, rfl⟩, hN⟩ := IsHomPoint.exists_fg_forall_coeff_eq_zero (R := R) (M := M) a
    refine ⟨s.biUnion fun b ↦ ((f 0).ofConv b).coeff.support, fun m hm n ↦ ?_⟩
    simp only [Finset.mem_biUnion, Finsupp.mem_support_iff, not_exists, not_and, not_not] at hm
    -- the coefficients at `m` of the values of `f n` on `N` lie in `I`
    refine hN (hf n) (J := RingHom.ker (Ideal.Quotient.factor (hle n))) ⟨n + 1, ?_⟩ fun b hb ↦ (hc₀ n b m).trans ?_
    · rw [Ideal.Quotient.factor_ker, zero_add, pow_one, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
    · induction hb using Submodule.span_induction with
      | mem b hb => exact hm b hb
      | zero => simp
      | add b c _ _ hb hc => simp [hb, hc]
      | smul r b _ hb => simp [hb]
  -- so the values of the `f n` at `a` are the reductions of an element of `R[M]`
  have hlim (a : H) : ∃ p : MonoidAlgebra R M, ∀ n,
      MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) p = (f n).ofConv a := by
    obtain ⟨F, hF⟩ := hfin a
    choose r hr using fun m ↦ exists_forall_mk_eq (I := I) (a := fun n ↦ ((f n).ofConv a).coeff m) fun n ↦ hc n a m
    refine ⟨.ofCoeff (Finsupp.onFinset F (fun m ↦ if m ∈ F then r m else 0) fun m hm ↦ ?_), fun n ↦ ?_⟩
    · by_contra h
      simp [h] at hm
    · ext m
      by_cases hm : m ∈ F
      · simpa [hm] using hr m n
      · simp [hm, hF m hm n]
  -- the embedding of `R[M]` into the product of the `(R ⧸ I ^ (n + 1))[M]`
  let q : MonoidAlgebra R M →ₐ[R] ∀ n : ℕ, MonoidAlgebra (R ⧸ I ^ (n + 1)) M :=
    AlgHom.pi fun n ↦ MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ R (I ^ (n + 1)))
  have hq : Function.Injective q := fun _ _ h ↦ eq_of_forall_mapAlgHom_eq I fun n ↦ congrFun h n
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective hq (F := AlgHom.pi fun n ↦ (f n).ofConv) fun a ↦
    (hlim a).imp fun p hp ↦ funext hp
  replace hg (n : ℕ) : coeffMap M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) (toConv g) = f n :=
    ofConv_injective (AlgHom.ext fun a ↦ (coeffMap_apply _ _ a).trans (congrFun (hg a) n))
  refine ⟨toConv g, eq_of_forall_coeffMap_eq I fun n ↦ ?_, hg⟩
  rw [map_mul, coeffMap_push, coeffMap_push, coeffMap_push, hg]
  exact hf n

/-! ### Lifting and conjugacy over complete rings -/

/-- The reduction map `R ⧸ I ^ (n + 2) → R ⧸ I ^ (n + 1)` is surjective. -/
private theorem transition_surjective (I : Ideal R) (n : ℕ) : Function.Surjective (transition I n) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (n + 1).le_succ)

/-- The kernel of the reduction map `R ⧸ I ^ (n + 2) → R ⧸ I ^ (n + 1)` has square zero. -/
private theorem ker_transition_mul_self (I : Ideal R) (n : ℕ) :
    RingHom.ker (transition I n : R ⧸ I ^ (n + 1 + 1) →+* R ⧸ I ^ (n + 1)) *
      RingHom.ker (transition I n : R ⧸ I ^ (n + 1 + 1) →+* R ⧸ I ^ (n + 1)) = ⊥ := by
  rw [Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, ← Ideal.map_mul, ← pow_add, Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by lia)

namespace IsHomPoint

/-- **Existence of lifts**, for homomorphisms as points. -/
private theorem exists_coeffMap_ofId_eq [IsNoetherianRing R] [Module.Flat R H] [Algebra.FormallySmooth R H]
    {κ : Type*} [CommRing κ] [Algebra R κ] (hκ : Function.Surjective (algebraMap R κ))
    [IsAdicComplete (RingHom.ker (algebraMap R κ)) R] {f : WithConv (H →ₐ[R] MonoidAlgebra κ M)} (hf : IsHomPoint f) :
    ∃ g : WithConv (H →ₐ[R] MonoidAlgebra R M), IsHomPoint g ∧ coeffMap M (Algebra.ofId R κ) g = f := by
  let I := RingHom.ker (algebraMap R κ)
  -- a lift over `R ⧸ I ^ (0 + 1)`, which is isomorphic to `κ`
  let σ₀ : R ⧸ I ^ (0 + 1) →ₐ[R] κ := Ideal.Quotient.liftₐ _ (Algebra.ofId R κ) fun a ha ↦ by simpa [I] using ha
  have hσ₀ : Function.Surjective σ₀ := fun x ↦ (hκ x).imp' (Ideal.Quotient.mk _) fun _ h ↦ h
  have hσ₀' : RingHom.ker (σ₀ : R ⧸ I ^ (0 + 1) →+* κ) = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : algebraMap R κ r = 0 := hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [I] using hr)
  obtain ⟨f₀, hf₀, hf₀'⟩ := hf.exists_coeffMap_eq hσ₀ (by rw [hσ₀', Ideal.bot_mul])
  -- lift it step by step
  have h (n : ℕ) (x : {f : WithConv (H →ₐ[R] MonoidAlgebra (R ⧸ I ^ (n + 1)) M) // IsHomPoint f}) :
      ∃ y : {f : WithConv (H →ₐ[R] MonoidAlgebra (R ⧸ I ^ (n + 1 + 1)) M) // IsHomPoint f},
        coeffMap M (transition I n) y.1 = x := by
    obtain ⟨g, hg, hg'⟩ := x.2.exists_coeffMap_eq (transition_surjective I n) (ker_transition_mul_self I n)
    exact ⟨⟨g, hg⟩, hg'⟩
  choose F hF using h
  let f' (n : ℕ) : {f : WithConv (H →ₐ[R] MonoidAlgebra (R ⧸ I ^ (n + 1)) M) // IsHomPoint f} :=
    n.rec ⟨f₀, hf₀⟩ F
  obtain ⟨g, hg, hg'⟩ := exists_forall_coeffMap_eq (I := I) (f := fun n ↦ (f' n).1) (fun n ↦ (f' n).2)
    fun n ↦ hF n (f' n)
  refine ⟨g, hg, ?_⟩
  have : Algebra.ofId R κ = σ₀.comp (Ideal.Quotient.mkₐ R (I ^ (0 + 1))) := Algebra.ext_id_iff.2 (by simp)
  rw [this, ← coeffMap_coeffMap, hg']
  exact hf₀'

/-- **Conjugacy of lifts**, for homomorphisms as points. Let `R` be complete for `I`. If two homomorphisms `D(M) → G`
over `R` agree modulo `I`, then they are conjugate by a point of `G` over `R` that is trivial modulo `I`. -/
private theorem exists_conj_of_coeff_sub_mem [Algebra.FormallySmooth R H] {I : Ideal R} [IsAdicComplete I R]
    {f g : WithConv (H →ₐ[R] MonoidAlgebra R M)} (hf : IsHomPoint f) (hg : IsHomPoint g)
    (h : ∀ a m, (f.ofConv a).coeff m - (g.ofConv a).coeff m ∈ I) :
    ∃ y ∈ HopfAlgebra.congruenceSubgroup R H I, constHom M y * f * (constHom M y)⁻¹ = g := by
  -- the points modulo `I ^ (n + 1)` that conjugate the reduction of `f` to the reduction of `g`
  let X (n : ℕ) := {x : WithConv (H →ₐ[R] R ⧸ I ^ (n + 1)) //
    constHom M x * coeffMap M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) f * (constHom M x)⁻¹ =
      coeffMap M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) g}
  -- lift such a point step by step, starting with the neutral element
  have hstep (n : ℕ) (x : X n) : ∃ y : X (n + 1), AlgHom.mapValue (transition I n) y.1 = x.1 := by
    obtain ⟨y, hy, hy'⟩ := (hf.coeffMap (Ideal.Quotient.mkₐ R (I ^ (n + 1 + 1)))).exists_conj_eq
      (transition_surjective I n) (ker_transition_mul_self I n) (hg.coeffMap (Ideal.Quotient.mkₐ R (I ^ (n + 1 + 1))))
      (x := x.1) (by rw [coeffMap_coeffMap, coeffMap_coeffMap, Ideal.Quotient.factorₐ_comp_mk]; exact x.2)
    exact ⟨⟨y, hy'⟩, hy⟩
  choose F hF using hstep
  have h₀ : coeffMap M (Ideal.Quotient.mkₐ R (I ^ (0 + 1))) f = coeffMap M (Ideal.Quotient.mkₐ R (I ^ (0 + 1))) g := by
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    ext m
    simpa [Ideal.Quotient.eq] using h a m
  let x (n : ℕ) : X n := n.rec ⟨1, by rw [map_one, one_mul, inv_one, mul_one, h₀]⟩ F
  obtain ⟨y, hy⟩ := exists_forall_mapValue_mkₐ_eq (I := I) (x := fun n ↦ (x n).1) fun n ↦ hF n (x n)
  refine ⟨y, ?_, eq_of_forall_coeffMap_eq I fun n ↦ ?_⟩
  · have := HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one.2 (hy 0)
    rwa [zero_add, pow_one] at this
  · rw [map_mul, map_mul, map_inv, coeffMap_constHom, hy]
    exact (x n).2

end IsHomPoint

/-! ### Homomorphisms that are trivial or central modulo an ideal -/

/-- A point over `S[M]` whose coefficients at the nontrivial characters vanish is constant. -/
private theorem push_one_of_coeff_eq_zero {f : WithConv (H →ₐ[R] MonoidAlgebra S M)}
    (h : ∀ a, ∀ m ≠ 1, (f.ofConv a).coeff m = 0) : push (1 : M →* M) f = f := by
  classical
  refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
  have ha : f.ofConv a = .single 1 ((f.ofConv a).coeff 1) := by
    ext m
    by_cases hm : m = 1
    · simp [hm]
    · simp [h a m hm, Ne.symm hm]
  rw [push_apply, ha]
  simp

/-- A homomorphism is trivial if its coefficients at the nontrivial characters lie in `I` and the ring is separated
for `I`. -/
private theorem IsHomPoint.eq_one_of_coeff_mem {f : WithConv (H →ₐ[R] MonoidAlgebra S M)} (hf : IsHomPoint f)
    (I : Ideal S) [IsHausdorff I S] (h : ∀ a, ∀ m ≠ 1, (f.ofConv a).coeff m ∈ I) : f = 1 := by
  refine (push_one_of_coeff_eq_zero fun a m hm ↦ ?_).symm.trans hf.push_one
  refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact hf.coeff_mem_pow (fun a ↦ h a m hm) n a

/-- The point `(t, x) ↦ f t * x * (f t)⁻¹` of `G` over `H[M]`, the coordinate ring of `D(M) × G`. -/
private noncomputable def conjPoint (f : WithConv (H →ₐ[R] MonoidAlgebra R M)) :
    WithConv (H →ₐ[R] MonoidAlgebra H M) :=
  coeffMap M (Algebra.ofId R H) f * constHom M (toConv (AlgHom.id R H)) * (coeffMap M (Algebra.ofId R H) f)⁻¹

/-- The algebra homomorphism `H[M] → H[M × M]` of the morphism `(s, t, x) ↦ (s, f t * x * (f t)⁻¹)`. -/
private noncomputable def conjSubst (f : WithConv (H →ₐ[R] MonoidAlgebra R M)) :
    MonoidAlgebra H M →ₐ[R] MonoidAlgebra H (M × M) :=
  MonoidAlgebra.liftNCAlgHom ((MonoidAlgebra.mapDomainAlgHom R H (MonoidHom.inr M M)).comp (conjPoint f).ofConv)
    ((MonoidAlgebra.of H (M × M)).comp (MonoidHom.inl M M)) fun _ _ ↦ .all _ _

/-- The values of `conjSubst` on monomials. -/
private theorem conjSubst_single (f : WithConv (H →ₐ[R] MonoidAlgebra R M)) (m : M) (a : H) :
    conjSubst f (.single m a) = MonoidAlgebra.mapDomainAlgHom R H (MonoidHom.inl M M) (.single m 1) *
      MonoidAlgebra.mapDomainAlgHom R H (MonoidHom.inr M M) ((conjPoint f).ofConv a) := by
  simp [conjSubst, mul_comm]

/-- The coefficients of the values of `conjSubst`. -/
private theorem coeff_conjSubst (f : WithConv (H →ₐ[R] MonoidAlgebra R M)) (p : MonoidAlgebra H M) (m n : M) :
    (conjSubst f p).coeff (m, n) = ((conjPoint f).ofConv (p.coeff m)).coeff n := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, MonoidAlgebra.coeff_add, add_apply, hp, hq]; simp
  | single k a =>
    rw [conjSubst_single, coeff_mapDomain_inl_mul_mapDomain_inr]
    by_cases hk : k = m <;> simp [hk]

/-- Conjugation by `f` is an action of `D(M)`: if one substitutes `f t * x * (f t)⁻¹` for `x` in `f s * x * (f s)⁻¹`,
then the result is `f (s * t) * x * (f (s * t))⁻¹`. -/
private theorem IsHomPoint.mapValue_conjSubst {f : WithConv (H →ₐ[R] MonoidAlgebra R M)} (hf : IsHomPoint f) :
    AlgHom.mapValue (conjSubst f) (conjPoint f) = push (diag M) (conjPoint f) := by
  have h₁ : AlgHom.mapValue (conjSubst f) (coeffMap M (Algebra.ofId R H) f) =
      push (MonoidHom.inl M M) (coeffMap M (Algebra.ofId R H) f) := by
    have : (conjSubst f).comp (MonoidAlgebra.mapAlgHom M (Algebra.ofId R H)) =
        (MonoidAlgebra.mapDomainAlgHom R H (MonoidHom.inl M M)).comp
          (MonoidAlgebra.mapAlgHom M (Algebra.ofId R H)) := by
      ext m
      simp [conjSubst_single, MonoidAlgebra.one_def]
    rw [push, coeffMap, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, this]
  have h₂ : AlgHom.mapValue (conjSubst f) (constHom M (toConv (AlgHom.id R H))) =
      push (MonoidHom.inr M M) (conjPoint f) := by
    refine ofConv_injective (AlgHom.ext fun a ↦ ?_)
    simp [AlgHom.mapValue_apply, conjSubst_single, ← MonoidAlgebra.one_def]
  have hf' := hf.coeffMap (Algebra.ofId R H)
  rw [IsHomPoint] at hf'
  nth_rw 1 [conjPoint]
  rw [map_mul, map_mul, map_inv, h₁, h₂, conjPoint]
  simp only [map_mul, map_inv, push_constHom, hf']
  group

/-- The coefficient at `m` of the conjugation by `f`, an endomorphism of `H`, is idempotent. -/
private theorem IsHomPoint.coeff_conjPoint {f : WithConv (H →ₐ[R] MonoidAlgebra R M)} (hf : IsHomPoint f) (m : M)
    (a : H) :
    ((conjPoint f).ofConv (((conjPoint f).ofConv a).coeff m)).coeff m = ((conjPoint f).ofConv a).coeff m := by
  classical
  have h : conjSubst f ((conjPoint f).ofConv a) =
      MonoidAlgebra.mapDomainAlgHom R H (diag M) ((conjPoint f).ofConv a) := by
    simpa [AlgHom.mapValue_apply] using congr(($hf.mapValue_conjSubst).ofConv a)
  rw [← coeff_conjSubst, h, coeff_mapDomain_diag, ite_eq_left rfl]

/-- An idempotent endomorphism of `V` with values in `I • V` vanishes if `V` is separated for `I`. -/
private theorem eq_zero_of_apply_apply_eq {V : Type*} [AddCommGroup V] [Module R V] (I : Ideal R) [IsHausdorff I V]
    {q : V →ₗ[R] V} (hq : ∀ v, q (q v) = q v) (h : ∀ v, q v ∈ I • (⊤ : Submodule R V)) : q = 0 := by
  have h' (n : ℕ) : LinearMap.range q ≤ I ^ n • (⊤ : Submodule R V) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro _ ⟨v, rfl⟩
      rw [← hq, pow_succ', mul_smul]
      refine smul_mono_right I ih ?_
      rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem (h v)
  exact LinearMap.ext fun v ↦ IsHausdorff.haus (I := I) inferInstance _ fun n ↦ SModEq.zero.2 (h' n ⟨v, rfl⟩)

/-- If conjugation by `f` is trivial modulo `I` and `H` is separated for `I`, then conjugation by `f` is trivial. -/
private theorem IsHomPoint.conjPoint_eq {f : WithConv (H →ₐ[R] MonoidAlgebra R M)} (hf : IsHomPoint f)
    (I : Ideal R) [IsHausdorff I H] (h : ∀ a, ∀ m ≠ 1, ((conjPoint f).ofConv a).coeff m ∈ I • (⊤ : Submodule R H)) :
    conjPoint f = constHom M (toConv (AlgHom.id R H)) := by
  have h₀ (a : H) (m : M) (hm : m ≠ 1) : ((conjPoint f).ofConv a).coeff m = 0 :=
    LinearMap.congr_fun (eq_zero_of_apply_apply_eq I (q := (coeffHom (conjPoint f) m).ofConv)
      (hf.coeff_conjPoint m) fun a ↦ h a m hm) a
  rw [← push_one_of_coeff_eq_zero h₀, conjPoint, map_mul, map_mul, map_inv, (hf.coeffMap _).push_one, push_constHom,
    one_mul, inv_one, mul_one]

/-- A homomorphism is central if and only if conjugation by it is trivial. -/
private theorem isCentralPoint_iff {f : WithConv (H →ₐ[R] MonoidAlgebra R M)} :
    HopfAlgebra.IsCentralPoint f ↔
      Commute (coeffMap M (Algebra.ofId R H) f) (constHom M (toConv (AlgHom.id R H))) := by
  refine ⟨fun h ↦ h.commute_mapValue _ _, fun h ↦ (HopfAlgebra.isCentralPoint_def f).2 fun B _ _ φ x ↦ ?_⟩
  -- the homomorphism `H[M] → B` of the points `φ` of `D(M)` and `x` of `G`
  let Φ : MonoidAlgebra H M →ₐ[R] B :=
    MonoidAlgebra.liftNCAlgHom x.ofConv ((φ : MonoidAlgebra R M →* B).comp (MonoidAlgebra.of R M)) fun _ _ ↦ .all _ _
  have h₁ : Φ.comp (MonoidAlgebra.mapAlgHom M (Algebra.ofId R H)) = φ := by
    ext m
    simp [Φ]
  have h₂ : Φ.comp MonoidAlgebra.singleOneAlgHom = x.ofConv := by
    ext a
    simp [Φ, ← MonoidAlgebra.one_def]
  have h' := h.map (AlgHom.mapValue (H := H) Φ)
  rwa [coeffMap, constHom, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, h₁, h₂, AlgHom.mapValue_apply x.ofConv,
    AlgHom.comp_id] at h'

/-! ### Homomorphisms of bialgebras -/

/-- A homomorphism of bialgebras `H → R[M]` is a homomorphism `D(M) → G`. -/
private theorem isHomPoint_toConv (φ : H →ₐc[R] MonoidAlgebra R M) :
    IsHomPoint (toConv (φ : H →ₐ[R] MonoidAlgebra R M)) := by
  have h : toConv (MonoidAlgebra.mapDomainAlgHom R R (diag M)) =
      toConv (MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inl M M)) *
        toConv (MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inr M M)) := by
    refine ofConv_injective (MonoidAlgebra.algHom_ext (fun m ↦ ?_) (by ext))
    exact Eq.trans (by simp [MonoidAlgebra.single_mul_single]) (MonoidAlgebra.convMul_algHom_single_one _ _ m).symm
  have h' := congrArg (BialgHom.mapDomain φ) h
  rw [map_mul] at h'
  simpa only [IsHomPoint, push, AlgHom.mapValue_apply, BialgHom.mapDomain_apply] using h'

open Bialgebra Algebra.TensorProduct in
/-- A homomorphism `D(M) → G` comes from a homomorphism of bialgebras. -/
private theorem IsHomPoint.exists_bialgHom_eq {f : WithConv (H →ₐ[R] MonoidAlgebra R M)} (hf : IsHomPoint f) :
    ∃ ψ : H →ₐc[R] MonoidAlgebra R M, ∀ a, ψ a = f.ofConv a := by
  refine ⟨.ofAlgHom f.ofConv ?_ ?_, fun a ↦ rfl⟩
  · -- the value of `f` at the neutral element is the neutral element
    have h := congrArg (AlgHom.mapValue (counitAlgHom R (MonoidAlgebra R (M × M)))) hf
    have h' (α : M →* M × M) : (counitAlgHom R (MonoidAlgebra R (M × M))).comp (MonoidAlgebra.mapDomainAlgHom R R α) =
        counitAlgHom R (MonoidAlgebra R M) := by
      ext
      simp
    simp only [push, map_mul, AlgHom.mapValue_mapValue, h', left_eq_mul] at h
    simpa [AlgHom.mapValue_apply, AlgHom.convOne_def] using congrArg ofConv h
  · -- the equation `f (x * y) = f x * f y` in terms of the comultiplication of `R[M]`
    let θ : MonoidAlgebra R (M × M) →ₐ[R] MonoidAlgebra R M ⊗[R] MonoidAlgebra R M :=
      (TauCeti.MonoidAlgebra.prodTensorBialgEquiv R (G := M) (H := M)).toBialgHom.toAlgHom
    have h₁ : θ.comp (MonoidAlgebra.mapDomainAlgHom R R (diag M)) = comulAlgHom R _ := by
      ext
      simp [θ]
    have h₂ : θ.comp (MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inl M M)) = includeLeft := by
      ext
      simp [θ, MonoidAlgebra.one_def]
    have h₃ : θ.comp (MonoidAlgebra.mapDomainAlgHom R R (MonoidHom.inr M M)) = includeRight := by
      ext
      simp [θ, MonoidAlgebra.one_def]
    have hθ := congrArg (AlgHom.mapValue θ) hf
    rw [push, push, push, map_mul, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue,
      h₁, h₂, h₃, AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hθ
    have h := AlgHom.toConv_comp_comulAlgHom (map f.ofConv f.ofConv)
    rw [map_comp_includeLeft, map_comp_includeRight] at h
    exact congrArg ofConv (h.trans hθ.symm)

/-- A point over an `S`-algebra `T` is a homomorphism over `S` if and only if it is a homomorphism over `R`. -/
private theorem isHomPoint_baseChangePointsMulEquiv_symm_iff {T : Type*} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] {f : WithConv (S ⊗[R] H →ₐ[S] MonoidAlgebra T M)} :
    IsHomPoint ((AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := MonoidAlgebra T M)).symm f) ↔
      IsHomPoint f := by
  have h {K : Type _} [CommGroup K] (α : M →* K) :
      push α (AlgHom.baseChangePointsMulEquiv.symm f) = AlgHom.baseChangePointsMulEquiv.symm (push α f) :=
    (AlgHom.baseChangePointsMulEquiv_symm_mapValue (MonoidAlgebra.mapDomainAlgHom S T α) f).symm
  rw [IsHomPoint, IsHomPoint, h, h, h, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

end DiagonalizableLift

/-! ### Lifts and their conjugacy -/

open DiagonalizableLift

variable {R κ H M : Type*} [CommRing R] [CommRing κ] [Algebra R κ] [CommRing H] [HopfAlgebra R H] [CommGroup M]

variable (κ) in
/-- The point of the base change of a homomorphism. -/
private theorem coeffMap_ofId_toConv (ψ : H →ₐc[R] MonoidAlgebra R M) :
    coeffMap M (Algebra.ofId R κ) (toConv (ψ : H →ₐ[R] MonoidAlgebra R M)) =
      AlgHom.baseChangePointsMulEquiv.symm (toConv (ψ.monoidAlgebraBaseChange κ : κ ⊗[R] H →ₐ[κ] MonoidAlgebra κ M)) :=
  ofConv_injective (AlgHom.ext fun h ↦ by simp)

/-- **Homomorphisms from diagonalizable groups lift.** Let `R` be a noetherian ring that is complete for the kernel of
the surjective homomorphism `R → κ`, and let `G = Spec H` be a smooth affine group over `R`. Then every homomorphism
`D(M) → G` over `κ` is the reduction of a homomorphism over `R`. -/
theorem exists_monoidAlgebraBaseChange_eq [IsNoetherianRing R] [Module.Flat R H] [Algebra.FormallySmooth R H]
    [IsAdicComplete (RingHom.ker (algebraMap R κ)) R] (hκ : Function.Surjective (algebraMap R κ))
    (φ : κ ⊗[R] H →ₐc[κ] MonoidAlgebra κ M) : ∃ ψ : H →ₐc[R] MonoidAlgebra R M, ψ.monoidAlgebraBaseChange κ = φ := by
  have hφ := isHomPoint_baseChangePointsMulEquiv_symm_iff.2 (isHomPoint_toConv φ)
  obtain ⟨g, hg, hg'⟩ := hφ.exists_coeffMap_ofId_eq hκ
  obtain ⟨ψ, hψ⟩ := hg.exists_bialgHom_eq
  refine ⟨ψ, BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))⟩
  simpa [hψ] using congr(($hg').ofConv h)

/-- The coefficients of two homomorphisms with the same reduction are congruent. -/
private theorem coeff_sub_coeff_mem {ψ ψ' : H →ₐc[R] MonoidAlgebra R M}
    (h : ψ.monoidAlgebraBaseChange κ = ψ'.monoidAlgebraBaseChange κ) (a : H) (m : M) :
    (ψ a).coeff m - (ψ' a).coeff m ∈ RingHom.ker (algebraMap R κ) := by
  have := congr(($h (1 ⊗ₜ a)).coeff m)
  simpa [RingHom.mem_ker, sub_eq_zero, Algebra.ofId_apply] using this

/-- **Lifts are conjugate.** Let `R` be complete for the kernel `I` of the homomorphism `R → κ`, and let `G = Spec H` be
a smooth affine group over `R`. If two homomorphisms `ψ` and `ψ'` from `D(M)` to `G` have the same reduction, then
`ψ' = g ψ g⁻¹` for an element `g` of `G(R)` that is trivial modulo `I`. -/
theorem exists_comp_pointConjugationBialgEquiv_eq [Algebra.FormallySmooth R H]
    [IsAdicComplete (RingHom.ker (algebraMap R κ)) R] {ψ ψ' : H →ₐc[R] MonoidAlgebra R M}
    (h : ψ.monoidAlgebraBaseChange κ = ψ'.monoidAlgebraBaseChange κ) :
    ∃ g ∈ HopfAlgebra.congruenceSubgroup R H (RingHom.ker (algebraMap R κ)),
      ψ.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom = ψ' := by
  obtain ⟨g, hg, hg'⟩ := (isHomPoint_toConv ψ).exists_conj_of_coeff_sub_mem (isHomPoint_toConv ψ')
    (coeff_sub_coeff_mem h)
  refine ⟨g, hg, BialgHom.coe_toAlgHom_injective (toConv_injective ?_)⟩
  refine (HopfAlgebra.toConv_comp_pointConjugationBialgEquiv ψ g).trans (Eq.trans ?_ hg')
  rw [constHom, Subsingleton.elim (Algebra.ofId R (MonoidAlgebra R M)) MonoidAlgebra.singleOneAlgHom]

/-! ### Rigidity -/

/-- **A homomorphism with a trivial reduction is trivial**, if `R` is separated for the kernel of `R → κ`. -/
theorem eq_unitBialgHom_comp_counitBialgHom_of_monoidAlgebraBaseChange_eq
    [IsHausdorff (RingHom.ker (algebraMap R κ)) R] {ψ : H →ₐc[R] MonoidAlgebra R M}
    (h : ψ.monoidAlgebraBaseChange κ =
      (Bialgebra.unitBialgHom κ (MonoidAlgebra κ M)).comp (Bialgebra.counitBialgHom κ (κ ⊗[R] H))) :
    ψ = (Bialgebra.unitBialgHom R (MonoidAlgebra R M)).comp (Bialgebra.counitBialgHom R H) := by
  rw [← BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom] at h
  refine BialgHom.coe_toAlgHom_injective (toConv_injective ?_)
  refine (isHomPoint_toConv ψ).eq_one_of_coeff_mem (RingHom.ker (algebraMap R κ)) fun a m hm ↦ ?_
  simpa [MonoidAlgebra.coe_algebraMap, Ne.symm hm] using coeff_sub_coeff_mem h a m

/-- **Homomorphisms to a commutative group are determined by their reductions**, if `R` is separated for the kernel of
`R → κ`. -/
theorem monoidAlgebraBaseChange_injective_of_isCocomm [Coalgebra.IsCocomm R H]
    [IsHausdorff (RingHom.ker (algebraMap R κ)) R] :
    Function.Injective fun ψ : H →ₐc[R] MonoidAlgebra R M ↦ ψ.monoidAlgebraBaseChange κ := by
  intro ψ ψ' (h : ψ.monoidAlgebraBaseChange κ = ψ'.monoidAlgebraBaseChange κ)
  -- the quotient of the two homomorphisms is a homomorphism with a trivial reduction
  refine BialgHom.coe_toAlgHom_injective (toConv_injective (mul_inv_eq_one.1 ?_))
  refine ((isHomPoint_toConv ψ).mul_inv (isHomPoint_toConv ψ')).eq_one_of_coeff_mem (RingHom.ker (algebraMap R κ))
    fun a m hm ↦ ?_
  have h' : coeffMap M (Algebra.ofId R κ) (toConv (ψ : H →ₐ[R] MonoidAlgebra R M) *
      (toConv (ψ' : H →ₐ[R] MonoidAlgebra R M))⁻¹) = 1 := by
    rw [map_mul, map_inv, coeffMap_ofId_toConv, coeffMap_ofId_toConv, h, mul_inv_cancel]
  have := congr((($h').ofConv a).coeff m)
  rw [coeffMap_apply, MonoidAlgebra.coeff_mapAlgHom] at this
  exact this.trans (by simp [AlgHom.convOne_def, Algebra.ofId_apply, MonoidAlgebra.coe_algebraMap, Ne.symm hm])

/-- An element of `V` whose image in `κ ⊗ V` vanishes lies in `I • V`, where `I` is the kernel of `R → κ`. -/
private theorem mem_smul_top_of_one_tmul_eq_zero {V : Type*} [AddCommGroup V] [Module R V]
    (hκ : Function.Surjective (algebraMap R κ)) {v : V} (hv : (1 : κ) ⊗ₜ[R] v = 0) :
    v ∈ RingHom.ker (algebraMap R κ) • (⊤ : Submodule R V) := by
  let e : (R ⧸ RingHom.ker (algebraMap R κ)) ≃ₐ[R] κ :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R κ) hκ
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, TensorProduct.mk_apply]
  apply (e.toLinearEquiv.rTensor V).injective
  simpa using hv

/-- **A homomorphism is central if and only if its reduction is central**, if the coordinate ring `H` of the group is
separated for the kernel of the surjective homomorphism `R → κ`. This condition holds if `H` is a noetherian domain
(`isHausdorff_of_isDomain`). -/
theorem isCentralPoint_monoidAlgebraBaseChange_iff_of_surjective [IsHausdorff (RingHom.ker (algebraMap R κ)) H]
    (hκ : Function.Surjective (algebraMap R κ)) {ψ : H →ₐc[R] MonoidAlgebra R M} :
    HopfAlgebra.IsCentralPoint (toConv (ψ.monoidAlgebraBaseChange κ).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv ψ.toAlgHom) := by
  rw [← HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff, ← coeffMap_ofId_toConv]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapValue _⟩
  let f : WithConv (H →ₐ[R] MonoidAlgebra R M) := toConv ψ.toAlgHom
  let ι : H →ₐ[R] κ ⊗[R] H := Algebra.TensorProduct.includeRight
  -- conjugation by `ψ` is trivial over `κ ⊗ H`
  have h₁ : coeffMap M ι (conjPoint f) = constHom M (toConv ι) := by
    have h₂ : coeffMap M (Algebra.TensorProduct.includeLeft : κ →ₐ[R] κ ⊗[R] H) (coeffMap M (Algebra.ofId R κ) f) =
        coeffMap M ι (coeffMap M (Algebra.ofId R H) f) := by
      rw [coeffMap_coeffMap, coeffMap_coeffMap, Subsingleton.elim (AlgHom.comp _ (Algebra.ofId R κ))]
    have h₃ : AlgHom.mapValue ι (toConv (AlgHom.id R H)) = toConv ι := by simp [AlgHom.mapValue_apply]
    rw [conjPoint, map_mul, map_mul, map_inv, coeffMap_constHom, h₃, ← h₂]
    exact mul_inv_eq_iff_eq_mul.2 (h.commute_mapValue _ _)
  -- so the coefficients of the conjugation by `ψ` at the characters `m ≠ 1` have values in `I • H`
  refine isCentralPoint_iff.2 (mul_inv_eq_iff_eq_mul.1 ((isHomPoint_toConv ψ).conjPoint_eq
    (RingHom.ker (algebraMap R κ)) fun a m hm ↦ mem_smul_top_of_one_tmul_eq_zero hκ ?_))
  simpa [ι, Ne.symm hm] using congr((($h₁).ofConv a).coeff m)

/-- The image of a homomorphism of bialgebras `ψ : H → R[M]` contains the homogeneous parts of its elements. -/
private theorem exists_apply_eq_single (ψ : H →ₐc[R] MonoidAlgebra R M) (a : H) (m : M) :
    ∃ b, ψ b = .single m ((ψ a).coeff m) := by
  classical
  let f : WithConv (H →ₐ[R] MonoidAlgebra R M) := toConv ψ.toAlgHom
  let b := TensorProduct.rid R H ((coeffHom f m).ofConv.lTensor H (Coalgebra.comul (R := R) a))
  refine ⟨b, ?_⟩
  ext k
  have h : (coeffHom f k * coeffHom f m).ofConv a = (ψ b).coeff k := by
    rw [LinearMap.convMul_apply]
    change _ = (coeffHom f k).ofConv b
    simp only [b]
    induction Coalgebra.comul (R := R) a with
    | tmul c d => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← h, (isHomPoint_toConv ψ).coeffHom_mul_coeffHom]
  by_cases hk : k = m
  · subst hk
    simp [coeffHom_apply]
  · simp [hk]

/-- **A homomorphism whose reduction is a closed immersion is a closed immersion**, if the kernel of the surjective
homomorphism `R → κ` is contained in the Jacobson radical of `R`. -/
theorem surjective_of_monoidAlgebraBaseChange_surjective (hκ : Function.Surjective (algebraMap R κ))
    (hR : RingHom.ker (algebraMap R κ) ≤ Ring.jacobson R) {ψ : H →ₐc[R] MonoidAlgebra R M}
    (h : Function.Surjective (ψ.monoidAlgebraBaseChange κ)) : Function.Surjective ψ := by
  suffices h' : ∀ m, ∃ b, ψ b = .single m 1 by
    intro p
    induction p using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero ψ⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add ψ a b⟩
    | single m r =>
      obtain ⟨b, hb⟩ := h' m
      exact ⟨r • b, by rw [map_smul, hb]; simp⟩
  intro m
  -- an element whose image is congruent to `m`
  obtain ⟨x, hx⟩ := h (.single m 1)
  obtain ⟨a, rfl⟩ := Algebra.TensorProduct.includeRight_surjective H hκ x
  -- the coefficient at `m` of its image is a unit
  have ha : IsUnit ((ψ a).coeff m) := by
    have h₁ : algebraMap R κ ((ψ a).coeff m) = 1 := by simpa [Algebra.ofId_apply] using congr(($hx).coeff m)
    have h₂ : (ψ a).coeff m - 1 ∈ RingHom.ker (algebraMap R κ) := by simp [RingHom.mem_ker, h₁]
    simpa using Ring.mem_jacobson_iff.1 (hR h₂) 1
  obtain ⟨b, hb⟩ := exists_apply_eq_single ψ a m
  exact ⟨(↑ha.unit⁻¹ : R) • b, by rw [map_smul, hb]; simp⟩

/-- **A homomorphism whose reduction is an isomorphism is an isomorphism**, if the kernel of the surjective homomorphism
`R → κ` is contained in the Jacobson radical of `R` and the coordinate ring `H` of the group is separated for it. -/
theorem bijective_of_monoidAlgebraBaseChange_bijective [IsHausdorff (RingHom.ker (algebraMap R κ)) H]
    (hκ : Function.Surjective (algebraMap R κ)) (hR : RingHom.ker (algebraMap R κ) ≤ Ring.jacobson R)
    {ψ : H →ₐc[R] MonoidAlgebra R M} (h : Function.Bijective (ψ.monoidAlgebraBaseChange κ)) :
    Function.Bijective ψ := by
  have hψ := surjective_of_monoidAlgebraBaseChange_surjective hκ hR h.2
  refine ⟨?_, hψ⟩
  -- the projector `q` to the kernel of `ψ` along the image of a linear section
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (ψ : H →ₗ[R] MonoidAlgebra R M) LinearMap.id hψ
  replace hs (p : MonoidAlgebra R M) : ψ (s p) = p := LinearMap.congr_fun hs p
  let q : H →ₗ[R] H := LinearMap.id - s ∘ₗ (ψ : H →ₗ[R] MonoidAlgebra R M)
  have hq (a : H) : ψ (q a) = 0 := by simp [q, hs]
  have hq₀ : q = 0 := eq_zero_of_apply_apply_eq (RingHom.ker (algebraMap R κ)) (fun a ↦ by simp [q, hs]) fun a ↦
    mem_smul_top_of_one_tmul_eq_zero hκ (h.1 (by simp [hq]))
  refine (injective_iff_map_eq_zero ψ).2 fun a ha ↦ ?_
  simpa [q, ha] using LinearMap.congr_fun hq₀ a

/-- **A smooth group with a diagonalizable reduction is diagonalizable.** Let `R` be a noetherian ring that is complete
for the kernel `I` of the surjective homomorphism `R → κ`, and let `G = Spec H` be a smooth affine group over `R` whose
coordinate ring is separated for `I`. Then every isomorphism `D(M) ≃ G` over `κ` lifts to an isomorphism over `R`. -/
theorem exists_bialgEquiv_monoidAlgebraBaseChange_eq [IsNoetherianRing R] [Module.Flat R H] [Algebra.FormallySmooth R H]
    [IsAdicComplete (RingHom.ker (algebraMap R κ)) R] [IsHausdorff (RingHom.ker (algebraMap R κ)) H]
    (hκ : Function.Surjective (algebraMap R κ)) (e : κ ⊗[R] H ≃ₐc[κ] MonoidAlgebra κ M) :
    ∃ e' : H ≃ₐc[R] MonoidAlgebra R M, e'.toBialgHom.monoidAlgebraBaseChange κ = e.toBialgHom := by
  obtain ⟨ψ, hψ⟩ := exists_monoidAlgebraBaseChange_eq hκ e.toBialgHom
  have h : Function.Bijective (ψ.monoidAlgebraBaseChange κ) := by
    rw [hψ]
    exact e.bijective
  exact ⟨.ofBijective ψ (bijective_of_monoidAlgebraBaseChange_bijective hκ (IsAdicComplete.le_jacobson _) h), hψ⟩

/-- The coordinate ring of an affine group over `R` is separated for every proper ideal of `R` if it is a noetherian
domain. -/
theorem isHausdorff_of_isDomain [IsNoetherianRing H] [IsDomain H] {I : Ideal R} (hI : I ≠ ⊤) : IsHausdorff I H := by
  -- the functions whose value at the neutral element lies in `I` form a proper ideal that contains `I`
  let J : Ideal H := I.comap (Bialgebra.counitAlgHom R H : H →+* R)
  have : IsHausdorff J H := .of_isDomain J (Ideal.comap_ne_top _ hI)
  exact .of_map (J := J) (Ideal.map_le_iff_le_comap.2 fun r hr ↦ by simpa [J] using hr)

end Functoriality
