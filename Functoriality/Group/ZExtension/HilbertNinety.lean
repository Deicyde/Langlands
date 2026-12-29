/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
import TauCeti.RingTheory.Flat.Amitsur.Unit
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# Hilbert's theorem 90 over semilocal rings, and rational points of quotients

Let `1 → N → E → M → 1` be a short exact sequence of affine groups over a field (or a ring) `F`, and let `R` be an
`F`-algebra. A point of `M(R)` lifts to `E(C)` for some faithfully flat `R`-algebra `C`. The two pull-backs of such a
lift to `C ⊗[R] C` differ by a point `n` of `N`, which satisfies a cocycle condition over `C ⊗[R] C ⊗[R] C`. If `n` is
the coboundary of a point of `N(C)`, then the lift can be corrected so that it comes from a point of `E(R)`. So
`E(R) → M(R)` is surjective if all these cocycles are coboundaries (`mapDomain_surjective_of_isShortExact`).

This holds when `N` is the Weil restriction `R_{B/F} 𝔾ₘ` of the multiplicative group along a finite projective
`F`-algebra `B` and `R` has only finitely many maximal ideals, for example when `R` is a field or a local ring. Then a
cocycle is a unit of `B ⊗[F] (C ⊗[R] C)`, that is, a unit cocycle for the faithfully flat extension
`B ⊗[F] R → B ⊗[F] C`, and `B ⊗[F] R` has again only finitely many maximal ideals. This is Shapiro's lemma: the problem
for `R_{B/F} 𝔾ₘ` over `R` is the problem for `𝔾ₘ` over `B ⊗[F] R`. For a ring with finitely many maximal ideals, unit
cocycles are coboundaries (`exists_unit_mul_eq_of_cocycle`): TauCeti solves the problem near every maximal ideal, and
the Chinese remainder theorem combines the solutions. This is Hilbert's theorem 90 in the form that every line bundle
on a semilocal scheme is trivial.

The extensions `C` are faithfully flat and not Galois extensions. So there is no need to find a lift over a separable
extension first, and the same proof applies to local rings. The case of the local rings of `M` itself gives sections of
`E → M` on a Zariski covering of `M`, from which `Functoriality/Group/ZExtension/Adele.lean` obtains the surjectivity on
adelic points.

## Main definitions and results

* `exists_unit_mul_eq_of_cocycle`: unit cocycles for a faithfully flat extension of a semilocal ring.
* `IsDescentCocycle`, `IsDescentCoboundary`: cocycles of an affine group for an extension `R → C`, and the cocycles
  that are trivial.
* `IsDescentCocycle.isDescentCoboundary_weilRestriction`: cocycles of `R_{B/F} 𝔾ₘ` over a semilocal ring are
  coboundaries.
* `mapDomain_surjective_of_isShortExact`: the criterion for the surjectivity on `R`-valued points.
* `mapDomain_surjective_of_isShortExact_weilRestriction`: extensions by `R_{B/F} 𝔾ₘ` are surjective on `R`-valued
  points, for semilocal `R`.

## References

* W. C. Waterhouse, *Introduction to affine group schemes*, Chapters 17 and 18.
-/

@[expose] public section

open Algebra.TensorProduct CategoryTheory TauCeti TauCeti.Algebra.WeilRestriction TauCeti.CommHopfAlgCat TensorProduct
  WithConv
open scoped LaurentPolynomial

namespace Functoriality

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- **Hilbert 90 over a semilocal ring.** Let `R → S` be faithfully flat, where `R` has only finitely many maximal
ideals. If a unit `u` of `S ⊗[R] S` satisfies the cocycle condition `u₁₂ * u₂₃ = u₁₃`, then there is a unit `m` of `S`
with `u * (1 ⊗ m) = m ⊗ 1`. -/
theorem exists_unit_mul_eq_of_cocycle [Finite (MaximalSpectrum R)] {u : S ⊗[R] S} (hu : IsUnit u)
    (h : Algebra.TensorProduct.map (.id R S) includeLeft u * includeRight u =
      Algebra.TensorProduct.map (.id R S) (includeRight : S →ₐ[R] S ⊗[R] S) u) :
    ∃ m : Sˣ, u * (1 ⊗ₜ (m : S)) = (m : S) ⊗ₜ 1 := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  -- local solutions at the maximal ideals
  have hloc (x : MaximalSpectrum R) : ∃ f ∉ x.asIdeal, ∃ m n : S, m * n = algebraMap R S f ∧
      u * (1 ⊗ₜ m) = m ⊗ₜ 1 ∧ u * (n ⊗ₜ 1) = 1 ⊗ₜ n := by
    obtain ⟨f, hf, m, n, hmn, hm⟩ := TauCeti.Amitsur.exists_notMem_and_mul_eq_algebraMap hu h x.isMaximal.ne_top
    refine ⟨f * f, fun hff ↦ ?_, m, n * algebraMap R S f, ?_, hm, ?_⟩
    · exact hf ((x.isMaximal.isPrime.mem_or_mem hff).elim id id)
    · rw [← mul_assoc, hmn, map_mul]
    · have h1 : (n * algebraMap R S f) ⊗ₜ[R] (1 : S) = n ⊗ₜ (m * n) := by
        rw [hmn, mul_comm, ← Algebra.smul_def, smul_tmul, Algebra.algebraMap_eq_smul_one]
      have h2 : (1 : S) ⊗ₜ[R] (n * algebraMap R S f) = (m * n) ⊗ₜ n := by
        rw [hmn, mul_comm, ← Algebra.smul_def, ← smul_tmul, Algebra.algebraMap_eq_smul_one]
      have h3 : n ⊗ₜ[R] (m * n) = (1 ⊗ₜ m) * (n ⊗ₜ n) := by simp
      rw [h1, h2, h3, ← mul_assoc, hm]
      simp
  choose f hf m n hmn hm hn using hloc
  -- products of the elements `m x` and `n y` lie in `R`
  have hr (x y : MaximalSpectrum R) : ∃ r, algebraMap R S r = m x * n y := by
    refine (Algebra.IsEffective.of_faithfullyFlat R S _).mp ?_
    have h1 : (m x * n y) ⊗ₜ[R] (1 : S) = (m x ⊗ₜ 1) * (n y ⊗ₜ 1) := by simp
    have h2 : (1 : S) ⊗ₜ[R] (m x * n y) = (1 ⊗ₜ m x) * (1 ⊗ₜ n y) := by simp
    rw [includeLeftSubRight_apply, h1, h2, ← hm, ← hn, sub_eq_zero]
    ring
  choose r hr using hr
  -- combine the local solutions by the Chinese remainder theorem
  have ha (x : MaximalSpectrum R) : ∃ a : R, ∀ y : MaximalSpectrum R,
      Ideal.Quotient.mk y.asIdeal a = if x = y then 1 else 0 :=
    Ideal.pi_quotient_surjective (I := MaximalSpectrum.asIdeal) (fun x y hne ↦
      Ideal.isCoprime_of_isMaximal (MaximalSpectrum.ext_iff.ne.mp hne)) _
  choose a ha using ha
  let c : S := ∑ x, a x • m x
  have hc : u * (1 ⊗ₜ c) = c ⊗ₜ 1 := by
    simp only [c, tmul_sum, sum_tmul, Finset.mul_sum, tmul_smul, ← smul_tmul', mul_smul_comm, hm]
  have hcn (y) : c * n y = algebraMap R S (∑ x, a x * r x y) := by
    simp only [c, Finset.sum_mul, map_sum, map_mul, hr, Algebra.smul_def, mul_assoc]
  suffices hunit : IsUnit c from ⟨hunit.unit, hc⟩
  -- the elements of `R` that `c` divides in `S` generate the unit ideal
  have htop : (Ideal.span {c}).comap (algebraMap R S) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let y : MaximalSpectrum R := ⟨M, hM⟩
    have hmem : ∑ x, a x * r x y ∈ y.asIdeal := hle (Ideal.mem_comap.2 (by
      rw [← hcn]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)))
    have hrf : r y y = f y := FaithfulSMul.algebraMap_injective R S ((hr _ _).trans (hmn _))
    refine hf y (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [← Ideal.Quotient.eq_zero_iff_mem.2 hmem]
    simp [ha, hrf]
  rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, Ideal.mem_span_singleton] at htop
  exact isUnit_of_dvd_one htop

end

section

variable {R A C S : Type*} [CommRing R] [CommRing A] [CommRing C] [CommRing S] [Algebra R A] [Algebra R C]
  [Algebra A S] [Algebra R S] [IsScalarTower R A S]

/-- Compatibility of the extension of scalars of algebra maps with composition. -/
private theorem liftEquiv_map {X Y U V : Type*} [CommRing X] [Algebra R X] [CommRing Y] [Algebra R Y]
    [CommRing U] [Algebra A U] [Algebra R U] [IsScalarTower R A U]
    [CommRing V] [Algebra A V] [Algebra R V] [IsScalarTower R A V]
    (g : X →ₐ[R] U) (h : Y →ₐ[R] V) (k : X →ₐ[R] Y) (l : U →ₐ[A] V)
    (H : ∀ x, h (k x) = l (g x)) (x : A ⊗[R] X) :
    AlgHom.liftEquiv R A Y V h (Algebra.TensorProduct.map (.id A A) k x) = l (AlgHom.liftEquiv R A X U g x) := by
  suffices H : (AlgHom.liftEquiv R A Y V h).comp (Algebra.TensorProduct.map (.id A A) k) =
      l.comp (AlgHom.liftEquiv R A X U g) from congr($H x)
  ext x
  simp [H]

/-- The map `X ⊗ Y → U` with the components `g` and `h`. -/
private noncomputable def pair {X Y U : Type*} [CommRing X] [Algebra R X] [CommRing Y] [Algebra R Y] [CommRing U]
    [Algebra R U] (g : X →ₐ[R] U) (h : Y →ₐ[R] U) : X ⊗[R] Y →ₐ[R] U :=
  productMap g h

variable (A) in
/-- The map `C ⊗[R] C → S ⊗[A] S` given by a map `ι : C → S`. -/
private noncomputable def double (ι : C →ₐ[R] S) : C ⊗[R] C →ₐ[R] S ⊗[A] S :=
  pair (((includeLeft : S →ₐ[A] S ⊗[A] S).restrictScalars R).comp ι)
    (((includeRight : S →ₐ[A] S ⊗[A] S).restrictScalars R).comp ι)

variable (A) in
/-- The map `C ⊗[R] (C ⊗[R] C) → S ⊗[A] (S ⊗[A] S)` given by a map `ι : C → S`. -/
private noncomputable def triple (ι : C →ₐ[R] S) : C ⊗[R] (C ⊗[R] C) →ₐ[R] S ⊗[A] (S ⊗[A] S) :=
  pair (((includeLeft : S →ₐ[A] S ⊗[A] (S ⊗[A] S)).restrictScalars R).comp ι)
    (((includeRight : S ⊗[A] S →ₐ[A] S ⊗[A] (S ⊗[A] S)).restrictScalars R).comp (double A ι))

/-- The maps `double` and `triple` are compatible with `a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
private theorem triple_left (ι : C →ₐ[R] S) (x : C ⊗[R] C) :
    triple A ι (Algebra.TensorProduct.map (.id R C) includeLeft x) =
      Algebra.TensorProduct.map (.id A S) includeLeft (double A ι x) := by
  suffices H : (triple A ι).comp (Algebra.TensorProduct.map (.id R C) includeLeft) =
      ((Algebra.TensorProduct.map (.id A S) includeLeft).restrictScalars R).comp (double A ι) from congr($H x)
  ext x <;> simp [triple, double, pair, Algebra.TensorProduct.one_def]

/-- The maps `double` and `triple` are compatible with `a ⊗ b ↦ a ⊗ (1 ⊗ b)`. -/
private theorem triple_right (ι : C →ₐ[R] S) (x : C ⊗[R] C) :
    triple A ι (Algebra.TensorProduct.map (.id R C) includeRight x) =
      Algebra.TensorProduct.map (.id A S) includeRight (double A ι x) := by
  suffices H : (triple A ι).comp (Algebra.TensorProduct.map (.id R C) includeRight) =
      ((Algebra.TensorProduct.map (.id A S) includeRight).restrictScalars R).comp (double A ι) from congr($H x)
  ext x <;> simp [triple, double, pair, Algebra.TensorProduct.one_def]

/-- The maps `double` and `triple` are compatible with `a ⊗ b ↦ 1 ⊗ (a ⊗ b)`. -/
private theorem triple_include (ι : C →ₐ[R] S) (x : C ⊗[R] C) :
    triple A ι (includeRight x) = includeRight (double A ι x) := by
  simp [triple, pair]

/-- The map `S ⊗[A] S → A ⊗[R] (C ⊗[R] C)` given by a map `κ : S → A ⊗[R] C`. -/
private noncomputable def back (κ : S →ₐ[A] A ⊗[R] C) : S ⊗[A] S →ₐ[A] A ⊗[R] (C ⊗[R] C) :=
  productMap ((Algebra.TensorProduct.map (.id A A) includeLeft).comp κ)
    ((Algebra.TensorProduct.map (.id A A) includeRight).comp κ)

/-- The map `back` is a left inverse of the extension of `double` to `A ⊗[R] (C ⊗[R] C)`. -/
private theorem back_double (ι : C →ₐ[R] S) (κ : S →ₐ[A] A ⊗[R] C) (h : ∀ c, κ (ι c) = 1 ⊗ₜ c)
    (x : A ⊗[R] (C ⊗[R] C)) : back κ (AlgHom.liftEquiv R A _ _ (double A ι) x) = x := by
  suffices H : (back κ).comp (AlgHom.liftEquiv R A _ _ (double A ι)) = .id A _ from congr($H x)
  ext x <;> simp [back, double, pair, h]

/-- The theorem `exists_unit_mul_eq_of_cocycle_baseChange` with a copy `S` of `A ⊗[R] C`. The two are kept apart so that
Lean does not have to unfold iterated tensor products of `A ⊗[R] C`. -/
private theorem exists_unit_mul_eq_of_cocycle_baseChange' [Module.FaithfullyFlat A S] [Finite (MaximalSpectrum A)]
    (ι : C →ₐ[R] S) (κ : S →ₐ[A] A ⊗[R] C) (hκ : ∀ c, κ (ι c) = 1 ⊗ₜ c) {c : A ⊗[R] (C ⊗[R] C)} (hc : IsUnit c)
    (h : Algebra.TensorProduct.map (.id A A) (Algebra.TensorProduct.map (.id R C) includeLeft) c *
        Algebra.TensorProduct.map (.id A A) includeRight c =
      Algebra.TensorProduct.map (.id A A) (Algebra.TensorProduct.map (.id R C) includeRight) c) :
    ∃ b : (A ⊗[R] C)ˣ, c * Algebra.TensorProduct.map (.id A A) includeRight (b : A ⊗[R] C) =
      Algebra.TensorProduct.map (.id A A) includeLeft (b : A ⊗[R] C) := by
  obtain ⟨b, hb⟩ := exists_unit_mul_eq_of_cocycle (R := A) (S := S)
      (hc.map (AlgHom.liftEquiv R A _ _ (double A ι))) (by
    rw [← liftEquiv_map (double A ι) (triple A ι) _ _ (triple_left ι),
      ← liftEquiv_map (double A ι) (triple A ι) _ _ (triple_right ι),
      ← liftEquiv_map (double A ι) (triple A ι) _ _ (triple_include ι), ← map_mul, h])
  refine ⟨Units.map (κ : S →* A ⊗[R] C) b, ?_⟩
  have := congrArg (back κ) hb
  rw [map_mul, back_double ι κ hκ, back, productMap_left_apply, productMap_right_apply] at this
  exact this

/-- **Hilbert 90 over a semilocal ring, for a base change.** Let `R → C` be faithfully flat, and let `A` be an
`R`-algebra with only finitely many maximal ideals. This is `exists_unit_mul_eq_of_cocycle` for the extension
`A → A ⊗[R] C`, where the unit is an element of `A ⊗[R] (C ⊗[R] C)`. -/
theorem exists_unit_mul_eq_of_cocycle_baseChange [Module.FaithfullyFlat R C] [Finite (MaximalSpectrum A)]
    {c : A ⊗[R] (C ⊗[R] C)} (hc : IsUnit c)
    (h : Algebra.TensorProduct.map (.id A A) (Algebra.TensorProduct.map (.id R C) includeLeft) c *
        Algebra.TensorProduct.map (.id A A) includeRight c =
      Algebra.TensorProduct.map (.id A A) (Algebra.TensorProduct.map (.id R C) includeRight) c) :
    ∃ b : (A ⊗[R] C)ˣ, c * Algebra.TensorProduct.map (.id A A) includeRight (b : A ⊗[R] C) =
      Algebra.TensorProduct.map (.id A A) includeLeft (b : A ⊗[R] C) :=
  exists_unit_mul_eq_of_cocycle_baseChange' includeRight (.id A _) (fun _ ↦ rfl) hc h

end

section

variable {F B R : Type*} [CommRing F] [CommRing B] [CommRing R] [Algebra F B] [Algebra F R]

variable (F B R) in
/-- The isomorphism `(R ⊗[F] B) ⊗[R] X ≃ B ⊗[F] X` that sends `(r ⊗ b) ⊗ x` to `b ⊗ (r • x)`. -/
private noncomputable def cancelEquiv (X : Type*) [CommRing X] [Algebra F X] [Algebra R X] [IsScalarTower F R X] :
    (R ⊗[F] B) ⊗[R] X ≃ₐ[F] B ⊗[F] X :=
  ((Algebra.TensorProduct.comm R (R ⊗[F] B) X).restrictScalars F).trans
    (((cancelBaseChange F R R X B).restrictScalars F).trans (Algebra.TensorProduct.comm F X B))

/-- The isomorphism `cancelEquiv` is natural in `X`. -/
private theorem cancelEquiv_map {X Y : Type*} [CommRing X] [Algebra F X] [Algebra R X] [IsScalarTower F R X]
    [CommRing Y] [Algebra F Y] [Algebra R Y] [IsScalarTower F R Y] (g : X →ₐ[R] Y) (z : (R ⊗[F] B) ⊗[R] X) :
    cancelEquiv F B R Y (Algebra.TensorProduct.map (.id (R ⊗[F] B) _) g z) =
      Algebra.TensorProduct.map (.id B B) (g.restrictScalars F) (cancelEquiv F B R X z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    induction a with
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul r b => simp [cancelEquiv]

/-- **Hilbert 90 for `R_{B/F} 𝔾ₘ` over a semilocal ring, in terms of units.** Let `B` be a finite `F`-algebra, let `R`
be an `F`-algebra with only finitely many maximal ideals, and let `R → C` be faithfully flat. If a unit of
`B ⊗[F] (C ⊗[R] C)` satisfies the cocycle condition, then it is the coboundary of a unit of `B ⊗[F] C`. -/
theorem exists_unit_mul_eq_of_cocycle_tensor [Module.Finite F B] [Finite (MaximalSpectrum R)]
    {C : Type*} [CommRing C] [Algebra F C] [Algebra R C] [IsScalarTower F R C] [Module.FaithfullyFlat R C]
    {c : B ⊗[F] (C ⊗[R] C)} (hc : IsUnit c)
    (h : Algebra.TensorProduct.map (.id B B)
          ((Algebra.TensorProduct.map (.id R C) (includeLeft : C →ₐ[R] C ⊗[R] C)).restrictScalars F) c *
        Algebra.TensorProduct.map (.id B B)
          ((includeRight : C ⊗[R] C →ₐ[R] C ⊗[R] (C ⊗[R] C)).restrictScalars F) c =
      Algebra.TensorProduct.map (.id B B)
        ((Algebra.TensorProduct.map (.id R C) (includeRight : C →ₐ[R] C ⊗[R] C)).restrictScalars F) c) :
    ∃ b : (B ⊗[F] C)ˣ,
      c * Algebra.TensorProduct.map (.id B B) ((includeRight : C →ₐ[R] C ⊗[R] C).restrictScalars F)
          (b : B ⊗[F] C) =
        Algebra.TensorProduct.map (.id B B) ((includeLeft : C →ₐ[R] C ⊗[R] C).restrictScalars F)
          (b : B ⊗[F] C) := by
  have : Finite (MaximalSpectrum (R ⊗[F] B)) := TauCeti.finite_maximalSpectrum_of_isIntegral_of_quasiFinite R
  obtain ⟨z, rfl⟩ := (cancelEquiv F B R (C ⊗[R] C)).surjective c
  rw [← cancelEquiv_map, ← cancelEquiv_map, ← cancelEquiv_map, ← map_mul, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨b, hb⟩ := exists_unit_mul_eq_of_cocycle_baseChange
    ((MulEquiv.isUnit_map (cancelEquiv F B R (C ⊗[R] C))).1 hc) h
  refine ⟨Units.map (cancelEquiv F B R C : (R ⊗[F] B) ⊗[R] C →* B ⊗[F] C) b, ?_⟩
  have := congrArg (cancelEquiv F B R (C ⊗[R] C)) hb
  rwa [map_mul, cancelEquiv_map, cancelEquiv_map] at this

end

/-- A cancellation in a group. -/
private theorem mul_inv_mul_mul_inv {G : Type*} [Group G] (a b c : G) : a * b⁻¹ * (b * c⁻¹) = a * c⁻¹ := by group

/-- Two elements with the same quotient differ by a common factor. -/
private theorem inv_mul_eq_inv_mul_of_mul_inv {G : Type*} [Group G] {a b c d : G} (h : a * b⁻¹ = c * d⁻¹) :
    a⁻¹ * c = b⁻¹ * d := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, inv_mul_cancel_right]

section

variable {F : Type*} [CommRing F] {H : Type*} [CommRing H] [HopfAlgebra F H]
  {R C : Type*} [CommRing R] [Algebra F R] [CommRing C] [Algebra F C] [Algebra R C] [IsScalarTower F R C]

/-- **Descent of points.** Let `R → C` be faithfully flat. A point of an affine group over `C` comes from a point over
`R` if its two pull-backs to `C ⊗[R] C` agree. -/
theorem exists_mapValue_eq [Module.FaithfullyFlat R C] (x : WithConv (H →ₐ[F] C))
    (hx : AlgHom.mapValue ((includeLeft : C →ₐ[R] C ⊗[R] C).restrictScalars F) x =
      AlgHom.mapValue ((includeRight : C →ₐ[R] C ⊗[R] C).restrictScalars F) x) :
    ∃ y : WithConv (H →ₐ[F] R), AlgHom.mapValue (IsScalarTower.toAlgHom F R C) y = x := by
  refine (AlgHom.mem_mrange_mapValue_iff_mapValue_eq_mapValue
    (FaithfulSMul.algebraMap_injective R C) ?_).mpr hx
  ext c
  refine ⟨fun hc ↦ (Algebra.IsEffective.of_faithfullyFlat R C _).mp ?_, ?_⟩
  · rw [includeLeftSubRight_apply, sub_eq_zero]
    exact hc
  · rintro ⟨r, rfl⟩
    exact ((includeLeft : C →ₐ[R] C ⊗[R] C).commutes r).trans
      ((includeRight : C →ₐ[R] C ⊗[R] C).commutes r).symm

variable (F R C) in
/-- The map `c ↦ c ⊗ 1` of `F`-algebras `C → C ⊗[R] C`. -/
noncomputable abbrev coprojLeft : C →ₐ[F] C ⊗[R] C := (includeLeft : C →ₐ[R] C ⊗[R] C).restrictScalars F

variable (F R C) in
/-- The map `c ↦ 1 ⊗ c` of `F`-algebras `C → C ⊗[R] C`. -/
noncomputable abbrev coprojRight : C →ₐ[F] C ⊗[R] C := (includeRight : C →ₐ[R] C ⊗[R] C).restrictScalars F

variable (F R C) in
/-- The map `a ⊗ b ↦ a ⊗ (b ⊗ 1)` of `F`-algebras. -/
noncomputable abbrev coproj₁₂ : C ⊗[R] C →ₐ[F] C ⊗[R] (C ⊗[R] C) :=
  (Algebra.TensorProduct.map (.id R C) (includeLeft : C →ₐ[R] C ⊗[R] C)).restrictScalars F

variable (F R C) in
/-- The map `a ⊗ b ↦ 1 ⊗ (a ⊗ b)` of `F`-algebras. -/
noncomputable abbrev coproj₂₃ : C ⊗[R] C →ₐ[F] C ⊗[R] (C ⊗[R] C) :=
  (includeRight : C ⊗[R] C →ₐ[R] C ⊗[R] (C ⊗[R] C)).restrictScalars F

variable (F R C) in
/-- The map `a ⊗ b ↦ a ⊗ (1 ⊗ b)` of `F`-algebras. -/
noncomputable abbrev coproj₁₃ : C ⊗[R] C →ₐ[F] C ⊗[R] (C ⊗[R] C) :=
  (Algebra.TensorProduct.map (.id R C) (includeRight : C →ₐ[R] C ⊗[R] C)).restrictScalars F

/-- A point `n` of an affine group over `C ⊗[R] C` is a *cocycle* for the extension `R → C` if its three pull-backs to
`C ⊗[R] (C ⊗[R] C)` satisfy `n₁₂ * n₂₃ = n₁₃`. For a faithfully flat extension these cocycles describe the torsors of
the group over `R` that have a point over `C`. -/
def IsDescentCocycle (n : WithConv (H →ₐ[F] C ⊗[R] C)) : Prop :=
  AlgHom.mapValue (coproj₁₂ F R C) n * AlgHom.mapValue (coproj₂₃ F R C) n = AlgHom.mapValue (coproj₁₃ F R C) n

/-- A point of an affine group over `C ⊗[R] C` is a *coboundary* for the extension `R → C` if it is the quotient
`b₁ * b₂⁻¹` of the two pull-backs of a point `b` over `C`. -/
def IsDescentCoboundary (n : WithConv (H →ₐ[F] C ⊗[R] C)) : Prop :=
  ∃ b : WithConv (H →ₐ[F] C), n = AlgHom.mapValue (coprojLeft F R C) b * (AlgHom.mapValue (coprojRight F R C) b)⁻¹

/-- Coboundaries are cocycles. -/
theorem IsDescentCoboundary.isDescentCocycle {n : WithConv (H →ₐ[F] C ⊗[R] C)} (hn : IsDescentCoboundary n) :
    IsDescentCocycle n := by
  obtain ⟨b, rfl⟩ := hn
  have h₁ : (coproj₁₂ F R C).comp (coprojLeft F R C) = (coproj₁₃ F R C).comp (coprojLeft F R C) := by ext c; simp
  have h₂ : (coproj₁₂ F R C).comp (coprojRight F R C) = (coproj₂₃ F R C).comp (coprojLeft F R C) := by ext c; simp
  have h₃ : (coproj₂₃ F R C).comp (coprojRight F R C) = (coproj₁₃ F R C).comp (coprojRight F R C) := by ext c; simp
  rw [IsDescentCocycle]
  simp only [map_mul, map_inv, AlgHom.mapValue_mapValue, h₁, h₂, h₃]
  exact mul_inv_mul_mul_inv _ _ _

/-- A homomorphism of groups maps cocycles to cocycles. -/
theorem IsDescentCocycle.mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra F H'] (f : H →ₐc[F] H')
    {n : WithConv (H' →ₐ[F] C ⊗[R] C)} (hn : IsDescentCocycle n) : IsDescentCocycle (BialgHom.mapDomain f n) := by
  rw [IsDescentCocycle, ← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply,
    ← BialgHom.mapDomain_mapValue_apply, ← map_mul, hn]

/-- A homomorphism of groups maps coboundaries to coboundaries. -/
theorem IsDescentCoboundary.mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra F H'] (f : H →ₐc[F] H')
    {n : WithConv (H' →ₐ[F] C ⊗[R] C)} (hn : IsDescentCoboundary n) :
    IsDescentCoboundary (BialgHom.mapDomain f n) := by
  obtain ⟨b, rfl⟩ := hn
  exact ⟨BialgHom.mapDomain f b, by
    rw [map_mul, map_inv, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply]⟩

/-- For a point of a closed subgroup it suffices to check the cocycle condition in the big group. -/
theorem IsDescentCocycle.of_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra F H'] {f : H →ₐc[F] H'}
    (hf : Function.Surjective f) {n : WithConv (H' →ₐ[F] C ⊗[R] C)} (hn : IsDescentCocycle (BialgHom.mapDomain f n)) :
    IsDescentCocycle n := by
  refine BialgHom.mapDomain_injective_of_surjective f hf ?_
  rw [IsDescentCocycle] at hn
  rw [map_mul, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply,
    hn]

end

section

variable {F B R C : Type*} [CommRing F] [CommRing B] [Algebra F B] [Module.Finite F B] [Module.Projective F B]
  [CommRing R] [Algebra F R] [Finite (MaximalSpectrum R)] [CommRing C] [Algebra F C] [Algebra R C]
  [IsScalarTower F R C] [Module.FaithfullyFlat R C]

/-- **Hilbert's theorem 90 for the Weil restriction of the multiplicative group.** Let `B` be a finite projective
`F`-algebra, let `R` be an `F`-algebra with only finitely many maximal ideals, and let `R → C` be faithfully flat. Then
every cocycle of `R_{B/F} 𝔾ₘ` for the extension `R → C` is a coboundary. -/
theorem IsDescentCocycle.isDescentCoboundary_weilRestriction
    {n : WithConv (TauCeti.Algebra.WeilRestriction F B B[T;T⁻¹] →ₐ[F] C ⊗[R] C)} (hn : IsDescentCocycle n) :
    IsDescentCoboundary n := by
  have hu {A A' : Type _} [CommRing A] [Algebra F A] [CommRing A'] [Algebra F A'] (g : A →ₐ[F] A')
      (n : WithConv (TauCeti.Algebra.WeilRestriction F B B[T;T⁻¹] →ₐ[F] A)) :
      (multiplicativeGroupPoints F B A' (AlgHom.mapValue g n) : B ⊗[F] A') =
        Algebra.TensorProduct.map (.id B B) g (multiplicativeGroupPoints F B A n : B ⊗[F] A) := by
    rw [AlgHom.mapValue_apply, multiplicativeGroupPoints_naturality]
    rfl
  obtain ⟨b, hb⟩ := exists_unit_mul_eq_of_cocycle_tensor (F := F) (B := B) (R := R)
    (multiplicativeGroupPoints F B (C ⊗[R] C) n).isUnit (by
      rw [← hu (coproj₁₂ F R C), ← hu (coproj₂₃ F R C), ← hu (coproj₁₃ F R C), ← Units.val_mul, ← map_mul, hn])
  obtain ⟨b, rfl⟩ := (multiplicativeGroupPoints F B C).surjective b
  rw [← hu (coprojLeft F R C), ← hu (coprojRight F R C), ← Units.val_mul, ← map_mul, Units.val_inj,
    EmbeddingLike.apply_eq_iff_eq] at hb
  exact ⟨b, eq_mul_inv_of_mul_eq hb⟩

end

section

universe u v w

variable {F : Type u} [CommRing F] {M E N : _root_.CommHopfAlgCat.{v} F} {p : M ⟶ E} {i : E ⟶ N}
  (R : Type w) [CommRing R] [Algebra F R]

/-- **Rational points of a quotient.** Let `1 → N → E → M → 1` be a short exact sequence of affine groups over `F`
and `R` an `F`-algebra. If over `R` all cocycles of `N` are coboundaries, then `E(R) → M(R)` is surjective. -/
theorem mapDomain_surjective_of_isShortExact (h : IsShortExact p i)
    (hN : ∀ (C : Type max v w) [CommRing C] [Algebra F C] [Algebra R C] [IsScalarTower F R C]
      [Module.FaithfullyFlat R C] (n : WithConv (N →ₐ[F] C ⊗[R] C)), IsDescentCocycle n → IsDescentCoboundary n) :
    Function.Surjective (BialgHom.mapDomain (A := R) p.hom) := by
  intro x
  -- the point lifts over a faithfully flat extension `C`
  obtain ⟨C, _, _, φ, l, hφ, hl⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue p h.faithfullyFlat x
  let _ : Algebra R C := φ.toRingHom.toAlgebra
  have : IsScalarTower F R C := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : Module.FaithfullyFlat R C := hφ
  have hφ' : IsScalarTower.toAlgHom F R C = φ := AlgHom.ext fun _ ↦ rfl
  have hj : (coprojLeft F R C).comp φ = (coprojRight F R C).comp φ := by
    ext r
    exact ((includeLeft : C →ₐ[R] C ⊗[R] C).commutes r).trans
      ((includeRight : C →ₐ[R] C ⊗[R] C).commutes r).symm
  -- the two pull-backs of the lift differ by a point `n` of the kernel, which is a cocycle
  have hker : AlgHom.mapValue (coprojLeft F R C) l * (AlgHom.mapValue (coprojRight F R C) l)⁻¹ ∈
      (BialgHom.mapDomain (A := C ⊗[R] C) p.hom).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply,
      hl, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hj, mul_inv_cancel]
  obtain ⟨n, hn⟩ : ∃ n : WithConv (N →ₐ[F] C ⊗[R] C), BialgHom.mapDomain i.hom n =
      AlgHom.mapValue (coprojLeft F R C) l * (AlgHom.mapValue (coprojRight F R C) l)⁻¹ :=
    (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (C ⊗[R] C))).le hker
  have hcoc : IsDescentCocycle n :=
    .of_mapDomain h.surjective (IsDescentCoboundary.isDescentCocycle ⟨l, hn⟩)
  -- correct the lift by a point of the kernel, so that it descends to `R`
  obtain ⟨b, rfl⟩ := hN C n hcoc
  obtain ⟨y, hy⟩ := exists_mapValue_eq (R := R) ((BialgHom.mapDomain i.hom b)⁻¹ * l) (by
    rw [map_mul, map_inv, BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply] at hn
    simp only [map_mul, map_inv]
    exact inv_mul_eq_inv_mul_of_mul_inv hn)
  refine ⟨y, AlgHom.mapValue_injective (φ := φ) (FaithfulSMul.algebraMap_injective R C) ?_⟩
  rw [← BialgHom.mapDomain_mapValue_apply, ← hφ', hy, map_mul, map_inv, h.mapDomain_hom_mapDomain_hom_eq_one, inv_one,
    one_mul, hl, hφ']

/-- **Extensions by a Weil restriction of the multiplicative group are surjective on rational points.** Let
`1 → N → E → M → 1` be a short exact sequence of affine groups over `F` with `N ≅ R_{B/F} 𝔾ₘ` for a finite projective
`F`-algebra `B`. Then `E(R) → M(R)` is surjective for every `F`-algebra `R` with finitely many maximal ideals. -/
theorem mapDomain_surjective_of_isShortExact_weilRestriction [Finite (MaximalSpectrum R)] (h : IsShortExact p i)
    {B : Type*} [CommRing B] [Algebra F B] [Module.Finite F B] [Module.Projective F B]
    (e : N ≃ₐc[F] TauCeti.Algebra.WeilRestriction F B B[T;T⁻¹]) :
    Function.Surjective (BialgHom.mapDomain (A := R) p.hom) := by
  refine mapDomain_surjective_of_isShortExact R h fun C _ _ _ _ _ n hn ↦ ?_
  have := (hn.mapDomain e.symm.toBialgHom).isDescentCoboundary_weilRestriction.mapDomain e.toBialgHom
  rwa [← BialgEquiv.mapDomainMulEquiv_symm_apply, ← BialgEquiv.mapDomainMulEquiv_apply, MulEquiv.apply_symm_apply]
    at this

end

end Functoriality
