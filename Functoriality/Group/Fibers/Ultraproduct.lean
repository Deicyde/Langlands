/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.Localization.Ultraproduct

/-!
# Ultraproducts of fibres

Let `O` be an integral domain, and for every nonzero element `s` of `O` let `B s` be an algebraically closed field over
`O` in which `s` is not zero. Some ultraproduct `F` of the fields `B s` contains `O` and so the fraction field of `O`
(`exists_isUltraproduct`), and it is algebraically closed.

Let `A` be an algebra over `O`. The following properties of `F ⊗[O] A` hold for `B s ⊗[O] A` as well for almost all `s`:
* an equation (`IsUltraproduct.eventually_map_eq_zero`);
* the finiteness of a quotient by a finitely generated ideal, if `A` is of finite type
  (`IsUltraproduct.eventually_finite_quotient`);
* the linear independence of finitely many elements, if `A` is finitely presented with an `O`-valued point and
  `F ⊗[O] A` is reduced (`IsUltraproduct.eventually_linearIndependent`).

This gives a method to prove that a property holds for almost all fibres over `O` (`Functoriality.ForAlmostAllFibers`).
If it fails, choose for every `s ≠ 0` a field `B s` in which `s` is not zero and for which it fails. The property holds
for `F`, which is an extension of the fraction field. If it is equivalent to finitely many conditions as above, then it
holds for some `B s`, a contradiction. There is no need to extend `O` by the finitely many elements of an algebraic
closure that occur in the conditions.
-/

@[expose] public section

open Filter TauCeti
open Algebra.TensorProduct (map)
open scoped TensorProduct

namespace Functoriality

universe u

/-- The surjection `π` presents the field `F` as the ultraproduct of the fields `B s` for the ultrafilter `U`: its
kernel consists of the families that vanish for almost all `s`. -/
structure IsUltraproduct {O ι F : Type*} [CommRing O] [Field F] [Algebra O F] {B : ι → Type*} [∀ s, Field (B s)]
    [∀ s, Algebra O (B s)] (U : Ultrafilter ι) (π : (∀ s, B s) →ₐ[O] F) : Prop where
  surjective : Function.Surjective π
  eq_zero_iff (x : ∀ s, B s) : π x = 0 ↔ ∀ᶠ s in U, x s = 0

/-- Let `O` be a domain, and for every nonzero element `s` of `O` let `B s` be an algebraically closed field over `O` in
which `s` is not zero. Some ultraproduct of the fields `B s` is an algebraically closed field that contains `O`. -/
theorem exists_isUltraproduct {O : Type u} [CommRing O] [IsDomain O] (B : {s : O // s ≠ 0} → Type u) [∀ s, Field (B s)]
    [∀ s, IsAlgClosed (B s)] [∀ s, Algebra O (B s)] (hB : ∀ s, algebraMap O (B s) s ≠ 0) :
    ∃ (U : Ultrafilter {s : O // s ≠ 0}) (F : Type u) (_ : Field F) (_ : Algebra O F) (π : (∀ s, B s) →ₐ[O] F),
      IsUltraproduct U π ∧ IsAlgClosed F ∧ FaithfulSMul O F := by
  -- an ultrafilter that contains, for all `a ≠ 0`, the set of all multiples of `a`
  have : Nonempty {s : O // s ≠ 0} := ⟨1, one_ne_zero⟩
  let l : Filter {s : O // s ≠ 0} := ⨅ a : {s : O // s ≠ 0}, 𝓟 {s | (a : O) ∣ s}
  have : l.NeBot := by
    refine iInf_neBot_of_directed (fun a b ↦ ⟨⟨a * b, mul_ne_zero a.2 b.2⟩, ?_, ?_⟩) fun a ↦
      principal_neBot_iff.mpr ⟨a, dvd_rfl⟩
    · exact principal_mono.mpr fun s hs ↦ (Dvd.intro _ rfl).trans hs
    · exact principal_mono.mpr fun s hs ↦ (Dvd.intro_left _ rfl).trans hs
  let U := Ultrafilter.of l
  let F := Localization (Submonoid.eventuallyOne (U : Filter _) B)
  let π : (∀ s, B s) →ₐ[O] F := IsScalarTower.toAlgHom O _ F
  have hπ : Function.Surjective π := IsLocalization.eventuallyOne_algebraMap_surjective (U : Filter _) B F
  have hker (x : ∀ s, B s) : π x = 0 ↔ ∀ᶠ s in U, x s = 0 := IsLocalization.eventuallyOne_algebraMap_eq_zero_iff
  have hF : IsField F := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ x
    rw [Ne, hker, ← U.eventually_not] at hx
    exact (IsLocalization.eventuallyOne_isUnit_algebraMap_iff.mpr (hx.mono fun _ ↦ Ne.isUnit)).exists_right_inv
  have hO : FaithfulSMul O F := by
    refine (faithfulSMul_iff_algebraMap_injective O F).mpr ((injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_)
    by_contra h0
    rw [← π.commutes, hker] at ha
    obtain ⟨s, h, b, hb⟩ := (ha.and (Ultrafilter.of_le l (mem_iInf_of_mem ⟨a, h0⟩ (mem_principal_self _)))).exists
    exact hB s (by rw [hb, map_mul]; exact mul_eq_zero_of_left h _)
  let _ : Field F := hF.toField
  exact ⟨U, F, inferInstance, inferInstance, π, ⟨hπ, hker⟩,
    isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp inferInstance, hO⟩

namespace IsUltraproduct

variable {O ι A : Type*} {F : Type u} {B : ι → Type u} [CommRing O] [Field F] [Algebra O F] [∀ s, Field (B s)]
  [∀ s, Algebra O (B s)] {U : Ultrafilter ι} {π : (∀ s, B s) →ₐ[O] F} [CommRing A] [Algebra O A]

/-- An equation that holds over an ultraproduct holds over almost all factors. -/
theorem eventually_map_eq_zero (hπ : IsUltraproduct U π) {x : (∀ s, B s) ⊗[O] A} (hx : map π (.id O A) x = 0) :
    ∀ᶠ s in U, map (Pi.evalAlgHom O B s) (.id O A) x = 0 := by
  rw [← AlgHom.coe_toRingHom, ← RingHom.mem_ker, Algebra.TensorProduct.rTensor_ker _ hπ.surjective] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact ((hπ.eq_zero_iff p).mp hp).mono fun s hs ↦ by simp [hs]
  | zero => simp
  | add x y _ _ hx hy => exact (hx.and hy).mono fun s hs ↦ by simp [hs.1, hs.2]
  | smul a x _ hx => exact hx.mono fun s hs ↦ by simp [hs]

open Polynomial in
/-- Let `A` be an algebra of finite type and `x t` finitely many elements of its base change to the product of the
factors. If the quotient of `F ⊗[O] A` by the ideal that the `x t` generate is finite over `F`, then the same is true
over almost all factors. -/
theorem eventually_finite_quotient [Algebra.FiniteType O A] (hπ : IsUltraproduct U π) {T : Type*} [Finite T]
    {x : T → (∀ s, B s) ⊗[O] A}
    (hx : Module.Finite F ((F ⊗[O] A) ⧸ Ideal.span (Set.range fun t ↦ map π (.id O A) (x t)))) :
    ∀ᶠ s in U, Module.Finite (B s)
      ((B s ⊗[O] A) ⧸ Ideal.span (Set.range fun t ↦ map (Pi.evalAlgHom O B s) (.id O A) (x t))) := by
  cases nonempty_fintype T
  -- `1 ⊗ a` satisfies a monic equation `P` modulo the ideal; lift `P` and the coefficients `c t` of the relation
  have h (a : A) : ∀ᶠ s in U, IsIntegral (B s) (Ideal.Quotient.mk
      (Ideal.span (Set.range fun t ↦ map (Pi.evalAlgHom O B s) (.id O A) (x t))) ((1 : B s) ⊗ₜ[O] a)) := by
    obtain ⟨P, hP, hPa⟩ := (isIntegral_quotient_iff _ _).mp (Algebra.IsIntegral.isIntegral (R := F)
      (Ideal.Quotient.mk (Ideal.span (Set.range fun t ↦ map π (.id O A) (x t))) ((1 : F) ⊗ₜ[O] a)))
    obtain ⟨P, rfl, -, hP⟩ := lifts_and_natDegree_eq_and_monic (f := (π : (∀ s, B s) →+* F))
      ((lifts_iff_coeff_lifts _).mpr fun _ ↦ hπ.surjective _) hP
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hPa
    choose c' hc' using fun t ↦
      Algebra.TensorProduct.map_surjective π (.id O A) hπ.surjective Function.surjective_id (c t)
    have hz {R : Type u} [CommRing R] [Algebra O R] (f : (∀ s, B s) →ₐ[O] R) :
        map f (.id O A) (aeval ((1 : ∀ s, B s) ⊗ₜ[O] a) P - ∑ t, c' t * x t) =
          aeval ((1 : R) ⊗ₜ[O] a) (P.map (f : (∀ s, B s) →+* R)) -
            ∑ t, map f (.id O A) (c' t) * map f (.id O A) (x t) := by
      have := map_aeval_eq_aeval_map (φ := (f : (∀ s, B s) →+* R))
        (ψ := (map f (.id O A) : (∀ s, B s) ⊗[O] A →+* R ⊗[O] A)) (by ext; simp) P (1 ⊗ₜ a)
      simpa using this
    refine (hπ.eventually_map_eq_zero ((hz π).trans (sub_eq_zero.mpr ?_))).mono fun s hs ↦ ?_
    · simp only [hc', hc]
    · exact (isIntegral_quotient_iff _ _).mpr ⟨_, hP.map _,
        sub_eq_zero.mp ((hz _).symm.trans hs) ▸ Ideal.mem_span_range_iff_exists_fun.mpr ⟨_, rfl⟩⟩
  -- finitely many elements `1 ⊗ a` generate the algebra
  obtain ⟨S, hS⟩ : (⊤ : Subalgebra O A).FG := Algebra.FiniteType.out
  filter_upwards [(eventually_all_finset S).mpr fun a _ ↦ h a] with s hs
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨Ideal.Quotient.mk_surjective.forall.mpr
    ((Ideal.Quotient.mkₐ (B s) _).isIntegral_of_adjoin_eq_top
      (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hS) (Set.forall_mem_image.mpr hs))⟩, inferInstance⟩

/-- Let `A` be a finitely presented algebra with an `O`-valued point `ε`. An `F`-valued point of `A` comes from a family
of points with values in the factors. -/
private theorem exists_comp_pi_eq [Algebra.FinitePresentation O A] (hπ : IsUltraproduct U π) (ε : A →ₐ[O] O)
    (g : A →ₐ[O] F) : ∃ g' : ∀ s, A →ₐ[O] B s, π.comp (AlgHom.pi g') = g := by
  classical
  obtain ⟨m, f, hf, S, hS⟩ := Algebra.FinitePresentation.out (R := O) (A := A)
  -- lift the values of `g` at the generators; the lifts satisfy the finitely many relations almost everywhere
  let G (s : ι) : MvPolynomial (Fin m) O →ₐ[O] B s :=
    MvPolynomial.aeval fun j ↦ Function.surjInv hπ.surjective (g (f (.X j))) s
  have hG (r) : π (fun s ↦ G s r) = g (f r) := by
    refine DFunLike.congr_fun (?_ : π.comp (AlgHom.pi G) = g.comp f) r
    refine MvPolynomial.algHom_ext fun j ↦ (congrArg π (funext fun s ↦ ?_)).trans (Function.surjInv_eq hπ.surjective _)
    simp [G]
  have hE : ∀ᶠ s in U, RingHom.ker f.toRingHom ≤ RingHom.ker (G s).toRingHom := by
    rw [← hS]
    simp only [Ideal.span_le, Set.subset_def, SetLike.mem_coe, eventually_all_finset]
    intro r hr
    have : f r = 0 := (hS ▸ Submodule.subset_span hr : r ∈ RingHom.ker f.toRingHom)
    exact (hπ.eq_zero_iff _).mp ((hG r).trans (by rw [this, map_zero]))
  refine ⟨fun s ↦ if h : RingHom.ker f.toRingHom ≤ RingHom.ker (G s).toRingHom then f.liftOfSurjective hf (G s) h
    else (Algebra.ofId O (B s)).comp ε, AlgHom.ext fun a ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hf a
  rw [← hG, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub, hπ.eq_zero_iff]
  exact hE.mono fun s hs ↦ by
    simp only [Pi.sub_apply, AlgHom.pi_apply, dite_eq_left hs, AlgHom.liftOfSurjective_apply, sub_self]

/-- Let `A` be a finitely presented algebra with an `O`-valued point `ε`, and let `F` be algebraically closed and
`F ⊗[O] A` reduced. An equation that holds over almost all factors holds over the ultraproduct. -/
theorem map_eq_zero_of_eventually [Algebra.FinitePresentation O A] [IsAlgClosed F] [IsReduced (F ⊗[O] A)]
    (hπ : IsUltraproduct U π) (ε : A →ₐ[O] O) {x : (∀ s, B s) ⊗[O] A}
    (hx : ∀ᶠ s in U, map (Pi.evalAlgHom O B s) (.id O A) x = 0) : map π (.id O A) x = 0 := by
  have : Algebra.FiniteType O A := inferInstance
  -- it is enough to evaluate at the `F`-valued points, and these come from points with values in the factors
  refine eq_of_forall_algHom_apply_eq (k := F) (K := F) fun g ↦ ?_
  obtain ⟨g', hg'⟩ := hπ.exists_comp_pi_eq ε ((g.restrictScalars O).comp Algebra.TensorProduct.includeRight)
  let ev := Algebra.TensorProduct.lift (.id O (∀ s, B s)) (AlgHom.pi g') (fun _ _ ↦ .all _ _)
  have h₁ : (g.restrictScalars O).comp (map π (.id O A)) = π.comp ev := by
    ext a
    · simpa [ev] using g.commutes (π a)
    · simpa [ev] using (DFunLike.congr_fun hg' a).symm
  have h₂ (s) : (Pi.evalAlgHom O B s).comp ev = (Algebra.TensorProduct.lift (.id O (B s)) (g' s)
      (fun _ _ ↦ .all _ _)).comp (map (Pi.evalAlgHom O B s) (.id O A)) := by
    ext <;> simp [ev]
  refine (DFunLike.congr_fun h₁ x).trans (((hπ.eq_zero_iff _).mpr ?_).trans (map_zero g).symm)
  exact hx.mono fun s hs ↦ (DFunLike.congr_fun (h₂ s) x).trans (by simp [hs])

/-- The base change of an algebra along a homomorphism `f` is semilinear over `f`. -/
private theorem map_smul_tensorProduct {R R' : Type*} [CommRing R] [CommRing R'] [Algebra O R] [Algebra O R']
    (f : R →ₐ[O] R') (r : R) (z : R ⊗[O] A) : map f (.id O A) (r • z) = f r • map f (.id O A) z := by
  simp [Algebra.smul_def]

/-- Let `A` be a finitely presented algebra with an `O`-valued point `ε`, and let `F` be algebraically closed and
`F ⊗[O] A` reduced. Finitely many elements that are linearly independent over the ultraproduct are linearly independent
over almost all factors. -/
theorem eventually_linearIndependent [Algebra.FinitePresentation O A] [IsAlgClosed F] [IsReduced (F ⊗[O] A)]
    (hπ : IsUltraproduct U π) (ε : A →ₐ[O] O) {T : Type*} [Finite T] {y : T → (∀ s, B s) ⊗[O] A}
    (hy : LinearIndependent F fun t ↦ map π (.id O A) (y t)) :
    ∀ᶠ s in U, LinearIndependent (B s) fun t ↦ map (Pi.evalAlgHom O B s) (.id O A) (y t) := by
  cases nonempty_fintype T
  by_contra h
  -- relations with coefficients `c s t` over almost all factors give a relation over the ultraproduct
  simp only [← Ultrafilter.eventually_not, Fintype.not_linearIndependent_iff, skolem] at h
  obtain ⟨c, hc⟩ := h
  have h₀ : map π (.id O A) (∑ t, (fun s ↦ c s t) • y t) = 0 := by
    refine hπ.map_eq_zero_of_eventually ε (hc.mono fun s hs ↦ ?_)
    rw [← hs.1, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ map_smul_tensorProduct _ _ _
  rw [map_sum] at h₀
  simp only [map_smul_tensorProduct] at h₀
  have h₁ := Fintype.linearIndependent_iff.mp hy _ h₀
  simp only [hπ.eq_zero_iff, ← eventually_all] at h₁
  obtain ⟨s, ⟨-, t, ht⟩, hs⟩ := (hc.and h₁).exists
  exact ht (hs t)

end IsUltraproduct

end Functoriality
