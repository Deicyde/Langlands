/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.MaximalTorus.OrbitMap
import Functoriality.Group.MaximalTorus.TorusLie
import Functoriality.Group.RootSpaces.WeightSpaces
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Group.UniqueProds.TorsionFree

/-!
# Regular elements of the Lie algebra of a torus

Let `T` be a closed subgroup of an affine algebraic group `G` over a field `K` that is isomorphic to a split torus. Let
`Φ` be a set of characters of `T` such that the Lie algebra of `G` is the sum of `Lie T` and of the weight spaces of the
characters in `Φ`. We call an element `z` of `Lie T` regular if `dα(z) ≠ 0` for all `α` in `Φ`. The characteristic of
`K` is arbitrary.

* For a regular element `z`, the identity component of the centralizer of `z` in `G` is `T`
  (`identityComponent_centralizerHopfIdeal_dualCotangentMap`). Here `G` acts on its Lie algebra by the adjoint
  representation, and the centralizer is the stabilizer of `z`.
* Let `K` be algebraically closed, let `G` be integral, and let `Φ` be finite with `dα ≠ 0` for all `α` in `Φ`. Then for
  all `x` in a nonempty open subset of `Lie G`, the identity component of the centralizer of `x` is a conjugate of `T`
  (`exists_ne_zero_forall_identityComponent_centralizerHopfIdeal_eq_conjugate`).

The condition `dα ≠ 0` cannot be omitted: in characteristic two, a root of `SL₂` is twice a character, so its
differential is zero, and `Lie T` is contained in the center of the Lie algebra.

## The proof

The bracket with `z` is the multiplication by `dα(z)` on the weight space of `α`, and it is zero on `Lie T`. So for a
regular `z` its image contains the weight spaces of all `α` in `Φ`. By a count of dimensions its kernel is `Lie T`. This
kernel is the Lie algebra of the centralizer of `z`. The torus `T` is a smooth connected subgroup of the centralizer
with the same Lie algebra, so it is the identity component.

For the second result we apply `Functoriality.Group.MaximalTorus.OrbitMap` to the adjoint representation and its
subspace `Lie T`. It shows that all elements of a nonempty open subset of `Lie G` are conjugate to regular elements of
`Lie T`.
-/

@[expose] public section

open TauCeti

namespace Functoriality

universe u

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} [Field K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {M : Type u} [CommGroup M]

/-- An element of the Lie algebra of a diagonalizable group acts on a weight space by the differential of the
weight. -/
private theorem lie_dualCotangentMap (π : H →ₐc[K] MonoidAlgebra K M)
    (z : Module.Dual K (Bialgebra.CotangentSpace K (MonoidAlgebra K M))) {α : M}
    {x : Module.Dual K (Bialgebra.CotangentSpace K H)} (hx : x ∈ Derivation.adjointWeightSpace π α) :
    ⁅Derivation.dualCotangentMap π z, x⁆ =
      z (Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1)) • x := by
  have h := Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace
    (Derivation.cotangentLinearEquiv (B := K) z) hx
  rw [← Derivation.cotangentLinearEquiv_dualCotangentMap, ← Derivation.cotangentDualLieEquiv_apply,
    LieEquiv.symm_apply_apply, Derivation.algEquivSelf_cotangentLinearEquiv_apply] at h
  exact h

/-- A closed subgroup that is isomorphic to a torus is geometrically connected. -/
private theorem geometricallyConnected_quotient_kerOfSurjective [Group.FG M] [IsMulTorsionFree M]
    {π : H →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) :
    geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.kerOfSurjective π hπ)).obj :=
  (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
    (_root_.CommHopfAlgCat.isoMk (HopfIdeal.kerLiftBialgEquiv π hπ).symm)
    (DiagonalizableGroup.geometricallyConnected_coordinateRing K (.of M))

/-- A closed subgroup that is isomorphic to a torus is smooth. -/
private theorem smooth_quotient_kerOfSurjective [Group.FG M] [IsMulTorsionFree M]
    {π : H →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) :
    Algebra.Smooth K (H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal) :=
  have := smooth_monoidAlgebra K M
  .of_equiv (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toAlgEquiv

/-- If the differential of a character `α` is not zero at `z`, then the image of the bracket with `z` contains the
weight space of `α`. -/
private theorem adjointWeightSpace_le_range (π : H →ₐc[K] MonoidAlgebra K M) {α : M}
    {z : Module.Dual K (Bialgebra.CotangentSpace K (MonoidAlgebra K M))}
    (hz : z (Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1)) ≠ 0) :
    Derivation.adjointWeightSpace π α ≤ LinearMap.range (LieAlgebra.ad K _ (Derivation.dualCotangentMap π z)) :=
  fun y hy ↦ ⟨(z (Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1)))⁻¹ • y, by
    rw [map_smul, LieAlgebra.ad_apply, lie_dualCotangentMap π z hy, inv_smul_smul₀ hz]⟩

/-- **The centralizer of a regular element of the Lie algebra of a torus.** Let `T` be a closed subgroup of an affine
group `G` over `K` that is isomorphic to a split torus with character group `M`; it is given by a surjective
homomorphism `π : K[G] → K[M]`. Let `Φ` be a set of characters of `T` such that `Lie G` is the sum of `Lie T` and of
the weight spaces of the characters in `Φ`. If `z` is an element of `Lie T` at which the differentials of all
characters in `Φ` are not zero, then the identity component of the centralizer of `z` in `G` is `T`. -/
theorem identityComponent_centralizerHopfIdeal_dualCotangentMap [Group.FG M] [IsMulTorsionFree M]
    {π : H →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) {Φ : Set M}
    (hΦ : LinearMap.range (Derivation.dualCotangentMap π) ⊔ ⨆ α ∈ Φ, Derivation.adjointWeightSpace π α = ⊤)
    {z : Module.Dual K (Bialgebra.CotangentSpace K (MonoidAlgebra K M))}
    (hz : ∀ α ∈ Φ, z (Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1)) ≠ 0) :
    (centralizerHopfIdeal H (Derivation.dualCotangentMap π z)).identityComponent =
      HopfIdeal.kerOfSurjective π hπ := by
  set x := Derivation.dualCotangentMap π z with hx
  have hsmooth := smooth_quotient_kerOfSurjective hπ
  -- The torus fixes `x`.
  have hle : centralizerHopfIdeal H x ≤ HopfIdeal.kerOfSurjective π hπ := by
    rw [centralizerHopfIdeal_def, Comodule.stabilizerHopfIdeal_le_iff]
    intro φ
    have h := dualCotangentMap_mem_adjointWeightSpace_one π z
    rw [Derivation.adjointWeightSpace_eq_weightSpace] at h
    have h' : π (Comodule.matrixCoefficient φ x) = φ x • .single 1 1 :=
      DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace π.toCoalgHom h φ
    rw [HopfIdeal.mem_kerOfSurjective, map_sub, h', AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
      MonoidAlgebra.one_def, sub_self]
  -- The kernel of `ad x` is the Lie algebra of the torus, by a dimension count.
  have hker : LinearMap.range (Derivation.dualCotangentMap π) = LinearMap.ker (LieAlgebra.ad K _ x) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨z', rfl⟩
      rw [LinearMap.mem_ker, LieAlgebra.ad_apply, hx,
        lie_dualCotangentMap π z (dualCotangentMap_mem_adjointWeightSpace_one π z')]
      simp [← MonoidAlgebra.one_def]
    · have htop : LinearMap.range (Derivation.dualCotangentMap π) ⊔ LinearMap.range (LieAlgebra.ad K _ x) = ⊤ :=
        top_unique <| hΦ.ge.trans <| sup_le_sup_left (iSup₂_le fun α hα ↦ adjointWeightSpace_le_range π (hz α hα)) _
      have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range (Derivation.dualCotangentMap π))
        (LinearMap.range (LieAlgebra.ad K _ x))
      have h2 := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad K _ x)
      rw [htop, finrank_top] at h1
      omega
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (K := H.obj) (HopfIdeal.geometricallyConnected_identityComponent _)
    (HopfIdeal.identityComponent_le_of_le hle (geometricallyConnected_quotient_kerOfSurjective hπ)) ?_
  rw [HopfIdeal.lieSubalgebra_identityComponent, BialgHom.lieSubalgebra_kerOfSurjective]
  intro d hd
  obtain ⟨y, rfl⟩ : ∃ y, Derivation.cotangentDualLieEquiv (R := K) (H := H) y = d :=
    ⟨_, LieEquiv.apply_symm_apply _ d⟩
  rw [mem_lieSubalgebra_centralizerHopfIdeal_iff, ← LieEquiv.map_lie] at hd
  have hxy : ⁅x, y⁆ = 0 := (Derivation.cotangentDualLieEquiv (R := K) (H := H)).injective (by simpa using hd)
  obtain ⟨z', rfl⟩ := hker.ge (LinearMap.mem_ker.mpr hxy)
  refine ⟨Derivation.cotangentLinearEquiv (B := K) z', ?_⟩
  rw [Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentLinearEquiv_dualCotangentMap]
  exact derivationCompLieHom_apply ..

/-- **Conjugates of a torus as centralizers.** Let `K` be algebraically closed, and let `T` be a closed subgroup of an
integral affine group `G` of finite type over `K` that is isomorphic to a torus with character group `M`; it is given
by a surjective homomorphism `π : K[G] → K[M]`. Let `Φ` be a finite set of characters of `T` whose differentials are
not zero, such that `Lie G` is the sum of `Lie T` and of the weight spaces of the characters in `Φ`. Then there is a
nonzero polynomial function on `Lie G` such that for every `x` in `Lie G` at which it does not vanish, the identity
component of the centralizer of `x` in `G` is conjugate to `T`. -/
theorem exists_ne_zero_forall_identityComponent_centralizerHopfIdeal_eq_conjugate [IsAlgClosed K] [IsDomain H]
    [Group.FG M] [IsMulTorsionFree M] {π : H →ₐc[K] MonoidAlgebra K M} (hπ : Function.Surjective π) {Φ : Set M}
    (hfin : Φ.Finite)
    (hΦ : LinearMap.range (Derivation.dualCotangentMap π) ⊔ ⨆ α ∈ Φ, Derivation.adjointWeightSpace π α = ⊤)
    (hne : ∀ α ∈ Φ, Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1) ≠ 0) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K (Module.Dual K (Bialgebra.CotangentSpace K H))) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ x, MvPolynomial.eval (b.repr x) p ≠ 0 →
      ∃ g : WithConv (H →ₐ[K] K), (centralizerHopfIdeal H x).identityComponent =
        (HopfIdeal.kerOfSurjective π hπ).conjugate g := by
  -- Coordinates on `Lie T`, and the product `h` of the differentials of the characters in `Φ`.
  let e := LinearEquiv.ofInjective _ (π.dualCotangentMap_injective_of_surjective hπ)
  let c := Module.finBasis K (Module.Dual K (Bialgebra.CotangentSpace K (MonoidAlgebra K M)))
  let l (α : M) : MvPolynomial (Fin _) K :=
    ∑ j, MvPolynomial.C (c j (Bialgebra.cotangentMap K _ (.single α 1))) * MvPolynomial.X j
  have hl (α : M) (z) : MvPolynomial.eval (c.repr z) (l α) = z (Bialgebra.cotangentMap K _ (.single α 1)) := by
    rw [← LinearMap.congr_fun (c.sum_repr z), LinearMap.sum_apply]
    simp only [l, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
    rfl
  let h : MvPolynomial (Fin _) K := ∏ α ∈ hfin.toFinset, l α
  have hh : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα h0 ↦ hne α (hfin.mem_toFinset.mp hα) <|
    (Module.forall_dual_apply_eq_zero_iff K _).mp fun z ↦ by rw [← hl, h0, map_zero]
  have hreg {z} (hz : MvPolynomial.eval (c.repr z) h ≠ 0) (α : M) (hα : α ∈ Φ) :
      z (Bialgebra.cotangentMap K (MonoidAlgebra K M) (.single α 1)) ≠ 0 := by
    rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hz
    exact hl α z ▸ hz α (hfin.mem_toFinset.mpr hα)
  obtain ⟨p, hp, hlift⟩ := exists_ne_zero_forall_exists_basePointsRepresentation_eq (B := H) b (c.map e) hh (by
    intro w hw
    obtain ⟨z, rfl⟩ := e.surjective w
    refine top_unique <| hΦ.ge.trans <| sup_le_sup_left (iSup₂_le fun α hα ↦ ?_) _
    refine (adjointWeightSpace_le_range π (hreg (z := z) (by simpa using hw) α hα)).trans ?_
    -- The bracket with `z` is, up to the sign, the differential of the orbit map of `z`.
    rintro _ ⟨y, rfl⟩
    refine ⟨Derivation.cotangentLinearEquiv (B := K) (-y), ?_⟩
    have := LinearMap.congr_fun (differential_adjointComodule_cotangentLinearEquiv (-y)) (e z : Module.Dual K _)
    refine this.trans ?_
    rw [LieAlgebra.ad_apply, neg_lie, lie_skew]
    rfl)
  refine ⟨p, hp, fun x hx ↦ ?_⟩
  obtain ⟨g, w, hw, rfl⟩ := hlift x hx
  obtain ⟨z, rfl⟩ := e.surjective w
  refine ⟨g, ?_⟩
  rw [centralizerHopfIdeal_basePointsRepresentation, HopfIdeal.identityComponent_conjugate]
  congr 1
  exact identityComponent_centralizerHopfIdeal_dualCotangentMap hπ hΦ (hreg (by simpa using hw))

end Functoriality
