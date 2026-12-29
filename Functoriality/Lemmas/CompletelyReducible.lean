/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import Functoriality.Lemmas.NilpotentSubalgebra
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Completely reducible subgroups and their Zariski closure

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic zero, and let `Γ` be
a subgroup of `G(k)`. A cocharacter `λ` of `G` defines the subgroup `P(λ)` of the points `g` for which the limit of
`λ(t) g λ(t)⁻¹` for `t → 0` exists. Following Serre, `Γ` is *completely reducible* if it lies in a Levi subgroup of
`P(λ)` whenever it lies in `P(λ)`. This is TauCeti's `Subgroup.IsGCompletelyReducible`. This file proves the theorem of
Serre that for a linearly reductive group `G` the completely reducible subgroups are those with a linearly reductive
Zariski closure (`isGCompletelyReducible_iff_linearlyReductive`). So homomorphisms map completely reducible subgroups
of `G(k)` to completely reducible subgroups (`isGCompletelyReducible_map`).

One direction is TauCeti's theorem that images of linearly reductive groups are completely reducible. For the other
one, the usual proofs use that a unipotent subgroup which is not trivial lies in the unipotent radical of a proper
parabolic subgroup that contains its normalizer. This is a theorem of Borel and Tits. In characteristic zero its Lie
algebra version is enough, and `Functoriality.Lemmas.NilpotentSubalgebra` proves what is needed.

## The proof

*First step.* Let `x` be an element of the Lie algebra of `G` that is diagonal with integral eigenvalues on some
faithful representation. Then `x` is the differential of a cocharacter
(`exists_derivationComp_eq_of_apply_basis_eq_smul`). This is clear for the general linear group, and a homomorphism
from a connected group factors through a closed subgroup if its differential does.

*Second step.* Let `𝔲` be a subalgebra of the Lie algebra of `G` that consists of nilpotent elements and is stable under
the adjoint action of `Γ`. Then there is a cocharacter `λ` such that `P(λ)` contains `Γ`, and such that the elements of
`𝔲` raise the weights of `λ` in a faithful representation, up to central elements of the Lie algebra
(`exists_le_parabolic_of_isNilpotent_ad`). The differential of `λ` is constructed in
`Functoriality.Lemmas.NilpotentSubalgebra`. The points of `P(λ)` are those that preserve the filtration by the weights
of `λ`, and the elements of `Γ` do because they change the differential of `λ` only by elements that raise the weights.

*Third step.* Let `Γ` be completely reducible, and apply this to the Lie algebra `𝔲` of the unipotent radical `U` of the
Zariski closure. There is a conjugate `μ` of `λ` under `P(λ)` whose centralizer contains `Γ`, and then also the Zariski
closure. So the elements of `𝔲` preserve the weight spaces of `μ`. On the other hand they raise the weights up to
central elements, because `λ` and `μ` define the same filtration. Hence `𝔲` is central. As `G` is linearly reductive, a
unipotent subgroup with a central Lie algebra is trivial.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005).
* A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs I*, Invent. Math. 12
  (1971).
* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003–2004).
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom TauCeti.Cocharacter TauCeti.CommHopfAlgCat Module

namespace Functoriality

universe u

/-! ### Cocharacters with a given differential -/

section Cocharacter

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- The homomorphism `c ↦ τ c • x` from an abelian Lie algebra. -/
private def smulRightLieHom {k L₁ L₂ : Type*} [CommRing k] [LieRing L₁] [LieAlgebra k L₁] [IsLieAbelian L₁]
    [LieRing L₂] [LieAlgebra k L₂] (τ : L₁ →ₗ[k] k) (x : L₂) : L₁ →ₗ⁅k⁆ L₂ :=
  { toLinearMap := τ.smulRight x
    map_lie' := by simp [trivial_lie_zero] }

/-- **Integral tangent vectors are differentials of cocharacters.** Let `x` be an element of the Lie algebra of an
affine group over a field of characteristic zero. Suppose that `x` acts on a faithful representation by a diagonal
matrix with integral entries, in some basis. Then `x` is the differential of a cocharacter, which means the image of the
standard tangent vector of the multiplicative group.

*Proof.* In the general linear group the diagonal matrix is the differential of a cocharacter. The multiplicative group
is connected and the characteristic is zero. So this cocharacter factors through the closed subgroup, because its
differential does. -/
theorem exists_derivationComp_eq_of_apply_basis_eq_smul {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M)) {n : ℕ} (b : Basis (Fin n) k M) (m : Fin n → ℤ)
    {x : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hx : ∀ j, Comodule.differential (R := k) (H := H) (M := M) x (b j) = (m j : k) • b j) :
    ∃ l : H →ₐc[k] LaurentPolynomial k,
      derivationComp (B := k) l ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) = x := by
  let q := Comodule.coordinateBialgHom (H := H) b
  have hq : Function.Surjective q := (Comodule.coordinateBialgHom_surjective_iff_isFaithful b).mpr hM
  let ρ := GeneralLinear.weightCocharacter (R := k) m
  let τ := (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).toLinearMap
  let L := smulRightLieHom τ x
  have hL (d) : L d = τ d • x := rfl
  have hdiff : (derivationCompLieHom (B := k) q).comp L = derivationCompLieHom (B := k) ρ := by
    ext d : 1
    apply (GeneralLinear.tangentLinearEquivMatrix n (R := k) (B := k)).injective
    have hτ : MultiplicativeGroup.tangentLinearEquiv d = τ d := rfl
    rw [LieHom.comp_apply, hL, map_smul, map_smul, GeneralLinear.tangentLinearEquivMatrix_apply,
      GeneralLinear.tangentLinearEquivMatrix_apply, derivationCompLieHom_apply, derivationCompLieHom_apply,
      GeneralLinear.tangentMatrix_derivationComp_weightCocharacter, Derivation.tangentMatrix_comp_coordinateBialgHom,
      hτ]
    generalize τ d = c
    ext i j
    rw [Matrix.smul_apply, LinearMap.toMatrix_apply, hx, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [zsmul_eq_mul, mul_comm]
    · simp [hij, Finsupp.single_eq_of_ne hij]
  have hK := MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial (k := k)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := CommHopfAlgCat.existsUnique_hom_of_surjective_of_derivationCompLieHom_eq hK q hq ρ L hdiff
  refine ⟨φ.hom, (derivationCompLieHom_apply _ _).symm.trans <|
    (congr($hφ ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1))).trans ?_⟩
  rw [hL, show τ _ = 1 from LinearEquiv.apply_symm_apply _ _, one_smul]

end Cocharacter

/-! ### The filtration by the weights of a cocharacter -/

section Filtration

variable {k H M : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  [Comodule k H M] {l : H →ₐc[k] LaurentPolynomial k} {X Y : End k M}
  (hX : ∀ n : ℤ, l.cocharacterWeightSpace M n = X.eigenspace (n : k))
  (hY : ∀ a, ∀ v ∈ l.weightFiltration M a, Y v ∈ l.weightFiltration M (a + 1))

omit [CharZero k] in
include hX in
/-- The projections to the weight spaces commute with the differential of the cocharacter. -/
private theorem cocharacterWeightProj_apply_eq_smul (n : ℤ) (v : M) :
    l.cocharacterWeightProj M n (X v) = (n : k) • l.cocharacterWeightProj M n v := by
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace M i := by
    rw [l.iSup_cocharacterWeightSpace_eq_top M]
    trivial
  induction hv using Submodule.iSup_induction' with
  | mem i v hv =>
    have h : X v = (i : k) • v := End.mem_eigenspace_iff.1 (hX i ▸ hv)
    rw [h, map_smul]
    rcases eq_or_ne i n with rfl | hin
    · rfl
    · rw [l.cocharacterWeightProj_of_mem_of_ne hin.symm hv, smul_zero, smul_zero]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw, smul_add]

include hX hY in
/-- Let `X` be the differential of the cocharacter, and let `Y` raise the filtration. An eigenvector of `X + Y` lies in
the step of the filtration that belongs to its eigenvalue. -/
private theorem mem_weightFiltration_of_add_apply_eq_smul {n : ℤ} {v : M} (hv : (X + Y) v = (n : k) • v) :
    v ∈ l.weightFiltration M n := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  obtain ⟨m, hm, hvm⟩ := l.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration hv0
  refine l.weightFiltration_antitone M (le_of_not_gt fun hmn ↦ hm ?_) hvm
  -- compare the components of lowest weight
  have h := congrArg (l.cocharacterWeightProj M m) hv
  rw [LinearMap.add_apply, map_add, cocharacterWeightProj_apply_eq_smul hX,
    l.mem_weightFiltration_iff.1 (hY m v hvm) m (lt_add_one m), add_zero, map_smul, ← sub_eq_zero, ← sub_smul] at h
  refine (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ?_)
  exact_mod_cast hmn.ne

include hX hY in
/-- Let `X` be the differential of the cocharacter, and let `Y` raise the filtration. An endomorphism `g` with
`g X = (X + Y) g` preserves the filtration. -/
private theorem mapsTo_weightFiltration_of_mul_eq {g : End k M} (hg : g * X = (X + Y) * g) (a : ℤ) :
    Set.MapsTo g (l.weightFiltration M a) (l.weightFiltration M a) := fun v hv ↦ by
  refine l.weightFiltration_induction_on hv (fun i hi v hv ↦ ?_)
    fun v w hv hw ↦ by rw [map_add]; exact add_mem hv hw
  refine l.weightFiltration_antitone M hi (mem_weightFiltration_of_add_apply_eq_smul hX hY ?_)
  have h : X v = (i : k) • v := End.mem_eigenspace_iff.1 (hX i ▸ hv)
  rw [← mul_apply_eq_comp, ← hg, mul_apply_eq_comp, h, map_smul]

omit [CharZero k] in
include hX hY in
/-- An endomorphism that commutes with the differential of the cocharacter and raises the filtration is zero. -/
private theorem eq_zero_of_commute (hXY : Commute X Y) : Y = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ i, l.cocharacterWeightSpace M i := by
    rw [l.iSup_cocharacterWeightSpace_eq_top M]
    trivial
  induction hv using Submodule.iSup_induction' with
  | mem i v hv =>
    have h₁ : Y v ∈ l.weightFiltration M (i + 1) := hY i v (l.cocharacterWeightSpace_le_weightFiltration M le_rfl hv)
    have h₂ : Y v ∈ l.cocharacterWeightSpace M i := by
      rw [hX, End.mem_eigenspace_iff] at hv ⊢
      rw [← mul_apply_eq_comp, hXY.eq, mul_apply_eq_comp, hv, map_smul]
    rw [← l.cocharacterWeightProj_of_mem h₂, l.mem_weightFiltration_iff.1 h₁ i (lt_add_one i), LinearMap.zero_apply]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

end Filtration

/-! ### Stable subalgebras of nilpotent elements -/

section Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [LieAlgebra.HasCentralRadical k (Derivation k H (Bialgebra.CounitAlgebra k H k))]
  [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Comodule k H M]

/-- **A cocharacter that attracts a stable subalgebra of nilpotent elements.** Let `G` be an affine group of finite type
over an algebraically closed field of characteristic zero, and suppose that the center of its Lie algebra is the
radical. Let `Γ` be a subgroup of `G(k)`, and let `𝔲` be a subalgebra of the Lie algebra that consists of `ad`-nilpotent
elements and is stable under the adjoint action of `Γ`. Then there is a cocharacter `λ` of `G` such that `P(λ)` contains
`Γ`, and such that each element of `𝔲` raises the filtration of a given faithful representation by the weights of `λ`,
up to a central element of the Lie algebra. -/
theorem exists_le_parabolic_of_isNilpotent_ad (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} {𝔲 : LieSubalgebra k (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    (hnil : ∀ w ∈ 𝔲, IsNilpotent (LieAlgebra.ad k _ w))
    (hstab : ∀ g ∈ Γ, ∀ w ∈ 𝔲, Derivation.adjointRepresentation k H k g w ∈ 𝔲) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l ∧
      ∀ w ∈ 𝔲, ∃ z ∈ LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k)),
        ∀ a, ∀ v ∈ l.weightFiltration M a,
          Comodule.differential (R := k) (H := H) (M := M) (w - z) v ∈ l.weightFiltration M (a + 1) := by
  obtain ⟨x, b, m, U, hb, hU, hσ, hraise⟩ := exists_basis_apply_eq_intCast_smul_of_stable
    ((fun g ↦ Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)) '' (Γ : Set _)) hnil (by
      rintro _ ⟨g, hg, rfl⟩ w hw
      rw [Derivation.adDerivationLieEquiv_pointInCounitAlgebra]
      exact hstab g hg w hw) hM.differential_injective
  obtain ⟨l, hl⟩ := exists_derivationComp_eq_of_apply_basis_eq_smul hM b m hb
  have hX (n : ℤ) : l.cocharacterWeightSpace M n = (Comodule.differential (R := k) (M := M) x).eigenspace (n : k) := by
    rw [l.cocharacterWeightSpace_eq_eigenspace, hl]
  have hY (u) (hu : u ∈ U) (a) (v) (hv : v ∈ l.weightFiltration M a) :
      Comodule.differential (R := k) (M := M) u v ∈ l.weightFiltration M (a + 1) := by
    refine l.weightFiltration_induction_on hv (fun i hi v hv ↦ ?_)
      fun v w hv hw ↦ by rw [map_add]; exact add_mem hv hw
    refine (iSup₂_le fun j hj ↦ ?_ : _ ≤ l.weightFiltration M (a + 1))
      (hraise u hu i v (End.mem_eigenspace_iff.1 (hX i ▸ hv)))
    rw [← hX]
    exact l.cocharacterWeightSpace_le_weightFiltration M (by lia)
  refine ⟨l, fun g hg ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hM.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration]
    refine mapsTo_weightFiltration_of_mul_eq hX (hY _ (hσ _ ⟨g, hg, rfl⟩)) ?_
    rw [Comodule.basePointsRepresentation_mul_differential, ← map_add, add_sub_cancel,
      Derivation.adDerivationLieEquiv_apply, Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]
  · obtain ⟨z, hz, h⟩ := hU w hw
    exact ⟨z, hz, hY _ h⟩

end Parabolic

/-! ### The Zariski closure -/

section Closure

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Let `Γ` be completely reducible, and let `𝔲` be a subalgebra of the Lie algebra of the Zariski closure of `Γ` that
consists of `ad`-nilpotent elements and is stable under `Γ`. Then `𝔲` is central in the Lie algebra of the group. -/
private theorem mem_center_of_isGCompletelyReducible {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [LieAlgebra.HasCentralRadical k (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} (hΓ : Γ.IsGCompletelyReducible)
    {𝔲 : LieSubalgebra k (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    (h𝔲 : 𝔲 ≤ (HopfIdeal.vanishingIdeal Γ).lieSubalgebra (B := k)) (hnil : ∀ w ∈ 𝔲, IsNilpotent (LieAlgebra.ad k _ w))
    (hstab : ∀ g ∈ Γ, ∀ w ∈ 𝔲, Derivation.adjointRepresentation k H k g w ∈ 𝔲) :
    𝔲.toSubmodule ≤ (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toSubmodule := by
  intro w hw
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  obtain ⟨l, hl, hw'⟩ := exists_le_parabolic_of_isNilpotent_ad hM hnil hstab
  obtain ⟨z, hz, hY⟩ := hw' w hw
  -- `Γ` lies in the Levi subgroup of a conjugate `μ` of `l`, and so does its Zariski closure
  obtain ⟨p, hp, hL⟩ := Subgroup.isGCompletelyReducible_iff.1 hΓ l hl
  have h₁ : ⁅derivationComp (B := k) (l.conjCocharacter p)
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1), w⁆ = 0 := by
    have h := HopfIdeal.lieSubalgebra_antitone (B := k) ((HopfIdeal.le_vanishingIdeal_iff Γ
      (leviDefiningHopfIdeal (l.conjCocharacter p))).2
        (by rwa [quotientPointsSubgroup_leviDefiningHopfIdeal])) (h𝔲 hw)
    have h' := (l.conjCocharacter p).lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace.le h
    simpa using h'
  have h₂ : Comodule.differential (R := k) (H := H) (M := M) (w - z) = 0 := by
    refine eq_zero_of_commute (l := l.conjCocharacter p)
      (fun n ↦ (l.conjCocharacter p).cocharacterWeightSpace_eq_eigenspace M n) (fun a v hv ↦ ?_) ?_
    · rw [weightFiltration_conjCocharacter_of_mem_parabolic l hp] at hv ⊢
      exact hY a v hv
    · rw [commute_iff_lie_eq, ← LieHom.map_lie, lie_sub, h₁, (LieModule.mem_maxTrivSubmodule k _ _ z).1 hz, sub_zero,
        map_zero]
  rw [sub_eq_zero.1 (hM.differential_injective (h₂.trans (map_zero _).symm))]
  exact hz

/-- The radical of the Lie algebra of a group with reductive identity component is the center. -/
private theorem hasCentralRadical_of_reductive {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H ⊥))) :
    LieAlgebra.HasCentralRadical k (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  have := (HopfIdeal.reductive_quotient_identityComponent_iff.2 hH).hasCentralRadical_lieAlgebra
  LieAlgebra.hasCentralRadical_of_equiv (((⊥ : HopfIdeal k H).identityComponent.quotientLieEquiv (B := k)).trans
    ((LieEquiv.ofEq _ _ (congrArg _ ((HopfIdeal.lieSubalgebra_identityComponent ⊥).trans
      HopfIdeal.lieSubalgebra_bot))).trans LieSubalgebra.topEquiv))

/-- **The Zariski closure of a completely reducible subgroup is linearly reductive**, for the subgroups of `G(k)`, where
`G` is a linearly reductive group of finite type over an algebraically closed field `k` of characteristic zero. -/
theorem linearlyReductive_quotient_vanishingIdeal {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Γ.IsGCompletelyReducible) :
    linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)).obj := by
  have hbot : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥).obj :=
    (linearlyReductiveCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso H.obj).symm hH
  rw [linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed] at hbot ⊢
  have := hasCentralRadical_of_reductive hbot
  set C := HopfIdeal.vanishingIdeal Γ
  let Q := FiniteTypeCommHopfAlgCat.quotient H C
  have : IsReduced Q := HopfAlgebra.isReduced_of_charZero k _
  refine Q.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation ?_
  -- let `V` be the unipotent radical of the closure, and `U` its image
  set V := Q.unipotentRadicalDefiningIdeal
  let p := CommHopfAlgCat.mkQuotient H.obj C
  have hp : Function.Surjective p.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  let U : HopfIdeal k H := V.comapOfSurjective p.hom hp
  have hCU : C ≤ U := le_comapOfSurjective_mkQuotient V
  have hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U) :=
    (smoothUnipotentCommHopfAlgProperty k).prop_of_iso (InducedCategory.isoMk (p.quotientIsoOfSurjective hp V).symm)
      Q.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal.smoothUnipotent
  have hV : V.IsNormal := Q.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal.isNormal
  -- its Lie algebra consists of nilpotent elements and is stable under `Γ`, so it is central
  have hnil : ∀ w ∈ U.lieSubalgebra (B := k), IsNilpotent (LieAlgebra.ad k _ w) := fun w hw ↦ by
    have h := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 hU).2
      |>.isNilpotent_ad_derivationComp (Bialgebra.Quotient.mkBialgHom (R := k) U.toIdeal)
        (U.quotientLieEquiv.symm ⟨w, hw⟩)
    rwa [← HopfIdeal.quotientLieHom_apply, HopfIdeal.quotientLieHom_quotientLieEquiv_symm] at h
  have hstab : ∀ g ∈ Γ, ∀ w ∈ U.lieSubalgebra (B := k),
      Derivation.adjointRepresentation k H k g w ∈ U.lieSubalgebra (B := k) := fun g hg w hw ↦ by
    obtain ⟨g, rfl⟩ : ∃ g' : WithConv (Q →ₐ[k] k), BialgHom.mapDomain p.hom g' = g :=
      (HopfIdeal.le_vanishingIdeal_iff Γ C).1 le_rfl hg
    obtain ⟨w, rfl⟩ : ∃ w', derivationComp (B := k) p.hom w' = w :=
      ⟨_, (HopfIdeal.quotientLieHom_apply C _).symm.trans <| HopfIdeal.quotientLieHom_quotientLieEquiv_symm C
        ⟨w, HopfIdeal.lieSubalgebra_antitone (B := k) hCU hw⟩⟩
    rw [← Derivation.derivationComp_adjointRepresentation]
    rw [HopfIdeal.derivationComp_mem_lieSubalgebra_comapOfSurjective_iff] at hw ⊢
    exact hV.adjointRepresentation_apply_mem_lieSubalgebra g hw
  have hcenter := mem_center_of_isGCompletelyReducible hΓ (HopfIdeal.lieSubalgebra_antitone (B := k) hCU) hnil hstab
  -- a unipotent subgroup whose Lie algebra is central is trivial
  have h : U = HopfIdeal.augmentation k H :=
    HopfIdeal.eq_augmentation_of_forall_lie_eq_zero hbot bot_le hU fun x hx y _ ↦ by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ x).1 (hcenter hx), neg_zero]
  exact (HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff p.hom hp).1
    (h.trans (HopfIdeal.comapOfSurjective_augmentation p.hom hp).symm)

/-- Let `k` be algebraically closed of characteristic zero, let `G → G'` be a homomorphism of affine groups of finite
type, and let `Γ` be a subgroup of `G(k)` with a linearly reductive Zariski closure. Then the image of `Γ` in `G'(k)` is
completely reducible. The homomorphism is given by the homomorphism `f` of the coordinate rings in the other direction.
-/
theorem isGCompletelyReducible_map_of_linearlyReductive {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)).obj)
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] (f : H' →ₐc[k] H) :
    (Γ.map (BialgHom.mapDomain (A := k) f)).IsGCompletelyReducible := by
  let C := FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)
  let p := CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.vanishingIdeal Γ)
  have : IsReduced C := HopfAlgebra.isReduced_of_charZero k _
  have h₁ := Subgroup.isGCompletelyReducible_range_mapDomain_of_isLinearlyReductive (C := C)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).1 h) (p.hom.comp f)
  rw [Subgroup.isGCompletelyReducible_iff] at h₁ ⊢
  intro l hl
  -- if `P(l)` contains the image of `Γ`, then it contains the image of the Zariski closure
  have hl' : (BialgHom.mapDomain (A := k) (p.hom.comp f)).range ≤ parabolic k l := by
    rintro _ ⟨c, rfl⟩
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hl ⊢
    refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).2 fun a ha ↦ ?_
    have h₂ : f a ∈ HopfIdeal.vanishingIdeal Γ := (HopfIdeal.mem_vanishingIdeal Γ _).2 fun g ↦ by
      have h := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 (hl ⟨g, g.2, rfl⟩) a ha
      rwa [mapDomain_apply] at h
    have h₃ : p.hom (f a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h₂
    rw [mapDomain_apply]
    exact (congrArg c.ofConv h₃).trans (map_zero _)
  obtain ⟨q, hq, hL⟩ := h₁ l hl'
  refine ⟨q, hq, fun y hy ↦ hL ?_⟩
  obtain ⟨g, hg, rfl⟩ := hy
  obtain ⟨c, rfl⟩ : ∃ c : WithConv (C →ₐ[k] k), BialgHom.mapDomain p.hom c = g :=
    (HopfIdeal.le_vanishingIdeal_iff Γ _).1 le_rfl hg
  exact ⟨c, by rw [mapDomain_comp]; rfl⟩

/-- Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic zero. A subgroup
of `G(k)` with a linearly reductive Zariski closure is completely reducible. -/
theorem isGCompletelyReducible_of_linearlyReductive {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)).obj) : Γ.IsGCompletelyReducible := by
  have h₁ := isGCompletelyReducible_map_of_linearlyReductive h (BialgHom.id k H)
  rwa [mapDomain_id, Subgroup.map_id] at h₁

/-- **Completely reducible subgroups.** Let `G` be a linearly reductive group of finite type over an algebraically
closed field `k` of characteristic zero. A subgroup of `G(k)` is completely reducible if and only if its Zariski closure
is linearly reductive. -/
theorem isGCompletelyReducible_iff_linearlyReductive {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    Γ.IsGCompletelyReducible ↔ linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)).obj :=
  ⟨linearlyReductive_quotient_vanishingIdeal hH, isGCompletelyReducible_of_linearlyReductive⟩

/-- **Images of completely reducible subgroups.** Let `G → G'` be a homomorphism of affine groups of finite type over an
algebraically closed field `k` of characteristic zero, and let `G` be linearly reductive. Then the image in `G'(k)` of a
completely reducible subgroup of `G(k)` is completely reducible. The homomorphism is given by the homomorphism `f` of
the coordinate rings in the other direction. -/
theorem isGCompletelyReducible_map {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Γ.IsGCompletelyReducible) {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (f : H' →ₐc[k] H) : (Γ.map (BialgHom.mapDomain (A := k) f)).IsGCompletelyReducible :=
  isGCompletelyReducible_map_of_linearlyReductive (linearlyReductive_quotient_vanishingIdeal hH hΓ) f

end Closure

end Functoriality
