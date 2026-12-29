/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Modulus
public import Functoriality.Local.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Functoriality.Group.ModulusAdele
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Haar

/-!
# The modulus character as a determinant

Let `P` be a parabolic subgroup of a smooth affine algebraic group `G` over a field `F`, given by a cocharacter, with
the groups `N` and `M`. The modulus character of `P(A)` is defined in `Functoriality.Group.Modulus` as the factor by
which the conjugation `n ↦ p * n * p⁻¹` scales Haar measure on `N(A)`. This file computes it for a nonarchimedean local
field `K` over `F`, for example the completion `F_v` of a global function field at a place:

  `δ_P(p) = |det (Ad p | Lie N)|` for `p ∈ P(K)`.

This is `ParabolicSubgroup.modulus_eq_normalizedAbsoluteValue_det`. Here `|·|` is the normalized absolute value of `K`,
and `Lie N` has coefficients in `K`.

* `ParabolicSubgroup.adjointUnipotent` is the adjoint action of `P(A)` on the Lie algebra of `N` with coefficients in an
  `F`-algebra `A`. This Lie algebra is a subalgebra of the Lie algebra of `G`: it consists of the derivations at the
  unit, from the functions on `G` to `A`, that vanish on the Hopf ideal of `N`.
* `haarModulus_eq_normalizedAbsoluteValue_det` is the general statement behind the formula: an automorphism of a smooth
  affine algebraic group over `K` scales Haar measure on the group of `K`-points by the absolute value of the
  determinant of its differential at the unit. TauCeti proves this for group schemes, with charts of the analytic
  manifold of `K`-points. Here it is translated to the points of Hopf algebras.
* `ParabolicSubgroup.modulus_baseChange`: the modulus character does not change if `P` is replaced by its base change to
  a field over `F`. So one may assume `F = K`.
* `ParabolicSubgroup.modulus_adele_eq_finprod_det` is the resulting formula for the adeles.

The proof does not use an exponential map, so there is no condition on the characteristic of `K`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MeasureTheory TauCeti WithConv
open scoped NNReal PlaceCompletionExtension TauCeti.PointTopology TauCeti.SchemePointTopology

namespace Functoriality

/-! ### Automorphisms of smooth groups over a local field -/

section LocalField

open MonObj in
/-- The points of a Hopf algebra are the points of its spectrum, as groups. -/
private noncomputable def specPointsMulEquiv (K H : Type) [NontriviallyNormedField K] [CommRing H] [HopfAlgebra K H] :
    WithConv (H →ₐ[K] K) ≃* SchemePointTopology.Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom :=
  Spec.mapMulEquiv.trans (SchemePointTopology.overHomMulEquiv K _)

/-- The morphism of schemes that belongs to a point of a Hopf algebra. -/
private theorem specPointsMulEquiv_val {K H : Type} [NontriviallyNormedField K] [CommRing H] [HopfAlgebra K H]
    (x : WithConv (H →ₐ[K] K)) :
    (specPointsMulEquiv K H x).val = Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) :=
  (congrArg Subtype.val (congrFun (SchemePointTopology.coe_overHomMulEquiv (R := K) _) _)).trans
    (SchemePointTopology.overHomEquiv_apply_val _)

/-- The points of a Hopf algebra and of its spectrum have the same topology. -/
private theorem isHomeomorph_specPointsMulEquiv (K H : Type) [NontriviallyNormedField K] [CommRing H]
    [HopfAlgebra K H] : IsHomeomorph (specPointsMulEquiv K H) := by
  let f := SchemePointTopology.affineHomeomorph (k := K) (R := K) H
  have h : ⇑(specPointsMulEquiv K H) = f ∘ ofConv := funext fun x ↦ Subtype.ext <|
    (specPointsMulEquiv_val x).trans <| by
      rw [Function.comp_apply, SchemePointTopology.affineHomeomorph_apply, Spec.homEquivAlgHom_symm_apply_val]
  exact h ▸ f.isHomeomorph.comp PointTopology.isHomeomorph_ofConv

/-- The endomorphism of a group scheme that is given by an endomorphism of a Hopf algebra. -/
private noncomputable def specHom {K H : Type} [Field K] [CommRing H] [HopfAlgebra K H] (φ : H →ₐc[K] H) :
    (Spec (.of H)).asOver (Spec (.of K)) ⟶ (Spec (.of H)).asOver (Spec (.of K)) :=
  ((bialgSpec (.of K)).map (.op (CommBialgCat.ofHom φ))).hom

/-- The formula for the points of a Hopf algebra, if the topology of the local field is given by a norm. -/
private theorem haarModulus_eq_of_norm {K H : Type} [NontriviallyNormedField K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H]
    [LocallyCompactSpace (WithConv (H →ₐ[K] K))] (φ : H →ₐc[K] H) (ψ : ContinuousAut (WithConv (H →ₐ[K] K)))
    (h : ∀ x, ψ x = BialgHom.mapDomain φ x) :
    haarModulus _ ψ = (normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ)) : ℝ≥0) := by
  let X := (Spec (.of H)).asOver (Spec (.of K))
  let e : WithConv (H →ₐ[K] K) ≃ₜ* SchemePointTopology.Points (R := K) X.hom :=
    (specPointsMulEquiv K H).toContinuousMulEquiv fun _ ↦
      (isHomeomorph_specPointsMulEquiv K H).homeomorph.isOpen_preimage
  have he (x) : (e x).val = Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) := specPointsMulEquiv_val x
  have : Smooth X.hom := smooth_Spec_algebraMap_iff.2 ‹_›
  -- a smooth group scheme over a field has the same relative dimension everywhere
  obtain ⟨n, hn, -⟩ := GroupScheme.exists_smoothOfRelativeDimension X
  have : LocallyCompactSpace (SchemePointTopology.Points (R := K) X.hom) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  borelize (SchemePointTopology.Points (R := K) X.hom)
  let ψ' : ContinuousAut (SchemePointTopology.Points (R := K) X.hom) := (e.symm.trans ψ).trans e
  have h₁ (x) : ψ' (e x) = e (ψ x) := congrArg (fun y ↦ e (ψ y)) (e.symm_apply_apply x)
  have : IsMonHom (specHom φ) := inferInstanceAs (IsMonHom ((bialgSpec (.of K)).map (.op (CommBialgCat.ofHom φ))).hom)
  rw [← haarModulus_congr e h₁, haarModulus_apply]
  refine SchemePointTopology.mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap (n := n) φ (specHom φ)
    rfl ψ' fun x ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [h₁, h, SchemePointTopology.mapMonoidHom_apply]
  refine Subtype.ext ?_
  rw [SchemePointTopology.map_val, he, he, BialgHom.mapDomain_apply]
  exact Spec.map_comp (CommRingCat.ofHom (φ : H →+* H)) (CommRingCat.ofHom x.ofConv.toRingHom)

/-- **An automorphism of a smooth group over a local field scales Haar measure by the determinant of its
differential.** Let `G` be a smooth affine algebraic group over a nonarchimedean local field `K`. If the endomorphism of
`G` that is given by `φ` on functions induces the automorphism `ψ` of the topological group `G(K)`, then `ψ` scales Haar
measure by the normalized absolute value of the determinant of its differential at the unit. The differential is
`Derivation.dualCotangentMap φ`, an endomorphism of the dual of the cotangent space. -/
theorem haarModulus_eq_normalizedAbsoluteValue_det {K : Type} [i : Field K] [ValuativeRel K] [t : TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {G : FiniteTypeCommHopfAlgCat.{0, 0} K} [Algebra.Smooth K G.obj]
    (φ : G.obj →ₐc[K] G.obj) (ψ : ContinuousAut (Points G K)) (h : ∀ x, ψ x = BialgHom.mapDomain φ x) :
    haarModulus (Points G K) ψ =
      (normalizedAbsoluteValue K (LinearMap.det (Derivation.dualCotangentMap φ)) : ℝ≥0) := by
  -- the topology of `K` is given by the normalized absolute value
  obtain ⟨_, rfl, rfl⟩ : ∃ K' : NontriviallyNormedField K,
      K'.toNormedField.toField = i ∧ K'.toUniformSpace.toTopologicalSpace = t :=
    ⟨normalizedNontriviallyNormedField K, rfl, normalizedNormedField_topology_eq K⟩
  exact haarModulus_eq_of_norm φ ψ h

end LocalField

namespace ParabolicSubgroup

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)

/-! ### The adjoint action of `P(A)` on the Lie algebra of `N` -/

section Adjoint

variable {A : Type} [CommRing A] [Algebra F A]

/-- The adjoint action of `P(A)` preserves the Lie algebra of `N`. -/
theorem adjointRepresentation_mem_lieSubalgebra_unipotentIdeal {p : Points G A} (hp : p ∈ P.points A)
    {d : Derivation F G.obj (Bialgebra.CounitAlgebra F G.obj A)} (hd : d ∈ P.unipotentIdeal.lieSubalgebra (B := A)) :
    Derivation.adjointRepresentation F G.obj A p d ∈ P.unipotentIdeal.lieSubalgebra (B := A) := by
  have hdP : d ∈ P.ideal.lieSubalgebra (B := A) := HopfIdeal.lieSubalgebra_antitone P.ideal_le_unipotentIdeal hd
  -- `d` and `p` come from the group `P`, and `N` is a normal subgroup of `P`
  let p' : Points P.group A := (P.pointsMulEquiv A).symm ⟨p, hp⟩
  let d' := (HopfIdeal.quotientLieEquiv (B := A) P.ideal).symm ⟨d, hdP⟩
  let π := Bialgebra.Quotient.mkBialgHom (R := F) P.ideal.toIdeal
  have hp' : BialgHom.mapDomain π p' = p := (P.coe_pointsMulEquiv_apply p').symm.trans
    (congrArg Subtype.val ((P.pointsMulEquiv A).apply_symm_apply ⟨p, hp⟩))
  have hd' : derivationComp (B := A) π d' = d := (HopfIdeal.quotientLieHom_apply P.ideal d').symm.trans
    (HopfIdeal.quotientLieHom_quotientLieEquiv_symm P.ideal ⟨d, hdP⟩)
  have h₁ : Derivation.adjointRepresentation F P.group.obj A p' d' ∈
      (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom).lieSubalgebra (B := A) :=
    P.isNormal_unipotentIdeal.adjointRepresentation_apply_mem_lieSubalgebra p'
      ((HopfIdeal.quotientLieEquiv_symm_mem_lieSubalgebra_map_iff P.ideal P.unipotentIdeal ⟨d, hdP⟩).2 hd)
  have h₂ := (HopfIdeal.quotientLieEquiv_symm_mem_lieSubalgebra_map_iff P.ideal P.unipotentIdeal
    (HopfIdeal.quotientLieEquiv P.ideal (Derivation.adjointRepresentation F P.group.obj A p' d'))).1
    (by rwa [LieEquiv.symm_apply_apply])
  rwa [HopfIdeal.quotientLieEquiv_apply_coe, HopfIdeal.quotientLieHom_apply,
    Derivation.derivationComp_adjointRepresentation, hp', hd'] at h₂

variable (A) in
/-- The adjoint action of `P(A)` on the Lie algebra of `N`, with coefficients in `A`. -/
noncomputable def adjointUnipotent : Representation A (P.points A) (P.unipotentIdeal.lieSubalgebra (B := A)) :=
  Representation.subrepresentation ((Derivation.adjointRepresentation F G.obj A).comp (P.points A).subtype)
    (P.unipotentIdeal.lieSubalgebra (B := A)).toSubmodule
    fun p _ hd ↦ P.adjointRepresentation_mem_lieSubalgebra_unipotentIdeal p.2 hd

/-- The action `adjointUnipotent` is the restriction of the adjoint representation of `G(A)`. -/
@[simp]
theorem coe_adjointUnipotent_apply (p : P.points A) (d : P.unipotentIdeal.lieSubalgebra (B := A)) :
    (P.adjointUnipotent A p d : Derivation F G.obj (Bialgebra.CounitAlgebra F G.obj A)) =
      Derivation.adjointRepresentation F G.obj A p d :=
  rfl

end Adjoint

/-! ### Extension of the base field -/

section BaseChange

variable (K : Type) [Field K] [Algebra F K] {A : Type} [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
  [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T1Space A]

/-- The modulus character does not change if `P` is replaced by its base change to a field `K` over `F`. -/
theorem modulus_baseChange (p : P.points A) :
    (P.baseChange K).modulus A ⟨AlgHom.baseChangePointsMulEquiv (K := K) (p : Points G A),
      P.baseChangePointsMulEquiv_mem_points_iff.2 p.2⟩ = P.modulus A p := by
  let e : Points G A ≃ₜ* Points (FiniteTypeCommHopfAlgCat.baseChange (K := K) G) A :=
    PointTopology.baseChangePointsContinuousMulEquiv
  have he (x : Points G A) : e x = AlgHom.baseChangePointsMulEquiv (K := K) x :=
    PointTopology.baseChangePointsContinuousMulEquiv_apply x
  exact modulus_congr e (fun x ↦ by rw [he, baseChangePointsMulEquiv_mem_unipotentPoints_iff]) (he p).symm

end BaseChange

/-! ### The formula for the modulus character -/

section Determinant

/-- The adjoint action of a point over the base field is the differential of the conjugation. -/
private theorem adjointRepresentation_eq_derivationComp {K H : Type} [Field K] [CommRing H] [HopfAlgebra K H]
    (g : WithConv (H →ₐ[K] K)) (d : Derivation K H (Bialgebra.CounitAlgebra K H K)) :
    Derivation.adjointRepresentation K H K g d =
      derivationComp (B := K) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d := by
  rw [derivationComp_pointConjugationBialgEquiv, Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
    Derivation.adjointRepresentation_apply]

/-- The formula for a parabolic subgroup that is defined over the local field. -/
private theorem modulus_eq_of_base {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {G : FiniteTypeCommHopfAlgCat.{0, 0} K} (P : ParabolicSubgroup G)
    [Algebra.Smooth K G.obj] (p : P.points K) :
    P.modulus K p = (normalizedAbsoluteValue K (LinearMap.det (P.adjointUnipotent K p)) : ℝ≥0) := by
  let I := P.unipotentIdeal
  let c := HopfAlgebra.pointConjugationBialgEquiv (p : Points G K)
  -- the endomorphism `φ` of `N` that is given by conjugation by `p`
  have hp : I ≤ I.conjugate (p : Points G K) := (P.unipotentIdeal_smul p ▸ P.unipotentIdeal_smul_of_mem p.2).ge
  let φ := I.quotientPointConjugation (p : Points G K) hp
  let π := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  have hπ : π.comp c.toBialgHom = φ.comp π := BialgHom.ext fun x ↦
    (congrArg π (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom (p : Points G K)) x)).trans
      (HopfIdeal.quotientPointConjugation_mk I (p : Points G K) hp x).symm
  -- on points it is the conjugation of `N(K)` by `p`
  let e := P.unipotentPointsEquiv K
  let ψ : ContinuousAut (Points P.unipotent K) := (e.trans (P.conjUnipotentPoints K p)).trans e.symm
  have he (x : Points P.unipotent K) : (e x : Points G K) = BialgHom.mapDomain π x :=
    Points.coe_closedSubgroupMulEquiv_apply I (P.unipotentPoints K) (fun _ ↦ P.mem_unipotentPoints_iff) x
  have h₁ (x) : P.conjUnipotentPoints K p (e x) = e (ψ x) := (e.apply_symm_apply _).symm
  have h₂ (x) : ψ x = BialgHom.mapDomain φ x := e.injective <| Subtype.ext <| by
    rw [← h₁, P.coe_conjUnipotentPoints_apply, ← HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, he, he,
      ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp, hπ]
  -- on the Lie algebra of `N` it is the adjoint action of `p`
  let E : Module.Dual K (Bialgebra.CotangentSpace K P.unipotent.obj) ≃ₗ[K] I.lieSubalgebra (B := K) :=
    Derivation.cotangentLinearEquiv.trans (HopfIdeal.quotientLieEquiv I).toLinearEquiv
  have hE (y) : (E y : Derivation K G.obj (Bialgebra.CounitAlgebra K G.obj K)) =
      derivationComp (B := K) π (Derivation.cotangentLinearEquiv (A := P.unipotent.obj) y) :=
    (HopfIdeal.quotientLieEquiv_apply_coe I _).trans (HopfIdeal.quotientLieHom_apply I _)
  have h₃ (y) : P.adjointUnipotent K p (E y) = E (Derivation.dualCotangentMap φ y) := Subtype.ext <| by
    rw [coe_adjointUnipotent_apply, adjointRepresentation_eq_derivationComp, hE, hE,
      Derivation.cotangentLinearEquiv_dualCotangentMap, ← LinearMap.comp_apply, ← derivationComp_comp, hπ,
      derivationComp_comp, LinearMap.comp_apply]
  have h₄ : P.adjointUnipotent K p = E.toLinearMap ∘ₗ Derivation.dualCotangentMap φ ∘ₗ E.symm.toLinearMap :=
    LinearMap.ext fun x ↦ by simpa using h₃ (E.symm x)
  have := P.smooth_unipotent
  rw [modulus_apply, haarModulus_congr e h₁, haarModulus_eq_normalizedAbsoluteValue_det (G := P.unipotent) φ ψ h₂, h₄,
    LinearMap.det_conj]

variable (K : Type) [Field K] [Algebra F K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The modulus character as a determinant.** For smooth `G` and a nonarchimedean local field `K` over `F`, the
modulus character of `P(K)` is `δ_P(p) = |det (Ad p | Lie N)|`: the normalized absolute value of the determinant of the
adjoint action of `p` on the Lie algebra of `N` with coefficients in `K`. -/
theorem modulus_eq_normalizedAbsoluteValue_det [Algebra.Smooth F G.obj] (p : P.points K) :
    P.modulus K p = (normalizedAbsoluteValue K (LinearMap.det (P.adjointUnipotent K p)) : ℝ≥0) := by
  have : Algebra.Smooth K (FiniteTypeCommHopfAlgCat.baseChange (K := K) G).obj :=
    inferInstanceAs (Algebra.Smooth K (TensorProduct F K G.obj))
  rw [← P.modulus_baseChange K p, modulus_eq_of_base]
  -- the Lie algebras of `N` with coefficients in `K` and of the base change `N_K` are the same
  let T := (tangentBaseChangeLieEquiv (R := F) (K := K) (H := G.obj)).toLinearEquiv
  have hT : (P.unipotentIdeal.lieSubalgebra (B := K)).toSubmodule.map T.toLinearMap =
      ((P.baseChange K).unipotentIdeal.lieSubalgebra (B := K)).toSubmodule := by
    ext d
    obtain ⟨d, rfl⟩ := T.surjective d
    rw [Submodule.mem_map_equiv, T.symm_apply_apply, P.unipotentIdeal_baseChange K]
    exact (CommHopfAlgCat.tangentBaseChangeLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff _ d).symm
  let E := T.ofSubmodules _ _ hT
  have h (d) : (P.baseChange K).adjointUnipotent K ⟨AlgHom.baseChangePointsMulEquiv (K := K) (p : Points G K),
      P.baseChangePointsMulEquiv_mem_points_iff.2 p.2⟩ (E d) = E (P.adjointUnipotent K p d) := Subtype.ext <| by
    have h₀ := tangentBaseChangeLieEquiv_adDerivation (p : Points G K) (d : Derivation F G.obj _)
    rw [Derivation.adDerivation_pointsMulEquiv_symm] at h₀
    exact (adjointRepresentation_eq_derivationComp _ _).trans h₀.symm
  rw [← LinearMap.det_conj (P.adjointUnipotent K p) E]
  refine congrArg (fun f ↦ ((normalizedAbsoluteValue K (LinearMap.det f) : ℚ≥0) : ℝ≥0)) (LinearMap.ext fun x ↦ ?_)
  simpa using h (E.symm x)

/-- **The adelic modulus character as a determinant**: for smooth `G` the modulus character of `P(𝔸)` is the product
over all places `v` of the numbers `|det (Ad p_v | Lie N)|`, almost all of which are `1`. -/
theorem modulus_adele_eq_finprod_det {k : Type} [Field k] [Algebra k F] [IsGlobalFunctionField k F]
    [Algebra.Smooth F G.obj] (p : P.points (Adele k F)) :
    P.modulus (Adele k F) p = ∏ᶠ v : Place k F, (normalizedAbsoluteValue v.Completion
      (LinearMap.det (P.adjointUnipotent v.Completion (P.mapPoints (Adele.eval v) p))) : ℝ≥0) := by
  rw [modulus_adele_eq_finprod]
  exact finprod_congr fun v ↦ P.modulus_eq_normalizedAbsoluteValue_det v.Completion _

end Determinant

end ParabolicSubgroup

end Functoriality
