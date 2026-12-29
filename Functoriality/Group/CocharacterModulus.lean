/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.ModulusDeterminant
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import Functoriality.Group.RootSpaces.WeightSpaces
import Functoriality.Lemmas.AdjointEigenspaces
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Modular characters at the values of a cocharacter

Let `G` be a smooth affine group over a nonarchimedean local field `K`, and let `λ` be a cocharacter of `G`. This file
computes the modular characters of `G(K)` and of the Borel subgroups of `G(K)` at the values `λ(t)` for `t ∈ Kˣ`. Let
`V n` be the subspace of the Lie algebra of `G` where `λ` acts with the weight `n`.

* The modular character of `G(K)` is the absolute value of the determinant of the adjoint representation
  (`modularCharacter_eq_normalizedAbsoluteValue_det`). At `λ(t)` it has the value `|t| ^ n`, where `n` is the sum of
  all weights of `λ` with their multiplicities, `∑ n, dim (V n) * n` (`modularCharacter_pointsHom`).
* Let `P` be the parabolic subgroup of `λ`, with the Levi subgroup `M` and the unipotent radical `N`. Let `B` be a Borel
  subgroup of `G` over `K` that is contained in `P`. In the usual terminology `λ` is dominant for `B`. The modular
  character of `B(K)` has the value `|t| ^ n` at `λ(t)`, where `n` is the sum of the positive weights of `λ` with their
  multiplicities (`ParabolicSubgroup.modularCharacter_pointsHom_of_isBorelOver`).

*Convention.* The modular character `Δ` of Mathlib satisfies `μ(A * g⁻¹) = Δ(g) * μ(A)` for a left Haar measure `μ`.
With this convention it is the absolute value of the determinant of the adjoint representation, and not the inverse of
this absolute value. So the modular character of `B(K)` is small at `λ(t)` if `|t|` is small and `λ` has positive
weights.

*Proof of the formula for Borel subgroups.*

* A Borel subgroup in `P` contains `N` (`le_unipotentIdeal_of_isBorelOver`). It is enough to know this over the
  algebraic closure, where it follows from the maximality of Borel subgroups.
* So `B(K)` is a closed subgroup of `P(K)` that contains `N(K)`, and it is the preimage of a subgroup of `M(K)`. The
  element `λ(t)` is central in `M(K)`, so the modular characters of `B(K)` and of `P(K)` have the same value there
  (`modularCharacter_eq_modulus_of_mem_center`).
* The value of the modular character of `P(K)` is the absolute value of the determinant of the adjoint action on the
  Lie algebra of `N`, and `λ(t)` acts by `t ^ n` on `V n` (`det_adjointUnipotent`).
-/

@[expose] public section

open MeasureTheory.Measure Module TauCeti WithConv
open scoped NNReal TauCeti.PointTopology

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-! ### Determinants on sums of weight spaces -/

section Determinant

/-- A sum over a family of finite types with a summand that depends only on the index. -/
private theorem sum_sigma_fin {M : Type*} (d : M → ℕ) [Fintype (Σ α, Fin (d α))] (f : M → ℤ) :
    ∑ i : Σ α, Fin (d α), f i.1 = ∑ᶠ α, d α * f α := by
  classical
  have hs : (Function.support d).Finite := (Set.finite_range fun i : Σ α, Fin (d α) ↦ i.1).subset fun α hα ↦
    ⟨⟨α, ⟨0, Nat.pos_of_ne_zero hα⟩⟩, rfl⟩
  have h : (Finset.univ : Finset (Σ α, Fin (d α))) = hs.toFinset.sigma fun _ ↦ Finset.univ := by
    ext i
    simpa using (Nat.pos_of_ne_zero fun h ↦ (Fin.cast h i.2).elim0).ne'
  rw [h, Finset.sum_sigma, finsum_eq_sum_of_support_subset (s := hs.toFinset)]
  · simp
  · intro α hα
    simpa using left_ne_zero_of_mul hα

/-- Let `f` be an endomorphism of a sum of independent subspaces `V n`, for `n` in a set of integers. If `f` acts on
`V n` by `t ^ n`, then its determinant is a power of `t`. -/
private theorem det_eq_zpow_finsum {E W : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E] [AddCommGroup W]
    [Module F W] {V : ℤ → Submodule F E} (hV : iSupIndep V) (s : Set ℤ)
    (e : (⨆ n ∈ s, V n : Submodule F E) ≃ₗ[F] W) (t : Fˣ) {f : End F W}
    (h : ∀ (x : (⨆ n ∈ s, V n : Submodule F E)) (n : ℤ), (x : E) ∈ V n → f (e x) = ((t ^ n : Fˣ) : F) • e x) :
    LinearMap.det f = ((t ^ ∑ᶠ n : s, finrank F (V n) * (n : ℤ) : Fˣ) : F) := by
  classical
  have hI := DirectSum.isInternal_biSup_submodule_of_iSupIndep s (hV.comp Subtype.val_injective)
  -- a basis that consists of vectors in the subspaces `V n`, so the matrix of `f` is diagonal
  let b := hI.collectedBasis fun n ↦ (finBasis F (V n)).map
    (Submodule.comapSubtypeEquivOfLe (le_iSup₂_of_le (f := fun n (_ : n ∈ s) ↦ V n) (n : ℤ) n.2 le_rfl)).symm
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ n : s, Fin (finrank F (V n)))
  rw [← LinearMap.det_toMatrix (b.map e), ((b.map e).toMatrix_eq_diagonal_iff (b.map e) f fun i ↦ _).2 fun i ↦
    h (b i) i.1 (hI.collectedBasis_mem _ i), Matrix.det_diagonal, ← Units.coe_prod]
  refine congrArg Units.val ?_
  rw [← sum_sigma_fin (fun n : s ↦ finrank F (V n)) fun n ↦ (n : ℤ)]
  exact (map_prod (zpowersHom Fˣ t) (fun i : Σ n : s, Fin (finrank F (V n)) ↦ Multiplicative.ofAdd (i.1 : ℤ))
    Finset.univ).symm

/-- The value `l(t)` of a cocharacter `l` acts on its weight space of the weight `n` by `t ^ n`. -/
private theorem adjointRepresentation_pointsHom_apply (l : G.obj →ₐc[F] LaurentPolynomial F) (t : Fˣ) {n : ℤ}
    {x : Dual F (Bialgebra.CotangentSpace F G.obj)} (hx : x ∈ Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp l) (.ofAdd n)) :
    Derivation.adjointRepresentation F G.obj F (Cocharacter.pointsHom F l t) (Derivation.cotangentLinearEquiv x) =
      ((t ^ n : Fˣ) : F) • Derivation.cotangentLinearEquiv (B := F) x := by
  obtain ⟨u, hu, hu'⟩ := exists_pointsHom_eq_mapDomain (K := F) (H := G.obj) t
  have h := End.mem_eigenspace_iff.1 (cotangentLinearEquiv_mem_eigenspace_adjointRepresentation _ u hx)
  rw [hu] at h
  rw [hu']
  exact h

/-- **The value `l(t)` of a cocharacter `l` acts on the determinant of the Lie algebra by a power of `t`.** The exponent
is the sum of the weights of `l`, with their multiplicities. -/
theorem det_adjointRepresentation_pointsHom (l : G.obj →ₐc[F] LaurentPolynomial F) (t : Fˣ) :
    LinearMap.det (Derivation.adjointRepresentation F G.obj F (Cocharacter.pointsHom F l t)) =
      ((t ^ ∑ᶠ n : ℤ, finrank F (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp l) (.ofAdd n)) * n : Fˣ) : F) := by
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp l
  let V (n : ℤ) := Derivation.adjointWeightSpace π (.ofAdd n)
  have hU : ⨆ n ∈ (Set.univ : Set ℤ), V n = ⊤ :=
    (iSup_univ (f := V)).trans ((Multiplicative.ofAdd.iSup_comp (g := Derivation.adjointWeightSpace π)).trans
      (iSup_adjointWeightSpace_eq_top π))
  rw [det_eq_zpow_finsum ((iSupIndep_adjointWeightSpace π).comp Multiplicative.ofAdd.injective) Set.univ
    ((LinearEquiv.ofTop _ hU).trans Derivation.cotangentLinearEquiv) t
      fun x n hx ↦ adjointRepresentation_pointsHom_apply l t hx,
    ← finsum_comp_equiv (Equiv.Set.univ ℤ)]
  rfl

end Determinant

/-! ### The modular character of the whole group -/

section Group

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} K} [Algebra.Smooth K G.obj]

/-- **The modular character of a smooth group over a local field** is the absolute value of the determinant of the
adjoint representation. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det (g : Points G K) :
    modularCharacter g =
      (normalizedAbsoluteValue K (LinearMap.det (Derivation.adjointRepresentation K G.obj K g)) : ℝ≥0) := by
  -- the modular character is the modulus of the conjugation by `g`, and the adjoint representation is its derivative
  let c := HopfAlgebra.pointConjugationBialgEquiv g
  rw [← haarModulus_conj, haarModulus_eq_normalizedAbsoluteValue_det (G := G) c.toBialgHom (ContinuousAut.conj g)
    fun x ↦ (ContinuousAut.conj_apply g x).trans (HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self g x).symm]
  let E := Derivation.cotangentLinearEquiv (R := K) (A := G.obj) (B := K)
  have h : Derivation.adjointRepresentation K G.obj K g =
      E.toLinearMap ∘ₗ Derivation.dualCotangentMap c.toBialgHom ∘ₗ E.symm.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := E.surjective x
    have : Derivation.adjointRepresentation K G.obj K g (E y) = E (Derivation.dualCotangentMap c.toBialgHom y) := by
      rw [Derivation.cotangentLinearEquiv_dualCotangentMap, derivationComp_pointConjugationBialgEquiv,
        Derivation.mapValue_ofId_eq_pointInCounitAlgebra, Derivation.adjointRepresentation_apply]
    simpa using this
  rw [h, LinearMap.det_conj]

/-- **The modular character at the values of a cocharacter**: for a smooth group `G` over a nonarchimedean local field
`K`, the modular character of `G(K)` has the value `|t| ^ n` at `l(t)`, where `n` is the sum of the weights of `l` on
the Lie algebra of `G`, with their multiplicities. -/
theorem modularCharacter_pointsHom (l : G.obj →ₐc[K] LaurentPolynomial K) (t : Kˣ) :
    modularCharacter (Cocharacter.pointsHom K l t : Points G K) =
      (normalizedAbsoluteValue K (t : K) : ℝ≥0) ^ ∑ᶠ n : ℤ, finrank K (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l) (.ofAdd n)) * n := by
  rw [modularCharacter_eq_normalizedAbsoluteValue_det, det_adjointRepresentation_pointsHom, Units.val_zpow_eq_zpow_val,
    map_zpow₀, NNRat.cast_zpow]

end Group

namespace ParabolicSubgroup

/-! ### Borel subgroups contain the unipotent radical -/

section Borel

variable (P : ParabolicSubgroup G) [Algebra.Smooth F G.obj] {B : HopfIdeal F G.obj}

/-- A Borel subgroup over an algebraically closed field that is contained in `P` contains `N`. -/
private theorem le_unipotentIdeal_of_isBorelOverAlgClosed (hB : B.IsBorelOverAlgClosed F G) (h : P.ideal ≤ B) :
    B ≤ P.unipotentIdeal := by
  -- the unipotent radical of `P` lies in every Borel subgroup of `P`, and `N` lies in the unipotent radical of `P`
  have h₁ := (hB.map_of_le h).le_unipotentRadicalDefiningIdeal
  have h₂ := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le _ _
    (BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic P.cocharacter)
  have h₃ := HopfIdeal.comapOfSurjective_mono (Bialgebra.Quotient.mkBialgHom P.ideal.toIdeal)
    (CommHopfAlgCat.mkQuotient_surjective _ _) (h₁.trans h₂)
  rw [HopfIdeal.comapOfSurjective_map_mkBialgHom h] at h₃
  exact h₃.trans_eq (HopfIdeal.comapOfSurjective_map_mkBialgHom P.ideal_le_unipotentIdeal)

/-- **A Borel subgroup of `G` over `F` that is contained in `P` contains the group `N`.** Here `G` is any smooth affine
group. -/
theorem le_unipotentIdeal_of_isBorelOver (hB : B.IsBorelOver F G.obj) (h : P.ideal ≤ B) : B ≤ P.unipotentIdeal := by
  have : Algebra.Smooth (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj :=
    inferInstanceAs (Algebra.Smooth (AlgebraicClosure F) (TensorProduct F (AlgebraicClosure F) G.obj))
  have h₁ := (HopfIdeal.isBorel_iff_isBorelOverAlgClosed_baseChange F G.obj B).1 hB.isBorel
  have h₂ := (P.baseChange (AlgebraicClosure F)).le_unipotentIdeal_of_isBorelOverAlgClosed h₁ (by
    rw [ideal_baseChange]
    exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat _ _).2 h)
  rw [unipotentIdeal_baseChange] at h₂
  exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat _ _).1 h₂

end Borel

/-! ### Closed subgroups between `N` and `P` -/

section Between

variable (P : ParabolicSubgroup G) {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [T1Space A] [TotallyDisconnectedSpace A]

/-- **The modular character of a group between `N(A)` and `P(A)`.** Let `T` be a closed subgroup of `P(A)` that contains
`N(A)`, and let `b` be an element of `T` that lies in the center of `M(A)`, for example a value of the cocharacter of
`P`. Then the modular character of `T` at `b` is the modulus character of `P`. -/
theorem modularCharacter_eq_modulus_of_mem_center {T : Subgroup (Points G A)} [LocallyCompactSpace T]
    (hT : IsClosed (T : Set (Points G A))) (h : T ≤ P.points A) (h' : P.unipotentPoints A ≤ T) (b : T)
    (hb : (b : Points G A) ∈ P.leviPoints A) (hc : ∀ m ∈ P.leviPoints A, Commute m (b : Points G A)) :
    modularCharacter b = P.modulus A ⟨b, h b.2⟩ := by
  -- `T` is the preimage of its intersection `S` with `M(A)`
  let S : Subgroup (Points P.levi A) := T.comap ((P.points A).subtype.comp (P.ofLeviGroup A))
  have hS : IsClosed (S : Set (Points P.levi A)) :=
    hT.preimage (continuous_subtypeVal.comp (P.continuous_ofLeviGroup A))
  have : LocallyCompactSpace S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have key (g) (hg : g ∈ P.points A) : g ∈ T ↔ P.toLeviGroup A ⟨g, hg⟩ ∈ S := by
    have h₁ := T.mul_mem_cancel_left (y := (P.toLevi A ⟨g, hg⟩ : Points G A))
      (h' (P.mul_inv_toLevi_mem ⟨g, hg⟩))
    rw [inv_mul_cancel_right] at h₁
    rwa [Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype, coe_ofLeviGroup_apply,
      leviPointsMulEquiv_toLeviGroup]
  have hTS (g) : g ∈ T ↔ ∃ hg : g ∈ P.points A, P.toLeviGroup A ⟨g, hg⟩ ∈ S :=
    ⟨fun hg ↦ ⟨h hg, (key _ _).1 hg⟩, fun ⟨hg, hg'⟩ ↦ (key _ hg).2 hg'⟩
  -- the image of `b` in `S` is central, so the modular character of `S` is trivial there
  rw [P.modularCharacter_preimage hTS b, modularCharacter_eq_one_of_mem_center, mul_one]
  refine Subgroup.mem_center_iff.2 fun s ↦ Subtype.ext <| (P.leviPointsMulEquiv A).injective <| Subtype.ext ?_
  have h₁ : (P.leviPointsMulEquiv A (preimageProjection hTS b) : Points G A) = b := by
    rw [coe_preimageProjection_apply, leviPointsMulEquiv_toLeviGroup, P.toLevi_of_mem hb]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, h₁]
  exact hc _ (P.leviPointsMulEquiv A s).2

end Between

/-! ### The modular character of a Borel subgroup -/

section Modulus

/-- The **weight of the cocharacter `λ` of `P` on the determinant of the Lie algebra of `N`**: the sum of the positive
weights of `λ` on the Lie algebra of `G`, with their multiplicities. -/
noncomputable def detWeight (P : ParabolicSubgroup G) : ℤ :=
  ∑ᶠ n : Set.Ioi (0 : ℤ), finrank F (Derivation.adjointWeightSpace
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp P.cocharacter) (.ofAdd (n : ℤ))) * (n : ℤ)

/-- **The value `λ(t)` of the cocharacter of `P` acts on the determinant of the Lie algebra of `N` by a power of `t`.**
The exponent is `P.detWeight`. -/
theorem det_adjointUnipotent (P : ParabolicSubgroup G) (p : P.points F) (t : Fˣ)
    (hp : (p : Points G F) = Cocharacter.pointsHom F P.cocharacter t) :
    LinearMap.det (P.adjointUnipotent F p) = ((t ^ P.detWeight : Fˣ) : F) := by
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv F F ℤ).toBialgHom.comp P.cocharacter
  let V (n : ℤ) := Derivation.adjointWeightSpace π (.ofAdd n)
  -- the Lie algebra of `N` is the sum of the weight spaces for the positive weights
  have hU : (⨆ n ∈ Set.Ioi (0 : ℤ), V n).map
      (Derivation.cotangentLinearEquiv (R := F) (A := G.obj) (B := F)).toLinearMap =
        (P.unipotentIdeal.lieSubalgebra (B := F)).toSubmodule :=
    (BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule P.cocharacter).symm
  refine det_eq_zpow_finsum ((iSupIndep_adjointWeightSpace π).comp Multiplicative.ofAdd.injective) (Set.Ioi 0)
    ((Derivation.cotangentLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hU)) t fun x n hx ↦ Subtype.ext ?_
  rw [coe_adjointUnipotent_apply, hp]
  exact adjointRepresentation_pointsHom_apply P.cocharacter t hx

/-- **The modulus character at the values of the cocharacter**: over a nonarchimedean local field the modulus character
of `P` at `λ(t)` is the power of the normalized absolute value of `t` with the exponent `P.detWeight`. -/
theorem modulus_pointsHom {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : FiniteTypeCommHopfAlgCat.{0, 0} K} [Algebra.Smooth K G.obj] (P : ParabolicSubgroup G) (p : P.points K)
    (t : Kˣ) (hp : (p : Points G K) = Cocharacter.pointsHom K P.cocharacter t) :
    P.modulus K p = (normalizedAbsoluteValue K (t : K) : ℝ≥0) ^ P.detWeight := by
  rw [modulus_eq_normalizedAbsoluteValue_det, det_adjointUnipotent P p t hp, Units.val_zpow_eq_zpow_val, map_zpow₀,
    NNRat.cast_zpow]

/-- **The modular character of a Borel subgroup at a dominant cocharacter.** Let `G` be a smooth affine group over a
nonarchimedean local field `K`, and let `B` be a Borel subgroup of `G` over `K` that is contained in the parabolic
subgroup `P` of a cocharacter `λ`. If the value `λ(t)` lies in `B(K)`, then the modular character of `B(K)` has the
value `|t| ^ P.detWeight` there. So it can be computed from the weights of `λ` on the Lie algebra of `G`. -/
theorem modularCharacter_pointsHom_of_isBorelOver {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {G : FiniteTypeCommHopfAlgCat.{0, 0} K} [Algebra.Smooth K G.obj]
    (P : ParabolicSubgroup G) {B : HopfIdeal K G.obj} (hB : B.IsBorelOver K G.obj) (h : P.ideal ≤ B)
    {T : Subgroup (Points G K)} [LocallyCompactSpace T] (hT : ∀ x, x ∈ T ↔ ∀ f ∈ B, x.ofConv f = 0) (b : T) (t : Kˣ)
    (hb : (b : Points G K) = Cocharacter.pointsHom K P.cocharacter t) :
    modularCharacter b = (normalizedAbsoluteValue K (t : K) : ℝ≥0) ^ P.detWeight := by
  have hT' : IsClosed (T : Set (Points G K)) := by
    have : (T : Set (Points G K)) = ⋂ f ∈ B, {x : Points G K | x.ofConv f = 0} := by
      ext x
      simpa using hT x
    exact this ▸ isClosed_biInter fun f _ ↦ isClosed_eq (PointTopology.continuous_eval_ofConv f) continuous_const
  have h₁ : T ≤ P.points K := fun x hx ↦ P.mem_points_iff.2 fun f hf ↦ (hT x).1 hx f (h hf)
  have h₂ : P.unipotentPoints K ≤ T := fun x hx ↦
    (hT x).2 fun f hf ↦ P.mem_unipotentPoints_iff.1 hx f (P.le_unipotentIdeal_of_isBorelOver hB h hf)
  rw [P.modularCharacter_eq_modulus_of_mem_center hT' h₁ h₂ b (hb ▸ Cocharacter.pointsHom_mem_levi t)
    fun m hm ↦ hb ▸ P.cocharacter.commute_pointsHom_of_mem_levi hm t, P.modulus_pointsHom _ t hb]

end Modulus

end ParabolicSubgroup

end Functoriality
