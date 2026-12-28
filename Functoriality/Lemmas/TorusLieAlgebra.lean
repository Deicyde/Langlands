/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.PinnedAutomorphisms
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent

/-!
# The Lie algebra of a maximal torus of a reductive group

Let `G` be an affine group over a field `k` with a split maximal torus `T`, and let `𝔤` be its Lie algebra. A tangent
vector `d` of `T` is determined by its values `d χ` on the characters `χ` of `T`, and these values can be any additive
function from the characters to `k` (`characterDifferential`, `characterDifferentialEquiv`). The map `torusLie` sends
`d` to `𝔤`, and `⁅d, x⁆ = d χ • x` for every vector `x` of weight `χ` (`torusLie_lie`). A cocharacter `c` of `T` is
given by its pairing with the characters. Its tangent vector is `cocharacterLie T c`.

## Main results

Let `G` be connected and reductive, and let the characteristic of `k` be zero.

* `exists_sub_torusLie_mem_derivedSeries`: `𝔤` is the sum of the Lie algebra of `T` and the derived algebra.
* `exists_lie_eq_torusLie`: if `k` is algebraically closed and `x` is a root vector of the root `α`, then the coroot of
  `α` is the bracket of `x` with a vector of weight `-α`. The coroot is characterized here by its reflection, which has
  to belong to the Weyl group.

*Proof of the second result.* There is a vector `y` of weight `-α` with `⁅x, y⁆ ≠ 0`. This bracket is a tangent vector
`z` of `T`.

* `z α ≠ 0` (`characterDifferential_ne_zero_of_lie_eq`). Otherwise `z` commutes with `x` and `y`. Then `ad z` is the
  commutator of `ad x` and `ad y` and commutes with both, so its only eigenvalue is `0`
  (`eq_zero_of_hasEigenvalue_lie`). Hence all roots vanish on `z`, and `z` is central. As a bracket `z` also lies in the
  derived algebra, so `z = 0`.
* Let `g` be a point of the normalizer of `T` that induces the reflection. It exchanges the lines of weight `α` and
  `-α`, so it maps `z` to a multiple of `z`. The values on `α` show that it maps `z` to `-z`. Therefore
  `2 * z χ = c χ * z α` for all characters `χ`, where `c` is the coroot, and `z` is a nonzero multiple of `c`.

## References

* J. E. Humphreys, *Introduction to Lie algebras and representation theory* (1972), §8.3: brackets of opposite root
  vectors in a semisimple Lie algebra.
-/

@[expose] public section

open CategoryTheory Module TauCeti

universe u

namespace Functoriality

/-! ### An eigenvalue argument -/

/-- If the commutator of `f` and `g` commutes with `f` and `g`, then its only eigenvalue is zero. -/
theorem eq_zero_of_hasEigenvalue_lie {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f g : End K V} (hf : Commute (f * g - g * f) f) (hg : Commute (f * g - g * f) g) {μ : K}
    (hμ : (f * g - g * f).HasEigenvalue μ) : μ = 0 := by
  set h := f * g - g * f with hh
  have hfW : ∀ v ∈ h.eigenspace μ, f v ∈ h.eigenspace μ := fun v hv ↦ by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [← mul_apply_eq_comp, hf.eq, mul_apply_eq_comp, hv, map_smul]
  have hgW : ∀ v ∈ h.eigenspace μ, g v ∈ h.eigenspace μ := fun v hv ↦ by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [← mul_apply_eq_comp, hg.eq, mul_apply_eq_comp, hv, map_smul]
  have h₁ : f.restrict hfW * g.restrict hgW - g.restrict hgW * f.restrict hfW = μ • 1 := by
    ext v
    exact End.mem_eigenspace_iff.mp v.2
  have h₂ := congrArg (LinearMap.trace K (h.eigenspace μ)) h₁
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one, smul_eq_mul, eq_comm] at h₂
  have : Nontrivial (h.eigenspace μ) := Submodule.nontrivial_iff_ne_bot.mpr hμ
  exact (mul_eq_zero.mp h₂).resolve_right (Nat.cast_ne_zero.mpr finrank_pos.ne')

/-! ### Tangent vectors of a torus -/

section Torus

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]

/-- The values of a tangent vector of a diagonalizable group on the characters. -/
noncomputable def characterDifferential :
    Derivation R (MonoidAlgebra R (Multiplicative M))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative M)) R) →ₗ[R] M →+ R where
  toFun d :=
    { toFun χ := Bialgebra.CounitAlgebra.algEquivSelf R _ R (d (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1))
      map_zero' := Derivation.algEquivSelf_apply_single_one d
      map_add' χ ψ := by
        have h (x : Multiplicative M) (m : Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative M)) R) :
            MonoidAlgebra.single x (1 : R) • m = m := by
          rw [Algebra.smul_def, Bialgebra.CounitAlgebra.algebraMap_apply, MonoidAlgebra.counit_single,
            CommSemiring.counit_apply, map_one]
          exact one_mul m
        rw [ofAdd_add, ← map_add, ← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, d.leibniz, one_mul, h, h,
          add_comm] }
  map_add' d d' := AddMonoidHom.ext fun χ ↦
    map_add (Bialgebra.CounitAlgebra.algEquivSelf R _ R) (d (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) _
  map_smul' a d := AddMonoidHom.ext fun χ ↦
    map_smul (Bialgebra.CounitAlgebra.algEquivSelf R _ R) a (d (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1))

/-- The value of a tangent vector on the character `χ` is its value on the function `χ`. -/
theorem characterDifferential_apply (d : Derivation R (MonoidAlgebra R (Multiplicative M))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative M)) R)) (χ : M) :
    characterDifferential d χ =
      Bialgebra.CounitAlgebra.algEquivSelf R _ R (d (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) :=
  rfl

/-- A tangent vector of a diagonalizable group is determined by its values on the characters. -/
theorem characterDifferential_injective : Function.Injective (characterDifferential (R := R) (M := M)) := by
  intro d d' h
  refine Derivation.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single χ a =>
    rw [← mul_one a, ← smul_eq_mul, ← MonoidAlgebra.smul_single, Derivation.map_smul, Derivation.map_smul]
    exact congrArg (a • ·) ((Bialgebra.CounitAlgebra.algEquivSelf R _ R).injective (DFunLike.congr_fun h χ.toAdd))

/-- Every additive map from the characters of a split torus to the base ring comes from a tangent vector. -/
theorem exists_characterDifferential_eq {ι : Type*} [Finite ι] (c : (ι →₀ ℤ) →+ R) :
    ∃ d, characterDifferential (R := R) d = c := by
  let e := SplitTorus.tangentLinearEquiv (R := R) (B := R) (I := ι)
  refine ⟨e.symm fun i ↦ c (Finsupp.single i 1), Finsupp.addHom_ext' fun j ↦ AddMonoidHom.ext_int ?_⟩
  exact (SplitTorus.tangentLinearEquiv_apply _ j).symm.trans
    (congrFun (e.apply_symm_apply fun i ↦ c (Finsupp.single i 1)) j)

/-- Tangent vectors of a split torus are the additive maps from the characters to the base ring. -/
noncomputable def characterDifferentialEquiv (ι : Type*) [Finite ι] :
    Derivation R (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))) R) ≃ₗ[R] (ι →₀ ℤ) →+ R :=
  LinearEquiv.ofBijective characterDifferential ⟨characterDifferential_injective, exists_characterDifferential_eq⟩

/-- The tangent vector that belongs to an additive map `c` has the values of `c` on the characters. -/
theorem characterDifferential_characterDifferentialEquiv_symm {ι : Type*} [Finite ι] (c : (ι →₀ ℤ) →+ R) :
    characterDifferential ((characterDifferentialEquiv (R := R) ι).symm c) = c :=
  (characterDifferentialEquiv (R := R) ι).apply_symm_apply c

end Torus

/-! ### The Lie algebra of a maximal torus -/

section Group

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

local notation "𝔤" => Dual k (Bialgebra.CotangentSpace k H)

/-- The differential of the inclusion of a split maximal torus, as a map to the dual of the cotangent space. -/
noncomputable def torusLie (T : SplitMaximalTorus k H r) :
    Derivation k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
      (Bialgebra.CounitAlgebra k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) k) →ₗ⁅k⁆ 𝔤 :=
  Derivation.cotangentDualLieEquiv.symm.toLieHom.comp (derivationCompLieHom (B := k) T.coordinateMap.hom)

/-- `torusLie` in the model of the Lie algebra by derivations. -/
theorem cotangentDualLieEquiv_torusLie (T : SplitMaximalTorus k H r) (d) :
    Derivation.cotangentDualLieEquiv (torusLie T d) = derivationCompLieHom (B := k) T.coordinateMap.hom d :=
  LieEquiv.apply_symm_apply _ _

/-- `torusLie` in terms of the composition of a derivation with the restriction of functions to the torus. -/
theorem torusLie_eq (T : SplitMaximalTorus k H r) (d) :
    torusLie T d = Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) T.coordinateMap.hom d) :=
  congrArg Derivation.cotangentDualLieEquiv.symm (derivationCompLieHom_apply _ d)

/-- The Lie algebra of the torus is contained in the Lie algebra of the group. -/
theorem torusLie_injective (T : SplitMaximalTorus k H r) : Function.Injective (torusLie T) :=
  Derivation.cotangentDualLieEquiv.symm.injective.comp (derivationCompLieHom_injective_of_surjective _ T.surjective)

/-- The Lie algebra of the torus acts on a weight space through the differential of the weight. -/
theorem torusLie_lie (T : SplitMaximalTorus k H r) (d) {χ : ULift.{u} (Fin r) →₀ ℤ} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
    ⁅torusLie T d, x⁆ = characterDifferential d χ • x := by
  rw [torusLie_eq]
  exact Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hx

/-- The tangent vector of a cocharacter of the torus. A cocharacter is given as an additive function on the
characters. -/
noncomputable def cocharacterLie (T : SplitMaximalTorus k H r) : ((ULift.{u} (Fin r) →₀ ℤ) →+ ℤ) →+ 𝔤 where
  toFun c := torusLie T ((characterDifferentialEquiv _).symm ((Int.castAddHom k).comp c))
  map_zero' := by rw [AddMonoidHom.comp_zero, map_zero, map_zero]
  map_add' _ _ := by rw [AddMonoidHom.comp_add, map_add, map_add]

/-- The definition of the tangent vector of a cocharacter. -/
theorem cocharacterLie_apply (T : SplitMaximalTorus k H r) (c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ) :
    cocharacterLie T c = torusLie T ((characterDifferentialEquiv _).symm ((Int.castAddHom k).comp c)) :=
  rfl

/-- The tangent vector of a cocharacter acts on a weight space through the pairing. -/
theorem cocharacterLie_lie (T : SplitMaximalTorus k H r) (c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ)
    {χ : ULift.{u} (Fin r) →₀ ℤ} {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
    ⁅cocharacterLie T c, x⁆ = c χ • x := by
  rw [cocharacterLie_apply, torusLie_lie T _ hx, characterDifferential_characterDifferentialEquiv_symm,
    AddMonoidHom.comp_apply, Int.coe_castAddHom, Int.cast_smul_eq_zsmul]

/-- In characteristic zero a cocharacter is determined by its tangent vector. -/
theorem cocharacterLie_injective [CharZero k] (T : SplitMaximalTorus k H r) : Function.Injective (cocharacterLie T) :=
  fun _ _ h ↦ AddMonoidHom.ext fun χ ↦ Int.cast_injective (α := k)
    (DFunLike.congr_fun ((characterDifferentialEquiv _).symm.injective (torusLie_injective T h)) χ)

/-- A vector of a weight space lies in the derived algebra if the weight has a nonzero pairing with a cocharacter. -/
theorem mem_derivedSeries_of_mem_adjointWeightSpace [CharZero k] (T : SplitMaximalTorus k H r)
    {c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} {χ : ULift.{u} (Fin r) →₀ ℤ} (hc : c χ ≠ 0) {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
    x ∈ LieAlgebra.derivedSeries k 𝔤 1 :=
  mem_derivedSeries_of_lie_eq_smul (t := cocharacterLie T c) (a := (c χ : k)) (Int.cast_ne_zero.mpr hc)
    (by rw [cocharacterLie_lie T c hx, Int.cast_smul_eq_zsmul])

/-- A statement about the Lie algebra holds if it holds for the vectors of the weight spaces and is additive. -/
theorem weightSpace_induction (T : SplitMaximalTorus k H r) {p : 𝔤 → Prop}
    (mem : ∀ χ : ULift.{u} (Fin r) →₀ ℤ,
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ), p x)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (x : 𝔤) : p x := by
  have hx : x ∈ ⨆ χ, Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
    let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    rw [(Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx => exact mem χ.toAdd x hx
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- An element of the Lie algebra of the torus on which all roots vanish is central. -/
theorem torusLie_mem_center (T : SplitMaximalTorus k H r) {d}
    (hd : ∀ χ : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        characterDifferential d χ = 0) : torusLie T d ∈ LieAlgebra.center k 𝔤 := by
  refine (LieModule.mem_maxTrivSubmodule k 𝔤 𝔤 _).mpr fun y ↦ ?_
  rw [← lie_skew, neg_eq_zero]
  refine weightSpace_induction T (p := fun y ↦ ⁅torusLie T d, y⁆ = 0) (fun χ x hx ↦ ?_) (lie_zero _)
    (fun x y hx hy ↦ by rw [lie_add, hx, hy, add_zero]) y
  rw [torusLie_lie T d hx]
  by_cases h₀ : χ = 0
  · rw [h₀, map_zero, zero_smul]
  by_cases hx₀ : x = 0
  · rw [hx₀, smul_zero]
  rw [hd χ ((Derivation.mem_nontrivialAdjointWeights ..).mpr
    ⟨fun h ↦ h₀ (ofAdd_eq_one.mp h), (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx₀⟩⟩), zero_smul]

/-- A point that normalizes a diagonalizable group permutes its weight spaces in the Lie algebra. -/
theorem basePointsRepresentation_mem_adjointWeightSpace {M : Type*} [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M}
    {g : WithConv (H →ₐ[k] k)} {w : M ≃* M} (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr k k w).toAlgHom.comp π.toAlgHom) {χ : M} {v : 𝔤}
    (hv : v ∈ Derivation.adjointWeightSpace π χ) :
    Comodule.basePointsRepresentation 𝔤 g v ∈ Derivation.adjointWeightSpace π (w χ) := by
  rw [Derivation.adjointWeightSpace_eq_weightSpace] at hv ⊢
  exact DiagonalizableGroup.basePointsRepresentation_mem_weightSpace π g w hg hv

/-- The adjoint action of a point that normalizes the torus, on the Lie algebra of the torus. -/
theorem exists_basePointsRepresentation_torusLie_eq (T : SplitMaximalTorus k H r) {g : WithConv (H →ₐ[k] k)}
    {w : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hg : T.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr k k (AddEquiv.toMultiplicative w)).toAlgHom.comp T.coordinateMap.hom.toAlgHom) (d) :
    ∃ d', Comodule.basePointsRepresentation 𝔤 g (torusLie T d') = torusLie T d ∧
      ∀ χ, characterDifferential d' χ = characterDifferential d (w χ) := by
  let d' := derivationComp (B := k) (MonoidAlgebra.domCongrBialgEquiv k k (AddEquiv.toMultiplicative w)).toBialgHom d
  have h : Comodule.basePointsRepresentation 𝔤 g⁻¹ (torusLie T d) = torusLie T d' := by
    apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
    rw [← Derivation.dualCotangentMap_pointConjugationBialgEquiv, Derivation.cotangentLinearEquiv_dualCotangentMap,
      ← Derivation.cotangentDualLieEquiv_apply, ← Derivation.cotangentDualLieEquiv_apply,
      cotangentDualLieEquiv_torusLie, cotangentDualLieEquiv_torusLie, derivationCompLieHom_apply,
      derivationCompLieHom_apply]
    refine Derivation.ext fun a ↦ ?_
    rw [derivationComp_apply, derivationComp_apply, derivationComp_apply, derivationComp_apply]
    have h₁ := DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g⁻¹) a
    exact congrArg d ((congrArg T.coordinateMap.hom h₁).trans (DFunLike.congr_fun hg a))
  refine ⟨d', ?_, fun χ ↦ ?_⟩
  · rw [← h]
    exact Representation.self_inv_apply _ g _
  · rw [characterDifferential_apply, characterDifferential_apply, derivationComp_apply]
    have h₁ : (MonoidAlgebra.domCongrBialgEquiv k k (AddEquiv.toMultiplicative w)).toBialgHom
        (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1) = MonoidAlgebra.single (Multiplicative.ofAdd (w χ)) 1 :=
      MonoidAlgebra.domCongr_single ..
    exact congrArg (fun f ↦ Bialgebra.CounitAlgebra.algEquivSelf k _ k (d f)) h₁

variable [CharZero k]

/-- The weight space of the trivial character is the Lie algebra of the torus. -/
theorem mem_adjointWeightSpace_zero_iff (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : 𝔤} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (0 : ULift.{u} (Fin r) →₀ ℤ)) ↔
      ∃ d, torusLie T d = x := by
  refine (T.mem_adjointWeightSpace_one_iff hH).trans ?_
  rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range]
  refine exists_congr fun d ↦ ?_
  rw [torusLie_eq, LieEquiv.symm_apply_eq, Derivation.cotangentDualLieEquiv_apply, derivationCompLieHom_apply]

/-- The Lie algebra of the torus is commutative. -/
theorem torusLie_lie_torusLie (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (d d') : ⁅torusLie T d, torusLie T d'⁆ = 0 := by
  rw [torusLie_lie T d ((mem_adjointWeightSpace_zero_iff hH T).mpr ⟨d', rfl⟩), map_zero, zero_smul]

/-- The Lie algebra is the sum of the Lie algebra of the torus and of the derived algebra. -/
theorem exists_sub_torusLie_mem_derivedSeries (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (x : 𝔤) : ∃ d, x - torusLie T d ∈ LieAlgebra.derivedSeries k 𝔤 1 := by
  refine weightSpace_induction T (p := fun x ↦ ∃ d, x - torusLie T d ∈ LieAlgebra.derivedSeries k 𝔤 1)
    (fun χ x hx ↦ ?_) ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩ ?_ x
  · by_cases hχ : χ = 0
    · subst hχ
      obtain ⟨d, rfl⟩ := (mem_adjointWeightSpace_zero_iff hH T).mp hx
      exact ⟨d, by rw [sub_self]; exact zero_mem _⟩
    · obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hχ
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact mem_derivedSeries_of_mem_adjointWeightSpace T
        (c := FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) i) hi hx
  · rintro x y ⟨d, hd⟩ ⟨d', hd'⟩
    refine ⟨d + d', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hd hd'

variable [IsAlgClosed k]

/-- In a reductive Lie algebra only `0` is central and lies in the derived algebra. -/
theorem eq_zero_of_mem_center_of_mem_derivedSeries
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) {x : 𝔤}
    (h₁ : x ∈ LieAlgebra.center k 𝔤) (h₂ : x ∈ LieAlgebra.derivedSeries k 𝔤 1) : x = 0 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  exact (LieSubmodule.mem_bot _).mp ((isCompl_center_derivedSeries k 𝔤).disjoint.le_bot ⟨h₁, h₂⟩)

/-- Let `x` and `y` be vectors of opposite root spaces whose bracket is not zero. Then the root does not vanish on the
bracket. -/
theorem characterDifferential_ne_zero_of_lie_eq
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (T : SplitMaximalTorus k H r)
    {α : ULift.{u} (Fin r) →₀ ℤ} {x y : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α))) {d}
    (hd : torusLie T d = ⁅x, y⁆) (hxy : ⁅x, y⁆ ≠ 0) : characterDifferential d α ≠ 0 := by
  intro h₀
  have h₁ : ⁅torusLie T d, x⁆ = 0 := by rw [torusLie_lie T d hx, h₀, zero_smul]
  have h₂ : ⁅torusLie T d, y⁆ = 0 := by rw [torusLie_lie T d hy, map_neg, h₀, neg_zero, zero_smul]
  refine hxy (eq_zero_of_mem_center_of_mem_derivedSeries hH (hd ▸ torusLie_mem_center T fun χ hχ ↦ ?_)
    (LieAlgebra.lie_mem_derivedSeries_one x y))
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((Derivation.mem_nontrivialAdjointWeights ..).mp hχ).2
  let f := LieAlgebra.ad k 𝔤 x
  let g := LieAlgebra.ad k 𝔤 y
  have hfg : f * g - g * f = LieAlgebra.ad k 𝔤 (torusLie T d) := by
    rw [hd, LieHom.map_lie]
    rfl
  have hcomm {z : 𝔤} (hz : ⁅torusLie T d, z⁆ = 0) : Commute (f * g - g * f) (LieAlgebra.ad k 𝔤 z) := by
    rw [hfg, commute_iff_lie_eq, ← LieHom.map_lie, hz, map_zero]
  refine eq_zero_of_hasEigenvalue_lie (f := f) (g := g) (hcomm h₁) (hcomm h₂) ?_
  rw [hfg]
  exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (torusLie_lie T d hv), hv₀⟩

/-- **Coroots as brackets.** Let `x` be a root vector of the root `α`. Let `c` be an additive function on the characters
with `c α = 2` such that the reflection `χ ↦ χ - c χ • α` belongs to the Weyl group. Then the tangent vector `c` of the
torus is the bracket of `x` with a vector of the opposite root space. -/
theorem exists_lie_eq_torusLie (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} {c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ} (hc : c α = 2)
    (hw : ∃ w : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ), (∀ χ, w χ = χ - c χ • α) ∧
      AddEquiv.toMultiplicative w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) {x : 𝔤}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) (hx₀ : x ≠ 0) {d}
    (hd : ∀ χ, characterDifferential d χ = (c χ : k)) :
    ∃ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)), ⁅x, y⁆ = torusLie T d := by
  have hα₀ : α ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact absurd hc (by decide)
  have hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    (Derivation.mem_nontrivialAdjointWeights ..).mpr
      ⟨fun h ↦ hα₀ (ofAdd_eq_one.mp h), (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx₀⟩⟩
  have hα' := (T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr hα
  obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH hα₀ hx hx₀
  have hy₀ : y ≠ 0 := fun h ↦ hxy (by rw [h, lie_zero])
  have h₀ : Multiplicative.ofAdd α * Multiplicative.ofAdd (-α) = Multiplicative.ofAdd 0 := by
    rw [← ofAdd_add, add_neg_cancel]
  obtain ⟨z, hz⟩ : ∃ z, torusLie T z = ⁅x, y⁆ :=
    (mem_adjointWeightSpace_zero_iff hH T).mp (h₀ ▸ Derivation.lie_mem_adjointWeightSpace_mul hx hy)
  have hzα := characterDifferential_ne_zero_of_lie_eq hH T hx hy hz hxy
  -- a point of the normalizer that acts as the reflection
  obtain ⟨w, hwχ, hw⟩ := hw
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff ..).mp hw
  have hwα : w α = -α := by
    rw [hwχ, hc]
    module
  have hwα' : w (-α) = α := by rw [map_neg, hwα, neg_neg]
  have hgx := basePointsRepresentation_mem_adjointWeightSpace hg hx
  have hgy := basePointsRepresentation_mem_adjointWeightSpace hg hy
  obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_adjointWeightSpace hH T hα' hy hy₀ (congrArg Multiplicative.ofAdd hwα ▸ hgx)
  obtain ⟨b, hb⟩ := exists_smul_eq_of_mem_adjointWeightSpace hH T hα hx hx₀ (congrArg Multiplicative.ofAdd hwα' ▸ hgy)
  have h₁ : Comodule.basePointsRepresentation 𝔤 g (torusLie T z) = (-(a * b)) • torusLie T z := by
    rw [hz, Derivation.basePointsRepresentation_adjointComodule_bracket, ← ha, ← hb, smul_lie, lie_smul, smul_smul,
      ← lie_skew, smul_neg, neg_smul]
  obtain ⟨z', hz', hz''⟩ := exists_basePointsRepresentation_torusLie_eq T hg z
  -- compare the values on the characters
  have h₂ : z = (-(a * b)) • z' := by
    refine torusLie_injective T (Function.LeftInverse.injective
      (Representation.inv_self_apply (Comodule.basePointsRepresentation 𝔤) g) ?_)
    rw [h₁, map_smul, map_smul, hz']
  have h₃ (χ) : characterDifferential z χ =
      -(a * b) * (characterDifferential z χ - c χ * characterDifferential z α) := by
    conv_lhs => rw [h₂, map_smul, AddMonoidHom.smul_apply, hz'', hwχ, map_sub, map_zsmul, zsmul_eq_mul, smul_eq_mul]
  have h₄ : -(a * b) = -1 := by
    have h := h₃ α
    rw [hc] at h
    refine mul_right_cancel₀ hzα ?_
    push_cast at h
    linear_combination h
  refine ⟨(2 / characterDifferential z α) • y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [lie_smul, ← hz, ← map_smul]
  refine congrArg _ (characterDifferential_injective (AddMonoidHom.ext fun χ ↦ ?_))
  have h := h₃ χ
  rw [h₄] at h
  rw [map_smul, AddMonoidHom.smul_apply, hd, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hzα]
  linear_combination h

end Group

end Functoriality
