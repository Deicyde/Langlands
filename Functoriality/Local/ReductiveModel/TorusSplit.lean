/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
import Functoriality.Group.CocharacterBaseChange
import Functoriality.Group.MaximalTorus.Cocharacter
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.GroupLike.FiniteGeneration
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# The split part of an unramified torus

Let `F` be a local field with the valuation ring `𝒪[F]`, and let `𝒪[Breve F]` be the valuation ring of the completion
of the maximal unramified extension of `F`. Let `Z` be a torus over `𝒪[F]` that splits over `𝒪[Breve F]`. This file
constructs a closed split torus `S` in `Z` over `𝒪[F]` such that every cocharacter of `Z` over `𝒪[F]` is a cocharacter
of `S`, and such that every point of `Z` over `F` is the product of the value of a cocharacter of `S` at a given
uniformizer and of a point over `𝒪[F]` (`exists_splitSubtorus`). The torus `S` can be trivial.

As everywhere, `Z` is given by its coordinate ring, a commutative Hopf algebra over `𝒪[F]`, and `S` by a surjective
homomorphism `π` from this ring to the group algebra of a free abelian group of finite rank, the character group of `S`.

## The proof

The proof uses only the characters of `Z` over `R = 𝒪[Breve F]`. They form a finitely generated abelian group `X`, and
they are a basis of the coordinate ring of `Z` over `R`. The Frobenius `σ` acts on `R` and on `X`, and `𝒪[F]` is the
ring of the elements of `R` that `σ` fixes.

* The homomorphisms `X → ℤ` that are invariant under `σ` factor through a quotient `q : X → X₀` of `X` that is free of
  finite rank (`exists_forall_comp_eq`). The homomorphism from the coordinate ring of `Z` over `R` to `R[X₀]` given by
  `q` commutes with `σ`. So it is defined over `𝒪[F]`, and this is `π` (`exists_monoidAlgebraBaseChange_val_eq`).
* A cocharacter of `Z` over `𝒪[F]` is a homomorphism `X → ℤ` that is invariant under `σ`, so it factors through `q`
  (`exists_cocharacter_eq`).
* Let `t` be a point of `Z` over `F`. The valuations of the values `χ(t)`, for `χ ∈ X`, define a homomorphism `X → ℤ`
  that is invariant under `σ`, so it is a cocharacter `y` of `S`. If `ϖ` is a uniformizer, then all characters have a
  value of valuation `0` at the point `t₀ = y(ϖ)⁻¹ t`. So `t₀` is a point over `R`, and it is a point over
  `𝒪[F] = F ∩ R` (`exists_eq_pointsHom_mul_mapValue`).
-/

@[expose] public section

open CategoryTheory TauCeti TauCeti.MultiplicativeType TensorProduct ValuativeRel WithConv

namespace Functoriality

/-! ### Invariant homomorphisms to the integers -/

/-- Let `σ` be an endomorphism of a finitely generated commutative group `X`. The homomorphisms `X → ℤ` that are
invariant under `σ` factor through a quotient of `X` on which `σ` is trivial and which is free of finite rank. -/
private theorem exists_forall_comp_eq {X : Type*} [CommGroup X] [Group.FG X] (σ : X →* X) :
    ∃ (r : ℕ) (q : X →* SplitTorus.characterGroup (ULift.{0} (Fin r))), Function.Surjective q ∧
      (∀ χ, q (σ χ) = q χ) ∧ ∀ y : X →* Multiplicative ℤ, (∀ χ, y (σ χ) = y χ) →
        ∃ y' : SplitTorus.characterGroup (ULift.{0} (Fin r)) →* Multiplicative ℤ, y'.comp q = y := by
  have : Module.Finite ℤ (Additive X) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  -- divide by the common kernel `N` of the invariant homomorphisms
  let N : Submodule ℤ (Additive X) :=
    ⨅ y : {y : Additive X →ₗ[ℤ] ℤ // ∀ χ : X, y (.ofMul (σ χ)) = y (.ofMul χ)}, LinearMap.ker y.1
  have hN (x : Additive X) :
      x ∈ N ↔ ∀ y : Additive X →ₗ[ℤ] ℤ, (∀ χ : X, y (.ofMul (σ χ)) = y (.ofMul χ)) → y x = 0 := by
    simp [N, Submodule.mem_iInf]
  -- the quotient is torsion-free, so it is free
  have : Module.IsTorsionFree ℤ (Additive X ⧸ N) := Submodule.isTorsionFree_quotient_iff.mpr fun c z hc hz ↦
    (hN z).mpr fun y hy ↦ by simpa [hc.ne_zero] using (hN _).mp hz y hy
  let b := (Module.finBasis ℤ (Additive X ⧸ N)).reindex Equiv.ulift.{0}.symm
  let q : X →* Multiplicative (ULift.{0} (Fin (Module.finrank ℤ (Additive X ⧸ N))) →₀ ℤ) :=
    AddMonoidHom.toMultiplicativeRight (b.repr.toLinearMap ∘ₗ N.mkQ).toAddMonoidHom
  refine ⟨_, q, ?_, fun χ ↦ ?_, fun y hy ↦ ?_⟩
  · exact Multiplicative.ofAdd.surjective.comp
      ((b.repr.surjective.comp N.mkQ_surjective).comp Additive.ofMul.surjective)
  · refine congrArg (fun x ↦ Multiplicative.ofAdd (b.repr x)) ((Submodule.Quotient.eq N).mpr ((hN _).mpr fun y hy ↦ ?_))
    rw [map_sub, hy, sub_self]
  · let y₁ : Additive X →ₗ[ℤ] ℤ := (MonoidHom.toAdditiveLeft y).toIntLinearMap
    have hy₁ : N ≤ LinearMap.ker y₁ := fun x hx ↦ (hN x).mp hx y₁ fun χ ↦ congrArg Multiplicative.toAdd (hy χ)
    let y' : Multiplicative (ULift.{0} (Fin (Module.finrank ℤ (Additive X ⧸ N))) →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (N.liftQ y₁ hy₁ ∘ₗ b.repr.symm.toLinearMap).toAddMonoidHom
    exact ⟨y', MonoidHom.ext fun χ ↦
      congrArg (fun x ↦ Multiplicative.ofAdd (N.liftQ y₁ hy₁ x)) (b.repr.symm_apply_apply (N.mkQ (.ofMul χ)))⟩

/-! ### Cocharacters and characters over an extension that splits the torus -/

section Cocharacter

variable {O R Z : Type*} [CommRing O] [CommRing R] [Algebra O R] [CommRing Z] [HopfAlgebra O Z]

/-- An automorphism `σ` of `R` over `O` commutes with a cocharacter that is defined over `O`. -/
private theorem baseChangeCocharacter_smul (l : Z →ₐc[O] LaurentPolynomial O) (σ : R ≃ₐ[O] R) (x : R ⊗[O] Z) :
    l.baseChangeCocharacter R (σ • x) = AddMonoidAlgebra.mapRingHom ℤ (σ : R →+* R) (l.baseChangeCocharacter R x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]
  | tmul a z =>
    rw [ScalarAut.smul_tmul, BialgHom.baseChangeCocharacter_tmul, BialgHom.baseChangeCocharacter_tmul]
    ext n
    simp [Algebra.ofId_apply]

/-- Suppose that `π` is given by the homomorphism `q` on the characters over `R`. Then the cocharacter `y` of the
diagonalizable group gives the homomorphism `χ ↦ y (q χ)` on the characters over `R`. -/
private theorem baseChangeCocharacter_cocharacter_val {Q : Type*} [CommGroup Q] {π : Z →ₐc[O] MonoidAlgebra O Q}
    {q : CharacterGroup O R Z →* Q} (hπ : ∀ χ, π.monoidAlgebraBaseChange R χ.val = MonoidAlgebra.single (q χ) 1)
    (y : Q →* Multiplicative ℤ) (χ : CharacterGroup O R Z) :
    (π.cocharacter y).baseChangeCocharacter R χ.val = AddMonoidAlgebra.single (y (q χ)).toAdd 1 := by
  rw [← cocharacter_monoidAlgebraBaseChange, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply]
  exact (congrArg _ (hπ χ)).trans (BialgHom.cocharacter_id_single y (q χ) 1)

variable [IsDomain R] [Module.IsTorsionFree R (R ⊗[O] Z)]

/-- Every cocharacter corresponds to a homomorphism `X → ℤ` on the group `X` of the characters over `R`. -/
private theorem exists_baseChangeCocharacter_val_eq (hZ : SplitsOver O R Z) (l : Z →ₐc[O] LaurentPolynomial O) :
    ∃ y : CharacterGroup O R Z →* Multiplicative ℤ, ∀ χ,
      l.baseChangeCocharacter R χ.val = AddMonoidAlgebra.single (y χ).toAdd 1 := by
  let e := GroupLike.evaluationBialgEquiv R (R ⊗[O] Z) hZ
  obtain ⟨y, hy⟩ := exists_cocharacter_eq_of_ker_le (π := e.symm.toBialgHom) e.symm.surjective
    (l := l.baseChangeCocharacter R) (((RingHom.injective_iff_ker_eq_bot _).mp e.symm.injective).trans_le bot_le)
  refine ⟨y, fun χ ↦ ?_⟩
  rw [← hy, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply]
  exact (congrArg _ (GroupLike.evaluationBialgEquiv_symm_val _ _ hZ χ)).trans (BialgHom.cocharacter_id_single y χ 1)

/-- **The split part.** Let `σ` be an automorphism of a faithfully flat `O`-algebra `R` with the ring of fixed points
`O`, and let `X` be the group of characters of `Z` over `R`. There is a closed split torus in `Z` over `O` such that
every homomorphism `X → ℤ` that is invariant under `σ` factors through the restriction `q` of the characters to this
split torus. -/
private theorem exists_monoidAlgebraBaseChange_val_eq [Module.FaithfullyFlat O R] (hZ : SplitsOver O R Z)
    [Group.FG (CharacterGroup O R Z)] {σ : R ≃ₐ[O] R} (hσ : ∀ a, σ a = a → a ∈ Set.range (algebraMap O R)) :
    ∃ (r : ℕ) (π : Z →ₐc[O] MonoidAlgebra O (SplitTorus.characterGroup (ULift.{0} (Fin r))))
      (q : CharacterGroup O R Z →* SplitTorus.characterGroup (ULift.{0} (Fin r))), Function.Surjective π ∧
      (∀ χ, π.monoidAlgebraBaseChange R χ.val = MonoidAlgebra.single (q χ) 1) ∧
      ∀ y : CharacterGroup O R Z →* Multiplicative ℤ, (∀ χ, y (σ • χ) = y χ) →
        ∃ y' : SplitTorus.characterGroup (ULift.{0} (Fin r)) →* Multiplicative ℤ, y'.comp q = y := by
  obtain ⟨r, q, hq, hqσ, h⟩ := exists_forall_comp_eq
    (MulDistribMulAction.toMulEquiv (CharacterGroup O R Z) σ).toMonoidHom
  -- the homomorphism `P` over `R` that is given by `q` on the characters
  let P : R ⊗[O] Z →ₐc[R] MonoidAlgebra R (SplitTorus.characterGroup (ULift.{0} (Fin r))) :=
    (MonoidAlgebra.mapDomainBialgHom R q).comp (GroupLike.evaluationBialgEquiv R (R ⊗[O] Z) hZ).symm.toBialgHom
  have hP (χ : CharacterGroup O R Z) : P χ.val = MonoidAlgebra.single (q χ) 1 := by
    simp [P]
  -- it commutes with `σ`, because this is true on the characters
  have hPσ (x : R ⊗[O] Z) : P (σ • x) = MonoidAlgebra.mapRingHom _ (σ : R →+* R) (P x) := by
    have hx : x ∈ Submodule.span R (Set.range (GroupLike.val (R := R) (A := R ⊗[O] Z))) := hZ ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [← ScalarAut.val_smul, hP, hP, MonoidAlgebra.mapRingHom_single, map_one]
      exact congrArg (MonoidAlgebra.single · 1) (hqσ χ)
    | zero => simp only [map_zero, TensorProduct.smul_zero]
    | add x y _ _ hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [ScalarAut.smul_smulₛₗ, map_smul P (σ a) (σ • x), hx, map_smul P a x]
      ext g
      simp
  -- so `P` is the base change of a homomorphism `π` over `O`
  obtain ⟨π, hπ⟩ := (BialgHom.exists_monoidAlgebraBaseChange_eq_iff (F := P)
    (FaithfulSMul.algebraMap_injective O R)).mpr fun z g ↦ hσ _ <| by
      have := congrArg (fun x ↦ x.coeff g) (hPσ (1 ⊗ₜ z))
      rw [ScalarAut.smul_tmul, map_one] at this
      simpa using this.symm
  refine ⟨r, π, q, ?_, fun χ ↦ by rw [hπ, hP], h⟩
  -- `π` is surjective, because `P` is surjective
  have hPs : Function.Surjective (π.monoidAlgebraBaseChange R) :=
    hπ ▸ (MonoidAlgebra.mapDomain_surjective hq).comp
      (GroupLike.evaluationBialgEquiv R (R ⊗[O] Z) hZ).symm.surjective
  rw [BialgHom.monoidAlgebraBaseChange_def] at hPs
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective O R π.toAlgHom.toLinearMap).mp fun x ↦ ?_
  obtain ⟨y, hy⟩ := hPs (MonoidAlgebra.scalarTensorBialgEquiv O R x)
  exact ⟨y, (MonoidAlgebra.scalarTensorBialgEquiv O R).injective hy⟩

/-- Every cocharacter of `Z` over `O` is a cocharacter of the split part. -/
private theorem exists_cocharacter_eq (hOR : Function.Injective (algebraMap O R)) (hZ : SplitsOver O R Z)
    (σ : R ≃ₐ[O] R) {Q : Type*} [CommGroup Q] {π : Z →ₐc[O] MonoidAlgebra O Q} {q : CharacterGroup O R Z →* Q}
    (hπ : ∀ χ, π.monoidAlgebraBaseChange R χ.val = MonoidAlgebra.single (q χ) 1)
    (hq : ∀ y : CharacterGroup O R Z →* Multiplicative ℤ, (∀ χ, y (σ • χ) = y χ) →
      ∃ y' : Q →* Multiplicative ℤ, y'.comp q = y) (l : Z →ₐc[O] LaurentPolynomial O) :
    ∃ y : Q →* Multiplicative ℤ, π.cocharacter y = l := by
  obtain ⟨y, hy⟩ := exists_baseChangeCocharacter_val_eq hZ l
  -- the cocharacter `l` is defined over `O`, so `y` is invariant under `σ`
  obtain ⟨y', hy'⟩ := hq y fun χ ↦ by
    have := baseChangeCocharacter_smul l σ χ.val
    rw [← ScalarAut.val_smul, hy, hy, AddMonoidAlgebra.mapRingHom_single, map_one] at this
    exact Multiplicative.toAdd.injective (AddMonoidAlgebra.single_left_injective one_ne_zero this)
  refine ⟨y', BialgHom.ext fun z ↦ AddMonoidAlgebra.mapAlgHom_injective (f := Algebra.ofId O R) hOR ?_⟩
  -- both cocharacters have the same values on the characters over `R`
  have h := AlgHom.congr_fun (AlgHom.ext_of_span_groupLike hZ
    (f := ((π.cocharacter y').baseChangeCocharacter R).toAlgHom) (g := (l.baseChangeCocharacter R).toAlgHom)
    fun χ ↦ (baseChangeCocharacter_cocharacter_val hπ y' χ).trans
      ((congrArg (fun x ↦ AddMonoidAlgebra.single x.toAdd 1) (DFunLike.congr_fun hy' χ)).trans (hy χ).symm)) (1 ⊗ₜ z)
  simpa using h

end Cocharacter

/-! ### Points -/

section Points

variable {O R Z L : Type*} [CommRing O] [CommRing R] [IsDomain R] [Algebra O R] [CommRing Z] [HopfAlgebra O Z]
  [Module.IsTorsionFree R (R ⊗[O] Z)] [CommRing L] [Algebra O L] [Algebra R L] [IsScalarTower O R L]

/-- If a character `χ` over `R` and a cocharacter `l` have the pairing `n`, then `χ (l u) = u ^ n` for all units `u`. -/
private theorem splitPointsMulEquiv_pointsHom (hZ : SplitsOver O R Z) {l : Z →ₐc[O] LaurentPolynomial O}
    {χ : CharacterGroup O R Z} {n : ℤ} (h : l.baseChangeCocharacter R χ.val = AddMonoidAlgebra.single n 1) (u : Lˣ) :
    splitPointsMulEquiv L hZ (Cocharacter.pointsHom L l u) χ = u ^ n := by
  refine Units.ext ?_
  rw [val_splitPointsMulEquiv_apply, ← AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    Cocharacter.baseChangePointsMulEquiv_pointsHom, Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply]
  exact (congrArg (laurentEval u) h).trans (laurentEval_T u n)

/-- Let `φ` be an endomorphism of `L` that extends the automorphism `σ` of `R`. If a point `b` with values in `L` is
fixed by `φ`, then `(σ χ) b = φ (χ b)` for every character `χ` over `R`. -/
private theorem splitPointsMulEquiv_smul (hZ : SplitsOver O R Z) (σ : R ≃ₐ[O] R) {φ : L →ₐ[O] L}
    (hφ : ∀ a, φ (algebraMap R L a) = algebraMap R L (σ a)) {b : WithConv (Z →ₐ[O] L)}
    (hb : φ.comp b.ofConv = b.ofConv) (χ : CharacterGroup O R Z) :
    splitPointsMulEquiv L hZ b (σ • χ) = Units.map (φ : L →* L) (splitPointsMulEquiv L hZ b χ) := by
  refine Units.ext ?_
  have := AlgHom.liftEquiv_rTensor_apply b.ofConv σ.toAlgHom φ hφ χ.val
  rw [hb] at this
  rw [val_splitPointsMulEquiv_apply, ScalarAut.val_smul, ← ScalarAut.algebraTensorProductMap_eq_smul]
  exact this.trans (congrArg φ (val_splitPointsMulEquiv_apply L hZ b χ).symm)

/-- If the values of all characters over `R` at a point `b` lie in `R`, then the values of all functions at `b` lie in
`R`. -/
private theorem ofConv_mem_range_of_forall (hZ : SplitsOver O R Z) {b : WithConv (Z →ₐ[O] L)}
    (hb : ∀ χ, (splitPointsMulEquiv L hZ b χ : L) ∈ (algebraMap R L).range) (z : Z) :
    b.ofConv z ∈ (algebraMap R L).range := by
  have h (x : R ⊗[O] Z) : AlgHom.liftEquiv O R Z L b.ofConv x ∈ (algebraMap R L).range := by
    have hx : x ∈ Submodule.span R (Set.range (GroupLike.val (R := R) (A := R ⊗[O] Z))) := hZ ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      exact val_splitPointsMulEquiv_apply L hZ b χ ▸ hb χ
    | zero => exact map_zero (AlgHom.liftEquiv O R Z L b.ofConv) ▸ zero_mem _
    | add x y _ _ hx hy => exact map_add (AlgHom.liftEquiv O R Z L b.ofConv) x y ▸ add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, Algebra.smul_def]
      exact mul_mem ⟨a, rfl⟩ hx
  simpa using h (1 ⊗ₜ z)

variable {F : Type*} [CommRing F] [Algebra O F] [Algebra F L] [IsScalarTower O F L]

/-- **The points of an unramified torus.** Let `φ` be an endomorphism of `L` over `F` that extends `σ`, and let `v` be a
homomorphism from the units of `L` to `ℤ` that is invariant under `φ` and whose kernel lies in `R`. If `F ∩ R = O`, then
every point of `Z` over `F` is the product of the value of a cocharacter of the split part at a given unit `u` of `F`
with `v u = 1` and of a point over `O`. -/
private theorem exists_eq_pointsHom_mul_mapValue (hZ : SplitsOver O R Z) (σ : R ≃ₐ[O] R) {φ : L →ₐ[F] L}
    (hφ : ∀ a, φ (algebraMap R L a) = algebraMap R L (σ a)) {v : Lˣ →* Multiplicative ℤ}
    (hvφ : ∀ x, v (Units.map (φ : L →* L) x) = v x) (hv : ∀ x, v x = 1 → (x : L) ∈ (algebraMap R L).range)
    (hO : Function.Injective (algebraMap O F))
    (hF : ∀ a, algebraMap F L a ∈ (algebraMap R L).range → a ∈ (algebraMap O F).range) {u : Fˣ}
    (hu : v (Units.map (algebraMap F L : F →* L) u) = .ofAdd 1) {Q : Type*} [CommGroup Q]
    {π : Z →ₐc[O] MonoidAlgebra O Q} {q : CharacterGroup O R Z →* Q}
    (hπ : ∀ χ, π.monoidAlgebraBaseChange R χ.val = MonoidAlgebra.single (q χ) 1)
    (hq : ∀ y : CharacterGroup O R Z →* Multiplicative ℤ, (∀ χ, y (σ • χ) = y χ) →
      ∃ y' : Q →* Multiplicative ℤ, y'.comp q = y) (t : WithConv (Z →ₐ[O] F)) :
    ∃ (y : Q →* Multiplicative ℤ) (t₀ : WithConv (Z →ₐ[O] O)),
      t = Cocharacter.pointsHom F (π.cocharacter y) u * AlgHom.mapValue (Algebra.ofId O F) t₀ := by
  let j : F →ₐ[O] L := IsScalarTower.toAlgHom O F L
  -- the homomorphism `χ ↦ v (χ t)` is invariant under `σ`, so it is a cocharacter `y` of the split part
  obtain ⟨y, hy⟩ := hq (v.comp (splitPointsMulEquiv L hZ (AlgHom.mapValue j t))) fun χ ↦
    (congrArg v (splitPointsMulEquiv_smul hZ σ (φ := φ.restrictScalars O) hφ (b := AlgHom.mapValue j t)
      (AlgHom.ext fun z ↦ by simp [j]) χ)).trans (hvφ _)
  let b := (Cocharacter.pointsHom F (π.cocharacter y) u)⁻¹ * t
  -- so `v (χ b) = 0` for every character `χ`
  have hb (χ : CharacterGroup O R Z) : v (splitPointsMulEquiv L hZ (AlgHom.mapValue j b) χ) = 1 := by
    have h₁ := splitPointsMulEquiv_pointsHom hZ (L := L) (baseChangeCocharacter_cocharacter_val hπ y χ)
      (Units.map (j : F →* L) u)
    have h₂ : v (Units.map (j : F →* L) u) = .ofAdd 1 := hu
    have h₃ : y (q χ) = v (splitPointsMulEquiv L hZ (AlgHom.mapValue j t) χ) := DFunLike.congr_fun hy χ
    rw [map_mul, map_mul, map_inv, map_inv, mul_apply, inv_apply, Cocharacter.mapValue_pointsHom, map_mul, map_inv,
      ← h₃]
    refine (congrArg (fun x ↦ (v x)⁻¹ * y (q χ)) h₁).trans ?_
    rw [map_zpow, h₂, inv_mul_eq_one, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  -- hence `b` is a point over `R`, and its values lie in the intersection `O` of `F` and `R`
  obtain ⟨t₀, ht₀⟩ := (AlgHom.mem_mrange_mapValue_iff (φ := Algebra.ofId O F) hO (f := b)).mpr fun z ↦ hF _ <| by
    simpa [j] using ofConv_mem_range_of_forall hZ (fun χ ↦ hv _ (hb χ)) z
  exact ⟨y, t₀, by rw [ht₀, mul_inv_cancel_left]⟩

end Points

/-! ### Tori over the valuation ring of a local field -/

section LocalField

open MaxUnramifiedCompletion

universe u

/-- If `Z` is a split torus over a domain `R`, then its coordinate ring over `R` is torsion-free and spanned by the
characters, and the characters form a finitely generated group. -/
private theorem splitsOver_of_splitTorus {O R : Type u} [CommRing O] [CommRing R] [IsDomain R] [Algebra O R]
    {Z : FiniteTypeCommHopfAlgCat.{u, u} O}
    (hZ : splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.baseChange (K := R) Z)) :
    Module.IsTorsionFree R (R ⊗[O] Z.obj) ∧ SplitsOver O R Z.obj ∧ Group.FG (CharacterGroup O R Z.obj) := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff R _).mp hZ
  let e : MonoidAlgebra R (SplitTorus.characterGroup (ULift.{u} (Fin n))) ≃ₐc[R] R ⊗[O] Z.obj :=
    CommHopfAlgCat.ofIso ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R) (CommHopfAlgCat.{u} R)).mapIso i)
  have hfree : Module.IsTorsionFree R (R ⊗[O] Z.obj) := by
    have := Module.Free.of_equiv (M := MonoidAlgebra R (SplitTorus.characterGroup (ULift.{u} (Fin n))))
      e.toCoalgEquiv.toLinearEquiv
    infer_instance
  have hspan := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv e.toCoalgEquiv).mp
    (MonoidAlgebra.groupLikeSetSpan_eq_top R _)
  exact ⟨hfree, Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp hspan,
    GroupLike.fg_of_finiteType_of_groupLikeSetSpan_eq_top R (R ⊗[O] Z.obj)
      (FiniteTypeCommHopfAlgCat.baseChange (K := R) Z).property hspan⟩

/-- **The split part of an unramified torus.** Let `F` be a local field, and let `Z` be a torus over `𝒪[F]` that splits
over the valuation ring of the completion of the maximal unramified extension of `F`. There is a closed split torus in
`Z` over `𝒪[F]`, given by a surjective homomorphism `π` of coordinate rings, with the following properties:

* every cocharacter of `Z` over `𝒪[F]` is a cocharacter of the split torus;
* every point of `Z` over `F` is the product of the value of a cocharacter of the split torus at a given uniformizer
  and of a point over `𝒪[F]`. -/
theorem exists_splitSubtorus {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Z : FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]}
    (hZ : splitTorusCommHopfAlgProperty 𝒪[Breve F] (FiniteTypeCommHopfAlgCat.baseChange (K := 𝒪[Breve F]) Z)) :
    ∃ (r : ℕ) (π : Z.obj →ₐc[𝒪[F]] MonoidAlgebra 𝒪[F] (SplitTorus.characterGroup (ULift.{0} (Fin r)))),
      Function.Surjective π ∧ (∀ l : Z.obj →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F], ∃ y, π.cocharacter y = l) ∧
      ∀ ϖ : 𝒪[F], Irreducible ϖ → ∀ u : Fˣ, (u : F) = ϖ → ∀ t : WithConv (Z.obj →ₐ[𝒪[F]] F),
        ∃ (y : SplitTorus.characterGroup (ULift.{0} (Fin r)) →* Multiplicative ℤ) (t₀ : WithConv (Z.obj →ₐ[𝒪[F]] 𝒪[F])),
          t = Cocharacter.pointsHom F (π.cocharacter y) u * AlgHom.mapValue (Algebra.ofId 𝒪[F] F) t₀ := by
  obtain ⟨_, hsplit, _⟩ := splitsOver_of_splitTorus hZ
  have : Module.FaithfullyFlat 𝒪[F] 𝒪[Breve F] := .of_flat_of_isLocalHom
  obtain ⟨r, π, q, hπs, hπ, hq⟩ := exists_monoidAlgebraBaseChange_val_eq hsplit (σ := integerFrobenius F) fun a ha ↦
    (fixedPoints_integerFrobenius F).le ha
  refine ⟨r, π, hπs, exists_cocharacter_eq (FaithfulSMul.algebraMap_injective 𝒪[F] 𝒪[Breve F]) hsplit
    (integerFrobenius F) hπ hq, fun ϖ hϖ u hu t ↦ ?_⟩
  have hu' := (isUniformizer_iff_exists_irreducible F u).mpr ⟨ϖ, hϖ, hu.symm⟩
  -- the points over `F`: the valuation of `Breve F` is invariant under the Frobenius
  refine exists_eq_pointsHom_mul_mapValue (L := Breve F) hsplit (integerFrobenius F)
    (φ := (MaxUnramifiedCompletion.frobenius F : Breve F →ₐ[F] Breve F)) (fun a ↦ ?_)
    (v := (valuation (Breve F)).normalizedValuation)
    (fun x ↦ DFunLike.congr_fun normalizedValuation_comp_frobenius x) (fun x hx ↦ ?_) Subtype.val_injective
    (fun a ha ↦ ?_) (normalizedValuation_algebraMap_of_isUniformizer hu') hπ hq t
  · exact (coe_integerFrobenius_apply a).symm
  · exact ⟨⟨x, ((valuation (Breve F)).normalizedValuation_eq_one_iff.mp hx).le⟩, rfl⟩
  · obtain ⟨b, hb⟩ := ha
    exact ⟨⟨a, (Valuation.HasExtension.val_map_le_one_iff (valuation F) (valuation (Breve F)) a).mp (hb ▸ b.2)⟩, rfl⟩

end LocalField

end Functoriality
