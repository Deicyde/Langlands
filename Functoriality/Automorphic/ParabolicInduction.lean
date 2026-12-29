/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.Basic
public import Functoriality.Group.ParabolicInduction

/-!
# Induced representations as spaces of functions on `G(𝔸)`

Let `P` be a parabolic subgroup of `G` with unipotent subgroup `N` and Levi quotient `M`. The vectors of the normalized
induction of a representation `τ` of `M(𝔸)` are functions on `G(𝔸)` with values in the space of `τ`. If `τ` is a space
of functions on `M(𝔸)`, for example of automorphic forms, then one can take the value at `1 ∈ M(𝔸)` and gets a space of
complex functions on `G(𝔸)`. This is the form in which induced representations occur in the theory of constant terms and
Eisenstein series. This file shows that nothing is lost, and describes the functions that one gets.

* `ParabolicSubgroup.inductionToFunctions τ ℓ`: for a linear form `ℓ` on the space of `τ`, the intertwining map from the
  induced representation to the functions on `G(A)` that maps `f` to `g ↦ ℓ (f g)`. The functions in its image are left
  invariant under `N(A)` (`inductionToFunctions_unipotent_mul`). It is injective if no vector `v ≠ 0` satisfies
  `ℓ (τ m v) = 0` for all `m` (`inductionToFunctions_injective`).
* `ParabolicSubgroup.inducedFunctions σ`: for a space `σ` of functions on `M(A)` that is stable under right translation,
  the space of the functions `φ` on `G(A)` that are right invariant under an open subgroup, left invariant under `N(A)`,
  and such that `m ↦ δ_P(m) ^ (-1 / 2) * φ (m * g)` lies in `σ` for all `g`.
* `ParabolicSubgroup.inducedFunctionsEquiv σ`: the normalized induction of `σ` is isomorphic to `inducedFunctions σ`, by
  `f ↦ (g ↦ (f g) 1)`.
* `ParabolicSubgroup.apply_rational_mul_of_mem_inducedFunctions`: let `A = 𝔸` be the ring of adeles, and let the
  functions in `σ` be left invariant under `M(F)`. Then the functions in `inducedFunctions σ` are left invariant under
  `P(F)`. So they are functions on `N(𝔸) P(F) \ G(𝔸)`. The factor `δ_P ^ (1 / 2)` does not disturb this, because it is
  trivial on `P(F)` by the product formula.
-/

@[expose] public section

open TauCeti Topology WithConv
open scoped NNReal PlaceCompletionExtension RestrictedProduct TauCeti.PointTopology

namespace Functoriality

/-- The value at `1`, as a linear form on a space of functions on a group that is stable under right translation. -/
noncomputable def evalOne {𝒢 : Type} [Group 𝒢] (σ : Subrepresentation (rightTranslation 𝒢)) :
    Module.Dual ℂ σ.toSubmodule :=
  (LinearMap.proj (1 : 𝒢)).comp σ.toSubmodule.subtype

/-- The linear form `evalOne` is the value at `1`. -/
@[simp]
theorem evalOne_apply {𝒢 : Type} [Group 𝒢] {σ : Subrepresentation (rightTranslation 𝒢)} (f : σ.toSubmodule) :
    evalOne σ f = f.val 1 :=
  rfl

/-- The value at `1` of the right translate of `f` by `m` is the value of `f` at `m`. -/
theorem evalOne_toRepresentation_apply {𝒢 : Type} [Group 𝒢] {σ : Subrepresentation (rightTranslation 𝒢)} (m : 𝒢)
    (f : σ.toSubmodule) : evalOne σ (σ.toRepresentation m f) = f.val m :=
  congrArg f.val (one_mul m)

namespace ParabolicSubgroup

section Field

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)
variable {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [T1Space A]

/-! ### The functions that belong to a linear form -/

section LinearForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Points P.levi A) V) (ℓ : Module.Dual ℂ V)

/-- Let `τ` be a representation of `M(A)` on `V` and `ℓ` a linear form on `V`. A vector `f` of the normalized induction
of `τ` gives the function `g ↦ ℓ (f g)` on `G(A)`. This is an **intertwining map from the induced representation to the
functions** on `G(A)`. -/
noncomputable def inductionToFunctions :
    (P.normalizedInduction τ).toRepresentation.IntertwiningMap (rightTranslation (Points G A)) where
  toLinearMap := (LinearMap.compLeft ℓ (Points G A)).comp (P.normalizedInduction τ).toSubmodule.subtype
  isIntertwining' x := LinearMap.ext fun f ↦ funext fun g ↦
    congrArg ℓ (Representation.rightRegular_apply x f.val g)

variable {P τ}

/-- The function that belongs to `f` is `g ↦ ℓ (f g)`. -/
@[simp]
theorem inductionToFunctions_apply (f : (P.normalizedInduction τ).toSubmodule) (g : Points G A) :
    P.inductionToFunctions τ ℓ f g = ℓ (f.val g) :=
  rfl

/-- The values on `M(A) g` of the function that belongs to `f` are the values of `ℓ` on the translates of `f g`. -/
theorem inductionToFunctions_levi_mul (f : (P.normalizedInduction τ).toSubmodule) (m : Points P.levi A)
    (g : Points G A) :
    P.inductionToFunctions τ ℓ f (P.ofLeviGroup A m * g) = Real.sqrt (P.leviModulus A m) * ℓ (τ m (f.val g)) := by
  rw [inductionToFunctions_apply, apply_levi_mul_of_mem_normalizedInduction f.2, map_smul, smul_eq_mul]

/-- The function that belongs to `f` is left invariant under `N(A)`, if `0` is a limit of units of `A`. -/
theorem inductionToFunctions_unipotent_mul [(𝓝[{a : A | IsUnit a}] 0).NeBot]
    (f : (P.normalizedInduction τ).toSubmodule) {n : Points G A} (hn : n ∈ P.unipotentPoints A) (g : Points G A) :
    P.inductionToFunctions τ ℓ f (n * g) = P.inductionToFunctions τ ℓ f g :=
  congrArg ℓ (apply_unipotent_mul_of_mem_normalizedInduction f.2 hn g)

/-- If a vector `v` of `τ` with `ℓ (τ m v) = 0` for all `m` is zero, then an element of the induced representation is
determined by the function on `G(A)` that belongs to it. -/
theorem inductionToFunctions_injective (h : ∀ v, (∀ m, ℓ (τ m v) = 0) → v = 0) :
    Function.Injective (P.inductionToFunctions τ ℓ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Subtype.ext <| funext fun g ↦ h _ fun m ↦ ?_
  have h₁ := inductionToFunctions_levi_mul ℓ f m g
  rw [hf] at h₁
  exact (mul_eq_zero.1 h₁.symm).resolve_left (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (P.modulus_pos _)))

end LinearForm

/-! ### Spaces of functions on `M(A)` -/

/-- For a function `φ` on `G(A)` and `g ∈ G(A)` the function `m ↦ δ_P(m) ^ (-1 / 2) * φ (m * g)` on `M(A)`. -/
noncomputable def leviFunction (g : Points G A) : (Points G A → ℂ) →ₗ[ℂ] (Points P.levi A → ℂ) where
  toFun φ m := (Real.sqrt (P.leviModulus A m) : ℂ)⁻¹ * φ (P.ofLeviGroup A m * g)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

variable {P} in
/-- The value of `leviFunction` at `m`. -/
theorem leviFunction_apply (g : Points G A) (φ : Points G A → ℂ) (m : Points P.levi A) :
    P.leviFunction g φ m = (Real.sqrt (P.leviModulus A m) : ℂ)⁻¹ * φ (P.ofLeviGroup A m * g) :=
  rfl

variable (σ : Subrepresentation (rightTranslation (Points P.levi A)))

/-- Let `σ` be a space of functions on `M(A)` that is stable under right translation. This is the space of the functions
`φ` on `G(A)` that are right invariant under an open subgroup, left invariant under `N(A)`, and such that
`m ↦ δ_P(m) ^ (-1 / 2) * φ (m * g)` lies in `σ` for all `g`. The group `G(A)` acts by right translation. -/
noncomputable def inducedFunctions : Subrepresentation (rightTranslation (Points G A)) where
  toSubmodule :=
    { carrier := {φ | φ ∈ (rightTranslation (Points G A)).smoothVectors.toSubmodule ∧
        (∀ n ∈ P.unipotentPoints A, ∀ g, φ (n * g) = φ g) ∧ ∀ g, P.leviFunction g φ ∈ σ.toSubmodule}
      add_mem' := fun {φ φ'} h h' ↦ ⟨add_mem h.1 h'.1, fun n hn g ↦ congrArg₂ (· + ·) (h.2.1 n hn g) (h'.2.1 n hn g),
        fun g ↦ map_add (P.leviFunction g) φ φ' ▸ add_mem (h.2.2 g) (h'.2.2 g)⟩
      zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ rfl, fun g ↦ (map_zero (P.leviFunction g)).symm ▸ zero_mem _⟩
      smul_mem' := fun c φ h ↦ ⟨Submodule.smul_mem _ c h.1, fun n hn g ↦ congrArg (c * ·) (h.2.1 n hn g),
        fun g ↦ map_smul (P.leviFunction g) c φ ▸ Submodule.smul_mem _ c (h.2.2 g)⟩ }
  apply_mem_toSubmodule x φ h := by
    refine ⟨Representation.apply_mem_smoothVectors h.1 x, fun n hn g ↦ ?_, fun g ↦ ?_⟩
    · rw [rightTranslation_apply, rightTranslation_apply, mul_assoc, h.2.1 n hn]
    · convert h.2.2 (g * x) using 1
      ext m
      rw [leviFunction_apply, leviFunction_apply, rightTranslation_apply, mul_assoc]

variable {P σ}

/-- The definition of the space `inducedFunctions`. -/
theorem mem_inducedFunctions_iff {φ : Points G A → ℂ} : φ ∈ P.inducedFunctions σ ↔
    (∃ U : OpenSubgroup (Points G A), ∀ u ∈ U, ∀ g, φ (g * u) = φ g) ∧
      (∀ n ∈ P.unipotentPoints A, ∀ g, φ (n * g) = φ g) ∧ ∀ g, P.leviFunction g φ ∈ σ := by
  refine and_congr_left fun _ ↦ Representation.mem_smoothVectors_iff_exists_openSubgroup.trans ?_
  exact exists_congr fun U ↦ forall₂_congr fun u _ ↦ funext_iff

variable (P σ) in
/-- The representation of `G(A)` on the space `inducedFunctions σ` is smooth. -/
instance isSmooth_inducedFunctions : (P.inducedFunctions σ).toRepresentation.IsSmooth :=
  Representation.le_smoothVectors_iff.1 fun _ hφ ↦ hφ.1

/-- The functions on `G(A)` that belong to the evaluation at `1` determine the vectors of the induced representation:
the normalized restriction to `M(A) g` is the value `f g`. -/
theorem leviFunction_inductionToFunctions_evalOne (f : (P.normalizedInduction σ.toRepresentation).toSubmodule)
    (g : Points G A) :
    P.leviFunction g (P.inductionToFunctions σ.toRepresentation (evalOne σ) f) = (f.val g).val := by
  ext m
  rw [leviFunction_apply, inductionToFunctions_levi_mul, evalOne_toRepresentation_apply, inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (P.modulus_pos _))

omit [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T1Space A] in
/-- A function that is left invariant under `N(A)` satisfies `φ (m * p * g) = φ (m * p̄ * g)` for `m ∈ M(A)` and
`p ∈ P(A)` with image `p̄` in `M(A)`. -/
private theorem apply_levi_mul_mul {φ : Points G A → ℂ} (hφ : ∀ n ∈ P.unipotentPoints A, ∀ g, φ (n * g) = φ g)
    (m : Points P.levi A) (p : P.points A) (g : Points G A) :
    φ (P.ofLeviGroup A m * (p * g)) = φ (P.ofLeviGroup A (m * P.toLeviGroup A p) * g) := by
  have h : P.toLeviGroup A (P.ofLeviGroup A m * p * (P.ofLeviGroup A (m * P.toLeviGroup A p))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, toLeviGroup_ofLeviGroup, toLeviGroup_ofLeviGroup, mul_inv_cancel]
  rw [← hφ _ (P.toLeviGroup_eq_one_iff.1 h) (P.ofLeviGroup A (m * P.toLeviGroup A p) * g)]
  simp [mul_assoc]

variable [(𝓝[{a : A | IsUnit a}] 0).NeBot]

/-- The normalized restrictions of a left `N(A)`-invariant function to the cosets `M(A) g` transform under `P(A)` like
the values of a vector of an induced representation. -/
private theorem leviFunction_mul {φ : Points G A → ℂ} (hφ : ∀ n ∈ P.unipotentPoints A, ∀ g, φ (n * g) = φ g)
    (p : P.points A) (g : Points G A) : P.leviFunction ((p : Points G A) * g) φ =
      (Real.sqrt (P.modulus A p) : ℂ) • rightTranslation _ (P.toLeviGroup A p) (P.leviFunction g φ) := by
  have h₀ : (Real.sqrt (P.modulus A p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (P.modulus_pos p))
  ext m
  rw [Pi.smul_apply, rightTranslation_apply, leviFunction_apply, leviFunction_apply, apply_levi_mul_mul hφ,
    map_mul (P.leviModulus A), leviModulus_toLeviGroup, NNReal.coe_mul, Real.sqrt_mul NNReal.zero_le_coe,
    Complex.ofReal_mul, mul_inv, smul_eq_mul]
  field_simp

variable (P σ) in
/-- **Normalized parabolic induction of a space of functions.** Let `σ` be a space of functions on `M(A)` that is stable
under right translation. The normalized induction of `σ` consists of functions on `G(A)` with values in `σ`. The value
at `1 ∈ M(A)` identifies it with the space `inducedFunctions σ` of complex functions on `G(A)`. -/
@[no_expose]
noncomputable def inducedFunctionsEquiv : (P.normalizedInduction σ.toRepresentation).toRepresentation.Equiv
    (P.inducedFunctions σ).toRepresentation :=
  .mk
    { toFun := fun f ↦ ⟨P.inductionToFunctions σ.toRepresentation (evalOne σ) f, mem_inducedFunctions_iff.2
        ⟨(mem_normalizedInduction_iff.1 f.2).1.imp fun _ hU u hu g ↦ congrArg (evalOne σ) (hU u hu g),
          fun n hn g ↦ inductionToFunctions_unipotent_mul _ f hn g,
          fun g ↦ leviFunction_inductionToFunctions_evalOne f g ▸ (f.val g).2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun φ ↦ ⟨fun g ↦ ⟨P.leviFunction g φ, (mem_inducedFunctions_iff.1 φ.2).2.2 g⟩,
        mem_normalizedInduction_iff.2 ⟨(mem_inducedFunctions_iff.1 φ.2).1.imp fun _ hU u hu g ↦
          Subtype.ext <| funext fun m ↦ congrArg _ ((congrArg φ.val (mul_assoc _ _ _).symm).trans (hU u hu _)),
          fun p g ↦ Subtype.ext (leviFunction_mul (mem_inducedFunctions_iff.1 φ.2).2.1 p g)⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun g ↦ Subtype.ext (leviFunction_inductionToFunctions_evalOne f g)
      right_inv := fun φ ↦ Subtype.ext <| funext fun g ↦ by
        change P.leviFunction g φ 1 = φ.val g
        simp [leviFunction_apply] }
    fun x ↦ LinearMap.ext fun f ↦ Subtype.ext <|
      (P.inductionToFunctions σ.toRepresentation (evalOne σ)).isIntertwining _ _ x f

/-- The function on `G(A)` that belongs to the vector `f` of the induced representation is `g ↦ (f g) 1`. -/
@[simp]
theorem coe_inducedFunctionsEquiv_apply (f : (P.normalizedInduction σ.toRepresentation).toSubmodule)
    (g : Points G A) : (P.inducedFunctionsEquiv σ f).val g = (f.val g).val 1 :=
  (rfl)

/-- The vector of the induced representation that belongs to the function `φ` on `G(A)` has at `g` the value
`m ↦ δ_P(m) ^ (-1 / 2) * φ (m * g)`. -/
@[simp]
theorem coe_inducedFunctionsEquiv_symm_apply (φ : (P.inducedFunctions σ).toSubmodule) (g : Points G A) :
    (((P.inducedFunctionsEquiv σ).symm φ).val g).val = P.leviFunction g φ :=
  (rfl)

variable (P σ) in
/-- If `σ` is admissible and the quotient of `G(A)` by `P(A)` is compact, then the space `inducedFunctions σ` is an
admissible representation. See `isAdmissible_normalizedInduction` for the compactness. -/
theorem isAdmissible_inducedFunctions [CompactSpace (Points G A ⧸ P.points A)]
    (hσ : σ.toRepresentation.IsAdmissible) : (P.inducedFunctions σ).toRepresentation.IsAdmissible :=
  (P.inducedFunctionsEquiv σ).isAdmissible_iff.1 (P.isAdmissible_normalizedInduction σ.toRepresentation)

end Field

/-! ### The adelic case -/

section Adele

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {P : ParabolicSubgroup G}

/-- **Invariance under the rational points.** Let `τ` be a representation of `M(𝔸)` and `ℓ` a linear form that is
invariant under `M(F)`. Then the functions `g ↦ ℓ (f g)` on `G(𝔸)`, for `f` in the normalized induction of `τ`, are left
invariant under `P(F)`. The factor `δ_P ^ (1 / 2)` does not matter, because it is trivial on `P(F)`. -/
theorem inductionToFunctions_rational_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (Points P.levi (Adele k F)) V} {ℓ : Module.Dual ℂ V}
    (hℓ : ∀ (γ : Points P.levi F) (v : V), ℓ (τ (Points.rational k P.levi γ) v) = ℓ v)
    (f : (P.normalizedInduction τ).toSubmodule) {γ : Points G F} (hγ : γ ∈ P.points F) (g : Points G (Adele k F)) :
    P.inductionToFunctions τ ℓ f (Points.rational k G γ * g) = P.inductionToFunctions τ ℓ f g := by
  have h := apply_mul_of_mem_normalizedInduction f.2 (P.mapPoints (Algebra.ofId F (Adele k F)) ⟨γ, hγ⟩) g
  rw [P.modulus_rational k, toLeviGroup_rational, coe_mapPoints_rational] at h
  rw [inductionToFunctions_apply, inductionToFunctions_apply, h, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one,
    one_smul, hℓ]

/-- **Induction of functions on `M(F) \ M(𝔸)`.** If the functions in `σ` are left invariant under `M(F)`, then the
functions in `inducedFunctions σ` are left invariant under `P(F)`. By definition they are also left invariant under
`N(𝔸)`, so they are functions on `N(𝔸) P(F) \ G(𝔸)`. -/
theorem apply_rational_mul_of_mem_inducedFunctions
    {σ : Subrepresentation (rightTranslation (Points P.levi (Adele k F)))}
    (hσ : ∀ f ∈ σ, ∀ (γ : Points P.levi F) (m : Points P.levi (Adele k F)), f (Points.rational k P.levi γ * m) = f m)
    {φ : Points G (Adele k F) → ℂ} (hφ : φ ∈ P.inducedFunctions σ) {γ : Points G F} (hγ : γ ∈ P.points F)
    (g : Points G (Adele k F)) : φ (Points.rational k G γ * g) = φ g := by
  obtain ⟨f, hf⟩ := (P.inducedFunctionsEquiv σ).surjective ⟨φ, hφ⟩
  obtain rfl : P.inductionToFunctions σ.toRepresentation (evalOne σ) f = φ := congrArg Subtype.val hf
  refine inductionToFunctions_rational_mul (fun γ v ↦ ?_) f hγ g
  -- `v` is a function that is left invariant under `M(F)`, so its values at `γ` and at `1` agree
  rw [evalOne_toRepresentation_apply, evalOne_apply, ← hσ v v.2 γ 1, mul_one]

end Adele

end ParabolicSubgroup

end Functoriality
