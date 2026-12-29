/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.BilinearForm.ExteriorSquare
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ExteriorPower
import Mathlib.Algebra.Group.Submonoid.Finite
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Exterior squares

Two facts about the exterior square of a module `V` over a commutative ring in which `2` is
invertible.

* Let a group act on `V` by similitudes of a perfect symmetric form, with multiplier `μ`. Then the
  twist of `⋀² V` by `μ⁻¹` is isomorphic to the conjugation action on the skew-adjoint endomorphisms
  of `V` (`exteriorSquareTwistEquiv`), which is the adjoint action of the similitude group on the Lie
  algebra of the orthogonal group. The rank of `V` is arbitrary, and all similitudes are allowed,
  not only those in the identity component. On `u ∧ v` the isomorphism is
  `x ↦ B v x • u - B u x • v`. Used for Theorem 9.2, with `V` of dimension `8`.
* Let `T` be another module and let `ι` be a finite set. For every `i : ι` the module
  `T ⊗ (V ⊗ V)^{⊗ ι}` has an involution that exchanges the two factors `V` at the place `i`. The
  tensors on which all these involutions act by `-1` form a copy of `T ⊗ (⋀² V)^{⊗ ι}`
  (`exteriorSquareTensorEquiv`). Over a field they have dimension `(d (d - 1) / 2)^m * dim T` for
  `d = dim V` and `m = #ι`. Used for Theorem 21.11, with `d = 27`.

Over a field of characteristic two both statements fail for `V ≠ 0` (and `T ≠ 0`, `ι` nonempty): then
skew-adjoint means self-adjoint, and the second space consists of symmetric tensors, so that
`d (d - 1) / 2` has to be replaced by `d (d + 1) / 2` in both cases.
-/

@[expose] public section

open Module TensorProduct exteriorPower

namespace Functoriality

/-! ### Similitudes and skew-adjoint endomorphisms -/

section Similitudes

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V G : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Group G]
  {B : LinearMap.BilinForm R V} {ρ : Representation R G V} {μ : G →* Rˣ}

/-- Conjugation by a similitude preserves the skew-adjoint endomorphisms. -/
theorem linHom_mem_skewAdjointLieSubalgebra (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y) (g : G)
    {A : Module.End R V} (hA : A ∈ skewAdjointLieSubalgebra B) :
    ρ.linHom ρ g A ∈ skewAdjointLieSubalgebra B := by
  refine (LinearMap.mem_skewAdjointSubmodule _).2 fun x y ↦ ?_
  obtain ⟨x, rfl⟩ := (ρ.apply_bijective g).surjective x
  obtain ⟨y, rfl⟩ := (ρ.apply_bijective g).surjective y
  have hA' := skewAdjointLieSubalgebra.apply_left ⟨A, hA⟩ x y
  simp [Representation.linHom_apply, h, hA']

/-- Let a group act on `V` by similitudes of a bilinear form `B` with multiplier `μ`. This is the
conjugation action on the endomorphisms that are skew-adjoint for `B`. -/
noncomputable def skewAdjointRepresentation (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y) :
    Representation R G (skewAdjointLieSubalgebra B) where
  toFun g := (ρ.linHom ρ g).restrict (p := (skewAdjointLieSubalgebra B).toSubmodule)
    (q := (skewAdjointLieSubalgebra B).toSubmodule)
    fun _ hA ↦ linHom_mem_skewAdjointLieSubalgebra h g hA
  map_one' := by ext; simp
  map_mul' g g' := by ext; simp

/-- An element `g` acts on a skew-adjoint endomorphism `A` as `ρ g ∘ A ∘ ρ g⁻¹`. -/
theorem coe_skewAdjointRepresentation_apply (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y) (g : G)
    (A : skewAdjointLieSubalgebra B) :
    (skewAdjointRepresentation h g A : Module.End R V) = ρ g ∘ₗ (A : Module.End R V) ∘ₗ ρ g⁻¹ :=
  rfl

/-- **The exterior square of a representation by similitudes.** Let a group act on a finite free
module `V` over a ring with `2` invertible by similitudes of a perfect symmetric form `B`, with
multiplier `μ`. Then `μ⁻¹ ⊗ ⋀² V` is isomorphic to the conjugation action on the skew-adjoint
endomorphisms of `V`. Used for Theorem 9.2. -/
noncomputable def exteriorSquareTwistEquiv [Module.Free R V] [Module.Finite R V]
    [Invertible (2 : R)] (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y)
    (hB : Function.Bijective B) (hsymm : B.IsSymm) :
    (Representation.charTwist μ⁻¹ (ρ.exteriorPower 2)).Equiv (skewAdjointRepresentation h) :=
  .mk (B.exteriorSquareEquivSkewAdjoint hB hsymm) fun g ↦ by
    refine linearMap_ext_ιMulti_two fun u v ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := (ρ.apply_bijective g).surjective x
    simp [coe_skewAdjointRepresentation_apply, -map_apply_ιMulti, map_apply_ιMulti_two, h, smul_sub,
      smul_smul]

/-- The isomorphism `exteriorSquareTwistEquiv` sends `u ∧ v` to `x ↦ B v x • u - B u x • v`. -/
theorem exteriorSquareTwistEquiv_ιMulti_apply [Module.Free R V] [Module.Finite R V]
    [Invertible (2 : R)] (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y)
    (hB : Function.Bijective B) (hsymm : B.IsSymm) (u v x : V) :
    (exteriorSquareTwistEquiv h hB hsymm (ιMulti R 2 ![u, v]) : Module.End R V) x =
      B v x • u - B u x • v :=
  B.exteriorSquareEquivSkewAdjoint_apply_ιMulti_apply hB hsymm u v x

/-- **The exterior square of a representation by similitudes, over a field.** If a group acts on a
finite-dimensional space over a field of characteristic different from two by similitudes of a
nondegenerate symmetric form, with multiplier `μ`, then the twist of the exterior square by `μ⁻¹` is
isomorphic to the conjugation action on the skew-adjoint endomorphisms. Used for Theorem 9.2. -/
theorem nonempty_exteriorSquareTwistEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} {ρ : Representation K G V} {μ : G →* Kˣ}
    (h2 : (2 : K) ≠ 0) (h : ∀ g x y, B (ρ g x) (ρ g y) = μ g * B x y) (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) :
    Nonempty ((Representation.charTwist μ⁻¹ (ρ.exteriorPower 2)).Equiv
      (skewAdjointRepresentation h)) :=
  have := invertibleOfNonzero h2
  ⟨exteriorSquareTwistEquiv h (B.toDual hB).bijective hsymm⟩

end Similitudes

/-! ### Tensors that change sign under all swaps -/

section Swaps

variable (R V T : Type*) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]

/-- The involution of `T ⊗ ⨂ᵢ (V ⊗ V)` that exchanges the two factors `V` at the place `i`. -/
noncomputable def slotSwap {ι : Type*} [DecidableEq ι] (i : ι) :
    Module.End R (T ⊗[R] (⨂[R] _ : ι, V ⊗[R] V)) :=
  LinearMap.lTensor T (PiTensorProduct.map
    (Function.update (fun _ ↦ LinearMap.id) i (TensorProduct.comm R V V).toLinearMap))

variable {R V T}

/-- The swap at the place `i` of a pure tensor. -/
theorem slotSwap_tmul_tprod {ι : Type*} [DecidableEq ι] (i : ι) (t : T) (x : ι → V ⊗[R] V) :
    slotSwap R V T i (t ⊗ₜ PiTensorProduct.tprod R x) =
      t ⊗ₜ PiTensorProduct.tprod R (Function.update x i (TensorProduct.comm R V V (x i))) := by
  simp only [slotSwap, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

variable (R V T) in
/-- The antisymmetrization `u ∧ v ↦ u ⊗ v - v ⊗ u` at every place. -/
private noncomputable def antisymmetrizeSlots (ι : Type*) :
    T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V) →ₗ[R] T ⊗[R] (⨂[R] _ : ι, V ⊗[R] V) :=
  LinearMap.lTensor T (PiTensorProduct.map fun _ ↦ antisymmetrizeTwo)

variable (R V T) in
/-- Half the projection `u ⊗ v ↦ u ∧ v` at every place. -/
private noncomputable def wedgeSlots (ι : Type*) [Invertible (2 : R)] :
    T ⊗[R] (⨂[R] _ : ι, V ⊗[R] V) →ₗ[R] T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V) :=
  LinearMap.lTensor T (PiTensorProduct.map fun _ ↦ (⅟2 : R) • wedgeTwo)

/-- `wedgeSlots` is a left inverse of `antisymmetrizeSlots`. -/
private theorem wedgeSlots_antisymmetrizeSlots {ι : Type*} [Invertible (2 : R)]
    (x : T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V)) :
    wedgeSlots R V T ι (antisymmetrizeSlots R V T ι x) = x := by
  have h : ((⅟2 : R) • wedgeTwo) ∘ₗ antisymmetrizeTwo = (LinearMap.id : ⋀[R]^2 V →ₗ[R] _) := by
    rw [LinearMap.smul_comp, wedgeTwo_comp_antisymmetrizeTwo, ← Nat.cast_smul_eq_nsmul R, smul_smul]
    simp
  rw [wedgeSlots, antisymmetrizeSlots, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← PiTensorProduct.map_comp, h, PiTensorProduct.map_id, LinearMap.lTensor_id, LinearMap.id_apply]

/-- Every swap changes the sign of an antisymmetrized tensor. -/
private theorem antisymmetrizeSlots_mem {ι : Type*} [DecidableEq ι]
    (x : T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V)) :
    antisymmetrizeSlots R V T ι x ∈ ⨅ i, (slotSwap R V T i).eigenspace (-1) := by
  refine (Submodule.mem_iInf _).2 fun i ↦ Module.End.mem_eigenspace_iff.2 ?_
  have h : (TensorProduct.comm R V V).toLinearMap ∘ₗ antisymmetrizeTwo =
      (-1 : R) • antisymmetrizeTwo :=
    linearMap_ext_ιMulti_two fun u v ↦ by simp
  have hf : (fun j : ι ↦ Function.update (fun _ ↦ LinearMap.id) i
      (TensorProduct.comm R V V).toLinearMap j ∘ₗ antisymmetrizeTwo) =
      Function.update (fun _ ↦ antisymmetrizeTwo) i ((-1 : R) • antisymmetrizeTwo) := by
    ext1 j
    obtain rfl | hj := eq_or_ne j i
    · simp [h]
    · simp [hj]
  rw [slotSwap, antisymmetrizeSlots, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← PiTensorProduct.map_comp, hf, PiTensorProduct.map_update_smul, Function.update_eq_self,
    LinearMap.lTensor_smul, LinearMap.smul_apply]

/-- On tensors that change sign under every swap, `antisymmetrizeSlots` is a left inverse of
`wedgeSlots`. -/
private theorem antisymmetrizeSlots_wedgeSlots {ι : Type*} [DecidableEq ι] [Finite ι]
    [Invertible (2 : R)] {x : T ⊗[R] (⨂[R] _ : ι, V ⊗[R] V)}
    (hx : x ∈ ⨅ i, (slotSwap R V T i).eigenspace (-1)) :
    antisymmetrizeSlots R V T ι (wedgeSlots R V T ι x) = x := by
  -- The families of endomorphisms whose tensor product fixes `x` form a monoid.
  let H : Submonoid (ι → Module.End R (V ⊗[R] V)) :=
    { carrier := {f | LinearMap.lTensor T (PiTensorProduct.map f) x = x}
      one_mem' := by
        rw [Set.mem_ofPred_eq, Pi.one_def, PiTensorProduct.map_one, Module.End.one_eq_id,
          LinearMap.lTensor_id, LinearMap.id_apply]
      mul_mem' := fun {f g} hf hg ↦ by
        rw [Set.mem_ofPred_eq] at hf hg ⊢
        rw [Pi.mul_def, PiTensorProduct.map_mul, LinearMap.lTensor_mul, mul_apply_eq_comp, hg, hf] }
  let e : Module.End R (V ⊗[R] V) :=
    (⅟2 : R) • (LinearMap.id + (-1 : R) • (TensorProduct.comm R V V).toLinearMap)
  have he : antisymmetrizeTwo ∘ₗ ((⅟2 : R) • wedgeTwo) = e := by
    rw [LinearMap.comp_smul, antisymmetrizeTwo_comp_wedgeTwo, sub_eq_add_neg, ← neg_one_smul R]
  -- It contains the family that is `e = (1 - swap) / 2` at one place, so also the family `e`.
  have key : (fun _ : ι ↦ e) ∈ H := by
    refine Submonoid.pi_mem_of_mulSingle_mem _ fun i ↦ ?_
    have hswap : slotSwap R V T i x = -x := by
      simpa using Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx i)
    change LinearMap.lTensor T
      (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i e)) x = x
    rw [PiTensorProduct.map_update_smul, PiTensorProduct.map_update_add,
      PiTensorProduct.map_update_smul, Function.update_eq_self, PiTensorProduct.map_id,
      LinearMap.lTensor_smul, LinearMap.lTensor_add, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
    change (⅟2 : R) • (x + (-1 : R) • slotSwap R V T i x) = x
    rw [hswap, neg_smul_neg, one_smul, ← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  rw [antisymmetrizeSlots, wedgeSlots, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← PiTensorProduct.map_comp, he]
  exact key

variable (R V T) in
/-- **Tensors that change sign under all swaps.** For a finite set `ι` and `2` invertible, the
simultaneous `(-1)`-eigenspace of the swaps on `T ⊗ ⨂ᵢ (V ⊗ V)` is a copy of `T ⊗ ⨂ᵢ ⋀² V`, through
`u ∧ v ↦ u ⊗ v - v ⊗ u` at every place. Used for Theorem 21.11. -/
noncomputable def exteriorSquareTensorEquiv (ι : Type*) [DecidableEq ι] [Finite ι]
    [Invertible (2 : R)] :
    T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V) ≃ₗ[R] ↥(⨅ i : ι, (slotSwap R V T i).eigenspace (-1)) :=
  .ofLinearMap
    ((LinearMap.lTensor T (PiTensorProduct.map fun _ ↦ antisymmetrizeTwo)).codRestrict _
      (by exact antisymmetrizeSlots_mem))
    (LinearMap.lTensor T (PiTensorProduct.map fun _ ↦ (⅟2 : R) • wedgeTwo) ∘ₗ Submodule.subtype _)
    (by exact LinearMap.ext fun x ↦ Subtype.ext (antisymmetrizeSlots_wedgeSlots x.2))
    (by exact LinearMap.ext wedgeSlots_antisymmetrizeSlots)

/-- The underlying map of `exteriorSquareTensorEquiv` is `u ∧ v ↦ u ⊗ v - v ⊗ u` at every place. -/
theorem coe_exteriorSquareTensorEquiv_apply {ι : Type*} [DecidableEq ι] [Finite ι]
    [Invertible (2 : R)] (x : T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V)) :
    (exteriorSquareTensorEquiv R V T ι x : T ⊗[R] (⨂[R] _ : ι, V ⊗[R] V)) =
      LinearMap.lTensor T (PiTensorProduct.map fun _ ↦ antisymmetrizeTwo) x :=
  rfl

/-- The equivalence `exteriorSquareTensorEquiv` is natural in `T` and `V`. In particular it is
equivariant for every group that acts on `T` and `V`. -/
theorem coe_exteriorSquareTensorEquiv_map {ι : Type*} [DecidableEq ι] [Finite ι]
    [Invertible (2 : R)] {V' T' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup T']
    [Module R T'] (f : V →ₗ[R] V') (t : T →ₗ[R] T') (x : T ⊗[R] (⨂[R] _ : ι, ⋀[R]^2 V)) :
    (exteriorSquareTensorEquiv R V' T' ι
        (TensorProduct.map t (PiTensorProduct.map fun _ ↦ exteriorPower.map 2 f) x) :
      T' ⊗[R] (⨂[R] _ : ι, V' ⊗[R] V')) =
      TensorProduct.map t (PiTensorProduct.map fun _ ↦ TensorProduct.map f f)
        (exteriorSquareTensorEquiv R V T ι x) := by
  simp only [coe_exteriorSquareTensorEquiv_apply, LinearMap.lTensor, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, ← PiTensorProduct.map_comp, antisymmetrizeTwo_comp_map,
    LinearMap.id_comp, LinearMap.comp_id]

/-- Over a field of characteristic different from two, the simultaneous `(-1)`-eigenspace of the
swaps on `T ⊗ ⨂ᵢ (V ⊗ V)` has dimension `(d (d - 1) / 2)^m * dim T`, for `d = dim V` and `m` places.
-/
theorem finrank_iInf_eigenspace_slotSwap {K V T ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup T] [Module K T] [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) :
    finrank K ↥(⨅ i : ι, (slotSwap K V T i).eigenspace (-1)) =
      (finrank K V).choose 2 ^ Fintype.card ι * finrank K T := by
  have := invertibleOfNonzero h2
  rw [← (exteriorSquareTensorEquiv K V T ι).finrank_eq, finrank_tensorProduct,
    finrank_piTensorProduct, finrank_eq, Finset.prod_const, Finset.card_univ, mul_comm]

/-- **Dimension 27.** For `V` of dimension `27` and `m` places the simultaneous `(-1)`-eigenspace of
the swaps on `T ⊗ ⨂ᵢ (V ⊗ V)` has dimension `351^m * dim T`. Used for Theorem 21.11. -/
theorem finrank_iInf_eigenspace_slotSwap_of_finrank_eq {K V T : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup T] [Module K T] (h2 : (2 : K) ≠ 0) (hV : finrank K V = 27) (m : ℕ) :
    finrank K ↥(⨅ i : Fin m, (slotSwap K V T i).eigenspace (-1)) = 351 ^ m * finrank K T := by
  have : FiniteDimensional K V := finite_of_finrank_pos (by lia)
  rw [finrank_iInf_eigenspace_slotSwap h2, hV, Fintype.card_fin]
  rfl

end Swaps

end Functoriality
