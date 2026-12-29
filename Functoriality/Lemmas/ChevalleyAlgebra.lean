/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.BaseChange.Cancel
public import TauCeti.Algebra.Lie.Chevalley.Reductive
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The Chevalley Lie algebra over a commutative ring

Let `P` be a finite root pairing over `ℤ` with the weights `X` and the coweights `Y`, and let `c` be a table of
Chevalley structure constants `N i j` for `P`. TauCeti constructs the Lie algebra `RootPairing.ChevalleyLieAlgebra c`
over `ℤ` with the underlying group `Y ⊕ ⨁ᵢ ℤ eᵢ`. Many finite checks of the paper happen in its reduction modulo a prime
number. This file contains the general theory over a commutative ring `R`.

* `Functoriality.ChevalleyAlgebra c R` is the base change to `R`. It is a model of the Lie algebra of the split
  reductive group with the root datum `P`; over an algebraically closed field `exists_lieEquiv_chevalleyGroup` (in
  `Functoriality/Lemmas/ChevalleyDatumAlgebra.lean`) compares it with the Lie algebra of a Chevalley group. It has its
  own Lie algebra structure, so that the general lemmas about brackets can be used for rewriting;
  `ChevalleyAlgebra.tensorEquiv` compares it with the tensor product, and `ChevalleyAlgebra.baseChangeEquiv` says that
  it is compatible with a further base change.
* `ChevalleyAlgebra.cartanVector` and `ChevalleyAlgebra.rootVector` are the vectors `h_y`, for a coweight `y`, and `eᵢ`,
  for a root `i`; `ChevalleyAlgebra.basis` is the basis of these vectors, and `cartanCoeff` and `rootCoeff` are the
  coordinates. The brackets are `⁅h_y, eᵢ⁆ = ⟨αᵢ, y⟩ eᵢ`, `⁅eᵢ, eⱼ⁆ = N i j eₖ` if `αₖ = αᵢ + αⱼ`, `⁅eᵢ, eⱼ⁆ = h_{αᵢ^∨}`
  if `αᵢ + αⱼ = 0`, and `⁅eᵢ, eⱼ⁆ = 0` in the other cases.
* `ChevalleyAlgebra.rootSpan` is the span of the root vectors of a set of roots.
* `ChevalleyAlgebra.heightPart` is the part of a given height for a base `b` of the root pairing. These parts are a
  grading of the Lie algebra (`ChevalleyAlgebra.instGradedLieAlgebra`), with the projections `heightComponent`.
* `ChevalleyAlgebra.positivePart` is the span `n` of the root vectors of the positive roots.
* `ChevalleyAlgebra.torusEquiv` is the action of a point of the split torus of the adjoint group, an automorphism of the
  Lie algebra. `ChevalleyAlgebra.heightScaling` multiplies each part of the grading by a given unit; it is only linear.
-/

@[expose] public section

open Module RootPairing Set TensorProduct

namespace Functoriality

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

/-- **The Chevalley Lie algebra over a commutative ring `R`**, the base change of the integral Chevalley Lie algebra
with the structure constants `c`. -/
def ChevalleyAlgebra (c : P.ChevalleyConstants) (R : Type*) [CommRing R] : Type _ :=
  R ⊗[ℤ] ChevalleyLieAlgebra c

namespace ChevalleyAlgebra

variable (c : P.ChevalleyConstants) (R : Type*) [CommRing R]

/-- The bracket of the tensor product. -/
noncomputable instance : LieRing (ChevalleyAlgebra c R) :=
  inferInstanceAs (LieRing (R ⊗[ℤ] ChevalleyLieAlgebra c))

/-- The Lie algebra structure over `R` of the tensor product. -/
noncomputable instance : LieAlgebra R (ChevalleyAlgebra c R) :=
  inferInstanceAs (LieAlgebra R (R ⊗[ℤ] ChevalleyLieAlgebra c))

/-- The Chevalley algebra over `R` is the tensor product of `R` with the integral Chevalley Lie algebra. -/
noncomputable def tensorEquiv : ChevalleyAlgebra c R ≃ₗ⁅R⁆ R ⊗[ℤ] ChevalleyLieAlgebra c :=
  LieEquiv.refl

/-- The homomorphism `x ↦ 1 ⊗ x` of the integral Chevalley Lie algebra to the Chevalley algebra over `R`. -/
noncomputable def ofInt : ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ ChevalleyAlgebra c R where
  toFun x := (tensorEquiv c R).symm (1 ⊗ₜ[ℤ] x)
  map_add' x y := by rw [tmul_add, map_add]
  map_smul' m x := by rw [tmul_smul, map_zsmul, RingHom.id_apply]
  map_lie' {x y} := by
    rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

/-- The map `ofInt` in terms of the tensor product. -/
@[simp]
theorem tensorEquiv_ofInt (x : ChevalleyLieAlgebra c) : tensorEquiv c R (ofInt c R x) = 1 ⊗ₜ[ℤ] x :=
  rfl

/-! ### The basis -/

/-- The vector `h_y` of a coweight `y`. -/
noncomputable def cartanVector (y : Y) : ChevalleyAlgebra c R :=
  ofInt c R (ChevalleyLieAlgebra.cartan c y)

/-- The root vector `e_i` of a root. -/
noncomputable def rootVector (i : ι) : ChevalleyAlgebra c R :=
  ofInt c R (ChevalleyLieAlgebra.root c i)

/-- The vector `h_y` in the tensor product. -/
@[simp]
theorem tensorEquiv_cartanVector (y : Y) :
    tensorEquiv c R (cartanVector c R y) = 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y :=
  rfl

/-- The root vector `e_i` in the tensor product. -/
@[simp]
theorem tensorEquiv_rootVector (i : ι) :
    tensorEquiv c R (rootVector c R i) = 1 ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i :=
  rfl

/-- The vectors `h_y` are additive in `y`. -/
theorem cartanVector_add (y z : Y) : cartanVector c R (y + z) = cartanVector c R y + cartanVector c R z := by
  rw [cartanVector, map_add, map_add]
  rfl

/-- The vectors `h_y` are compatible with integral multiples of `y`. -/
theorem cartanVector_zsmul (m : ℤ) (y : Y) : cartanVector c R (m • y) = m • cartanVector c R y := by
  rw [cartanVector, map_zsmul, map_zsmul]
  rfl

/-- The basis of the vectors `h_y`, for `y` in a basis of the coweights, and of the root vectors `e_i`. -/
noncomputable def basis {J : Type*} (bY : Basis J ℤ Y) : Basis (J ⊕ ι) R (ChevalleyAlgebra c R) :=
  ((ChevalleyLieAlgebra.basis c bY).baseChange R).map (tensorEquiv c R).symm.toLinearEquiv

/-- The first basis vectors are the vectors `h_y` for `y` in the basis of the coweights. -/
@[simp]
theorem basis_inl {J : Type*} (bY : Basis J ℤ Y) (j : J) : basis c R bY (Sum.inl j) = cartanVector c R (bY j) := by
  simp [basis, cartanVector, ofInt]

/-- The other basis vectors are the root vectors. -/
@[simp]
theorem basis_inr {J : Type*} (bY : Basis J ℤ Y) (i : ι) : basis c R bY (Sum.inr i) = rootVector c R i := by
  simp [basis, rootVector, ofInt]

/-- The embedding of the Cartan part `R ⊗ Y`, with `1 ⊗ y ↦ h_y`. -/
noncomputable def cartanMap : R ⊗[ℤ] Y →ₗ[R] ChevalleyAlgebra c R :=
  (tensorEquiv c R).symm.toLinearEquiv.toLinearMap ∘ₗ (ChevalleyLieAlgebra.cartan c).baseChange R

/-- The embedding of the Cartan part on pure tensors. -/
@[simp]
theorem cartanMap_tmul (a : R) (y : Y) : cartanMap c R (a ⊗ₜ y) = a • cartanVector c R y := by
  have h : (ChevalleyLieAlgebra.cartan c).baseChange R (a ⊗ₜ y) =
      a • ((1 : R) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) := by
    simp [smul_tmul']
  exact congrArg (tensorEquiv c R).symm h

/-- The coordinates in the Chevalley algebra: the component in the Cartan part `R ⊗ Y`, and the coefficients of the root
vectors. -/
noncomputable def coeffEquiv : ChevalleyAlgebra c R ≃ₗ[R] (R ⊗[ℤ] Y) × (ι →₀ R) :=
  (tensorEquiv c R).toLinearEquiv.trans (ChevalleyLieAlgebra.baseChangeEquiv c R)

/-- The Chevalley algebra is finitely generated. -/
instance [Module.Finite ℤ Y] : Module.Finite R (ChevalleyAlgebra c R) :=
  Module.Finite.equiv (coeffEquiv c R).symm

/-- The Chevalley algebra is a free module. -/
instance [Module.Free ℤ Y] : Module.Free R (ChevalleyAlgebra c R) :=
  Module.Free.of_equiv (coeffEquiv c R).symm

/-- The coordinates of an element of the Cartan part. -/
@[simp]
theorem coeffEquiv_cartanMap (y : R ⊗[ℤ] Y) : coeffEquiv c R (cartanMap c R y) = (y, 0) :=
  ChevalleyLieAlgebra.baseChangeEquiv_cartan c R y

/-- The coordinates of the vector `h_y`. -/
@[simp]
theorem coeffEquiv_cartanVector (y : Y) : coeffEquiv c R (cartanVector c R y) = (1 ⊗ₜ y, 0) :=
  ChevalleyLieAlgebra.baseChangeEquiv_cartan c R (1 ⊗ₜ y)

/-- The coordinates of a root vector. -/
@[simp]
theorem coeffEquiv_rootVector (i : ι) : coeffEquiv c R (rootVector c R i) = (0, Finsupp.single i 1) :=
  ChevalleyLieAlgebra.baseChangeEquiv_tmul_root c R 1 i

/-- The component of an element in the Cartan part `R ⊗ Y`. -/
noncomputable def cartanCoeff : ChevalleyAlgebra c R →ₗ[R] R ⊗[ℤ] Y :=
  LinearMap.fst R _ _ ∘ₗ (coeffEquiv c R).toLinearMap

/-- The coefficient of the root vector `e_i` in an element. -/
noncomputable def rootCoeff (i : ι) : ChevalleyAlgebra c R →ₗ[R] R :=
  FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ LinearMap.snd R _ _ ∘ₗ (coeffEquiv c R).toLinearMap

/-- The component in the Cartan part is the first coordinate. -/
theorem cartanCoeff_apply (x : ChevalleyAlgebra c R) : cartanCoeff c R x = (coeffEquiv c R x).1 :=
  rfl

/-- The coefficient of `e_i` is an entry of the second coordinate. -/
theorem rootCoeff_apply (i : ι) (x : ChevalleyAlgebra c R) : rootCoeff c R i x = (coeffEquiv c R x).2 i :=
  rfl

/-- An element of the Cartan part is its own component there. -/
@[simp]
theorem cartanCoeff_cartanMap (y : R ⊗[ℤ] Y) : cartanCoeff c R (cartanMap c R y) = y := by
  simp [cartanCoeff_apply]

/-- The coefficients of the root vectors vanish on the Cartan part. -/
@[simp]
theorem rootCoeff_cartanMap (i : ι) (y : R ⊗[ℤ] Y) : rootCoeff c R i (cartanMap c R y) = 0 := by
  simp [rootCoeff_apply]

/-- The component of `h_y` in the Cartan part. -/
@[simp]
theorem cartanCoeff_cartanVector (y : Y) : cartanCoeff c R (cartanVector c R y) = 1 ⊗ₜ y := by
  simp [cartanCoeff_apply]

/-- The root vectors have no component in the Cartan part. -/
@[simp]
theorem cartanCoeff_rootVector (i : ι) : cartanCoeff c R (rootVector c R i) = 0 := by
  simp [cartanCoeff_apply]

/-- The coefficients of the root vectors in `h_y` are zero. -/
@[simp]
theorem rootCoeff_cartanVector (i : ι) (y : Y) : rootCoeff c R i (cartanVector c R y) = 0 := by
  simp [rootCoeff_apply]

/-- The coefficient of `e_i` in `e_j` is `1` for `i = j`, and `0` otherwise. -/
theorem rootCoeff_rootVector [DecidableEq ι] (i j : ι) :
    rootCoeff c R i (rootVector c R j) = if i = j then 1 else 0 := by
  simp [rootCoeff_apply, Finsupp.single_apply]

/-- The coefficient of `e_i` in `e_i` is `1`. -/
@[simp]
theorem rootCoeff_rootVector_self (i : ι) : rootCoeff c R i (rootVector c R i) = 1 := by
  classical simp [rootCoeff_rootVector]

/-- The coefficient of `e_i` in a different root vector is `0`. -/
theorem rootCoeff_rootVector_of_ne {i j : ι} (h : i ≠ j) : rootCoeff c R i (rootVector c R j) = 0 := by
  classical simp [rootCoeff_rootVector, h]

variable {c R}

/-- An element is determined by its components. -/
theorem ext_coeff {x y : ChevalleyAlgebra c R} (hY : cartanCoeff c R x = cartanCoeff c R y)
    (h : ∀ i, rootCoeff c R i x = rootCoeff c R i y) : x = y :=
  (coeffEquiv c R).injective (Prod.ext hY (Finsupp.ext h))

/-- Two linear maps on the Chevalley algebra agree if they agree on the vectors `h_y` and `e_i`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : ChevalleyAlgebra c R →ₗ[R] M}
    (hY : ∀ y, f (cartanVector c R y) = g (cartanVector c R y))
    (h : ∀ i, f (rootVector c R i) = g (rootVector c R i)) : f = g :=
  ChevalleyLieAlgebra.baseChange_linearMap_ext c hY h

variable (c R)

/-- The vectors `h_y` and `e_i` span the Chevalley algebra. -/
theorem span_cartanVector_union_rootVector :
    Submodule.span R (range (cartanVector c R) ∪ range (rootVector c R)) = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span R _), LinearMap.ker_eq_top]
  refine linearMap_ext (fun y ↦ ?_) fun i ↦ ?_
  · exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inl (mem_range_self y)))
  · exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inr (mem_range_self i)))

/-! ### The brackets -/

/-- The vectors `h_y` commute. -/
@[simp]
theorem cartanVector_lie_cartanVector (y z : Y) : ⁅cartanVector c R y, cartanVector c R z⁆ = 0 := by
  rw [cartanVector, cartanVector, ← LieHom.map_lie, ChevalleyLieAlgebra.cartan_lie_cartan, map_zero]

/-- `⁅h_y, e_i⁆ = ⟨αᵢ, y⟩ e_i`. -/
@[simp]
theorem cartanVector_lie_rootVector (y : Y) (i : ι) :
    ⁅cartanVector c R y, rootVector c R i⁆ = (P.toLinearMap (P.root i) y : R) • rootVector c R i := by
  rw [cartanVector, rootVector, ← LieHom.map_lie, ChevalleyLieAlgebra.cartan_lie_root, map_zsmul,
    Int.cast_smul_eq_zsmul]

/-- `⁅e_i, h_y⁆ = -⟨αᵢ, y⟩ e_i`. -/
@[simp]
theorem rootVector_lie_cartanVector (y : Y) (i : ι) :
    ⁅rootVector c R i, cartanVector c R y⁆ = -((P.toLinearMap (P.root i) y : R) • rootVector c R i) := by
  rw [← lie_skew, cartanVector_lie_rootVector]

/-- The bracket of the root vectors of `αᵢ` and `-αᵢ` is the vector of the coroot of `αᵢ`. -/
theorem rootVector_lie_rootVector_of_add_eq_zero {i j : ι} (h : P.root i + P.root j = 0) :
    ⁅rootVector c R i, rootVector c R j⁆ = cartanVector c R (P.coroot i) := by
  rw [rootVector, rootVector, ← LieHom.map_lie, ChevalleyLieAlgebra.root_lie_root_of_add_eq_zero c h, cartanVector]

/-- `⁅e_i, e_j⁆ = N i j e_k` if `αₖ = αᵢ + αⱼ`. -/
theorem rootVector_lie_rootVector_of_root_eq_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    ⁅rootVector c R i, rootVector c R j⁆ = (c.structConst i j : R) • rootVector c R k := by
  rw [rootVector, rootVector, ← LieHom.map_lie, ChevalleyLieAlgebra.root_lie_root_of_root_eq_add c h, map_zsmul,
    Int.cast_smul_eq_zsmul, rootVector]

/-- `⁅e_i, e_j⁆ = 0` if `αᵢ + αⱼ` is neither a root nor zero. -/
theorem rootVector_lie_rootVector_of_notMem_of_add_ne_zero {i j : ι} (h : P.root i + P.root j ∉ range P.root)
    (h0 : P.root i + P.root j ≠ 0) : ⁅rootVector c R i, rootVector c R j⁆ = 0 := by
  rw [rootVector, rootVector, ← LieHom.map_lie,
    ChevalleyLieAlgebra.root_lie_root_of_notMem_of_add_ne_zero c h h0, map_zero]

/-- The coefficients of the root vectors in `⁅e_i, e_j⁆`: the structure constant `N i j` at the root `αᵢ + αⱼ`, and zero
at the other roots. -/
theorem rootCoeff_rootVector_lie_rootVector (i j k : ι) [Decidable (P.root k = P.root i + P.root j)] :
    rootCoeff c R k ⁅rootVector c R i, rootVector c R j⁆ =
      if P.root k = P.root i + P.root j then (c.structConst i j : R) else 0 := by
  split_ifs with hk
  · rw [rootVector_lie_rootVector_of_root_eq_add c R hk, map_smul, rootCoeff_rootVector_self, smul_eq_mul, mul_one]
  · by_cases h0 : P.root i + P.root j = 0
    · rw [rootVector_lie_rootVector_of_add_eq_zero c R h0, rootCoeff_cartanVector]
    · by_cases hmem : P.root i + P.root j ∈ range P.root
      · obtain ⟨l, hl⟩ := hmem
        have hkl : k ≠ l := fun h ↦ hk (h ▸ hl)
        rw [rootVector_lie_rootVector_of_root_eq_add c R hl, map_smul, rootCoeff_rootVector_of_ne c R hkl, smul_zero]
      · rw [rootVector_lie_rootVector_of_notMem_of_add_ne_zero c R hmem h0, map_zero]

/-- The component of `⁅e_i, e_j⁆` in the Cartan part: the coroot of `αᵢ` if `αᵢ + αⱼ = 0`, and zero otherwise. -/
theorem cartanCoeff_rootVector_lie_rootVector (i j : ι) [Decidable (P.root i + P.root j = 0)] :
    cartanCoeff c R ⁅rootVector c R i, rootVector c R j⁆ =
      if P.root i + P.root j = 0 then 1 ⊗ₜ P.coroot i else 0 := by
  split_ifs with h0
  · rw [rootVector_lie_rootVector_of_add_eq_zero c R h0, cartanCoeff_cartanVector]
  · by_cases hmem : P.root i + P.root j ∈ range P.root
    · obtain ⟨k, hk⟩ := hmem
      rw [rootVector_lie_rootVector_of_root_eq_add c R hk, map_smul, cartanCoeff_rootVector, smul_zero]
    · rw [rootVector_lie_rootVector_of_notMem_of_add_ne_zero c R hmem h0, map_zero]

/-! ### Base change -/

/-- **The Chevalley algebra is compatible with base change**: for an algebra `S` over `R`, the base change to `S` of the
Chevalley algebra over `R` is the Chevalley algebra over `S`. -/
noncomputable def baseChangeEquiv (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] ChevalleyAlgebra c R ≃ₗ⁅S⁆ ChevalleyAlgebra c S :=
  (TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange ℤ R S (ChevalleyLieAlgebra c)).trans (tensorEquiv c S).symm

/-- The base change on the images of integral vectors. -/
@[simp]
theorem baseChangeEquiv_tmul_ofInt (S : Type*) [CommRing S] [Algebra R S] (a : S) (x : ChevalleyLieAlgebra c) :
    baseChangeEquiv c R S (a ⊗ₜ ofInt c R x) = a • ofInt c S x := by
  refine (congrArg (tensorEquiv c S).symm
    (TauCeti.LieAlgebra.ExtendScalars.cancelBaseChange_tmul ℤ R S (ChevalleyLieAlgebra c) a 1 x)).trans ?_
  rw [one_smul, ofInt, LieHom.coe_mk, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

/-- The base change on the vectors `h_y`. -/
@[simp]
theorem baseChangeEquiv_tmul_cartanVector (S : Type*) [CommRing S] [Algebra R S] (a : S) (y : Y) :
    baseChangeEquiv c R S (a ⊗ₜ cartanVector c R y) = a • cartanVector c S y :=
  baseChangeEquiv_tmul_ofInt c R S a _

/-- The base change on the root vectors. -/
@[simp]
theorem baseChangeEquiv_tmul_rootVector (S : Type*) [CommRing S] [Algebra R S] (a : S) (i : ι) :
    baseChangeEquiv c R S (a ⊗ₜ rootVector c R i) = a • rootVector c S i :=
  baseChangeEquiv_tmul_ofInt c R S a _

/-! ### Subspaces spanned by root vectors -/

/-- The span of the root vectors `e_i`, for `i` in a set `s` of roots. -/
noncomputable def rootSpan (s : Set ι) : Submodule R (ChevalleyAlgebra c R) :=
  Submodule.span R (rootVector c R '' s)

variable {c R} in
/-- An element lies in the span of the root vectors of `s` if and only if its other coordinates are zero. -/
theorem mem_rootSpan_iff {s : Set ι} {x : ChevalleyAlgebra c R} :
    x ∈ rootSpan c R s ↔ cartanCoeff c R x = 0 ∧ ∀ i ∉ s, rootCoeff c R i x = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨by simp, fun j hj ↦ rootCoeff_rootVector_of_ne c R fun h ↦ hj (h ▸ hi)⟩
    | zero => simp
    | add x y _ _ hx hy => exact ⟨by rw [map_add, hx.1, hy.1, add_zero], fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
    | smul a x _ hx => exact ⟨by rw [map_smul, hx.1, smul_zero], fun i hi ↦ by simp [hx.2 i hi]⟩
  · rintro ⟨hY, h⟩
    have hx : x = ∑ i, rootCoeff c R i x • rootVector c R i := by
      refine ext_coeff (by simp [hY]) fun i ↦ ?_
      simp [rootCoeff_rootVector]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))
    · rw [h i hi, zero_smul]
      exact Submodule.zero_mem _

/-- The bracket as a bilinear map. -/
private noncomputable def lieBilin : ChevalleyAlgebra c R →ₗ[R] ChevalleyAlgebra c R →ₗ[R] ChevalleyAlgebra c R :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆) LieRing.add_lie smul_lie LieRing.lie_add fun a x y ↦ LieAlgebra.lie_smul a x y

/-- The bracket of the spans of the root vectors of two sets `s` and `t` of roots lies in the span of the root vectors
of a set `u`, if `u` contains all roots that are the sum of a root in `s` and a root in `t`, and no such sum is zero. -/
theorem lie_mem_rootSpan {s t u : Set ι} (h0 : ∀ i ∈ s, ∀ j ∈ t, P.root i + P.root j ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ t, ∀ k, P.root k = P.root i + P.root j → k ∈ u) {x y : ChevalleyAlgebra c R}
    (hx : x ∈ rootSpan c R s) (hy : y ∈ rootSpan c R t) : ⁅x, y⁆ ∈ rootSpan c R u := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (lieBilin c R) ?_ x y hx hy
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  change ⁅rootVector c R i, rootVector c R j⁆ ∈ _
  by_cases hmem : P.root i + P.root j ∈ range P.root
  · obtain ⟨k, hk⟩ := hmem
    rw [rootVector_lie_rootVector_of_root_eq_add c R hk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ (h i hi j hj k hk)))
  · rw [rootVector_lie_rootVector_of_notMem_of_add_ne_zero c R hmem (h0 i hi j hj)]
    exact Submodule.zero_mem _

/-- The root vectors are linearly independent. -/
theorem linearIndependent_rootVector : LinearIndependent R (rootVector c R) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  simpa [rootCoeff_rootVector] using congrArg (rootCoeff c R i) hg

/-! ### The grading by the height -/

variable (b : P.Base)

/-- The part of height `h` of the Chevalley algebra: the Cartan part for `h = 0`, and the span of the root vectors of
the roots of height `h` for `h ≠ 0`. -/
noncomputable def heightPart (h : ℤ) : Submodule R (ChevalleyAlgebra c R) :=
  Submodule.span R ({x | h = 0 ∧ x ∈ range (cartanVector c R)} ∪ rootVector c R '' {i | b.height i = h})

/-- The vectors `h_y` have the height zero. -/
theorem cartanVector_mem_heightPart (y : Y) : cartanVector c R y ∈ heightPart c R b 0 :=
  Submodule.subset_span (Or.inl ⟨rfl, mem_range_self y⟩)

/-- The root vector `e_i` has the height of the root. -/
theorem rootVector_mem_heightPart (i : ι) : rootVector c R i ∈ heightPart c R b (b.height i) :=
  Submodule.subset_span (Or.inr (mem_image_of_mem _ rfl))

/-- The component of height `h` of an element. -/
noncomputable def heightComponent (h : ℤ) : ChevalleyAlgebra c R →ₗ[R] ChevalleyAlgebra c R :=
  letI := Fintype.ofFinite ι
  (if h = 0 then cartanMap c R ∘ₗ cartanCoeff c R else 0) +
    ∑ i with b.height i = h, (rootCoeff c R i).smulRight (rootVector c R i)

/-- The component in the Cartan part of the component of height `h`. -/
@[simp]
theorem cartanCoeff_heightComponent (h : ℤ) (x : ChevalleyAlgebra c R) :
    cartanCoeff c R (heightComponent c R b h x) = if h = 0 then cartanCoeff c R x else 0 := by
  split_ifs with h0 <;> simp [heightComponent, h0]

/-- The coefficients of the root vectors in the component of height `h`. -/
@[simp]
theorem rootCoeff_heightComponent (h : ℤ) (i : ι) (x : ChevalleyAlgebra c R) :
    rootCoeff c R i (heightComponent c R b h x) = if b.height i = h then rootCoeff c R i x else 0 := by
  classical
  by_cases h0 : h = 0 <;> simp [heightComponent, h0, rootCoeff_rootVector, Finset.sum_ite_eq]

/-- The component of height `h` lies in the part of height `h`. -/
theorem heightComponent_mem (h : ℤ) (x : ChevalleyAlgebra c R) : heightComponent c R b h x ∈ heightPart c R b h := by
  have hY (y : R ⊗[ℤ] Y) : cartanMap c R y ∈ heightPart c R b 0 := by
    induction y with
    | tmul a y =>
      rw [cartanMap_tmul]
      exact Submodule.smul_mem _ _ (cartanVector_mem_heightPart c R b y)
    | add y z hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz
  rw [heightComponent, LinearMap.add_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i hi ↦ ?_)
  · split_ifs with h0
    · exact h0 ▸ hY _
    · exact Submodule.zero_mem _
  · obtain rfl := (Finset.mem_filter.mp hi).2
    exact Submodule.smul_mem _ _ (rootVector_mem_heightPart c R b i)

variable {c R b} in
/-- An element has the height `h` if and only if its coordinates of other heights are zero. -/
theorem mem_heightPart_iff {h : ℤ} {x : ChevalleyAlgebra c R} :
    x ∈ heightPart c R b h ↔ (h ≠ 0 → cartanCoeff c R x = 0) ∧ ∀ i, b.height i ≠ h → rootCoeff c R i x = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨rfl, y, rfl⟩ | ⟨i, rfl, rfl⟩ := hx
      · exact ⟨fun h ↦ absurd rfl h, fun i _ ↦ by simp⟩
      · exact ⟨fun _ ↦ by simp, fun j hj ↦ rootCoeff_rootVector_of_ne c R fun h ↦ hj (h ▸ rfl)⟩
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨fun h ↦ by rw [map_add, hx.1 h, hy.1 h, add_zero], fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
    | smul a x _ hx => exact ⟨fun h ↦ by rw [map_smul, hx.1 h, smul_zero], fun i hi ↦ by simp [hx.2 i hi]⟩
  · rintro ⟨hY, h'⟩
    have hx : heightComponent c R b h x = x := by
      refine ext_coeff ?_ fun i ↦ ?_
      · rw [cartanCoeff_heightComponent]
        split_ifs with h0
        exacts [rfl, (hY h0).symm]
      · rw [rootCoeff_heightComponent]
        split_ifs with hi
        exacts [rfl, (h' i hi).symm]
    exact hx ▸ heightComponent_mem c R b h x

/-- For `h ≠ 0` the part of height `h` is the span of the root vectors of the roots of height `h`. -/
theorem heightPart_eq_rootSpan {h : ℤ} (h0 : h ≠ 0) : heightPart c R b h = rootSpan c R {i | b.height i = h} := by
  ext x
  simp [mem_heightPart_iff, mem_rootSpan_iff, h0]

/-- The bracket of two root vectors lies in the sum of the heights. -/
private theorem rootVector_lie_rootVector_mem (i j : ι) :
    ⁅rootVector c R i, rootVector c R j⁆ ∈ heightPart c R b (b.height i + b.height j) := by
  by_cases h0 : P.root i + P.root j = 0
  · have hj : j = P.reflectionPerm i i := P.root.injective (by simpa using eq_neg_of_add_eq_zero_right h0)
    have hh : b.height i + b.height j = 0 := by
      rw [hj, show b.height (P.reflectionPerm i i) = -b.height i from b.height_reflectionPerm_self i, add_neg_cancel]
    rw [rootVector_lie_rootVector_of_add_eq_zero c R h0, hh]
    exact cartanVector_mem_heightPart c R b _
  · by_cases hmem : P.root i + P.root j ∈ range P.root
    · obtain ⟨k, hk⟩ := hmem
      rw [rootVector_lie_rootVector_of_root_eq_add c R hk, ← b.height_add hk]
      exact Submodule.smul_mem _ _ (rootVector_mem_heightPart c R b k)
    · rw [rootVector_lie_rootVector_of_notMem_of_add_ne_zero c R hmem h0]
      exact Submodule.zero_mem _

/-- The bracket is homogeneous for the height. -/
theorem lie_mem_heightPart {h k : ℤ} {x y : ChevalleyAlgebra c R} (hx : x ∈ heightPart c R b h)
    (hy : y ∈ heightPart c R b k) : ⁅x, y⁆ ∈ heightPart c R b (h + k) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (lieBilin c R) ?_ x y hx hy
  rintro _ (⟨rfl, y, rfl⟩ | ⟨i, rfl, rfl⟩) _ (⟨rfl, z, rfl⟩ | ⟨j, rfl, rfl⟩) <;> rw [lieBilin, LinearMap.mk₂_apply]
  · simp
  · simpa using Submodule.smul_mem _ _ (rootVector_mem_heightPart c R b j)
  · simpa using Submodule.smul_mem _ _ (rootVector_mem_heightPart c R b i)
  · exact rootVector_lie_rootVector_mem c R b i j

/-- The component of height `h` of an element of height `k`. -/
theorem heightComponent_of_mem {h k : ℤ} {x : ChevalleyAlgebra c R} (hx : x ∈ heightPart c R b k) :
    heightComponent c R b h x = if k = h then x else 0 := by
  rw [mem_heightPart_iff] at hx
  refine ext_coeff ?_ fun i ↦ ?_
  · rw [cartanCoeff_heightComponent]
    split_ifs with h₁ h₂ h₂
    · rfl
    · rw [hx.1 fun h ↦ h₂ (h.trans h₁.symm), map_zero]
    · exact (hx.1 fun h ↦ h₁ (h₂.symm.trans h)).symm
    · rw [map_zero]
  · rw [rootCoeff_heightComponent]
    split_ifs with h₁ h₂ h₂
    · rfl
    · rw [hx.2 i fun h ↦ h₂ (h.symm.trans h₁), map_zero]
    · exact (hx.2 i fun h ↦ h₁ (h.trans h₂)).symm
    · rw [map_zero]

/-- The finite set of the heights that occur. -/
private noncomputable def heights : Finset ℤ :=
  letI := Fintype.ofFinite ι
  insert 0 (Finset.univ.image b.height)

/-- An element is the sum of its components. -/
private theorem sum_heights (x : ChevalleyAlgebra c R) : ∑ h ∈ heights b, heightComponent c R b h x = x := by
  refine ext_coeff ?_ fun i ↦ ?_
  · simp [heights]
  · simp [heights]

/-- **The grading of the Chevalley algebra by the height.** -/
@[no_expose]
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (heightPart c R b) where
  bracket_mem _ _ _ _ hx hy := lie_mem_heightPart c R b hx hy
  toDecomposition := .ofLinearMap _
    (∑ h ∈ heights b, DirectSum.lof R ℤ (fun h ↦ heightPart c R b h) h ∘ₗ
      (heightComponent c R b h).codRestrict _ (heightComponent_mem c R b h))
    (LinearMap.ext fun x ↦ by simpa [LinearMap.sum_apply] using sum_heights c R b x)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun x ↦ by
      have key (h : ℤ) : DirectSum.lof R ℤ (fun h ↦ heightPart c R b h) h
          ⟨heightComponent c R b h x, heightComponent_mem c R b h x⟩ =
          if k = h then DirectSum.lof R ℤ (fun h ↦ heightPart c R b h) k x else 0 := by
        split_ifs with hk
        · subst hk
          exact congrArg _ (Subtype.ext ((heightComponent_of_mem c R b x.2).trans (ite_eq_left rfl)))
        · rw [show (⟨heightComponent c R b h x, heightComponent_mem c R b h x⟩ : heightPart c R b h) = 0 from
            Subtype.ext ((heightComponent_of_mem c R b x.2).trans (ite_eq_right hk)), map_zero]
      suffices k ∉ heights b → 0 = DirectSum.lof R ℤ (fun h ↦ heightPart c R b h) k x by
        simpa [LinearMap.sum_apply, LinearMap.codRestrict, key] using this
      intro hk
      have hx := sum_heights c R b x
      rw [Finset.sum_congr rfl fun h _ ↦ heightComponent_of_mem c R b x.2, Finset.sum_ite_eq, ite_eq_right hk] at hx
      rw [show x = 0 from Subtype.ext hx.symm, map_zero])

/-! ### The positive part -/

/-- **The positive part `n` of the Chevalley algebra**: the span of the root vectors of the positive roots. Together
with the Cartan part it spans the Borel subalgebra that belongs to the base `b`. -/
noncomputable def positivePart : LieSubalgebra R (ChevalleyAlgebra c R) where
  __ := rootSpan c R {i | b.IsPos i}
  lie_mem' hx hy := by
    refine lie_mem_rootSpan c R (fun i hi j hj h0 ↦ ?_)
      (fun i (hi : b.IsPos i) j (hj : b.IsPos j) k hk ↦ RootPairing.Base.IsPos.add hi hj hk) hx hy
    have hj' : j = P.reflectionPerm i i := P.root.injective (by simpa using eq_neg_of_add_eq_zero_right h0)
    have hh : b.height j = -b.height i := hj' ▸ b.height_reflectionPerm_self i
    rw [mem_ofPred_eq, RootPairing.Base.isPos_iff] at hi hj
    omega

/-- The positive part as a subspace. -/
theorem toSubmodule_positivePart : (positivePart c R b).toSubmodule = rootSpan c R {i | b.IsPos i} :=
  rfl

variable {c R b} in
/-- An element lies in the positive part if and only if its other coordinates are zero. -/
theorem mem_positivePart_iff {x : ChevalleyAlgebra c R} :
    x ∈ positivePart c R b ↔ cartanCoeff c R x = 0 ∧ ∀ i, ¬ b.IsPos i → rootCoeff c R i x = 0 :=
  mem_rootSpan_iff

/-- The parts of positive height lie in the positive part. -/
theorem heightPart_le_positivePart {h : ℤ} (h0 : 0 < h) :
    heightPart c R b h ≤ (positivePart c R b).toSubmodule := by
  rw [heightPart_eq_rootSpan c R b h0.ne']
  exact Submodule.span_mono (image_mono fun i (hi : b.height i = h) ↦ b.isPos_iff.mpr (hi ▸ h0))

/-- The components of an element of the positive part lie in the positive part. -/
theorem heightComponent_mem_positivePart (h : ℤ) {x : ChevalleyAlgebra c R} (hx : x ∈ positivePart c R b) :
    heightComponent c R b h x ∈ positivePart c R b := by
  rw [mem_positivePart_iff] at hx ⊢
  refine ⟨by simp [hx.1], fun i hi ↦ by simp [hx.2 i hi]⟩

/-- An element of the positive part is the sum of its components of positive height. -/
theorem sum_heightComponent_of_mem_positivePart {H : ℕ} (hH : ∀ i, b.height i ≤ H) {x : ChevalleyAlgebra c R}
    (hx : x ∈ positivePart c R b) : ∑ h ∈ Finset.Icc 1 H, heightComponent c R b (h : ℕ) x = x := by
  rw [mem_positivePart_iff] at hx
  refine ext_coeff (by simp [hx.1]) fun i ↦ ?_
  rw [map_sum]
  simp only [rootCoeff_heightComponent]
  by_cases hi : b.IsPos i
  · obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (b.isPos_iff.mp hi).le
    have h1 := b.isPos_iff.mp hi
    have h2 := hH i
    simp only [hh, Nat.cast_inj, Finset.sum_ite_eq, Finset.mem_Icc]
    rw [ite_eq_left (by omega)]
  · simp [hx.2 i hi]

/-- The span of a set of root vectors is finitely generated. -/
instance (s : Set ι) : Module.Finite R (rootSpan c R s) :=
  Module.Finite.span_of_finite R ((toFinite s).image _)

/-! ### Rescaling, and the action of the torus -/

/-- The linear map that multiplies the vectors `h_y` by `a₀` and each root vector `e_i` by `a i`. -/
private noncomputable def scaleMap (a₀ : R) (a : ι → R) : ChevalleyAlgebra c R →ₗ[R] ChevalleyAlgebra c R :=
  letI := Fintype.ofFinite ι
  a₀ • cartanMap c R ∘ₗ cartanCoeff c R + ∑ i, (rootCoeff c R i).smulRight (a i • rootVector c R i)

/-- The map `scaleMap` multiplies the vectors `h_y` by `a₀`. -/
private theorem scaleMap_cartanVector (a₀ : R) (a : ι → R) (y : Y) :
    scaleMap c R a₀ a (cartanVector c R y) = a₀ • cartanVector c R y := by
  simp [scaleMap]

/-- The map `scaleMap` multiplies the root vector `e_i` by `a i`. -/
private theorem scaleMap_rootVector (a₀ : R) (a : ι → R) (i : ι) :
    scaleMap c R a₀ a (rootVector c R i) = a i • rootVector c R i := by
  classical
  simp [scaleMap, rootCoeff_rootVector]

/-- The maps `scaleMap` of inverse factors are inverse to each other. -/
private theorem scaleMap_scaleMap {a₀ a₀' : R} {a a' : ι → R} (h₀ : a₀ * a₀' = 1) (h : ∀ i, a i * a' i = 1)
    (x : ChevalleyAlgebra c R) : scaleMap c R a₀ a (scaleMap c R a₀' a' x) = x :=
  LinearMap.congr_fun (f := scaleMap c R a₀ a ∘ₗ scaleMap c R a₀' a') (g := LinearMap.id)
    (linearMap_ext (fun y ↦ by simp [scaleMap_cartanVector, smul_smul, mul_comm a₀', h₀])
      fun i ↦ by simp [scaleMap_rootVector, smul_smul, mul_comm (a' i), h]) x

/-- **Rescaling by the height**: the linear automorphism of the Chevalley algebra that multiplies the part of height `h`
by the unit `u h`. -/
@[no_expose]
noncomputable def heightScaling (u : ℤ → Rˣ) : ChevalleyAlgebra c R ≃ₗ[R] ChevalleyAlgebra c R where
  __ := scaleMap c R (u 0) fun i ↦ (u (b.height i) : R)
  invFun := scaleMap c R (↑(u 0)⁻¹) fun i ↦ (↑(u (b.height i))⁻¹ : R)
  left_inv := scaleMap_scaleMap c R (Units.inv_mul _) fun _ ↦ Units.inv_mul _
  right_inv := scaleMap_scaleMap c R (Units.mul_inv _) fun _ ↦ Units.mul_inv _

/-- The rescaling multiplies the root vector `e_i` by the unit that belongs to its height. -/
@[simp]
theorem heightScaling_rootVector (u : ℤ → Rˣ) (i : ι) :
    heightScaling c R b u (rootVector c R i) = (u (b.height i) : R) • rootVector c R i :=
  scaleMap_rootVector c R _ _ i

/-- The rescaling multiplies the elements of height `h` by `u h`. -/
theorem heightScaling_of_mem (u : ℤ → Rˣ) {h : ℤ} {x : ChevalleyAlgebra c R} (hx : x ∈ heightPart c R b h) :
    heightScaling c R b u x = (u h : R) • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rfl, y, rfl⟩ | ⟨i, rfl, rfl⟩ := hx
    · exact scaleMap_cartanVector c R _ _ y
    · exact heightScaling_rootVector c R b u i
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

/-- The rescaling preserves the span of each set of root vectors. -/
theorem heightScaling_mem_rootSpan_iff (u : ℤ → Rˣ) {s : Set ι} {x : ChevalleyAlgebra c R} :
    heightScaling c R b u x ∈ rootSpan c R s ↔ x ∈ rootSpan c R s := by
  have key (u : ℤ → Rˣ) (x) (hx : x ∈ rootSpan c R s) : heightScaling c R b u x ∈ rootSpan c R s := by
    refine (Submodule.span_le (p := (rootSpan c R s).comap (heightScaling c R b u).toLinearMap)).mpr ?_ hx
    rintro _ ⟨i, hi, rfl⟩
    change heightScaling c R b u _ ∈ rootSpan c R s
    rw [heightScaling_rootVector]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))
  exact ⟨fun h ↦ (heightScaling c R b u).symm_apply_apply x ▸ key u⁻¹ _ h, key u x⟩

/-- The map `scaleMap` of a multiplicative function on the roots respects the bracket. -/
private theorem scaleMap_lie {a : ι → R} (h0 : ∀ i j, P.root i + P.root j = 0 → a i * a j = 1)
    (h : ∀ i j k, P.root k = P.root i + P.root j → a k = a i * a j) (x y : ChevalleyAlgebra c R) :
    scaleMap c R 1 a ⁅x, y⁆ = ⁅scaleMap c R 1 a x, scaleMap c R 1 a y⁆ := by
  suffices (lieBilin c R).compr₂ (scaleMap c R 1 a) =
      (lieBilin c R).compl₁₂ (scaleMap c R 1 a) (scaleMap c R 1 a) from LinearMap.congr_fun₂ this x y
  refine linearMap_ext (fun y ↦ linearMap_ext (fun z ↦ ?_) fun j ↦ ?_)
    fun i ↦ linearMap_ext (fun z ↦ ?_) fun j ↦ ?_ <;>
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, lieBilin, LinearMap.mk₂_apply, scaleMap_cartanVector,
      scaleMap_rootVector, one_smul, smul_lie, LieAlgebra.lie_smul]
  · simp
  · simp [scaleMap_rootVector, smul_comm (a j)]
  · simp [scaleMap_rootVector, smul_comm (a i)]
  · by_cases hij : P.root i + P.root j = 0
    · rw [rootVector_lie_rootVector_of_add_eq_zero c R hij, scaleMap_cartanVector, smul_smul, mul_comm, h0 i j hij]
    · by_cases hmem : P.root i + P.root j ∈ range P.root
      · obtain ⟨k, hk⟩ := hmem
        rw [rootVector_lie_rootVector_of_root_eq_add c R hk, map_smul, scaleMap_rootVector, h i j k hk, smul_smul,
          smul_smul, smul_smul]
        ring_nf
      · rw [rootVector_lie_rootVector_of_notMem_of_add_ne_zero c R hmem hij, map_zero, smul_zero, smul_zero]

/-- **The action of the torus.** Let `a` be a multiplicative function on the roots with units of `R` as values. The
linear map that is the identity on the Cartan part and multiplies the root vector `e_i` by `a i` is an automorphism of
the Chevalley algebra. The functions `a` are the points over `R` of the split torus of the adjoint group. A homomorphism
`t` from the weights `X` to the units, a point of the torus with the characters `X`, gives the function `a i = t αᵢ`. -/
@[no_expose]
noncomputable def torusEquiv (a : ι → Rˣ) (h0 : ∀ i j, P.root i + P.root j = 0 → a i * a j = 1)
    (h : ∀ i j k, P.root k = P.root i + P.root j → a k = a i * a j) :
    ChevalleyAlgebra c R ≃ₗ⁅R⁆ ChevalleyAlgebra c R where
  __ := scaleMap c R 1 fun i ↦ (a i : R)
  map_lie' {x y} := scaleMap_lie c R (fun i j hij ↦ by rw [← Units.val_mul, h0 i j hij, Units.val_one])
    (fun i j k hk ↦ by rw [← Units.val_mul, h i j k hk]) x y
  invFun := scaleMap c R 1 fun i ↦ (↑(a i)⁻¹ : R)
  left_inv := scaleMap_scaleMap c R (one_mul 1) fun _ ↦ Units.inv_mul _
  right_inv := scaleMap_scaleMap c R (one_mul 1) fun _ ↦ Units.mul_inv _

/-- The torus fixes the vectors `h_y`. -/
@[simp]
theorem torusEquiv_cartanVector (a : ι → Rˣ) (h0) (h) (y : Y) :
    torusEquiv c R a h0 h (cartanVector c R y) = cartanVector c R y :=
  (scaleMap_cartanVector c R _ _ y).trans (one_smul R _)

/-- The torus multiplies the root vector `e_i` by `a i`. -/
@[simp]
theorem torusEquiv_rootVector (a : ι → Rˣ) (h0) (h) (i : ι) :
    torusEquiv c R a h0 h (rootVector c R i) = (a i : R) • rootVector c R i :=
  scaleMap_rootVector c R _ _ i

end ChevalleyAlgebra

end Functoriality
