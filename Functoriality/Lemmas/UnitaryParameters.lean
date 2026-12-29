/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Lemmas.ConjugateSelfDual
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.GroupTheory.Index.Two
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.RepresentationTheory.OfGL
import Functoriality.Lemmas.ConjugateSelfDualElliptic
import Functoriality.Lemmas.ConjugateSelfDualMultiplicities
import Mathlib.GroupTheory.IndexNormal
import TauCeti.Data.ZMod.Two

/-!
# Parameters of unitary groups and conjugate self-dual representations

Let `Λ` be a subgroup of index two in a group `Γ`, for example the Galois groups of the two fields of a quadratic
extension. Let `θ (x) = J x⁻ᵀ J⁻¹` be the pinned outer automorphism of `GLₙ₊₁(k)`, where `J` is the antidiagonal matrix
with the entries `1, -1, 1, …`. The group `D = GLₙ₊₁(k) ⋊ ℤ/2`, in which the generator of `ℤ/2` acts by `θ`, is a form
of the `L`-group of a unitary group in `n + 1` variables. This file describes the homomorphisms `σ : Γ → D` that lie
over the homomorphism `Γ → ℤ/2` with the kernel `Λ`, in terms of their restrictions `r : Λ → GLₙ₊₁(k)`.

Fix an element `s` of `Γ` outside `Λ`. If `g` is the component of `σ (s)` in `GLₙ₊₁(k)`, then the bilinear form with the
matrix `(g J)⁻¹` is a conjugate self-dual form of sign `(-1)ⁿ` for `r`, as in the file `ConjugateSelfDual.lean`. The
sign comes from `Jᵀ = (-1)ⁿ J`. Conversely, every such form belongs to exactly one extension `σ` of `r`
(`IsExtension.isConjSelfDualForm`, `existsUnique_isExtension`).

## Main results

Let `k` be algebraically closed of characteristic different from two.

* `exists_isExtension_iff_forall`: a semisimple representation `r` has an extension `σ` if and only if every irreducible
  representation has the same multiplicity in `r` as its conjugate dual, and the irreducible representations that are
  conjugate self-dual of sign `(-1)ⁿ⁺¹` have even multiplicity.
* `IsExtension.exists_conj`: the extension is unique up to conjugation by `GLₙ₊₁(k)`. More generally, extensions of
  isomorphic representations are conjugate.
* `IsExtension.finite_centralizer_iff_exists_finset`: for semisimple `r`, the centralizer of `σ` in `GLₙ₊₁(k)` is
  finite, that is, `σ` is elliptic, if and only if `r` is a direct sum of pairwise nonisomorphic irreducible
  representations that are conjugate self-dual of sign `(-1)ⁿ`.

The statements hold for all semidirect products `GLₙ₊₁(k) ⋊ Δ`, where `Δ` is a group with a homomorphism `Γ → Δ` such
that the elements of `Λ` act trivially and the other elements of `Γ` act by `θ` (`IsUnitaryAction`). Examples are
`Δ = ℤ/2` (`isUnitaryAction_indexTwoCharacter`), `Δ = Γ / Λ` and `Δ = Γ`. There are no topologies in this file.

These statements are used for Theorem 6.4.
-/

@[expose] public section

open LinearMap (BilinForm)
open Matrix SemidirectProduct TauCeti
open Module (finrank)
open Representation (ofGL)

namespace Functoriality

/-! ### Homomorphisms on a group with a subgroup of index two -/

section IndexTwo

variable {Γ G : Type*} [Group Γ] [Group G] {Λ : Subgroup Γ} {s : Γ}

/-- Two homomorphisms are equal if they agree on a subgroup of index two and at an element outside it. -/
private theorem ext_of_index_eq_two (hΛ : Λ.index = 2) (hs : s ∉ Λ) {F F' : Γ →* G} (h : ∀ h : Λ, F h = F' h)
    (h' : F s = F' s) : F = F' := by
  ext γ
  by_cases hγ : γ ∈ Λ
  · exact h ⟨γ, hγ⟩
  · have hmem : γ * s⁻¹ ∈ Λ := (Subgroup.mul_mem_iff_of_index_two hΛ).2 (by simp [hγ, hs])
    calc F γ = F (γ * s⁻¹) * F s := by rw [← map_mul, inv_mul_cancel_right]
      _ = F' (γ * s⁻¹) * F' s := by rw [h', h ⟨_, hmem⟩]
      _ = F' γ := by rw [← map_mul, inv_mul_cancel_right]

/-- **Extension of a homomorphism from a subgroup of index two.** Let `Λ` be a subgroup of index two in `Γ`, let `s` be
an element outside `Λ`, and let `u = s²`. Let `f` be a homomorphism from `Λ` to a group and `t` an element of this group
with `t f (h) = f (s h s⁻¹) t` for all `h`, and `t² = f (u)`. Then there is exactly one homomorphism on `Γ` that extends
`f` and maps `s` to `t`. -/
theorem existsUnique_monoidHom_of_index_eq_two [Λ.Normal] (hΛ : Λ.index = 2) (hs : s ∉ Λ) {u : Λ}
    (hu : (u : Γ) = s * s) (f : Λ →* G) {t : G} (ht : ∀ h, t * f h = f (MulAut.conjNormal s h) * t)
    (htu : t * t = f u) : ∃! F : Γ →* G, (∀ h : Λ, F h = f h) ∧ F s = t := by
  classical
  have hmem {a b : Γ} : a * b ∈ Λ ↔ (a ∈ Λ ↔ b ∈ Λ) := Subgroup.mul_mem_iff_of_index_two hΛ
  have hcoset {γ : Γ} (h : γ ∉ Λ) : γ * s⁻¹ ∈ Λ := hmem.2 (by simp [h, hs])
  -- the elements of `Γ` are `h` and `h s` for `h` in `Λ`
  let F (γ : Γ) : G := if h : γ ∈ Λ then f ⟨γ, h⟩ else f ⟨γ * s⁻¹, hcoset h⟩ * t
  have hF₁ {γ : Γ} (h : γ ∈ Λ) : F γ = f ⟨γ, h⟩ := dite_eq_left h
  have hF₂ {γ : Γ} (h : γ ∉ Λ) : F γ = f ⟨γ * s⁻¹, hcoset h⟩ * t := dite_eq_right h
  have hmul (a b : Γ) : F (a * b) = F a * F b := by
    by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
    · rw [hF₁ ha, hF₁ hb, hF₁ (mul_mem ha hb), ← map_mul]
      rfl
    · rw [hF₁ ha, hF₂ hb, hF₂ (by simp [hmem, ha, hb]), ← mul_assoc, ← map_mul]
      exact congrArg (f · * t) (Subtype.ext (mul_assoc a b s⁻¹))
    · rw [hF₂ ha, hF₁ hb, hF₂ (by simp [hmem, ha, hb]), mul_assoc (f _), ht, ← mul_assoc (f _), ← map_mul]
      refine congrArg (f · * t) (Subtype.ext ?_)
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]
      group
    · rw [hF₂ ha, hF₂ hb, hF₁ (hmem.2 (by simp [ha, hb])), mul_assoc (f _), ← mul_assoc t, ht, mul_assoc _ t, htu,
        ← map_mul, ← map_mul]
      refine congrArg f (Subtype.ext ?_)
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, hu]
      group
  have hs' : F s = t := by
    rw [hF₂ hs, show (⟨s * s⁻¹, hcoset hs⟩ : Λ) = 1 from Subtype.ext (mul_inv_cancel s), map_one, one_mul]
  exact ⟨MonoidHom.mk' F hmul, ⟨fun h ↦ hF₁ h.2, hs'⟩, fun F' h ↦ ext_of_index_eq_two hΛ hs
    (fun x ↦ (h.1 x).trans (hF₁ x.2).symm) (h.2.trans hs'.symm)⟩

end IndexTwo

/-! ### The group `GLₙ₊₁(k) ⋊ Δ` -/

variable {k Γ Δ : Type*} [Field k] [Group Γ] [Group Δ] {n : ℕ} {Λ : Subgroup Γ} {π : Γ →* Δ}
  {α : Δ →* MulAut (GL (Fin (n + 1)) k)}

/-- The action of the group with two elements on `GLₙ₊₁(k)` for which the generator acts by the pinned outer
automorphism `x ↦ J x⁻ᵀ J⁻¹`, where `J` is the antidiagonal matrix with the entries `1, -1, 1, …`. The semidirect
product for this action is the group `GLₙ₊₁(k) ⋊ ℤ/2`. -/
noncomputable def unitaryAction (n : ℕ) (k : Type*) [Field k] :
    Multiplicative (ZMod 2) →* MulAut (GL (Fin (n + 1)) k) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨typeAGraphAutomorphism n k, (sq _).trans (typeAGraphAutomorphism_mul_self n)⟩

/-- For a homomorphism `π : Γ → Δ` and an action `α` of `Δ` on `GLₙ₊₁(k)`: the elements of the subgroup `Λ` of `Γ` act
trivially, and the elements outside `Λ` act by the pinned outer automorphism `x ↦ J x⁻ᵀ J⁻¹`. So `GLₙ₊₁(k) ⋊ Δ` is a
form of the `L`-group of a unitary group in `n + 1` variables, for the quadratic extension that belongs to `Λ`. -/
structure IsUnitaryAction (Λ : Subgroup Γ) (π : Γ →* Δ) (α : Δ →* MulAut (GL (Fin (n + 1)) k)) : Prop where
  /-- The elements of `Λ` act trivially. -/
  apply_of_mem {γ : Γ} (h : γ ∈ Λ) : α (π γ) = 1
  /-- The elements outside `Λ` act by the pinned outer automorphism. -/
  apply_of_notMem {γ : Γ} (h : γ ∉ Λ) : α (π γ) = typeAGraphAutomorphism n k

/-- For every homomorphism `χ : Δ → ℤ/2` such that `Λ` is the kernel of the composition of `π : Γ → Δ` and `χ`, the
action of `Δ` on `GLₙ₊₁(k)` through `χ` and `unitaryAction` has the property `IsUnitaryAction`. -/
theorem isUnitaryAction_comp {χ : Δ →* Multiplicative (ZMod 2)} (hχ : ∀ γ, χ (π γ) = 1 ↔ γ ∈ Λ) :
    IsUnitaryAction Λ π ((unitaryAction n k).comp χ) where
  apply_of_mem h := by rw [MonoidHom.comp_apply, (hχ _).2 h, map_one]
  apply_of_notMem h := by
    rw [MonoidHom.comp_apply, (χ (π _)).eq_one_or_eq_ofAdd_one.resolve_left (mt (hχ _).1 h)]
    exact zmodMonoidHomEquiv_symm_apply_ofAdd_one _

/-- The main example of `IsUnitaryAction`: the action `unitaryAction` of `ℤ/2`, with the homomorphism `Γ → ℤ/2` whose
kernel is the subgroup `Λ` of index two. -/
theorem isUnitaryAction_indexTwoCharacter (hΛ : Λ.index = 2) :
    IsUnitaryAction Λ (Λ.indexTwoCharacter hΛ) (unitaryAction n k) :=
  isUnitaryAction_comp (χ := .id _) fun _ ↦ Subgroup.indexTwoCharacter_eq_one_iff hΛ

/-- The homomorphism `σ : Γ → G ⋊ Δ` is an extension of `r : Λ → G`: it lies over `π : Γ → Δ`, and its component in `G`
is equal to `r` on `Λ`. -/
structure IsExtension {G : Type*} [Group G] {α : Δ →* MulAut G} (π : Γ →* Δ) (r : Λ →* G) (σ : Γ →* G ⋊[α] Δ) :
    Prop where
  /-- The component of `σ` in `Δ` is `π`. -/
  right_apply (γ : Γ) : (σ γ).right = π γ
  /-- On `Λ`, the component of `σ` in `G` is `r`. -/
  left_apply (h : Λ) : (σ h).left = r h

/-- Every homomorphism `σ : Γ → GLₙ₊₁(k) ⋊ Δ` over `Δ` is the extension of exactly one homomorphism
`r : Λ → GLₙ₊₁(k)`, namely of its restriction. -/
theorem existsUnique_restriction (hα : IsUnitaryAction Λ π α) {σ : Γ →* GL (Fin (n + 1)) k ⋊[α] Δ}
    (hσ : ∀ γ, (σ γ).right = π γ) : ∃! r : Λ →* GL (Fin (n + 1)) k, IsExtension π r σ :=
  ⟨MonoidHom.mk' (fun h ↦ (σ h).left) fun a b ↦ by
      rw [Subgroup.coe_mul, map_mul, mul_left, hσ, hα.apply_of_mem a.2, MulAut.one_apply],
    ⟨hσ, fun _ ↦ rfl⟩, fun _ h ↦ MonoidHom.ext fun x ↦ (h.left_apply x).symm⟩

/-! ### Bilinear forms and elements of `GLₙ₊₁(k)` -/

/-- The bilinear form on `kⁿ⁺¹` that has the matrix `(g J)⁻¹`, for an element `g` of `GLₙ₊₁(k)` and the antidiagonal
matrix `J` with the entries `1, -1, 1, …`. -/
noncomputable def formOfGL (g : GL (Fin (n + 1)) k) : BilinForm k (Fin (n + 1) → k) :=
  Matrix.toBilin' ((g * typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k)

/-- The form `formOfGL g` is nondegenerate. -/
theorem nondegenerate_formOfGL (g : GL (Fin (n + 1)) k) : (formOfGL g).Nondegenerate :=
  BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (GeneralLinearGroup.det_ne_zero _)

/-- Every nondegenerate bilinear form on `kⁿ⁺¹` is `formOfGL g` for exactly one `g`. -/
theorem existsUnique_formOfGL_eq {B : BilinForm k (Fin (n + 1) → k)} (hB : B.Nondegenerate) :
    ∃! g : GL (Fin (n + 1)) k, formOfGL g = B := by
  have hdet := (BilinForm.nondegenerate_toBilin'_iff_det_ne_zero (M := BilinForm.toMatrix' B)).1
    (by rwa [Matrix.toBilin'_toMatrix'])
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ hdet)⁻¹ * (typeAGraphConjugator n k)⁻¹, ?_, fun g hg ↦ ?_⟩
  · change Matrix.toBilin' _ = B
    rw [inv_mul_cancel_right, inv_inv]
    exact Matrix.toBilin'_toMatrix' B
  · rw [eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one, mul_eq_one_iff_inv_eq]
    refine Units.ext (Matrix.toBilin'.injective (hg.trans ?_))
    exact (Matrix.toBilin'_toMatrix' B).symm

/-- Base change of the forms: the value of the form of `g₂` at `(x v, y w)` is equal to the value of the form of `g₁` at
`(v, w)`, for all `v` and `w`, if and only if `y g₁ = g₂ θ (x)`, where `θ` is the pinned outer automorphism. -/
theorem formOfGL_mulVec_mulVec_iff {g₁ g₂ x y : GL (Fin (n + 1)) k} :
    (∀ v w, formOfGL g₂ (x.1 *ᵥ v) (y.1 *ᵥ w) = formOfGL g₁ v w) ↔ y * g₁ = g₂ * typeAGraphAutomorphism n k x := by
  -- in matrices, the condition is `xᵀ (g₂ J)⁻¹ y = (g₁ J)⁻¹`
  have h : (∀ v w, formOfGL g₂ (x.1 *ᵥ v) (y.1 *ᵥ w) = formOfGL g₁ v w) ↔
      x.1ᵀ * ((g₂ * typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k) * y.1 =
        ((g₁ * typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k) := by
    rw [← Matrix.toBilin'.injective.eq_iff, ← Matrix.toBilin'_comp]
    exact ⟨fun h ↦ LinearMap.ext₂ h, fun h v w ↦ LinearMap.congr_fun₂ h v w⟩
  rw [h, ← GeneralLinearGroup.coe_inv_inverseTranspose, ← Units.val_mul, ← Units.val_mul, Units.val_inj,
    typeAGraphAutomorphism_apply, mul_assoc, inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq, ← mul_assoc y, ← eq_mul_inv_iff_mul_eq, mul_assoc g₂, mul_assoc g₂]

/-- Exchange of the variables: up to the sign `(-1)ⁿ`, this replaces `g` by `θ (g)⁻¹` for the pinned outer automorphism
`θ`. -/
theorem formOfGL_swap (g : GL (Fin (n + 1)) k) (v w : Fin (n + 1) → k) :
    formOfGL g w v = (-1) ^ n * formOfGL (typeAGraphAutomorphism n k g)⁻¹ v w := by
  -- the transpose of `(g J)⁻¹` is `g⁻ᵀ J = (-1)ⁿ g⁻ᵀ J⁻¹`
  have hJ : (typeAGraphConjugator n k).1 = (-1 : k) ^ n • ((typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k).1 := by
    rw [GeneralLinearGroup.coe_inv, typeAGraphConjugator_inv_eq_transpose, transpose_typeAGraphConjugator, smul_smul,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h1 : ((g * typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k).1ᵀ =
      (-1 : k) ^ n • (((typeAGraphAutomorphism n k g)⁻¹ * typeAGraphConjugator n k)⁻¹ : GL (Fin (n + 1)) k).1 := by
    rw [← GeneralLinearGroup.coe_inverseTranspose, map_mul, inverseTranspose_typeAGraphConjugator, Units.val_mul, hJ,
      Matrix.mul_smul, ← Units.val_mul, typeAGraphAutomorphism_apply]
    congr 2
    group
  rw [formOfGL, formOfGL, Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec, dotProduct_comm,
    ← mulVec_transpose, h1, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The representation that is given by a homomorphism `r` to `GLₙ₊₁(k)` acts by matrix multiplication. -/
private theorem ofGL_apply_apply {H : Type*} [Group H] (r : H →* GL (Fin (n + 1)) k) (h : H) (x : Fin (n + 1) → k) :
    ofGL r h x = (r h).1 *ᵥ x := by
  rw [Representation.ofGL_apply]
  rfl

/-- **The equations for an extension.** The form `formOfGL g` is conjugate self-dual of sign `(-1)ⁿ` for the
representation given by `r : H → GLₙ₊₁(k)` if and only if `g θ (r (h)) = r (φ (h)) g` for all `h` and `g θ (g) = r (u)`,
where `θ` is the pinned outer automorphism of `GLₙ₊₁(k)`. -/
theorem isConjSelfDualForm_formOfGL_iff {H : Type*} [Group H] {φ : H ≃* H} {u : H} {r : H →* GL (Fin (n + 1)) k}
    {g : GL (Fin (n + 1)) k} : IsConjSelfDualForm φ u ((-1) ^ n) (ofGL r) (formOfGL g) ↔
      (∀ h, g * typeAGraphAutomorphism n k (r h) = r (φ h) * g) ∧ g * typeAGraphAutomorphism n k g = r u := by
  have h₁ (h : H) : (∀ x y, formOfGL g (ofGL r h x) (ofGL r (φ h) y) = formOfGL g x y) ↔
      g * typeAGraphAutomorphism n k (r h) = r (φ h) * g := by
    simp only [ofGL_apply_apply]
    rw [formOfGL_mulVec_mulVec_iff, eq_comm]
  have h₂ : (∀ x y, formOfGL g y (ofGL r u x) = (-1) ^ n * formOfGL g x y) ↔
      g * typeAGraphAutomorphism n k g = r u := by
    have h (x y : Fin (n + 1) → k) : formOfGL g y (ofGL r u x) = (-1) ^ n * formOfGL g x y ↔
        formOfGL (typeAGraphAutomorphism n k g)⁻¹ ((r u).1 *ᵥ x) ((1 : GL (Fin (n + 1)) k).1 *ᵥ y) =
          formOfGL g x y := by
      rw [formOfGL_swap, ofGL_apply_apply, Units.val_one, one_mulVec,
        mul_right_inj' (pow_ne_zero n (neg_ne_zero.2 one_ne_zero))]
    simp only [h]
    rw [formOfGL_mulVec_mulVec_iff, one_mul, eq_inv_mul_iff_mul_eq, ← (typeAGraphAutomorphism n k).injective.eq_iff,
      map_mul, typeAGraphAutomorphism_typeAGraphAutomorphism, typeAGraphAutomorphism_typeAGraphAutomorphism]
  exact ⟨fun h ↦ ⟨fun x ↦ (h₁ x).1 (h.apply_apply x), h₂.1 h.apply_swap⟩,
    fun h ↦ ⟨nondegenerate_formOfGL g, fun x ↦ (h₁ x).2 (h.1 x), h₂.2 h.2⟩⟩

/-! ### Extensions and conjugate self-dual forms -/

section Extension

variable {s : Γ} {r r₁ r₂ : Λ →* GL (Fin (n + 1)) k} {σ σ₁ σ₂ : Γ →* GL (Fin (n + 1)) k ⋊[α] Δ}

section Normal

variable [Λ.Normal] {u : Λ}

/-- **From an extension to a form.** If `σ` extends `r` and `g` is the component of `σ (s)` in `GLₙ₊₁(k)`, then the form
with the matrix `(g J)⁻¹` is conjugate self-dual of sign `(-1)ⁿ` for `r`. -/
theorem IsExtension.isConjSelfDualForm (hα : IsUnitaryAction Λ π α) (hs : s ∉ Λ) (hu : (u : Γ) = s * s)
    (hσ : IsExtension π r σ) :
    IsConjSelfDualForm (MulAut.conjNormal s) u ((-1) ^ n) (ofGL r) (formOfGL (σ s).left) := by
  have hmul (a b : Γ) : (σ (a * b)).left = (σ a).left * α (π a) (σ b).left := by
    rw [map_mul, mul_left, hσ.right_apply]
  refine isConjSelfDualForm_formOfGL_iff.2 ⟨fun h ↦ ?_, ?_⟩
  · -- the two ways to write `s h = (s h s⁻¹) s`
    have h1 := hmul s h
    have h2 := hmul (MulAut.conjNormal s h : Λ) s
    rw [hα.apply_of_notMem hs, hσ.left_apply] at h1
    rw [hα.apply_of_mem (Subtype.prop _), hσ.left_apply, MulAut.one_apply] at h2
    rw [← h1, ← h2, MulAut.conjNormal_apply, inv_mul_cancel_right]
  · rw [← hσ.left_apply u, hu, hmul, hα.apply_of_notMem hs]

/-- **From a form to an extension.** Every conjugate self-dual form of sign `(-1)ⁿ` for `r` comes from exactly one
extension `σ` of `r`. -/
theorem existsUnique_isExtension (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2) (hs : s ∉ Λ) (hu : (u : Γ) = s * s)
    {B : BilinForm k (Fin (n + 1) → k)} (hB : IsConjSelfDualForm (MulAut.conjNormal s) u ((-1) ^ n) (ofGL r) B) :
    ∃! σ : Γ →* GL (Fin (n + 1)) k ⋊[α] Δ, IsExtension π r σ ∧ formOfGL (σ s).left = B := by
  obtain ⟨g, rfl, hg⟩ := existsUnique_formOfGL_eq hB.nondegenerate
  obtain ⟨h1, h2⟩ := isConjSelfDualForm_formOfGL_iff.1 hB
  let f : Λ →* GL (Fin (n + 1)) k ⋊[α] Δ := MonoidHom.mk' (fun h ↦ ⟨r h, π h⟩) fun a b ↦ by
    refine SemidirectProduct.ext ?_ ?_
    · rw [mul_left, hα.apply_of_mem a.2, MulAut.one_apply, map_mul]
    · exact map_mul π (a : Γ) b
  have ht (h : Λ) : ⟨g, π s⟩ * f h = f (MulAut.conjNormal s h) * ⟨g, π s⟩ := by
    refine SemidirectProduct.ext ?_ ?_
    · change g * α (π s) (r h) = r (MulAut.conjNormal s h) * α (π (MulAut.conjNormal s h : Λ)) g
      rw [hα.apply_of_notMem hs, hα.apply_of_mem (Subtype.prop _), h1, MulAut.one_apply]
    · change π s * π h = π (MulAut.conjNormal s h : Λ) * π s
      rw [← map_mul, ← map_mul, MulAut.conjNormal_apply, inv_mul_cancel_right]
  have htu : ⟨g, π s⟩ * ⟨g, π s⟩ = f u := by
    refine SemidirectProduct.ext ?_ ?_
    · change g * α (π s) g = r u
      rw [hα.apply_of_notMem hs, h2]
    · change π s * π s = π u
      rw [← map_mul, hu]
  obtain ⟨σ, ⟨hσ, hσs⟩, huniq⟩ := existsUnique_monoidHom_of_index_eq_two hΛ hs hu f ht htu
  have hright : rightHom.comp σ = π := ext_of_index_eq_two hΛ hs
    (fun h ↦ congrArg SemidirectProduct.right (hσ h)) (congrArg SemidirectProduct.right hσs)
  refine ⟨σ, ⟨⟨DFunLike.congr_fun hright, fun h ↦ congrArg SemidirectProduct.left (hσ h)⟩, by rw [hσs]⟩,
    fun σ' h ↦ huniq σ' ⟨fun x ↦ ?_, ?_⟩⟩
  · exact SemidirectProduct.ext (h.1.left_apply x) (h.1.right_apply x)
  · exact SemidirectProduct.ext (hg _ h.2) (h.1.right_apply s)

/-- A homomorphism `r : Λ → GLₙ₊₁(k)` extends to a homomorphism `Γ → GLₙ₊₁(k) ⋊ Δ` over `Δ` if and only if it is
conjugate self-dual of sign `(-1)ⁿ`. -/
theorem exists_isExtension_iff (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2) (hs : s ∉ Λ) (hu : (u : Γ) = s * s) :
    (∃ σ : Γ →* GL (Fin (n + 1)) k ⋊[α] Δ, IsExtension π r σ) ↔
      IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ n) (ofGL r) :=
  ⟨fun ⟨_, hσ⟩ ↦ ⟨_, hσ.isConjSelfDualForm hα hs hu⟩,
    fun ⟨_, hB⟩ ↦ (existsUnique_isExtension hα hΛ hs hu hB).exists.imp fun _ h ↦ h.1⟩

/-- **When a semisimple representation extends to a parameter of a unitary group.** Let `r : Λ → GLₙ₊₁(k)` be a
semisimple representation of a subgroup `Λ` of index two in `Γ`, over an algebraically closed field of characteristic
different from two. Let `s` be an element outside `Λ`, and let `u = s²`. Then `r` extends to a homomorphism
`Γ → GLₙ₊₁(k) ⋊ Δ` over `Δ` if and only if every irreducible subrepresentation `U` of `r` satisfies two conditions: `U`
and its conjugate dual have the same multiplicity in `r`, and if `U` is conjugate self-dual of sign `(-1)ⁿ⁺¹`, then its
multiplicity is even. -/
theorem exists_isExtension_iff_forall [IsAlgClosed k] (h2 : (2 : k) ≠ 0) [(ofGL r).IsSemisimpleRepresentation]
    (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2) (hs : s ∉ Λ) (hu : (u : Γ) = s * s) :
    (∃ σ : Γ →* GL (Fin (n + 1)) k ⋊[α] Δ, IsExtension π r σ) ↔
      ∀ U : Subrepresentation (ofGL r), U.toRepresentation.IsIrreducible →
        finrank k ((conjDual (MulAut.conjNormal s) U.toRepresentation).IntertwiningMap (ofGL r)) =
          finrank k (U.toRepresentation.IntertwiningMap (ofGL r)) ∧
        (IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ (n + 1)) U.toRepresentation →
          Even (finrank k (U.toRepresentation.IntertwiningMap (ofGL r)))) := by
  rw [exists_isExtension_iff hα hΛ hs hu, isConjSelfDual_iff_forall h2 (conjNormal_conjNormal_apply hu)
    (conjNormal_apply_self hu) (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]), pow_succ, mul_neg_one]

end Normal

/-! ### Conjugacy and centralizers -/

/-- An element `x` of `GLₙ₊₁(k)` conjugates the extension `σ₁` of `r₁` to the extension `σ₂` of `r₂` if and only if it
conjugates `r₁` to `r₂` and carries the form of `σ₁` to the form of `σ₂`. -/
theorem IsExtension.conj_iff (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2) (hs : s ∉ Λ) (hσ₁ : IsExtension π r₁ σ₁)
    (hσ₂ : IsExtension π r₂ σ₂) {x : GL (Fin (n + 1)) k} :
    (∀ γ, inl x * σ₁ γ = σ₂ γ * inl x) ↔ (∀ h, x * r₁ h = r₂ h * x) ∧
      ∀ v w, formOfGL (σ₂ s).left (x.1 *ᵥ v) (x.1 *ᵥ w) = formOfGL (σ₁ s).left v w := by
  have key (γ : Γ) : inl x * σ₁ γ = σ₂ γ * inl x ↔ x * (σ₁ γ).left = (σ₂ γ).left * α (π γ) x := by
    rw [SemidirectProduct.ext_iff, mul_left, mul_left, mul_right, mul_right, left_inl, right_inl, map_one,
      MulAut.one_apply, hσ₁.right_apply, hσ₂.right_apply, one_mul, mul_one, and_iff_left rfl]
  have hΛ' (h : Λ) : inl x * σ₁ h = σ₂ h * inl x ↔ x * r₁ h = r₂ h * x := by
    rw [key, hσ₁.left_apply, hσ₂.left_apply, hα.apply_of_mem h.2, MulAut.one_apply]
  have hs' : inl x * σ₁ s = σ₂ s * inl x ↔
      ∀ v w, formOfGL (σ₂ s).left (x.1 *ᵥ v) (x.1 *ᵥ w) = formOfGL (σ₁ s).left v w := by
    rw [key, hα.apply_of_notMem hs, formOfGL_mulVec_mulVec_iff]
  refine ⟨fun h ↦ ⟨fun a ↦ (hΛ' a).1 (h a), hs'.1 (h s)⟩, fun h γ ↦ ?_⟩
  have : (MulAut.conj (inl x)).toMonoidHom.comp σ₁ = σ₂ := ext_of_index_eq_two hΛ hs
    (fun a ↦ mul_inv_eq_iff_eq_mul.2 ((hΛ' a).2 (h.1 a))) (mul_inv_eq_iff_eq_mul.2 (hs'.2 h.2))
  exact mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun this γ)

/-- The matrix of an isomorphism between two representations that are given by matrices. -/
private noncomputable def matrixOfEquiv (e : (ofGL r₁).Equiv (ofGL r₂)) : GL (Fin (n + 1)) k :=
  GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv)

/-- The defining property of `matrixOfEquiv`. -/
private theorem matrixOfEquiv_mulVec (e : (ofGL r₁).Equiv (ofGL r₂)) (v : Fin (n + 1) → k) :
    (matrixOfEquiv e).1 *ᵥ v = e v := by
  change (GeneralLinearGroup.toLin (matrixOfEquiv e) : (Fin (n + 1) → k) → _) v = e v
  rw [matrixOfEquiv, MulEquiv.apply_symm_apply]
  rfl

/-- The matrix of an isomorphism from `r₁` to `r₂` conjugates `r₁` to `r₂`. -/
private theorem matrixOfEquiv_mul (e : (ofGL r₁).Equiv (ofGL r₂)) (h : Λ) :
    matrixOfEquiv e * r₁ h = r₂ h * matrixOfEquiv e := by
  refine Units.ext (Matrix.ext_of_mulVec_single fun i ↦ ?_)
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, matrixOfEquiv_mulVec, matrixOfEquiv_mulVec,
    ← ofGL_apply_apply, ← ofGL_apply_apply]
  exact e.toIntertwiningMap.isIntertwining _ _ h _

/-- **Extensions of isomorphic representations are conjugate.** Let `σ₁` and `σ₂` be extensions of `r₁` and `r₂`. If
`r₁` and `r₂` are isomorphic, then `σ₁` and `σ₂` are conjugate under `GLₙ₊₁(k)`. The representations need not be
semisimple. -/
theorem IsExtension.exists_conj [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2)
    (hσ₁ : IsExtension π r₁ σ₁) (hσ₂ : IsExtension π r₂ σ₂) (e : (ofGL r₁).Equiv (ofGL r₂)) :
    ∃ x : GL (Fin (n + 1)) k, ∀ γ, inl x * σ₁ γ * (inl x)⁻¹ = σ₂ γ := by
  have := Subgroup.normal_of_index_eq_two hΛ
  obtain ⟨s, hs⟩ : ∃ s, s ∉ Λ := by
    by_contra! h
    rw [(Subgroup.eq_top_iff' Λ).2 h, Subgroup.index_top] at hΛ
    exact absurd hΛ (by decide)
  let u : Λ := ⟨s * s, Subgroup.mul_self_mem_of_index_two hΛ s⟩
  obtain ⟨g, hg⟩ := (hσ₁.isConjSelfDualForm hα hs (u := u) rfl).exists_equiv_isometry h2
    (hσ₂.isConjSelfDualForm hα hs rfl) e
  have := (hσ₁.conj_iff hα hΛ hs hσ₂ (x := matrixOfEquiv g)).2
    ⟨matrixOfEquiv_mul g, fun v w ↦ by rw [matrixOfEquiv_mulVec, matrixOfEquiv_mulVec, hg]⟩
  exact ⟨matrixOfEquiv g, fun γ ↦ mul_inv_eq_iff_eq_mul.2 (this γ)⟩

/-- Two extensions of the same homomorphism `r : Λ → GLₙ₊₁(k)` are conjugate under `GLₙ₊₁(k)`. -/
theorem IsExtension.exists_conj_of_eq [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (hα : IsUnitaryAction Λ π α)
    (hΛ : Λ.index = 2) (hσ₁ : IsExtension π r σ₁) (hσ₂ : IsExtension π r σ₂) :
    ∃ x : GL (Fin (n + 1)) k, ∀ γ, inl x * σ₁ γ * (inl x)⁻¹ = σ₂ γ :=
  hσ₁.exists_conj h2 hα hΛ hσ₂ (.refl _)

/-- The centralizer of an extension corresponds to the isometric automorphisms of its form. -/
private theorem IsExtension.finite_centralizer_iff_finite_isometries (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2)
    (hs : s ∉ Λ) (hσ : IsExtension π r σ) :
    {x : GL (Fin (n + 1)) k | ∀ γ, inl x * σ γ = σ γ * inl x}.Finite ↔
      {g : (ofGL r).Equiv (ofGL r) | ∀ v w, formOfGL (σ s).left (g v) (g w) = formOfGL (σ s).left v w}.Finite := by
  have hinj : Function.Injective (matrixOfEquiv : (ofGL r).Equiv (ofGL r) → _) := fun g g' h ↦
    Representation.Equiv.ext (funext fun v ↦ by rw [← matrixOfEquiv_mulVec, h, matrixOfEquiv_mulVec])
  rw [← Set.finite_image_iff hinj.injOn]
  refine Eq.to_iff (congrArg Set.Finite (Set.ext fun x ↦ ?_))
  rw [Set.mem_ofPred_eq, hσ.conj_iff hα hΛ hs hσ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · let g : (ofGL r).Equiv (ofGL r) := .mk (GeneralLinearGroup.toLin x).toLinearEquiv fun h ↦ LinearMap.ext fun v ↦ by
      change x.1 *ᵥ ofGL r h v = ofGL r h (x.1 *ᵥ v)
      rw [ofGL_apply_apply, ofGL_apply_apply, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, h1, Units.val_mul]
    exact ⟨g, h2, Units.ext (Matrix.ext_of_mulVec_single fun i ↦ matrixOfEquiv_mulVec g _)⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨matrixOfEquiv_mul g, fun v w ↦ by rw [matrixOfEquiv_mulVec, matrixOfEquiv_mulVec, hg]⟩

variable [Λ.Normal] {u : Λ} [IsAlgClosed k] [(ofGL r).IsSemisimpleRepresentation]

/-- **When a parameter of a unitary group is elliptic.** Let `σ : Γ → GLₙ₊₁(k) ⋊ Δ` be an extension of a semisimple
representation `r` of the subgroup `Λ` of index two, over an algebraically closed field of characteristic different from
two. The centralizer of `σ` in `GLₙ₊₁(k)` is finite if and only if every irreducible subrepresentation of `r` has
multiplicity one in `r` and is conjugate self-dual of sign `(-1)ⁿ`. -/
theorem IsExtension.finite_centralizer_iff (h2 : (2 : k) ≠ 0) (hα : IsUnitaryAction Λ π α) (hΛ : Λ.index = 2)
    (hs : s ∉ Λ) (hu : (u : Γ) = s * s) (hσ : IsExtension π r σ) :
    {x : GL (Fin (n + 1)) k | ∀ γ, inl x * σ γ = σ γ * inl x}.Finite ↔
      ∀ U : Subrepresentation (ofGL r), U.toRepresentation.IsIrreducible →
        finrank k (U.toRepresentation.IntertwiningMap (ofGL r)) = 1 ∧
          IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ n) U.toRepresentation := by
  rw [hσ.finite_centralizer_iff_finite_isometries hα hΛ hs,
    (hσ.isConjSelfDualForm hα hs hu).finite_isometries_iff h2]

/-- The criterion of `IsExtension.finite_centralizer_iff` in terms of a decomposition: the centralizer of `σ` in
`GLₙ₊₁(k)` is finite if and only if `r` is the direct sum of finitely many irreducible subrepresentations that are
pairwise nonisomorphic and all conjugate self-dual of sign `(-1)ⁿ`. -/
theorem IsExtension.finite_centralizer_iff_exists_finset (h2 : (2 : k) ≠ 0) (hα : IsUnitaryAction Λ π α)
    (hΛ : Λ.index = 2) (hs : s ∉ Λ) (hu : (u : Γ) = s * s) (hσ : IsExtension π r σ) :
    {x : GL (Fin (n + 1)) k | ∀ γ, inl x * σ γ = σ γ * inl x}.Finite ↔
      ∃ S : Finset (Subrepresentation (ofGL r)),
        (∀ U ∈ S, U.toRepresentation.IsIrreducible ∧
          IsConjSelfDual (MulAut.conjNormal s) u ((-1) ^ n) U.toRepresentation) ∧
        (∀ U ∈ S, ∀ U' ∈ S, Nonempty (U.toRepresentation.Equiv U'.toRepresentation) → U = U') ∧
          iSupIndep (fun U : S ↦ U.1.toSubmodule) ∧ ⨆ U ∈ S, U.toSubmodule = ⊤ := by
  rw [hσ.finite_centralizer_iff_finite_isometries hα hΛ hs,
    (hσ.isConjSelfDualForm hα hs hu).finite_isometries_iff_exists_finset h2]

end Extension

end Functoriality
