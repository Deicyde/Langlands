/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Order.SupIndep

/-!
# The minor of a cocharacter in a representation

Let `G` be an affine group over a commutative ring `R`, let `l` be a cocharacter of `G`, and let `V` be a representation
of `G` that is free of finite rank over `R`. Then `V` is the direct sum of the weight spaces of `l`. Let `V⁺` be the sum
of the weight spaces of positive weight, and `V⁻` the sum of the other ones, the weight `0` included. The subgroup
`P(l)` preserves `V⁺`, and the opposite subgroup `P(-l)` preserves `V⁻`.

For a point `g` of `G` write its action on `V = V⁺ ⊕ V⁻` as a block matrix. The determinant of the block `V⁺ → V⁺` is a
function on `G` over `R`, the *minor* of `l` in `V`. If one of two block matrices is block triangular, in the right
sense, then this block of the product is the product of the blocks. So the minor is multiplicative for right
translations by `P(l)` and for left translations by `P(-l)`.

In the definition the block is extended by the identity of `V⁻` to an endomorphism of `V`. This does not change the
determinant, and it avoids bases and determinants of maps on submodules.

* `positiveWeightProj l V`: the projection from `V` to `V⁺` along `V⁻`.
* `positiveWeightBlock l V g`: the block of a point `g` with values in an `R`-algebra `A`, as an endomorphism of
  `A ⊗ V`.
* `positiveWeightMinor l V`: the minor, an element of the coordinate ring of `G`. Its value at `g` is the determinant of
  the block of `g` (`ofConv_positiveWeightMinor`), so it is `1` at the identity (`counit_positiveWeightMinor`).
* `ofConv_mul_positiveWeightMinor`, `ofConv_mul_positiveWeightMinor_of_mem_opposite`: it is multiplicative for
  translations by `P(l)` from the right and by `P(-l)` from the left.
* `ofConv_pointsHom_positiveWeightMinor`: its values at the points `y(u)` for the cocharacters `y` of a torus through
  which `l` factors.
* `adjointMinor l`: the minor of `l` in the adjoint representation, with the same properties (`counit_adjointMinor`,
  `ofConv_mul_adjointMinor`, `ofConv_mul_adjointMinor_of_mem_opposite`, `ofConv_pointsHom_adjointMinor`).
-/

@[expose] public section

open TauCeti TensorProduct WithConv

namespace Functoriality

/-! ### Blocks of products -/

/-- Let `P` be idempotent. If `x` maps the kernel of `P` to itself, or if `y` maps the range of `P` to itself, then the
block `P x y P`, extended by the identity of the kernel of `P`, is the product of the blocks of `x` and `y`. -/
private theorem block_mul {E : Type*} [Ring E] {P x y : E} (hP : IsIdempotentElem P)
    (h : P * x * (1 - P) = 0 ∨ (1 - P) * y * P = 0) :
    P * (x * y) * P + (1 - P) = (P * x * P + (1 - P)) * (P * y * P + (1 - P)) := by
  have h₀ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.eq, sub_self]
  have h₁ : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.eq, sub_self]
  have h₂ : (1 - P) * (1 - P) = 1 - P := hP.one_sub.eq
  have h₃ : P * x * (1 - P) * (y * P) = 0 := by
    rcases h with h | h
    · rw [h, zero_mul]
    · rw [mul_assoc, ← mul_assoc (1 - P) y P, h, mul_zero]
  have h₄ : P * (x * y) * P = P * x * P * (P * y * P) := by
    have h₅ : P * x * P * (P * y * P) = P * x * (P * P) * (y * P) := by simp only [mul_assoc]
    rw [← sub_eq_zero, ← h₃, h₅, hP.eq]
    noncomm_ring
  rw [mul_add, add_mul, add_mul, h₂, h₄, mul_assoc (P * x) P (1 - P), h₀, mul_zero, zero_add,
    ← mul_assoc (1 - P), ← mul_assoc (1 - P), h₁, zero_mul, zero_mul, add_zero]

section Block

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R)
  (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

/-! ### The projection to the positive weights -/

/-- The weight filtration of the opposite cocharacter, in terms of the weight spaces of `l`. -/
private theorem weightFiltration_oppositeCocharacter (a : ℤ) :
    l.oppositeCocharacter.weightFiltration V a = ⨆ n ∈ Set.Iic (-a), l.cocharacterWeightSpace V n := by
  rw [BialgHom.weightFiltration_def]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_) (iSup₂_le fun n hn ↦ ?_)
  · rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter]
    exact le_iSup₂_of_le (-n) (neg_le_neg hn) le_rfl
  · refine le_iSup₂_of_le (-n) (le_neg.mpr hn) ?_
    rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter, neg_neg]

/-- A representation is the direct sum of the part `V⁺` of positive weight and of the part `V⁻` of weight at most `0`
for a cocharacter `l`. The second part is a step of the weight filtration of the opposite cocharacter. -/
theorem isCompl_weightFiltration :
    IsCompl (l.weightFiltration V 1) (l.oppositeCocharacter.weightFiltration V 0) := by
  have h : (Set.Ici 1 : Set ℤ)ᶜ = Set.Iic 0 := by
    rw [Set.compl_Ici]
    exact Set.ext fun n ↦ Int.lt_add_one_iff (b := 0)
  have h₁ := (l.isInternal_cocharacterWeightSpace V).submodule_iSupIndep.isCompl_biSup_biSup_compl
    (l.iSup_cocharacterWeightSpace_eq_top V) (Set.Ici 1)
  rw [h, ← neg_zero, ← weightFiltration_oppositeCocharacter] at h₁
  rw [BialgHom.weightFiltration_def]
  exact h₁

/-- The projection from a representation `V` to the sum `V⁺` of the weight spaces of positive weight for a cocharacter
`l`, along the sum `V⁻` of the weight spaces of weight at most `0`. -/
noncomputable def positiveWeightProj : Module.End R V :=
  (l.weightFiltration V 1).projection _ (isCompl_weightFiltration l V)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The projection to `V⁺` remains idempotent after a change of the base ring. -/
private theorem isIdempotentElem_baseChange_positiveWeightProj :
    IsIdempotentElem ((positiveWeightProj l V).baseChange A) := by
  have h : IsIdempotentElem (positiveWeightProj l V) := Submodule.isIdempotentElem_projection _
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, h.eq]

/-- The projection has values in `V⁺`. -/
private theorem baseChange_positiveWeightProj_mem (x : A ⊗[R] V) :
    (positiveWeightProj l V).baseChange A x ∈ (l.weightFiltration V 1).baseChange A := by
  induction x with
  | tmul a v => exact Submodule.tmul_mem_baseChange_of_mem a (Submodule.projection_apply_mem _ v)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The difference of a vector and its projection lies in `V⁻`. -/
private theorem sub_baseChange_positiveWeightProj_mem (x : A ⊗[R] V) :
    x - (positiveWeightProj l V).baseChange A x ∈ (l.oppositeCocharacter.weightFiltration V 0).baseChange A := by
  induction x with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub]
    refine Submodule.tmul_mem_baseChange_of_mem a ?_
    rw [positiveWeightProj,
      sub_eq_iff_eq_add'.mpr (Submodule.projection_add_projection_eq_self (isCompl_weightFiltration l V) v).symm]
    exact Submodule.projection_apply_mem _ v
  | add x y hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy

variable {V} in
/-- The projection fixes the vectors in `V⁺`, over every `R`-algebra. -/
theorem baseChange_positiveWeightProj_of_mem {x : A ⊗[R] V} (hx : x ∈ (l.weightFiltration V 1).baseChange A) :
    (positiveWeightProj l V).baseChange A x = x := by
  suffices h : (l.weightFiltration V 1).baseChange A ≤
      LinearMap.eqLocus ((positiveWeightProj l V).baseChange A) LinearMap.id from h hx
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  have h : positiveWeightProj l V v = v := Submodule.projection_apply_of_mem_left _ hv
  simp [h]

variable {V} in
/-- The projection kills the vectors in `V⁻`, over every `R`-algebra. -/
theorem baseChange_positiveWeightProj_of_mem_opposite {x : A ⊗[R] V}
    (hx : x ∈ (l.oppositeCocharacter.weightFiltration V 0).baseChange A) :
    (positiveWeightProj l V).baseChange A x = 0 := by
  suffices h : (l.oppositeCocharacter.weightFiltration V 0).baseChange A ≤
      LinearMap.ker ((positiveWeightProj l V).baseChange A) from h hx
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  have h : positiveWeightProj l V v = 0 := Submodule.projection_apply_of_mem_right _ hv
  simp [h]

/-! ### The block of positive weights -/

/-- The block `V⁺ → V⁺` of the action of a point `g` with values in an `R`-algebra `A` on `A ⊗ V`, extended by the
identity on `V⁻`. -/
noncomputable def positiveWeightBlock (g : WithConv (H →ₐ[R] A)) : Module.End A (A ⊗[R] V) :=
  (positiveWeightProj l V).baseChange A * Comodule.endOfPoint V g.ofConv * (positiveWeightProj l V).baseChange A +
    (1 - (positiveWeightProj l V).baseChange A)

/-- The block of the identity is the identity. -/
theorem positiveWeightBlock_one : positiveWeightBlock l V (1 : WithConv (H →ₐ[R] A)) = 1 := by
  have h := (isIdempotentElem_baseChange_positiveWeightProj (A := A) l V).eq
  rw [positiveWeightBlock, Comodule.endOfPoint_convOne, ← Module.End.one_eq_id, mul_one, h]
  exact add_sub_cancel ((positiveWeightProj l V).baseChange A) (1 : Module.End A (A ⊗[R] V))

/-- The block is multiplicative for products with a point of `P(l)` on the right, because `P(l)` preserves `V⁺`. -/
theorem positiveWeightBlock_mul {p : WithConv (H →ₐ[R] A)} (hp : p ∈ Cocharacter.parabolic A l)
    (g : WithConv (H →ₐ[R] A)) :
    positiveWeightBlock l V (g * p) = positiveWeightBlock l V g * positiveWeightBlock l V p := by
  rw [positiveWeightBlock, Comodule.endOfPoint_convMul]
  refine block_mul (E := Module.End A (A ⊗[R] V)) (isIdempotentElem_baseChange_positiveWeightProj l V)
    (.inr (LinearMap.ext fun x ↦ ?_))
  have h := l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V hp 1 (baseChange_positiveWeightProj_mem l V x)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply]
  rw [baseChange_positiveWeightProj_of_mem l h, sub_self]

/-- The block is multiplicative for products with a point of `P(-l)` on the left, because `P(-l)` preserves `V⁻`. -/
theorem positiveWeightBlock_mul_of_mem_opposite {p : WithConv (H →ₐ[R] A)}
    (hp : p ∈ Cocharacter.parabolic A l.oppositeCocharacter) (g : WithConv (H →ₐ[R] A)) :
    positiveWeightBlock l V (p * g) = positiveWeightBlock l V p * positiveWeightBlock l V g := by
  rw [positiveWeightBlock, Comodule.endOfPoint_convMul]
  refine block_mul (E := Module.End A (A ⊗[R] V)) (isIdempotentElem_baseChange_positiveWeightProj l V)
    (.inl (LinearMap.ext fun x ↦ ?_))
  have h := l.oppositeCocharacter.mapsTo_baseChange_weightFiltration_of_mem_parabolic V hp 0
    (sub_baseChange_positiveWeightProj_mem l V x)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply]
  exact baseChange_positiveWeightProj_of_mem_opposite l h

/-! ### The minor -/

/-- The **minor** of a cocharacter `l` in a representation `V`: the determinant of the block `V⁺ → V⁺` of the universal
point, as an element of the coordinate ring. -/
noncomputable def positiveWeightMinor : H := LinearMap.det (positiveWeightBlock l V (toConv (AlgHom.id R H)))

variable [Module.Free R V] [Module.Finite R V]

/-- The value of the minor at a point `g` is the determinant of the block of `g`. -/
theorem ofConv_positiveWeightMinor (g : WithConv (H →ₐ[R] A)) :
    g.ofConv (positiveWeightMinor l V) = LinearMap.det (positiveWeightBlock l V g) := by
  let := g.ofConv.toAlgebra
  have : IsScalarTower R H A := .of_algebraMap_eq fun r ↦ (g.ofConv.commutes r).symm
  let e := AlgebraTensorModule.cancelBaseChange R H A A V
  let P := positiveWeightProj l V
  -- under `A ⊗[H] (H ⊗ V) = A ⊗ V` the action of the universal point becomes the action of `g`
  have hP (t : A ⊗[H] (H ⊗[R] V)) : e ((P.baseChange H).baseChange A t) = P.baseChange A (e t) := by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y =>
      induction y with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul h v => simp [e]
  have hρ (t : A ⊗[H] (H ⊗[R] V)) :
      e ((Comodule.endOfPoint V (AlgHom.id R H)).baseChange A t) = Comodule.endOfPoint V g.ofConv (e t) :=
    Comodule.cancelBaseChange_baseChange_endOfPoint (AlgHom.id R H) t
  -- so the block of the universal point becomes the block of `g`
  have h : (e : _ →ₗ[A] _) ∘ₗ (positiveWeightBlock l V (toConv (AlgHom.id R H))).baseChange A ∘ₗ
      (e.symm : _ →ₗ[A] _) = positiveWeightBlock l V g := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨t, rfl⟩ := e.surjective x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, positiveWeightBlock, positiveWeightBlock, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.baseChange_add, LinearMap.baseChange_sub,
      LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_id, LinearMap.add_apply,
      LinearMap.sub_apply, map_add, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hP, ofConv_toConv, hρ, hP]
    rfl
  rw [← h, LinearMap.det_conj, LinearMap.det_baseChange, positiveWeightMinor]
  rfl

/-- The minor has the value `1` at the identity. -/
theorem counit_positiveWeightMinor : Coalgebra.counit (R := R) (positiveWeightMinor l V) = 1 := by
  have h := ofConv_positiveWeightMinor l V (1 : WithConv (H →ₐ[R] R))
  rw [positiveWeightBlock_one, map_one, AlgHom.convOne_apply] at h
  exact h

/-- The minor is multiplicative for right translations by points of `P(l)`. -/
theorem ofConv_mul_positiveWeightMinor {p : WithConv (H →ₐ[R] A)} (hp : p ∈ Cocharacter.parabolic A l)
    (g : WithConv (H →ₐ[R] A)) :
    (g * p).ofConv (positiveWeightMinor l V) =
      g.ofConv (positiveWeightMinor l V) * p.ofConv (positiveWeightMinor l V) := by
  simp only [ofConv_positiveWeightMinor, positiveWeightBlock_mul l V hp, map_mul]

/-- The minor is multiplicative for left translations by points of `P(-l)`. -/
theorem ofConv_mul_positiveWeightMinor_of_mem_opposite {p : WithConv (H →ₐ[R] A)}
    (hp : p ∈ Cocharacter.parabolic A l.oppositeCocharacter) (g : WithConv (H →ₐ[R] A)) :
    (p * g).ofConv (positiveWeightMinor l V) =
      p.ofConv (positiveWeightMinor l V) * g.ofConv (positiveWeightMinor l V) := by
  simp only [ofConv_positiveWeightMinor, positiveWeightBlock_mul_of_mem_opposite l V hp, map_mul]

end Block

/-! ### The values on a torus -/

section Torus

variable {R H X A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommRing A] [Algebra R A]
  (π : H →ₐc[R] MonoidAlgebra R X)

/-- Let `ψ` and `y` be cocharacters of a diagonalizable group `D(X)` that maps to `G`. On a vector of weight `χ` the
block of the point `y(u)` is multiplication with `u ^ ⟨χ, y⟩` if `⟨χ, ψ⟩` is positive, and the identity otherwise. -/
private theorem positiveWeightBlock_pointsHom_tmul {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V]
    (ψ y : X →* Multiplicative ℤ) (u : Aˣ) {χ : X} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom χ) :
    positiveWeightBlock (π.cocharacter ψ) V (Cocharacter.pointsHom A (π.cocharacter y) u) (1 ⊗ₜ v) =
      ((if 0 < DiagonalizableGroup.pairing χ ψ then u ^ DiagonalizableGroup.pairing χ y else 1 : Aˣ) : A) •
        ((1 : A) ⊗ₜ[R] v) := by
  have hy := (π.cocharacter y).endOfPoint_pointsHom_tmul_of_mem_cocharacterWeightSpace u (1 : A)
    (π.weightSpace_le_cocharacterWeightSpace_cocharacter V y χ hv)
  rw [positiveWeightBlock, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self]
  split_ifs with h
  · have hv' (a : A) : a ⊗ₜ[R] v ∈ ((π.cocharacter ψ).weightFiltration V 1).baseChange A := by
      refine Submodule.tmul_mem_baseChange_of_mem a ?_
      rw [π.weightFiltration_cocharacter]
      exact le_iSup₂ (f := fun χ (_ : 1 ≤ DiagonalizableGroup.pairing χ ψ) ↦
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ) χ h hv
    rw [baseChange_positiveWeightProj_of_mem _ (hv' 1), hy, baseChange_positiveWeightProj_of_mem _ (hv' _), sub_self,
      add_zero, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · have hv' : (1 : A) ⊗ₜ[R] v ∈ ((π.cocharacter ψ).oppositeCocharacter.weightFiltration V 0).baseChange A := by
      refine Submodule.tmul_mem_baseChange_of_mem 1 ?_
      rw [← BialgHom.cocharacter_inv, π.weightFiltration_cocharacter]
      refine le_iSup₂ (f := fun χ (_ : 0 ≤ DiagonalizableGroup.pairing χ ψ⁻¹) ↦
        DiagonalizableGroup.weightSpace V π.toCoalgHom χ) χ ?_ hv
      simpa using h
    rw [baseChange_positiveWeightProj_of_mem_opposite _ hv', map_zero, map_zero, zero_add, sub_zero, Units.val_one,
      one_smul]

variable [IsDomain R] [IsPrincipalIdealRing R]

open Module in
/-- **The values of the minor on a torus.** Let `ψ` and `y` be cocharacters of a diagonalizable group `D(X)` that maps
to `G`. The minor of `ψ` in `V` has at the point `y(u)` the value `u ^ m`, where `m` is the sum of the pairings of `y`
with the weights `χ` of `D(X)` in `V` that are positive on `ψ`, counted with multiplicity. -/
theorem ofConv_pointsHom_positiveWeightMinor (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]
    [Module.Free R V] [Module.Finite R V] (ψ y : X →* Multiplicative ℤ) (u : Aˣ) :
    (Cocharacter.pointsHom A (π.cocharacter y) u).ofConv (positiveWeightMinor (π.cocharacter ψ) V) =
      ((u ^ ∑ᶠ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ},
        finrank R (DiagonalizableGroup.weightSpace V π.toCoalgHom χ) * DiagonalizableGroup.pairing χ y : Aˣ) : A) := by
  classical
  -- a basis of weight vectors
  let W := DiagonalizableGroup.weightSpace V π.toCoalgHom
  have hW : DirectSum.IsInternal W := DiagonalizableGroup.isInternal_weightSpace V π.toCoalgHom
  let b := hW.collectedBasis fun χ ↦ finBasis R (W χ)
  have hb (i : Σ χ, Fin (finrank R (W χ))) : b i ∈ W i.1 := hW.collectedBasis_mem _ i
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ χ, Fin (finrank R (W χ)))
  -- in this basis the block of `y(u)` is a diagonal matrix
  have hdiag : LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
      (positiveWeightBlock (π.cocharacter ψ) V (Cocharacter.pointsHom A (π.cocharacter y) u)) =
      Matrix.diagonal fun i ↦
        ((if 0 < DiagonalizableGroup.pairing i.1 ψ then u ^ DiagonalizableGroup.pairing i.1 y else 1 : Aˣ) : A) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.baseChange_apply, positiveWeightBlock_pointsHom_tmul π ψ y u (hb j),
      ← Basis.baseChange_apply, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [ite_eq_right h, ite_eq_right h]
  rw [ofConv_positiveWeightMinor, ← LinearMap.det_toMatrix (b.baseChange A), hdiag, Matrix.det_diagonal,
    ← Units.coe_prod]
  congr 1
  -- the basis vectors of weight `χ` contribute the power with the exponent `finrank * ⟨χ, y⟩`
  let t := (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot V π.toCoalgHom).toFinset
  have hbot {χ : X} (h : finrank R (W χ) ≠ 0) : χ ∈ t := by
    rw [Set.Finite.mem_toFinset]
    exact fun h' ↦ h (by rw [show W χ = ⊥ from h', finrank_bot])
  have huniv : (Finset.univ : Finset (Σ χ, Fin (finrank R (W χ)))) = t.sigma fun _ ↦ Finset.univ := by
    ext ⟨χ, a⟩
    simp only [Finset.mem_univ, Finset.mem_sigma, and_true, true_iff]
    exact hbot (Fin.pos a).ne'
  have hsum : ∑ᶠ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ},
      (finrank R (W χ) : ℤ) * DiagonalizableGroup.pairing χ y =
        ∑ χ ∈ t with 0 < DiagonalizableGroup.pairing χ ψ,
          (finrank R (W χ) : ℤ) * DiagonalizableGroup.pairing χ y := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun χ ↦ ?_)
    simp only [Set.mem_inter_iff, Finset.coe_filter, Function.mem_support]
    exact and_congr_left fun h ↦
      ⟨fun h' ↦ ⟨hbot fun h₀ ↦ h (by rw [h₀, Nat.cast_zero, zero_mul]), h'⟩, fun h' ↦ h'.2⟩
  have hpow (s : Finset X) (e : X → ℤ) : u ^ ∑ χ ∈ s, e χ = ∏ χ ∈ s, u ^ e χ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  refine Eq.trans ?_ (congrArg (u ^ ·) hsum).symm
  rw [hpow, huniv, Finset.prod_sigma, Finset.prod_filter]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  split_ifs
  · refine (Finset.prod_const (u ^ DiagonalizableGroup.pairing χ y)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, mul_comm, zpow_mul, zpow_natCast]
  · exact Finset.prod_eq_one fun _ _ ↦ rfl

end Torus

/-! ### The adjoint representation -/

section Adjoint

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The **minor** of a cocharacter `l` of a group in its adjoint representation: the determinant of the block of `Ad g`
on the sum of the weight spaces of the Lie algebra of positive weight. -/
noncomputable def adjointMinor (l : H →ₐc[R] LaurentPolynomial R) : H :=
  letI := Derivation.adjointComodule (R := R) (H := H)
  positiveWeightMinor l (Module.Dual R (Bialgebra.CotangentSpace R H))

/-- The adjoint minor has the value `1` at the identity. -/
theorem counit_adjointMinor [Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R H))]
    (l : H →ₐc[R] LaurentPolynomial R) : Coalgebra.counit (R := R) (adjointMinor l) = 1 :=
  letI := Derivation.adjointComodule (R := R) (H := H)
  counit_positiveWeightMinor l _

/-- The adjoint minor is multiplicative for right translations by points of `P(l)`. -/
theorem ofConv_mul_adjointMinor [Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R H))] {A : Type*}
    [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] A)}
    (hp : p ∈ Cocharacter.parabolic A l) (g : WithConv (H →ₐ[R] A)) :
    (g * p).ofConv (adjointMinor l) = g.ofConv (adjointMinor l) * p.ofConv (adjointMinor l) :=
  letI := Derivation.adjointComodule (R := R) (H := H)
  ofConv_mul_positiveWeightMinor l _ hp g

/-- The adjoint minor is multiplicative for left translations by points of `P(-l)`. -/
theorem ofConv_mul_adjointMinor_of_mem_opposite [Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R H))]
    {A : Type*} [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R) {p : WithConv (H →ₐ[R] A)}
    (hp : p ∈ Cocharacter.parabolic A l.oppositeCocharacter) (g : WithConv (H →ₐ[R] A)) :
    (p * g).ofConv (adjointMinor l) = p.ofConv (adjointMinor l) * g.ofConv (adjointMinor l) :=
  letI := Derivation.adjointComodule (R := R) (H := H)
  ofConv_mul_positiveWeightMinor_of_mem_opposite l _ hp g

/-- **The values of the adjoint minor on a torus.** Let `ψ` and `y` be cocharacters of a diagonalizable group that maps
to `G`. The adjoint minor of `ψ` has at the point `y(u)` the value `u ^ m`, where `m` is the sum of the pairings of `y`
with the nontrivial weights on the Lie algebra that are positive on `ψ`, counted with the ranks of the weight spaces. -/
theorem ofConv_pointsHom_adjointMinor [IsDomain R] [IsPrincipalIdealRing R] {X : Type*} [CommGroup X]
    (π : H →ₐc[R] MonoidAlgebra R X) (ψ y : X →* Multiplicative ℤ) {A : Type*} [CommRing A] [Algebra R A] (u : Aˣ) :
    (Cocharacter.pointsHom A (π.cocharacter y) u).ofConv (adjointMinor (π.cocharacter ψ)) =
      ((u ^ ∑ᶠ χ ∈ {χ ∈ Derivation.nontrivialAdjointWeights π | 0 < DiagonalizableGroup.pairing χ ψ},
        Module.finrank R (Derivation.adjointWeightSpace π χ) * DiagonalizableGroup.pairing χ y : Aˣ) : A) := by
  let _ := Derivation.adjointComodule (R := R) (H := H)
  have hW (χ : X) : Module.finrank R (Derivation.adjointWeightSpace π χ) = Module.finrank R
      (DiagonalizableGroup.weightSpace (Module.Dual R (Bialgebra.CotangentSpace R H)) π.toCoalgHom χ) := by
    rw [Derivation.adjointWeightSpace_eq_weightSpace]
  simp only [hW]
  refine (ofConv_pointsHom_positiveWeightMinor π _ ψ y u).trans (congrArg (fun m : ℤ ↦ ((u ^ m : Aˣ) : A)) ?_)
  -- the trivial character and the characters that are no weights do not contribute
  refine finsum_mem_inter_support_eq' _ _ _ fun χ hχ ↦ ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  refine Derivation.mem_nontrivialAdjointWeights.mpr ⟨fun h₁ ↦ ?_, fun h₀ ↦ hχ ?_⟩
  · rw [h₁, Set.mem_ofPred_eq] at h
    simp at h
  · rw [Derivation.adjointWeightSpace_eq_weightSpace] at h₀
    dsimp only
    rw [h₀, finrank_bot, Nat.cast_zero, zero_mul]

end Adjoint

end Functoriality
