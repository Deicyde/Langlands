/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.Heisenberg
public import Functoriality.WeilRepresentation.HermitianForm
public import Functoriality.WeilRepresentation.TestFunction
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Topology.Algebra.AddChar

/-!
# The Schrödinger model of the Heisenberg group of a skew-Hermitian space

Let `K` be a commutative topological ring, `L` a quadratic étale algebra over `K`, and `ψ` a locally constant additive
character of `K` with values in the unit circle. The Heisenberg group `UnitaryHeisenberg ι L` acts on the space
`TestFunction (ι → L)` of locally constant functions on `L^ι` with compact support by

`ρ(x, y, z) Φ(u) = ψ(z - x* y + Tr(y* (u + x))) Φ(u + x)`.

The element `z - x* y` of `L` is fixed by the conjugation, by the equation `z - bar z = x* y - y* x` of the Heisenberg
group, so it belongs to `K`. The argument of `ψ` is `UnitaryHeisenberg.phase K h u`, an element of `K`; its image in `L`
is `z + y* (u + x) + u* y` (`UnitaryHeisenberg.algebraMap_phase`).

This file proves that the formula defines a representation (`schroedinger`) and that this representation is smooth
(`isSmooth_schroedinger`).

The two cases of interest are a nonarchimedean local field `K` and the ring of adeles of a global function field. In
both cases every continuous character `ψ` is locally constant (`isLocallyConstant_addChar`).
-/

@[expose] public section

open LocallyConstant Matrix

namespace Functoriality

variable {K ι L : Type*} [CommRing K] [Nontrivial K] [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L]
  [Fintype ι] [DecidableEq ι]

namespace UnitaryHeisenberg

/-! ### The argument of the character -/

variable (K) in
/-- The element `z - x* y + Tr(y* (u + x))` of `K`, for an element `(x, y, z)` of the Heisenberg group and `u ∈ L^ι`.
The character `ψ` is applied to it in the Schrödinger model. -/
noncomputable def phase (h : UnitaryHeisenberg ι L) (u : ι → L) : K :=
  IsQuadraticEtale.toBase K L (h.scalar - star (h.vec ∘ Sum.inl) ⬝ᵥ (h.vec ∘ Sum.inr)) +
    tracePairing K L ι (h.vec ∘ Sum.inr) (u + h.vec ∘ Sum.inl)

variable (K) in
/-- The image of the phase in `L`. -/
theorem algebraMap_phase (h : UnitaryHeisenberg ι L) (u : ι → L) :
    algebraMap K L (h.phase K u) = h.scalar + star (h.vec ∘ Sum.inr) ⬝ᵥ (u + h.vec ∘ Sum.inl) +
      star u ⬝ᵥ (h.vec ∘ Sum.inr) := by
  have h1 : star (h.scalar - star (h.vec ∘ Sum.inl) ⬝ᵥ (h.vec ∘ Sum.inr)) =
      h.scalar - star (h.vec ∘ Sum.inl) ⬝ᵥ (h.vec ∘ Sum.inr) := by
    have h2 := h.scalar_sub_star
    rw [skewPairing_eq] at h2
    rw [star_sub, ← star_dotProduct]
    linear_combination -h2
  rw [phase, map_add, IsQuadraticEtale.algebraMap_toBase K h1, algebraMap_tracePairing, star_add, add_dotProduct]
  ring

variable (K) in
/-- The phase of the identity vanishes. -/
theorem phase_one (u : ι → L) : (1 : UnitaryHeisenberg ι L).phase K u = 0 := by
  apply IsQuadraticEtale.algebraMap_injective K L
  rw [algebraMap_phase, map_zero, vec_one, scalar_one]
  simp [Pi.zero_comp]

variable (K) in
/-- The cocycle property of the phase. -/
theorem phase_mul (h h' : UnitaryHeisenberg ι L) (u : ι → L) :
    (h * h').phase K u = h.phase K u + h'.phase K (u + h.vec ∘ Sum.inl) := by
  apply IsQuadraticEtale.algebraMap_injective K L
  rw [map_add, algebraMap_phase, algebraMap_phase, algebraMap_phase, vec_mul, scalar_mul, skewPairing_eq,
    show (h.vec + h'.vec) ∘ Sum.inl = h.vec ∘ Sum.inl + h'.vec ∘ Sum.inl from rfl,
    show (h.vec + h'.vec) ∘ Sum.inr = h.vec ∘ Sum.inr + h'.vec ∘ Sum.inr from rfl]
  simp only [star_add, add_dotProduct, dotProduct_add]
  ring

variable [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace L] [IsModuleTopology K L]

/-- The phase is a continuous function of the point of the model. -/
theorem continuous_phase (h : UnitaryHeisenberg ι L) : Continuous (h.phase K) := by
  have := IsQuadraticEtale.isTopologicalRing K L
  exact continuous_const.add ((IsModuleTopology.continuous_of_linearMap (tracePairing K L ι (h.vec ∘ Sum.inr))).comp
    (continuous_id.add continuous_const))

/-- The phase is a continuous function on the product of the Heisenberg group and the model. -/
theorem continuous_phase_uncurry :
    Continuous fun p : UnitaryHeisenberg ι L × (ι → L) ↦ p.1.phase K p.2 := by
  have := IsQuadraticEtale.isTopologicalRing K L
  have := IsQuadraticEtale.continuousStar K L
  have hx : Continuous fun p : UnitaryHeisenberg ι L × (ι → L) ↦ p.1.vec ∘ Sum.inl :=
    (Pi.continuous_precomp _).comp (continuous_vec.comp continuous_fst)
  have hy : Continuous fun p : UnitaryHeisenberg ι L × (ι → L) ↦ p.1.vec ∘ Sum.inr :=
    (Pi.continuous_precomp _).comp (continuous_vec.comp continuous_fst)
  refine ((IsQuadraticEtale.continuous_toBase K L).comp ((continuous_scalar.comp continuous_fst).sub
    ((continuous_star.comp hx).dotProduct hy))).add ?_
  exact (IsModuleTopology.continuous_of_linearMap (Algebra.trace K L)).comp
    ((continuous_star.comp hy).dotProduct (continuous_snd.add hx))

end UnitaryHeisenberg

/-! ### The representation -/

/-- A continuous additive character of a nonarchimedean group with values in the unit circle is locally constant. This
applies to nonarchimedean local fields. -/
theorem isLocallyConstant_addChar {G : Type*} [AddGroup G] [TopologicalSpace G] [NonarchimedeanAddGroup G]
    {ψ : AddChar G Circle} (hψ : Continuous ψ) : IsLocallyConstant ψ :=
  AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero (AddChar.setOf_eq_one_mem_nhds_zero hψ)

variable [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace L] [IsModuleTopology K L]

open UnitaryHeisenberg in
variable (ι L) in
/-- The **Schrödinger model** of the Heisenberg group of `L^ι ⊕ L^ι` for an additive character `ψ` of `K`: the
representation on the test functions on `L^ι` that is given by
`ρ(x, y, z) Φ(u) = ψ(z - x* y + Tr(y* (u + x))) Φ(u + x)`. -/
noncomputable def schroedinger (ψ : AddChar K Circle) (hψ : IsLocallyConstant ψ) :
    Representation ℂ (UnitaryHeisenberg ι L) (TestFunction (ι → L)) where
  toFun h := TestFunction.weightedComp (fun u ↦ (ψ (h.phase K u) : ℂ))
    ((hψ.comp _).comp_continuous (continuous_phase h))
    (have := IsQuadraticEtale.isTopologicalRing K L; Homeomorph.addRight (h.vec ∘ Sum.inl))
  map_one' := LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by
    simp [phase_one, Pi.zero_comp]
  map_mul' h h' := LinearMap.ext fun Φ ↦ compactlySupported.ext fun u ↦ by
    simp [phase_mul, AddChar.map_add_eq_mul, mul_assoc, add_assoc, Pi.add_comp]

/-- The formula for the Schrödinger model. -/
theorem schroedinger_apply (ψ : AddChar K Circle) (hψ : IsLocallyConstant ψ) (h : UnitaryHeisenberg ι L)
    (Φ : TestFunction (ι → L)) (u : ι → L) :
    (schroedinger ι L ψ hψ h Φ).1 u = ψ (h.phase K u) * Φ.1 (u + h.vec ∘ Sum.inl) := rfl

/-- The Schrödinger model is a smooth representation: every test function is fixed by an open subgroup of the Heisenberg
group. -/
instance isSmooth_schroedinger (ψ : AddChar K Circle) (hψ : IsLocallyConstant ψ) :
    (schroedinger ι L ψ hψ).IsSmooth where
  isOpen_stabilizer Φ := by
    have := IsQuadraticEtale.isTopologicalRing K L
    have := IsQuadraticEtale.continuousStar K L
    have hx : Continuous fun p : UnitaryHeisenberg ι L × (ι → L) ↦ p.1.vec ∘ Sum.inl :=
      (Pi.continuous_precomp _).comp (UnitaryHeisenberg.continuous_vec.comp continuous_fst)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [Φ.eventually_forall_mul_apply_eq (Y := UnitaryHeisenberg ι L) (y₀ := 1)
      (m := fun p ↦ (ψ (p.1.phase K p.2) : ℂ)) (e := fun p ↦ p.2 + p.1.vec ∘ Sum.inl)
      (e' := fun p ↦ p.2 - p.1.vec ∘ Sum.inl)
      ((hψ.comp _).comp_continuous UnitaryHeisenberg.continuous_phase_uncurry)
      (continuous_snd.add hx) (continuous_snd.sub hx) (fun _ _ ↦ add_sub_cancel_right _ _)
      (fun u ↦ by simp [UnitaryHeisenberg.phase_one]) (fun u ↦ by simp [Pi.zero_comp])
      (fun u ↦ by simp [Pi.zero_comp])] with h hh
    exact compactlySupported.ext hh

end Functoriality
