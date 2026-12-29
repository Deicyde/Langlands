/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.WeilRepresentation.Operators
public import Functoriality.WeilRepresentation.Schroedinger
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import Functoriality.WeilRepresentation.LocalTopology
import Functoriality.WeilRepresentation.Presentation
import Functoriality.WeilRepresentation.Relations

/-!
# The Weil representation of the quasi-split unitary group

Let `K` be a nonarchimedean local field and `L` a quadratic étale algebra over `K`: a separable quadratic extension, or
`K × K`. Let `W` be a pair of characters as in `WeilDatum K L`, that is, a nontrivial continuous additive character `ψ`
of `K` and a continuous unitary character `Υ` of `Lˣ` whose restriction to `Kˣ` is the quadratic character `η` of `L/K`.
The **Weil representation** `W.weilRep` of the quasi-split unitary group `evenUnitaryGroup ι L` in `2k` variables is a
representation on the space `TestFunction (ι → L)` of locally constant functions on `L^k` with compact support. It is
the unique one with the formulas

* `ω(m(a)) Φ(u) = Υ(det a) |det a|_L^{-1/2} Φ(a⁻¹ u)` for `a ∈ GL_k(L)`,
* `ω(n(B)) Φ(u) = ψ(-u* B u) Φ(u)` for a Hermitian matrix `B`,
* `ω(w₀) Φ(u) = c^k ∫ Φ(v) ψ(Tr(u* v)) dv` for the self-dual measure and the constant `c` of `ψ` and `L`

(`WeilDatum.existsUnique_representation`). No covering group is needed, and the characteristic and the residue
characteristic of `K` are arbitrary.

## Main results

* `WeilDatum.isSmooth_weilRep`: the representation is smooth.
* `WeilDatum.integral_star_weilRep_mul` and `WeilDatum.integral_norm_sq_weilRep`: it preserves the inner product and the
  norm of `L²(L^k)`.
* `WeilDatum.weilRep_mul_schroedinger`: it satisfies `ω(g) ρ(h) = ρ(g h) ω(g)` for the Schrödinger model `ρ` of the
  Heisenberg group. So the semidirect product of the Heisenberg group with the unitary group acts on the test functions
  (`WeilDatum.heisenbergWeilRep`), and this representation is smooth, too.
* `WeilDatum.weilRep_levi_mul_unip_apply_zero`: the value at zero is invariant under `m(a) n(B)` if `det a = 1`, in
  particular if `a^{-*}` is upper unitriangular.

## Outline of the construction

These are the steps, with the names of the files in `Functoriality.WeilRepresentation`.

1. *The algebra `L`.* `QuadraticEtale` treats separable quadratic extensions and `K × K` together, with the
   conjugation `star`. `LocalTopology` is about the topology of `L`, `NormAbs` about the absolute value on `L` and
   changes of variables in integrals, and `NormCharacter` about the quadratic character `η`. In `HermitianForm`, a
   Hermitian matrix `T` gives the quadratic form `v ↦ v* T v` over `K`.
2. *The groups.* `UnitaryGroup` defines the unitary group and its elements `m(a)`, `n(B)`, `w₀`, and contains the
   relations between them. `Presentation` proves that every choice of elements of a group which satisfy the same
   relations comes from exactly one homomorphism. This uses `Transversal`: finitely many elements of the unitary group
   can be moved by one translation into the set of elements whose upper right block is invertible. `Heisenberg`
   defines the Heisenberg group and the action of the unitary group on it.
3. *The operators.* `TestFunction` is about operators of the form `Φ ↦ (u ↦ m u * Φ (e u))`. `Schroedinger` defines
   the representation `ρ` of the Heisenberg group, and `Operators` the operators `M(a)`, `N(B)` and `𝒲` by which
   `m(a)`, `n(B)` and `w₀` act.
4. *The Gauss sums.* The constant `c` is the Weil index of the norm form of `L`. By `WeilIndex`, `NormForm` and
   `GaussSum`, the Weil index of the quadratic form `v ↦ -v* T v` is `c^{-j} η(det T)` for an invertible Hermitian
   matrix `T` of size `j`. `GaussIntegral` deduces the Fourier transform of the function `v ↦ ψ(-v* T v)`.
5. *The relations.* `Relations` proves that the operators satisfy the relations of the unitary group. This gives the
   representation. The Gauss sums are used for the relation `𝒲 N(T) 𝒲 = N(-T⁻¹) M(T) 𝒲 N(-T⁻¹)`, and the condition on
   the restriction of `Υ` for this relation and for `𝒲 M(a) = M(a^{-*}) 𝒲`. The other properties of the representation
   hold for the generators and are stable under products and inverses. Only the smoothness is different: near the
   identity, an element of the unitary group is `n(p) m(a) w₀ n(q) w₀⁻¹` with `p` and `q` near zero and `a` near the
   identity, and every test function is fixed by the operators of such elements.
6. *Unramified places.* `IntegerRing` is about the ring of integers `𝒪_L` of `L`. `IntegralPoints` defines the open
   subgroup of the integral points of the unitary group, and the predicate `WeilDatum.IsUnramified`: the algebra `L`
   is unramified over `K`, the conductor of `ψ` is the ring of integers of `K`, and `Υ` is trivial on the units of
   `𝒪_L`. In this case the characteristic function of `𝒪_L^k` is fixed by the integral points of both groups.
   `Unramified` proves this for the Heisenberg group and for `w₀`, and `IntegralPoints` for the unitary group.
7. *The characters.* `Characters` proves that there is a nontrivial `ψ`, and for every `ψ` a character `Υ` of finite
   order as above.

## References

* Jihao Liu, preprint 2612.0205, Theorem 7.2 (pages 219–224).
-/

@[expose] public section

open Filter Functoriality.EvenUnitary LocallyConstant Matrix MeasureTheory TauCeti Topology

namespace Functoriality.WeilDatum

variable {K : Type} {L ι : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing L] [StarRing L] [Algebra K L] [IsQuadraticEtale K L] [TopologicalSpace L] [IsModuleTopology K L]
  [Fintype ι] (W : WeilDatum K L)

section Representation

variable [DecidableEq ι]

/-! ### Existence and uniqueness -/

/-- The operators `N(B)` as units. -/
private noncomputable def unipUnit (B : selfAdjoint (Matrix ι ι L)) : (Module.End ℂ (TestFunction (ι → L)))ˣ where
  val := W.unipOp B
  inv := W.unipOp (-B)
  val_inv := by rw [← unipOp_add, add_neg_cancel, unipOp_zero]
  inv_val := by rw [← unipOp_add, neg_add_cancel, unipOp_zero]

/-- The Weil operators satisfy the relations of the unitary group. -/
private theorem relations : Relations (W.leviOp (ι := ι)).toHomUnits W.unipUnit W.isUnit_weylOp.unit where
  unip_add B B' := Units.ext (W.unipOp_add B B')
  levi_mul_unip a B := Units.ext (W.leviOp_mul_unipOp a B)
  weyl_mul_levi a := Units.ext (W.weylOp_mul_leviOp a)
  weyl_mul_unip_mul_weyl T hT := Units.ext (W.weylOp_mul_unipOp_mul_weylOp T hT)

/-- **Existence and uniqueness of the Weil representation.** There is exactly one representation of the unitary group on
the test functions on `L^ι` in which `m(a)`, `n(B)` and `w₀` act by the operators `M(a)`, `N(B)` and `𝒲`. -/
theorem existsUnique_representation :
    ∃! ω : Representation ℂ (evenUnitaryGroup ι L) (TestFunction (ι → L)),
      (∀ a, ω (levi a) = W.leviOp a) ∧ (∀ B, ω (unip B) = W.unipOp B) ∧ ω weyl = W.weylOp := by
  have : Infinite Kˣ := Infinite.of_surjective _ (normalizedValuation_surjective (K := K))
  have : Infinite K := Infinite.of_injective _ Units.val_injective
  obtain ⟨ω, ⟨h1, h2, h3⟩, hω⟩ := (W.relations (ι := ι)).existsUnique_monoidHom K
  refine ⟨(Units.coeHom _).comp ω, ⟨fun a ↦ ?_, fun B ↦ ?_, ?_⟩, fun ω' ⟨h1', h2', h3'⟩ ↦ ?_⟩
  · exact congrArg Units.val (h1 a)
  · exact congrArg Units.val (h2 B)
  · exact congrArg Units.val h3
  · rw [← hω ω'.toHomUnits ⟨fun a ↦ Units.ext (h1' a), fun B ↦ Units.ext (h2' B), Units.ext h3'⟩]
    rfl

/-- The **Weil representation** of the quasi-split unitary group in `2k` variables on the space of test functions on
`L^k`, for the characters `ψ` and `Υ`. It is the unique representation with the formulas `weilRep_levi_apply`,
`weilRep_unip_apply` and `weilRep_weyl_apply`, see `eq_weilRep`. -/
noncomputable def weilRep : Representation ℂ (evenUnitaryGroup ι L) (TestFunction (ι → L)) :=
  W.existsUnique_representation.choose

/-- The element `m(a)` acts by the operator `M(a)`. -/
theorem weilRep_levi (a : GL ι L) : W.weilRep (levi a) = W.leviOp a :=
  W.existsUnique_representation.choose_spec.1.1 a

/-- The element `n(B)` acts by the operator `N(B)`. -/
theorem weilRep_unip (B : selfAdjoint (Matrix ι ι L)) : W.weilRep (unip B) = W.unipOp B :=
  W.existsUnique_representation.choose_spec.1.2.1 B

/-- The element `w₀` acts by the operator `𝒲`. -/
theorem weilRep_weyl : W.weilRep (weyl : evenUnitaryGroup ι L) = W.weylOp :=
  W.existsUnique_representation.choose_spec.1.2.2

/-- The three formulas determine the Weil representation. -/
theorem eq_weilRep {ω : Representation ℂ (evenUnitaryGroup ι L) (TestFunction (ι → L))}
    (h₁ : ∀ a, ω (levi a) = W.leviOp a) (h₂ : ∀ B, ω (unip B) = W.unipOp B) (h₃ : ω weyl = W.weylOp) :
    ω = W.weilRep :=
  W.existsUnique_representation.choose_spec.2 ω ⟨h₁, h₂, h₃⟩

/-! ### The formulas -/

/-- The formula `ω(m(a)) Φ(u) = Υ(det a) |det a|_L^{-1/2} Φ(a⁻¹ u)`. -/
theorem weilRep_levi_apply (a : GL ι L) (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.weilRep (levi a) Φ).1 u = W.Υ (GeneralLinearGroup.det a) *
      ((√(normAbs K (a : Matrix ι ι L).det))⁻¹ : ℝ) * Φ.1 (((a⁻¹ : GL ι L) : Matrix ι ι L) *ᵥ u) := by
  rw [weilRep_levi, leviOp_apply]

/-- The formula `ω(n(B)) Φ(u) = ψ(-u* B u) Φ(u)`. -/
theorem weilRep_unip_apply (B : selfAdjoint (Matrix ι ι L)) (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.weilRep (unip B) Φ).1 u = W.ψ (-hermitianForm K (B : Matrix ι ι L) u) * Φ.1 u := by
  rw [weilRep_unip, unipOp_apply]

/-- The formula `ω(w₀) Φ(u) = c^k ∫ ψ(Tr(u* v)) Φ(v) dv`, for the measure that is self-dual for `ψ(Tr(u* v))`. -/
theorem weilRep_weyl_apply [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (ι → L)] [BorelSpace (ι → L)]
    (Φ : TestFunction (ι → L)) (u : ι → L) :
    (W.weilRep (weyl : evenUnitaryGroup ι L) Φ).1 u = weilConstant L W.ψ ^ Fintype.card ι *
      ∫ v, (W.ψ (tracePairing K L ι u v) : ℂ) * Φ.1 v ∂W.ψ.pairingSelfDualMeasure (tracePairing K L ι) := by
  rw [weilRep_weyl, ← fourierOp_apply]
  rfl

/-- **Evaluation at zero.** The functional `Φ ↦ Φ 0` is invariant under the elements `m(a) n(B)` with `det a = 1`. -/
theorem weilRep_levi_mul_unip_apply_zero {a : GL ι L} (ha : (a : Matrix ι ι L).det = 1)
    (B : selfAdjoint (Matrix ι ι L)) (Φ : TestFunction (ι → L)) :
    (W.weilRep (levi a * unip B) Φ).1 0 = Φ.1 0 := by
  have h : GeneralLinearGroup.det a = 1 := Units.ext ha
  rw [map_mul, mul_apply_eq_comp, weilRep_levi_apply, weilRep_unip_apply, h, ha]
  simp

/-! ### Properties -/

/-- **The Weil representation is unitary**: it preserves the inner product of `L²(L^ι)`, for every additive Haar measure
on `L^ι`. -/
theorem integral_star_weilRep_mul [MeasurableSpace (ι → L)] [BorelSpace (ι → L)] (μ : Measure (ι → L))
    [μ.IsAddHaarMeasure] (g : evenUnitaryGroup ι L) (Φ Φ' : TestFunction (ι → L)) :
    ∫ u, star ((W.weilRep g Φ).1 u) * (W.weilRep g Φ').1 u ∂μ = ∫ u, star (Φ.1 u) * Φ'.1 u ∂μ := by
  revert Φ Φ'
  induction g using EvenUnitary.induction_on (ι := ι) (L := L) K with
  | levi a =>
    intro Φ Φ'
    rw [weilRep_levi]
    exact W.integral_star_leviOp_mul μ Φ Φ' a
  | unip B =>
    intro Φ Φ'
    rw [weilRep_unip]
    exact W.integral_star_unipOp_mul μ Φ Φ' B
  | weyl =>
    intro Φ Φ'
    rw [weilRep_weyl]
    exact W.integral_star_weylOp_mul μ Φ Φ'
  | mul g h hg hh =>
    intro Φ Φ'
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hg, hh]
  | inv g hg =>
    intro Φ Φ'
    rw [← hg, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- The Weil representation preserves the norm of `L²(L^ι)`. -/
theorem integral_norm_sq_weilRep [MeasurableSpace (ι → L)] [BorelSpace (ι → L)] (μ : Measure (ι → L))
    [μ.IsAddHaarMeasure] (g : evenUnitaryGroup ι L) (Φ : TestFunction (ι → L)) :
    ∫ u, ‖(W.weilRep g Φ).1 u‖ ^ 2 ∂μ = ∫ u, ‖Φ.1 u‖ ^ 2 ∂μ := by
  have h := W.integral_star_weilRep_mul μ g Φ Φ
  simp only [RCLike.star_def, RCLike.conj_mul] at h
  exact_mod_cast h

/-- **The Weil representation implements the action on the Heisenberg group**: `ω(g) ρ(h) = ρ(g h) ω(g)`, where `ρ` is
the Schrödinger model for `ψ`. -/
theorem weilRep_mul_schroedinger (g : evenUnitaryGroup ι L) (h : UnitaryHeisenberg ι L) :
    W.weilRep g * schroedinger ι L W.ψ W.isLocallyConstant_ψ h =
      schroedinger ι L W.ψ W.isLocallyConstant_ψ (g • h) * W.weilRep g := by
  revert h
  induction g using EvenUnitary.induction_on (ι := ι) (L := L) K with
  | levi a => exact fun h ↦ by rw [weilRep_levi, leviOp_mul_schroedinger]
  | unip B => exact fun h ↦ by rw [weilRep_unip, unipOp_mul_schroedinger]
  | weyl => exact fun h ↦ by rw [weilRep_weyl, weylOp_mul_schroedinger]
  | mul g g' hg hg' => exact fun h ↦ by rw [map_mul, mul_assoc, hg', ← mul_assoc, hg, mul_assoc, mul_smul]
  | inv g hg =>
    intro h
    have h1 := hg (g⁻¹ • h)
    rw [smul_inv_smul] at h1
    calc W.weilRep g⁻¹ * schroedinger ι L W.ψ W.isLocallyConstant_ψ h
        = W.weilRep g⁻¹ * (schroedinger ι L W.ψ W.isLocallyConstant_ψ h * W.weilRep g) * W.weilRep g⁻¹ := by
          rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = schroedinger ι L W.ψ W.isLocallyConstant_ψ (g⁻¹ • h) * W.weilRep g⁻¹ := by
          rw [← h1, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **The Weil representation is smooth**: every test function is fixed by an open subgroup of the unitary group. -/
instance isSmooth_weilRep : (W.weilRep (ι := ι)).IsSmooth where
  isOpen_stabilizer Φ := by
    have := IsQuadraticEtale.isTopologicalRing K L
    have := IsQuadraticEtale.isOpenUnits K L
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    -- the blocks of `g` are continuous functions of `g`
    have hg : Continuous (toMatrix : evenUnitaryGroup ι L → _) := Units.continuous_val.comp continuous_subtypeVal
    have hblock (p q : ι → ι ⊕ ι) : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).submatrix p q) (𝓝 1)
        (𝓝 ((fromBlocks 1 0 0 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) L).submatrix p q)) := by
      rw [fromBlocks_one, ← toMatrix_one]
      exact (hg.matrix_submatrix p q).tendsto 1
    have h11 : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).toBlocks₁₁) (𝓝 1) (𝓝 1) :=
      hblock Sum.inl Sum.inl
    have h12 : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).toBlocks₁₂) (𝓝 1) (𝓝 0) :=
      hblock Sum.inl Sum.inr
    have h21 : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).toBlocks₂₁) (𝓝 1) (𝓝 0) :=
      hblock Sum.inr Sum.inl
    have hinv : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).toBlocks₁₁⁻¹) (𝓝 1) (𝓝 1) := by
      have h := (IsOpenUnits.continuousAt_ringInverse (1 : GL ι L)).tendsto
      rw [Units.val_one, Ring.inverse_one] at h
      exact (h.comp h11).congr fun g ↦ (nonsing_inv_eq_ringInverse _).symm
    -- operators `M(a)` with `a` near `1` and operators `N(B)` with `B` near `0` fix a given test function
    have ha : ∀ᶠ m in 𝓝 (1 : Matrix ι ι L), ∃ a : GL ι L, (a : Matrix ι ι L) = m ∧ W.leviOp a Φ = Φ := by
      rw [← Units.val_one, ← (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix ι ι L)).map_nhds_eq, eventually_map]
      filter_upwards [W.eventually_leviOp_apply_eq Φ] with a h using ⟨a, rfl, h⟩
    have hB (Φ : TestFunction (ι → L)) : ∀ᶠ m in 𝓝 (0 : Matrix ι ι L), ∀ B : selfAdjoint (Matrix ι ι L),
        (B : Matrix ι ι L) = m → W.unipOp B Φ = Φ := by
      have h := W.eventually_unipOp_apply_eq Φ
      rwa [nhds_subtype_eq_comap, eventually_comap] at h
    -- now use the factorization of the elements whose upper left block is invertible
    have hp : Tendsto (fun g : evenUnitaryGroup ι L ↦ (toMatrix g).toBlocks₂₁ * (toMatrix g).toBlocks₁₁⁻¹) (𝓝 1)
        (𝓝 0) := by simpa using h21.mul hinv
    have hq : Tendsto (fun g : evenUnitaryGroup ι L ↦ -((toMatrix g).toBlocks₁₁⁻¹ * (toMatrix g).toBlocks₁₂)) (𝓝 1)
        (𝓝 0) := by simpa using (hinv.mul h12).neg
    filter_upwards [h11.eventually ha, hp.eventually (hB Φ), hq.eventually (hB (W.weilRep weyl⁻¹ Φ))]
      with g ⟨a, hag, haΦ⟩ hpΦ hqΦ
    obtain ⟨p, q, hp, hq, h⟩ := exists_eq_unip_mul_levi_mul g a hag
    have h1 : W.weilRep (weyl * unip q * weyl⁻¹) Φ = Φ := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, weilRep_unip, hqΦ q (by rw [hq, hag]),
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    change W.weilRep g Φ = Φ
    rw [h, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, weilRep_levi, haΦ, weilRep_unip,
      hpΦ p (by rw [hp, hag])]

/-! ### The action of the Heisenberg group and the unitary group -/

open scoped SemidirectProduct

/-- The representation `(h, g) ↦ ρ(h) ω(g)` of the semidirect product of the Heisenberg group with the unitary group on
the test functions on `L^ι`, for the Schrödinger model `ρ` and the Weil representation `ω`. -/
noncomputable def heisenbergWeilRep :
    Representation ℂ (UnitaryHeisenberg ι L ⋊[MulDistribMulAction.toMulAut (evenUnitaryGroup ι L) _]
      evenUnitaryGroup ι L) (TestFunction (ι → L)) where
  toFun x := schroedinger ι L W.ψ W.isLocallyConstant_ψ x.left * W.weilRep x.right
  map_one' := by simp
  map_mul' x y := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, mul_assoc,
      ← mul_assoc (schroedinger ι L W.ψ W.isLocallyConstant_ψ (x.right • y.left)) (W.weilRep x.right),
      ← weilRep_mul_schroedinger]
    simp only [mul_assoc]

/-- The formula for the representation of the semidirect product. -/
theorem heisenbergWeilRep_apply (x : UnitaryHeisenberg ι L ⋊[MulDistribMulAction.toMulAut (evenUnitaryGroup ι L) _]
    evenUnitaryGroup ι L) (Φ : TestFunction (ι → L)) :
    W.heisenbergWeilRep x Φ = schroedinger ι L W.ψ W.isLocallyConstant_ψ x.left (W.weilRep x.right Φ) :=
  rfl

/-- The representation of the semidirect product of the Heisenberg group with the unitary group is smooth. -/
instance isSmooth_heisenbergWeilRep : (W.heisenbergWeilRep (ι := ι)).IsSmooth where
  isOpen_stabilizer Φ := by
    have := IsQuadraticEtale.isTopologicalRing K L
    have := IsQuadraticEtale.continuousStar K L
    let φ := MulDistribMulAction.toMulAut (evenUnitaryGroup ι L) (UnitaryHeisenberg ι L)
    have : IsTopologicalGroup (UnitaryHeisenberg ι L ⋊[φ] evenUnitaryGroup ι L) :=
      SemidirectProduct.isTopologicalGroup_of_continuous_action continuous_smul
    have h1 := (Representation.IsSmooth.isOpen_stabilizer (ρ := schroedinger ι L W.ψ W.isLocallyConstant_ψ) Φ).preimage
      (SemidirectProduct.continuous_left (φ := φ))
    have h2 := (Representation.IsSmooth.isOpen_stabilizer (ρ := W.weilRep) Φ).preimage
      (SemidirectProduct.continuous_right (φ := φ))
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [h1.mem_nhds (one_mem (Representation.stabilizer _ Φ)),
      h2.mem_nhds (one_mem (Representation.stabilizer _ Φ))] with x hx1 hx2
    change W.heisenbergWeilRep x Φ = Φ
    rw [heisenbergWeilRep_apply, show W.weilRep x.right Φ = Φ from hx2]
    exact hx1

end Representation

/-- Evaluation at zero is invariant under the elements `m(a) n(B)` with `a^{-*}` upper unitriangular. -/
theorem weilRep_levi_mul_unip_apply_zero_of_mem_upperUnitriangularGroup [LinearOrder ι] {a : GL ι L}
    (ha : (star a)⁻¹ ∈ upperUnitriangularGroup ι L) (B : selfAdjoint (Matrix ι ι L)) (Φ : TestFunction (ι → L)) :
    (W.weilRep (levi a * unip B) Φ).1 0 = Φ.1 0 := by
  refine W.weilRep_levi_mul_unip_apply_zero ?_ B Φ
  have h := (UpperUnitriangularGroup.mem_iff.1 (inv_mem_iff.1 ha)).det_eq_one
  rwa [Units.coe_star, star_eq_conjTranspose, det_conjTranspose, star_eq_iff_star_eq, star_one, eq_comm] at h

end Functoriality.WeilDatum
