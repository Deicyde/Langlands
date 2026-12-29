/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.Parameter.Levi
public import Functoriality.Dual.Parameter.Normalization
public import Functoriality.Dual.Parameter.Purity
import Functoriality.ClassField.GeometricCharacter
import Functoriality.Dual.Parameter.Extension
import Functoriality.Dual.Parameter.FixedCenter
import Functoriality.Dual.Parameter.GeometricMonodromy
import Functoriality.Weil.Parameter
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive

/-!
# The decomposition of a semisimple parameter of the Weil group of a curve

Let `k` be a finite field of characteristic `p`, let `F` be a function field over `k`, and let `U` be the open curve
with the function field `F` and the closed points outside a set `S` of places. The set `S` may be empty or infinite;
only the purity needs a finite set. Let `ℓ ≠ p` be a prime number. Let `D` be a connected reductive group over `ℚ̄_ℓ`
with a pinning, let `Δ` be a finite group that acts on `D` by automorphisms that preserve the pinning, and let
`η : π₁(U) → Δ` be a surjective continuous homomorphism. This file has Theorem 3.4 of the paper: the structure of the
semisimple parameters `φ` of the Weil group of `U` with values in `D(ℚ̄_ℓ) ⋊ Δ`. Semisimple means that the Zariski
closure `J` of the image has a reductive identity component (`LParameter.isSemisimple_iff_reductive_zariskiClosure`).
Let `A_φ` be the connected centre of `J°` (`LParameter.connectedCenter φ`).

## Main results

* `LParameter.exists_decomposition`, the theorem. It says that there are a point `s` of `A_φ` and a parameter `ψ` of the
  fundamental group `π₁(U)` with `φ w = s ^ deg w * ψ w` and with the properties in the structure
  `LParameter.IsDecomposition φ s ψ`: the group `A_φ` is a torus that centralizes `J`; the Zariski closure of the image
  of `ψ` has a semisimple identity component, namely the derived group of `J°`, which is also the identity component of
  the geometric monodromy group of `φ`; the element `s` is unique up to elements of finite order of `A_φ`; the parameter
  `φ` itself extends to `π₁(U)` if and only if all characters of `A_φ` have absolute value `1` at `s`; and in an
  algebraic representation of `D ⋊ Δ`, on the weight space of `A_φ` for a character `χ`, the parameters `φ` and `ψ`
  differ by the factor `χ(s) ^ deg w`.
* For every torus `C` in `D` that centralizes the image of `φ` there are a point `g` of `D` and a standard Levi subgroup
  `L` of `D` with the properties in the structure `LParameter.IsLeviReduction`: the group `Δ` maps `L` to itself; the
  conjugates of `φ` and `ψ` by `g` have values in `L ⋊ Δ` and are irreducible there; their centralizers in `L` have the
  identity component `(Z(L)^Δ)°`; this torus contains the conjugates of `A_φ` and of `C`; and the image of `g • ψ` in
  `(L / L_der) ⋊ Δ` is finite. If no torus `C` is given, take `C = A_φ`
  (`LParameter.exists_decomposition_connectedCenter`).
* In every algebraic representation of `D ⋊ Δ`, and also of `L ⋊ Δ`, the parameter `ψ` is semisimple, the determinants
  of its subrepresentations have finite order, and it is pure of weight zero (`LParameter.IsPureSemisimple`). If `Δ`
  acts trivially on `D`, then the algebraic representations of `D` itself are among these representations
  (`LParameter.toGL_semidirectFst_apply`).

Only the purity depends on a theorem that is not formalized. It is stated in the form
`LafforguePurity k F ℓ → S.Finite → IsPure ψ`, with L. Lafforgue's theorem as an explicit hypothesis. Everything else is
proved.

## Outline of the proof

The files are in `Functoriality/Dual/Parameter`, if no other folder is given. The general steps are proved for a
topological group `Γ` with a homomorphism `deg : Γ → ℤ`; here `Γ` is the Weil group. Let `P` be the kernel of the
degree, the geometric part of the Weil group, and let `N` be the Zariski closure of the image of `P` under `φ`.

1. *The input from class field theory* (`Weil/FiniteCharacter.lean`, `Weil/OpenSubgroup.lean`,
   `ClassField/GeometricCharacter.lean`). A continuous character with values in `ℚ̄_ℓˣ` of an open subgroup of finite
   index of the Weil group has only finitely many values on the elements of `P`, because `ℓ ≠ p`.
2. *Preparations.* `Lemmas/SubgroupPoints.lean` is about the closed subgroups of an affine group and their points. By
   `Lemmas/ReductivePoints.lean` every point of a connected reductive group is the product of a point of its connected
   centre, a torus, and a point of its derived group, and only finitely many points lie in both.
   `Dual/SemidirectGroup.lean` compares the closed subgroups of `D ⋊ Δ` and of `D`. `ClosedSubgroup.lean` regards a
   parameter with values in `L ⋊ Δ` as a parameter for the group `L`. `MonodromyGroup.lean` has the definitions of `N`,
   `J°` and `A_φ`.
3. *The geometric monodromy group* (`GeometricMonodromy.lean`). By step 1 a subgroup of finite index of `P` has its
   image in the kernels of all characters of `J°`, so `N°` is the derived group of `J°`, and it is semisimple. It
   follows that `A_φ` centralizes `J`: for a point `x` of `J`, the map `t ↦ x t x⁻¹ t⁻¹` is a homomorphism from the
   divisible group `A_φ(ℚ̄_ℓ)` to a finite group.
4. *The element `s`* (`Twist.lean`, `Normalization.lean`). Let `w₀` have degree one, and let `x₀ = (φ w₀, η w₀)`. Some
   power `x₀ ^ m` with `m ≥ 1` lies in `J°`, so it is a product `z y` with `z ∈ A_φ` and `y ∈ N°`, by the steps 2 and 3.
   Let `s ∈ A_φ` be an `m`-th root of `z`. By step 3 the formula `φ' w = s ^ (-deg w) * φ w` defines a parameter `φ'`.
   It agrees with `φ` on `P`, and it maps `w₀ ^ m` to `y`, so the Zariski closure of its image has the identity
   component `N°`.
5. *Algebraic representations* (`AlgebraicRepresentation.lean`). Because `N°` is semisimple, `φ'` is semisimple in all
   algebraic representations of `D ⋊ Δ`, and the determinants of the subrepresentations have finite order.
6. *Extension to the fundamental group* (`Bounded.lean`, `Extension.lean`). The group `P` is compact, so `φ'` is bounded
   on `P`. By step 5 and Burnside's theorem it is bounded on the whole Weil group. A bounded parameter has an image with
   compact closure, and therefore it extends to `π₁(U)`. This gives `ψ`. The same criterion for `φ` gives the condition
   on the characters of `A_φ`.
7. *Purity* (`Purity.lean`). By step 5 the parameter `ψ` is, in every algebraic representation, a direct sum of
   irreducible representations of `π₁(U)` with determinants of finite order. L. Lafforgue's theorem is about these.
8. *The Levi subgroup* (`StandardLevi.lean`, `Levi.lean`, `Lemmas/DominantCocharacters.lean`). Let `A` be a maximal one
   among the tori in `D` that contain `C` and centralize the image of `φ`. It has a cocharacter `μ` with
   `Z_D(μ) = Z_D(A)`. After conjugation, `μ` is a dominant cocharacter of the maximal torus of the pinning, so
   `L = Z_D(μ)` is a standard Levi subgroup. The group `Δ` fixes `μ`, because `μ` centralizes the image of `φ`, the map
   `η` is surjective, and `Δ` preserves the pinning. So `φ` has values in `L ⋊ Δ`. Since `A` is maximal, `φ` is
   irreducible there.
9. *The fixed centre* (`FixedCenter.lean`, `Lemmas/TorusPoints.lean`). If a parameter is irreducible in `L ⋊ Δ`, then
   every torus in `L` that centralizes it lies in `(Z(L)^Δ)°`. This applies to `A_φ` and to `C`. So the powers of `s`
   are central in `L`, and with `φ` also `ψ` is irreducible in `L ⋊ Δ`.
10. *This file* puts the steps together.

## Consequences

* `LParameter.IsDecomposition.smul`: the decomposition is compatible with conjugation by the points of `D`.
* `LParameter.IsDecomposition.mem_connectedFixedCenter`, `LParameter.IsDecomposition.isIrreducibleIn`: if `φ` is
  irreducible in `L ⋊ Δ` for some closed subgroup `L` of `D`, for example for `L = D`, then `s` lies in `(Z(L)^Δ)°`, and
  `ψ` is irreducible in `L ⋊ Δ`. No conjugation is necessary.
* `LParameter.IsDecomposition.apply_eq_of_mem_frobeniusClass`, `LParameter.IsDecomposition.toGL_mulVec_frobenius`: the
  decomposition at the Frobenius elements.
* `LParameter.IsDecomposition.exists_hasEigenvector_toGL`: in an algebraic representation of `D ⋊ Δ`, every eigenvalue
  of `φ w` is `χ(s) ^ deg w` times an eigenvalue of `ψ w`, for a character `χ` of `A_φ`, because the representation is
  the sum of the weight spaces of `A_φ` (`LParameter.iSup_centerWeightSpace_eq_top`).
* `LParameter.IsDecomposition.exists_comap_eq_of_isOfFinOrder`: if `s` has finite order, then `φ` itself is the
  restriction of a parameter `ψ` of `π₁(U)`, and `φ` has the decomposition with `s = 1` and this `ψ`. So the geometric
  and the arithmetic monodromy group of `φ` have the same identity component (`LParameter.isNormalization_one_iff`),
  which is semisimple, and `ψ` is pure of weight zero by L. Lafforgue's theorem, if `S` is finite.
* `LParameter.exists_comap_eq_of_isIrreducible`: this holds for every irreducible parameter of the Weil group if
  `Z(D)^Δ` is finite, for example if `D` is semisimple (`finite_fixedCenterPoints_bot`). This is the last statement of
  Theorem 3.4.
* `LParameter.exists_comap_eq_of_finite_stabilizer`: it also holds for every semisimple parameter with a finite
  centralizer.

## Conventions

*The sign of the degree.* Here the degree of the Weil group is positive on arithmetic Frobenius elements, so the
geometric Frobenius elements at a place `v` have the degree `-deg v`. In the paper it is positive on geometric Frobenius
elements. So the element `s` of the paper is the inverse of the element `s` here.

*Coefficients.* The paper has parameters with values in the points over a finite extension of `ℚ_ℓ`. This is automatic,
because the Weil group is compactly generated (`LParameter.exists_finiteDimensional_forall_mem`,
`WeilGroupOutside.isCompactlyGeneratedGroup`).

*Closed subgroups* are given by their Hopf ideals, as in TauCeti, so `I ≤ I'` says that the closed subgroup of `I`
contains the one of `I'`. A character of a closed subgroup is given by a function `c` on the whole group whose
restriction to the closed subgroup is group-like.

## References

* Jihao Liu, preprint 2612.0205, Theorem 3.4 (page 18).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.3.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002), 1–241, Théorème VII.6.
-/

@[expose] public section

open TauCeti CategoryTheory BialgHom SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup (action semidirectPoint)
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace Functoriality.LParameter

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {S : Set (Place k F)}
  {ℓ : ℕ} [Fact ℓ.Prime] {H : FiniteTypeCommHopfAlgCat.{0, 0} (PadicAlgCl ℓ)} {Q : Type} [Group Q] [Finite Q]
  [TopologicalSpace Q] {ρ : Q →* Aut H.obj} {η : GaloisGroupOutside S →ₜ* Q}

/-! ### The properties of the decomposition -/

/-- The properties of the normalized parameter `ψ` of Theorem 3.4 in algebraic representations: in every algebraic
representation of `D ⋊ Δ` it is semisimple, the determinants of its subrepresentations have finite order, and it is pure
of weight zero if `S` is finite and L. Lafforgue's theorem holds. -/
structure IsPureSemisimple (ψ : LParameter ρ η (PadicAlgCl ℓ)) : Prop where
  /-- In every algebraic representation of `D ⋊ Δ` the parameter is a semisimple representation. -/
  isSemisimpleRepresentation (n : ℕ)
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra) :
    (Representation.ofGL (toGL ψ r)).IsSemisimpleRepresentation
  /-- The determinants of the subrepresentations have finite order. In particular this holds for the irreducible
  constituents, because the representation is semisimple. -/
  exists_det_pow_eq_one (n : ℕ)
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra)
    (W : Subrepresentation (Representation.ofGL (toGL ψ r))) :
    ∃ m, 0 < m ∧ ∀ γ, LinearMap.det (W.toRepresentation γ) ^ m = 1
  /-- If `S` is finite and L. Lafforgue's theorem holds, then the eigenvalues of the Frobenius elements are pure units
  outside `p`. -/
  isPure (hL : LafforguePurity k F ℓ) (hS : S.Finite) : IsPure ψ

/-- **The decomposition of a semisimple parameter**, the first part of Theorem 3.4. Here `φ` is a parameter over `ℚ̄_ℓ`
of the Weil group of the open curve `U`, `s` is a point of `D`, and `ψ` is a parameter of the fundamental group of `U`.
In the docstrings of the fields, `J` is the Zariski closure of the image of `φ`, and `A_φ = Z(J°)°` is its connected
centre (`connectedCenter φ`). -/
structure IsDecomposition (φ : LParameter ρ (η.comp (WeilGroupOutside.toGalois S)) (PadicAlgCl ℓ))
    (s : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (ψ : LParameter ρ η (PadicAlgCl ℓ)) : Prop where
  /-- The group `A_φ` is a torus. -/
  torus_connectedCenter :
    torusCommHopfAlgProperty (PadicAlgCl ℓ) (FiniteTypeCommHopfAlgCat.quotient H (connectedCenter φ))
  /-- The group `A_φ` centralizes all of `J`. -/
  commute (t : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (ht : t ∈ subgroupPoints (connectedCenter φ))
    (x : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ))
    (hx : x ∈ subgroupPoints (zariskiClosure φ)) : Commute (semidirectPoint ρ (PadicAlgCl ℓ) (inl t)) x
  /-- The geometric monodromy group, the Zariski closure of the image of the elements of degree zero, has the identity
  component `(J°)_der`. -/
  identityComponent_geometric : (zariskiClosureOn φ (WeilGroupOutside.degree S).ker).identityComponent =
    derivedIdeal (zariskiClosure φ).identityComponent
  /-- The identity component of the geometric monodromy group is semisimple. -/
  semisimple_geometric : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (FiniteTypeCommHopfAlgCat.quotient
    (semidirectGroup ρ) (zariskiClosureOn φ (WeilGroupOutside.degree S).ker).identityComponent)
  /-- The element `s` is a point of `A_φ`, for all `w` in the Weil group `φ w = s ^ deg w * ψ w`, and the Zariski
  closure of the image of `ψ` has the same identity component as the geometric monodromy group of `φ`. -/
  isNormalization : IsNormalization φ (WeilGroupOutside.degree S) s (ψ.comap (WeilGroupOutside.toGalois S))
  /-- The Zariski closure of the image of `ψ` has a semisimple identity component. -/
  semisimple : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup ψ)
  /-- The element `s` is unique up to elements of finite order. -/
  isOfFinOrder_inv_mul (t : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ))
    (φ' : LParameter ρ (η.comp (WeilGroupOutside.toGalois S)) (PadicAlgCl ℓ))
    (h : IsNormalization φ (WeilGroupOutside.degree S) t φ') : IsOfFinOrder (s⁻¹ * t)
  /-- Conversely, the element `s` can be multiplied by every element `t` of finite order of `A_φ`. -/
  exists_isNormalization_mul (t : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ))
    (ht : t ∈ subgroupPoints (connectedCenter φ)) (ht' : IsOfFinOrder t) : ∃ ψ' : LParameter ρ η (PadicAlgCl ℓ),
      IsNormalization φ (WeilGroupOutside.degree S) (s * t) (ψ'.comap (WeilGroupOutside.toGalois S))
  /-- In all algebraic representations of `D ⋊ Δ` the parameter `ψ` is semisimple with determinants of finite order, and
  pure. -/
  isPureSemisimple : IsPureSemisimple ψ
  /-- The parameter `φ` itself extends to the fundamental group if and only if all characters of `A_φ` have the absolute
  value `1` at `s`. A character of `A_φ` is the restriction of a function `c` on `D`. -/
  exists_comap_eq_iff : (∃ ψ' : LParameter ρ η (PadicAlgCl ℓ), ψ'.comap (WeilGroupOutside.toGalois S) = φ) ↔
    ∀ c : H, IsGroupLikeElem (PadicAlgCl ℓ) ((CommHopfAlgCat.mkQuotient H.obj (connectedCenter φ)).hom c) →
      ‖s.ofConv c‖ = 1
  /-- The weight spaces of `A_φ` in an algebraic representation of `D ⋊ Δ` are stable under `ψ`. -/
  toGL_mulVec_mem (n : ℕ)
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra) (c : H)
    (v : Fin n → PadicAlgCl ℓ) (hv : v ∈ centerWeightSpace φ r c) (γ : GaloisGroupOutside S) :
    (toGL ψ r γ).val.mulVec v ∈ centerWeightSpace φ r c
  /-- On the weight space of `A_φ` for the character `χ` that is the restriction of `c`, the matrix of `φ w` is
  `χ(s) ^ deg w` times the matrix of `ψ w`. -/
  toGL_mulVec (n : ℕ)
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra) (c : H)
    (v : Fin n → PadicAlgCl ℓ) (hv : v ∈ centerWeightSpace φ r c) (w : WeilGroupOutside S) :
    (toGL φ r w).val.mulVec v =
      s.ofConv c ^ (WeilGroupOutside.degree S w).toAdd • (toGL ψ r (WeilGroupOutside.toGalois S w)).val.mulVec v

variable [DiscreteTopology Q]

/-- **The Levi subgroup of a decomposition**, the second part of Theorem 3.4. Here `φ`, `s` and `ψ` are as in
`IsDecomposition`, `T` is a maximal torus of `D`, `B` is a Borel subgroup that contains `T`, `C` is a closed subgroup of
`D`, in the application a torus that centralizes the image of `φ`, `g` is a point of `D`, and `L` is a closed subgroup
of `D`, given by its Hopf ideal. In the docstrings of the fields, `A = (Z(L)^Δ)°` (`connectedFixedCenter ρ L`). -/
structure IsLeviReduction {n : ℕ} (T : SplitMaximalTorus (PadicAlgCl ℓ) H.obj n) (B : HopfIdeal (PadicAlgCl ℓ) H)
    (φ : LParameter ρ (η.comp (WeilGroupOutside.toGalois S)) (PadicAlgCl ℓ))
    (s : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (ψ : LParameter ρ η (PadicAlgCl ℓ))
    (C : HopfIdeal (PadicAlgCl ℓ) H) (g : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ))
    (L : HopfIdeal (PadicAlgCl ℓ) H) : Prop where
  /-- The group `L` is a standard Levi subgroup of `D`. -/
  isStandardLevi : IsStandardLevi T B L
  /-- The group `Δ` maps `L` to itself, and the conjugate of `φ` by `g` has values in `L` and is irreducible in
  `L ⋊ Δ`. -/
  isIrreducibleIn : IsIrreducibleIn (g • φ) L
  /-- The conjugate of `ψ` by `g` has values in `L` and is irreducible in `L ⋊ Δ`. -/
  isIrreducibleIn_normalized : IsIrreducibleIn (g • ψ) L
  /-- The conjugate of `A_φ` by `g` lies in `A`. -/
  connectedFixedCenter_le_connectedCenter : connectedFixedCenter ρ L ≤ (connectedCenter φ).conjugate g
  /-- The conjugate of `C` by `g` lies in `A`. -/
  connectedFixedCenter_le : connectedFixedCenter ρ L ≤ C.conjugate g
  /-- The conjugate of `s` by `g` lies in `A`. -/
  conj_mem_connectedFixedCenter : g * s * g⁻¹ ∈ subgroupPoints (connectedFixedCenter ρ L)
  /-- The centralizer of `g • φ` in `L` has the identity component `A`. -/
  identityComponent_stabilizer : (HopfIdeal.vanishingIdeal (subgroupPoints L ⊓ MulAction.stabilizer
    (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (g • φ))).identityComponent = connectedFixedCenter ρ L
  /-- The centralizer of `g • ψ` in `L` has the identity component `A`. -/
  identityComponent_stabilizer_normalized : (HopfIdeal.vanishingIdeal (subgroupPoints L ⊓ MulAction.stabilizer
    (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) (g • ψ))).identityComponent = connectedFixedCenter ρ L
  /-- A subgroup of finite index of the image of `g • ψ` lies in the derived group of `L`. So the image of `g • ψ` in
  `(L / L_der) ⋊ Δ` is finite. -/
  isFiniteRelIndex :
    ((subgroupPoints (derivedIdeal L)).map (inl (φ := pointsAction ρ (PadicAlgCl ℓ)))).IsFiniteRelIndex (image (g • ψ))
  /-- As a parameter for the group `L`, `g • ψ` has a semisimple connected monodromy group. -/
  semisimple : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup
    (codRestrict (g • ψ) L isIrreducibleIn_normalized.isStable isIrreducibleIn_normalized.apply_mem))
  /-- In all algebraic representations of `L ⋊ Δ` the parameter `g • ψ` is semisimple with determinants of finite order,
  and pure. -/
  isPureSemisimple : IsPureSemisimple
    (codRestrict (g • ψ) L isIrreducibleIn_normalized.isStable isIrreducibleIn_normalized.apply_mem)

/-! ### The normalized parameter -/

/-- A parameter of the fundamental group with a semisimple connected monodromy group is semisimple in every algebraic
representation of `D ⋊ Δ`, with determinants of finite order, and it is pure if `S` is finite and L. Lafforgue's theorem
holds. -/
theorem isPureSemisimple_of_semisimple (hℓ : (ℓ : k) ≠ 0) {ψ : LParameter ρ η (PadicAlgCl ℓ)}
    (h : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup ψ)) : IsPureSemisimple ψ where
  isSemisimpleRepresentation _ r := isSemisimpleRepresentation_toGL h.reductive r
  exists_det_pow_eq_one _ r W := LParameter.exists_det_pow_eq_one h r W
  isPure hL hS := isPure_of_semisimple hL hℓ hS h

variable {φ φ' : LParameter ρ (η.comp (WeilGroupOutside.toGalois S)) (PadicAlgCl ℓ)}
  {s : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)} {ψ : LParameter ρ η (PadicAlgCl ℓ)}

/-- Every normalization of a parameter of the Weil group is bounded. -/
private theorem isBounded_of_isNormalization (hℓ : (ℓ : k) ≠ 0)
    (hφ : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup φ))
    (h : IsNormalization φ (WeilGroupOutside.degree S) s φ') : IsBounded φ' :=
  isBounded_of_semisimple (deg := WeilGroupOutside.degree S) WeilGroupOutside.isCompact_ker_degree
    (h.semisimple_connectedMonodromyGroup hφ (finiteGeometricCharacters_weilGroupOutside hℓ S)) <|
      h.identityComponent_eq.trans <| by rw [zariskiClosureOn_congr fun _ hγ ↦ h.apply_eq_of_mem_ker hγ]

/-- **Every normalization extends to the fundamental group.** Let `φ w = s ^ deg w * φ' w` be a normalization of a
parameter of the Weil group whose connected monodromy group is reductive. Then `φ'` is the restriction of a parameter of
the fundamental group. -/
theorem IsNormalization.exists_comap_toGalois_eq (hℓ : (ℓ : k) ≠ 0)
    (hφ : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup φ))
    (h : IsNormalization φ (WeilGroupOutside.degree S) s φ') :
    ∃ ψ : LParameter ρ η (PadicAlgCl ℓ), ψ.comap (WeilGroupOutside.toGalois S) = φ' :=
  exists_comap_toGalois_eq_iff_isBounded.2 (isBounded_of_isNormalization hℓ hφ h)

/-- A normalization of `φ` by a parameter of the fundamental group has all properties of the decomposition. -/
theorem IsNormalization.isDecomposition (hℓ : (ℓ : k) ≠ 0) (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H)
    (hφ : IsSemisimple φ)
    (h : IsNormalization φ (WeilGroupOutside.degree S) s (ψ.comap (WeilGroupOutside.toGalois S))) :
    IsDecomposition φ s ψ := by
  have hJ := (isSemisimple_iff_reductive_zariskiClosure hD).1 hφ
  have hfin := finiteGeometricCharacters_weilGroupOutside hℓ S
  have hP := Group.Abelianization.commutator_le_ker (WeilGroupOutside.degree S)
  have hψ : semisimpleCommHopfAlgProperty (PadicAlgCl ℓ) (connectedMonodromyGroup ψ) := by
    have h₁ := h.semisimple_connectedMonodromyGroup hJ hfin
    rwa [connectedMonodromyGroup, zariskiClosure_comap ψ WeilGroupOutside.denseRange_toGalois] at h₁
  exact
  { torus_connectedCenter := torus_quotient_connectedCenter hJ
    commute t ht x hx := commute_of_mem_connectedCenter hJ hP hfin ht hx
    identityComponent_geometric := identityComponent_zariskiClosureOn hJ hP hfin
    semisimple_geometric := semisimple_quotient_identityComponent_zariskiClosureOn hJ hP hfin
    isNormalization := h
    semisimple := hψ
    isOfFinOrder_inv_mul t φ' h' := h.isOfFinOrder_inv_mul hJ WeilGroupOutside.degree_surjective hfin h'
    exists_isNormalization_mul t ht ht' := by
      obtain ⟨φ'', h''⟩ := h.exists_isNormalization_mul hJ (WeilGroupOutside.continuous_degree S) hfin ht ht'
      obtain ⟨ψ', rfl⟩ := h''.exists_comap_toGalois_eq hℓ hJ
      exact ⟨ψ', h''⟩
    isPureSemisimple := isPureSemisimple_of_semisimple hℓ hψ
    exists_comap_eq_iff := exists_comap_toGalois_eq_iff_isBounded.trans <|
      h.isBounded_iff hJ WeilGroupOutside.degree_surjective (isBounded_of_isNormalization hℓ hJ h)
    toGL_mulVec_mem n r c v hv γ := by
      -- the weight space is stable under the Weil group, so under the Zariski closure of the image of `ψ`
      have h₁ := mulVec_mem_of_mem_subgroupPoints_zariskiClosure (r := r) (W := centerWeightSpace φ r c)
        (φ := ψ.comap (WeilGroupOutside.toGalois S)) (fun w v hv ↦ h.toGL_mulVec_mem hJ hfin r hv w)
        (x := semidirectPointHom ψ γ) ?_ hv
      · exact h₁
      · rw [zariskiClosure_comap ψ WeilGroupOutside.denseRange_toGalois]
        exact semidirectPointHom_mem_subgroupPoints_zariskiClosure ψ γ
    toGL_mulVec n r c v hv w := by
      rw [h.toGL_mulVec hJ hfin r hv w, toGL_comap_apply] }

/-- **Existence of the decomposition**, the first part of Theorem 3.4, without a pinning. -/
theorem exists_isDecomposition (hℓ : (ℓ : k) ≠ 0) (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H)
    (hφ : IsSemisimple φ) : ∃ s ψ, IsDecomposition φ s ψ := by
  have hJ := (isSemisimple_iff_reductive_zariskiClosure hD).1 hφ
  obtain ⟨s, φ', h⟩ := exists_isNormalization hJ (WeilGroupOutside.continuous_degree S)
    WeilGroupOutside.degree_surjective (finiteGeometricCharacters_weilGroupOutside hℓ S)
  obtain ⟨ψ, rfl⟩ := h.exists_comap_toGalois_eq hℓ hJ
  exact ⟨s, ψ, h.isDecomposition hℓ hD hφ⟩

/-! ### The Levi subgroup -/

namespace IsDecomposition

/-- **Conjugation.** If `s` and `ψ` are a decomposition of `φ`, then `g s g⁻¹` and `g • ψ` are a decomposition of the
conjugate `g • φ`. -/
theorem smul (h : IsDecomposition φ s ψ) (hℓ : (ℓ : k) ≠ 0) (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H)
    (hφ : IsSemisimple φ) (g : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) :
    IsDecomposition (g • φ) (g * s * g⁻¹) (g • ψ) := by
  have h₁ := h.isNormalization.smul g
  rw [← LParameter.comap_smul] at h₁
  exact h₁.isDecomposition hℓ hD ((isSemisimple_smul_iff g).2 hφ)

/-- Conjugation by the points of the connected centre `A_φ` fixes `φ`. -/
theorem smul_eq_self (h : IsDecomposition φ s ψ) {t : WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)}
    (ht : t ∈ subgroupPoints (connectedCenter φ)) : t • φ = φ :=
  smul_eq_self_iff_commute.2 fun w ↦ h.commute t ht _ (semidirectPointHom_mem_subgroupPoints_zariskiClosure φ w)

variable {L : HopfIdeal (PadicAlgCl ℓ) H}

/-- If `φ` is irreducible in `L ⋊ Δ`, for a closed subgroup `L` of `D`, then the connected centre `A_φ` is contained in
`(Z(L)^Δ)°`. -/
theorem connectedFixedCenter_le_connectedCenter (h : IsDecomposition φ s ψ) (hφ : IsIrreducibleIn φ L) :
    connectedFixedCenter ρ L ≤ connectedCenter φ :=
  hφ.connectedFixedCenter_le h.torus_connectedCenter ((le_inlPreimage_zariskiClosure hφ.apply_mem).trans <|
    HopfIdeal.map_mono _ <| (HopfIdeal.le_identityComponent _).trans (HopfIdeal.le_reducedConnectedCenter _))
    fun _ ↦ h.smul_eq_self

/-- If `φ` is irreducible in `L ⋊ Δ`, for a closed subgroup `L` of `D`, then `s` lies in `(Z(L)^Δ)°`. For `L = D` see
`isIrreducibleIn_bot_iff`. -/
theorem mem_connectedFixedCenter (h : IsDecomposition φ s ψ) (hφ : IsIrreducibleIn φ L) :
    s ∈ subgroupPoints (connectedFixedCenter ρ L) :=
  subgroupPoints_antitone (h.connectedFixedCenter_le_connectedCenter hφ) h.isNormalization.mem_connectedCenter

/-- If `φ` is irreducible in `L ⋊ Δ`, for a closed subgroup `L` of `D`, then `ψ` is irreducible in `L ⋊ Δ`. -/
theorem isIrreducibleIn (h : IsDecomposition φ s ψ) (hφ : IsIrreducibleIn φ L) : IsIrreducibleIn ψ L := by
  have hs := subgroupPoints_connectedFixedCenter_le (h.mem_connectedFixedCenter hφ)
  have h₁ : IsIrreducibleIn (ψ.comap (WeilGroupOutside.toGalois S)) L := (isIrreducibleIn_iff_of_mul fun w ↦
    have h₂ := zpow_mem hs (WeilGroupOutside.degree S w).toAdd
    ⟨_, h₂.1, h₂.2.1, h.isNormalization.apply_eq w⟩).1 hφ
  refine ⟨h₁.isStable, mem_subgroupPoints_of_denseRange WeilGroupOutside.denseRange_toGalois h₁.apply_mem, ?_⟩
  rw [← isIrreducible_comap_toGalois_iff, ← codRestrict_comap _ _ _ _ h₁.apply_mem]
  exact h₁.isIrreducible

/-- **The Levi subgroup of a decomposition**, the second part of Theorem 3.4, for a maximal torus `T` and a Borel
subgroup `B ⊇ T` of `D` that `Δ` maps to themselves. -/
theorem exists_isLeviReduction (h : IsDecomposition φ s ψ) (hℓ : (ℓ : k) ≠ 0)
    (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H) (hη : Function.Surjective η) (hφ : IsSemisimple φ) {n : ℕ}
    (T : SplitMaximalTorus (PadicAlgCl ℓ) H.obj n) {B : HopfIdeal (PadicAlgCl ℓ) H}
    (hB : HopfIdeal.IsBorelOverAlgClosed (PadicAlgCl ℓ) H B) (hBT : B ≤ T.definingIdeal)
    (hTs : HopfIdeal.IsStable (T.definingIdeal : HopfIdeal (PadicAlgCl ℓ) H) ρ) (hBs : B.IsStable ρ)
    {C : HopfIdeal (PadicAlgCl ℓ) H}
    (hC : torusCommHopfAlgProperty (PadicAlgCl ℓ) (FiniteTypeCommHopfAlgCat.quotient H C))
    (hCφ : ∀ t ∈ subgroupPoints C, t • φ = φ) : ∃ g L, IsLeviReduction T B φ s ψ C g L := by
  obtain ⟨g, L, hstd, hirr, hCL⟩ :=
    exists_isStandardLevi hD (WeilGroupOutside.comp_toGalois_surjective hη) T hB hBT hTs hBs hφ hC hCφ
  have hL := hstd.reductive_quotient hD
  have h' := h.smul hℓ hD hφ g
  have hirr' := h'.isIrreducibleIn hirr
  have hψ := (semisimpleCommHopfAlgProperty _).prop_of_iso
    (nonempty_connectedMonodromyGroup_codRestrict_iso (g • ψ) L hirr'.isStable hirr'.apply_mem).some.symm h'.semisimple
  exact ⟨g, L,
    { isStandardLevi := hstd
      isIrreducibleIn := hirr
      isIrreducibleIn_normalized := hirr'
      connectedFixedCenter_le_connectedCenter :=
        connectedCenter_smul g φ ▸ h'.connectedFixedCenter_le_connectedCenter hirr
      connectedFixedCenter_le := hCL
      conj_mem_connectedFixedCenter := h'.mem_connectedFixedCenter hirr
      identityComponent_stabilizer := hirr.identityComponent_stabilizer hL
      identityComponent_stabilizer_normalized := hirr'.identityComponent_stabilizer hL
      isFiniteRelIndex := isFiniteRelIndex_derivedIdeal_image h'.semisimple hirr'.apply_mem
      semisimple := hψ
      isPureSemisimple := isPureSemisimple_of_semisimple hℓ hψ }⟩

end IsDecomposition

/-! ### The theorem -/

/-- **The decomposition of a semisimple parameter of the Weil group of a curve** (Theorem 3.4 of the paper). Let `U` be
an open curve over a finite field `k`, with the function field `F` and the closed points outside `S`, and let `ℓ` be a
prime number that is invertible in `k`. Let `D` be a connected reductive group over `ℚ̄_ℓ` with a pinning, with an
action of a finite group `Δ` that preserves the pinning, and let `η : π₁(U) → Δ` be continuous and surjective. Let `φ`
be a semisimple parameter of the Weil group of `U` with values in `D(ℚ̄_ℓ) ⋊ Δ`.

Then there are a point `s` of the connected centre of the Zariski closure of the image of `φ` and a parameter `ψ` of
`π₁(U)` with `φ w = s ^ deg w * ψ w` for all `w`, and with all properties in the structure `IsDecomposition`. Moreover,
for every torus `C` in `D` whose points centralize the image of `φ` there are a point `g` of `D` and a standard Levi
subgroup `L` of `D` with all properties in the structure `IsLeviReduction`. In particular `Δ` maps `L` to itself, and
the conjugates of `φ` and `ψ` by `g` have values in `L ⋊ Δ` and are irreducible there. -/
theorem exists_decomposition [Algebra.Smooth (PadicAlgCl ℓ) H.obj] (hℓ : (ℓ : k) ≠ 0) {n : ℕ}
    (Pn : Pinning (PadicAlgCl ℓ) H.obj n) (hPn : ∀ q, ∃ a, Pn.comapOfIso (ρ q).asIso = Pn.reindex a)
    (hη : Function.Surjective η) (hφ : IsSemisimple φ) :
    ∃ s ψ, IsDecomposition φ s ψ ∧ ∀ C : HopfIdeal (PadicAlgCl ℓ) H,
      torusCommHopfAlgProperty (PadicAlgCl ℓ) (FiniteTypeCommHopfAlgCat.quotient H C) →
      (∀ t ∈ subgroupPoints C, t • φ = φ) → ∃ g L, IsLeviReduction Pn.torus Pn.borel φ s ψ C g L := by
  have hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H := Pn.reductive.reductiveCommHopfAlgProperty
  obtain ⟨s, ψ, h⟩ := exists_isDecomposition hℓ hD hφ
  exact ⟨s, ψ, h, fun C hC hCφ ↦ h.exists_isLeviReduction hℓ hD hη hφ Pn.torus
    (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed.1 Pn.isBorel) Pn.borel_le_torus (isStable_torus hPn)
    (isStable_borel hPn) hC hCφ⟩

/-- **The decomposition of a semisimple parameter of the Weil group of a curve**, if no torus `C` is given: this is
`exists_decomposition` for the connected centre `C = connectedCenter φ`, which is a torus that centralizes the image of
`φ`. -/
theorem exists_decomposition_connectedCenter [Algebra.Smooth (PadicAlgCl ℓ) H.obj] (hℓ : (ℓ : k) ≠ 0) {n : ℕ}
    (Pn : Pinning (PadicAlgCl ℓ) H.obj n) (hPn : ∀ q, ∃ a, Pn.comapOfIso (ρ q).asIso = Pn.reindex a)
    (hη : Function.Surjective η) (hφ : IsSemisimple φ) :
    ∃ s ψ, IsDecomposition φ s ψ ∧ ∃ g L, IsLeviReduction Pn.torus Pn.borel φ s ψ (connectedCenter φ) g L := by
  obtain ⟨s, ψ, h, h'⟩ := exists_decomposition hℓ Pn hPn hη hφ
  exact ⟨s, ψ, h, h' _ h.torus_connectedCenter fun _ ↦ h.smul_eq_self⟩

/-! ### Frobenius elements -/

namespace IsDecomposition

omit [DiscreteTopology Q] in
/-- **The decomposition at a Frobenius element.** At a geometric Frobenius element `w` at a point `v` of `U` the
parameter `φ` has the value `s ^ (-deg v) * ψ w`. -/
theorem apply_eq_of_mem_frobeniusClass (h : IsDecomposition φ s ψ) {v : Place k F} {w : WeilGroupOutside S}
    (hw : w ∈ (WeilGroupOutside.frobeniusClass S v).carrier) :
    φ w = s ^ (-(v.degree : ℤ)) * ψ (WeilGroupOutside.toGalois S w) := by
  rw [h.isNormalization.apply_eq w, WeilGroupOutside.degree_eq_of_mem_frobeniusClass hw, toAdd_ofAdd]
  exact congrArg _ (ψ.comap_apply _ w)

omit [DiscreteTopology Q] in
/-- **The Frobenius elements on a weight space.** In an algebraic representation of `D ⋊ Δ`, on the weight space of the
connected centre for the character `χ` that is the restriction of `c`, the matrix of `φ` at a geometric Frobenius
element `w` at a point `v` of `U` is `χ(s) ^ (-deg v)` times the matrix of `ψ`. So the eigenvalues of `φ w` on this
space are those of `ψ w` times `χ(s) ^ (-deg v)`. -/
theorem toGL_mulVec_frobenius (h : IsDecomposition φ s ψ) {v : Place k F} {w : WeilGroupOutside S}
    (hw : w ∈ (WeilGroupOutside.frobeniusClass S v).carrier) {n : ℕ}
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra) {c : H}
    {x : Fin n → PadicAlgCl ℓ} (hx : x ∈ centerWeightSpace φ r c) :
    (toGL φ r w).val.mulVec x =
      s.ofConv c ^ (-(v.degree : ℤ)) • (toGL ψ r (WeilGroupOutside.toGalois S w)).val.mulVec x := by
  rw [h.toGL_mulVec n r c x hx w, WeilGroupOutside.degree_eq_of_mem_frobeniusClass hw, toAdd_ofAdd]

omit [DiscreteTopology Q] in
/-- **The eigenvalues of `φ`.** In an algebraic representation of `D ⋊ Δ`, every eigenvalue `α` of `φ w` is
`χ(s) ^ deg w` times an eigenvalue `β` of `ψ w`, for a character `χ` of `A_φ`, given by a function `c`. More precisely,
`ψ w` has an eigenvector for `β` in the weight space of `χ`. -/
theorem exists_hasEigenvector_toGL (h : IsDecomposition φ s ψ) (w : WeilGroupOutside S) {n : ℕ}
    (r : coordinateHopfAlgebra (PadicAlgCl ℓ) n →ₐc[PadicAlgCl ℓ] (action ρ).coordinateHopfAlgebra) {α : PadicAlgCl ℓ}
    (hα : Module.End.HasEigenvalue (Representation.ofGL (toGL φ r) w) α) :
    ∃ c : H, IsGroupLikeElem (PadicAlgCl ℓ) ((CommHopfAlgCat.mkQuotient H.obj (connectedCenter φ)).hom c) ∧
      ∃ x ∈ centerWeightSpace φ r c, ∃ β,
        Module.End.HasEigenvector (Representation.ofGL (toGL ψ r) (WeilGroupOutside.toGalois S w)) β x ∧
          α = s.ofConv c ^ (WeilGroupOutside.degree S w).toAdd * β := by
  -- the space is the sum of the weight spaces, which are stable, so one of them contains an eigenvector for `α`
  obtain ⟨⟨c, hc⟩, x, hx, hα⟩ := exists_hasEigenvector_mem_of_iSup_eq_top
    (iSup_centerWeightSpace_eq_top h.torus_connectedCenter r) (fun c x hx ↦ by
      rw [ofGL_toGL_apply, h.toGL_mulVec n r c x hx w]
      exact Submodule.smul_mem _ _ (h.toGL_mulVec_mem n r c x hx _)) hα
  -- the value of a character at `s` is not zero
  have hs : s.ofConv c ≠ 0 := by
    obtain ⟨t, rfl⟩ := (range_mapDomain_mkQuotient _).ge h.isNormalization.mem_connectedCenter
    exact mapDomain_apply_apply (A := PadicAlgCl ℓ) _ t c ▸ (hc.isUnit.map t.ofConv).ne_zero
  refine ⟨c, hc, x, hx, _, ⟨Module.End.mem_eigenspace_iff.2 ?_, hα.2⟩,
    (mul_inv_cancel_left₀ (zpow_ne_zero (WeilGroupOutside.degree S w).toAdd hs) α).symm⟩
  rw [mul_smul, ← hα.apply_eq_smul, ofGL_toGL_apply, ofGL_toGL_apply, h.toGL_mulVec n r c x hx w,
    inv_smul_smul₀ (zpow_ne_zero _ hs)]

/-! ### Parameters that extend to the fundamental group -/

/-- **If `s` has finite order, then `φ` itself is a parameter of the fundamental group.** More precisely, `φ` is the
restriction of a parameter `ψ'` of the fundamental group, and `φ` has the decomposition with `s = 1` and `ψ'`. So the
geometric and the arithmetic monodromy group of `φ` have the same identity component (`isNormalization_one_iff`). -/
theorem exists_comap_eq_of_isOfFinOrder (h : IsDecomposition φ s ψ) (hℓ : (ℓ : k) ≠ 0)
    (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H) (hφ : IsSemisimple φ) (hs : IsOfFinOrder s) :
    ∃ ψ' : LParameter ρ η (PadicAlgCl ℓ), ψ'.comap (WeilGroupOutside.toGalois S) = φ ∧ IsDecomposition φ 1 ψ' := by
  obtain ⟨ψ', h'⟩ := h.exists_isNormalization_mul s⁻¹ (inv_mem h.isNormalization.mem_connectedCenter) hs.inv
  rw [mul_inv_cancel] at h'
  exact ⟨ψ', (isNormalization_one_iff.1 h').1, h'.isDecomposition hℓ hD hφ⟩

end IsDecomposition

/-- The elements of a finite subgroup have finite order. -/
private theorem isOfFinOrder_of_mem {G : Type*} [Group G] {A : Subgroup G} [Finite A] {g : G} (hg : g ∈ A) :
    IsOfFinOrder g :=
  A.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : A))

/-- **Irreducible parameters of the Weil group are parameters of the fundamental group if the fixed centre is finite**,
the last statement of Theorem 3.4. Let `D` be connected and reductive, and let the group `Z(D)^Δ` be finite. Then every
irreducible parameter `φ` over `ℚ̄_ℓ` of the Weil group of `U` is the restriction of an irreducible parameter `ψ` of the
fundamental group of `U`, and `φ` has the decomposition with `s = 1` and `ψ`. In particular, the geometric and the
arithmetic monodromy group of `φ` have the same identity component (`isNormalization_one_iff`), it is semisimple, and in
every algebraic representation of `D ⋊ Δ` the parameter `ψ` is semisimple with determinants of finite order, and pure of
weight zero if `S` is finite and L. Lafforgue's theorem holds. -/
theorem exists_comap_eq_of_isIrreducible (hℓ : (ℓ : k) ≠ 0) (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H)
    [Finite (fixedCenterPoints ρ (⊥ : HopfIdeal (PadicAlgCl ℓ) H))] (hφ : IsIrreducible φ) :
    ∃ ψ : LParameter ρ η (PadicAlgCl ℓ),
      ψ.comap (WeilGroupOutside.toGalois S) = φ ∧ IsIrreducible ψ ∧ IsDecomposition φ 1 ψ := by
  obtain ⟨s, ψ, h⟩ := exists_isDecomposition hℓ hD (hφ.isSemisimple hD)
  -- the element `s` lies in the finite group `Z(D)^Δ`
  have hs := subgroupPoints_connectedFixedCenter_le (h.mem_connectedFixedCenter (isIrreducibleIn_bot_iff.2 hφ))
  obtain ⟨ψ', rfl, h'⟩ := h.exists_comap_eq_of_isOfFinOrder hℓ hD (hφ.isSemisimple hD) (isOfFinOrder_of_mem hs)
  exact ⟨ψ', rfl, isIrreducible_comap_toGalois_iff.1 hφ, h'⟩

/-- **Semisimple parameters of the Weil group with a finite centralizer are parameters of the fundamental group.** Let
`D` be connected and reductive, and let `φ` be a semisimple parameter over `ℚ̄_ℓ` of the Weil group of `U` whose image
has a finite centralizer in `D(ℚ̄_ℓ)`. Then `φ` is the restriction of a parameter `ψ` of the fundamental group of `U`,
and `φ` has the decomposition with `s = 1` and `ψ`. For the meaning see `exists_comap_eq_of_isIrreducible`. -/
theorem exists_comap_eq_of_finite_stabilizer (hℓ : (ℓ : k) ≠ 0)
    (hD : reductiveCommHopfAlgProperty (PadicAlgCl ℓ) H) (hφ : IsSemisimple φ)
    [Finite (MulAction.stabilizer (WithConv (H →ₐ[PadicAlgCl ℓ] PadicAlgCl ℓ)) φ)] :
    ∃ ψ : LParameter ρ η (PadicAlgCl ℓ), ψ.comap (WeilGroupOutside.toGalois S) = φ ∧ IsDecomposition φ 1 ψ := by
  obtain ⟨s, ψ, h⟩ := exists_isDecomposition hℓ hD hφ
  -- the element `s` lies in the finite centralizer
  have hs := MulAction.mem_stabilizer_iff.2 (h.smul_eq_self h.isNormalization.mem_connectedCenter)
  exact h.exists_comap_eq_of_isOfFinOrder hℓ hD hφ (isOfFinOrder_of_mem hs)

end Functoriality.LParameter
