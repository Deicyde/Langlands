/-
Copyright (c) 2026 The function-field-functoriality contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.LGroup
public import Functoriality.Local.PrincipalSeries
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability

/-!
# Satake parameters

Let `G` be a connected reductive group over a global function field `F` with absolute root datum `D` and dual group
`Gd`, and let `σ` be an irreducible representation of `G(F_v)` with a nonzero vector fixed by a hyperspecial subgroup.
Its Satake parameter is a conjugacy class in the coset `Ĝ(ℂ) ⋊ Φ` of the L-group, for a geometric Frobenius element `Φ`
at `v`. `IsSatakeParameter Gd Φ σ x` says that the element `x` of the L-group belongs to this class. It is a relation,
stated without the Satake isomorphism:

* `σ` is a subquotient of the normalized induction of an unramified character `χ` of a Borel subgroup `B` of `G` over
  `F_v`;
* `x` is conjugate under `Ĝ(ℂ)` to `τ ⋊ Φ`, for a point `τ` of the dual torus `T̂(ℂ) = Hom(Y, ℂˣ)`;
* `χ(λ(ϖ)) = τ(y)` for every `B`-dominant cocharacter `λ` over `F_v`, every uniformizer `ϖ`, and the dominant
  cocharacter `y ∈ Y` that is conjugate to `λ` over the algebraic closure.

The last condition determines `χ`, because the dominant cocharacters over `F_v` generate the cocharacter lattice of a
maximal split torus. It also determines the class of `τ ⋊ Φ`, because `T̂(ℂ)` modulo twisted conjugation by Frobenius is
the group of characters of the invariants `Y^Φ`.

## Normalizations

The geometric Frobenius corresponds to a uniformizer, the induction is normalized with the positive square root of the
modulus character, and the action on functions is by right translation. For `G = 𝔾ₘ` the parameter of an unramified
character `χ` of `F_vˣ` is `χ(ϖ) ⋊ Φ`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33 (1979), Part 2, §§6–7, 9–10.
* P. Cartier, *Representations of `p`-adic groups: a survey*, ibid., Part 1, §§3–4.
-/

@[expose] public section

open TauCeti CategoryTheory WithConv TensorProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology SemidirectProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {v : Place k F}

section Cocharacters

/-- A cocharacter `𝔾ₘ → G` over the completion `F_v`. -/
abbrev LocalCocharacter (G : FiniteTypeCommHopfAlgCat.{0, 0} F) (v : Place k F) : Type :=
  (localGroup G v).obj →ₐc[v.Completion] LaurentPolynomial v.Completion

/-- The value `λ(c)` of a cocharacter over `F_v`, for a unit `c` of an extension `Ω` of `F_v`. -/
noncomputable def LocalCocharacter.eval (l : LocalCocharacter G v) (Ω : Type) [CommRing Ω] [Algebra F Ω]
    [Algebra v.Completion Ω] [IsScalarTower F v.Completion Ω] : Ωˣ →* Points G Ω :=
  (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion) (A := G.obj) (R := Ω)).symm.toMonoidHom.comp
    (Cocharacter.pointsHom Ω l)

/-- A cocharacter of a Borel subgroup `B` over `F_v` is **dominant** if `B` is contained in the parabolic subgroup
`P(λ)`, that is, if its pairings with the roots of `B` are nonnegative. -/
structure LocalCocharacter.IsDominant (l : LocalCocharacter G v)
    (B : HopfIdeal v.Completion (localGroup G v).obj) : Prop where
  /-- The cocharacter has values in `B`. -/
  apply_eq_zero : ∀ b ∈ B, l b = 0
  /-- The subgroup `B` is contained in `P(λ)`. -/
  parabolic_le : Cocharacter.parabolicDefiningHopfIdeal l ≤ B

variable (D : AbsoluteRootData G ι X Y)

/-- The value of a character `χ ∈ X` of the torus of `D` at a point of the torus over the algebraic closure of `F_v`,
through an embedding `i` of the algebraic closures. -/
noncomputable def torusCharacterValue (i : PlaceEmbedding v) (χ : X)
    (t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion)) :
    AlgebraicClosure v.Completion :=
  Algebra.TensorProduct.lift i t.ofConv (fun _ _ ↦ Commute.all _ _) (D.characterEquiv χ).toMul.val

/-- The point `p` of `G` over the algebraic closure of `F_v` is the value at `c` of the cocharacter `y ∈ Y` of the torus
of `D`: it is a point of the torus at which every character `χ ∈ X` has the value `c ^ ⟨χ, y⟩`. -/
def IsTorusCocharacterValue (i : PlaceEmbedding v) (y : Y) (c : (AlgebraicClosure v.Completion)ˣ)
    (p : Points G (AlgebraicClosure v.Completion)) : Prop :=
  ∃ t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion),
    BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj D.torus).hom t = p ∧
      ∀ χ : X, torusCharacterValue D i χ t = ((c ^ D.rootDatum.toLinearMap χ y : (AlgebraicClosure v.Completion)ˣ) :
        AlgebraicClosure v.Completion)

/-- The cocharacter `λ` over `F_v` is conjugate, over the algebraic closure of `F_v`, to the cocharacter `y ∈ Y` of the
torus of `D`. -/
def LocalCocharacter.IsConjugateTo (l : LocalCocharacter G v) (i : PlaceEmbedding v) (y : Y) : Prop :=
  ∃ g : Points G (AlgebraicClosure v.Completion), ∀ c : (AlgebraicClosure v.Completion)ˣ,
    IsTorusCocharacterValue D i y c (g * l.eval (AlgebraicClosure v.Completion) c * g⁻¹)

/-- A cocharacter `y ∈ Y` is **dominant** for the base of `D` if its pairings with the simple roots are nonnegative. -/
def IsDominantCoweight (y : Y) : Prop :=
  ∀ j ∈ D.base.support, 0 ≤ D.rootDatum.toLinearMap (D.rootDatum.root j) y

end Cocharacters

variable [IsGlobalFunctionField k F] {D : AbsoluteRootData G ι X Y} {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The element `x` of the L-group belongs to the **Satake parameter** of the irreducible representation `σ` of
`G(F_v)`, a conjugacy class over the geometric Frobenius `Φ`. -/
structure IsSatakeParameter (Gd : DualGroup D) (Φ : GeometricFrobenius v)
    (σ : Representation ℂ (Points G v.Completion) W) (x : Gd.LGroup k) : Prop where
  /-- The representation has a nonzero vector fixed by a hyperspecial subgroup. -/
  exists_fixed : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧ ∃ w ≠ 0, ∀ g ∈ K, σ g w = w
  /-- The representation is a constituent of an unramified principal series with parameter `x`. -/
  exists_principalSeries :
    ∃ (B : HopfIdeal v.Completion (localGroup G v).obj) (χ : closedSubgroupPoints G v B →* ℂˣ)
      (τ : Multiplicative Y →* ℂˣ),
      B.IsBorelOver v.Completion (localGroup G v).obj ∧ IsUnramifiedCharacter χ ∧
      (∃ S : Subrepresentation (principalSeries B χ).toRepresentation,
        ∃ f : S.toRepresentation.IntertwiningMap σ, Function.Surjective f) ∧
      (∃ g : Gd.Points, x = SemidirectProduct.inl g *
        (SemidirectProduct.inl (Gd.torusPoint τ) * SemidirectProduct.inr Φ.element) * (SemidirectProduct.inl g)⁻¹) ∧
      ∀ (l : LocalCocharacter G v) (y : Y), l.IsDominant B → IsDominantCoweight D y →
        l.IsConjugateTo D Φ.embedding y →
          ∀ (ϖ : v.Completionˣ) (b : closedSubgroupPoints G v B), v.completionPlace.ord (ϖ : v.Completion) = 1 →
            (b : Points G v.Completion) = l.eval v.Completion ϖ → χ b = τ (Multiplicative.ofAdd y)

end Functoriality
