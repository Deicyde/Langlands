/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.PrincipalSeries
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Functoriality.Group.BorelAtPlaces.Conjugate
import Functoriality.Group.BorelAtPlaces.Descent
import Functoriality.Group.BorelAtPlaces.Places
import Functoriality.Group.BorelAtPlaces.Scalars

/-!
# Borel subgroups at almost all places

Let `G` be a connected reductive group over a global function field `F`. At almost all places `v`, that is, at all but
finitely many, `G` has a Borel subgroup over the completion `F_v`. The theorem
`eventually_exists_isBorelOver_of_regular` proves this from one statement of the structure theory of reductive groups
over an algebraically closed field, which is explained below.

## The proof

There are a finite Galois extension `E` of `F` and a Borel subgroup `B` of `G` over `E` such that every `σ` in
`Gal(E/F)` carries `B` to its conjugate by a point `g_σ` of `G(E)`. Such a `B` gives Borel subgroups over the
completions (`eventually_exists_isBorelOver_of_forall_exists_conjugate`). Let `φ` be the Frobenius of the completed
maximal unramified extension `Breve F_v` of `F_v`. The steps are in the folder `BorelAtPlaces`.

* `Conjugate.lean` constructs `B` and the points `g_σ`. Let `T` be a maximal torus of `G` that splits over `E`, and
  `2ρ^∨` the sum of the positive coroots. Then `B` is the dynamic subgroup `P(2ρ^∨)`. The automorphism `σ` changes
  `2ρ^∨` by an element of the Weyl group of `T`, and `g_σ` is a point that induces this element.
* `Normalizer.lean` shows that such points exist if `E` is large enough: the Weyl group of `T` over the algebraic
  closure is induced by points of `G` over a finite Galois extension.
* `Places.lean` shows that at almost all places `v` there is an embedding of `E` into `Breve F_v` such that `φ` induces
  an automorphism `σ` of `E`, and that `G` has a smooth model with connected fibres over the integers of `F_v` for
  which the point `g_σ` is integral.
* `Scalars.lean` transports `B` along the embedding. The result is a Borel subgroup `B'` of `G` over `Breve F_v`, and
  `φ` carries `B'` to its conjugate by the image `g` of `g_σ`.
* `Lang.lean` proves Lang's theorem for the model: every point over the integers of `Breve F_v` is of the form
  `x⁻¹ φ(x)`.
* `Descent.lean` applies this to `g⁻¹`. Then `φ` carries `x B' x⁻¹` to itself, so `x B' x⁻¹` is defined over `F_v`.

## The hypothesis

Let `T` be a maximal torus of a connected reductive group over an algebraically closed field, and `ψ` a cocharacter of
`T`. The dynamic subgroup `P(ψ)` consists of the points `g` for which `ψ(t) g ψ(t)⁻¹` has a limit for `t → 0`. The
cocharacter `ψ` is regular if `⟨α, ψ⟩ ≠ 0` for every root `α`. The hypothesis says that `P(ψ)` is a Borel subgroup for
every regular `ψ`. This is a statement about one group over the algebraic closure of `F`, without places and without
Galois groups.

The statement is true over every algebraically closed field. It is the theorem
`Functoriality.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter` in `Functoriality.Group.RootSpaces.Borel`.
In characteristic `0` TauCeti has it too (`TauCeti/Algebra/AlgebraicGroup/Borel/Dynamic.lean`, with references), but the
proof there compares Lie algebras and does not work in characteristic `p`, which is the case here. The files on Borel
subgroups at places do not depend on the structure theory, so the statement is a hypothesis of
`eventually_exists_isBorelOver_of_regular`. The two are combined in `Functoriality.GoodPlaces`.
-/

@[expose] public section

open TauCeti CategoryTheory Filter ValuativeRel MaxUnramifiedCompletion
open scoped PlaceCompletionExtension TensorProduct

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- **Borel subgroups at almost all places.** Let `G` be a connected reductive group over the global function field `F`,
with a Borel subgroup over a finite Galois extension `E` of `F` that every automorphism of `E` over `F` carries to its
conjugate by a point of `G(E)`. Then `G` has a Borel subgroup over `F_v` at almost all places `v`. -/
theorem eventually_exists_isBorelOver_of_forall_exists_conjugate (hG : reductiveCommHopfAlgProperty F G)
    {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    {I : HopfIdeal E (CommHopfAlgCat.baseChange (K := E) G.obj)} (hI : I.IsBorelOver E _)
    (h : ∀ σ : E ≃ₐ[F] E, ∃ g : WithConv (G.obj →ₐ[F] E),
      CommHopfAlgCat.mapBaseChangeHopfIdeal σ I = I.conjugate (AlgHom.baseChangePointsMulEquiv g)) :
    ∀ᶠ v : Place k F in cofinite, ∃ B : HopfIdeal v.Completion (localGroup G v).obj,
      B.IsBorelOver v.Completion (localGroup G v).obj := by
  choose g hg using h
  filter_upwards [eventually_exists_algHom_breve (k := k) E,
    eventually_all.2 fun σ ↦ eventually_exists_smoothModel (k := k) hG (g σ)] with v ⟨ι, σ, hσ⟩ hv
  obtain ⟨𝒢, h𝒢, hint⟩ := hv σ
  obtain ⟨J, hJ, hJσ⟩ := exists_isBorelOver_map_eq_conjugate (K := v.Completion) ι (frobenius v.Completion) σ hσ hI
    (hg σ)
  exact exists_isBorelOver_of_frobenius_conjugate 𝒢 h𝒢 hJ (hint ι) hJσ

/-- **Borel subgroups at almost all places, from the structure theory over the algebraic closure.** Let `G` be a
connected reductive group over the global function field `F`. Suppose that over the algebraic closure of `F` the dynamic
subgroup `P(ψ)` is a Borel subgroup for every split maximal torus of `G` and every cocharacter `ψ` of it with
`⟨α, ψ⟩ ≠ 0` for all roots `α`. Then `G` has a Borel subgroup over `F_v` at almost all places `v`. -/
theorem eventually_exists_isBorelOver_of_regular {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData G ι X Y)
    (h : ∀ (r : ℕ) (T : SplitMaximalTorus (AlgebraicClosure F)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure F) G).obj r)
      (ψ : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α ψ ≠ 0) →
        HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure F) (FiniteTypeCommHopfAlgCat.baseChange G)
          (Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) :
    ∀ᶠ v : Place k F in cofinite, ∃ B : HopfIdeal v.Completion (localGroup G v).obj,
      B.IsBorelOver v.Completion (localGroup G v).obj := by
  obtain ⟨E, I, hI, hσ⟩ := exists_isBorelOver_forall_exists_conjugate D h
  exact eventually_exists_isBorelOver_of_forall_exists_conjugate D.reductive hI hσ

end Functoriality
