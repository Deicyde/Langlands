/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Modulus
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Twist
import Functoriality.Automorphic.Admissible
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Normalized parabolic induction

Let `G` be an affine algebraic group over a field `F` and `P` a parabolic subgroup, given by a cocharacter, with
unipotent subgroup `N` and Levi quotient `M`. Let `A` be a locally compact Hausdorff topological `F`-algebra, for
example the completion `F_v` at a place or the ring of adeles. This file defines the normalized parabolic induction from
`M(A)` to `G(A)`. For a representation `τ` of `M(A)` on `V` it is the space of the functions `f : G(A) → V` that are
right invariant under an open subgroup and satisfy

  `f (p * g) = δ_P(p) ^ (1 / 2) • τ(p̄) (f g)` for `p ∈ P(A)` with image `p̄ ∈ M(A)`.

Here `δ_P` is the modulus character `P.modulus A`, so `δ_P(p)` is the factor by which `n ↦ p * n * p⁻¹` scales Haar
measure on `N(A)`, and the square root is positive. The group `G(A)` acts by right translation, which is TauCeti's
`Representation.rightRegular`.

## Two forms of the definition

* `P.normalizedInduction τ` is the space above, as a subrepresentation of the space of all functions `G(A) → V`. It is
  defined for all representations `τ` on complex vector spaces, in any universe. It is functorial in `τ`
  (`normalizedInductionMap`, `normalizedInductionCongr`).
* `P.normalizedInd A` is a functor from the smooth representations of `M(A)` to those of `G(A)`, for a totally
  disconnected algebra `A`. It is the twist by the character `δ_P ^ (1 / 2)`, followed by TauCeti's functor
  `SmoothRep.parabolicInd`. So the general theory of smooth representations applies to it.

`normalizedIndEquiv` identifies the values of the functor with the spaces of functions.

## Main results

* The induced representation is smooth (`isSmooth_normalizedInduction`). It is admissible if `τ` is admissible and the
  quotient of `G(A)` by `P(A)` is compact (`isAdmissible_normalizedInduction`, `isAdmissible_normalizedInd`). For
  `A = F_v` and for `A = 𝔸` the quotient is compact if `G` is connected and reductive, but this is not proved in this
  project or in TauCeti.
* The functor is additive, linear and exact (`additive_normalizedInd`, `linear_normalizedInd`,
  `preservesHomology_normalizedInd`). For the spaces of functions this means that injective maps give injective maps
  (`normalizedInductionMap_injective`), and that surjective maps from a smooth representation give surjective maps, if
  `A` is totally disconnected (`normalizedInductionMap_surjective`). So the induction of a subquotient of a smooth
  representation `τ` is a subquotient of the induction of `τ`.
* Induction commutes with direct sums: with finite ones because it is additive, and with all direct sums if the quotient
  of `G(A)` by `P(A)` is compact (`normalizedInductionDirectSumEquiv`).
* Induction commutes with twists by smooth characters of `G(A)` (`normalizedInductionTwistEquiv` for the spaces of
  functions, `twistNormalizedIndIso` for the functor).

For a Borel subgroup over `F_v` and a character of the torus this is the principal series, see
`Functoriality.Local.ParabolicInduction`. The transitivity is in `Functoriality.Group.InductionInStages`. The file
`Functoriality.Group.InductionTransport` compares the inductions for isomorphic groups and for a base change, and
`Functoriality.Automorphic.ParabolicInduction` treats representations on spaces of functions on `M(𝔸)`.

Some results need that `0` is a limit of units of `A`, written `(𝓝[{a : A | IsUnit a}] 0).NeBot`. Then `δ_P` is trivial
on `N(A)`, so `δ_P ^ (1 / 2)` is a character of `M(A)`. The file `Functoriality.FunctionField.AdeleTopology` proves this
for fields with a topology that is not discrete, and for the ring of adeles.
-/

@[expose] public section

open CategoryTheory TauCeti Topology WithConv
open scoped NNReal TauCeti.PointTopology

namespace Functoriality

universe u v v' w

/-! ### Twists and smooth induction -/

section Twist

variable (R : Type u) [CommRing R] {H : Type v} [Group H] [TopologicalSpace H] {P : Subgroup H} {M : Type v'}
  [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

variable {R} in
/-- Multiplication by a smooth character `χ` maps the smooth functions that transform by `σ` to those that transform
by the twist of `σ` by `χ`. -/
private noncomputable def smulSmoothInduction [SeparatelyContinuousMul H] {V : Type*} [AddCommGroup V] [Module R V]
    {σ σ' : Representation R P V} {χ : H →* Rˣ} (hχ : IsSmoothCharacter χ)
    (h : ∀ (p : P) (x : V), σ' p x = χ p • σ p x) :
    (σ.coind P.subtype).smoothVectors.toSubmodule →ₗ[R] (σ'.coind P.subtype).smoothVectors.toSubmodule where
  toFun f := ⟨⟨fun g ↦ χ g • f.val.val g, Representation.mem_coindV.2 fun p g ↦ by
      rw [Representation.mem_coindV.1 f.val.property p g, h, map_mul, mul_smul, Units.smul_def (χ g),
        Units.smul_def (χ g), map_smul]
      rfl⟩, by
    obtain ⟨U, hU⟩ := Representation.mem_smoothVectors_iff_exists_openSubgroup.1 f.property
    refine Representation.mem_smoothVectors_iff_exists_openSubgroup.2
      ⟨U ⊓ ⟨χ.ker, isSmoothCharacter_iff.1 hχ⟩, fun u hu ↦ ?_⟩
    refine Subtype.ext (funext fun g ↦ ?_)
    have h₁ : f.val.val (g * u) = f.val.val g := congrFun (congrArg Subtype.val (hU hu.1)) g
    have h₂ : χ u = 1 := hu.2
    change χ (g * u) • f.val.val (g * u) = χ g • f.val.val g
    rw [h₁, map_mul, h₂, mul_one]⟩
  map_add' f f' := Subtype.ext <| Subtype.ext <| funext fun g ↦ smul_add _ _ _
  map_smul' c f := Subtype.ext <| Subtype.ext <| funext fun g ↦ smul_comm _ _ _

/-- The twist by a smooth character preserves addition of morphisms. -/
instance additive_twist {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) : (SmoothRep.twist.{w} ψ hψ).Additive where
  map_add {_ _ f f'} := ObjectProperty.hom_ext _ <| Rep.hom_ext <|
    map_add (Representation.IntertwiningMap.charTwistLinearEquiv ψ) f.hom.hom f'.hom.hom

/-- The twist by a smooth character is linear. -/
instance linear_twist {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) : (SmoothRep.twist.{w} ψ hψ).Linear R where
  map_smul f c := ObjectProperty.hom_ext _ <| Rep.hom_ext <|
    map_smul (Representation.IntertwiningMap.charTwistLinearEquiv ψ) c f.hom.hom

/-- The action of `p` on the inflation of a twist. -/
private theorem resFunctor_twist_apply (φ : P →ₜ* M) {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) {p : P} {c : Rˣ}
    (h : ψ (φ p) = c) (X : SmoothRep.{w} R M) (x : X.obj) :
    ((SmoothRep.resFunctor R φ).obj ((SmoothRep.twist ψ hψ).obj X)).obj.ρ p x =
      c • ((SmoothRep.resFunctor R φ).obj X).obj.ρ p x := by
  have h₁ := LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply φ ((SmoothRep.twist ψ hψ).obj X) p) x
  have h₂ := LinearMap.congr_fun (SmoothRep.resFunctor_obj_obj_ρ_apply φ X p) x
  refine h₁.trans ((Representation.charTwist_apply_apply ψ X.obj.ρ (φ p) x).trans ?_)
  rw [h, h₂]
  rfl

/-- The components of `twistParabolicIndIso`. -/
private noncomputable def twistParabolicIndIsoApp [SeparatelyContinuousMul H] (φ : P →ₜ* M) {χ : H →* Rˣ}
    (hχ : IsSmoothCharacter χ) {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ p : P, ψ (φ p) = χ p)
    (X : SmoothRep.{max v w} R M) :
    (SmoothRep.parabolicInd.{u, v, v', w} R P φ).obj ((SmoothRep.twist ψ hψ).obj X) ≅
      (SmoothRep.twist.{max v w} χ hχ).obj ((SmoothRep.parabolicInd.{u, v, v', w} R P φ).obj X) :=
  SmoothRep.mkIso
    { toLinearMap := smulSmoothInduction hχ.inv fun p x ↦
        eq_inv_smul_iff.2 (resFunctor_twist_apply R φ hψ (h p) X x).symm
      invFun := smulSmoothInduction hχ fun p x ↦ resFunctor_twist_apply R φ hψ (h p) X x
      left_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦ smul_inv_smul (χ g) _
      right_inv f := Subtype.ext <| Subtype.ext <| funext fun g ↦ inv_smul_smul (χ g) _ }
    fun g ↦ LinearMap.ext fun f ↦ by
      refine Eq.trans ?_ (Representation.charTwist_apply_apply χ ((SmoothRep.parabolicInd R P φ).obj X).obj.ρ g _).symm
      refine Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_
      change (χ x)⁻¹ • f.val.val (x * g) = χ g • (χ (x * g))⁻¹ • f.val.val (x * g)
      rw [smul_smul, map_mul, mul_inv_rev, mul_inv_cancel_left]

/-- **Parabolic induction commutes with twists.** Let `χ` be a smooth character of `H` and `ψ` a smooth character of
`M` such that `χ` is the inflation of `ψ` on `P`. Then the induction of the twist of `τ` by `ψ` is the twist by `χ` of
the induction of `τ`. The isomorphism maps `f` to `g ↦ χ(g)⁻¹ • f(g)`. -/
@[no_expose]
noncomputable def twistParabolicIndIso [SeparatelyContinuousMul H] (φ : P →ₜ* M) {χ : H →* Rˣ}
    (hχ : IsSmoothCharacter χ) {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ p : P, ψ (φ p) = χ p) :
    SmoothRep.twist.{max v w} ψ hψ ⋙ SmoothRep.parabolicInd.{u, v, v', w} R P φ ≅
      SmoothRep.parabolicInd.{u, v, v', w} R P φ ⋙ SmoothRep.twist.{max v w} χ hχ :=
  NatIso.ofComponents (twistParabolicIndIsoApp.{u, v, v', w} R φ hχ hψ h) fun {X Y} f ↦ by
    ext x
    refine Subtype.ext <| Subtype.ext <| funext fun g ↦ ?_
    let y := (twistParabolicIndIsoApp.{u, v, v', w} R φ hχ hψ h X).hom.hom.hom x
    -- both sides are `χ(g)⁻¹ • f (x g)`, where the twists do not change the maps
    have h₁ := SmoothRep.indFunctor_map_hom_hom_apply_val_val.{u, v, w}
      ((SmoothRep.resFunctor R φ).map ((SmoothRep.twist ψ hψ).map f)) x g
    have h₂ := SmoothRep.indFunctor_map_hom_hom_apply_val_val.{u, v, w} ((SmoothRep.resFunctor R φ).map f) y g
    have h₃ := congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv ψ f.hom.hom) (x.val.val g)
    have h₄ := congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv χ
      ((SmoothRep.parabolicInd.{u, v, v', w} R P φ).map f).hom.hom) y
    exact (congrArg ((χ g)⁻¹ • ·) (h₁.trans h₃)).trans <| (map_smul f.hom.hom _ _).symm.trans <|
      h₂.symm.trans (congrArg (fun y ↦ y.val.val g) h₄).symm

/-- The isomorphism `twistParabolicIndIso` maps `f` to `g ↦ χ(g)⁻¹ • f(g)`. -/
theorem twistParabolicIndIso_hom_app_apply [SeparatelyContinuousMul H] (φ : P →ₜ* M) {χ : H →* Rˣ}
    (hχ : IsSmoothCharacter χ) {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ p : P, ψ (φ p) = χ p)
    (X : SmoothRep.{max v w} R M)
    (f : ((SmoothRep.parabolicInd.{u, v, v', w} R P φ).obj ((SmoothRep.twist ψ hψ).obj X)).obj) (g : H) :
    (((twistParabolicIndIso.{u, v, v', w} R φ hχ hψ h).hom.app X).hom.hom f).val.val g = (χ g)⁻¹ • f.val.val g :=
  (rfl)

/-- The inverse of the isomorphism `twistParabolicIndIso` maps `f` to `g ↦ χ(g) • f(g)`. -/
theorem twistParabolicIndIso_inv_app_apply [SeparatelyContinuousMul H] (φ : P →ₜ* M) {χ : H →* Rˣ}
    (hχ : IsSmoothCharacter χ) {ψ : M →* Rˣ} (hψ : IsSmoothCharacter ψ) (h : ∀ p : P, ψ (φ p) = χ p)
    (X : SmoothRep.{max v w} R M)
    (f : ((SmoothRep.twist.{max v w} χ hχ).obj ((SmoothRep.parabolicInd.{u, v, v', w} R P φ).obj X)).obj) (g : H) :
    (((twistParabolicIndIso.{u, v, v', w} R φ hχ hψ h).inv.app X).hom.hom f).val.val g = χ g • f.val.val g :=
  (rfl)

end Twist

namespace ParabolicSubgroup

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} (P : ParabolicSubgroup G)
variable {A : Type} [CommRing A] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]

/-! ### The space of the induced representation -/

section Representation

variable [LocallyCompactSpace A] [T1Space A] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Normalized parabolic induction.** For a representation `τ` of `M(A)` on `V` this is the space of the functions
`f : G(A) → V` that are smooth, that is, right invariant under an open subgroup, and satisfy
`f (p * g) = δ_P(p) ^ (1 / 2) • τ(p̄) (f g)` for `p ∈ P(A)` with image `p̄` in `M(A)`. The group `G(A)` acts by right
translation. -/
noncomputable def normalizedInduction (τ : Representation ℂ (Points P.levi A) V) :
    Subrepresentation (Representation.rightRegular ℂ (Points G A) V) where
  toSubmodule :=
    { carrier := {f | f ∈ (Representation.rightRegular ℂ (Points G A) V).smoothVectors.toSubmodule ∧
        ∀ (p : P.points A) (g : Points G A),
          f (p * g) = (Real.sqrt (P.modulus A p) : ℂ) • τ (P.toLeviGroup A p) (f g)}
      add_mem' := fun {f f'} hf hf' ↦ ⟨add_mem hf.1 hf'.1, fun p g ↦ by
        rw [Pi.add_apply, Pi.add_apply, hf.2, hf'.2, map_add, smul_add]⟩
      zero_mem' := ⟨zero_mem _, fun p g ↦ by simp⟩
      smul_mem' := fun c f hf ↦ ⟨Submodule.smul_mem _ c hf.1, fun p g ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, hf.2, map_smul, smul_comm]⟩ }
  apply_mem_toSubmodule g f hf := ⟨Representation.apply_mem_smoothVectors hf.1 g, fun p x ↦ by
    rw [Representation.rightRegular_apply, Representation.rightRegular_apply, mul_assoc, hf.2]⟩

variable {P} {τ : Representation ℂ (Points P.levi A) V}

/-- The definition of the space of the induced representation: right invariance under an open subgroup, and the
transformation rule under `P(A)`. -/
theorem mem_normalizedInduction_iff {f : Points G A → V} : f ∈ P.normalizedInduction τ ↔
    (∃ U : OpenSubgroup (Points G A), ∀ u ∈ U, ∀ g, f (g * u) = f g) ∧
      ∀ (p : P.points A) (g : Points G A),
        f (p * g) = (Real.sqrt (P.modulus A p) : ℂ) • τ (P.toLeviGroup A p) (f g) := by
  refine and_congr_left fun _ ↦ Representation.mem_smoothVectors_iff_exists_openSubgroup.trans ?_
  exact exists_congr fun U ↦ forall₂_congr fun u _ ↦ funext_iff.trans <| forall_congr' fun g ↦ by
    rw [Representation.rightRegular_apply]

/-- The transformation rule for the functions of the induced representation. -/
theorem apply_mul_of_mem_normalizedInduction {f : Points G A → V} (hf : f ∈ P.normalizedInduction τ) (p : P.points A)
    (g : Points G A) : f (p * g) = (Real.sqrt (P.modulus A p) : ℂ) • τ (P.toLeviGroup A p) (f g) :=
  hf.2 p g

/-- The functions of the induced representation are left invariant under `N(A)`, if `0` is a limit of units of `A`. -/
theorem apply_unipotent_mul_of_mem_normalizedInduction [(𝓝[{a : A | IsUnit a}] 0).NeBot] {f : Points G A → V}
    (hf : f ∈ P.normalizedInduction τ) {n : Points G A} (hn : n ∈ P.unipotentPoints A) (g : Points G A) :
    f (n * g) = f g := by
  have h := hf.2 ⟨n, P.unipotentPoints_le_points A hn⟩ g
  rw [P.modulus_eq_one_of_mem_unipotentPoints hn, (P.toLeviGroup_eq_one_iff).2 hn] at h
  simpa using h

/-- On `M(A)` the functions transform by `δ_P ^ (1 / 2) • τ`. -/
theorem apply_levi_mul_of_mem_normalizedInduction {f : Points G A → V} (hf : f ∈ P.normalizedInduction τ)
    (m : Points P.levi A) (g : Points G A) :
    f (P.ofLeviGroup A m * g) = (Real.sqrt (P.leviModulus A m) : ℂ) • τ m (f g) := by
  rw [hf.2, toLeviGroup_ofLeviGroup, leviModulus_apply]

variable (P τ) in
/-- The induced representation is smooth. -/
instance isSmooth_normalizedInduction : (P.normalizedInduction τ).toRepresentation.IsSmooth :=
  Representation.le_smoothVectors_iff.1 fun _ hf ↦ hf.1

variable (P τ) in
/-- **Normalized parabolic induction preserves admissible representations**, if the quotient of `G(A)` by `P(A)` is
compact. For the completions `A = F_v` and for the ring of adeles `A = 𝔸` the quotient is compact if `G` is connected
and reductive, since then the variety `G / P` is projective. Neither this project nor TauCeti has a proof of that, so
it is a hypothesis here. -/
theorem isAdmissible_normalizedInduction [CompactSpace (Points G A ⧸ P.points A)] [τ.IsAdmissible] :
    (P.normalizedInduction τ).toRepresentation.IsAdmissible := by
  refine ⟨fun U hU ↦ ?_⟩
  -- representatives `r q` of the finitely many double cosets of `P(A)` and `U`
  have := (P.points A).finite_doubleCoset_of_compactSpace_quotient U U.isOpen
  let r (q : DoubleCoset.Quotient (P.points A : Set (Points G A)) (U : Subgroup (Points G A))) : Points G A := q.out
  -- the compact open subgroups `K q = P(A) ∩ r U r⁻¹` of `P(A)`, and their images `W q` in `M(A)`
  let K (q) : Subgroup (P.points A) :=
    ((U : Subgroup (Points G A)).comap (MulAut.conj (r q)⁻¹).toMonoidHom).comap (P.points A).subtype
  have hc (q) : Continuous fun x : Points G A ↦ (r q)⁻¹ * x * ((r q)⁻¹)⁻¹ := by fun_prop
  have hKo (q) : IsOpen (K q : Set (P.points A)) := U.isOpen.preimage ((hc q).comp continuous_subtypeVal)
  have hKc (q) : IsCompact (K q : Set (P.points A)) := by
    refine (P.isClosed_points A).isClosedEmbedding_subtypeVal.isCompact_preimage ?_
    convert hU.image (f := fun x ↦ r q * x * (r q)⁻¹) (by fun_prop)
    ext x
    exact ⟨fun hx ↦ ⟨_, hx, by simp [mul_assoc]⟩, by rintro ⟨u, hu, rfl⟩; simpa [mul_assoc] using hu⟩
  let W (q) : OpenSubgroup (Points P.levi A) :=
    ⟨(K q).map (P.toLeviGroup A), (P.isOpenQuotientMap_toLeviGroup A).isOpenMap _ (hKo q)⟩
  have hW (q) : IsCompact (W q : Set (Points P.levi A)) := (hKc q).image (P.continuous_toLeviGroup A)
  have hfin (q) := Representation.IsAdmissible.finite_invariants (ρ := τ) (W q) (hW q)
  -- a function that is invariant under `U` is determined by its values at the `r q`, which are invariant under `W q`
  let I := Representation.invariants
    ((P.normalizedInduction τ).toRepresentation.comp (U : Subgroup (Points G A)).subtype)
  have hI (f : I) (g : Points G A) {u} (hu : u ∈ U) : f.val.val (g * u) = f.val.val g :=
    (Representation.rightRegular_apply u f.val.val g).symm.trans <|
      congrFun (congrArg Subtype.val (f.property ⟨u, hu⟩)) g
  have hinv (f : I) (q) :
      f.val.val (r q) ∈ Representation.invariants (τ.comp (W q : Subgroup (Points P.levi A)).subtype) := by
    rintro ⟨_, p, hp, rfl⟩
    have hp' : (r q)⁻¹ * (p : Points G A) * (r q)⁻¹⁻¹ ∈ U := hp
    have h₁ := apply_mul_of_mem_normalizedInduction f.val.property p (r q)
    rw [P.modulus_eq_one_of_isCompact (hKc q) hp, show (p : Points G A) * r q = r q * ((r q)⁻¹ * p * (r q)⁻¹⁻¹) by
      simp [mul_assoc], hI f _ hp'] at h₁
    simpa using h₁.symm
  let ev : I →ₗ[ℂ] ∀ q, Representation.invariants (τ.comp (W q : Subgroup (Points P.levi A)).subtype) :=
    { toFun := fun f q ↦ ⟨f.val.val (r q), hinv f q⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective ev fun f f' h ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦ ?_
  obtain ⟨p, hp, u, hu, hg⟩ := DoubleCoset.mk_out_eq_mul (P.points A) (U : Subgroup (Points G A)) g
  have hg' : g = (⟨p, hp⟩⁻¹ : P.points A) * r (DoubleCoset.mk _ _ g) * u⁻¹ := by
    simp [r, hg, mul_assoc]
  rw [hg', hI f _ (inv_mem hu), hI f' _ (inv_mem hu), apply_mul_of_mem_normalizedInduction f.val.property,
    apply_mul_of_mem_normalizedInduction f'.val.property]
  exact congrArg _ (congrArg _ (congrArg Subtype.val (congrFun h _)))

end Representation

/-! ### Functoriality and direct sums -/

section Map

variable [LocallyCompactSpace A] [T1Space A] {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup V''] [Module ℂ V''] {τ : Representation ℂ (Points P.levi A) V}
  {τ' : Representation ℂ (Points P.levi A) V'} {τ'' : Representation ℂ (Points P.levi A) V''}

/-- An intertwining map `φ` from `τ` to `τ'` gives the intertwining map `f ↦ φ ∘ f` between the induced
representations. -/
noncomputable def normalizedInductionMap (φ : τ.IntertwiningMap τ') :
    (P.normalizedInduction τ).toRepresentation.IntertwiningMap (P.normalizedInduction τ').toRepresentation where
  toLinearMap := (LinearMap.compLeft φ.toLinearMap (Points G A)).restrict fun f hf ↦ by
    obtain ⟨⟨U, hU⟩, h⟩ := mem_normalizedInduction_iff.1 hf
    refine mem_normalizedInduction_iff.2 ⟨⟨U, fun u hu g ↦ congrArg φ (hU u hu g)⟩, fun p g ↦ ?_⟩
    exact (congrArg φ (h p g)).trans ((map_smul φ _ _).trans (congrArg _ (φ.isIntertwining _ _ _ _)))
  isIntertwining' x := by
    ext f g
    simp

variable {P}

/-- The value of `normalizedInductionMap φ f` at `g` is `φ (f g)`. -/
@[simp]
theorem coe_normalizedInductionMap_apply (φ : τ.IntertwiningMap τ') (f : (P.normalizedInduction τ).toSubmodule)
    (g : Points G A) : (P.normalizedInductionMap φ f).val g = φ (f.val g) :=
  rfl

/-- Induction maps the identity to the identity. -/
theorem normalizedInductionMap_id :
    P.normalizedInductionMap (.id τ) = .id (P.normalizedInduction τ).toRepresentation :=
  rfl

/-- Induction is compatible with the composition of intertwining maps. -/
theorem normalizedInductionMap_comp (ψ : τ'.IntertwiningMap τ'') (φ : τ.IntertwiningMap τ') :
    P.normalizedInductionMap (ψ.comp φ) = (P.normalizedInductionMap ψ).comp (P.normalizedInductionMap φ) :=
  rfl

/-- If `τ` is a subrepresentation of `τ'`, then the induction of `τ` is a subrepresentation of the induction of `τ'`. -/
theorem normalizedInductionMap_injective {φ : τ.IntertwiningMap τ'} (h : Function.Injective φ) :
    Function.Injective (P.normalizedInductionMap φ) := fun _ _ hf ↦
  Subtype.ext <| funext fun g ↦ h (congrFun (congrArg Subtype.val hf) g)

variable (P) in
/-- Isomorphic representations have isomorphic inductions. The isomorphism maps `f` to `e ∘ f`. -/
noncomputable def normalizedInductionCongr (e : τ.Equiv τ') :
    (P.normalizedInduction τ).toRepresentation.Equiv (P.normalizedInduction τ').toRepresentation :=
  .mk
    { P.normalizedInductionMap e.toIntertwiningMap with
      invFun := P.normalizedInductionMap e.symm.toIntertwiningMap
      left_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ e.symm_apply_apply _
      right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ e.apply_symm_apply _ }
    (P.normalizedInductionMap e.toIntertwiningMap).isIntertwining'

/-- The value of `normalizedInductionCongr e f` at `g` is `e (f g)`. -/
@[simp]
theorem coe_normalizedInductionCongr_apply (e : τ.Equiv τ') (f : (P.normalizedInduction τ).toSubmodule)
    (g : Points G A) : (P.normalizedInductionCongr e f).val g = e (f.val g) :=
  rfl

/-- The inverse of `normalizedInductionCongr e` is given by the inverse of `e`. -/
@[simp]
theorem normalizedInductionCongr_symm (e : τ.Equiv τ') :
    (P.normalizedInductionCongr e).symm = P.normalizedInductionCongr e.symm :=
  rfl

variable (P τ) in
/-- The representation `δ_P ^ (1 / 2) • τ` of `P(A)`, from which the induction of `τ` is formed. -/
private noncomputable def inflation : Representation ℂ (P.points A) V :=
  .charTwist (P.sqrtModulus A) (τ.comp (P.toLeviGroup A))

/-- The action of `p` on `inflation`. -/
private theorem inflation_apply (p : P.points A) (x : V) :
    P.inflation τ p x = (Real.sqrt (P.modulus A p) : ℂ) • τ (P.toLeviGroup A p) x := by
  rw [← coe_sqrtModulus_apply]
  exact Representation.charTwist_apply_apply _ _ _ _

/-- The induced representation consists of the smooth vectors of the coinduction of `inflation`. -/
private theorem coe_mem_normalizedInduction_iff {f : (P.inflation τ).coindV (P.points A).subtype} :
    f.val ∈ P.normalizedInduction τ ↔ f ∈ ((P.inflation τ).coind (P.points A).subtype).smoothVectors := by
  rw [mem_normalizedInduction_iff, Representation.mem_smoothVectors_iff_exists_openSubgroup]
  refine ⟨fun h ↦ h.1.imp fun _ hU u hu ↦ Subtype.ext (funext (hU u hu)), fun h ↦ ⟨h.imp fun _ hU _ hu g ↦
    congrFun (congrArg Subtype.val (hU hu)) g, fun p g ↦ ?_⟩⟩
  exact (Representation.mem_coindV.1 f.2 p g).trans (inflation_apply p _)

/-- **Induction preserves surjective maps** between smooth representations, if `A` is totally disconnected. Together
with `normalizedInductionMap_injective` this shows that the induction of a subquotient of `τ` is a subquotient of the
induction of `τ`. -/
theorem normalizedInductionMap_surjective [TotallyDisconnectedSpace A] [τ.IsSmooth] {φ : τ.IntertwiningMap τ'}
    (hφ : Function.Surjective φ) : Function.Surjective (P.normalizedInductionMap φ) := by
  intro f
  have := Representation.IsSmooth.comp (ρ := τ) (P.continuous_toLeviGroup A)
  have : (P.inflation τ).IsSmooth := (P.isSmoothCharacter_sqrtModulus A).isSmooth_charTwist _
  -- `φ` as a map between the representations of `P(A)`, and `f` as an element of the coinduction
  let ψ : (P.inflation τ).IntertwiningMap (P.inflation τ') := ⟨φ.toLinearMap, fun p ↦ LinearMap.ext fun x ↦
    (congrArg φ (inflation_apply p x)).trans <| (map_smul φ _ _).trans <|
      (congrArg _ (φ.isIntertwining _ _ _ _)).trans (inflation_apply p _).symm⟩
  let f' : (P.inflation τ').coindV (P.points A).subtype := ⟨f.val, Representation.mem_coindV.2 fun p g ↦
    (apply_mul_of_mem_normalizedInduction f.2 p g).trans (inflation_apply p _).symm⟩
  have hf' : f' ∈ ((P.inflation τ').coind (P.points A).subtype).smoothVectors := coe_mem_normalizedInduction_iff.1 f.2
  obtain ⟨F, hF, h⟩ := Representation.exists_mem_smoothVectors_coind_forall_apply_eq_of_hasUnitProOrder
    (P.isClosed_points A) (fun U hU ↦ have := isCompact_iff_compactSpace.1 hU; hasUnitProOrder_complex U) ψ hf'
    fun g ↦ hφ (f'.val g)
  exact ⟨⟨F.val, coe_mem_normalizedInduction_iff.2 hF⟩, Subtype.ext (funext h)⟩

end Map

section DirectSum

open DirectSum

variable [LocallyCompactSpace A] [T1Space A] {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] (τ : ∀ i, Representation ℂ (Points P.levi A) (V i))

/-- An element of the direct sum of the induced representations, as a function with values in the direct sum. -/
private noncomputable def directSumToFun :
    (⨁ i, (P.normalizedInduction (τ i)).toSubmodule) →ₗ[ℂ] (Points G A → ⨁ i, V i) :=
  LinearMap.pi fun g ↦ DirectSum.lmap fun i ↦ (LinearMap.proj g).comp (P.normalizedInduction (τ i)).toSubmodule.subtype

/-- The components of `directSumToFun`. -/
private theorem directSumToFun_apply (x : ⨁ i, (P.normalizedInduction (τ i)).toSubmodule) (g : Points G A) (i : ι) :
    P.directSumToFun τ x g i = (x i).val g :=
  DirectSum.lmap_apply _ x i

/-- The functions `directSumToFun` belong to the induction of the direct sum. -/
private theorem directSumToFun_mem (x : ⨁ i, (P.normalizedInduction (τ i)).toSubmodule) :
    P.directSumToFun τ x ∈ (P.normalizedInduction (Representation.directSum τ)).toSubmodule := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact map_zero (P.directSumToFun τ) ▸ Submodule.zero_mem _
  | of j f =>
    have h (g : Points G A) :
        P.directSumToFun τ (DirectSum.of _ j f) g = (P.normalizedInductionMap (.lof τ j) f).val g := by
      rw [coe_normalizedInductionMap_apply, Representation.IntertwiningMap.lof_apply]
      exact DirectSum.lmap_lof (fun i ↦ (LinearMap.proj g).comp (P.normalizedInduction (τ i)).toSubmodule.subtype) j f
    exact funext h ▸ (P.normalizedInductionMap (.lof τ j) f).2
  | add x y hx hy => exact map_add (P.directSumToFun τ) x y ▸ Submodule.add_mem _ hx hy

/-- The intertwining map from the direct sum of the induced representations to the induction of the direct sum. -/
private noncomputable def directSumMap :
    (Representation.directSum fun i ↦ (P.normalizedInduction (τ i)).toRepresentation).IntertwiningMap
      (P.normalizedInduction (Representation.directSum τ)).toRepresentation where
  toLinearMap := (P.directSumToFun τ).codRestrict _ (P.directSumToFun_mem τ)
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| funext fun h ↦ DFinsupp.ext fun i ↦ by
    refine (P.directSumToFun_apply τ _ h i).trans ?_
    simpa [Representation.directSum_apply] using (P.directSumToFun_apply τ x (h * g) i).symm

/-- The components of a function in the induction of a direct sum belong to the induced representations. -/
private theorem component_mem {f : Points G A → ⨁ i, V i}
    (hf : f ∈ P.normalizedInduction (Representation.directSum τ)) (i : ι) :
    (fun g ↦ f g i) ∈ P.normalizedInduction (τ i) := by
  obtain ⟨⟨U, hU⟩, h⟩ := mem_normalizedInduction_iff.1 hf
  refine mem_normalizedInduction_iff.2 ⟨⟨U, fun u hu g ↦ by rw [hU u hu]⟩, fun p g ↦ ?_⟩
  rw [h, DirectSum.smul_apply, Representation.directSum_apply, DirectSum.lmap_apply]

variable [CompactSpace (Points G A ⧸ P.points A)]

/-- Only finitely many components of a function in the induction of a direct sum are not zero. -/
private theorem finite_setOf_exists_apply_ne_zero {f : Points G A → ⨁ i, V i}
    (hf : f ∈ P.normalizedInduction (Representation.directSum τ)) : {i | ∃ g, f g i ≠ 0}.Finite := by
  classical
  -- the components are determined by the values at representatives `r q` of the finitely many double cosets
  obtain ⟨⟨U, hU⟩, h⟩ := mem_normalizedInduction_iff.1 hf
  have := (P.points A).finite_doubleCoset_of_compactSpace_quotient U U.isOpen
  let r (q : DoubleCoset.Quotient (P.points A : Set (Points G A)) (U : Subgroup (Points G A))) : Points G A := q.out
  refine (Set.finite_iUnion fun q ↦ DFinsupp.finite_support (f (r q))).subset ?_
  rintro i ⟨g, hg⟩
  refine Set.mem_iUnion.2 ⟨DoubleCoset.mk _ _ g, fun h₀ ↦ hg ?_⟩
  obtain ⟨p, hp, u, hu, hgu⟩ := DoubleCoset.mk_out_eq_mul (P.points A) (U : Subgroup (Points G A)) g
  have hg' : g = (⟨p, hp⟩⁻¹ : P.points A) * (r (DoubleCoset.mk _ _ g) * u⁻¹) := by
    simp [r, hgu, mul_assoc]
  rw [hg', h, hU _ (inv_mem hu), DirectSum.smul_apply, Representation.directSum_apply, DirectSum.lmap_apply, h₀,
    map_zero, smul_zero]

/-- The map `directSumMap` is bijective. -/
private theorem bijective_directSumMap : Function.Bijective (P.directSumMap τ : _ → _) := by
  classical
  refine ⟨fun x y h ↦ DFinsupp.ext fun i ↦ Subtype.ext <| funext fun g ↦ ?_, fun f ↦ ?_⟩
  · refine (P.directSumToFun_apply τ x g i).symm.trans (Eq.trans ?_ (P.directSumToFun_apply τ y g i))
    exact congrArg (fun f ↦ f.val g i) h
  · have hS := P.finite_setOf_exists_apply_ne_zero τ f.2
    refine ⟨DirectSum.mk _ hS.toFinset fun i ↦ ⟨_, P.component_mem τ f.2 i⟩, ?_⟩
    refine Subtype.ext <| funext fun g ↦ DFinsupp.ext fun i ↦ (P.directSumToFun_apply τ _ g i).trans ?_
    by_cases hi : i ∈ hS.toFinset
    · rw [DirectSum.mk_apply_of_mem hi]
    · rw [DirectSum.mk_apply_of_notMem hi]
      by_contra hne
      exact hi (hS.mem_toFinset.2 ⟨g, Ne.symm hne⟩)

/-- **Normalized parabolic induction commutes with direct sums**, if the quotient of `G(A)` by `P(A)` is compact. The
index set may be infinite. See `isAdmissible_normalizedInduction` for the compactness. -/
@[no_expose]
noncomputable def normalizedInductionDirectSumEquiv :
    (Representation.directSum fun i ↦ (P.normalizedInduction (τ i)).toRepresentation).Equiv
      (P.normalizedInduction (Representation.directSum τ)).toRepresentation :=
  (P.directSumMap τ).ofBijective (P.bijective_directSumMap τ)

variable {P} in
/-- The component `i` of the function that belongs to the element `x` of the direct sum is the function `x i`. -/
theorem normalizedInductionDirectSumEquiv_apply (x : ⨁ i, (P.normalizedInduction (τ i)).toSubmodule)
    (g : Points G A) (i : ι) : (P.normalizedInductionDirectSumEquiv τ x).val g i = (x i).val g :=
  P.directSumToFun_apply τ x g i

end DirectSum

/-! ### Twists by characters of `G(A)` -/

section Twist

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The restriction to `M(A)` of a character of `G(A)`. -/
noncomputable def leviRestrict {X : Type*} [MulOneClass X] (χ : Points G A →* X) : Points P.levi A →* X :=
  (χ.comp (P.points A).subtype).comp (P.ofLeviGroup A)

omit [IsTopologicalRing A] in
/-- The restriction to `M(A)` of a smooth character of `G(A)` is smooth. -/
theorem isSmoothCharacter_leviRestrict {R : Type*} [CommMonoid R] {χ : Points G A →* Rˣ} (hχ : IsSmoothCharacter χ) :
    IsSmoothCharacter (P.leviRestrict χ) :=
  (hχ.comp continuous_subtypeVal).comp (P.continuous_ofLeviGroup A)

variable [LocallyCompactSpace A] [T1Space A] [(𝓝[{a : A | IsUnit a}] 0).NeBot] {V : Type*} [AddCommGroup V]
  [Module ℂ V]

variable {P} in
/-- Multiplication by a smooth character `χ` of `G(A)` maps the functions in the induction of `τ` to functions in the
induction of the twist `τ'` of `τ` by the restriction of `χ` to `M(A)`. -/
private theorem smul_mem_normalizedInduction {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    {τ τ' : Representation ℂ (Points P.levi A) V} (h : ∀ m x, τ' m x = (P.leviRestrict χ m : ℂ) • τ m x)
    {f : Points G A → V} (hf : f ∈ P.normalizedInduction τ) :
    (fun g ↦ (χ g : ℂ) • f g) ∈ P.normalizedInduction τ' := by
  obtain ⟨⟨U, hU⟩, hf⟩ := mem_normalizedInduction_iff.1 hf
  refine mem_normalizedInduction_iff.2 ⟨⟨U ⊓ ⟨χ.ker, isSmoothCharacter_iff.1 hχ⟩, fun u hu g ↦ ?_⟩, fun p g ↦ ?_⟩
  · rw [hU u hu.1, map_mul, show χ u = 1 from hu.2, mul_one]
  · have h₁ : P.leviRestrict χ (P.toLeviGroup A p) = χ p :=
      (hχ.comp continuous_subtypeVal).map_ofLeviGroup_toLeviGroup p
    rw [hf, h, h₁, map_smul, map_mul, Units.val_mul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

variable (τ : Representation ℂ (Points P.levi A) V)

/-- **Normalized parabolic induction commutes with twists.** Let `χ` be a smooth character of `G(A)`. The induction of
the twist of `τ` by the restriction of `χ` to `M(A)` is the twist by `χ` of the induction of `τ`. The equivalence maps
`f` to `g ↦ χ(g)⁻¹ • f(g)`. The version for the functor `normalizedInd` is `twistNormalizedIndIso`. -/
noncomputable def normalizedInductionTwistEquiv {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    (P.normalizedInduction (.charTwist (P.leviRestrict χ) τ)).toRepresentation.Equiv
      (.charTwist χ (P.normalizedInduction τ).toRepresentation) :=
  .mk
    { toFun := fun f ↦ ⟨fun g ↦ (χ g)⁻¹ • f.val g, by
        refine smul_mem_normalizedInduction hχ.inv (fun m x ↦ ?_) f.2
        rw [Representation.charTwist_apply_apply]
        exact (inv_smul_smul (P.leviRestrict χ m) (τ m x)).symm⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_comm _ _ _
      invFun := fun f ↦ ⟨fun g ↦ χ g • f.val g, by
        exact smul_mem_normalizedInduction hχ (Representation.charTwist_apply_apply _ τ) f.2⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun g ↦ smul_inv_smul (χ g) _
      right_inv := fun f ↦ Subtype.ext <| funext fun g ↦ inv_smul_smul (χ g) _ }
    fun g ↦ LinearMap.ext fun f ↦ by
      refine Eq.trans ?_ (Representation.charTwist_apply_apply χ (P.normalizedInduction τ).toRepresentation g _).symm
      refine Subtype.ext <| funext fun x ↦ ?_
      have h₁ := Representation.rightRegular_apply (k := ℂ) g f.val x
      have h₂ := Representation.rightRegular_apply (k := ℂ) g (fun y ↦ (χ y)⁻¹ • f.val y) x
      refine (congrArg ((χ x)⁻¹ • ·) h₁).trans (Eq.trans ?_ (congrArg (χ g • ·) h₂).symm)
      change (χ x)⁻¹ • f.val (x * g) = χ g • (χ (x * g))⁻¹ • f.val (x * g)
      rw [smul_smul, map_mul, mul_inv_rev, mul_inv_cancel_left]

/-- The equivalence `normalizedInductionTwistEquiv` maps `f` to `g ↦ χ(g)⁻¹ • f(g)`. -/
@[simp]
theorem coe_normalizedInductionTwistEquiv_apply {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (f : P.normalizedInduction (.charTwist (P.leviRestrict χ) τ)) (g : Points G A) :
    (P.normalizedInductionTwistEquiv τ hχ f).val g = (χ g)⁻¹ • f.val g :=
  rfl

/-- The inverse of the equivalence `normalizedInductionTwistEquiv` maps `f` to `g ↦ χ(g) • f(g)`. -/
@[simp]
theorem coe_normalizedInductionTwistEquiv_symm_apply {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (f : P.normalizedInduction τ) (g : Points G A) :
    ((P.normalizedInductionTwistEquiv τ hχ).symm f).val g = χ g • f.val g :=
  rfl

end Twist

/-! ### The functor -/

section Functor

variable (A) in
/-- The projection from `P(A)` onto `M(A)` as a continuous homomorphism. -/
noncomputable def continuousToLeviGroup : P.points A →ₜ* Points P.levi A :=
  ⟨P.toLeviGroup A, P.continuous_toLeviGroup A⟩

omit [IsTopologicalRing A] in
/-- The continuous homomorphism `continuousToLeviGroup` is `toLeviGroup`. -/
@[simp]
theorem continuousToLeviGroup_apply (p : P.points A) : P.continuousToLeviGroup A p = P.toLeviGroup A p :=
  rfl

variable [LocallyCompactSpace A] [T1Space A] [TotallyDisconnectedSpace A]

variable (A) in
/-- **Normalized parabolic induction as a functor** on smooth representations, for a totally disconnected algebra `A`:
the twist by `δ_P ^ (1 / 2)`, followed by TauCeti's smooth induction from `P(A)` to `G(A)`. Its values are the
representations `normalizedInduction` (`normalizedIndEquiv`). -/
-- An abbreviation, so that the lemmas and instances for `parabolicInd` and `twist` apply.
noncomputable abbrev normalizedInd : SmoothRep.{w} ℂ (Points P.levi A) ⥤ SmoothRep.{w} ℂ (Points G A) :=
  SmoothRep.twist (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A) ⋙
    SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A)

variable (A) in
/-- Normalized parabolic induction preserves addition of morphisms. So it preserves finite direct sums. -/
instance additive_normalizedInd : (P.normalizedInd A : SmoothRep.{w} ℂ _ ⥤ _).Additive :=
  inferInstance

variable (A) in
/-- Normalized parabolic induction is linear. -/
instance linear_normalizedInd : (P.normalizedInd A : SmoothRep.{w} ℂ _ ⥤ _).Linear ℂ :=
  inferInstance

variable (A) in
/-- **Normalized parabolic induction is exact.** Over `ℂ` this does not need that the quotient of `G(A)` by `P(A)` is
compact. -/
instance preservesHomology_normalizedInd : (P.normalizedInd A : SmoothRep.{w} ℂ _ ⥤ _).PreservesHomology := by
  have h₁ := SmoothRep.preservesHomology_indFunctor_of_hasUnitProOrder.{0, 0, w} (A := ℂ) (P.isClosed_points A)
    fun U hU ↦ by
      have : CompactSpace U := isCompact_iff_compactSpace.1 hU
      exact hasUnitProOrder_complex U
  have h₂ := Functor.preservesHomology_comp (SmoothRep.resFunctor.{w} ℂ (P.continuousToLeviGroup A))
    (SmoothRep.indFunctor.{0, 0, w} ℂ (P.points A))
  exact Functor.preservesHomology_comp _ _

variable {P} in
/-- A morphism `φ` acts on the induced representations by `f ↦ φ ∘ f`. -/
theorem normalizedInd_map_hom_hom_apply {X Y : SmoothRep.{w} ℂ (Points P.levi A)} (φ : X ⟶ Y)
    (f : ((P.normalizedInd A).obj X).obj) (g : Points G A) :
    (((P.normalizedInd A).map φ).hom.hom f).val.val g = φ.hom.hom (f.val.val g) :=
  (SmoothRep.indFunctor_map_hom_hom_apply_val_val.{0, 0, w} ((SmoothRep.resFunctor ℂ (P.continuousToLeviGroup A)).map
    ((SmoothRep.twist (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A)).map φ)) f g).trans <|
    congrFun (Representation.IntertwiningMap.coe_charTwistLinearEquiv (P.leviSqrtModulus A) φ.hom.hom) (f.val.val g)

variable [(𝓝[{a : A | IsUnit a}] 0).NeBot]

variable {P} in
/-- The action of `P(A)` on the representation from which `normalizedInd` is induced. -/
private theorem resFunctor_twist_leviSqrtModulus_apply (X : SmoothRep.{w} ℂ (Points P.levi A)) (p : P.points A)
    (x : X.obj) :
    ((SmoothRep.resFunctor ℂ (P.continuousToLeviGroup A)).obj ((SmoothRep.twist (P.leviSqrtModulus A)
      (P.isSmoothCharacter_leviSqrtModulus A)).obj X)).obj.ρ p x =
        (Real.sqrt (P.modulus A p) : ℂ) • X.obj.ρ (P.toLeviGroup A p) x := by
  refine (resFunctor_twist_apply ℂ (P.continuousToLeviGroup A) (P.isSmoothCharacter_leviSqrtModulus A)
    (P.leviSqrtModulus_toLeviGroup p) X x).trans ?_
  exact congrArg (· • X.obj.ρ (P.toLeviGroup A p) x) (P.coe_sqrtModulus_apply p)

variable {P} in
/-- The vectors of the normalized induction of `X` are functions with
`f (p * g) = δ_P(p) ^ (1 / 2) • X(p̄) (f g)`. -/
theorem normalizedInd_obj_apply_mul (X : SmoothRep.{w} ℂ (Points P.levi A)) (f : ((P.normalizedInd A).obj X).obj)
    (p : P.points A) (g : Points G A) :
    f.val.val (p * g) = (Real.sqrt (P.modulus A p) : ℂ) • X.obj.ρ (P.toLeviGroup A p) (f.val.val g) :=
  (Representation.mem_coindV.1 f.val.property p g).trans (resFunctor_twist_leviSqrtModulus_apply X p _)

variable (A) in
/-- **The two forms of normalized parabolic induction agree.** The value of the functor `normalizedInd` at `X`, which
comes from TauCeti's `parabolicInd`, is the representation `normalizedInduction` on the space of all smooth functions
that transform on the left by `δ_P ^ (1 / 2) • X`. The equivalence is the identity on functions. -/
@[no_expose]
noncomputable def normalizedIndEquiv (X : SmoothRep.{w} ℂ (Points P.levi A)) :
    ((P.normalizedInd A).obj X).obj.ρ.Equiv (P.normalizedInduction X.obj.ρ).toRepresentation :=
  .mk
    { toFun := fun f ↦ ⟨f.val.val, mem_normalizedInduction_iff.2
        ⟨(Representation.mem_smoothVectors_iff_exists_openSubgroup.1 f.property).imp fun _ hU _ hu g ↦
          congrFun (congrArg Subtype.val (hU hu)) g, normalizedInd_obj_apply_mul X f⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨⟨f.val, Representation.mem_coindV.2 fun p g ↦
          (apply_mul_of_mem_normalizedInduction f.property p g).trans
            (resFunctor_twist_leviSqrtModulus_apply X p _).symm⟩,
        Representation.mem_smoothVectors_iff_exists_openSubgroup.2 <|
          (mem_normalizedInduction_iff.1 f.property).1.imp fun _ hU u hu ↦ Subtype.ext (funext (hU u hu))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    fun x ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ (Representation.rightRegular_apply x f.val.val g).symm

variable {P} in
/-- The equivalence `normalizedIndEquiv` is the identity on functions. -/
theorem coe_normalizedIndEquiv_apply (X : SmoothRep.{w} ℂ (Points P.levi A))
    (f : ((P.normalizedInd A).obj X).obj) : (P.normalizedIndEquiv A X f : Points G A → X.obj) = f.val.val :=
  (rfl)

variable {P} in
/-- The inverse of the equivalence `normalizedIndEquiv` is the identity on functions. -/
theorem coe_normalizedIndEquiv_symm_apply (X : SmoothRep.{w} ℂ (Points P.levi A))
    (f : P.normalizedInduction X.obj.ρ) : ((P.normalizedIndEquiv A X).symm f).val.val = f.val :=
  (rfl)

variable (A) in
/-- Normalized parabolic induction preserves admissible representations, if the quotient of `G(A)` by `P(A)` is compact.
See `isAdmissible_normalizedInduction` for this hypothesis. -/
theorem isAdmissible_normalizedInd [CompactSpace (Points G A ⧸ P.points A)] (X : SmoothRep.{w} ℂ (Points P.levi A))
    [X.obj.ρ.IsAdmissible] : ((P.normalizedInd A).obj X).obj.ρ.IsAdmissible :=
  (P.normalizedIndEquiv A X).isAdmissible_iff.2 (P.isAdmissible_normalizedInduction X.obj.ρ)

/-- The twists by `ψ` and by `δ_P ^ (1 / 2)` on `M(A)` commute. -/
private noncomputable def twistCompTwistLeviSqrtModulusIso {ψ : Points P.levi A →* ℂˣ} (hψ : IsSmoothCharacter ψ) :
    SmoothRep.twist.{w} ψ hψ ⋙ SmoothRep.twist (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A) ≅
      SmoothRep.twist (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A) ⋙ SmoothRep.twist ψ hψ :=
  SmoothRep.twistCompTwistIso (P.isSmoothCharacter_leviSqrtModulus A) hψ ≪≫
    SmoothRep.twistCongr (MonoidHom.ext fun _ ↦ mul_comm _ _) ≪≫
    (SmoothRep.twistCompTwistIso hψ (P.isSmoothCharacter_leviSqrtModulus A)).symm

/-- **Normalized parabolic induction commutes with twists** by a smooth character `χ` of `G(A)`: it maps the twist of
`τ` by the restriction of `χ` to `M(A)` to the twist by `χ` of the induction of `τ`. The isomorphism maps `f` to
`g ↦ χ(g)⁻¹ • f(g)`. -/
@[no_expose]
noncomputable def twistNormalizedIndIso {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    SmoothRep.twist.{w} (P.leviRestrict χ) (P.isSmoothCharacter_leviRestrict hχ) ⋙ P.normalizedInd A ≅
      P.normalizedInd A ⋙ SmoothRep.twist.{w} χ hχ :=
  Functor.isoWhiskerRight (P.twistCompTwistLeviSqrtModulusIso (P.isSmoothCharacter_leviRestrict hχ))
      (SmoothRep.parabolicInd.{0, 0, 0, w} ℂ (P.points A) (P.continuousToLeviGroup A)) ≪≫
    Functor.isoWhiskerLeft (SmoothRep.twist (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A))
      (twistParabolicIndIso.{0, 0, 0, w} ℂ (P.continuousToLeviGroup A) hχ (P.isSmoothCharacter_leviRestrict hχ)
        (hχ.comp continuous_subtypeVal).map_ofLeviGroup_toLeviGroup)

/-- The isomorphism `twistNormalizedIndIso` maps `f` to `g ↦ χ(g)⁻¹ • f(g)`. -/
theorem twistNormalizedIndIso_hom_app_apply {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (X : SmoothRep.{w} ℂ (Points P.levi A)) (f : ((P.normalizedInd A).obj
      ((SmoothRep.twist (P.leviRestrict χ) (P.isSmoothCharacter_leviRestrict hχ)).obj X)).obj) (g : Points G A) :
    (((P.twistNormalizedIndIso hχ).hom.app X).hom.hom f).val.val g = (χ g)⁻¹ • f.val.val g :=
  congrArg ((χ g)⁻¹ • ·) (SmoothRep.indFunctor_map_hom_hom_apply_val_val.{0, 0, w}
    ((SmoothRep.resFunctor ℂ (P.continuousToLeviGroup A)).map
      ((P.twistCompTwistLeviSqrtModulusIso (P.isSmoothCharacter_leviRestrict hχ)).hom.app X)) f g)

/-- The inverse of the isomorphism `twistNormalizedIndIso` maps `f` to `g ↦ χ(g) • f(g)`. -/
theorem twistNormalizedIndIso_inv_app_apply {χ : Points G A →* ℂˣ} (hχ : IsSmoothCharacter χ)
    (X : SmoothRep.{w} ℂ (Points P.levi A))
    (f : ((SmoothRep.twist.{w} χ hχ).obj ((P.normalizedInd A).obj X)).obj) (g : Points G A) :
    (((P.twistNormalizedIndIso hχ).inv.app X).hom.hom f).val.val g = χ g • f.val.val g := by
  let Y := (SmoothRep.twist.{w} (P.leviSqrtModulus A) (P.isSmoothCharacter_leviSqrtModulus A)).obj X
  exact SmoothRep.indFunctor_map_hom_hom_apply_val_val.{0, 0, w}
    ((SmoothRep.resFunctor ℂ (P.continuousToLeviGroup A)).map
      ((P.twistCompTwistLeviSqrtModulusIso (P.isSmoothCharacter_leviRestrict hχ)).inv.app X))
    (((twistParabolicIndIso.{0, 0, 0, w} ℂ (P.continuousToLeviGroup A) hχ (P.isSmoothCharacter_leviRestrict hχ)
        (hχ.comp continuous_subtypeVal).map_ofLeviGroup_toLeviGroup).inv.app Y).hom.hom f) g

end Functor

end ParabolicSubgroup

end Functoriality
