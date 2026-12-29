/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import Functoriality.Group.CocharacterBaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smooth models over a local field: cocharacters, regular cocharacters and the split torus

Let `𝒢` be a smooth affine model over `O` of an affine group `G = Spec H` over `K`. This file has the vocabulary of the
proof that Satake parameters exist: the subgroups `P(ψ)`, `U(ψ)` and `Z(ψ)` of a cocharacter `ψ` of the *model*, seen in
the group `G(K)`, and a split torus of the model that controls its regular cocharacters.

* `genericCocharacter 𝒢 ψ` is the cocharacter of `G` over `K` given by a cocharacter `ψ` of `𝒢` over `O`. The Hopf
  ideals of its subgroups `Z(ψ)` and `P(ψ)` are the base changes of those of `ψ`.
* `genericPointsEquiv 𝒢 B` identifies the points of `G` and of `𝒢` with values in a `K`-algebra `B`. It respects the
  values of cocharacters, the subgroups `P(ψ)`, `U(ψ)`, `Z(ψ)`, and the limit homomorphism `P(ψ) → Z(ψ)`.
* `limit_mem_integralPoints`, `pointsHom_mul_mul_inv_mem_integralPoints`: if `g ∈ P(ψ)(K)` is integral, so is its limit
  in `Z(ψ)`, and so is `ψ(u) g ψ(u)⁻¹` for every nonzero `u` in `O`.
* `IntegralModel.SmoothModel.IsReductive.reductiveCommHopfAlgPropertyOver`: all geometric fibres of a reductive model
  over a discrete valuation ring are connected reductive. The definition asks this for the generic fibre and the special
  fibre. So the coordinate rings of the fibres are domains
  (`IntegralModel.SmoothModel.IsReductive.isDomain_tensorProduct_coord`).
* `apply_eq_counit_of_mem_unipotent`: a function that is invariant under conjugation with the values of a cocharacter
  `l` has the same value at the points of `U(l)` as at the identity.
* `IsRegularCocharacter 𝒢 ψ`: the centralizer `Z(ψ)` is a maximal torus on every geometric fibre of `𝒢`.
* `MaximalSplitTorus 𝒢`: a split torus `S` of `𝒢`, closed over `O`, with a regular cocharacter `ψ` such that
  `Z(ψ)(F) = X_*(S)(ϖ) · (Z(ψ)(F) ∩ 𝒢(O))`. For a reductive model such an `S` is the split part of a suitable maximal
  torus over `O`.

## Conventions

The group `G(K)` is `WithConv (H →ₐ[K] K)`, the group `𝒢(O)` inside it is `𝒢.integralPoints`. All statements about
`G(K)` use the dynamic subgroups of the cocharacter `genericCocharacter 𝒢 ψ` of `G`. Statements about the model use
the dynamic subgroups of `ψ` itself, for points with values in any `O`-algebra.

The definition of a regular cocharacter asks for a maximal torus on *all* geometric fibres, so that it can be used on
the special fibre and on the generic fibre. For a reductive model `Z(ψ)` is a maximal torus on the geometric fibres as
soon as it is a torus on them, since `Z(ψ)` contains every torus that contains it.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct ValuativeRel WithConv

namespace Functoriality

/-! ### The generic fibre -/

section GenericFibre

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{0, 0} K}
  (𝒢 : IntegralModel.SmoothModel O K H)

/-- The cocharacter of `G` over `K` that a cocharacter `ψ` of the model over `O` defines. -/
noncomputable def genericCocharacter (ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O) : H →ₐc[K] LaurentPolynomial K :=
  (ψ.baseChangeCocharacter K).comp (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)

/-- The opposite of a cocharacter of the model gives the opposite cocharacter of `G`. -/
theorem genericCocharacter_oppositeCocharacter (ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O) :
    genericCocharacter 𝒢 ψ.oppositeCocharacter = (genericCocharacter 𝒢 ψ).oppositeCocharacter := by
  rw [genericCocharacter, genericCocharacter, BialgHom.oppositeCocharacter_comp,
    baseChangeCocharacter_oppositeCocharacter]

/-- The identification `K ⊗ O[𝒢] ≅ H` is surjective. -/
theorem surjective_toBialgHom_inv :
    Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) := fun x ↦
  ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso x⟩

/-- The kernel of the identification `K ⊗ O[𝒢] ≅ H` is trivial. -/
private theorem kerOfSurjective_toBialgHom_inv :
    HopfIdeal.kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)
      (surjective_toBialgHom_inv 𝒢) = ⊥ :=
  (HopfIdeal.kerOfSurjective_eq_bot_iff _ _).mpr (Function.LeftInverse.injective
    (g := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) fun x ↦
      FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso x)

/-- The ideal of `Z(ψ)` in `G` is the base change of the ideal of `Z(ψ)` in the model. -/
theorem leviDefiningHopfIdeal_genericCocharacter (ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O) :
    Cocharacter.leviDefiningHopfIdeal (genericCocharacter 𝒢 ψ) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (Cocharacter.leviDefiningHopfIdeal ψ)).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) (surjective_toBialgHom_inv 𝒢) := by
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal,
    BialgHom.leviDefiningHopfIdeal_eq_map_of_surjective _ (surjective_toBialgHom_inv 𝒢),
    HopfIdeal.comapOfSurjective_map, kerOfSurjective_toBialgHom_inv, sup_bot_eq, genericCocharacter]

/-- The ideal of `P(ψ)` in `G` is the base change of the ideal of `P(ψ)` in the model. -/
theorem parabolicDefiningHopfIdeal_genericCocharacter (ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O) :
    Cocharacter.parabolicDefiningHopfIdeal (genericCocharacter 𝒢 ψ) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (Cocharacter.parabolicDefiningHopfIdeal ψ)).comapOfSurjective
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) (surjective_toBialgHom_inv 𝒢) := by
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    BialgHom.comapOfSurjective_parabolicDefiningHopfIdeal, kerOfSurjective_toBialgHom_inv, sup_bot_eq,
    genericCocharacter]

section Points

variable (B : Type) [CommRing B] [Algebra O B] [Algebra K B] [IsScalarTower O K B]

/-- For a `K`-algebra `B`, the points of `G` over `B` are the points of the model over `B`. -/
noncomputable def genericPointsEquiv : WithConv (H →ₐ[K] B) ≃* WithConv (𝒢.coord →ₐ[O] B) :=
  (BialgEquiv.mapDomainMulEquiv (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso))).trans
    (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := 𝒢.coord) (R := B)).symm

variable {B}

/-- The point of the model for a point `g` of `G` has the value `g a` at a function `a` on the model. -/
theorem genericPointsEquiv_apply (g : WithConv (H →ₐ[K] B)) (a : 𝒢.coord) :
    (genericPointsEquiv 𝒢 B g).ofConv a =
      g.ofConv (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ a)) := by
  rw [genericPointsEquiv, MulEquiv.trans_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
    BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_apply_apply,
    ← FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso]

/-- The inverse of `genericPointsEquiv`. -/
theorem genericPointsEquiv_symm_apply (x : WithConv (𝒢.coord →ₐ[O] B)) :
    (genericPointsEquiv 𝒢 B).symm x = BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)
      (AlgHom.baseChangePointsMulEquiv (k := O) (K := K) (A := 𝒢.coord) (R := B) x) := by
  rw [genericPointsEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  exact BialgEquiv.mapDomainMulEquiv_symm_apply _ _

/-- `genericPointsEquiv` is natural in the algebra of values. -/
theorem genericPointsEquiv_mapValue {B' : Type} [CommRing B'] [Algebra O B'] [Algebra K B'] [IsScalarTower O K B']
    (f : B →ₐ[K] B') (g : WithConv (H →ₐ[K] B)) :
    genericPointsEquiv 𝒢 B' (AlgHom.mapValue f g) =
      AlgHom.mapValue (f.restrictScalars O) (genericPointsEquiv 𝒢 B g) := by
  ext a
  simp [genericPointsEquiv_apply, AlgHom.mapValue_apply]

variable {𝒢} (ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O)

/-- The values of the cocharacter of `G` are the values of the cocharacter of the model. -/
theorem genericPointsEquiv_pointsHom (u : Bˣ) :
    genericPointsEquiv 𝒢 B (Cocharacter.pointsHom B (genericCocharacter 𝒢 ψ) u) = Cocharacter.pointsHom B ψ u := by
  rw [← MulEquiv.eq_symm_apply, genericPointsEquiv_symm_apply, Cocharacter.baseChangePointsMulEquiv_pointsHom,
    Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, genericCocharacter, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

/-- `P(ψ)` has the same points for the model and for its generic fibre. -/
theorem genericPointsEquiv_mem_parabolic_iff {g : WithConv (H →ₐ[K] B)} :
    genericPointsEquiv 𝒢 B g ∈ Cocharacter.parabolic B ψ ↔ g ∈ Cocharacter.parabolic B (genericCocharacter 𝒢 ψ) := by
  obtain ⟨x, rfl⟩ := (genericPointsEquiv 𝒢 B).symm.surjective g
  rw [MulEquiv.apply_symm_apply, genericPointsEquiv_symm_apply, genericCocharacter,
    ← BialgHom.mem_parabolic_iff_of_surjective _ (surjective_toBialgHom_inv 𝒢),
    Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff]

/-- `Z(ψ)` has the same points for the model and for its generic fibre. -/
theorem genericPointsEquiv_mem_levi_iff {g : WithConv (H →ₐ[K] B)} :
    genericPointsEquiv 𝒢 B g ∈ Cocharacter.levi B ψ ↔ g ∈ Cocharacter.levi B (genericCocharacter 𝒢 ψ) := by
  obtain ⟨x, rfl⟩ := (genericPointsEquiv 𝒢 B).symm.surjective g
  rw [MulEquiv.apply_symm_apply, genericPointsEquiv_symm_apply, genericCocharacter,
    ← Cocharacter.mem_levi_iff_of_surjective _ (surjective_toBialgHom_inv 𝒢),
    Cocharacter.baseChangePointsMulEquiv_mem_levi_iff]

/-- `U(ψ)` has the same points for the model and for its generic fibre. -/
theorem genericPointsEquiv_mem_unipotent_iff {g : WithConv (H →ₐ[K] B)} :
    genericPointsEquiv 𝒢 B g ∈ Cocharacter.unipotent B ψ ↔ g ∈ Cocharacter.unipotent B (genericCocharacter 𝒢 ψ) := by
  obtain ⟨x, rfl⟩ := (genericPointsEquiv 𝒢 B).symm.surjective g
  rw [MulEquiv.apply_symm_apply, genericPointsEquiv_symm_apply, genericCocharacter,
    ← BialgHom.mem_unipotent_iff_of_surjective _ (surjective_toBialgHom_inv 𝒢),
    Cocharacter.baseChangePointsMulEquiv_mem_unipotent_iff]

/-- The limit homomorphism `P(ψ) → Z(ψ)` is the same for the model and for its generic fibre. -/
theorem genericPointsEquiv_limit (g : Cocharacter.parabolic B (genericCocharacter 𝒢 ψ)) :
    genericPointsEquiv 𝒢 B (Cocharacter.limit B (genericCocharacter 𝒢 ψ) g) =
      Cocharacter.limit B ψ ⟨genericPointsEquiv 𝒢 B g, (genericPointsEquiv_mem_parabolic_iff ψ).mpr g.2⟩ := by
  rw [← MulEquiv.eq_symm_apply, genericPointsEquiv_symm_apply, Cocharacter.baseChangePointsMulEquiv_limit,
    BialgHom.mapDomain_limit]
  congr 1
  exact Subtype.ext (((genericPointsEquiv 𝒢 B).symm_apply_apply g.1).symm.trans (genericPointsEquiv_symm_apply 𝒢 _))

end Points

/-- The integral points of `G` are the points of the model over `O`. -/
theorem mem_integralPoints_iff_exists_mapValue_eq {g : WithConv (H →ₐ[K] K)} :
    g ∈ 𝒢.integralPoints ↔
      ∃ x : WithConv (𝒢.coord →ₐ[O] O), AlgHom.mapValue (Algebra.ofId O K) x = genericPointsEquiv 𝒢 K g := by
  have h (x : WithConv (𝒢.coord →ₐ[O] O)) :
      AlgHom.mapValue (Algebra.ofId O K) x = genericPointsEquiv 𝒢 K (𝒢.integralPointsHom x) := by
    ext a
    rw [genericPointsEquiv_apply, 𝒢.integralPointsHom_apply, AlgHom.mapValue_apply]
    rfl
  simp only [← 𝒢.range_integralPointsHom, MonoidHom.mem_range, h, EmbeddingLike.apply_eq_iff_eq]

/-- **The value of a function at a point of `U(l)`.** If conjugation with the values of the cocharacter `l` does not
change the value of the function `f` at a point `u` of `U(l)`, then `f` has the same value at `u` as at the identity. -/
theorem apply_eq_counit_of_mem_unipotent {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
    [Algebra R B] {l : A →ₐc[R] LaurentPolynomial R} {u : WithConv (A →ₐ[R] B)} (hu : u ∈ Cocharacter.unipotent B l)
    {f : A} (h : (Cocharacter.conjugate B l u).ofConv f = LaurentPolynomial.C (u.ofConv f)) :
    u.ofConv f = algebraMap R B (Coalgebra.counit f) := by
  obtain ⟨hP, hlim⟩ := Cocharacter.mem_unipotent_iff.mp hu
  have h₁ := Cocharacter.limit_apply_eq_coeff_conjugate ⟨u, hP⟩ f
  rw [hlim, h] at h₁
  simpa using h₁.symm

section Integral

variable {𝒢} [FaithfulSMul O K] {ψ : 𝒢.coord →ₐc[O] LaurentPolynomial O} {g : WithConv (H →ₐ[K] K)}

/-- An integral point of `P(ψ)(K)` comes from a point of `P(ψ)` over `O`. -/
theorem exists_mem_parabolic_mapValue_eq (hg : g ∈ 𝒢.integralPoints)
    (hP : g ∈ Cocharacter.parabolic K (genericCocharacter 𝒢 ψ)) :
    ∃ x ∈ Cocharacter.parabolic O ψ, AlgHom.mapValue (Algebra.ofId O K) x = genericPointsEquiv 𝒢 K g := by
  obtain ⟨x, hx⟩ := (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mp hg
  refine ⟨x, (mapValue_mem_parabolic_iff (φ := Algebra.ofId O K) (FaithfulSMul.algebraMap_injective O K)).mp ?_, hx⟩
  rwa [hx, genericPointsEquiv_mem_parabolic_iff]

/-- The limit in `Z(ψ)(K)` of an integral point of `P(ψ)(K)` is integral. -/
theorem limit_mem_integralPoints (hg : g ∈ 𝒢.integralPoints)
    (hP : g ∈ Cocharacter.parabolic K (genericCocharacter 𝒢 ψ)) :
    Cocharacter.limit K (genericCocharacter 𝒢 ψ) ⟨g, hP⟩ ∈ 𝒢.integralPoints := by
  obtain ⟨x, hx, hxg⟩ := exists_mem_parabolic_mapValue_eq hg hP
  refine (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr ⟨Cocharacter.limit O ψ ⟨x, hx⟩, ?_⟩
  rw [Cocharacter.mapValue_limit, genericPointsEquiv_limit]
  congr 1
  exact Subtype.ext hxg

/-- Conjugation by `ψ(u)`, for a nonzero element `u` of `O`, maps the integral points of `P(ψ)(K)` to integral
points. -/
theorem pointsHom_mul_mul_inv_mem_integralPoints (hg : g ∈ 𝒢.integralPoints)
    (hP : g ∈ Cocharacter.parabolic K (genericCocharacter 𝒢 ψ)) {u : Kˣ} {a : O} (hu : (u : K) = algebraMap O K a) :
    Cocharacter.pointsHom K (genericCocharacter 𝒢 ψ) u * g * (Cocharacter.pointsHom K (genericCocharacter 𝒢 ψ) u)⁻¹ ∈
      𝒢.integralPoints := by
  obtain ⟨x, hx, hxg⟩ := exists_mem_parabolic_mapValue_eq hg hP
  have hx' : AlgHom.mapValue (Algebra.ofId O K) x ∈ Cocharacter.parabolic K ψ :=
    Cocharacter.parabolic_le_comap (Algebra.ofId O K) hx
  have hext := Cocharacter.extend_mapValue (Algebra.ofId O K) ⟨x, hx⟩
  refine (mem_integralPoints_iff_exists_mapValue_eq 𝒢).mpr
    ⟨toConv ((Polynomial.aeval a).comp (Cocharacter.extend O ψ ⟨x, hx⟩).ofConv), ?_⟩
  rw [map_mul, map_mul, map_inv, genericPointsEquiv_pointsHom, ← hxg,
    ← Cocharacter.toConv_aeval_unit_comp_extend ⟨_, hx'⟩]
  refine Eq.trans ?_ (congrArg (fun y ↦ toConv (((Polynomial.aeval (u : K)).restrictScalars O).comp
    (WithConv.ofConv y))) hext.symm)
  ext b
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hu, AlgHom.restrictScalars_apply]
  exact ((Polynomial.aeval_map_algebraMap K _ _).trans (Polynomial.aeval_algebraMap_apply K a _)).symm

end Integral

end GenericFibre

/-! ### The fibres of a reductive model -/

section Fibres

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  {H : FiniteTypeCommHopfAlgCat.{0, 0} K} {𝒢 : IntegralModel.SmoothModel O K H}

/-- The definition of a reductive model over a discrete valuation ring asks for a connected reductive generic fibre and
special fibre. Then the fibre over every algebraically closed field over `O` is connected reductive. -/
theorem _root_.TauCeti.IntegralModel.SmoothModel.IsReductive.reductiveCommHopfAlgPropertyOver (h𝒢 : 𝒢.IsReductive) :
    reductiveCommHopfAlgPropertyOver O 𝒢.coord := by
  refine (reductiveCommHopfAlgPropertyOver_iff _ _).mpr ⟨𝒢.smooth, fun k _ _ _ ↦ ?_⟩
  by_cases h : RingHom.ker (algebraMap O k) = ⊥
  · -- the kernel of `O → k` is trivial, so `k` is an extension of the fraction field
    have hinj : Function.Injective (algebraMap O k) := (RingHom.injective_iff_ker_eq_bot _).mpr h
    let _ : Algebra K k := (IsFractionRing.lift hinj).toAlgebra
    have : IsScalarTower O K k := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
    have h₁ : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) 𝒢.coord) :=
      (reductiveCommHopfAlgProperty K).prop_of_iso 𝒢.genericFiberIso.symm h𝒢.genericFiber
    exact (reductiveCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) O k 𝒢.coord) h₁.baseChange
  · -- the kernel is the maximal ideal, so `k` is an extension of the residue field
    have hm : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)
    have : IsLocalHom (algebraMap O k) := ⟨fun x hx ↦ by
      by_contra hx'
      exact hx.ne_zero (RingHom.mem_ker.mp (hm ▸ (IsLocalRing.mem_maximalIdeal x).mpr hx'))⟩
    let _ : Algebra (IsLocalRing.ResidueField O) k := (IsLocalRing.ResidueField.lift (algebraMap O k)).toAlgebra
    have : IsScalarTower O (IsLocalRing.ResidueField O) k := .of_algebraMap_eq fun x ↦ rfl
    exact (reductiveCommHopfAlgProperty k).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := IsLocalRing.ResidueField O) O k 𝒢.coord)
      h𝒢.specialFiber.baseChange

/-- The coordinate rings of the fibres of a reductive model over a discrete valuation ring are domains. -/
theorem _root_.TauCeti.IntegralModel.SmoothModel.IsReductive.isDomain_tensorProduct_coord (h𝒢 : 𝒢.IsReductive)
    (k : Type) [Field k] [Algebra O k] : IsDomain (k ⊗[O] 𝒢.coord) := by
  have := 𝒢.smooth
  let K' := AlgebraicClosure k
  -- the geometric fibre is smooth and connected, so its coordinate ring is a domain
  have h := ((reductiveCommHopfAlgPropertyOver_iff _ _).mp h𝒢.reductiveCommHopfAlgPropertyOver).2 K'
  have : ConnectedSpace (PrimeSpectrum (K' ⊗[O] 𝒢.coord)) := h.geometricallyConnected.connectedSpace
  have : IsReduced (K' ⊗[O] 𝒢.coord) := isReduced_of_smooth K' _
  have : IsDomain (K' ⊗[O] 𝒢.coord) :=
    CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace K' (.of K' (K' ⊗[O] 𝒢.coord))
  let i := Algebra.TensorProduct.map (IsScalarTower.toAlgHom O k K') (AlgHom.id O 𝒢.coord)
  have hi : Function.Injective i := Module.Flat.rTensor_preserves_injective_linearMap (M := 𝒢.coord)
    (IsScalarTower.toAlgHom O k K').toLinearMap (algebraMap k K').injective
  exact hi.isDomain (i : k ⊗[O] 𝒢.coord →+* K' ⊗[O] 𝒢.coord)

end Fibres

/-! ### Regular cocharacters and the split torus -/

section Regular

variable {F : Type} [Field F] [ValuativeRel F] {H : FiniteTypeCommHopfAlgCat.{0, 0} F}
  (𝒢 : IntegralModel.SmoothModel 𝒪[F] F H)

variable {𝒢} in
/-- The value of a function on the model at an integral point of `G` is integral. -/
theorem genericPointsEquiv_apply_mem {g : WithConv (H →ₐ[F] F)} (hg : g ∈ 𝒢.integralPoints) (a : 𝒢.coord) :
    (genericPointsEquiv 𝒢 F g).ofConv a ∈ 𝒪[F] := by
  obtain ⟨b, hb⟩ := (𝒢.mem_integralPoints_iff g).mp hg a
  rw [genericPointsEquiv_apply]
  exact hb ▸ b.2

/-- A cocharacter `ψ` of the model over `𝒪[F]` is **regular** if its centralizer `Z(ψ)` is a maximal torus on every
geometric fibre. -/
def IsRegularCocharacter (ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra 𝒪[F] k],
    HopfIdeal.IsMaximalTorus k (FiniteTypeCommHopfAlgCat.baseChange (K := k) 𝒢.coord).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (Cocharacter.leviDefiningHopfIdeal ψ))

variable {𝒢} in
/-- The opposite of a regular cocharacter is regular. -/
theorem IsRegularCocharacter.oppositeCocharacter {ψ : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F]}
    (hψ : IsRegularCocharacter 𝒢 ψ) : IsRegularCocharacter 𝒢 ψ.oppositeCocharacter := fun k _ _ _ ↦ by
  rw [Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter]
  exact hψ k

/-- The group of homomorphisms from a free abelian group of finite rank to `ℤ`, written multiplicatively, is finitely
generated. -/
private theorem fg_monoidHom (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M] :
    Group.FG (Multiplicative M →* Multiplicative ℤ) := by
  have := AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ (M →+ ℤ)))
  let f : Multiplicative (M →+ ℤ) →* Multiplicative M →* Multiplicative ℤ :=
    { toFun f := AddMonoidHom.toMultiplicative f.toAdd, map_one' := rfl, map_mul' _ _ := rfl }
  exact Group.fg_of_surjective (f := f) AddMonoidHom.toMultiplicative.surjective

/-- A **split torus that controls the model**: a split torus `S` over `𝒪[F]`, closed in the model, with a regular
cocharacter `ψ` such that the group `Z(ψ)(F)` is generated by its integral points and by the values of the cocharacters
of `S` at a uniformizer.

For a reductive model such an `S` exists: the split part of a suitable maximal torus over `𝒪[F]`, see
`nonempty_maximalSplitTorus`. The generic fibre of `S` is then a maximal split torus of `G`, which explains the name;
this is not used. The last condition then holds for every regular cocharacter of `S`, see
`IsRegularCocharacter.exists_eq_pointsHom_mul_integralPoints`. Do not confuse this notion with
`TauCeti.SplitMaximalTorus`, a split torus that is a maximal torus on every geometric fibre: only a split group has one.

The definition is meant for local fields `F`: if `𝒪[F]` has no uniformizer, then the last condition is empty. -/
structure MaximalSplitTorus where
  /-- The rank of the split torus. -/
  rank : ℕ
  /-- The restriction of functions from the model to the split torus, whose coordinate ring is the group algebra of its
  character group. -/
  coordinateMap : 𝒢.coord →ₐc[𝒪[F]] MonoidAlgebra 𝒪[F] (SplitTorus.characterGroup (ULift.{0} (Fin rank)))
  /-- The split torus is closed in the model. -/
  surjective : Function.Surjective coordinateMap
  /-- Some cocharacter `ψ` of the split torus is regular, and every point of `Z(ψ)` over `F` is the product of the value
  of a cocharacter of the split torus at a given uniformizer and of an integral point. -/
  exists_regular : ∃ ψ : SplitTorus.characterGroup (ULift.{0} (Fin rank)) →* Multiplicative ℤ,
    IsRegularCocharacter 𝒢 (coordinateMap.cocharacter ψ) ∧ ∀ ϖ : 𝒪[F], Irreducible ϖ → ∀ u : Fˣ, (u : F) = ϖ →
      ∀ t ∈ Cocharacter.levi F (genericCocharacter 𝒢 (coordinateMap.cocharacter ψ)),
        ∃ y : SplitTorus.characterGroup (ULift.{0} (Fin rank)) →* Multiplicative ℤ, ∃ t₀ ∈ 𝒢.integralPoints,
          t = Cocharacter.pointsHom F (genericCocharacter 𝒢 (coordinateMap.cocharacter y)) u * t₀

namespace MaximalSplitTorus

variable {𝒢} (T : MaximalSplitTorus 𝒢)

/-- The character group of the split torus, written multiplicatively. It is free of finite rank. -/
abbrev CharacterGroup : Type := SplitTorus.characterGroup (ULift.{0} (Fin T.rank))

/-- The group of cocharacters of the split torus, written multiplicatively: `ψ * ψ'` is the pointwise product of the
cocharacters `ψ` and `ψ'`, and `1` is the trivial cocharacter. -/
abbrev CocharacterGroup : Type := T.CharacterGroup →* Multiplicative ℤ

/-- The group of cocharacters is finitely generated. -/
instance : Group.FG T.CocharacterGroup := fg_monoidHom (ULift.{0} (Fin T.rank) →₀ ℤ)

/-- The cocharacter of the model over `𝒪[F]` given by a cocharacter of the split torus. -/
noncomputable abbrev cocharacter (ψ : T.CocharacterGroup) : 𝒢.coord →ₐc[𝒪[F]] LaurentPolynomial 𝒪[F] :=
  T.coordinateMap.cocharacter ψ

/-- The cocharacter of the group over `F` given by a cocharacter of the split torus. -/
noncomputable abbrev generic (ψ : T.CocharacterGroup) : H →ₐc[F] LaurentPolynomial F :=
  genericCocharacter 𝒢 (T.cocharacter ψ)

/-- The **weights** of the split torus on the Lie algebra of the model: the nontrivial characters with a nonzero weight
space. -/
noncomputable abbrev weights : Set T.CharacterGroup := Derivation.nontrivialAdjointWeights T.coordinateMap

variable {T}

section Values

variable {B : Type} [CommRing B] [Algebra 𝒪[F] B]

/-- The values of the cocharacters of the split torus lie in the centralizer of every such cocharacter. -/
theorem pointsHom_cocharacter_mem_levi (ψ ψ' : T.CocharacterGroup) (u : Bˣ) :
    Cocharacter.pointsHom B (T.cocharacter ψ) u ∈ Cocharacter.levi B (T.cocharacter ψ') := by
  rw [BialgHom.pointsHom_cocharacter]
  exact BialgHom.mapDomain_mem_levi_cocharacter _ _ _

variable [Algebra F B] [IsScalarTower 𝒪[F] F B]

/-- The values of the product of two cocharacters are the products of the values. -/
theorem pointsHom_generic_mul (ψ ψ' : T.CocharacterGroup) (u : Bˣ) :
    Cocharacter.pointsHom B (T.generic (ψ * ψ')) u =
      Cocharacter.pointsHom B (T.generic ψ) u * Cocharacter.pointsHom B (T.generic ψ') u :=
  (genericPointsEquiv 𝒢 B).injective <| by
    rw [map_mul, genericPointsEquiv_pointsHom, genericPointsEquiv_pointsHom, genericPointsEquiv_pointsHom,
      BialgHom.pointsHom_cocharacter_mul]

/-- The values of the trivial cocharacter are trivial. -/
theorem pointsHom_generic_one (u : Bˣ) : Cocharacter.pointsHom B (T.generic 1) u = 1 :=
  (genericPointsEquiv 𝒢 B).injective <| by
    rw [map_one, genericPointsEquiv_pointsHom, BialgHom.pointsHom_cocharacter_one]

/-- The values of the powers of a cocharacter are the powers of the values. -/
theorem pointsHom_generic_pow (ψ : T.CocharacterGroup) (n : ℕ) (u : Bˣ) :
    Cocharacter.pointsHom B (T.generic (ψ ^ n)) u = Cocharacter.pointsHom B (T.generic ψ) u ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pointsHom_generic_one]
  | succ n ih => rw [pow_succ, pow_succ, pointsHom_generic_mul, ih]

/-- The values of the cocharacters of the split torus over an algebra over `F` lie in the centralizer of every such
cocharacter. -/
theorem pointsHom_generic_mem_levi (ψ ψ' : T.CocharacterGroup) (u : Bˣ) :
    Cocharacter.pointsHom B (T.generic ψ) u ∈ Cocharacter.levi B (T.generic ψ') := by
  rw [← genericPointsEquiv_mem_levi_iff, genericPointsEquiv_pointsHom]
  exact pointsHom_cocharacter_mem_levi _ _ _

/-- The centralizer of the trivial cocharacter is the whole group. -/
theorem levi_generic_one : Cocharacter.levi B (T.generic 1) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rw [Cocharacter.mem_levi_iff, Cocharacter.conjugate_apply, Cocharacter.genericPoint_eq_pointsHom,
    pointsHom_generic_one, one_mul, inv_one, mul_one]

end Values

/-- The inverse of a cocharacter of the split torus gives the opposite cocharacter of the group. -/
theorem generic_inv (ψ : T.CocharacterGroup) : T.generic ψ⁻¹ = (T.generic ψ).oppositeCocharacter := by
  rw [generic, cocharacter, BialgHom.cocharacter_inv, genericCocharacter_oppositeCocharacter]

variable (T) in
/-- Some cocharacter of the split torus is regular. -/
theorem exists_isRegularCocharacter : ∃ ψ : T.CocharacterGroup, IsRegularCocharacter 𝒢 (T.cocharacter ψ) :=
  T.exists_regular.imp fun _ h ↦ h.1

end MaximalSplitTorus

end Regular

end Functoriality
